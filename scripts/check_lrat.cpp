// Strict C++20 pure-RUP LRAT proof verifier.
// Usage: check_lrat <formula.cnf> <proof.lrat>
// Enforces exact DIMACS parsing, sequential clause IDs, valid deletion lines,
// pure positive RUP hint chains (rejecting negative RAT hints), strict unit
// propagation, no extra hints after conflict, explicit empty-clause derivation,
// and EOF immediately after the empty clause.
#ifdef NDEBUG
#error Build this program with assertions enabled
#endif
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

int main(int argc, char **argv) {
    if (argc != 3) {
        cerr << "Usage: " << argv[0] << " <formula.cnf> <proof.lrat>\n";
        return 2;
    }
    ifstream in(argv[1]);
    ifstream p(argv[2]);
    assert(in.is_open() && p.is_open());

    string s;
    int n = 0, m = 0, x = 0;
    assert((in >> s) && s == "p" && (in >> s) && s == "cnf" && (in >> n >> m));
    assert(n > 0 && m > 0);

    vector<vector<int>> C(m + 1);
    vector<bool> alive(m + 1, true);
    for (int i = 1; i <= m; i++) {
        while (true) {
            assert(in >> x);
            if (!x) break;
            assert(-n <= x && x <= n);
            C[i].push_back(x);
        }
        assert(!C[i].empty());
    }
    assert(!(in >> s));

    int adds = 0, dels = 0, removed = 0, hints = 0, width = 0, mh = 0;
    vector<int> a(n + 1, 0);
    bool empty = false;

    while (getline(p, s)) {
        assert(!empty);
        istringstream t(s);
        int id = 0;
        assert(t >> id);
        t >> ws;
        if (t.peek() == 'd') {
            t.get();
            dels++;
            assert(id == static_cast<int>(C.size()) - 1);
            while (true) {
                assert(t >> x);
                if (!x) break;
                assert(x > 0 && x < static_cast<int>(C.size()) && alive[x]);
                alive[x] = false;
                removed++;
            }
        } else {
            assert(id == static_cast<int>(C.size()));
            C.emplace_back();
            alive.push_back(true);
            adds++;
            fill(a.begin(), a.end(), 0);
            while (true) {
                assert(t >> x);
                if (!x) break;
                assert(-n <= x && x <= n);
                assert(!a[abs(x)] || a[abs(x)] == -x);
                a[abs(x)] = -x;
                C.back().push_back(x);
            }
            if (static_cast<int>(C.back().size()) > width) {
                width = static_cast<int>(C.back().size());
            }
            int used = 0;
            bool conflict = false;
            while (true) {
                assert(t >> x);
                if (!x) break;
                assert(!conflict && 0 < x && x < id && alive[x]);
                used++;
                int u = 0;
                for (int y : C[x]) {
                    assert(a[abs(y)] != y);
                    if (!a[abs(y)]) {
                        assert(!u || u == y);
                        u = y;
                    }
                }
                if (!u) {
                    conflict = true;
                } else {
                    a[abs(u)] = u;
                }
            }
            assert(conflict);
            hints += used;
            if (used > mh) mh = used;
            if (C.back().empty()) empty = true;
        }
        string rest;
        assert(!(t >> rest));
    }
    assert(empty && p.eof());
    cout << "PASS " << argv[2]
         << " vars=" << n
         << " clauses=" << m
         << " adds=" << adds
         << " deletion_lines=" << dels
         << " removed=" << removed
         << " hints=" << hints
         << " max_hints=" << mh
         << " max_width=" << width
         << " final_id=" << (C.size() - 1) << endl;
    return 0;
}
