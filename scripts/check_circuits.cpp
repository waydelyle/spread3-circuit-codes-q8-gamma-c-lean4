// Fast C++20 exact all-pairs verifier for spread-3 circuit code JSON witnesses (d = 10..18).
// Usage: check_circuits <file1.json> [file2.json ...]
// Checks dimension, spread=3, even length >= 6, vertex range, exact transitions,
// Gray-4 base interleaving consistency (for d >= 14), and all L*(L-1)/2 pairs.
#ifdef NDEBUG
#error Build this program with assertions enabled
#endif
#include <algorithm>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

int main(int argc, char **argv) {
    if (argc < 2) {
        cerr << "Usage: " << argv[0] << " <circuit1.json> [circuit2.json ...]\n";
        return 2;
    }
    long long total_pairs = 0;
    for (int a = 1; a < argc; a++) {
        ifstream in(argv[a]);
        assert(in.is_open());
        string data((istreambuf_iterator<char>(in)), {});
        auto field = [&](const string &key) {
            size_t i = data.find("\"" + key + "\"");
            assert(i != string::npos);
            i = data.find(':', i);
            assert(i != string::npos);
            return i + 1;
        };
        auto scalar = [&](const string &key) {
            return stoi(data.substr(field(key)));
        };
        auto arrayfield = [&](const string &key) {
            auto lo = data.find('[', field(key));
            auto hi = data.find(']', lo);
            assert(lo != string::npos && hi != string::npos && lo < hi);
            string t = data.substr(lo + 1, hi - lo - 1);
            replace(t.begin(), t.end(), ',', ' ');
            istringstream s(t);
            vector<unsigned> v;
            unsigned u = 0;
            while (s >> u) v.push_back(u);
            assert(s.eof());
            return v;
        };

        int d = scalar("d");
        int s = scalar("s");
        int L = scalar("length");
        int start = scalar("start");
        auto v = arrayfield("vertices");
        auto t = arrayfield("transitions");

        assert(d >= 10 && d <= 18 && s == 3 && L >= 6 && L % 2 == 0);
        assert(static_cast<int>(v.size()) == L && static_cast<int>(t.size()) == L);
        assert(static_cast<int>(v[0]) == start);

        if (d >= 14) {
            auto b = arrayfield("gray4_base");
            int g[] = {0, 1, 3, 2, 0};
            assert(static_cast<int>(b.size()) * 2 == L && L % 8 == 0);
            for (int i = 0; i < L; i++) {
                assert(b[i / 2] < (1u << (d - 2)));
                assert(v[i] == (b[i / 2] | (static_cast<unsigned>(g[(i / 2) % 4 + i % 2]) << (d - 2))));
            }
        }

        for (int i = 0; i < L; i++) {
            assert(v[i] < (1u << d) && static_cast<int>(t[i]) < d);
            assert((v[i] ^ v[(i + 1) % L]) == (1u << t[i]));
            for (int j = 0; j < i; j++) {
                int req = min({3, i - j, L - i + j});
                assert(static_cast<int>(popcount(v[i] ^ v[j])) >= req);
            }
        }

        long long pairs = 1LL * L * (L - 1) / 2;
        total_pairs += pairs;
        cout << "PASS " << argv[a] << " d=" << d << " L=" << L << " pairs=" << pairs << endl;
    }
    cout << "TOTAL_PAIRS_VERIFIED " << total_pairs << endl;
    return 0;
}
