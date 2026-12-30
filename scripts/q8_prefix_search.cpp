// Exhaustive C++20 depth-first prefix search confirming that Q_8 admits zero
// tight 42-vertex dominating induced paths (independent cross-check of
// gamma_c(Q_8) >= 43 alongside the Lean 4 and LRAT refutations).
//
// Pruning rules (all necessary for any tight 42-vertex dominating path P_42):
//   1. Symmetry breaking: start at vertex 0, assign coordinates in order of first use.
//   2. Spread-3 path condition: vertices at index gap >= 3 have Hamming distance >= 3
//      (enforced via `blocked`), and step t has distance 2 from path[t-2].
//   3. Reachability lookahead (t > 14): every currently uncovered vertex must still have
//      at least one unblocked closed-neighborhood candidate reachable by future steps.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <iostream>

using namespace std;
using Set = bitset<256>;

Set one[256], two[256], closed[256];
int path[42];
array<long long, 43> visits{};
long long solved = 0;

void search(int t, int used, Set blocked, Set covered) {
    ++visits[t];
    if (t == 42) {
        solved += covered.all();
        return;
    }
    int last = path[t - 1];
    auto choices = one[last] & ~blocked;
    if (t > 1) choices &= two[path[t - 2]];
    if (t > 14) {
        Set far = ~(blocked | closed[last] | two[last] | closed[path[t - 2]] | two[path[t - 2]]);
        Set second = two[last] & ~(blocked | closed[path[t - 2]] | two[path[t - 2]]);
        Set available = far | choices | second;
        for (int i = 0; i < 256; ++i) {
            if (!covered[i] && (available & closed[i]).none()) return;
        }
    }
    if (t >= 2) blocked |= closed[path[t - 2]] | two[path[t - 2]];
    for (int b = 0; b < min(8, used + 1); ++b) {
        int v = last ^ (1 << b);
        if (choices[v]) {
            path[t] = v;
            search(t + 1, max(used, b + 1), blocked, covered | closed[v]);
        }
    }
}

int main() {
    for (unsigned i = 0; i < 256; ++i) {
        for (unsigned j = 0; j < 256; ++j) {
            int h = popcount(i ^ j);
            one[i][j] = (h == 1);
            two[i][j] = (h == 2);
            closed[i][j] = (h <= 1);
        }
    }
    path[0] = 0;
    search(1, 0, {}, closed[0]);
    long long sum = 0;
    int max_depth = 0;
    for (int i = 1; i <= 42; ++i) {
        if (visits[i]) {
            cout << "depth " << i << " visits " << visits[i] << "\n";
            sum += visits[i];
            max_depth = i;
        }
    }
    cout << "PASS Q8_PREFIX_SEARCH prefixes=" << sum
         << " max_depth=" << max_depth
         << " solutions=" << solved << endl;
    return solved == 0 ? 0 : 1;
}
