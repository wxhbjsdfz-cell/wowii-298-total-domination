// Exact checks for connected graph6 input, orders 3..12, no external libraries.
// Each line contributes once. Use geng -cq for one graph per isomorphism class.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Mask = unsigned;
using Count = std::uint64_t;
constexpr int limit = 12;
constexpr Mask bit(int i) { return Mask(1) << i; }
int first(Mask x) { return __builtin_ctz(x); }  // called only for nonempty x
int pop(Mask x) { return __builtin_popcount(x); }

struct Stats {
    Count graphs = 0, marked = 0, has_leaf = 0, cutoff2 = 0, c4 = 0, c4k = 0;
    Count plus_one = 0, tight_weight = 0, tight_298 = 0, tight_299 = 0, tight_size = 0;
    Count leaf_high = 0, leaf_low = 0, leaf_plus_one = 0;

    Count odd_cycle = 0, parity_saves = 0, sharp_partial = 0, correction_needed = 0;

    void print(int n) const {
        std::cout << n << ',' << graphs << ',' << marked << ',' << has_leaf
                  << ',' << cutoff2 << ',' << c4 << ',' << c4k << ',' << plus_one
                  << ',' << tight_weight << ',' << tight_298 << ',' << tight_299
                  << ',' << tight_size << ',' << leaf_high << ',' << leaf_low << ',' << leaf_plus_one
                  << ',' << odd_cycle << ',' << parity_saves << ',' << sharp_partial
                  << ',' << correction_needed << '\n';
    }
};

struct Graph {
    int n;
    Mask all;
    std::array<Mask,limit> adj{};
    std::array<int,limit> degree{};
    explicit Graph(const std::string &s) {
        n = int((unsigned char)s.at(0)) - 63;
        if (n < 3 || n > limit || s.size() != 1u + (n*(n-1)/2 + 5)/6)
            throw std::runtime_error("expected one small graph6 record");
        for (unsigned char ch : s)
            if (ch < 63 || ch > 126) throw std::runtime_error("bad graph6 byte");
        all = bit(n) - 1;
        int k = 0;
        for (int j=1; j<n; ++j) for (int i=0; i<j; ++i, ++k)
            if ((s[1+k/6] - 63) & bit(5-k%6)) {
                adj[i] |= bit(j);
                adj[j] |= bit(i);
            }
        Mask seen = 1, todo = 1;
        while (todo) {
            const int v = first(todo);
            todo &= todo-1;
            todo |= adj[v] & ~seen;
            seen |= adj[v];
        }
        if (seen != all) throw std::runtime_error("input must be connected");
        for (int i=0; i<n; ++i) degree[i] = pop(adj[i]);
    }
    bool four() const {
        for (int i=0; i<n; ++i) for (int j=0; j<i; ++j)
            if (pop(adj[i] & adj[j]) >= 2) return true;
        return false;
    }
    // Look for a simple cycle of length divisible by four, not necessarily induced.
    // Make the smallest vertex the start and enumerate paths with no repetitions.
    bool extend(int start, int last, Mask used, Mask available) const {
        if (pop(used) % 4 == 0 && (adj[last] & bit(start))) return true;
        for (Mask s=adj[last] & available; s; s &= s-1) {
            const int v = first(s);
            if (extend(start,v,used | bit(v),available ^ bit(v))) return true;
        }
        return false;
    }
    bool longer_cycle() const {  // called only after ruling out 4-cycles
        for (int i=0; i<=n-8; ++i)
            if (extend(i,i,bit(i),all & ~(bit(i+1)-1))) return true;
        return false;
    }

    // A connected graph has an odd cycle exactly when this two-colouring fails.
    bool odd() const {
        Mask color[2] = {1,0};
        Mask todo = 1;
        while (todo) {
            const int v = first(todo);
            todo &= todo-1;
            const int b = (color[1] & bit(v)) != 0;
            if (adj[v] & color[b]) return true;
            todo |= adj[v] & ~color[1-b];
            color[1-b] |= adj[v];
        }
        return false;
    }

    // Count distinct free ends of required leaf--degree-two paths
    // that are not themselves adjacent to a required leaf.
    int correction(Mask req, Mask req_leaves) const {
        Mask forced = 0, ends = 0;
        for (Mask rest=req_leaves; rest; rest &= rest-1) {
            const int x = first(rest);
            const int y = first(adj[x]);
            forced |= bit(y);
            if (degree[y] == 2 && (req & bit(y))) ends |= adj[y];
        }
        return pop(ends & ~(forced | req));
    }

    // Independent pass. Enumerate every D once, tabulate N(D), and
    // minimize over supersets of the requested mask by a subset transform.
    void cross_check(const std::array<unsigned char,bit(limit)> &dp) const {
        std::array<Mask,bit(limit)> open;
        std::array<unsigned char,bit(limit)> best;
        open[0] = 0;
        std::fill_n(best.begin(), all+1, static_cast<unsigned char>(n+1));
        best[0] = 0;
        for (Mask d=1; d<=all; ++d) {
            const Mask covered = open[d & (d-1)] | adj[first(d)];
            open[d] = covered;
            best[covered] = std::min(best[covered],static_cast<unsigned char>(pop(d)));
        }
        for (Mask b=1; b<=all; b<<=1)
            for (Mask base=0; base<=all; base+=2*b)
                for (Mask i=base; i<base+b; ++i)
                    best[i] = std::min(best[i],best[i+b]);
        for (Mask u=0; u<=all; ++u)
            if (best[u] != dp[u])
                throw std::runtime_error("DP disagreement on mask " + std::to_string(u));
    }

    void check(Stats &s) const {
        int sum = 0, leaves = 0, twos = 0;
        int sorted[limit] = {};
        Mask leaf_mask = 0;
        for (int v=0; v<n; ++v) {
            sorted[v] = degree[v];
            sum += degree[v];
            leaves += degree[v] == 1;
            if (degree[v] == 1) leaf_mask |= bit(v);
            twos += degree[v] == 2;
        }
        std::sort(sorted,sorted+n);
        const int m = sum/2;
        int a = 0, spent = 0;
        while (a<n && spent+sorted[a] <= m) spent += sorted[a++];
        if (a == n || sorted[a] < 2) throw std::runtime_error("cutoff");
        const bool low = sorted[a] == 2;
        const int w = 3*n + 2*leaves + twos;
        if (low ? a != (m+leaves)/2 : a < w/6)
            throw std::runtime_error("annihilation bound");

        // dp[U] = smallest set whose open neighborhoods cover U.
        // A cover must contain a neighbor t of the first v in U.
        // After choosing t only U minus N(t) remains. This is a smaller mask.
        std::array<unsigned char,bit(limit)> dp, weight;
        dp[0] = 0;
        // weight is 2n + |U| + 2|L| + s, before the correction term.
        weight[0] = static_cast<unsigned char>(2*n);
        for (Mask u=1; u<=all; ++u) {
            const int v = first(u);
            int best = n;
            for (Mask t=adj[v]; t; t &= t-1) {
                best = std::min(best,int(dp[u & ~adj[first(t)]]));
                if (best == 0) break;
            }
            dp[u] = static_cast<unsigned char>(1+best);
            weight[u] = static_cast<unsigned char>(weight[u & (u-1)] + 1 + std::max(0,3-degree[v]));
            // A nonnegative correction is only needed for tightness or deficits.
            if (6*dp[u] >= weight[u]) {
                const int p = correction(u, u & leaf_mask);
                if (p > n-pop(u) || 6*dp[u] > weight[u]+p)
                    throw std::runtime_error("partial bound, demand mask " + std::to_string(u));
                s.sharp_partial += 6*dp[u] == weight[u]+p;
                s.correction_needed += 6*dp[u] > weight[u];
            }
        }
        cross_check(dp);
        const int g = dp[all];
        const bool c4 = four();
        const bool c4k = c4 || longer_cycle();
        const bool has_odd = odd();
        const bool parity = has_odd && (m+leaves)%2==0;
        const int cost = c4k ? 0 : (has_odd ? 1 : 2);
        if (6*g > w || weight[all] != w) throw std::runtime_error("weight bound");
        if (2*g > m+leaves+cost) throw std::runtime_error("size bound");
        if (g > a+((low && !c4k && !parity) ? 1 : 0)) throw std::runtime_error("combined bound");
        if (g > a+int(!c4) || g > a+twos) throw std::runtime_error("catalogue");
        ++s.graphs;
        s.marked += bit(n);    // includes the empty and full demand sets
        s.has_leaf += leaves>0;
        s.cutoff2 += low;
        s.c4 += c4;
        s.c4k += c4k;
        s.odd_cycle += has_odd;
        s.parity_saves += low && !c4k && parity;
        s.plus_one += g == a+1;
        s.tight_weight += 6*g == w;
        s.tight_298 += g == a+int(!c4);
        s.tight_299 += g == a+twos;
        s.tight_size += 2*g == m+leaves+cost;
        s.leaf_high += leaves>0 && !low;
        s.leaf_low += leaves>0 && low;
        s.leaf_plus_one += leaves>0 && g == a+1;
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::array<Stats,limit+1> rows{};
    std::string line;
    Count count=0;
    while (std::getline(std::cin,line)) {
        if (!line.empty() && line.back()=='\r') line.pop_back();
        if (line.empty() || line==">>graph6<<") continue;
        try {
            const Graph g(line);
            g.check(rows[g.n]);
            ++count;
        } catch (const std::exception &e) {
            std::cerr << "Failure at graph6 " << line << " (" << e.what() << ")\n";
            return 1;
        }
    }
    if (std::cin.bad() || !count) { std::cerr << "No usable input or I/O error\n"; return 2; }
    std::cout << "n,graphs,demands,with_leaves,cutoff_two,with_C4,with_C4k,gamma_eq_a_plus_1,"
                 "weight_tight,conj298_tight,conj299_tight,size_tight,leaves_high,leaves_low,leaves_plus_1,"
                 "with_odd_cycle,parity_saves,sharp_partial,correction_needed\n";
    for (int n=3;n<=limit;++n) if (rows[n].graphs) rows[n].print(n);
}
