// Compare the structural classification with a direct check for a total
// dominating set at the sorted-degree threshold. No use of the Lean proof.
// Accepts connected graph6 records, orders 3..24, one graph per line.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Bits = std::uint32_t;
using Count = std::uint64_t;
constexpr int max_n = 24;
using Matrix = std::array<Bits, max_n>;
constexpr Bits bit(int i) { return Bits(1) << i; }
int pop(Bits x) { return __builtin_popcount(x); }
int one(Bits x) {
    if (!x) throw std::logic_error("empty mask");
    return __builtin_ctz(x);
}
enum Family { OTHER, CYCLE, THETA, TREE, DECORATED };

struct Graph {
    int n;
    Bits all;
    Matrix a{};
    int m = 0, affordable = 0;
    explicit Graph(const std::string &s) {
        n = static_cast<unsigned char>(s.at(0))-63;
        if (n < 3 || n > max_n || s.size() != 1u+(n*(n-1)/2+5)/6)
            throw std::invalid_argument("wrong order or graph6 length");
        all = bit(n)-1;
        for (unsigned char c : s)
            if (c < 63 || c > 126) throw std::invalid_argument("bad graph6 byte");
        int k = 0;
        for (int v=1; v<n; ++v) for (int u=0; u<v; ++u, ++k) {
            if (((s[1+k/6]-63) >> (5-k%6)) & 1) {
                a[u] |= bit(v);
                a[v] |= bit(u);
                ++m;
            }
        }
        Bits seen = 1;
        for (Bits todo=1; todo; ) {
            int v = one(todo);
            todo = (todo & (todo-1)) | (a[v] & ~seen);
            seen |= a[v];
        }
        if (seen != all) throw std::invalid_argument("disconnected graph");
        // Histogram implements the sorted-degree prefix, including ties.
        std::array<int,max_n> hist{};
        for (int v=0; v<n; ++v) ++hist[pop(a[v])];
        int money=m;
        for (int d=1; d<n; ++d) {
            int k0 = std::min(hist[d],money/d);
            affordable += k0;
            money -= d*k0;
            if (k0 != hist[d]) break;
        }
    }

    bool fits(Bits left, int k) const {
        // Exhaustive branching. An uncovered vertex requires a neighbour.
        if (!left) return true;
        if (!k) return false;
        int x = one(left);
        for (Bits s=left & (left-1); s; s &= s-1)
            if (pop(a[one(s)]) < pop(a[x])) x = one(s);
        for (Bits y=a[x]; y; y &= y-1)
            if (fits(left & ~a[one(y)], k-1)) return true;
        return false;
    }

    bool theta(Bits high) const {
        int u=one(high), v=one(high & (high-1));
        if (pop(a[u]) != 3 || pop(a[v]) != 3) return false;
        for (Bits s=a[u]; s; s &= s-1) {
            int last=u, x=one(s), len=1;
            while (pop(a[x]) == 2) {
                int y=one(a[x] & ~bit(last));
                last=x; x=y; ++len;
            }
            if (x != v || len%4 != 1) return false;
        }
        return true;
    }

    static bool marked(const Matrix &t, Bits vertices) {
        // An implementation independent of Python's forced-bit propagation.
        // Greedily form an open packing on the tree and test its marks.
        int root=one(vertices);
        std::array<int,max_n> order{}, parent{};
        order[0]=root;
        Bits seen=bit(root);
        int end=1;
        for (int i=0; i<end; ++i) {
            int v=order[i];
            for (Bits s=t[v] & ~seen; s; s &= s-1) {
                int x=one(s);
                order[end++]=x; parent[x]=v; seen |= bit(x);
            }
        }
        if (seen != vertices) throw std::logic_error("disconnected reduction");
        Bits uncovered=vertices, p=0;
        for (int i=end-1; i>=0; --i) {
            int v=order[i];
            if (!(uncovered & bit(v))) continue;
            int w=v==root ? one(t[v]) : parent[v];
            p |= bit(v);
            uncovered &= ~t[w];
        }
        for (Bits s=vertices; s; s &= s-1) {
            int v=one(s), d=pop(t[v]);
            if (pop(t[v] & p) != 1) return false;
            if (d == 1 && !(p & bit(v))) return false;
            if (d >= 3 && (p & bit(v))) return false;
        }
        return true;
    }

    Family structure() const {
        const int cycles=m-n+1;
        if (cycles>2 && 4*cycles>n-3) return OTHER;
        Bits two=0, high=0;
        for (int v=0; v<n; ++v) {
            if (pop(a[v])==2) two |= bit(v);
            if (pop(a[v])>2) high |= bit(v);
        }
        if (two==all) return n%4 ? CYCLE : OTHER;
        if (pop(high)==2 && (two|high)==all && theta(high)) return THETA;
        if (4*cycles>n-3) return OTHER;
        Matrix t=a;
        Bits vertices=all;
        int pendant=0;
        // Components induced by degree-two vertices are paths. Each one
        // returning to a single vertex outside the component is a cycle.
        for (Bits left=two; left; ) {
            Bits group=0, ends=0;
            for (Bits todo=bit(one(left)); todo; ) {
                int x=one(todo);
                group |= bit(x);
                todo=(todo & (todo-1)) | (a[x] & two & ~group);
                ends |= a[x] & ~two;
            }
            left &= ~group;
            if (pop(ends) != 1) continue;
            if ((pop(group)+1)%4 != 2) return OTHER;
            ++pendant;
            int v=one(ends), leaf=one(group);
            t[v]=(t[v] & ~group) | bit(leaf); t[leaf]=bit(v);
            vertices &= ~(group & ~bit(leaf));
        }
        if (pendant != cycles || !marked(t,vertices)) return OTHER;
        return pendant ? DECORATED : TREE;
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::array<std::array<Count,5>,max_n+1> rows{};
    std::string line;
    Count total=0;
    while (std::getline(std::cin,line)) {
        if (!line.empty() && line.back()=='\r') line.pop_back();
        if (line.empty() || line==">>graph6<<") continue;
        try {
            Graph g(line);
            Family f=g.structure();
            bool exceptional=!g.fits(g.all,g.affordable);
            if (exceptional != (f != OTHER))
                throw std::logic_error("structure and direct test disagree");
            if (exceptional && !g.fits(g.all,g.affordable+1))
                throw std::logic_error("extra one does not suffice");
            ++rows[g.n][f]; ++total;
        } catch (const std::exception &e) {
            std::cerr << "Failure at " << line << " (" << e.what() << ")\n";
            return 1;
        }
    }
    if (std::cin.bad() || !total) return 2;
    std::cout << "n,graphs,within_budget,cycle,theta,tree,decorated_tree\n";
    for (int n=3; n<=max_n; ++n) {
        Count count=0;
        for (auto c : rows[n]) count+=c;
        if (!count) continue;
        std::cout << n << ',' << count;
        for (auto c : rows[n]) std::cout << ',' << c;
        std::cout << '\n';
    }
}
