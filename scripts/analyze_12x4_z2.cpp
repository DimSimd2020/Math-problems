#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Exact analyzer for ACTUAL z_2(12, 4) in {32, 33}:
// Uses ONLY 100% rigorous ACTUAL-SOS necessary conditions:
// 1. Unary Theorem 5.1 (equivalent to RW3+ on 1 pair)
// 2. Row-deletion inequalities from Ouyang-Qi (2610.22875, Prop 16 & Thm 17):
//    z_2A(11,4)=29 => e_in(1)=0 (ZERO row-degenerate pairs!)
//    z_2A(10,4)=27 => e_in(2)<=2
//    z_2A(9,4)=24  => e_in(3)<=3
//    z_2A(8,4)=21  => e_in(4)<=4
//    z_2A(7,4)=19  => e_in(5)<=6
//    z_2A(6,4)=16  => e_in(6)<=7
//    z_2A(5,4)=13  => e_in(7)<=8
// 3. Exact quadratic-relation cuts (Theorem 5.4 & 5.5):
//    Whenever RW3+- identifies ALL pairs in a subset S and fails,
//    Gamma(S) has an ungrounded bipartite component => explicit f^T H f = 0 => ACTUALLY SOS REDUCIBLE!

struct FastEval12 {
    int m = 12, n = 4, MN = 48;
    vector<int> fixed_cells;
    uint64_t fixed_mask = 0;
    struct Rect { uint8_t p, q, u, v; };
    vector<Rect> rects;

    void init(const vector<int> &sing) {
        fixed_cells = sing;
        fixed_mask = 0;
        for (int a : sing) fixed_mask |= (1ULL << a);
        rects.clear();
        for (int r1 = 0; r1 < m; ++r1)
            for (int r2 = r1 + 1; r2 < m; ++r2)
                for (int c1 = 0; c1 < n; ++c1)
                    for (int c2 = c1 + 1; c2 < n; ++c2)
                        rects.push_back({
                            (uint8_t)(r1*n+c1), (uint8_t)(r2*n+c2),
                            (uint8_t)(r1*n+c2), (uint8_t)(r2*n+c1)
                        });
    }

    // Returns:
    //  1 = passes RW3+-
    //  0 = fails RW3+- AND all pairs identified (=> PROVABLY ACTUALLY SOS REDUCIBLE by Thm 5.4/5.5!)
    // -1 = fails RW3+- AND some pairs NOT identified (stall: needs actual SOS check!)
    int eval_signed(const vector<pair<int,int>> &pairs, int *out_unid = nullptr) const {
        uint64_t occ = fixed_mask;
        int P = (int)pairs.size();
        for (int i = 0; i < P; ++i)
            occ |= (1ULL << pairs[i].first) | (1ULL << pairs[i].second);

        constexpr int MAXV = 1200; // 48*47/2 = 1128
        int16_t par[MAXV];
        uint8_t pdist[MAXV];
        uint8_t flags[MAXV];

        uint32_t pair_id_mask = 0;
        int cls[48];

        auto find_root = [&](int x, uint8_t &p) -> int {
            int r = x;
            uint8_t tot = 0;
            while (par[r] != r) { tot ^= pdist[r]; r = par[r]; }
            int cur = x;
            uint8_t acc = tot;
            while (par[cur] != r) {
                int nxt = par[cur];
                uint8_t d = pdist[cur];
                par[cur] = r;
                pdist[cur] = acc;
                acc ^= d;
                cur = nxt;
            }
            p = tot;
            return r;
        };

        while (true) {
            int C = 0;
            memset(cls, -1, sizeof(cls));
            for (int a : fixed_cells) cls[a] = C++;
            for (int i = 0; i < P; ++i) {
                int a = pairs[i].first, b = pairs[i].second;
                if (pair_id_mask & (1U << i)) cls[a] = cls[b] = C++;
                else { cls[a] = C++; cls[b] = C++; }
            }
            int V = C * (C - 1) / 2;
            auto vid = [C](int x, int y) -> int {
                if (x > y) swap(x, y);
                return x * (2 * C - x - 1) / 2 + (y - x - 1);
            };
            for (int v = 0; v < V; ++v) { par[v] = (int16_t)v; pdist[v] = 0; flags[v] = 0; }
            int sel_v[20];
            for (int i = 0; i < P; ++i) {
                if (!(pair_id_mask & (1U << i))) {
                    int v = vid(cls[pairs[i].first], cls[pairs[i].second]);
                    sel_v[i] = v;
                    flags[v] |= 2;
                } else sel_v[i] = -1;
            }
            for (int r = 0; r < m; ++r) {
                int base = r * n;
                for (int c1 = 0; c1 < n; ++c1) {
                    int a = base + c1;
                    if (!((occ >> a) & 1)) continue;
                    int ca = cls[a];
                    for (int c2 = c1 + 1; c2 < n; ++c2) {
                        int b = base + c2;
                        if (!((occ >> b) & 1)) continue;
                        int cb = cls[b];
                        if (ca != cb) flags[vid(ca, cb)] |= 1;
                    }
                }
            }
            for (int c = 0; c < n; ++c) {
                for (int r1 = 0; r1 < m; ++r1) {
                    int a = r1 * n + c;
                    if (!((occ >> a) & 1)) continue;
                    int ca = cls[a];
                    for (int r2 = r1 + 1; r2 < m; ++r2) {
                        int b = r2 * n + c;
                        if (!((occ >> b) & 1)) continue;
                        int cb = cls[b];
                        if (ca != cb) flags[vid(ca, cb)] |= 1;
                    }
                }
            }
            for (const auto &rc : rects) {
                int p = rc.p, q = rc.q, u = rc.u, v = rc.v;
                bool a1 = ((occ >> p) & 1) && ((occ >> q) & 1) && (cls[p] != cls[q]);
                bool a2 = ((occ >> u) & 1) && ((occ >> v) & 1) && (cls[u] != cls[v]);
                if (a1 && a2) {
                    int v1 = vid(cls[p], cls[q]);
                    int v2 = vid(cls[u], cls[v]);
                    uint8_t p1, p2;
                    int r1 = find_root(v1, p1), r2 = find_root(v2, p2);
                    if (r1 == r2) {
                        if ((p1 ^ p2) == 0) flags[r1] |= 1;
                    } else {
                        uint8_t ep = p1 ^ p2 ^ 1;
                        par[r2] = (int16_t)r1;
                        pdist[r2] = ep;
                        uint8_t f2 = flags[r2];
                        uint8_t nf = (f2 & 1);
                        if (ep == 0) nf |= (f2 & 6);
                        else { if (f2 & 2) nf |= 4; if (f2 & 4) nf |= 2; }
                        flags[r1] |= nf;
                    }
                } else if (a1) {
                    uint8_t p1; flags[find_root(vid(cls[p], cls[q]), p1)] |= 1;
                } else if (a2) {
                    uint8_t p2; flags[find_root(vid(cls[u], cls[v]), p2)] |= 1;
                }
            }

            int newly = 0;
            for (int i = 0; i < P; ++i) {
                if (!(pair_id_mask & (1U << i))) {
                    uint8_t pp; int r = find_root(sel_v[i], pp);
                    uint8_t f = flags[r];
                    if ((f & 1) || ((f & 6) == 6)) {
                        pair_id_mask |= (1U << i);
                        newly++;
                    }
                }
            }
            if (newly == 0) {
                int id_cnt = __builtin_popcount(pair_id_mask);
                if (out_unid) *out_unid = P - id_cnt;
                if (id_cnt < P) return -1;
                for (int v = 0; v < V; ++v) {
                    if (par[v] == v) {
                        uint8_t f = flags[v];
                        if (!((f & 1) || ((f & 6) == 6))) return 0; // ALL ID, ungrounded bip => ACTUAL SOS REDUCIBLE!
                    }
                }
                return 1;
            }
        }
    }
};

struct Base12 {
    array<int, 4> mult;
    vector<int> singletons;
    vector<int> free_cells;
};

vector<Base12> gen_12x4_bases() {
    vector<Base12> out;
    for (int a0 = 0; a0 <= 6; ++a0)
      for (int a1 = a0; a1 <= 6 - a0; ++a1)
        for (int a2 = a1; a2 <= 6 - a0 - a1; ++a2) {
            int a3 = 6 - a0 - a1 - a2;
            if (a3 < a2) continue;
            Base12 bt;
            bt.mult = {a0, a1, a2, a3};
            vector<vector<int>> rows = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
            for (int c = 0; c < 4; ++c)
                for (int k = 0; k < bt.mult[c]; ++k)
                    rows.push_back({c});
            vector<uint8_t> is_f(48, 0);
            for (int r = 0; r < 12; ++r)
                for (int c : rows[r]) {
                    bt.singletons.push_back(r * 4 + c);
                    is_f[r * 4 + c] = 1;
                }
            for (int a = 0; a < 48; ++a) if (!is_f[a]) bt.free_cells.push_back(a);
            out.push_back(bt);
        }
    return out;
}

int main() {
    auto bases = gen_12x4_bases();
    cout << "12x4 bases: " << bases.size() << "\n";
    for (size_t bi = 0; bi < bases.size(); ++bi) {
        const auto &bt = bases[bi];
        FastEval12 fe; fe.init(bt.singletons);
        int F = (int)bt.free_cells.size(); // 30
        vector<pair<int,int>> cands;
        int row_deg_removed = 0;
        for (int i = 0; i < F; ++i)
            for (int j = i + 1; j < F; ++j) {
                int a = bt.free_cells[i], b = bt.free_cells[j];
                vector<pair<int,int>> one = {{a, b}};
                if (fe.eval_signed(one) == 1) {
                    if (a / 4 == b / 4) { row_deg_removed++; continue; } // e_in(1)=0!
                    cands.push_back({a, b});
                }
            }
        int C = (int)cands.size();
        int disj = 0, exact_sos_fail2 = 0, stall2 = 0;
        for (int i = 0; i < C; ++i) {
            for (int j = i + 1; j < C; ++j) {
                int a = cands[i].first, b = cands[i].second;
                int c = cands[j].first, d = cands[j].second;
                if (a == c || a == d || b == c || b == d) continue;
                disj++;
                int r = fe.eval_signed({cands[i], cands[j]});
                if (r == 0) exact_sos_fail2++;
                else if (r == -1) stall2++;
            }
        }
        cout << "Base #" << bi << " (" << bt.mult[0] << "," << bt.mult[1] << "," << bt.mult[2] << "," << bt.mult[3]
             << "): cands(no-rowdeg)=" << C << " (removed " << row_deg_removed << " row-deg)"
             << " | 2-pair exact_SOS_fail=" << exact_sos_fail2 << ", stall2=" << stall2 << " / " << disj << "\n";
    }
    return 0;
}
