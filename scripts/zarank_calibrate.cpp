#include <bits/stdc++.h>
using namespace std;

struct Display {
    int m, n;
    vector<int> singletons;            // cell indices r*n + c
    vector<pair<int, int>> pairs;      // unordered pairs of distinct cells
};

struct RWResult {
    bool pass_rw3plus = false;
    bool rw3plus_all_id = false;
    int rw3plus_id_count = 0;
    int rw3plus_orth_pairs = 0;

    bool pass_rw3signed = false;
    bool rw3signed_all_id = false;
    int rw3signed_id_count = 0;
    int rw3signed_rounds = 0;
    int final_ungrounded_odd_comps = 0;
    int final_ungrounded_bip_comps = 0;
    vector<int> ungrounded_odd_sizes;
    vector<int> ungrounded_bip_sizes;
};

RWResult evaluate_display(const Display &disp) {
    RWResult res;
    int m = disp.m, n = disp.n;
    int MN = m * n;
    vector<int> occ(MN, 0);
    vector<int> partner(MN, -1);
    vector<int> pair_of_cell(MN, -1);

    for (int a : disp.singletons) {
        assert(a >= 0 && a < MN && !occ[a]);
        occ[a] = 1;
    }
    int P = (int)disp.pairs.size();
    for (int i = 0; i < P; ++i) {
        auto [a, b] = disp.pairs[i];
        assert(a >= 0 && a < MN && b >= 0 && b < MN && a != b);
        assert(!occ[a] && !occ[b]);
        occ[a] = occ[b] = 1;
        partner[a] = b;
        partner[b] = a;
        pair_of_cell[a] = pair_of_cell[b] = i;
    }
    int N = (int)disp.singletons.size() + P;

    // Precompute genuine rectangles? For single evaluation, direct loops are super fast.
    // ==================== 1. RW3+ ====================
    {
        vector<int> cls(MN, -1);
        int num_cls = 0;
        for (int a = 0; a < MN; ++a) if (occ[a]) cls[a] = num_cls++;

        // Maintain orthogonality matrix on occupied cells (saturated via cls)
        // Since cls only merges a and partner[a], store rep[a] = min(a, b) if identified else a.
        vector<int> rep(MN, -1);
        for (int a = 0; a < MN; ++a) if (occ[a]) rep[a] = a;
        vector<uint8_t> pair_id(P, 0);
        // orth[u*MN + v] for representatives u, v
        vector<uint8_t> orth(MN * MN, 0);

        auto merge_pair = [&](int pid) -> bool {
            if (pair_id[pid]) return false;
            pair_id[pid] = 1;
            auto [a, b] = disp.pairs[pid];
            int ra = rep[a], rb = rep[b];
            if (ra == rb) return false;
            if (ra > rb) swap(ra, rb);
            rep[a] = rep[b] = ra;
            // Saturate orthogonality
            for (int c = 0; c < MN; ++c) {
                if (!occ[c] || rep[c] != c) continue;
                if (orth[rb * MN + c] && !orth[ra * MN + c]) {
                    orth[ra * MN + c] = orth[c * MN + ra] = 1;
                }
            }
            return true;
        };

        auto add_orth = [&](int a, int b) -> bool {
            int ra = rep[a], rb = rep[b];
            assert(ra != rb);
            if (!orth[ra * MN + rb]) {
                orth[ra * MN + rb] = orth[rb * MN + ra] = 1;
                return true;
            }
            return false;
        };

        // Line rule
        for (int r = 0; r < m; ++r) {
            for (int c1 = 0; c1 < n; ++c1) {
                int a = r * n + c1;
                if (!occ[a]) continue;
                for (int c2 = c1 + 1; c2 < n; ++c2) {
                    int b = r * n + c2;
                    if (!occ[b]) continue;
                    if (partner[a] == b) merge_pair(pair_of_cell[a]);
                    else add_orth(a, b);
                }
            }
        }
        for (int c = 0; c < n; ++c) {
            for (int r1 = 0; r1 < m; ++r1) {
                int a = r1 * n + c;
                if (!occ[a]) continue;
                for (int r2 = r1 + 1; r2 < m; ++r2) {
                    int b = r2 * n + c;
                    if (!occ[b]) continue;
                    if (partner[a] == b) merge_pair(pair_of_cell[a]);
                    else add_orth(a, b);
                }
            }
        }

        // Complementary-pair rule
        for (int r1 = 0; r1 < m; ++r1) {
            for (int r2 = r1 + 1; r2 < m; ++r2) {
                for (int c1 = 0; c1 < n; ++c1) {
                    for (int c2 = c1 + 1; c2 < n; ++c2) {
                        int p = r1 * n + c1, q = r2 * n + c2;
                        int u = r1 * n + c2, v = r2 * n + c1;
                        if (partner[p] == q && partner[u] == v) {
                            merge_pair(pair_of_cell[p]);
                            merge_pair(pair_of_cell[u]);
                        }
                    }
                }
            }
        }

        // Iterate rectangle transfers to fixed point
        bool changed = true;
        while (changed) {
            changed = false;
            for (int r1 = 0; r1 < m; ++r1) {
                for (int r2 = r1 + 1; r2 < m; ++r2) {
                    for (int c1 = 0; c1 < n; ++c1) {
                        for (int c2 = c1 + 1; c2 < n; ++c2) {
                            int p = r1 * n + c1, q = r2 * n + c2;
                            int u = r1 * n + c2, v = r2 * n + c1;
                            auto is_cert = [&](int x, int y) -> bool {
                                if (!occ[x] || !occ[y]) return true; // hole => delta=0 and inner prod=0
                                if (partner[x] == y) return rep[x] == rep[y];
                                return orth[rep[x] * MN + rep[y]] != 0;
                            };
                            bool c1_ok = is_cert(p, q);
                            bool c2_ok = is_cert(u, v);
                            if (c1_ok && !c2_ok && occ[u] && occ[v]) {
                                if (partner[u] == v) {
                                    if (merge_pair(pair_of_cell[u])) changed = true;
                                } else {
                                    if (add_orth(u, v)) changed = true;
                                }
                            }
                            if (c2_ok && !c1_ok && occ[p] && occ[q]) {
                                if (partner[p] == q) {
                                    if (merge_pair(pair_of_cell[p])) changed = true;
                                } else {
                                    if (add_orth(p, q)) changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }

        int id_cnt = 0;
        for (int i = 0; i < P; ++i) id_cnt += pair_id[i];
        res.rw3plus_id_count = id_cnt;
        res.rw3plus_all_id = (id_cnt == P);

        vector<int> reps;
        for (int a = 0; a < MN; ++a) if (occ[a] && rep[a] == a) reps.push_back(a);
        int orth_cnt = 0;
        int total_pairs_cls = (int)reps.size() * ((int)reps.size() - 1) / 2;
        for (size_t i = 0; i < reps.size(); ++i) {
            for (size_t j = i + 1; j < reps.size(); ++j) {
                if (orth[reps[i] * MN + reps[j]]) orth_cnt++;
            }
        }
        res.rw3plus_orth_pairs = orth_cnt;
        res.pass_rw3plus = (id_cnt == P && (int)reps.size() == N && orth_cnt == total_pairs_cls);
    }

    // ==================== 2. RW3± ====================
    {
        vector<uint8_t> pair_id(P, 0);
        int rounds = 0;
        while (true) {
            rounds++;
            // Build current class labels 0..C-1
            vector<int> cls(MN, -1);
            int C = 0;
            for (int a : disp.singletons) cls[a] = C++;
            for (int i = 0; i < P; ++i) {
                auto [a, b] = disp.pairs[i];
                if (pair_id[i]) {
                    cls[a] = cls[b] = C++;
                } else {
                    cls[a] = C++;
                    cls[b] = C++;
                }
            }

            int V = C * (C - 1) / 2;
            auto vid = [&](int x, int y) -> int {
                if (x > y) swap(x, y);
                // x*(C-1) - x*(x-1)/2 + (y - x - 1)
                return x * (2 * C - x - 1) / 2 + (y - x - 1);
            };

            vector<uint8_t> grounded(V, 0);
            vector<uint8_t> is_sel(V, 0);
            vector<int> sel_pair_idx(V, -1);
            for (int i = 0; i < P; ++i) {
                if (!pair_id[i]) {
                    auto [a, b] = disp.pairs[i];
                    int v = vid(cls[a], cls[b]);
                    is_sel[v] = 1;
                    sel_pair_idx[v] = i;
                }
            }

            // Line grounds
            for (int r = 0; r < m; ++r) {
                for (int c1 = 0; c1 < n; ++c1) {
                    int a = r * n + c1;
                    if (!occ[a]) continue;
                    for (int c2 = c1 + 1; c2 < n; ++c2) {
                        int b = r * n + c2;
                        if (!occ[b]) continue;
                        if (cls[a] != cls[b]) grounded[vid(cls[a], cls[b])] = 1;
                    }
                }
            }
            for (int c = 0; c < n; ++c) {
                for (int r1 = 0; r1 < m; ++r1) {
                    int a = r1 * n + c;
                    if (!occ[a]) continue;
                    for (int r2 = r1 + 1; r2 < m; ++r2) {
                        int b = r2 * n + c;
                        if (!occ[b]) continue;
                        if (cls[a] != cls[b]) grounded[vid(cls[a], cls[b])] = 1;
                    }
                }
            }

            // Rectangle grounds & sign-reversing edges
            vector<vector<int>> adj(V);
            for (int r1 = 0; r1 < m; ++r1) {
                for (int r2 = r1 + 1; r2 < m; ++r2) {
                    for (int c1 = 0; c1 < n; ++c1) {
                        for (int c2 = c1 + 1; c2 < n; ++c2) {
                            int p = r1 * n + c1, q = r2 * n + c2;
                            int u = r1 * n + c2, v = r2 * n + c1;
                            bool d1_active = occ[p] && occ[q] && (cls[p] != cls[q]);
                            bool d2_active = occ[u] && occ[v] && (cls[u] != cls[v]);
                            if (d1_active && d2_active) {
                                int v1 = vid(cls[p], cls[q]);
                                int v2 = vid(cls[u], cls[v]);
                                adj[v1].push_back(v2);
                                adj[v2].push_back(v1);
                            } else if (d1_active && !d2_active) {
                                grounded[vid(cls[p], cls[q])] = 1;
                            } else if (!d1_active && d2_active) {
                                grounded[vid(cls[u], cls[v])] = 1;
                            }
                        }
                    }
                }
            }

            // BFS connected components & 2-coloring
            vector<int8_t> color(V, -1);
            vector<uint8_t> forced(V, 0);
            vector<int> qbuf;
            qbuf.reserve(V);

            int ungrounded_odd = 0, ungrounded_bip = 0;
            vector<int> odd_sizes, bip_sizes;

            for (int s = 0; s < V; ++s) {
                if (color[s] != -1) continue;
                qbuf.clear();
                qbuf.push_back(s);
                color[s] = 0;
                bool has_ground = false;
                bool has_odd = false;
                bool has_sel0 = false, has_sel1 = false;
                for (size_t qi = 0; qi < qbuf.size(); ++qi) {
                    int x = qbuf[qi];
                    if (grounded[x]) has_ground = true;
                    if (is_sel[x]) {
                        if (color[x] == 0) has_sel0 = true;
                        else has_sel1 = true;
                    }
                    for (int y : adj[x]) {
                        if (color[y] == -1) {
                            color[y] = 1 - color[x];
                            qbuf.push_back(y);
                        } else if (color[y] == color[x]) {
                            has_odd = true;
                        }
                    }
                }
                bool comp_forced = has_ground || has_odd || (has_sel0 && has_sel1);
                if (comp_forced) {
                    for (int x : qbuf) forced[x] = 1;
                }
                if (!has_ground) {
                    if (has_odd) {
                        ungrounded_odd++;
                        odd_sizes.push_back((int)qbuf.size());
                    } else {
                        ungrounded_bip++;
                        bip_sizes.push_back((int)qbuf.size());
                    }
                }
            }

            // Check newly identified pairs
            int newly_id = 0;
            for (int i = 0; i < P; ++i) {
                if (!pair_id[i]) {
                    auto [a, b] = disp.pairs[i];
                    int v = vid(cls[a], cls[b]);
                    if (forced[v]) {
                        pair_id[i] = 1;
                        newly_id++;
                    }
                }
            }

            if (newly_id == 0) {
                int id_cnt = 0;
                for (int i = 0; i < P; ++i) id_cnt += pair_id[i];
                res.rw3signed_id_count = id_cnt;
                res.rw3signed_all_id = (id_cnt == P);
                res.rw3signed_rounds = rounds;
                bool all_forced = true;
                for (int v = 0; v < V; ++v) if (!forced[v]) { all_forced = false; break; }
                res.pass_rw3signed = (id_cnt == P && all_forced);
                res.final_ungrounded_odd_comps = ungrounded_odd;
                res.final_ungrounded_bip_comps = ungrounded_bip;
                sort(odd_sizes.begin(), odd_sizes.end());
                sort(bip_sizes.begin(), bip_sizes.end());
                res.ungrounded_odd_sizes = odd_sizes;
                res.ungrounded_bip_sizes = bip_sizes;
                break;
            }
        }
    }

    return res;
}

void print_res(const string &name, const RWResult &r, int P) {
    cout << "=== " << name << " (|D|=" << P << ") ===\n";
    cout << "  RW3+:  pass=" << r.pass_rw3plus << " all_id=" << r.rw3plus_all_id
         << " (" << r.rw3plus_id_count << "/" << P << ") orth=" << r.rw3plus_orth_pairs << "\n";
    cout << "  RW3+-: pass=" << r.pass_rw3signed << " all_id=" << r.rw3signed_all_id
         << " (" << r.rw3signed_id_count << "/" << P << ") rounds=" << r.rw3signed_rounds
         << " ungrounded_odd=" << r.final_ungrounded_odd_comps << " [";
    for (size_t i = 0; i < r.ungrounded_odd_sizes.size(); ++i) {
        if (i) cout << ",";
        cout << r.ungrounded_odd_sizes[i];
    }
    cout << "] ungrounded_bip=" << r.final_ungrounded_bip_comps << "\n";
}

int main() {
    // 1. 16x4 signed-only (2610.05442 Prop 5.7)
    {
        Display d;
        d.m = 16; d.n = 4;
        vector<vector<int>> rows = {
            {0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3},
            {2}, {2}, {3}, {3}, {3}, {3}, {3}, {3}, {3}, {3}
        };
        for (int r = 0; r < 16; ++r)
            for (int c : rows[r]) d.singletons.push_back(r * 4 + c);
        d.pairs = {
            {2,3}, {5,60}, {7,49}, {9,62}, {10,57}, {12,21}, {15,29},
            {16,50}, {18,61}, {24,31}, {25,48}, {27,28}, {32,38}, {33,40},
            {34,36}, {37,46}, {41,56}, {44,45}, {20,54}, {42,52}, {53,58}
        };
        auto r1 = evaluate_display(d);
        print_res("16x4 Prop 5.7 (signed-only)", r1, d.pairs.size());
        assert(!r1.pass_rw3plus && r1.rw3plus_all_id);
        assert(r1.pass_rw3signed);
        assert(r1.ungrounded_odd_sizes == vector<int>({3, 5, 13}));

        // 2. 16x4 recursive swap (2610.05442 line 1003)
        d.pairs[18] = {20, 42};
        d.pairs[19] = {52, 58};
        d.pairs[20] = {53, 54};
        auto r2 = evaluate_display(d);
        print_res("16x4 Prop 5.7 swapped (RW3+)", r2, d.pairs.size());
        assert(r2.pass_rw3plus && r2.pass_rw3signed);
    }

    // 3. 9x5 N=31 H=1 (2610.05442 Prop 9.6)
    {
        Display d;
        d.m = 9; d.n = 5;
        vector<vector<string>> grid = {
            {"*","*","1","4","5"},
            {"*","3","*","7","4"},
            {"*","1","2","*","9"},
            {"*","6","8","12","*"},
            {"9","*","*","12","10"},
            {"11","*","13","*","2"},
            {"13","*","11","8","*"},
            {"10","5","*","*","o"},
            {"6","7","*","3","*"}
        };
        map<string, vector<int>> mp;
        for (int r = 0; r < 9; ++r) {
            for (int c = 0; c < 5; ++c) {
                if (grid[r][c] == "*") d.singletons.push_back(r * 5 + c);
                else if (grid[r][c] != "o") mp[grid[r][c]].push_back(r * 5 + c);
            }
        }
        for (auto &[k, v] : mp) {
            assert(v.size() == 2);
            d.pairs.push_back({v[0], v[1]});
        }
        auto r = evaluate_display(d);
        print_res("9x5 Prop 9.6 (RW3+)", r, d.pairs.size());
        assert(r.pass_rw3plus && r.pass_rw3signed);
    }

    // 4. 7x5 fixed-base gap (2610.05442 Prop 9.8 Fig 1)
    {
        auto parse7x5 = [](const vector<vector<string>> &grid) {
            Display d; d.m = 7; d.n = 5;
            map<string, vector<int>> mp;
            for (int r = 0; r < 7; ++r)
                for (int c = 0; c < 5; ++c) {
                    if (grid[r][c] == "*") d.singletons.push_back(r * 5 + c);
                    else if (grid[r][c] != "o") mp[grid[r][c]].push_back(r * 5 + c);
                }
            for (auto &[k, v] : mp) { assert(v.size() == 2); d.pairs.push_back({v[0], v[1]}); }
            return d;
        };
        auto dL = parse7x5({
            {"*","*","*","6","o"},
            {"*","o","7","*","*"},
            {"o","*","o","*","5"},
            {"5","*","4","1","*"},
            {"3","7","*","*","6"},
            {"4","1","*","2","*"},
            {"2","*","8","8","3"}
        });
        auto dR = parse7x5({
            {"*","*","*","7","o"},
            {"*","1","3","*","*"},
            {"3","*","4","*","7"},
            {"o","*","6","5","*"},
            {"5","2","*","*","1"},
            {"6","8","*","8","*"},
            {"2","*","9","9","4"}
        });
        auto rL = evaluate_display(dL);
        auto rR = evaluate_display(dR);
        print_res("7x5 Prop 9.8 Left (8 pairs, RW3+)", rL, dL.pairs.size());
        print_res("7x5 Prop 9.8 Right (9 pairs, RW3+- only)", rR, dR.pairs.size());
        assert(rL.pass_rw3plus && rL.pass_rw3signed);
        assert(!rR.pass_rw3plus && rR.pass_rw3signed);
    }

    // 5. 15x6 cyclic N=60 H=0 (2609.20071 Fig 1)
    {
        Display d; d.m = 15; d.n = 6;
        // 3 rows per i in 0..4: R_i (row 3*i), S_i (row 3*i+1), T_i (row 3*i+2)
        // Cols 0..4 mod 5, col 5 = inf
        map<string, vector<int>> mp;
        auto put = [&](int r, int c, const string &lbl) {
            if (lbl == "*") d.singletons.push_back(r * 6 + c);
            else mp[lbl].push_back(r * 6 + c);
        };
        for (int i = 0; i < 5; ++i) {
            int ip1 = (i + 1) % 5, ip2 = (i + 2) % 5, ip3 = (i + 3) % 5, ip4 = (i + 4) % 5;
            // R_i
            put(3*i, i, "*");
            put(3*i, ip1, "Q" + to_string(ip1));
            put(3*i, ip2, "P" + to_string(ip1));
            put(3*i, ip3, "D" + to_string(i));
            put(3*i, ip4, "D" + to_string(i));
            put(3*i, 5, "*");
            // S_i
            put(3*i+1, i, "C" + to_string(i));
            put(3*i+1, ip1, "*");
            put(3*i+1, ip2, "C" + to_string(i));
            put(3*i+1, ip3, "B" + to_string(i));
            put(3*i+1, ip4, "*");
            put(3*i+1, 5, "A" + to_string(i));
            // T_i
            put(3*i+2, i, "P" + to_string(i));
            put(3*i+2, ip1, "Q" + to_string(i));
            put(3*i+2, ip2, "*");
            put(3*i+2, ip3, "*");
            put(3*i+2, ip4, "A" + to_string(ip1));
            put(3*i+2, 5, "B" + to_string(ip1));
        }
        for (auto &[k, v] : mp) { assert(v.size() == 2); d.pairs.push_back({v[0], v[1]}); }
        auto r = evaluate_display(d);
        print_res("15x6 Fig 1 (2609.20071)", r, d.pairs.size());
        // Check what 2609.20071 says: 15x6 passes RW3+- and wait: does it pass RW3+? Let's see!
    }

    cout << "\nALL CALIBRATION CHECKS PASSED!\n";
    return 0;
}
