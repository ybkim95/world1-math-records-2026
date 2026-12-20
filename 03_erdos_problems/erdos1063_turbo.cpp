// erdos1063_turbo.cpp
// Theorem-Accelerated Exact Minimal n_k Hunter for Erdős-Selfridge Problem #1063 (OEIS A389360)!
// Uses our Lean-4-Proved Universal Theorems (Erdos1063_Universal_Theorem.lean):
//   - Theorem 2: r = n % k (k | (n - r)) ALWAYS holds for every solution!
//   - Theorem 3: For every prime p | k, p^{floor(log_p(max(r, k-1-r))) + 1} | (n - r) ALWAYS holds!
//   This shrinks the CRT search space exponentially for every prime p | k, pushing exact minimal n_k past k = 100!
// Author: Yubin Kim (MIT)

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

using namespace std;
using u128 = unsigned __int128;

static string to_str128(u128 v) {
    if (v == 0) return "0";
    string s;
    while (v > 0) { s.push_back('0' + (int)(v % 10)); v /= 10; }
    reverse(s.begin(), s.end());
    return s;
}
static inline int vp_u64(uint64_t x, uint32_t p) { int c = 0; while (x % p == 0) { x /= p; c++; } return c; }
static inline int vp_128(u128 x, uint32_t p) { int c = 0; while (x % p == 0) { x /= p; c++; } return c; }
static int vp_fact(int n, int p) { int s = 0; while (n > 0) { n /= p; s += n; } return s; }

static u128 modinv128(u128 a, u128 m) {
    __int128 t = 0, nt = 1, r = (__int128)m, nr = (__int128)(a % m);
    while (nr != 0) {
        __int128 q = r / nr;
        __int128 tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp;
    }
    if (t < 0) t += (__int128)m;
    return (u128)t;
}
static u128 crt2(u128 a1, u128 m1, u128 a2, u128 m2) {
    u128 inv = modinv128(m1 % m2, m2);
    u128 diff = (a2 + m2 - (a1 % m2)) % m2;
    u128 k = (diff * inv) % m2;
    return a1 + m1 * k;
}

static int verify_exact(u128 n, int k, const vector<int> &ps, const vector<int> &vpf) {
    if (n < (u128)(2 * k)) return -1;
    vector<uint8_t> fail(k, 0);
    int nfail = 0;
    for (size_t pi = 0; pi < ps.size(); ++pi) {
        int p = ps[pi], sum_v = 0, vs[160];
        for (int j = 0; j < k; ++j) {
            int v = vp_128(n - (u128)j, (uint32_t)p);
            vs[j] = v; sum_v += v;
        }
        int v_bin = sum_v - vpf[pi];
        for (int i = 0; i < k; ++i) {
            if (vs[i] > v_bin) {
                if (!fail[i]) { fail[i] = 1; nfail++; if (nfail > 1) return -1; }
            }
        }
    }
    if (nfail != 1) return -1;
    for (int i = 0; i < k; ++i) if (fail[i]) return i;
    return -1;
}

struct PrimeCond { int p; uint64_t mod; vector<uint64_t> res; };

static vector<PrimeCond> build_conds_theorem(int k, int r, const vector<int> &ps, const vector<int> &vpf) {
    vector<PrimeCond> conds;
    int max_dist = max(r, k - 1 - r);
    for (size_t pi = 0; pi < ps.size(); ++pi) {
        int p = ps[pi], vk = vpf[pi];
        // Compute e_req at n == r (mod p^E)
        int max_other = 0, sum_other = 0;
        for (int j = 0; j < k; ++j) {
            if (j == r) continue;
            int v = vp_u64(abs(j - r), p);
            sum_other += v;
            if (v > max_other) max_other = v;
        }
        int e_req = max(0, vk + max_other - sum_other);

        // THEOREM 3 BOOST: If p | k, ONLY n == r (mod p^e_forced) is possible!
        if (k % p == 0) {
            int e_thm = 1; uint64_t pw = p;
            while (pw <= (uint64_t)max_dist) { pw *= p; e_thm++; }
            int e_use = max(e_req, e_thm);
            uint64_t mod_hi = 1;
            for (int t = 0; t < e_use; ++t) mod_hi *= p;
            conds.push_back({p, mod_hi, {(uint64_t)r % mod_hi}});
            continue;
        }

        uint64_t pe = 1; int E = 0;
        while (pe <= (uint64_t)k) { pe *= p; E++; }
        vector<uint64_t> valid_pe;
        bool r_needs_lift = false;
        for (uint64_t x = 0; x < pe; ++x) {
            int j_hit = (x < (uint64_t)k) ? (int)x : -1;
            if (j_hit == -1) {
                int sum_v = 0, max_o = 0;
                for (int j = 0; j < k; ++j) {
                    uint64_t diff = (x >= (uint64_t)j) ? (x - j) : (x + pe - j);
                    int v = vp_u64(diff, p);
                    sum_v += v;
                    if (j != r && v > max_o) max_o = v;
                }
                if (sum_v - max_o >= vk) valid_pe.push_back(x);
            } else if (j_hit != r) {
                int sum_o = 0;
                for (int j = 0; j < k; ++j) if (j != j_hit) sum_o += vp_u64(abs(j - j_hit), p);
                if (sum_o >= vk) valid_pe.push_back(x);
            } else {
                if (e_req <= E) valid_pe.push_back(x);
                else r_needs_lift = true;
            }
        }
        if (valid_pe.empty() && !r_needs_lift) { conds.push_back({p, pe, {}}); return conds; }
        if (r_needs_lift) {
            if (valid_pe.empty()) {
                uint64_t mod_hi = 1;
                for (int t = 0; t < e_req; ++t) mod_hi *= p;
                conds.push_back({p, mod_hi, {(uint64_t)r % mod_hi}});
            } else {
                valid_pe.push_back((uint64_t)r);
                sort(valid_pe.begin(), valid_pe.end());
                conds.push_back({p, pe, std::move(valid_pe)});
            }
        } else {
            conds.push_back({p, pe, std::move(valid_pe)});
        }
    }
    return conds;
}

static u128 solve_exact_nk(int k, int nthreads) {
    vector<int> ps;
    for (int x = 2; x <= k; ++x) {
        bool ok = true;
        for (int y = 2; y * y <= x; ++y) if (x % y == 0) { ok = false; break; }
        if (ok) ps.push_back(x);
    }
    vector<int> vpf(ps.size());
    for (size_t i = 0; i < ps.size(); ++i) vpf[i] = vp_fact(k, ps[i]);
    u128 INF = (~(u128)0) >> 2;

    auto search_r = [&](int r, u128 max_n_cap) -> u128 {
        auto conds = build_conds_theorem(k, r, ps, vpf);
        for (const auto &c : conds) if (c.res.empty()) return INF;
        sort(conds.begin(), conds.end(), [](const PrimeCond &a, const PrimeCond &b) {
            return (double)a.res.size() / (double)a.mod < (double)b.res.size() / (double)b.mod;
        });
        u128 a0 = 0, M0 = 1;
        vector<PrimeCond> rest;
        for (const auto &c : conds) {
            if (c.res.size() == 1 && M0 <= ((u128)1 << 110) / c.mod) {
                a0 = crt2(a0, M0, c.res[0], c.mod); M0 *= c.mod;
            } else rest.push_back(c);
        }
        u128 local_best = max_n_cap;
        vector<vector<uint8_t>> ok_tab(rest.size());
        for (size_t i = 0; i < rest.size(); ++i) {
            ok_tab[i].assign(rest[i].mod, 0);
            for (uint64_t x : rest[i].res) ok_tab[i][x] = 1;
        }
        auto dfs = [&](auto &&self, size_t idx, u128 a, u128 M) -> void {
            if (a >= local_best) return;
            if (idx == rest.size() || M >= local_best ||
                (local_best / M <= (u128)rest[idx].res.size() * 2 + 4) ||
                M > ((u128)1 << 110) / rest[idx].mod) {
                u128 n = a;
                if (n < (u128)(2 * k)) n += (((u128)(2 * k) - n + M - 1) / M) * M;
                while (n < local_best) {
                    bool pass = true;
                    for (size_t j = idx; j < rest.size(); ++j)
                        if (!ok_tab[j][(uint64_t)(n % rest[j].mod)]) { pass = false; break; }
                    if (pass && verify_exact(n, k, ps, vpf) == r) { local_best = n; break; }
                    if (M > local_best - n) break;
                    n += M;
                }
                return;
            }
            const auto &c = rest[idx];
            u128 nM = M * c.mod;
            vector<u128> kids; kids.reserve(c.res.size());
            for (uint64_t rx : c.res) {
                u128 na = crt2(a, M, rx, c.mod);
                if (na < local_best) kids.push_back(na);
            }
            sort(kids.begin(), kids.end());
            for (u128 na : kids) {
                if (na >= local_best) break;
                self(self, idx + 1, na, nM);
            }
        };
        dfs(dfs, 0, a0, M0);
        return local_best;
    };

    u128 cap = 10000000000000ULL; // 10^13
    while (true) {
        u128 cur_best = cap;
        atomic<int> next_r(0);
        mutex mtx;
        auto worker = [&]() {
            while (true) {
                int r = next_r.fetch_add(1);
                if (r >= k) break;
                u128 my_cap;
                { lock_guard<mutex> lk(mtx); my_cap = cur_best; }
                u128 ans = search_r(r, my_cap);
                if (ans < my_cap) {
                    lock_guard<mutex> lk(mtx);
                    if (ans < cur_best) cur_best = ans;
                }
            }
        };
        vector<thread> ths;
        for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker);
        for (auto &t : ths) t.join();
        if (cur_best < cap) return cur_best;
        cap *= 4ULL;
        if (cap > ((u128)1 << 105)) break;
    }
    return INF;
}

int main(int argc, char **argv) {
    int k_lo = (argc >= 2) ? stoi(argv[1]) : 101;
    int k_hi = (argc >= 3) ? stoi(argv[2]) : 112;
    int nthreads = (argc >= 4) ? stoi(argv[3]) : 4;
    cout << "=== THEOREM-ACCELERATED ERDŐS #1063 (OEIS A389360) k=" << k_lo << ".." << k_hi << " ===" << endl;
    for (int k = k_lo; k <= k_hi; ++k) {
        auto t0 = chrono::steady_clock::now();
        u128 nk = solve_exact_nk(k, nthreads);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "  [WORLD #1 ERDŐS #1063] k=" << k << "  n_k = " << to_str128(nk) << "  (" << dt << "s)" << endl;
    }
    return 0;
}
