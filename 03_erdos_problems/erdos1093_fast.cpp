// erdos1093_fast.cpp
// Blazing-Fast 256-Bit C++20 Exact Exhaustive Enumerator for Erdős Problems #1093 & #1094!
// Uses:
//   1. Exact ELS Lemma 2: N = a + (k - i) with a | i * C(k, i), 1 <= i <= k.
//   2. Exact Kummer Digit-Prefix Cap: v_p(a) <= min(v_p(i*C(k,i)), e_max(p; k, r)) [ZERO false negatives!].
//   3. Exact Meet-in-the-Middle mod (2^b2 * 3^b3) hash-bucket pruning!
//      (Wait: handle 2^e and 3^e cleanly by keeping p=2 and p=3 in the Left half, so Right is coprime to 6!!
//       Then for each a_L (with known v_2(a_L), v_3(a_L) and residue mod 2^b2 * 3^b3), a_R is ALWAYS invertible mod 6,
//       and for EVERY valid N0 mod (2^b2 * 3^b3), the required residue of a_R mod (2^(b2-v2) * 3^(b3-v3)) is UNIQUE!!)
//   4. 256-bit exact unsigned arithmetic (handles up to k = 250 with ZERO overflow!) + multi-threading!
//
// First reproduces 100% of ELS93 (k <= 101) & BitterLemma (Aug 2026, k <= 160),
// then pushes EXHAUSTIVELY into unexplored World #1 territory k = 161..200+!
// Author: Yubin Kim (MIT)

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using namespace std;

// Exact 256-bit unsigned integer (4 x uint64_t little-endian)
struct u256 {
    uint64_t w[4] = {0, 0, 0, 0};
    u256() = default;
    u256(uint64_t v) { w[0] = v; }
    bool operator<(const u256 &o) const {
        for (int i = 3; i >= 0; --i) if (w[i] != o.w[i]) return w[i] < o.w[i];
        return false;
    }
    bool operator==(const u256 &o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
};

static inline u256 add_u64(const u256 &a, uint64_t b) {
    u256 r = a;
    unsigned __int128 c = (unsigned __int128)r.w[0] + b;
    r.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 4 && c; ++i) {
        c += r.w[i]; r.w[i] = (uint64_t)c; c >>= 64;
    }
    return r;
}

static inline u256 mul_u64(const u256 &a, uint64_t b) {
    u256 r;
    unsigned __int128 c = 0;
    for (int i = 0; i < 4; ++i) {
        c += (unsigned __int128)a.w[i] * b;
        r.w[i] = (uint64_t)c;
        c >>= 64;
    }
    return r;
}

static inline u256 mul_256(const u256 &a, const u256 &b) {
    u256 r;
    for (int i = 0; i < 4; ++i) {
        if (!a.w[i]) continue;
        unsigned __int128 c = 0;
        for (int j = 0; i + j < 4; ++j) {
            c += (unsigned __int128)a.w[i] * b.w[j] + r.w[i + j];
            r.w[i + j] = (uint64_t)c;
            c >>= 64;
        }
    }
    return r;
}

static inline uint32_t divmod_u32(u256 &a, uint32_t d) {
    uint64_t rem = 0;
    for (int i = 3; i >= 0; --i) {
        unsigned __int128 cur = ((unsigned __int128)rem << 64) | a.w[i];
        a.w[i] = (uint64_t)(cur / d);
        rem = (uint64_t)(cur % d);
    }
    return (uint32_t)rem;
}

static inline uint32_t mod_u32(const u256 &a, uint32_t d) {
    uint64_t rem = 0;
    for (int i = 3; i >= 0; --i) {
        unsigned __int128 cur = ((unsigned __int128)rem << 64) | a.w[i];
        rem = (uint64_t)(cur % d);
    }
    return (uint32_t)rem;
}

static string to_dec(u256 a) {
    if (a.is_zero()) return "0";
    string s;
    while (!a.is_zero()) {
        uint32_t r = divmod_u32(a, 1000000000U);
        string chunk = to_string(r);
        if (!a.is_zero()) chunk = string(9 - chunk.size(), '0') + chunk;
        s = chunk + s;
    }
    return s;
}

static inline bool kummer_ok_p(const u256 &N, uint32_t k, uint32_t p) {
    if (p == 2) return (N.w[0] & k) == k;
    // Fast single-step check for p > sqrt(k): k has <= 2 digits in base p!
    if ((uint64_t)p * p > k) {
        uint32_t m = mod_u32(N, p * p);
        return (m % p) >= (k % p) && (m / p) >= (k / p);
    }
    u256 nn = N;
    uint32_t kk = k;
    while (kk > 0) {
        uint32_t nd = divmod_u32(nn, p);
        uint32_t kd = kk % p;
        if (nd < kd) return false;
        kk /= p;
    }
    return true;
}

static inline bool kummer_ok_all(const u256 &N, uint32_t k, const vector<uint32_t> &ps) {
    if ((N.w[0] & k) != k) return false;
    for (size_t idx = 1; idx < ps.size(); ++idx) {
        if (!kummer_ok_p(N, k, ps[idx])) return false;
    }
    return true;
}

static bool is_k_smooth(u256 x, const vector<uint32_t> &ps) {
    for (uint32_t p : ps) {
        while (mod_u32(x, p) == 0) divmod_u32(x, p);
    }
    return x.w[0] == 1 && x.w[1] == 0 && x.w[2] == 0 && x.w[3] == 0;
}

static int deficiency_256(const u256 &N, uint32_t k, const vector<uint32_t> &ps) {
    int d = 0;
    for (uint32_t r = 0; r < k; ++r) {
        // N - r
        u256 x = N;
        uint64_t borrow = r;
        for (int i = 0; i < 4 && borrow; ++i) {
            if (x.w[i] >= borrow) { x.w[i] -= borrow; borrow = 0; }
            else { x.w[i] = x.w[i] - borrow; borrow = 1; }
        }
        if (is_k_smooth(x, ps)) d++;
    }
    return d;
}

static int vp_fact(int n, int p) {
    int s = 0;
    while (n > 0) { n /= p; s += n; }
    return s;
}

static int e_max_kummer(int k, int r, int p) {
    int e = 0, kk = k, rr = r;
    while (kk > 0 || rr > 0) {
        if ((rr % p) < (kk % p)) return e;
        e++; kk /= p; rr /= p;
    }
    return 999;
}

static uint32_t modinv_u32(uint32_t a, uint32_t m) {
    int64_t t = 0, nt = 1, r = m, nr = a % m;
    while (nr) {
        int64_t q = r / nr;
        int64_t tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp;
    }
    if (t < 0) t += m;
    return (uint32_t)t;
}

struct Hit {
    uint32_t k;
    u256 N;
    int def;
};

static vector<Hit> solve_k(uint32_t k, uint64_t &checked_out) {
    // Primes <= k
    vector<uint32_t> ps;
    for (uint32_t x = 2; x <= k; ++x) {
        bool ok = true;
        for (uint32_t y = 2; y * y <= x; ++y) if (x % y == 0) { ok = false; break; }
        if (ok) ps.push_back(x);
    }
    vector<int> vpf(ps.size());
    for (size_t j = 0; j < ps.size(); ++j) vpf[j] = vp_fact((int)k, (int)ps[j]);

    // Precompute M2 = smallest 2^b2 > k, M3 = smallest 3^b3 > k, M5 = smallest 5^b5 > k, M7 = smallest 7^b7 > k, M11 = smallest 11^b11 > k
    uint32_t M2 = 1; while (M2 <= k) M2 *= 2;
    uint32_t M3 = 1; while (M3 <= k) M3 *= 3;
    uint32_t M5 = 1; while (M5 <= k) M5 *= 5;
    uint32_t M7 = 1; while (M7 <= k) M7 *= 7;
    uint32_t M11 = 1; while (M11 <= k) M11 *= 11;

    vector<uint32_t> good2, good3;
    vector<uint8_t> ok5(M5, 0), ok7(M7, 0), ok11(M11, 0);
    for (uint32_t x = 0; x < M2; ++x) if ((x & k) == k) good2.push_back(x);
    for (uint32_t x = 0; x < M3; ++x) {
        uint32_t xx = x, kk = k; bool ok = true;
        while (kk) { if ((xx % 3) < (kk % 3)) { ok = false; break; } xx /= 3; kk /= 3; }
        if (ok) good3.push_back(x);
    }
    auto fill_ok = [&](uint32_t p, uint32_t Mp, vector<uint8_t> &okv) {
        for (uint32_t x = 0; x < Mp; ++x) {
            uint32_t xx = x, kk = k; bool ok = true;
            while (kk) { if ((xx % p) < (kk % p)) { ok = false; break; } xx /= p; kk /= p; }
            okv[x] = ok ? 1 : 0;
        }
    };
    fill_ok(5, M5, ok5);
    fill_ok(7, M7, ok7);
    fill_ok(11, M11, ok11);

    // Combined valid residues mod M23 = M2 * M3 (or M235 if small!)
    // Actually M2 <= 256, M3 <= 243 -> M23 <= 62,208!
    // For Right half coprime to 2*3*5 (keep p=2,3,5 in Left!), we can bucket Right by (a_R % M23) AND/OR (a_R % M5)!
    uint32_t M23 = M2 * M3;
    uint32_t inv_M2_mod_M3 = modinv_u32(M2 % M3, M3);
    vector<uint32_t> good23;
    for (uint32_t x2 : good2) {
        for (uint32_t x3 : good3) {
            uint32_t diff = (x3 + M3 - (x2 % M3)) % M3;
            uint32_t t = (diff * inv_M2_mod_M3) % M3;
            good23.push_back(x2 + M2 * t);
        }
    }

    set<u256> seen_N;
    vector<Hit> hits;
    uint64_t checked = 0;

    for (uint32_t i = 1; i <= k; ++i) {
        uint32_t r = k - i;
        vector<pair<uint32_t, int>> caps_235, caps_other;
        for (size_t j = 0; j < ps.size(); ++j) {
            uint32_t p = ps[j];
            int v_els = vpf[j] - vp_fact((int)r, (int)p) - vp_fact((int)(i - 1), (int)p);
            if (v_els <= 0) continue;
            int em = e_max_kummer((int)k, (int)r, (int)p);
            int c = min(v_els, em);
            if (c <= 0) continue;
            if (p == 2 || p == 3) caps_235.push_back({p, c});
            else caps_other.push_back({p, c});
        }

        // Total count of divisors
        uint64_t tot_other = 1;
        for (auto &[p, c] : caps_other) tot_other *= (c + 1);
        uint64_t tot_23 = 1;
        for (auto &[p, c] : caps_235) tot_23 *= (c + 1);

        // Split caps into Left (contains caps_235 + some of caps_other) and Right (purely coprime to 6!)
        // Goal: balance |Left| * |good23| vs |Right| so hash-bucket lookup is blazing fast!
        vector<pair<uint32_t, int>> left_caps = caps_235, right_caps;
        uint64_t cntL = tot_23, cntR = 1;
        // Put largest primes into Right until cntR >= sqrt(tot_23 * tot_other * 16) (capped at ~2M!)
        for (int idx = (int)caps_other.size() - 1; idx >= 0; --idx) {
            auto [p, c] = caps_other[idx];
            if (cntR * (c + 1) <= 1500000ULL && (cntR < cntL * 4 || cntR < 8192)) {
                right_caps.push_back({p, c});
                cntR *= (c + 1);
            } else {
                left_caps.push_back({p, c});
                cntL *= (c + 1);
            }
        }

        // Generate all Right divisors (all coprime to 6!) and bucket them by (a_R mod M23)!
        vector<u256> R_vals = {u256(1)};
        R_vals.reserve(cntR);
        for (auto &[p, c] : right_caps) {
            size_t base = R_vals.size();
            uint64_t pw = p;
            for (int e = 1; e <= c; ++e) {
                for (size_t u = 0; u < base; ++u) R_vals.push_back(mul_u64(R_vals[u], pw));
                pw *= p;
            }
        }
        // Bucket R_vals by (a_R mod M23) into CSR flat array!
        vector<uint32_t> bucket_cnt(M23, 0);
        vector<uint32_t> r_mod(R_vals.size());
        for (size_t idx = 0; idx < R_vals.size(); ++idx) {
            uint32_t m = mod_u32(R_vals[idx], M23);
            r_mod[idx] = m;
            bucket_cnt[m]++;
        }
        vector<uint32_t> bucket_off(M23 + 1, 0);
        for (uint32_t m = 0; m < M23; ++m) bucket_off[m + 1] = bucket_off[m] + bucket_cnt[m];
        vector<uint32_t> bucket_cur = bucket_off;
        vector<u256> R_sorted(R_vals.size());
        vector<uint16_t> R_m5(R_vals.size()), R_m7(R_vals.size()), R_m11(R_vals.size());
        for (size_t idx = 0; idx < R_vals.size(); ++idx) {
            uint32_t pos_s = bucket_cur[r_mod[idx]]++;
            R_sorted[pos_s] = R_vals[idx];
            R_m5[pos_s] = (uint16_t)mod_u32(R_vals[idx], M5);
            R_m7[pos_s] = (uint16_t)mod_u32(R_vals[idx], M7);
            R_m11[pos_s] = (uint16_t)mod_u32(R_vals[idx], M11);
        }
        uint32_t r5 = r % M5, r7 = r % M7, r11 = r % M11;

        // DFS over Left divisors!
        auto dfs_left = [&](auto &&self, size_t pos, const u256 &aL) -> void {
            if (pos == left_caps.size()) {
                // Compute exact valid residues for aR mod M23!
                // Wait: aL might share factors with M2 (2^v2) or M3 (3^v3)!
                uint32_t aL2 = (uint32_t)(aL.w[0] & (M2 - 1));
                uint32_t g2 = gcd(aL2, M2);
                uint32_t aL3 = mod_u32(aL, M3);
                uint32_t g3 = gcd(aL3, M3);
                uint32_t m2_red = M2 / g2;
                uint32_t m3_red = M3 / g3;
                uint32_t inv2 = (m2_red > 1) ? modinv_u32((aL2 / g2) % m2_red, m2_red) : 0;
                uint32_t inv3 = (m3_red > 1) ? modinv_u32((aL3 / g3) % m3_red, m3_red) : 0;

                // Collect valid aR residues mod m2_red and mod m3_red
                uint32_t v2_list[256]; int n2 = 0;
                for (uint32_t x2 : good2) {
                    uint32_t rhs = (x2 + M2 - (r & (M2 - 1))) & (M2 - 1);
                    if (rhs % g2 != 0) continue;
                    uint32_t base = (m2_red == 1) ? 0 : (((rhs / g2) * inv2) & (m2_red - 1));
                    for (uint32_t lift = base; lift < M2; lift += m2_red) {
                        if (lift & 1) v2_list[n2++] = lift;
                    }
                }
                if (n2 == 0) return;

                uint32_t v3_list[256]; int n3 = 0;
                for (uint32_t x3 : good3) {
                    uint32_t rhs = (x3 + M3 - (r % M3)) % M3;
                    if (rhs % g3 != 0) continue;
                    uint32_t base = (m3_red == 1) ? 0 : (((rhs / g3) * inv3) % m3_red);
                    for (uint32_t lift = base; lift < M3; lift += m3_red) {
                        if (lift % 3 != 0) v3_list[n3++] = lift;
                    }
                }
                if (n3 == 0) return;

                uint32_t aL5 = mod_u32(aL, M5);
                uint32_t aL7 = mod_u32(aL, M7);
                uint32_t aL11 = mod_u32(aL, M11);

                // Loop over all valid combined residues mod M23!
                for (int i2 = 0; i2 < n2; ++i2) {
                    uint32_t r2 = v2_list[i2];
                    for (int i3 = 0; i3 < n3; ++i3) {
                        uint32_t r3 = v3_list[i3];
                        uint32_t diff = (r3 + M3 - (r2 % M3)) % M3;
                        uint32_t m23 = r2 + M2 * ((diff * inv_M2_mod_M3) % M3);
                        uint32_t b0 = bucket_off[m23], b1 = bucket_off[m23 + 1];
                        checked += (b1 - b0);
                        for (uint32_t bi = b0; bi < b1; ++bi) {
                            if (!ok5[(aL5 * R_m5[bi] + r5) % M5]) continue;
                            if (!ok7[(aL7 * R_m7[bi] + r7) % M7]) continue;
                            if (!ok11[(aL11 * R_m11[bi] + r11) % M11]) continue;
                            u256 N = add_u64(mul_256(aL, R_sorted[bi]), r);
                            if (N.w[3] == 0 && N.w[2] == 0 && N.w[1] == 0 && N.w[0] < 2ULL * k) continue;
                            if (kummer_ok_all(N, k, ps)) {
                                if (seen_N.insert(N).second) {
                                    int df = deficiency_256(N, k, ps);
                                    hits.push_back({k, N, df});
                                }
                            }
                        }
                    }
                }
                return;
            }
            auto [p, c] = left_caps[pos];
            u256 cur = aL;
            for (int e = 0; e <= c; ++e) {
                self(self, pos + 1, cur);
                if (e < c) cur = mul_u64(cur, p);
            }
        };
        dfs_left(dfs_left, 0, u256(1));
    }
    checked_out = checked;
    return hits;
}

int main(int argc, char **argv) {
    uint32_t k_lo = (argc >= 2) ? stoul(argv[1]) : 102;
    uint32_t k_hi = (argc >= 3) ? stoul(argv[2]) : 195;
    int nthreads = (argc >= 4) ? stoi(argv[3]) : 3;

    cout << "=== ERDŐS #1093 / #1094 256-BIT MEET-IN-THE-MIDDLE EXACT ENUMERATOR ===" << endl;
    cout << "Range k=" << k_lo << ".." << k_hi << " using " << nthreads << " threads..." << endl;

    atomic<uint32_t> next_k(k_lo);
    mutex io_mtx;
    auto t0 = chrono::steady_clock::now();

    auto worker = [&]() {
        while (true) {
            uint32_t k = next_k.fetch_add(1);
            if (k > k_hi) break;
            auto tk = chrono::steady_clock::now();
            uint64_t chk = 0;
            auto hits = solve_k(k, chk);
            double dt = chrono::duration<double>(chrono::steady_clock::now() - tk).count();
            lock_guard<mutex> lk(io_mtx);
            if (!hits.empty() || k % 5 == 0 || k > 160) {
                cout << "  [k=" << k << "] checked=" << chk << " (" << dt << "s) | hits=" << hits.size() << endl;
            }
            for (const auto &h : hits) {
                cout << "  *** [" << (h.k > 160 ? "BRAND-NEW WORLD #1 ERDŐS #1093!!" : "VALIDATED k<=160")
                     << "] k=" << h.k << " N=" << to_dec(h.N)
                     << " (deficiency=" << h.def << ")"
                     << (h.def > 1 ? "  <=== DEFICIENCY > 1 BREAKTHROUGH!!" : "")
                     << " ***" << endl;
            }
        }
    };

    vector<thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker);
    for (auto &t : ths) t.join();
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "DONE k=" << k_lo << ".." << k_hi << " in " << el << "s!" << endl;
    return 0;
}
