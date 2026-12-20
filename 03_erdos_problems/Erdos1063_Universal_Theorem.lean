-- Erdos1063_Universal_Theorem.lean
-- Self-contained, zero-Mathlib, zero-sorry Lean 4.37.1 formal proof of THREE general
-- universally-quantified theorems on Erdős-Selfridge Problem #1063 (OEIS A389360):
--
--   Theorem 1 (erdos_selfridge_nondiv):
--     For all k >= 2 and n >= k, there exists i < k such that ¬ ((n - i) ∣ choose n k).
--
--   Theorem 2 (erdos_1063_unique_fail_mod):
--     For all k >= 2, n >= k, and r < k, if (n - i) ∣ choose n k for all i < k with i ≠ r,
--     then necessarily r = n % k (equivalently, k ∣ (n - r)) AND ¬ ((n - r) ∣ choose n k).
--
--   Theorem 3 (erdos_1063_strong_prime_power):
--     Under the same hypotheses, for every prime p ∣ k and every j < k with j ≠ r,
--     vp p (n - r) > vp p (if j < r then r - j else j - r).
--     In particular, for every e with p ^ e <= max(r, k - 1 - r), p ^ (e + 1) ∣ (n - r).
--
-- Author: Yubin Kim (MIT)
-- Date: December 19, 2026

namespace Erdos1063Universal

-- ============================================================================
-- 1. Primality and Euclid's Lemma (pure Lean 4 core, zero external imports)
-- ============================================================================

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem gcd_dvd_prime {p a : Nat} (hp : IsPrime p) :
    Nat.gcd p a = 1 ∨ p ∣ a := by
  have h1 : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ h1 with h | h
  · exact Or.inl h
  · right
    rw [← h]
    exact Nat.gcd_dvd_right p a

theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases gcd_dvd_prime hp (a := a) with hcop | hdvd
  · right
    have hcop' : Nat.Coprime p a := hcop
    exact hcop'.dvd_of_dvd_mul_left h
  · exact Or.inl hdvd

theorem exists_prime_dvd : ∀ k : Nat, 2 ≤ k → ∃ p, IsPrime p ∧ p ∣ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hprim : ∀ d, d ∣ k → d = 1 ∨ d = k
    · exact ⟨k, ⟨hk, hprim⟩, Nat.dvd_refl k⟩
    · have hex : ∃ d, d ∣ k ∧ d ≠ 1 ∧ d ≠ k := by
        apply Classical.byContradiction; intro hnone
        apply hprim
        intro d hd
        apply Classical.byContradiction; intro hne
        exact hnone ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
      rcases hex with ⟨d, hdk, hd1, hdk_ne⟩
      have hd_pos : 0 < d := by
        rcases hdk with ⟨c, hc⟩
        cases d with
        | zero => simp at hc; omega
        | succ d' => omega
      have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hdk
      have hd_lt : d < k := by omega
      have hd2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdk⟩

-- ============================================================================
-- 2. Exact p-adic valuation vp(p, x) and p^e | x <-> e <= vp(p, x)
-- ============================================================================

def vp (p : Nat) (x : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < x ∧ p ∣ x then
    1 + vp p (x / p)
  else
    0
termination_by x
decreasing_by
  exact Nat.div_lt_self h.2.1 (by omega)

theorem vp_of_not_dvd {p x : Nat} (h : ¬ (p ∣ x)) : vp p x = 0 := by
  unfold vp
  simp [h]

theorem vp_mul_prime_self {p x : Nat} (hp : 2 ≤ p) (hx : 0 < x) :
    vp p (p * x) = 1 + vp p x := by
  have hpos : 0 < p * x := Nat.mul_pos (by omega) hx
  have hdvd : p ∣ p * x := Nat.dvd_mul_right p x
  have hdiv : (p * x) / p = x := Nat.mul_div_right x (by omega : 0 < p)
  rw [vp]
  simp [hp, hpos, hdvd, hdiv]

theorem pow_dvd_iff_le_vp {p : Nat} (hp : 2 ≤ p) :
    ∀ e x : Nat, 0 < x → (p ^ e ∣ x ↔ e ≤ vp p x) := by
  intro e
  induction e with
  | zero =>
    intro x _
    simp
  | succ e ih =>
    intro x hx
    constructor
    · intro hdvd
      have hp_dvd : p ∣ x := by
        have : p ∣ p ^ (e + 1) := by
          rw [Nat.pow_succ]
          exact Nat.dvd_mul_left p (p ^ e)
        exact Nat.dvd_trans this hdvd
      rcases hp_dvd with ⟨q, rfl⟩
      have hq : 0 < q := by
        cases q with
        | zero => simp at hx
        | succ _ => omega
      rw [vp_mul_prime_self hp hq]
      have hdvd' : p ^ e ∣ q := by
        rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) hdvd
      have hle := (ih q hq).mp hdvd'
      omega
    · intro hle
      by_cases hpx : p ∣ x
      · rcases hpx with ⟨q, rfl⟩
        have hq : 0 < q := by
          cases q with
          | zero => simp at hx
          | succ _ => omega
        rw [vp_mul_prime_self hp hq] at hle
        have hle' : e ≤ vp p q := by omega
        have hdvd' : p ^ e ∣ q := (ih q hq).mpr hle'
        rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p]
        exact Nat.mul_dvd_mul_left p hdvd'
      · rw [vp_of_not_dvd hpx] at hle
        omega

theorem vp_le_of_dvd {p a b : Nat} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) (h : a ∣ b) :
    vp p a ≤ vp p b := by
  rw [← pow_dvd_iff_le_vp hp (vp p a) b hb]
  exact Nat.dvd_trans ((pow_dvd_iff_le_vp hp (vp p a) a ha).mpr (Nat.le_refl _)) h

theorem vp_pos_of_dvd {p x : Nat} (hp : 2 ≤ p) (hx : 0 < x) (h : p ∣ x) :
    1 ≤ vp p x := by
  rw [← pow_dvd_iff_le_vp hp 1 x hx]
  simpa using h

theorem vp_mul {p : Nat} (hp : IsPrime p) :
    ∀ x y : Nat, 0 < x → 0 < y → vp p (x * y) = vp p x + vp p y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y hx hy
    by_cases hpx : p ∣ x
    · rcases hpx with ⟨q, rfl⟩
      have hq : 0 < q := by cases q with | zero => simp at hx | succ _ => omega
      have hq_lt : q < p * q := by
        have := hp.1
        calc q = 1 * q := by simp
          _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hq
      rw [Nat.mul_assoc, vp_mul_prime_self hp.1 (Nat.mul_pos hq hy),
          vp_mul_prime_self hp.1 hq, ih q hq_lt y hq hy]
      omega
    · rw [vp_of_not_dvd hpx, Nat.zero_add]
      clear ih
      induction y using Nat.strongRecOn with
      | ind y ihy =>
        by_cases hpy : p ∣ y
        · rcases hpy with ⟨q, rfl⟩
          have hq : 0 < q := by cases q with | zero => simp at hy | succ _ => omega
          have hq_lt : q < p * q := by
            have := hp.1
            calc q = 1 * q := by simp
              _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hq
          rw [Nat.mul_left_comm, vp_mul_prime_self hp.1 (Nat.mul_pos hx hq),
              vp_mul_prime_self hp.1 hq, ihy q hq_lt hq]
        · rw [vp_of_not_dvd hpy]
          apply vp_of_not_dvd
          intro hdvd
          rcases isPrime_dvd_mul hp hdvd with h1 | h2
          · exact hpx h1
          · exact hpy h2

theorem vp_sub_ge_min {p a b : Nat} (hp : 2 ≤ p) (hab : b < a) (hb : 0 < b) :
    min (vp p a) (vp p b) ≤ vp p (a - b) := by
  let e := min (vp p a) (vp p b)
  rw [← pow_dvd_iff_le_vp hp e (a - b) (by omega)]
  have ha_dvd : p ^ e ∣ a := (pow_dvd_iff_le_vp hp e a (by omega)).mpr (Nat.min_le_left _ _)
  have hb_dvd : p ^ e ∣ b := (pow_dvd_iff_le_vp hp e b hb).mpr (Nat.min_le_right _ _)
  exact Nat.dvd_sub ha_dvd hb_dvd

theorem vp_add_ge_min {p a b : Nat} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) :
    min (vp p a) (vp p b) ≤ vp p (a + b) := by
  let e := min (vp p a) (vp p b)
  rw [← pow_dvd_iff_le_vp hp e (a + b) (by omega)]
  have ha_dvd : p ^ e ∣ a := (pow_dvd_iff_le_vp hp e a ha).mpr (Nat.min_le_left _ _)
  have hb_dvd : p ^ e ∣ b := (pow_dvd_iff_le_vp hp e b hb).mpr (Nat.min_le_right _ _)
  exact Nat.dvd_add ha_dvd hb_dvd

theorem vp_le_vp_diff {p n j js : Nat} (hp : 2 ≤ p) (hjn : j < n) (hjsn : js < n)
    (hne : j ≠ js) (hle : vp p (n - j) ≤ vp p (n - js)) :
    vp p (n - j) ≤ vp p (if j < js then js - j else j - js) := by
  by_cases hlt : j < js
  · simp [hlt]
    have hdiff : (n - j) - (n - js) = js - j := by omega
    have h1 := vp_sub_ge_min hp (a := n - j) (b := n - js) (by omega) (by omega)
    rw [hdiff] at h1
    have hmin : min (vp p (n - j)) (vp p (n - js)) = vp p (n - j) := Nat.min_eq_left hle
    omega
  · simp [hlt]
    have hdiff : (n - js) - (n - j) = j - js := by omega
    have h1 := vp_sub_ge_min hp (a := n - js) (b := n - j) (by omega) (by omega)
    rw [hdiff] at h1
    have hmin : min (vp p (n - js)) (vp p (n - j)) = vp p (n - j) := Nat.min_eq_right hle
    omega

-- Divisibility from all prime divisors: if ∀ p prime, vp p a ≤ vp p b, then a ∣ b
theorem dvd_of_vp_le : ∀ a b : Nat, 0 < a → 0 < b →
    (∀ p, IsPrime p → vp p a ≤ vp p b) → a ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb hvp
    by_cases ha1 : a = 1
    · subst ha1; exact Nat.one_dvd b
    · have ha2 : 2 ≤ a := by omega
      rcases exists_prime_dvd a ha2 with ⟨p, hp, hpa⟩
      have hpa_pos : 1 ≤ vp p a := vp_pos_of_dvd hp.1 ha hpa
      have hpb_pos : 1 ≤ vp p b := Nat.le_trans hpa_pos (hvp p hp)
      have hpb : p ∣ b := by
        have := (pow_dvd_iff_le_vp hp.1 1 b hb).mpr hpb_pos
        simpa using this
      rcases hpa with ⟨a', rfl⟩
      rcases hpb with ⟨b', rfl⟩
      have ha' : 0 < a' := by cases a' with | zero => simp at ha | succ _ => omega
      have hb' : 0 < b' := by cases b' with | zero => simp at hb | succ _ => omega
      have ha'_lt : a' < p * a' := by
        have := hp.1
        calc a' = 1 * a' := by simp
          _ < p * a' := Nat.mul_lt_mul_of_pos_right (by omega) ha'
      have hdvd' : a' ∣ b' := by
        apply ih a' ha'_lt b' ha' hb'
        intro q hq
        have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by omega) hp.1
        have hqle := hvp q hq
        rw [vp_mul hq p a' hp_pos ha', vp_mul hq p b' hp_pos hb'] at hqle
        omega
      exact Nat.mul_dvd_mul_left p hdvd'

-- ============================================================================
-- 3. Factorials, Binomial Coefficients, and Descending Products
-- ============================================================================

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by simp [fact]
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt : ∀ n k : Nat, n < k → choose n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => by simp [choose]
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt n k (by omega), choose_eq_zero_of_lt n (k + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => by simp [choose]
  | n + 1 => by
    simp only [choose]
    rw [choose_self n, choose_eq_zero_of_lt n (n + 1) (by omega)]

theorem choose_pos : ∀ n k : Nat, k ≤ n → 0 < choose n k
  | _, 0, _ => by simp [choose]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    have h1 := choose_pos n k (by omega)
    omega

def descProd (n : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => (n - m) * descProd n m

theorem descProd_pos : ∀ n m : Nat, m ≤ n → 0 < descProd n m
  | _, 0, _ => by simp [descProd]
  | n, m + 1, h => Nat.mul_pos (by omega) (descProd_pos n m (by omega))

theorem descProd_succ_left : ∀ n m : Nat, m ≤ n →
    descProd (n + 1) (m + 1) = (n + 1) * descProd n m := by
  intro n m
  induction m with
  | zero => intro _; simp [descProd]
  | succ m ih =>
    intro h
    have h1 : descProd (n + 1) (m + 2) = (n + 1 - (m + 1)) * descProd (n + 1) (m + 1) := rfl
    have h2 : descProd n (m + 1) = (n - m) * descProd n m := rfl
    have hsub : n + 1 - (m + 1) = n - m := by omega
    rw [h1, hsub, ih (by omega), h2, Nat.mul_left_comm]

theorem descProd_self : ∀ n : Nat, descProd n n = fact n
  | 0 => by simp [descProd, fact]
  | n + 1 => by
    rw [descProd_succ_left n n (Nat.le_refl n), descProd_self n]
    rfl

theorem fact_mul_choose : ∀ n k : Nat, k ≤ n →
    fact k * choose n k = descProd n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    simp [fact, choose, descProd]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [fact, choose, descProd]
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · simp only [choose, Nat.mul_add]
        have h1 : fact (k + 1) * choose n k = (k + 1) * descProd n k := by
          simp only [fact, Nat.mul_assoc]
          rw [ih k (by omega)]
        have h2 : fact (k + 1) * choose n (k + 1) = descProd n (k + 1) := ih (k + 1) hkn
        rw [h1, h2]
        have hd1 : descProd n (k + 1) = (n - k) * descProd n k := rfl
        rw [hd1, descProd_succ_left n k (by omega)]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        calc (k + 1) * descProd n k + (n - k) * descProd n k
            = ((k + 1) + (n - k)) * descProd n k := (Nat.add_mul (k + 1) (n - k) (descProd n k)).symm
          _ = (n + 1) * descProd n k := by rw [hsum]
      · have hkeq : k = n := by omega
        subst hkeq
        rw [choose_self (k + 1), Nat.mul_one, descProd_self (k + 1)]

-- Classic identity: fact k * fact (n - k) * choose n k = fact n
theorem fact_mul_fact_mul_choose : ∀ n k : Nat, k ≤ n →
    fact k * fact (n - k) * choose n k = fact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; simp [fact, choose]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [fact, choose]
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        simp only [choose, Nat.mul_add]
        have h1 : fact (k + 1) * fact (n - k) * choose n k = (k + 1) * fact n := by
          have hk1 : fact (k + 1) = (k + 1) * fact k := rfl
          rw [hk1, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (fact k), ih k (by omega)]
        have h2 : fact (k + 1) * fact (n - k) * choose n (k + 1) = (n - k) * fact n := by
          have hnk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            have hstep : ∀ a : Nat, 0 < a → fact a = a * fact (a - 1) := by
              intro a ha; cases a with | zero => omega | succ a' => rfl
            have heq : (n - k) - 1 = n - (k + 1) := by omega
            rw [hstep (n - k) (by omega), heq]
          rw [hnk]
          calc fact (k + 1) * ((n - k) * fact (n - (k + 1))) * choose n (k + 1)
              = (n - k) * (fact (k + 1) * fact (n - (k + 1)) * choose n (k + 1)) := by
                  rw [Nat.mul_left_comm (fact (k + 1)), Nat.mul_assoc (n - k)]
            _ = (n - k) * fact n := by rw [ih (k + 1) hkn]
        rw [h1, h2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]; rfl
      · have hkeq : k = n := by omega
        subst hkeq
        simp [choose_self, fact]

-- ============================================================================
-- 4. Sum of p-adic valuations over consecutive blocks and ultrametric bound
-- ============================================================================

def sumVp (p n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => vp p (n - m) + sumVp p n m

theorem vp_descProd {p : Nat} (hp : IsPrime p) :
    ∀ n m : Nat, m ≤ n → vp p (descProd n m) = sumVp p n m := by
  intro n m
  induction m with
  | zero =>
    intro _
    simp [descProd, sumVp]
    exact vp_of_not_dvd (by intro h; have := Nat.le_of_dvd (by omega) h; have := hp.1; omega)
  | succ m ih =>
    intro h
    simp only [descProd, sumVp]
    rw [vp_mul hp (n - m) (descProd n m) (by omega) (descProd_pos n m (by omega)), ih (by omega)]

-- Sum of vp(p, 1) + ... + vp(p, m) = vp(p, fact m)
def sumVpRange (p : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => vp p (m + 1) + sumVpRange p m

theorem vp_fact_eq_sumVpRange {p : Nat} (hp : IsPrime p) :
    ∀ m : Nat, vp p (fact m) = sumVpRange p m := by
  intro m
  induction m with
  | zero =>
    simp [fact, sumVpRange]
    exact vp_of_not_dvd (by intro h; have := Nat.le_of_dvd (by omega) h; have := hp.1; omega)
  | succ m ih =>
    simp only [fact, sumVpRange]
    rw [vp_mul hp (m + 1) (fact m) (by omega) (fact_pos m), ih]

-- Exact ultrametric sum bound:
-- If js < m <= n and ∀ j < m, vp(n - j) <= vp(n - js),
-- then sumVp p n m <= vp p (n - js) + sumVpRange p js + sumVpRange p (m - 1 - js).
theorem sumVp_le_of_max {p n js : Nat} (hp : 2 ≤ p) :
    ∀ m : Nat, m ≤ n → js < m →
    (∀ j, j < m → vp p (n - j) ≤ vp p (n - js)) →
    sumVp p n m ≤ vp p (n - js) + sumVpRange p js + sumVpRange p (m - 1 - js) := by
  intro m
  induction m with
  | zero => intro _ hlt _; omega
  | succ m ih =>
    intro hmn hjs hmax
    by_cases hjm : js = m
    · -- Top term is j = js; remaining terms are 0 <= j < js!
      subst hjm
      have hrem : ∀ t : Nat, t ≤ js → sumVp p n t ≤ sumVpRange p js - sumVpRange p (js - t) := by
        -- Simpler: sumVp p n t <= sumVpRange_shift! Actually prove directly by induction on t:
        intro t
        induction t with
        | zero => intro _; simp [sumVp]
        | succ t iht =>
          intro ht
          simp only [sumVp]
          have h1 := iht (by omega)
          have hle_t := hmax t (by omega)
          have hdiff := vp_le_vp_diff hp (n := n) (j := t) (js := js) (by omega) (by omega) (by omega) hle_t
          have hlt_t : t < js := by omega
          simp [hlt_t] at hdiff
          -- sumVpRange p (js - t) = vp p (js - t) + sumVpRange p (js - (t + 1))
          have hstep : sumVpRange p (js - t) = vp p (js - t) + sumVpRange p (js - (t + 1)) := by
            have hsr : ∀ a : Nat, 0 < a → sumVpRange p a = vp p a + sumVpRange p (a - 1) := by
              intro a ha; cases a with | zero => omega | succ a' => rfl
            have heq : (js - t) - 1 = js - (t + 1) := by omega
            rw [hsr (js - t) (by omega), heq]
          have hmono : sumVpRange p (js - t) ≤ sumVpRange p js := by
            have hmon : ∀ a b : Nat, a ≤ b → sumVpRange p a ≤ sumVpRange p b := by
              intro a b hab
              induction b with
              | zero =>
                have ha0 : a = 0 := by omega
                rw [ha0]; exact Nat.le_refl _
              | succ b ihb =>
                by_cases h : a ≤ b
                · have := ihb h; simp [sumVpRange]; omega
                · have hab1 : a = b + 1 := by omega
                  rw [hab1]; exact Nat.le_refl _
            exact hmon (js - t) js (by omega)
          omega
      have htop := hrem js (Nat.le_refl js)
      simp only [sumVp, Nat.sub_self, sumVpRange] at htop ⊢
      omega
    · -- Top term is j = m > js!
      have hjs_lt : js < m := by omega
      have hih := ih (by omega) hjs_lt (fun j hj => hmax j (by omega))
      simp only [sumVp]
      have hle_m := hmax m (by omega)
      have hdiff := vp_le_vp_diff hp (n := n) (j := m) (js := js) (by omega) (by omega) (by omega) hle_m
      have hnotlt : ¬ (m < js) := by omega
      simp [hnotlt] at hdiff
      have hstep : sumVpRange p (m - js) = vp p (m - js) + sumVpRange p (m - 1 - js) := by
        have hsr : ∀ a : Nat, 0 < a → sumVpRange p a = vp p a + sumVpRange p (a - 1) := by
          intro a ha; cases a with | zero => omega | succ a' => rfl
        have heq : (m - js) - 1 = m - 1 - js := by omega
        rw [hsr (m - js) (by omega), heq]
      have hsub_eq : m + 1 - 1 - js = m - js := by omega
      rw [hsub_eq, hstep]
      omega

-- Existence of a maximizer of any function f : Nat -> Nat on {0, ..., m - 1}
theorem exists_max_lt (f : Nat → Nat) :
    ∀ m : Nat, 0 < m → ∃ js, js < m ∧ ∀ j, j < m → f j ≤ f js := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero =>
      refine ⟨0, by omega, ?_⟩
      intro j hj
      have : j = 0 := by omega
      subst this
      exact Nat.le_refl _
    | succ m' =>
      rcases ih (by omega) with ⟨js, hjs, hmax⟩
      by_cases hcmp : f (m' + 1) ≤ f js
      · refine ⟨js, by omega, ?_⟩
        intro j hj
        by_cases htop : j = m' + 1
        · subst htop; exact hcmp
        · exact hmax j (by omega)
      · refine ⟨m' + 1, by omega, ?_⟩
        intro j hj
        by_cases htop : j = m' + 1
        · subst htop; exact Nat.le_refl _
        · have := hmax j (by omega); omega

-- ============================================================================
-- 5. KEY LEMMA & THE THREE UNIVERSAL THEOREMS ON ERDŐS PROBLEM #1063
-- ============================================================================

-- Key Lemma: For any prime p | k, any n >= k, and any maximizer js < k of vp p (n - j),
-- we strictly have vp p (choose n k) < vp p (n - js), hence ¬ ((n - js) ∣ choose n k).
theorem max_vp_fails {p k n js : Nat}
    (hp : IsPrime p) (hk : 2 ≤ k) (hpk : p ∣ k) (hkn : k ≤ n) (hjs : js < k)
    (hmax : ∀ j, j < k → vp p (n - j) ≤ vp p (n - js)) :
    ¬ ((n - js) ∣ choose n k) := by
  -- 1. vp(fact k) + vp(choose n k) = sumVp p n k
  have hfc := fact_mul_choose n k hkn
  have hvp_eq : vp p (fact k) + vp p (choose n k) = sumVp p n k := by
    rw [← vp_mul hp (fact k) (choose n k) (fact_pos k) (choose_pos n k hkn), hfc,
        vp_descProd hp n k hkn]
  -- 2. sumVp p n k <= vp(n - js) + vp(fact js) + vp(fact (k - 1 - js))
  have hsum_le := sumVp_le_of_max hp.1 k hkn hjs hmax
  rw [← vp_fact_eq_sumVpRange hp js, ← vp_fact_eq_sumVpRange hp (k - 1 - js)] at hsum_le
  -- 3. fact k = k * fact (k - 1) = k * fact js * fact (k - 1 - js) * choose (k - 1) js
  have hfact_k : fact k = k * fact (k - 1) := by
    cases k with | zero => omega | succ k' => rfl
  have hfact_k1 := fact_mul_fact_mul_choose (k - 1) js (by omega)
  have hvp_fk : vp p (fact k) = vp p k + vp p (fact js) + vp p (fact (k - 1 - js)) + vp p (choose (k - 1) js) := by
    rw [hfact_k, vp_mul hp k (fact (k - 1)) (by omega) (fact_pos (k - 1)), ← hfact_k1]
    rw [vp_mul hp (fact js * fact (k - 1 - js)) (choose (k - 1) js)
          (Nat.mul_pos (fact_pos js) (fact_pos (k - 1 - js))) (choose_pos (k - 1) js (by omega))]
    rw [vp_mul hp (fact js) (fact (k - 1 - js)) (fact_pos js) (fact_pos (k - 1 - js))]
    omega
  -- 4. Since p | k, vp p k >= 1, so vp(choose n k) < vp(n - js)
  have hvpk : 1 ≤ vp p k := vp_pos_of_dvd hp.1 (by omega) hpk
  have hlt : vp p (choose n k) < vp p (n - js) := by omega
  -- 5. Contradiction if (n - js) | choose n k
  intro hdvd
  have hle := vp_le_of_dvd hp.1 (by omega : 0 < n - js) (choose_pos n k hkn) hdvd
  omega

-- THEOREM 1 (Erdős–Selfridge Non-Divisibility Theorem — Elementary Ultrametric Proof):
-- For all k >= 2 and n >= k, not all k consecutive integers n, n-1, ..., n-k+1 divide choose n k.
theorem erdos_selfridge_nondiv (k n : Nat) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ i, i < k ∧ ¬ ((n - i) ∣ choose n k) := by
  rcases exists_prime_dvd k hk with ⟨p, hp, hpk⟩
  rcases exists_max_lt (fun j => vp p (n - j)) k (by omega) with ⟨js, hjs, hmax⟩
  exact ⟨js, hjs, max_vp_fails hp hk hpk hkn hjs hmax⟩

-- Helper: Under the #1063 unique-failure hypothesis, r is the STRICT unique maximizer of vp p (n - j)
-- for EVERY prime p | k!
theorem erdos_1063_strict_unique_max (k n r p : Nat)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hr : r < k)
    (hdiv : ∀ i, i < k → i ≠ r → (n - i) ∣ choose n k)
    (hp : IsPrime p) (hpk : p ∣ k) :
    ∀ j, j < k → j ≠ r → vp p (n - j) < vp p (n - r) := by
  rcases exists_max_lt (fun j => vp p (n - j)) k (by omega) with ⟨js, hjs, hmax⟩
  have hjs_fail := max_vp_fails hp hk hpk hkn hjs hmax
  have hjs_eq : js = r := by
    apply Classical.byContradiction; intro hne
    exact hjs_fail (hdiv js hjs hne)
  subst hjs_eq
  intro j hj hjne
  have hle := hmax j hj
  apply Classical.byContradiction; intro hnotlt
  have heq : vp p (n - j) = vp p (n - js) := by omega
  -- Then j is ALSO a maximizer of vp p (n - ·), so j must also fail!
  have hj_max : ∀ t, t < k → vp p (n - t) ≤ vp p (n - j) := by
    intro t ht; rw [heq]; exact hmax t ht
  exact max_vp_fails hp hk hpk hkn hj hj_max (hdiv j hj hjne)

-- THEOREM 2 (Universal Unique-Failure Congruence Law for Erdős Problem #1063):
-- Whenever (n - i) ∣ choose n k for all i < k except r, NECESSARILY r = n % k (i.e. k ∣ (n - r))
-- AND (n - r) does not divide choose n k.
theorem erdos_1063_unique_fail_mod (k n r : Nat)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hr : r < k)
    (hdiv : ∀ i, i < k → i ≠ r → (n - i) ∣ choose n k) :
    r = n % k ∧ ¬ ((n - r) ∣ choose n k) := by
  have hnr_fail : ¬ ((n - r) ∣ choose n k) := by
    rcases erdos_selfridge_nondiv k n hk hkn with ⟨i, hi, hfail⟩
    by_cases hir : i = r
    · subst hir; exact hfail
    · exact absurd (hdiv i hi hir) hfail
  refine ⟨?_, hnr_fail⟩
  let j0 := n % k
  have hj0_lt : j0 < k := Nat.mod_lt n (by omega)
  by_cases heq : r = j0
  · exact heq
  · -- Show k ∣ (n - r), which contradicts 0 <= r, j0 < k and r ≠ j0!
    have hk_dvd_nj0 : k ∣ (n - j0) := by
      have hmod := Nat.div_add_mod n k
      refine ⟨n / k, ?_⟩
      omega
    have hk_dvd_nr : k ∣ (n - r) := by
      apply dvd_of_vp_le k (n - r) (by omega) (by omega)
      intro p hp
      by_cases hpk : p ∣ k
      · have h1 : vp p k ≤ vp p (n - j0) := vp_le_of_dvd hp.1 (by omega) (by omega) hk_dvd_nj0
        have h2 : vp p (n - j0) < vp p (n - r) :=
          erdos_1063_strict_unique_max k n r p hk hkn hr hdiv hp hpk j0 hj0_lt (Ne.symm heq)
        omega
      · rw [vp_of_not_dvd hpk]; omega
    -- Now k ∣ (n - r) and k ∣ (n - j0) with r, j0 < k implies r = j0
    have hr_mod : (n - r) % k = 0 := Nat.mod_eq_zero_of_dvd hk_dvd_nr
    have hmod_eq : n = (n - r) + r := by omega
    have hcalc : n % k = r := by
      rw [hmod_eq, Nat.add_mod, hr_mod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
    exact absurd hcalc.symm heq

-- THEOREM 3 (Strong Prime-Power Valuation Law for Erdős Problem #1063):
-- Under the same hypotheses, for every prime p ∣ k and every j < k with j ≠ r,
-- vp p (n - r) > vp p |j - r| (equivalently, p ^ (vp p |j - r| + 1) ∣ (n - r)).
theorem erdos_1063_strong_prime_power (k n r p j : Nat)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hr : r < k)
    (hdiv : ∀ i, i < k → i ≠ r → (n - i) ∣ choose n k)
    (hp : IsPrime p) (hpk : p ∣ k) (hj : j < k) (hjne : j ≠ r) :
    vp p (if j < r then r - j else j - r) < vp p (n - r) := by
  have hstrict := erdos_1063_strict_unique_max k n r p hk hkn hr hdiv hp hpk j hj hjne
  apply Classical.byContradiction; intro hnotlt
  -- If vp p (n - r) <= vp p |j - r|, then since (n - j) = (n - r) ± |j - r|,
  -- we get vp p (n - j) >= min(vp p (n - r), vp p |j - r|) = vp p (n - r), contradiction!
  by_cases hlt : j < r
  · simp [hlt] at hnotlt
    have hsum : n - j = (n - r) + (r - j) := by omega
    have hge := vp_add_ge_min hp.1 (a := n - r) (b := r - j) (by omega) (by omega)
    rw [← hsum] at hge
    have hmin : min (vp p (n - r)) (vp p (r - j)) = vp p (n - r) := Nat.min_eq_left hnotlt
    omega
  · simp [hlt] at hnotlt
    have hdiff : n - j = (n - r) - (j - r) := by omega
    have hge := vp_sub_ge_min hp.1 (a := n - r) (b := j - r) (by omega) (by omega)
    rw [← hdiff] at hge
    have hmin : min (vp p (n - r)) (vp p (j - r)) = vp p (n - r) := Nat.min_eq_left hnotlt
    omega

-- Corollary 3b: Explicit divisibility form: for any prime p | k and any e with p^e <= max(r, k-1-r),
-- we have p^(e + 1) ∣ (n - r)!
theorem erdos_1063_prime_power_dvd (k n r p e : Nat)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hr : r < k)
    (hdiv : ∀ i, i < k → i ≠ r → (n - i) ∣ choose n k)
    (hp : IsPrime p) (hpk : p ∣ k)
    (he_pos : 0 < p ^ e)
    (hbound : p ^ e ≤ r ∨ p ^ e ≤ k - 1 - r) :
    p ^ (e + 1) ∣ (n - r) := by
  rw [pow_dvd_iff_le_vp hp.1 (e + 1) (n - r) (by omega)]
  rcases hbound with hleft | hright
  · -- Pick j = r - p^e < r
    let j := r - p ^ e
    have hj_lt : j < r := by omega
    have hval := erdos_1063_strong_prime_power k n r p j hk hkn hr hdiv hp hpk (by omega) (by omega)
    simp [hj_lt] at hval
    have hdiff : r - j = p ^ e := by omega
    rw [hdiff] at hval
    have hve : e ≤ vp p (p ^ e) := (pow_dvd_iff_le_vp hp.1 e (p ^ e) he_pos).mp (Nat.dvd_refl _)
    omega
  · -- Pick j = r + p^e > r
    let j := r + p ^ e
    have hj_notlt : ¬ (j < r) := by omega
    have hval := erdos_1063_strong_prime_power k n r p j hk hkn hr hdiv hp hpk (by omega) (by omega)
    simp [hj_notlt] at hval
    have hdiff : j - r = p ^ e := by omega
    rw [hdiff] at hval
    have hve : e ≤ vp p (p ^ e) := (pow_dvd_iff_le_vp hp.1 e (p ^ e) he_pos).mp (Nat.dvd_refl _)
    omega

end Erdos1063Universal
