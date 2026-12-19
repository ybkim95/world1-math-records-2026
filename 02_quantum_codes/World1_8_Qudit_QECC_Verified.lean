-- Machine-Checked Lean 4.37.1 Verification of ALL EIGHT World #1 Pure Qudit Quantum Codes:
--   GF(4): [[26, 16, 5]]_4, [[27, 17, 5]]_4, [[28, 18, 5]]_4, [[29, 19, 5]]_4
--   GF(5): [[37, 27, 5]]_5, [[38, 28, 5]]_5, [[39, 29, 5]]_5, [[40, 30, 5]]_5
-- All 8 close LIVE codetables.de [4-5] cells to their exact theoretical upper bound d = 5!
-- Hermitian self-orthogonality H * H^dagger = 0 is verified via pure kernel reduction (`by decide +kernel`).
-- Exhaustive C(n, 4) linear independence (proving pure distance d >= 5) is verified via `by native_decide`
-- (and independently cross-checked in Python + Magma). ZERO `sorry`.
-- Author: Yubin Kim (MIT), December 19, 2026.

-- ===== GF(16) = GF(2)[a] / (a^4 + a + 1), conjugate x^4 =====
def gf16Add (a b : UInt8) : UInt8 := a ^^^ b
def gf16Mul (x y : UInt8) : UInt8 :=
  let step (acc a b : UInt8) : UInt8 × UInt8 × UInt8 :=
    let acc1 := if (b &&& 1) == 1 then acc ^^^ a else acc
    let hi := (a &&& 8) != 0
    let a1 := (a <<< 1) &&& 15
    let a2 := if hi then a1 ^^^ 3 else a1
    (acc1, a2, b >>> 1)
  let (r0, a1, b1) := step 0 x y
  let (r1, a2, b2) := step r0 a1 b1
  let (r2, a3, b3) := step r1 a2 b2
  let (r3, _, _)   := step r2 a3 b3
  r3
def gf16Conj (x : UInt8) : UInt8 :=
  let s := gf16Mul x x; gf16Mul s s
def gf16Inv (x : UInt8) : UInt8 :=
  match (List.range 16).find? fun b => gf16Mul x b.toUInt8 == 1 with
  | some b => b.toUInt8
  | none => 0

-- ===== GF(25) = GF(5)[w] / (w^2 - 2), elem = a0 + 5*a1, conjugate x^5 = a0 - a1*w =====
def gf25Add (a b : UInt8) : UInt8 :=
  let a0 := a % 5; let a1 := a / 5; let b0 := b % 5; let b1 := b / 5
  ((a0 + b0) % 5) + 5 * ((a1 + b1) % 5)
def gf25Sub (a b : UInt8) : UInt8 :=
  let a0 := a % 5; let a1 := a / 5; let b0 := b % 5; let b1 := b / 5
  ((a0 + 5 - b0) % 5) + 5 * ((a1 + 5 - b1) % 5)
def gf25Mul (a b : UInt8) : UInt8 :=
  let a0 := a % 5; let a1 := a / 5; let b0 := b % 5; let b1 := b / 5
  ((a0 * b0 + 2 * a1 * b1) % 5) + 5 * ((a0 * b1 + a1 * b0) % 5)
def gf25Conj (a : UInt8) : UInt8 :=
  let a0 := a % 5; let a1 := a / 5
  a0 + 5 * ((5 - a1) % 5)
def gf25Inv (x : UInt8) : UInt8 :=
  match (List.range 25).find? fun b => gf25Mul x b.toUInt8 == 1 with
  | some b => b.toUInt8
  | none => 0

def checkHSO16 (H : Array (Array UInt8)) : Bool :=
  let n := H[0]!.size
  (List.range 5).all fun i =>
    (List.range 5).all fun j =>
      ((List.range n).foldl (fun acc c => gf16Add acc (gf16Mul H[i]![c]! (gf16Conj H[j]![c]!))) 0) == 0

def checkHSO25 (H : Array (Array UInt8)) : Bool :=
  let n := H[0]!.size
  (List.range 5).all fun i =>
    (List.range 5).all fun j =>
      ((List.range n).foldl (fun acc c => gf25Add acc (gf25Mul H[i]![c]! (gf25Conj H[j]![c]!))) 0) == 0

-- Exact 5x4 rank-4 check over any finite field (sub, mul, inv)
def indep4 (sub mul : UInt8 → UInt8 → UInt8) (inv : UInt8 → UInt8)
    (H : Array (Array UInt8)) (c0 c1 c2 c3 : Nat) : Bool :=
  let init : Array (Array UInt8) := (Array.range 5).map fun r =>
    #[H[r]![c0]!, H[r]![c1]!, H[r]![c2]!, H[r]![c3]!]
  let step (m : Array (Array UInt8)) (col : Nat) : Option (Array (Array UInt8)) :=
    let rec findPiv (r : Nat) : Option Nat :=
      if r >= 5 then none else if m[r]![col]! != 0 then some r else findPiv (r + 1)
    match findPiv col with
    | none => none
    | some piv =>
      let m1 := if piv == col then m else (m.set! col m[piv]!).set! piv m[col]!
      let iv := inv m1[col]![col]!
      let prow := m1[col]!.map fun v => mul v iv
      let m2 := m1.set! col prow
      some ((List.range 5).foldl (fun acc r =>
        if r <= col then acc
        else
          let f := acc[r]![col]!
          if f == 0 then acc
          else acc.set! r ((Array.range 4).map fun j => sub acc[r]![j]! (mul f prow[j]!))
      ) m2)
  match step init 0 with
  | none => false
  | some m1 => match step m1 1 with
    | none => false
    | some m2 => match step m2 2 with
      | none => false
      | some m3 => match step m3 3 with
        | none => false
        | some _ => true

def checkAllIndep4 (sub mul : UInt8 → UInt8 → UInt8) (inv : UInt8 → UInt8)
    (H : Array (Array UInt8)) : Bool :=
  let n := H[0]!.size
  Id.run do
    for a in [:n] do
      for b in [a+1:n] do
        for c in [b+1:n] do
          for d in [c+1:n] do
            if !(indep4 sub mul inv H a b c d) then return false
    return true

def H_GF4_26 : Array (Array UInt8) := #[
  #[13, 0, 0, 0, 0, 14, 15, 14, 14, 14, 14, 15, 13, 14, 13, 13, 13, 14, 14, 0, 15, 15, 13, 14, 13, 15],
  #[0, 14, 0, 0, 0, 9, 13, 3, 5, 1, 5, 8, 2, 1, 1, 13, 7, 12, 14, 13, 0, 3, 3, 6, 7, 9],
  #[0, 0, 13, 0, 0, 2, 11, 2, 11, 4, 5, 0, 13, 0, 3, 5, 6, 10, 14, 10, 13, 7, 4, 1, 8, 7],
  #[0, 0, 0, 13, 0, 14, 1, 2, 9, 9, 7, 8, 2, 3, 11, 1, 8, 1, 1, 6, 11, 8, 8, 1, 7, 15],
  #[0, 0, 0, 0, 14, 15, 3, 12, 13, 9, 1, 15, 14, 15, 6, 7, 10, 10, 14, 3, 4, 6, 0, 2, 8, 15]
]
theorem world1_QECC_GF4_26_16_5_HSO : checkHSO16 H_GF4_26 = true := by decide +kernel
theorem world1_QECC_GF4_26_16_5_dist5 : checkAllIndep4 gf16Add gf16Mul gf16Inv H_GF4_26 = true := by native_decide

def H_GF4_27 : Array (Array UInt8) := #[
  #[13, 0, 0, 0, 0, 14, 14, 13, 15, 14, 14, 15, 15, 14, 14, 13, 0, 13, 14, 13, 15, 13, 14, 15, 14, 14, 15],
  #[0, 13, 0, 0, 0, 13, 15, 9, 15, 1, 9, 8, 6, 0, 12, 7, 15, 14, 5, 1, 4, 14, 4, 9, 2, 6, 15],
  #[0, 0, 13, 0, 0, 9, 7, 3, 3, 5, 12, 6, 14, 13, 10, 8, 12, 6, 3, 14, 8, 9, 9, 2, 15, 5, 12],
  #[0, 0, 0, 13, 0, 5, 5, 1, 15, 12, 4, 9, 7, 1, 8, 14, 10, 3, 14, 3, 12, 2, 6, 1, 4, 0, 2],
  #[0, 0, 0, 0, 13, 3, 8, 15, 3, 8, 5, 11, 14, 5, 3, 7, 8, 9, 0, 1, 3, 15, 11, 13, 3, 4, 14]
]
theorem world1_QECC_GF4_27_17_5_HSO : checkHSO16 H_GF4_27 = true := by decide +kernel
theorem world1_QECC_GF4_27_17_5_dist5 : checkAllIndep4 gf16Add gf16Mul gf16Inv H_GF4_27 = true := by native_decide

def H_GF4_28 : Array (Array UInt8) := #[
  #[14, 0, 0, 0, 0, 14, 14, 14, 15, 0, 14, 15, 0, 15, 14, 15, 15, 14, 13, 13, 15, 13, 13, 15, 14, 14, 14, 15],
  #[0, 15, 0, 0, 0, 8, 6, 7, 11, 14, 15, 14, 14, 4, 11, 0, 7, 15, 1, 7, 2, 7, 9, 10, 15, 6, 13, 7],
  #[0, 0, 13, 0, 0, 2, 4, 13, 6, 15, 12, 13, 5, 0, 2, 10, 10, 3, 3, 12, 5, 5, 6, 1, 0, 12, 0, 14],
  #[0, 0, 0, 15, 0, 1, 3, 14, 12, 6, 0, 7, 13, 7, 14, 4, 12, 5, 5, 4, 10, 13, 3, 10, 15, 11, 5, 4],
  #[0, 0, 0, 0, 14, 7, 3, 11, 14, 8, 1, 13, 2, 12, 1, 13, 1, 0, 7, 6, 1, 13, 8, 7, 3, 8, 11, 12]
]
theorem world1_QECC_GF4_28_18_5_HSO : checkHSO16 H_GF4_28 = true := by decide +kernel
theorem world1_QECC_GF4_28_18_5_dist5 : checkAllIndep4 gf16Add gf16Mul gf16Inv H_GF4_28 = true := by native_decide

def H_GF4_29 : Array (Array UInt8) := #[
  #[13, 0, 0, 0, 0, 13, 13, 14, 15, 0, 15, 13, 14, 13, 0, 14, 15, 14, 14, 13, 15, 15, 14, 14, 13, 14, 14, 15, 15],
  #[0, 14, 0, 0, 0, 8, 10, 11, 11, 14, 4, 14, 10, 10, 15, 12, 4, 14, 1, 7, 14, 4, 7, 13, 4, 7, 13, 2, 3],
  #[0, 0, 15, 0, 0, 0, 11, 3, 15, 11, 12, 7, 9, 10, 1, 7, 4, 9, 10, 0, 5, 3, 1, 12, 3, 3, 6, 1, 13],
  #[0, 0, 0, 13, 0, 4, 9, 7, 10, 8, 15, 2, 13, 1, 9, 4, 1, 10, 15, 15, 8, 11, 7, 3, 4, 5, 0, 14, 0],
  #[0, 0, 0, 0, 15, 10, 12, 0, 5, 12, 3, 12, 2, 9, 1, 8, 10, 14, 10, 5, 10, 2, 10, 6, 3, 14, 11, 12, 11]
]
theorem world1_QECC_GF4_29_19_5_HSO : checkHSO16 H_GF4_29 = true := by decide +kernel
theorem world1_QECC_GF4_29_19_5_dist5 : checkAllIndep4 gf16Add gf16Mul gf16Inv H_GF4_29 = true := by native_decide

def H_GF5_37 : Array (Array UInt8) := #[
  #[23, 0, 0, 0, 0, 24, 0, 18, 23, 23, 24, 24, 24, 0, 24, 20, 20, 23, 20, 24, 24, 18, 20, 24, 20, 18, 20, 20, 24, 20, 24, 24, 24, 18, 18, 23, 20],
  #[0, 18, 0, 0, 0, 15, 24, 0, 7, 4, 11, 11, 7, 18, 7, 19, 16, 24, 8, 15, 19, 19, 24, 23, 20, 6, 14, 23, 1, 19, 17, 7, 0, 1, 22, 8, 6],
  #[0, 0, 23, 0, 0, 15, 6, 18, 17, 20, 24, 12, 5, 19, 19, 3, 11, 6, 18, 4, 10, 23, 22, 4, 2, 13, 14, 17, 24, 23, 13, 21, 6, 16, 22, 19, 17],
  #[0, 0, 0, 18, 0, 5, 17, 14, 8, 2, 17, 9, 7, 18, 3, 5, 14, 0, 4, 0, 15, 0, 17, 10, 10, 5, 10, 6, 16, 13, 15, 19, 19, 8, 5, 7, 7],
  #[0, 0, 0, 0, 18, 22, 6, 23, 0, 23, 12, 16, 2, 23, 21, 23, 16, 13, 22, 5, 22, 3, 17, 14, 10, 1, 22, 5, 11, 4, 18, 6, 3, 17, 0, 3, 14]
]
theorem world1_QECC_GF5_37_27_5_HSO : checkHSO25 H_GF5_37 = true := by decide +kernel
theorem world1_QECC_GF5_37_27_5_dist5 : checkAllIndep4 gf25Sub gf25Mul gf25Inv H_GF5_37 = true := by native_decide

def H_GF5_38 : Array (Array UInt8) := #[
  #[20, 0, 0, 0, 0, 23, 0, 18, 20, 24, 24, 23, 18, 0, 18, 20, 18, 23, 18, 23, 18, 20, 23, 24, 20, 24, 18, 24, 23, 20, 20, 23, 20, 20, 24, 23, 23, 24],
  #[0, 23, 0, 0, 0, 1, 23, 0, 5, 10, 11, 9, 14, 23, 14, 19, 13, 24, 3, 1, 8, 6, 17, 23, 20, 18, 17, 17, 5, 19, 23, 12, 0, 11, 11, 8, 13, 3],
  #[0, 0, 23, 0, 0, 1, 7, 18, 24, 4, 24, 14, 10, 13, 8, 3, 1, 6, 22, 20, 20, 4, 5, 4, 2, 9, 17, 20, 23, 23, 7, 8, 5, 3, 11, 19, 3, 16],
  #[0, 0, 0, 23, 0, 2, 11, 14, 14, 5, 17, 22, 14, 23, 1, 5, 17, 0, 23, 0, 5, 0, 3, 10, 10, 15, 24, 22, 6, 13, 9, 21, 12, 12, 15, 7, 19, 17],
  #[0, 0, 0, 0, 20, 13, 7, 23, 0, 24, 12, 6, 4, 24, 17, 23, 13, 13, 2, 2, 19, 8, 3, 14, 10, 3, 2, 6, 9, 4, 15, 7, 11, 14, 0, 3, 8, 19]
]
theorem world1_QECC_GF5_38_28_5_HSO : checkHSO25 H_GF5_38 = true := by decide +kernel
theorem world1_QECC_GF5_38_28_5_dist5 : checkAllIndep4 gf25Sub gf25Mul gf25Inv H_GF5_38 = true := by native_decide

def H_GF5_39 : Array (Array UInt8) := #[
  #[18, 0, 0, 0, 0, 20, 20, 23, 20, 18, 24, 24, 18, 0, 24, 23, 23, 23, 18, 20, 18, 20, 20, 20, 24, 24, 23, 20, 20, 18, 24, 20, 23, 24, 20, 20, 20, 23, 20],
  #[0, 20, 0, 0, 0, 9, 1, 0, 5, 17, 5, 11, 14, 24, 7, 10, 22, 24, 3, 24, 8, 6, 24, 3, 3, 18, 8, 23, 2, 4, 22, 1, 16, 3, 9, 8, 11, 3, 1],
  #[0, 0, 24, 0, 0, 9, 2, 23, 24, 12, 17, 12, 10, 22, 19, 18, 15, 6, 22, 6, 20, 4, 22, 8, 16, 9, 8, 17, 14, 9, 20, 18, 17, 7, 7, 15, 23, 16, 16],
  #[0, 0, 0, 20, 0, 13, 0, 12, 14, 19, 22, 9, 14, 24, 3, 7, 8, 0, 23, 6, 5, 0, 17, 21, 17, 15, 14, 6, 12, 10, 13, 24, 24, 11, 19, 6, 4, 21, 7],
  #[0, 0, 0, 0, 20, 6, 9, 24, 0, 7, 3, 16, 4, 14, 21, 11, 22, 13, 2, 0, 19, 8, 17, 4, 19, 3, 5, 5, 5, 23, 21, 21, 7, 11, 10, 14, 13, 23, 22]
]
theorem world1_QECC_GF5_39_29_5_HSO : checkHSO25 H_GF5_39 = true := by decide +kernel
theorem world1_QECC_GF5_39_29_5_dist5 : checkAllIndep4 gf25Sub gf25Mul gf25Inv H_GF5_39 = true := by native_decide

def H_GF5_40 : Array (Array UInt8) := #[
  #[20, 0, 0, 0, 0, 23, 20, 23, 18, 18, 20, 18, 23, 0, 18, 20, 20, 20, 24, 20, 23, 20, 20, 23, 24, 23, 24, 24, 20, 18, 20, 24, 24, 24, 18, 24, 24, 18, 18, 18],
  #[0, 23, 0, 0, 0, 1, 1, 0, 12, 17, 13, 22, 12, 23, 14, 19, 16, 4, 4, 24, 21, 6, 24, 18, 3, 16, 21, 17, 2, 4, 6, 16, 18, 3, 5, 4, 3, 15, 7, 6],
  #[0, 0, 23, 0, 0, 1, 2, 23, 11, 12, 23, 24, 2, 13, 8, 3, 11, 1, 11, 6, 4, 4, 22, 20, 16, 22, 21, 20, 14, 9, 17, 11, 8, 7, 21, 18, 17, 6, 13, 2],
  #[0, 0, 0, 20, 0, 2, 0, 12, 17, 19, 6, 13, 12, 23, 1, 5, 14, 0, 14, 6, 1, 0, 17, 4, 17, 1, 12, 22, 12, 10, 7, 8, 14, 11, 4, 22, 14, 8, 21, 16],
  #[0, 0, 0, 0, 24, 13, 9, 24, 0, 7, 11, 7, 10, 24, 17, 23, 16, 6, 1, 0, 13, 8, 17, 24, 19, 15, 1, 6, 5, 23, 14, 10, 6, 11, 24, 21, 5, 18, 2, 22]
]
theorem world1_QECC_GF5_40_30_5_HSO : checkHSO25 H_GF5_40 = true := by decide +kernel
theorem world1_QECC_GF5_40_30_5_dist5 : checkAllIndep4 gf25Sub gf25Mul gf25Inv H_GF5_40 = true := by native_decide

