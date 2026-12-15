/-!
# Exact Characterization and Minimal Eight-Matrix Test Set for the 4x4 Hadamard Core

Init-only Lean 4.36.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, axioms subset of `{propext, Quot.sound}`).

All algebraic master identities and nonnegativity theorems are proved over an
arbitrary `OrderedCommRing R` (and hence hold directly over `R = Real`, `Q`, `Z`).
-/

set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

namespace HadamardCoreTN4

/-! ## Section 1: Ordered Commutative Rings (Init-only) -/

structure OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  zero_le_one : le zero one

namespace OrderedCommRing

variable {R : Type} (r : OrderedCommRing R)

def sub (a b : R) : R := r.add a (r.neg b)

theorem add_zero (a : R) : r.add a r.zero = a := by
  rw [r.add_comm, r.zero_add]

theorem add_right_neg (a : R) : r.add a (r.neg a) = r.zero := by
  rw [r.add_comm, r.add_left_neg]

theorem mul_one (a : R) : r.mul a r.one = a := by
  rw [r.mul_comm, r.one_mul]

theorem right_distrib (a b c : R) : r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c) := by
  rw [r.mul_comm, r.left_distrib, r.mul_comm c a, r.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : r.add a b = r.add a c) : b = c := by
  have h1 : r.add (r.neg a) (r.add a b) = r.add (r.neg a) (r.add a c) := congrArg (r.add (r.neg a)) h
  rw [← r.add_assoc, ← r.add_assoc, r.add_left_neg, r.zero_add, r.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : r.mul a r.zero = r.zero := by
  have h : r.add (r.mul a r.zero) (r.mul a r.zero) = r.add (r.mul a r.zero) r.zero := by
    rw [← r.left_distrib, r.zero_add, r.add_zero]
  exact r.add_left_cancel h

theorem zero_mul (a : R) : r.mul r.zero a = r.zero := by
  rw [r.mul_comm, r.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : r.add a b = r.zero) : r.neg a = b := by
  have h1 : r.add a (r.neg a) = r.add a b := by rw [r.add_right_neg, h]
  exact r.add_left_cancel h1

theorem neg_zero : r.neg r.zero = r.zero :=
  r.neg_eq_of_add_eq_zero (r.zero_add r.zero)

theorem neg_neg (a : R) : r.neg (r.neg a) = a :=
  r.neg_eq_of_add_eq_zero (r.add_left_neg a)

theorem neg_add (a b : R) : r.neg (r.add a b) = r.add (r.neg a) (r.neg b) := by
  apply r.neg_eq_of_add_eq_zero
  calc
    r.add (r.add a b) (r.add (r.neg a) (r.neg b))
      = r.add a (r.add b (r.add (r.neg a) (r.neg b))) := r.add_assoc _ _ _
    _ = r.add a (r.add (r.neg a) (r.add b (r.neg b))) := by
        rw [← r.add_assoc b, r.add_comm b (r.neg a), r.add_assoc]
    _ = r.add (r.add a (r.neg a)) (r.add b (r.neg b)) := (r.add_assoc _ _ _).symm
    _ = r.zero := by rw [r.add_right_neg, r.add_right_neg, r.zero_add]

theorem mul_neg (a b : R) : r.mul a (r.neg b) = r.neg (r.mul a b) := by
  symm
  apply r.neg_eq_of_add_eq_zero
  rw [← r.left_distrib, r.add_right_neg, r.mul_zero]

theorem neg_mul (a b : R) : r.mul (r.neg a) b = r.neg (r.mul a b) := by
  rw [r.mul_comm, r.mul_neg, r.mul_comm]

def ofNat : Nat → R
  | 0 => r.zero
  | n + 1 => r.add (ofNat n) r.one

def ofInt : Int → R
  | Int.ofNat n => r.ofNat n
  | Int.negSucc n => r.neg (r.ofNat (n + 1))

theorem ofNat_add (m n : Nat) : r.ofNat (m + n) = r.add (r.ofNat m) (r.ofNat n) := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (r.add_zero _).symm
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [ofNat]
    rw [ih, r.add_assoc]

theorem ofNat_mul (m n : Nat) : r.ofNat (m * n) = r.mul (r.ofNat m) (r.ofNat n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact (r.mul_zero _).symm
  | succ k ih =>
    rw [Nat.mul_succ, r.ofNat_add, ih]
    simp only [ofNat]
    rw [r.left_distrib, r.mul_one]

theorem ofInt_zero : r.ofInt 0 = r.zero := rfl
theorem ofInt_one : r.ofInt 1 = r.one := by simp [ofInt, ofNat, r.zero_add]

theorem ofInt_neg (k : Int) : r.ofInt (-k) = r.neg (r.ofInt k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact r.neg_zero.symm
    | succ m => rfl
  | negSucc m =>
    change r.ofNat (m + 1) = r.neg (r.neg (r.ofNat (m + 1)))
    exact (r.neg_neg _).symm

theorem ofInt_add_nat_negSucc (m n : Nat) :
    r.ofInt (Int.ofNat m + Int.negSucc n) = r.add (r.ofNat m) (r.neg (r.ofNat (n + 1))) := by
  induction m generalizing n with
  | zero =>
    change r.ofInt (Int.negSucc n) = r.add r.zero (r.neg (r.ofNat (n + 1)))
    rw [r.zero_add]; rfl
  | succ m ih =>
    cases n with
    | zero =>
      have hsub : Int.ofNat (m + 1) + Int.negSucc 0 = Int.ofNat m := by
        simp [Int.negSucc_eq]; omega
      rw [hsub]
      change r.ofNat m = r.add (r.add (r.ofNat m) r.one) (r.neg (r.add r.zero r.one))
      rw [r.zero_add, r.add_assoc, r.add_right_neg, r.add_zero]
    | succ k =>
      have hsub : Int.ofNat (m + 1) + Int.negSucc (k + 1) = Int.ofNat m + Int.negSucc k := by
        simp [Int.negSucc_eq]; omega
      rw [hsub, ih k]
      change r.add (r.ofNat m) (r.neg (r.ofNat (k + 1))) =
        r.add (r.add (r.ofNat m) r.one) (r.neg (r.add (r.ofNat (k + 1)) r.one))
      rw [r.neg_add]
      calc
        r.add (r.ofNat m) (r.neg (r.ofNat (k + 1)))
          = r.add (r.ofNat m) (r.add (r.add r.one (r.neg r.one)) (r.neg (r.ofNat (k + 1)))) := by
              rw [r.add_right_neg, r.zero_add]
        _ = r.add (r.add (r.ofNat m) r.one) (r.add (r.neg (r.ofNat (k + 1))) (r.neg r.one)) := by
              rw [r.add_assoc, r.add_assoc, r.add_comm (r.neg r.one)]

theorem ofInt_add (a b : Int) : r.ofInt (a + b) = r.add (r.ofInt a) (r.ofInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact r.ofNat_add m n
    | negSucc n => exact r.ofInt_add_nat_negSucc m n
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, r.add_comm]
      exact r.ofInt_add_nat_negSucc n m
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        simp [Int.negSucc_eq]; omega
      rw [h]
      simp only [ofInt]
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, r.ofNat_add, r.neg_add]

theorem ofInt_mul (a b : Int) : r.ofInt (a * b) = r.mul (r.ofInt a) (r.ofInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact r.ofNat_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.negSucc_eq, Int.mul_neg]; rfl
      rw [h, r.ofInt_neg]
      simp only [ofInt]
      rw [r.mul_neg, r.ofNat_mul]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        rw [Int.negSucc_eq, Int.neg_mul]; rfl
      rw [h, r.ofInt_neg]
      simp only [ofInt]
      rw [r.neg_mul, r.ofNat_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul, Int.mul_neg, Int.neg_neg]; rfl
      rw [h]
      simp only [ofInt]
      rw [r.neg_mul, r.mul_neg, r.neg_neg, r.ofNat_mul]

theorem add_nonneg {a b : R} (ha : r.le r.zero a) (hb : r.le r.zero b) : r.le r.zero (r.add a b) := by
  have h1 : r.le (r.add a r.zero) (r.add a b) := r.add_le_add_left _ _ a hb
  rw [r.add_zero] at h1
  exact r.le_trans _ _ _ ha h1

theorem ofNat_nonneg (n : Nat) : r.le r.zero (r.ofNat n) := by
  induction n with
  | zero => exact r.le_refl r.zero
  | succ k ih => exact r.add_nonneg ih r.zero_le_one

theorem le_add_of_nonneg_right {a b : R} (hb : r.le r.zero b) : r.le a (r.add a b) := by
  have h := r.add_le_add_left r.zero b a hb
  rwa [r.add_zero] at h

theorem le_add_of_nonneg_left {a b : R} (ha : r.le r.zero a) : r.le b (r.add a b) := by
  rw [r.add_comm]
  exact r.le_add_of_nonneg_right ha

def pow (a : R) : Nat → R
  | 0 => r.one
  | n + 1 => r.mul (pow a n) a

theorem pow_add (a : R) (m n : Nat) : r.pow a (m + n) = r.mul (r.pow a m) (r.pow a n) := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (r.mul_one _).symm
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [pow]
    rw [ih, r.mul_assoc]

theorem pow_nonneg {a : R} (ha : r.le r.zero a) (n : Nat) : r.le r.zero (r.pow a n) := by
  induction n with
  | zero => exact r.zero_le_one
  | succ k ih => exact r.mul_nonneg _ _ ih ha

end OrderedCommRing

/-! ## Section 2: Fast Linear-Merge Canonical Multivariate Polynomial Ring `MPoly` -/

abbrev Exp := List Nat
abbrev MPoly := List (Exp × Int)

-- Pure kernel-primitive comparison (Nat.beq / Nat.blt -> O(1) in Lean kernel!)
def cmpExp : Exp → Exp → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if Nat.beq a b then cmpExp as bs
    else if Nat.blt a b then .lt
    else .gt

def addExp : Exp → Exp → Exp
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addExp as bs

def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

def eqInt (a b : Int) : Bool := isZeroInt (a - b)

def isNonnegInt : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

theorem eqInt_eq_true {a b : Int} (h : eqInt a b = true) : a = b :=
  Int.eq_of_sub_eq_zero (isZeroInt_eq_true h)

def eqExp : Exp → Exp → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqExp as bs
  | _, _ => false

theorem eqExp_eq_true {e1 e2 : Exp} (h : eqExp e1 e2 = true) : e1 = e2 := by
  induction e1 generalizing e2 with
  | nil => cases e2 with | nil => rfl | cons _ _ => simp [eqExp] at h
  | cons a as ih =>
    cases e2 with
    | nil => simp [eqExp] at h
    | cons b bs =>
      simp only [eqExp, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]

def eqMPoly : MPoly → MPoly → Bool
  | [], [] => true
  | (e1, c1) :: p1, (e2, c2) :: q1 => eqExp e1 e2 && eqInt c1 c2 && eqMPoly p1 q1
  | _, _ => false

theorem eqMPoly_eq_true {p q : MPoly} (h : eqMPoly p q = true) : p = q := by
  induction p generalizing q with
  | nil => cases q with | nil => rfl | cons _ _ => simp [eqMPoly] at h
  | cons hd1 p1 ih =>
    cases q with
    | nil => simp [eqMPoly] at h
    | cons hd2 q1 =>
      rcases hd1 with ⟨e1, c1⟩; rcases hd2 with ⟨e2, c2⟩
      simp only [eqMPoly, Bool.and_eq_true] at h
      rw [eqExp_eq_true h.1.1, eqInt_eq_true h.1.2, ih h.2]

-- Structurally recursive linear-time merge (reduces cleanly by kernel decide, 0 Classical.choice!)
def pMergeGo : Nat → MPoly → MPoly → MPoly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | n + 1, (e1, c1) :: p1, (e2, c2) :: q1 =>
    match cmpExp e1 e2 with
    | .lt => (e1, c1) :: pMergeGo n p1 ((e2, c2) :: q1)
    | .gt => (e2, c2) :: pMergeGo n ((e1, c1) :: p1) q1
    | .eq =>
      let s := c1 + c2
      if isZeroInt s then pMergeGo n p1 q1 else (e1, s) :: pMergeGo n p1 q1

def pMerge (p q : MPoly) : MPoly := pMergeGo (p.length + q.length) p q

def pAdd (p q : MPoly) : MPoly := pMerge p q

def pScale (k : Int) (p : MPoly) : MPoly :=
  if isZeroInt k then [] else p.map (fun t => (t.1, k * t.2))

def pNeg (p : MPoly) : MPoly := pScale (-1) p
def pSub (p q : MPoly) : MPoly := pAdd p (pNeg q)

-- Multiplying a sorted MPoly by a single term (e, c) preserves strict cmpExp order!
def pMulTerm (e : Exp) (c : Int) (q : MPoly) : MPoly :=
  if isZeroInt c then [] else q.map (fun t => (addExp e t.1, c * t.2))

def pMul (p q : MPoly) : MPoly :=
  p.foldl (fun acc t => pMerge acc (pMulTerm t.1 t.2 q)) []

def pConst (c : Int) : MPoly := if isZeroInt c then [] else [([], c)]
def pZero : MPoly := []
def pOne : MPoly := [([], 1)]

def unitExp (idx : Nat) : Exp :=
  List.replicate idx 0 ++ [1]

def pVar (idx : Nat) : MPoly := [(unitExp idx, 1)]

def evalMon {R : Type} (r : OrderedCommRing R) (env : Nat → R) (e : Exp) : R :=
  let rec go : Nat → Exp → R
    | _, [] => r.one
    | i, k :: ks => r.mul (r.pow (env i) k) (go (i + 1) ks)
  go 0 e

def evalPoly {R : Type} (r : OrderedCommRing R) (env : Nat → R) : MPoly → R
  | [] => r.zero
  | (e, c) :: rest => r.add (r.mul (r.ofInt c) (evalMon r env e)) (evalPoly r env rest)

theorem cmpExp_eq_iff (e1 e2 : Exp) : cmpExp e1 e2 = .eq → e1 = e2 := by
  induction e1 generalizing e2 with
  | nil =>
    cases e2 with
    | nil => intro _; rfl
    | cons _ _ => intro h; cases h
  | cons a as ih =>
    cases e2 with
    | nil => intro h; cases h
    | cons b bs =>
      simp only [cmpExp]
      intro h
      cases hab : Nat.beq a b with
      | true =>
        rw [hab] at h; simp only [↓reduceIte] at h
        have h1 : a = b := Nat.eq_of_beq_eq_true hab
        rw [h1, ih bs h]
      | false =>
        simp only [hab, Bool.false_eq_true, ↓reduceIte] at h
        split at h <;> cases h

theorem evalMon_go_add {R : Type} (r : OrderedCommRing R) (env : Nat → R) (idx : Nat) (e1 e2 : Exp) :
    evalMon.go r env idx (addExp e1 e2) = r.mul (evalMon.go r env idx e1) (evalMon.go r env idx e2) := by
  induction e1 generalizing idx e2 with
  | nil => simp only [addExp, evalMon.go, r.one_mul]
  | cons a as ih =>
    cases e2 with
    | nil => simp only [addExp, evalMon.go, r.mul_one]
    | cons b bs =>
      simp only [addExp, evalMon.go]
      rw [r.pow_add, ih (idx + 1) bs]
      calc
        r.mul (r.mul (r.pow (env idx) a) (r.pow (env idx) b))
              (r.mul (evalMon.go r env (idx + 1) as) (evalMon.go r env (idx + 1) bs))
          = r.mul (r.pow (env idx) a)
              (r.mul (r.pow (env idx) b)
                (r.mul (evalMon.go r env (idx + 1) as) (evalMon.go r env (idx + 1) bs))) := r.mul_assoc _ _ _
        _ = r.mul (r.pow (env idx) a)
              (r.mul (evalMon.go r env (idx + 1) as)
                (r.mul (r.pow (env idx) b) (evalMon.go r env (idx + 1) bs))) := by
              rw [← r.mul_assoc (r.pow (env idx) b), r.mul_comm (r.pow (env idx) b), r.mul_assoc]
        _ = r.mul (r.mul (r.pow (env idx) a) (evalMon.go r env (idx + 1) as))
              (r.mul (r.pow (env idx) b) (evalMon.go r env (idx + 1) bs)) := (r.mul_assoc _ _ _).symm

theorem evalMon_add {R : Type} (r : OrderedCommRing R) (env : Nat → R) (e1 e2 : Exp) :
    evalMon r env (addExp e1 e2) = r.mul (evalMon r env e1) (evalMon r env e2) :=
  evalMon_go_add r env 0 e1 e2

theorem evalMon_nonneg {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (henv : ∀ i, r.le r.zero (env i)) (e : Exp) : r.le r.zero (evalMon r env e) := by
  suffices ∀ idx xs, r.le r.zero (evalMon.go r env idx xs) from this 0 e
  intro idx xs
  induction xs generalizing idx with
  | nil => exact r.zero_le_one
  | cons k ks ih =>
    simp only [evalMon.go]
    exact r.mul_nonneg _ _ (r.pow_nonneg (henv idx) k) (ih (idx + 1))

theorem evalPoly_append {R : Type} (r : OrderedCommRing R) (env : Nat → R) (p q : MPoly) :
    evalPoly r env (p ++ q) = r.add (evalPoly r env p) (evalPoly r env q) := by
  induction p with
  | nil => simp [evalPoly, r.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [List.cons_append, evalPoly, ih, r.add_assoc]

theorem evalPoly_pMergeGo {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (n : Nat) (p q : MPoly) :
    evalPoly r env (pMergeGo n p q) = r.add (evalPoly r env p) (evalPoly r env q) := by
  induction n generalizing p q with
  | zero => exact evalPoly_append r env p q
  | succ n ih =>
    cases p with
    | nil => simp [pMergeGo, evalPoly, r.zero_add]
    | cons hd1 p1 =>
      cases q with
      | nil => simp [pMergeGo, evalPoly, r.add_zero]
      | cons hd2 q1 =>
        rcases hd1 with ⟨e1, c1⟩
        rcases hd2 with ⟨e2, c2⟩
        simp only [pMergeGo]
        cases hcmp : cmpExp e1 e2 with
        | lt =>
          simp only [evalPoly, ih p1 ((e2, c2) :: q1), r.add_assoc]
        | gt =>
          simp only [evalPoly, ih ((e1, c1) :: p1) q1]
          calc
            r.add (r.mul (r.ofInt c2) (evalMon r env e2))
                  (r.add (r.add (r.mul (r.ofInt c1) (evalMon r env e1)) (evalPoly r env p1)) (evalPoly r env q1))
              = r.add (r.add (r.mul (r.ofInt c1) (evalMon r env e1)) (evalPoly r env p1))
                      (r.add (r.mul (r.ofInt c2) (evalMon r env e2)) (evalPoly r env q1)) := by
                  rw [← r.add_assoc, r.add_comm (r.mul (r.ofInt c2) (evalMon r env e2)), r.add_assoc]
        | eq =>
          have heq : e1 = e2 := cmpExp_eq_iff e1 e2 hcmp
          subst heq
          cases hs : isZeroInt (c1 + c2) with
          | true =>
            simp only [↓reduceIte, ih p1 q1, evalPoly]
            have h0 : c1 + c2 = 0 := isZeroInt_eq_true hs
            have hzero : r.add (r.mul (r.ofInt c1) (evalMon r env e1)) (r.mul (r.ofInt c2) (evalMon r env e1)) = r.zero := by
              rw [← r.right_distrib, ← r.ofInt_add, h0, r.ofInt_zero, r.zero_mul]
            calc
              r.add (evalPoly r env p1) (evalPoly r env q1)
                = r.add r.zero (r.add (evalPoly r env p1) (evalPoly r env q1)) := (r.zero_add _).symm
              _ = r.add (r.add (r.mul (r.ofInt c1) (evalMon r env e1)) (r.mul (r.ofInt c2) (evalMon r env e1)))
                        (r.add (evalPoly r env p1) (evalPoly r env q1)) := by rw [hzero]
              _ = r.add (r.add (r.mul (r.ofInt c1) (evalMon r env e1)) (evalPoly r env p1))
                        (r.add (r.mul (r.ofInt c2) (evalMon r env e1)) (evalPoly r env q1)) := by
                    rw [r.add_assoc, ← r.add_assoc (r.mul (r.ofInt c2) (evalMon r env e1)),
                        r.add_comm (r.mul (r.ofInt c2) (evalMon r env e1)), r.add_assoc, ← r.add_assoc]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalPoly, ih p1 q1]
            rw [r.ofInt_add, r.right_distrib]
            calc
              r.add (r.add (r.mul (r.ofInt c1) (evalMon r env e1)) (r.mul (r.ofInt c2) (evalMon r env e1)))
                    (r.add (evalPoly r env p1) (evalPoly r env q1))
                = r.add (r.add (r.mul (r.ofInt c1) (evalMon r env e1)) (evalPoly r env p1))
                        (r.add (r.mul (r.ofInt c2) (evalMon r env e1)) (evalPoly r env q1)) := by
                    rw [r.add_assoc, ← r.add_assoc (r.mul (r.ofInt c2) (evalMon r env e1)),
                        r.add_comm (r.mul (r.ofInt c2) (evalMon r env e1)), r.add_assoc, ← r.add_assoc]

theorem evalPoly_pMerge {R : Type} (r : OrderedCommRing R) (env : Nat → R) (p q : MPoly) :
    evalPoly r env (pMerge p q) = r.add (evalPoly r env p) (evalPoly r env q) :=
  evalPoly_pMergeGo r env (p.length + q.length) p q

theorem evalPoly_pAdd {R : Type} (r : OrderedCommRing R) (env : Nat → R) (p q : MPoly) :
    evalPoly r env (pAdd p q) = r.add (evalPoly r env p) (evalPoly r env q) :=
  evalPoly_pMerge r env p q

theorem evalPoly_map_scale {R : Type} (r : OrderedCommRing R) (env : Nat → R) (k : Int) (p : MPoly) :
    evalPoly r env (p.map (fun t => (t.1, k * t.2))) = r.mul (r.ofInt k) (evalPoly r env p) := by
  induction p with
  | nil => simp [evalPoly, r.mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [List.map_cons, evalPoly, ih, r.ofInt_mul, r.mul_assoc, r.left_distrib]

theorem evalPoly_pScale {R : Type} (r : OrderedCommRing R) (env : Nat → R) (k : Int) (p : MPoly) :
    evalPoly r env (pScale k p) = r.mul (r.ofInt k) (evalPoly r env p) := by
  simp only [pScale]
  cases hk : isZeroInt k with
  | true =>
    simp only [↓reduceIte, evalPoly]
    have h0 : k = 0 := isZeroInt_eq_true hk
    rw [h0, r.ofInt_zero, r.zero_mul]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalPoly_map_scale r env k p

theorem evalPoly_pNeg {R : Type} (r : OrderedCommRing R) (env : Nat → R) (p : MPoly) :
    evalPoly r env (pNeg p) = r.neg (evalPoly r env p) := by
  simp only [pNeg, evalPoly_pScale]
  have h1 : r.ofInt (-1) = r.neg r.one := by rw [r.ofInt_neg, r.ofInt_one]
  rw [h1, r.neg_mul, r.one_mul]

theorem evalPoly_pSub {R : Type} (r : OrderedCommRing R) (env : Nat → R) (p q : MPoly) :
    evalPoly r env (pSub p q) = r.sub (evalPoly r env p) (evalPoly r env q) := by
  simp only [pSub, OrderedCommRing.sub, evalPoly_pAdd, evalPoly_pNeg]

theorem evalPoly_map_mulTerm {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (e : Exp) (c : Int) (q : MPoly) :
    evalPoly r env (q.map (fun t => (addExp e t.1, c * t.2))) =
      r.mul (r.mul (r.ofInt c) (evalMon r env e)) (evalPoly r env q) := by
  induction q with
  | nil => simp [evalPoly, r.mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨e2, c2⟩
    simp only [List.map_cons, evalPoly, ih, r.ofInt_mul, evalMon_add, r.left_distrib]
    congr 1
    calc
      r.mul (r.mul (r.ofInt c) (r.ofInt c2)) (r.mul (evalMon r env e) (evalMon r env e2))
        = r.mul (r.ofInt c) (r.mul (r.ofInt c2) (r.mul (evalMon r env e) (evalMon r env e2))) := r.mul_assoc _ _ _
      _ = r.mul (r.ofInt c) (r.mul (evalMon r env e) (r.mul (r.ofInt c2) (evalMon r env e2))) := by
          rw [← r.mul_assoc (r.ofInt c2), r.mul_comm (r.ofInt c2), r.mul_assoc]
      _ = r.mul (r.mul (r.ofInt c) (evalMon r env e)) (r.mul (r.ofInt c2) (evalMon r env e2)) := (r.mul_assoc _ _ _).symm

theorem evalPoly_pMulTerm {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (e : Exp) (c : Int) (q : MPoly) :
    evalPoly r env (pMulTerm e c q) = r.mul (r.mul (r.ofInt c) (evalMon r env e)) (evalPoly r env q) := by
  simp only [pMulTerm]
  cases hc : isZeroInt c with
  | true =>
    simp only [↓reduceIte, evalPoly]
    have h0 : c = 0 := isZeroInt_eq_true hc
    rw [h0, r.ofInt_zero, r.zero_mul, r.zero_mul]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalPoly_map_mulTerm r env e c q

theorem evalPoly_foldl_mul {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (p q acc : MPoly) :
    evalPoly r env (p.foldl (fun a t => pMerge a (pMulTerm t.1 t.2 q)) acc) =
      r.add (evalPoly r env acc) (r.mul (evalPoly r env p) (evalPoly r env q)) := by
  induction p generalizing acc with
  | nil => simp [evalPoly, r.zero_mul, r.add_zero]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [List.foldl_cons, evalPoly]
    rw [ih, evalPoly_pMerge, evalPoly_pMulTerm, r.right_distrib, r.add_assoc]

theorem evalPoly_pMul {R : Type} (r : OrderedCommRing R) (env : Nat → R) (p q : MPoly) :
    evalPoly r env (pMul p q) = r.mul (evalPoly r env p) (evalPoly r env q) := by
  simp only [pMul]
  rw [evalPoly_foldl_mul, evalPoly, r.zero_add]

theorem evalPoly_pOne {R : Type} (r : OrderedCommRing R) (env : Nat → R) :
    evalPoly r env pOne = r.one := by
  simp [pOne, evalPoly, evalMon, evalMon.go, r.ofInt_one, r.mul_one, r.add_zero]

theorem evalPoly_pZero {R : Type} (r : OrderedCommRing R) (env : Nat → R) :
    evalPoly r env pZero = r.zero := rfl

theorem evalPoly_pConst {R : Type} (r : OrderedCommRing R) (env : Nat → R) (c : Int) :
    evalPoly r env (pConst c) = r.ofInt c := by
  simp only [pConst]
  cases hc : isZeroInt c with
  | true =>
    simp only [↓reduceIte, evalPoly]
    have h0 : c = 0 := isZeroInt_eq_true hc
    rw [h0, r.ofInt_zero]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, evalPoly, evalMon, evalMon.go, r.mul_one, r.add_zero]

theorem evalPoly_pVar {R : Type} (r : OrderedCommRing R) (env : Nat → R) (idx : Nat) :
    evalPoly r env (pVar idx) = env idx := by
  simp only [pVar, unitExp, evalPoly, r.ofInt_one, r.one_mul, r.add_zero, evalMon]
  suffices ∀ (k m : Nat), evalMon.go r env k (List.replicate m 0 ++ [1]) = env (k + m) by
    simpa using this 0 idx
  intro k m
  induction m generalizing k with
  | zero =>
    simp [evalMon.go, OrderedCommRing.pow, r.one_mul, r.mul_one]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, evalMon.go, OrderedCommRing.pow, r.one_mul]
    have h := ih (k + 1)
    have hkm : k + 1 + m = k + (m + 1) := by omega
    rw [hkm] at h
    exact h

theorem evalPoly_nonneg {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (henv : ∀ i, r.le r.zero (env i)) (p : MPoly)
    (hpos : p.all (fun t => isNonnegInt t.2) = true) :
    r.le r.zero (evalPoly r env p) := by
  induction p with
  | nil => exact r.le_refl r.zero
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hpos
    rcases hpos with ⟨hc, htl⟩
    simp only [evalPoly]
    have hcn : r.le r.zero (r.ofInt c) := by
      cases c with
      | ofNat n => exact r.ofNat_nonneg n
      | negSucc n => cases hc
    exact r.add_nonneg (r.mul_nonneg _ _ hcn (evalMon_nonneg r env henv e)) (ih htl)

/-! ## Section 3: Matrix Primitives Over Any `OrderedCommRing R` -/

def det2R {R : Type} (r : OrderedCommRing R) (a b c d : R) : R :=
  r.sub (r.mul a d) (r.mul b c)

def det3R {R : Type} (r : OrderedCommRing R)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  r.add
    (r.sub (r.mul a00 (det2R r a11 a12 a21 a22))
           (r.mul a01 (det2R r a10 a12 a20 a22)))
    (r.mul a02 (det2R r a10 a11 a20 a21))

def det4R {R : Type} (r : OrderedCommRing R) (M : Nat → Nat → R) : R :=
  r.sub
    (r.add
      (r.sub
        (r.mul (M 0 0) (det3R r (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)))
        (r.mul (M 0 1) (det3R r (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3))))
      (r.mul (M 0 2) (det3R r (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3))))
    (r.mul (M 0 3) (det3R r (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)))

def had4R {R : Type} (r : OrderedCommRing R) (A B : Nat → Nat → R) : Nat → Nat → R :=
  fun i j => r.mul (A i j) (B i j)

def matMul4R {R : Type} (r : OrderedCommRing R) (A B : Nat → Nat → R) : Nat → Nat → R :=
  fun i j =>
    r.add (r.add (r.mul (A i 0) (B 0 j)) (r.mul (A i 1) (B 1 j)))
          (r.add (r.mul (A i 2) (B 2 j)) (r.mul (A i 3) (B 3 j)))

def elemL4R {R : Type} (r : OrderedCommRing R) (k : Nat) (x : R) : Nat → Nat → R :=
  fun i j => if i == j then r.one else if i == k && j + 1 == k then x else r.zero

def elemU4R {R : Type} (r : OrderedCommRing R) (k : Nat) (x : R) : Nat → Nat → R :=
  fun i j => if i == j then r.one else if i + 1 == k && j == k then x else r.zero

def diag4R {R : Type} (r : OrderedCommRing R) (d0 d1 d2 d3 : R) : Nat → Nat → R :=
  fun i j =>
    if i == j then
      match i with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => r.zero
    else r.zero

def B4R {R : Type} (r : OrderedCommRing R) (env : Nat → R) : Nat → Nat → R :=
  let L := matMul4R r (matMul4R r (matMul4R r (matMul4R r (matMul4R r
    (elemL4R r 3 (env 0)) (elemL4R r 2 (env 1))) (elemL4R r 1 (env 2)))
    (elemL4R r 3 (env 3))) (elemL4R r 2 (env 4))) (elemL4R r 3 (env 5))
  let D := diag4R r (env 6) (env 7) (env 8) (env 9)
  let U := matMul4R r (matMul4R r (matMul4R r (matMul4R r (matMul4R r
    (elemU4R r 3 (env 15)) (elemU4R r 2 (env 14))) (elemU4R r 3 (env 13)))
    (elemU4R r 1 (env 12))) (elemU4R r 2 (env 11))) (elemU4R r 3 (env 10))
  matMul4R r (matMul4R r L D) U

def det2P (a b c d : MPoly) : MPoly := pSub (pMul a d) (pMul b c)
def det3P (a00 a01 a02 a10 a11 a12 a20 a21 a22 : MPoly) : MPoly :=
  pAdd (pSub (pMul a00 (det2P a11 a12 a21 a22)) (pMul a01 (det2P a10 a12 a20 a22)))
       (pMul a02 (det2P a10 a11 a20 a21))
def det4P (M : Nat → Nat → MPoly) : MPoly :=
  pSub
    (pAdd
      (pSub
        (pMul (M 0 0) (det3P (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)))
        (pMul (M 0 1) (det3P (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3))))
      (pMul (M 0 2) (det3P (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3))))
    (pMul (M 0 3) (det3P (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)))

def elemL4P (k : Nat) (x : MPoly) : Nat → Nat → MPoly :=
  fun i j => if i == j then pOne else if i == k && j + 1 == k then x else pZero

def elemU4P (k : Nat) (x : MPoly) : Nat → Nat → MPoly :=
  fun i j => if i == j then pOne else if i + 1 == k && j == k then x else pZero

def diag4P (d0 d1 d2 d3 : MPoly) : Nat → Nat → MPoly :=
  fun i j =>
    if i == j then
      match i with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => pZero
    else pZero

def matMul4P_tbl (A B : List (List MPoly)) : List (List MPoly) :=
  let get (M : List (List MPoly)) (i j : Nat) : MPoly := (M[i]!)[j]!
  List.ofFn (fun i : Fin 4 => List.ofFn (fun j : Fin 4 =>
    pAdd (pAdd (pMul (get A i.val 0) (get B 0 j.val)) (pMul (get A i.val 1) (get B 1 j.val)))
         (pAdd (pMul (get A i.val 2) (get B 2 j.val)) (pMul (get A i.val 3) (get B 3 j.val)))))

def mkTbl4P (M : Nat → Nat → MPoly) : List (List MPoly) :=
  List.ofFn (fun i : Fin 4 => List.ofFn (fun j : Fin 4 => M i.val j.val))

def getTbl4P (M : List (List MPoly)) (i j : Nat) : MPoly := (M[i]!)[j]!

def B4P_tbl : List (List MPoly) :=
  let L1 := mkTbl4P (elemL4P 3 (pVar 0))
  let L2 := matMul4P_tbl L1 (mkTbl4P (elemL4P 2 (pVar 1)))
  let L3 := matMul4P_tbl L2 (mkTbl4P (elemL4P 1 (pVar 2)))
  let L4 := matMul4P_tbl L3 (mkTbl4P (elemL4P 3 (pVar 3)))
  let L5 := matMul4P_tbl L4 (mkTbl4P (elemL4P 2 (pVar 4)))
  let L6 := matMul4P_tbl L5 (mkTbl4P (elemL4P 3 (pVar 5)))
  let D  := mkTbl4P (diag4P (pVar 6) (pVar 7) (pVar 8) (pVar 9))
  let U1 := mkTbl4P (elemU4P 3 (pVar 15))
  let U2 := matMul4P_tbl U1 (mkTbl4P (elemU4P 2 (pVar 14)))
  let U3 := matMul4P_tbl U2 (mkTbl4P (elemU4P 3 (pVar 13)))
  let U4 := matMul4P_tbl U3 (mkTbl4P (elemU4P 1 (pVar 12)))
  let U5 := matMul4P_tbl U4 (mkTbl4P (elemU4P 2 (pVar 11)))
  let U6 := matMul4P_tbl U5 (mkTbl4P (elemU4P 3 (pVar 10)))
  matMul4P_tbl (matMul4P_tbl L6 D) U6

def B4P_fast_tbl : List (List MPoly) := [

  [[([0, 0, 0, 0, 0, 0, 1], 1)], [([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], 1)], [([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1], 1)], [([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1], 1)]],
  [[([0, 0, 1, 0, 0, 0, 1], 1)], [([0, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], 1)], [([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1], 1)], [([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1], 1), ([0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1], 1)]],
  [[([0, 1, 1, 0, 0, 0, 1], 1)], [([0, 0, 0, 0, 1, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 0, 1], 1), ([0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], 1)], [([0, 0, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1], 1)], [([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], 1), ([0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1], 1), ([0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1], 1), ([0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1], 1)]],
  [[([1, 1, 1, 0, 0, 0, 1], 1)], [([0, 0, 0, 1, 1, 0, 0, 1], 1), ([1, 0, 0, 0, 1, 0, 0, 1], 1), ([1, 1, 0, 0, 0, 0, 0, 1], 1), ([1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], 1)], [([0, 0, 0, 0, 0, 1, 0, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], 1), ([1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], 1), ([1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1], 1)], [([0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1], 1), ([0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1], 1), ([1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], 1), ([1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1], 1), ([1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1], 1), ([1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1], 1)]],
]


def B4Pf (i j : Nat) : MPoly := (B4P_fast_tbl[i]!)[j]!

theorem B4P_eq_B4Pf : B4P_tbl = B4P_fast_tbl := rfl

theorem evalPoly_det2P {R : Type} (r : OrderedCommRing R) (env : Nat → R) (a b c d : MPoly) :
    evalPoly r env (det2P a b c d) =
      det2R r (evalPoly r env a) (evalPoly r env b) (evalPoly r env c) (evalPoly r env d) := by
  simp only [det2P, det2R, evalPoly_pSub, evalPoly_pMul]

theorem evalPoly_det3P {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : MPoly) :
    evalPoly r env (det3P a00 a01 a02 a10 a11 a12 a20 a21 a22) =
      det3R r (evalPoly r env a00) (evalPoly r env a01) (evalPoly r env a02)
              (evalPoly r env a10) (evalPoly r env a11) (evalPoly r env a12)
              (evalPoly r env a20) (evalPoly r env a21) (evalPoly r env a22) := by
  simp only [det3P, det3R, evalPoly_pAdd, evalPoly_pSub, evalPoly_pMul, evalPoly_det2P]

theorem evalPoly_det4P {R : Type} (r : OrderedCommRing R) (env : Nat → R) (M : Nat → Nat → MPoly) :
    evalPoly r env (det4P M) = det4R r (fun i j => evalPoly r env (M i j)) := by
  simp only [det4P, det4R, evalPoly_pAdd, evalPoly_pSub, evalPoly_pMul, evalPoly_det3P]

theorem evalPoly_elemL4P {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (k : Nat) (x : MPoly) (i j : Nat) :
    evalPoly r env (elemL4P k x i j) = elemL4R r k (evalPoly r env x) i j := by
  simp only [elemL4P, elemL4R]
  split
  · exact evalPoly_pOne r env
  · split
    · rfl
    · exact evalPoly_pZero r env

theorem evalPoly_elemU4P {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (k : Nat) (x : MPoly) (i j : Nat) :
    evalPoly r env (elemU4P k x i j) = elemU4R r k (evalPoly r env x) i j := by
  simp only [elemU4P, elemU4R]
  split
  · exact evalPoly_pOne r env
  · split
    · rfl
    · exact evalPoly_pZero r env

theorem evalPoly_diag4P {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (d0 d1 d2 d3 : MPoly) (i j : Nat) :
    evalPoly r env (diag4P d0 d1 d2 d3 i j) =
      diag4R r (evalPoly r env d0) (evalPoly r env d1) (evalPoly r env d2) (evalPoly r env d3) i j := by
  simp only [diag4P, diag4R]
  split
  · cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i with
        | zero => rfl
        | succ i => cases i with
          | zero => rfl
          | succ _ => exact evalPoly_pZero r env
  · exact evalPoly_pZero r env

theorem getTbl4P_mkTbl4P (M : Nat → Nat → MPoly) (i j : Nat) (hi : i < 4) (hj : j < 4) :
    getTbl4P (mkTbl4P M) i j = M i j := by
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;> rfl

theorem evalPoly_matMul4P_tbl {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (A B : List (List MPoly)) (AR BR : Nat → Nat → R)
    (hA : ∀ i j, i < 4 → j < 4 → evalPoly r env (getTbl4P A i j) = AR i j)
    (hB : ∀ i j, i < 4 → j < 4 → evalPoly r env (getTbl4P B i j) = BR i j)
    (i j : Nat) (hi : i < 4) (hj : j < 4) :
    evalPoly r env (getTbl4P (matMul4P_tbl A B) i j) = matMul4R r AR BR i j := by
  have hget : getTbl4P (matMul4P_tbl A B) i j =
      pAdd (pAdd (pMul (getTbl4P A i 0) (getTbl4P B 0 j)) (pMul (getTbl4P A i 1) (getTbl4P B 1 j)))
           (pAdd (pMul (getTbl4P A i 2) (getTbl4P B 2 j)) (pMul (getTbl4P A i 3) (getTbl4P B 3 j))) := by
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;> rfl
  rw [hget, matMul4R]
  simp only [evalPoly_pAdd, evalPoly_pMul]
  rw [hA i 0 hi (by omega), hA i 1 hi (by omega), hA i 2 hi (by omega), hA i 3 hi (by omega),
      hB 0 j (by omega) hj, hB 1 j (by omega) hj, hB 2 j (by omega) hj, hB 3 j (by omega) hj]

theorem evalPoly_B4P_tbl {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (i j : Nat) (hi : i < 4) (hj : j < 4) :
    evalPoly r env (getTbl4P B4P_tbl i j) = B4R r env i j := by
  have hmkL : ∀ k v, ∀ a b, a < 4 → b < 4 → evalPoly r env (getTbl4P (mkTbl4P (elemL4P k (pVar v))) a b) = elemL4R r k (env v) a b := by
    intro k v a b ha hb; rw [getTbl4P_mkTbl4P _ a b ha hb, evalPoly_elemL4P, evalPoly_pVar]
  have hmkU : ∀ k v, ∀ a b, a < 4 → b < 4 → evalPoly r env (getTbl4P (mkTbl4P (elemU4P k (pVar v))) a b) = elemU4R r k (env v) a b := by
    intro k v a b ha hb; rw [getTbl4P_mkTbl4P _ a b ha hb, evalPoly_elemU4P, evalPoly_pVar]
  have hmkD : ∀ a b, a < 4 → b < 4 → evalPoly r env (getTbl4P (mkTbl4P (diag4P (pVar 6) (pVar 7) (pVar 8) (pVar 9))) a b) = diag4R r (env 6) (env 7) (env 8) (env 9) a b := by
    intro a b ha hb; rw [getTbl4P_mkTbl4P _ a b ha hb, evalPoly_diag4P]; simp only [evalPoly_pVar]
  unfold B4P_tbl B4R
  refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ ?_ i j hi hj
  · intro a b ha hb
    refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ hmkD a b ha hb
    intro a b ha hb
    refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ (hmkL 3 5) a b ha hb
    intro a b ha hb
    refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ (hmkL 2 4) a b ha hb
    intro a b ha hb
    refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ (hmkL 3 3) a b ha hb
    intro a b ha hb
    refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ (hmkL 1 2) a b ha hb
    intro a b ha hb
    exact evalPoly_matMul4P_tbl r env _ _ _ _ (hmkL 3 0) (hmkL 2 1) a b ha hb
  · intro a b ha hb
    refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ (hmkU 3 10) a b ha hb
    intro a b ha hb
    refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ (hmkU 2 11) a b ha hb
    intro a b ha hb
    refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ (hmkU 1 12) a b ha hb
    intro a b ha hb
    refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ (hmkU 3 13) a b ha hb
    intro a b ha hb
    refine evalPoly_matMul4P_tbl r env _ _ _ _ ?_ (hmkU 2 14) a b ha hb
    intro a b ha hb
    exact hmkU 3 15 a b ha hb

theorem evalPoly_B4Pf {R : Type} (r : OrderedCommRing R) (env : Nat → R) (i j : Nat)
    (hi : i < 4) (hj : j < 4) :
    evalPoly r env (B4Pf i j) = B4R r env i j := by
  have h1 : B4Pf i j = getTbl4P B4P_tbl i j := by
    simp only [B4Pf, getTbl4P, B4P_eq_B4Pf]
  rw [h1]
  exact evalPoly_B4P_tbl r env i j hi hj

/-! ## Section 4: Lemma 2.4 (`D_block >= 0`) and Hadamard Excess Over Any `OrderedCommRing R` -/

def dblock4R {R : Type} (r : OrderedCommRing R) (A : Nat → Nat → R) : R :=
  r.sub
    (r.mul (det2R r (A 0 0) (A 0 1) (A 1 0) (A 1 1)) (det2R r (A 2 2) (A 2 3) (A 3 2) (A 3 3)))
    (r.mul (det2R r (A 0 2) (A 0 3) (A 1 2) (A 1 3)) (det2R r (A 2 0) (A 2 1) (A 3 0) (A 3 1)))

def dblock4P_lw : MPoly :=
  pSub
    (pMul (det2P (B4Pf 0 0) (B4Pf 0 1) (B4Pf 1 0) (B4Pf 1 1)) (det2P (B4Pf 2 2) (B4Pf 2 3) (B4Pf 3 2) (B4Pf 3 3)))
    (pMul (det2P (B4Pf 0 2) (B4Pf 0 3) (B4Pf 1 2) (B4Pf 1 3)) (det2P (B4Pf 2 0) (B4Pf 2 1) (B4Pf 3 0) (B4Pf 3 1)))

theorem dblock4P_lw_all_pos : dblock4P_lw.all (fun t => isNonnegInt t.2) = true := rfl
theorem dblock4P_lw_len : dblock4P_lw.length = 19 := rfl

theorem dblock_nonneg_lw {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (henv : ∀ i, r.le r.zero (env i)) :
    r.le r.zero (dblock4R r (B4R r env)) := by
  have heq : evalPoly r env dblock4P_lw = dblock4R r (B4R r env) := by
    simp only [dblock4P_lw, dblock4R, evalPoly_pSub, evalPoly_pMul, evalPoly_det2P]
    repeat rw [evalPoly_B4Pf r env _ _ (by omega) (by omega)]
  rw [← heq]
  exact evalPoly_nonneg r env henv dblock4P_lw dblock4P_lw_all_pos

-- Hadamard excess: prod(b_ii) - d1*d2*d3*d4 >= 0 (and det(B4) = d1*d2*d3*d4 verified directly!)
def d1234P : MPoly := [([0,0,0,0,0,0,1,1,1,1], 1)]

def hadExcess4P_lw : MPoly :=
  pSub (pMul (pMul (B4Pf 0 0) (B4Pf 1 1)) (pMul (B4Pf 2 2) (B4Pf 3 3))) d1234P

theorem hadExcess4P_lw_all_pos : hadExcess4P_lw.all (fun t => isNonnegInt t.2) = true := rfl

theorem hadamard_diag_ge_det_lw {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (henv : ∀ i, r.le r.zero (env i)) :
    r.le r.zero (r.sub (r.mul (r.mul (B4R r env 0 0) (B4R r env 1 1))
                              (r.mul (B4R r env 2 2) (B4R r env 3 3)))
                       (r.mul (r.mul (env 6) (env 7)) (r.mul (env 8) (env 9)))) := by
  have hd : evalPoly r env d1234P = r.mul (r.mul (env 6) (env 7)) (r.mul (env 8) (env 9)) := by
    simp only [d1234P, evalPoly, evalMon, evalMon.go, OrderedCommRing.pow,
               r.ofInt_one, r.one_mul, r.mul_one, r.add_zero]
    rw [r.mul_assoc]
  have heq : evalPoly r env hadExcess4P_lw =
      r.sub (r.mul (r.mul (B4R r env 0 0) (B4R r env 1 1))
                   (r.mul (B4R r env 2 2) (B4R r env 3 3)))
            (r.mul (r.mul (env 6) (env 7)) (r.mul (env 8) (env 9))) := by
    simp only [hadExcess4P_lw, evalPoly_pSub, evalPoly_pMul, hd]
    repeat rw [evalPoly_B4Pf r env _ _ (by omega) (by omega)]
  rw [← heq]
  exact evalPoly_nonneg r env henv hadExcess4P_lw hadExcess4P_lw_all_pos

/-! ## Section 5: Lemma 2.3 (Exact 3x3 Master Identity Over Any `OrderedCommRing R`) -/

def matMul3R {R : Type} (r : OrderedCommRing R) (A B : Nat → Nat → R) : Nat → Nat → R :=
  fun i j =>
    r.add (r.add (r.mul (A i 0) (B 0 j)) (r.mul (A i 1) (B 1 j))) (r.mul (A i 2) (B 2 j))

def elemL3R {R : Type} (r : OrderedCommRing R) (k : Nat) (x : R) : Nat → Nat → R :=
  fun i j => if i == j then r.one else if i == k && j + 1 == k then x else r.zero

def elemU3R {R : Type} (r : OrderedCommRing R) (k : Nat) (x : R) : Nat → Nat → R :=
  fun i j => if i == j then r.one else if i + 1 == k && j == k then x else r.zero

def diag3R {R : Type} (r : OrderedCommRing R) (d0 d1 d2 : R) : Nat → Nat → R :=
  fun i j =>
    if i == j then match i with | 0 => d0 | 1 => d1 | 2 => d2 | _ => r.zero
    else r.zero

def B3R {R : Type} (r : OrderedCommRing R) (env : Nat → R) : Nat → Nat → R :=
  let L := matMul3R r (matMul3R r (elemL3R r 2 (env 0)) (elemL3R r 1 (env 1))) (elemL3R r 2 (env 2))
  let D := diag3R r (env 3) (env 4) (env 5)
  let U := matMul3R r (matMul3R r (elemU3R r 2 (env 6)) (elemU3R r 1 (env 7))) (elemU3R r 2 (env 8))
  matMul3R r (matMul3R r L D) U

def matMul3P (A B : Nat → Nat → MPoly) : Nat → Nat → MPoly :=
  fun i j => pAdd (pAdd (pMul (A i 0) (B 0 j)) (pMul (A i 1) (B 1 j))) (pMul (A i 2) (B 2 j))

def elemL3P (k : Nat) (x : MPoly) : Nat → Nat → MPoly :=
  fun i j => if i == j then pOne else if i == k && j + 1 == k then x else pZero

def elemU3P (k : Nat) (x : MPoly) : Nat → Nat → MPoly :=
  fun i j => if i == j then pOne else if i + 1 == k && j == k then x else pZero

def diag3P (d0 d1 d2 : MPoly) : Nat → Nat → MPoly :=
  fun i j =>
    if i == j then match i with | 0 => d0 | 1 => d1 | 2 => d2 | _ => pZero
    else pZero

theorem evalPoly_matMul3P {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (A B : Nat → Nat → MPoly) (i j : Nat) :
    evalPoly r env (matMul3P A B i j) =
      matMul3R r (fun a b => evalPoly r env (A a b)) (fun a b => evalPoly r env (B a b)) i j := by
  simp only [matMul3P, matMul3R, evalPoly_pAdd, evalPoly_pMul]

theorem evalPoly_elemL3P {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (k : Nat) (x : MPoly) (i j : Nat) :
    evalPoly r env (elemL3P k x i j) = elemL3R r k (evalPoly r env x) i j := by
  simp only [elemL3P, elemL3R]
  split
  · exact evalPoly_pOne r env
  · split
    · rfl
    · exact evalPoly_pZero r env

theorem evalPoly_elemU3P {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (k : Nat) (x : MPoly) (i j : Nat) :
    evalPoly r env (elemU3P k x i j) = elemU3R r k (evalPoly r env x) i j := by
  simp only [elemU3P, elemU3R]
  split
  · exact evalPoly_pOne r env
  · split
    · rfl
    · exact evalPoly_pZero r env

theorem evalPoly_diag3P {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (d0 d1 d2 : MPoly) (i j : Nat) :
    evalPoly r env (diag3P d0 d1 d2 i j) =
      diag3R r (evalPoly r env d0) (evalPoly r env d1) (evalPoly r env d2) i j := by
  simp only [diag3P, diag3R]
  split
  · cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i with
        | zero => rfl
        | succ _ => exact evalPoly_pZero r env
  · exact evalPoly_pZero r env

def B3P18 : Nat → Nat → MPoly :=
  let L := matMul3P (matMul3P (elemL3P 2 (pVar 0)) (elemL3P 1 (pVar 1))) (elemL3P 2 (pVar 2))
  let D := diag3P (pVar 3) (pVar 4) (pVar 5)
  let U := matMul3P (matMul3P (elemU3P 2 (pVar 6)) (elemU3P 1 (pVar 7))) (elemU3P 2 (pVar 8))
  matMul3P (matMul3P L D) U

def A3P18 (i j : Nat) : MPoly := pVar (9 + 3 * i + j)

def lhs3P : MPoly :=
  let H := fun i j => pMul (A3P18 i j) (B3P18 i j)
  det3P (H 0 0) (H 0 1) (H 0 2) (H 1 0) (H 1 1) (H 1 2) (H 2 0) (H 2 1) (H 2 2)

def rhs3P : MPoly :=
  let l1 := pVar 0; let l2 := pVar 1; let l3 := pVar 2
  let d1 := pVar 3; let d2 := pVar 4; let d3 := pVar 5
  let u1 := pVar 6; let u2 := pVar 7; let u3 := pVar 8
  let detA := det3P (A3P18 0 0) (A3P18 0 1) (A3P18 0 2) (A3P18 1 0) (A3P18 1 1) (A3P18 1 2) (A3P18 2 0) (A3P18 2 1) (A3P18 2 2)
  let detW3 := det3P (A3P18 0 0) (A3P18 0 1) pZero (A3P18 1 0) (A3P18 1 1) (A3P18 1 2) (A3P18 2 0) (A3P18 2 1) (A3P18 2 2)
  let detW3T := det3P (A3P18 0 0) (A3P18 0 1) (A3P18 0 2) (A3P18 1 0) (A3P18 1 1) (A3P18 1 2) pZero (A3P18 2 1) (A3P18 2 2)
  let m12 := det2P (A3P18 0 0) (A3P18 0 1) (A3P18 1 0) (A3P18 1 1)
  let m23 := det2P (A3P18 1 1) (A3P18 1 2) (A3P18 2 1) (A3P18 2 2)
  let t1 := pMul (pMul (pMul l1 (pMul l2 l2)) (pMul (pMul d1 (pMul d1 d1)) (pMul (pMul u2 u2) u3))) detA
  let t2 := pMul (pMul (pMul l1 l2) (pMul (pMul (pMul d1 d1) d2) (pMul u1 u2))) detW3
  let t3 := pMul (pMul (pMul l1 l2) (pMul (pMul (pMul d1 d1) d2) (pMul u2 u3))) (pAdd detA (pMul (A3P18 0 0) m23))
  let t4 := pMul (pMul (pMul l2 l3) (pMul (pMul (pMul d1 d1) d2) (pMul u2 u3))) detW3T
  let t5 := pMul (pAdd (pAdd (pMul l1 (pMul d1 (pMul (pMul d2 d2) u1))) (pMul l1 (pMul d1 (pMul (pMul d2 d2) u3))))
                       (pAdd (pMul l3 (pMul d1 (pMul (pMul d2 d2) u1))) (pMul l3 (pMul d1 (pMul (pMul d2 d2) u3)))))
                 (pMul (A3P18 0 0) m23)
  let t6 := pMul (pAdd (pMul (pMul l2 l3) (pMul (pMul (pMul d1 d1) d2) (pMul u1 u2)))
                       (pMul l2 (pMul (pMul (pMul d1 d1) d3) u2)))
                 (pMul (A3P18 2 2) m12)
  let t7 := pMul (pMul d1 (pMul d2 d3)) (pMul (A3P18 0 0) (pMul (A3P18 1 1) (A3P18 2 2)))
  pAdd (pAdd (pAdd t1 t2) (pAdd t3 t4)) (pAdd (pAdd t5 t6) t7)

theorem master_identity_3x3_poly : lhs3P = rhs3P := rfl

theorem evalPoly_B3P18 {R : Type} (r : OrderedCommRing R) (env : Nat → R) (i j : Nat) :
    evalPoly r env (B3P18 i j) = B3R r env i j := by
  simp only [B3P18, B3R, evalPoly_matMul3P, evalPoly_elemL3P, evalPoly_elemU3P, evalPoly_diag3P, evalPoly_pVar]

theorem hadamard_core_3x3_nonneg {R : Type} (r : OrderedCommRing R)
    (A : Nat → Nat → R) (lw : Nat → R)
    (hlw : ∀ i, i < 9 → r.le r.zero (lw i))
    (ha00 : r.le r.zero (A 0 0)) (ha11 : r.le r.zero (A 1 1)) (ha22 : r.le r.zero (A 2 2))
    (hm12 : r.le r.zero (det2R r (A 0 0) (A 0 1) (A 1 0) (A 1 1)))
    (hm23 : r.le r.zero (det2R r (A 1 1) (A 1 2) (A 2 1) (A 2 2)))
    (hdet : r.le r.zero (det3R r (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)))
    (hW3 : r.le r.zero (det3R r (A 0 0) (A 0 1) r.zero (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)))
    (hW3T : r.le r.zero (det3R r (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) r.zero (A 2 1) (A 2 2))) :
    let H := fun i j => r.mul (A i j) (B3R r lw i j)
    r.le r.zero (det3R r (H 0 0) (H 0 1) (H 0 2) (H 1 0) (H 1 1) (H 1 2) (H 2 0) (H 2 1) (H 2 2)) := by
  let env : Nat → R := fun idx =>
    if idx < 9 then lw idx else A ((idx - 9) / 3) ((idx - 9) % 3)
  have hB3 : ∀ i j, B3R r env i j = B3R r lw i j := by
    intro i j; simp [B3R, env]
  have heval_lhs : evalPoly r env lhs3P =
      det3R r (r.mul (A 0 0) (B3R r lw 0 0)) (r.mul (A 0 1) (B3R r lw 0 1)) (r.mul (A 0 2) (B3R r lw 0 2))
              (r.mul (A 1 0) (B3R r lw 1 0)) (r.mul (A 1 1) (B3R r lw 1 1)) (r.mul (A 1 2) (B3R r lw 1 2))
              (r.mul (A 2 0) (B3R r lw 2 0)) (r.mul (A 2 1) (B3R r lw 2 1)) (r.mul (A 2 2) (B3R r lw 2 2)) := by
    simp only [lhs3P, A3P18, evalPoly_det3P, evalPoly_pMul, evalPoly_B3P18, evalPoly_pVar, hB3]
    simp [env]
  dsimp only
  rw [← heval_lhs, master_identity_3x3_poly]
  simp only [rhs3P, A3P18, evalPoly_pAdd, evalPoly_pMul, evalPoly_det3P, evalPoly_det2P, evalPoly_pZero, evalPoly_pVar]
  simp only [env]
  have h0 := hlw 0 (by omega); have h1 := hlw 1 (by omega); have h2 := hlw 2 (by omega)
  have h3 := hlw 3 (by omega); have h4 := hlw 4 (by omega); have h5 := hlw 5 (by omega)
  have h6 := hlw 6 (by omega); have h7 := hlw 7 (by omega); have h8 := hlw 8 (by omega)
  have mn := r.mul_nonneg
  have an := @OrderedCommRing.add_nonneg R r
  exact an (an (an
    (mn _ _ (mn _ _ (mn _ _ h0 (mn _ _ h1 h1)) (mn _ _ (mn _ _ h3 (mn _ _ h3 h3)) (mn _ _ (mn _ _ h7 h7) h8))) hdet)
    (mn _ _ (mn _ _ (mn _ _ h0 h1) (mn _ _ (mn _ _ (mn _ _ h3 h3) h4) (mn _ _ h6 h7))) hW3))
    (an
    (mn _ _ (mn _ _ (mn _ _ h0 h1) (mn _ _ (mn _ _ (mn _ _ h3 h3) h4) (mn _ _ h7 h8))) (an hdet (mn _ _ ha00 hm23)))
    (mn _ _ (mn _ _ (mn _ _ h1 h2) (mn _ _ (mn _ _ (mn _ _ h3 h3) h4) (mn _ _ h7 h8))) hW3T)))
    (an (an
    (mn _ _ (an (an (mn _ _ h0 (mn _ _ h3 (mn _ _ (mn _ _ h4 h4) h6))) (mn _ _ h0 (mn _ _ h3 (mn _ _ (mn _ _ h4 h4) h8))))
                (an (mn _ _ h2 (mn _ _ h3 (mn _ _ (mn _ _ h4 h4) h6))) (mn _ _ h2 (mn _ _ h3 (mn _ _ (mn _ _ h4 h4) h8)))))
            (mn _ _ ha00 hm23))
    (mn _ _ (an (mn _ _ (mn _ _ h1 h2) (mn _ _ (mn _ _ (mn _ _ h3 h3) h4) (mn _ _ h6 h7)))
                (mn _ _ h1 (mn _ _ (mn _ _ (mn _ _ h3 h3) h5) h7)))
            (mn _ _ ha22 hm12)))
    (mn _ _ (mn _ _ h3 (mn _ _ h4 h5)) (mn _ _ ha00 (mn _ _ ha11 ha22))))

/-! ## Section 6: Proposition 3.2 (4x4 170-Monomial / 45-Group Master Identity Over Any `OrderedCommRing R`) -/

def T1_int : List (List Int) := [[1,1,1,1],[1,1,1,1],[1,1,1,1],[0,1,1,1]]
def T2_int : List (List Int) := [[1,1,1,1],[1,1,1,1],[0,1,1,1],[0,0,1,1]]
def T3_int : List (List Int) := [[1,1,1,1],[1,1,1,1],[0,0,1,1],[0,0,1,1]]
def T4_int : List (List Int) := [[1,1,0,0],[1,1,1,1],[1,1,1,1],[0,0,1,1]]
def Vcol_int : List (List Int) := [[1,1,1,1],[1,1,1,1],[0,1,1,1],[0,1,1,1]]
def Vrow_int : List (List Int) := [[1,1,1,1],[1,1,1,1],[1,1,1,1],[0,0,1,1]]

def transp4_int (M : List (List Int)) : List (List Int) :=
  List.ofFn (fun i : Fin 4 => List.ofFn (fun j : Fin 4 => (M[j.val]!)[i.val]!))

def T1T_int : List (List Int) := transp4_int T1_int
def T2T_int : List (List Int) := transp4_int T2_int
def T3T_int : List (List Int) := transp4_int T3_int
def T4T_int : List (List Int) := transp4_int T4_int

def mat4OfInt {R : Type} (r : OrderedCommRing R) (M : List (List Int)) : Nat → Nat → R :=
  fun i j => r.ofInt ((M[i]!)[j]!)

def mat4OfIntP (M : List (List Int)) : Nat → Nat → MPoly :=
  fun i j => pConst ((M[i]!)[j]!)

def had4P (A B : Nat → Nat → MPoly) : Nat → Nat → MPoly :=
  fun i j => pMul (A i j) (B i j)

def A4P (i j : Nat) : MPoly := pVar (4 * i + j)

def perms4 : List (Nat × Nat × Nat × Nat × Int) := [

  (0, 1, 2, 3, 1),
  (0, 1, 3, 2, -1),
  (0, 2, 1, 3, -1),
  (0, 2, 3, 1, 1),
  (0, 3, 1, 2, 1),
  (0, 3, 2, 1, -1),
  (1, 0, 2, 3, -1),
  (1, 0, 3, 2, 1),
  (1, 2, 0, 3, 1),
  (1, 2, 3, 0, -1),
  (1, 3, 0, 2, -1),
  (1, 3, 2, 0, 1),
  (2, 0, 1, 3, 1),
  (2, 0, 3, 1, -1),
  (2, 1, 0, 3, -1),
  (2, 1, 3, 0, 1),
  (2, 3, 0, 1, 1),
  (2, 3, 1, 0, -1),
  (3, 0, 1, 2, -1),
  (3, 0, 2, 1, 1),
  (3, 1, 0, 2, 1),
  (3, 1, 2, 0, -1),
  (3, 2, 0, 1, -1),
  (3, 2, 1, 0, 1),
]


def permMonR {R : Type} (r : OrderedCommRing R) (A : Nat → Nat → R) (p : Nat × Nat × Nat × Nat × Int) : R :=
  r.mul (r.mul (A 0 p.1) (A 1 p.2.1)) (r.mul (A 2 p.2.2.1) (A 3 p.2.2.2.1))

def permMonP (p : Nat × Nat × Nat × Nat × Int) : MPoly :=
  pMul (pMul (A4P 0 p.1) (A4P 1 p.2.1)) (pMul (A4P 2 p.2.2.1) (A4P 3 p.2.2.2.1))

def sumListR {R : Type} (r : OrderedCommRing R) : List R → R
  | [] => r.zero
  | x :: xs => r.add x (sumListR r xs)

theorem sumListR_map_add {R : Type} (r : OrderedCommRing R) {α : Type}
    (f g : α → R) (xs : List α) :
    sumListR r (xs.map (fun x => r.add (f x) (g x))) =
      r.add (sumListR r (xs.map f)) (sumListR r (xs.map g)) := by
  induction xs with
  | nil => simp [sumListR, r.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, sumListR, ih]
    calc
      r.add (r.add (f x) (g x)) (r.add (sumListR r (xs.map f)) (sumListR r (xs.map g)))
        = r.add (f x) (r.add (g x) (r.add (sumListR r (xs.map f)) (sumListR r (xs.map g)))) := r.add_assoc _ _ _
      _ = r.add (f x) (r.add (sumListR r (xs.map f)) (r.add (g x) (sumListR r (xs.map g)))) := by
          rw [← r.add_assoc (g x), r.add_comm (g x), r.add_assoc]
      _ = r.add (r.add (f x) (sumListR r (xs.map f))) (r.add (g x) (sumListR r (xs.map g))) := (r.add_assoc _ _ _).symm

theorem sumListR_map_mul_left {R : Type} (r : OrderedCommRing R) {α : Type}
    (c : R) (f : α → R) (xs : List α) :
    sumListR r (xs.map (fun x => r.mul c (f x))) = r.mul c (sumListR r (xs.map f)) := by
  induction xs with
  | nil => simp [sumListR, r.mul_zero]
  | cons x xs ih => simp only [List.map_cons, sumListR, ih, r.left_distrib]

theorem sumListR_map_mul_right {R : Type} (r : OrderedCommRing R) {α : Type}
    (c : R) (f : α → R) (xs : List α) :
    sumListR r (xs.map (fun x => r.mul (f x) c)) = r.mul (sumListR r (xs.map f)) c := by
  induction xs with
  | nil => simp [sumListR, r.zero_mul]
  | cons x xs ih => simp only [List.map_cons, sumListR, ih, r.right_distrib]

theorem sumListR_swap {R : Type} (r : OrderedCommRing R) {α β : Type}
    (f : α → β → R) (xs : List α) (ys : List β) :
    sumListR r (xs.map (fun x => sumListR r (ys.map (fun y => f x y)))) =
      sumListR r (ys.map (fun y => sumListR r (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumListR]
    induction ys with
    | nil => rfl
    | cons y ys ihy => simp only [List.map_cons, sumListR, ← ihy, r.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, sumListR, ih]
    rw [← sumListR_map_add]

theorem sumListR_nonneg {R : Type} (r : OrderedCommRing R) (xs : List R)
    (h : ∀ x ∈ xs, r.le r.zero x) : r.le r.zero (sumListR r xs) := by
  induction xs with
  | nil => exact r.le_refl r.zero
  | cons x xs ih =>
    exact r.add_nonneg (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumListR_map_eq {R : Type} (r : OrderedCommRing R) {α : Type}
    (f g : α → R) (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    sumListR r (xs.map f) = sumListR r (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumListR]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

def det4LeibnizP : MPoly :=
  perms4.foldl (fun acc p => pAdd acc (pScale p.2.2.2.2 (permMonP p))) pZero

theorem det4P_eq_leibniz : det4P A4P = det4LeibnizP := rfl

theorem evalPoly_foldl_leibniz {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (ps : List (Nat × Nat × Nat × Nat × Int)) (acc : MPoly) :
    evalPoly r env (ps.foldl (fun a p => pAdd a (pScale p.2.2.2.2 (permMonP p))) acc) =
      r.add (evalPoly r env acc)
            (sumListR r (ps.map (fun p => r.mul (r.ofInt p.2.2.2.2) (evalPoly r env (permMonP p))))) := by
  induction ps generalizing acc with
  | nil => simp [sumListR, r.add_zero]
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, sumListR]
    rw [ih, evalPoly_pAdd, evalPoly_pScale, r.add_assoc]

theorem det4R_eq_leibniz {R : Type} (r : OrderedCommRing R) (M : Nat → Nat → R) :
    det4R r M = sumListR r (perms4.map (fun p => r.mul (r.ofInt p.2.2.2.2) (permMonR r M p))) := by
  let env : Nat → R := fun idx => M (idx / 4) (idx % 4)
  have hA : ∀ i j, i < 4 → j < 4 → evalPoly r env (A4P i j) = M i j := by
    intro i j hi hj
    simp only [A4P, evalPoly_pVar]
    have h1 : (4 * i + j) / 4 = i := by omega
    have h2 : (4 * i + j) % 4 = j := by omega
    simp [env, h1, h2]
  have h1 : evalPoly r env (det4P A4P) = det4R r M := by
    simp only [evalPoly_det4P, det4R, det3R, det2R]
    repeat rw [hA _ _ (by omega) (by omega)]
  rw [← h1, det4P_eq_leibniz, det4LeibnizP, evalPoly_foldl_leibniz, evalPoly_pZero, r.zero_add]
  apply sumListR_map_eq
  intro p hp
  simp only [perms4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [permMonP, permMonR, evalPoly_pMul]; repeat rw [hA _ _ (by omega) (by omega)])

def gen25R {R : Type} (r : OrderedCommRing R) (A : Nat → Nat → R) (idx : Nat) : R :=
  match idx with

  | 0 => r.sub (r.mul (det2R r (A 0 0) (A 0 1) (A 1 0) (A 1 1)) (det2R r (A 2 2) (A 2 3) (A 3 2) (A 3 3))) (r.mul (det2R r (A 0 2) (A 0 3) (A 1 2) (A 1 3)) (det2R r (A 2 0) (A 2 1) (A 3 0) (A 3 1))) -- Dblock
  | 1 => r.mul (det2R r (A 0 0) (A 0 1) (A 1 0) (A 1 1)) (det2R r (A 2 2) (A 2 3) (A 3 2) (A 3 3)) -- M12_12*M34_34
  | 2 => r.mul (det2R r (A 0 1) (A 0 2) (A 1 1) (A 1 2)) (det2R r (A 2 0) (A 2 3) (A 3 0) (A 3 3)) -- M12_23*M34_14
  | 3 => r.mul (det2R r (A 0 0) (A 0 1) (A 3 0) (A 3 1)) (det2R r (A 1 2) (A 1 3) (A 2 2) (A 2 3)) -- M14_12*M23_34
  | 4 => r.mul (det2R r (A 0 1) (A 0 2) (A 3 1) (A 3 2)) (det2R r (A 1 0) (A 1 3) (A 2 0) (A 2 3)) -- M14_23*M23_14
  | 5 => r.mul (det2R r (A 0 2) (A 0 3) (A 3 2) (A 3 3)) (det2R r (A 1 0) (A 1 1) (A 2 0) (A 2 1)) -- M14_34*M23_12
  | 6 => r.mul (A 0 0) (det3R r (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3)) -- a11*D234_234
  | 7 => r.mul (A 0 0) (det3R r (A 1 1) (A 1 2) (r.zero) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3)) -- a11*D234_234_W3
  | 8 => r.mul (A 0 0) (det3R r (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (r.zero) (A 3 2) (A 3 3)) -- a11*D234_234_W3T
  | 9 => r.mul (r.mul (A 0 0) (A 1 1)) (det2R r (A 2 2) (A 2 3) (A 3 2) (A 3 3)) -- a11*a22*M34_34
  | 10 => r.mul (r.mul (A 0 0) (A 1 1)) (r.mul (A 2 2) (A 3 3)) -- a11*a22*a33*a44
  | 11 => r.mul (r.mul (A 0 0) (A 3 3)) (det2R r (A 1 1) (A 1 2) (A 2 1) (A 2 2)) -- a11*a44*M23_23
  | 12 => r.mul (A 0 3) (det3R r (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2)) -- a14*D234_123
  | 13 => r.mul (A 1 3) (det3R r (A 0 0) (A 0 1) (r.zero) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2)) -- a24*D134_123_W3
  | 14 => r.mul (r.mul (A 2 2) (A 3 3)) (det2R r (A 0 0) (A 0 1) (A 1 0) (A 1 1)) -- a33*a44*M12_12
  | 15 => r.mul (A 3 0) (det3R r (A 0 1) (A 0 2) (A 0 3) (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3)) -- a41*D123_234
  | 16 => r.mul (A 3 1) (det3R r (A 0 0) (A 0 2) (A 0 3) (A 1 0) (A 1 2) (A 1 3) (r.zero) (A 2 2) (A 2 3)) -- a42*D123_134_W3T
  | 17 => r.mul (A 3 3) (det3R r (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)) -- a44*D123_123
  | 18 => r.mul (A 3 3) (det3R r (A 0 0) (A 0 1) (r.zero) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)) -- a44*D123_123_W3
  | 19 => r.mul (A 3 3) (det3R r (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (r.zero) (A 2 1) (A 2 2)) -- a44*D123_123_W3T
  | 20 => det4R r A -- detA
  | 21 => det4R r (had4R r A (mat4OfInt r T2_int)) -- detT2
  | 22 => det4R r (had4R r A (mat4OfInt r T2T_int)) -- detT2T
  | 23 => det4R r (had4R r A (mat4OfInt r T4_int)) -- detT4
  | 24 => det4R r (had4R r A (mat4OfInt r T4T_int)) -- detT4T
  | _ => r.zero

def gen25P (idx : Nat) : MPoly :=
  match idx with
  | 0 => pSub (pMul (det2P (A4P 0 0) (A4P 0 1) (A4P 1 0) (A4P 1 1)) (det2P (A4P 2 2) (A4P 2 3) (A4P 3 2) (A4P 3 3))) (pMul (det2P (A4P 0 2) (A4P 0 3) (A4P 1 2) (A4P 1 3)) (det2P (A4P 2 0) (A4P 2 1) (A4P 3 0) (A4P 3 1)))
  | 1 => pMul (det2P (A4P 0 0) (A4P 0 1) (A4P 1 0) (A4P 1 1)) (det2P (A4P 2 2) (A4P 2 3) (A4P 3 2) (A4P 3 3))
  | 2 => pMul (det2P (A4P 0 1) (A4P 0 2) (A4P 1 1) (A4P 1 2)) (det2P (A4P 2 0) (A4P 2 3) (A4P 3 0) (A4P 3 3))
  | 3 => pMul (det2P (A4P 0 0) (A4P 0 1) (A4P 3 0) (A4P 3 1)) (det2P (A4P 1 2) (A4P 1 3) (A4P 2 2) (A4P 2 3))
  | 4 => pMul (det2P (A4P 0 1) (A4P 0 2) (A4P 3 1) (A4P 3 2)) (det2P (A4P 1 0) (A4P 1 3) (A4P 2 0) (A4P 2 3))
  | 5 => pMul (det2P (A4P 0 2) (A4P 0 3) (A4P 3 2) (A4P 3 3)) (det2P (A4P 1 0) (A4P 1 1) (A4P 2 0) (A4P 2 1))
  | 6 => pMul (A4P 0 0) (det3P (A4P 1 1) (A4P 1 2) (A4P 1 3) (A4P 2 1) (A4P 2 2) (A4P 2 3) (A4P 3 1) (A4P 3 2) (A4P 3 3))
  | 7 => pMul (A4P 0 0) (det3P (A4P 1 1) (A4P 1 2) (pZero) (A4P 2 1) (A4P 2 2) (A4P 2 3) (A4P 3 1) (A4P 3 2) (A4P 3 3))
  | 8 => pMul (A4P 0 0) (det3P (A4P 1 1) (A4P 1 2) (A4P 1 3) (A4P 2 1) (A4P 2 2) (A4P 2 3) (pZero) (A4P 3 2) (A4P 3 3))
  | 9 => pMul (pMul (A4P 0 0) (A4P 1 1)) (det2P (A4P 2 2) (A4P 2 3) (A4P 3 2) (A4P 3 3))
  | 10 => pMul (pMul (A4P 0 0) (A4P 1 1)) (pMul (A4P 2 2) (A4P 3 3))
  | 11 => pMul (pMul (A4P 0 0) (A4P 3 3)) (det2P (A4P 1 1) (A4P 1 2) (A4P 2 1) (A4P 2 2))
  | 12 => pMul (A4P 0 3) (det3P (A4P 1 0) (A4P 1 1) (A4P 1 2) (A4P 2 0) (A4P 2 1) (A4P 2 2) (A4P 3 0) (A4P 3 1) (A4P 3 2))
  | 13 => pMul (A4P 1 3) (det3P (A4P 0 0) (A4P 0 1) (pZero) (A4P 2 0) (A4P 2 1) (A4P 2 2) (A4P 3 0) (A4P 3 1) (A4P 3 2))
  | 14 => pMul (pMul (A4P 2 2) (A4P 3 3)) (det2P (A4P 0 0) (A4P 0 1) (A4P 1 0) (A4P 1 1))
  | 15 => pMul (A4P 3 0) (det3P (A4P 0 1) (A4P 0 2) (A4P 0 3) (A4P 1 1) (A4P 1 2) (A4P 1 3) (A4P 2 1) (A4P 2 2) (A4P 2 3))
  | 16 => pMul (A4P 3 1) (det3P (A4P 0 0) (A4P 0 2) (A4P 0 3) (A4P 1 0) (A4P 1 2) (A4P 1 3) (pZero) (A4P 2 2) (A4P 2 3))
  | 17 => pMul (A4P 3 3) (det3P (A4P 0 0) (A4P 0 1) (A4P 0 2) (A4P 1 0) (A4P 1 1) (A4P 1 2) (A4P 2 0) (A4P 2 1) (A4P 2 2))
  | 18 => pMul (A4P 3 3) (det3P (A4P 0 0) (A4P 0 1) (pZero) (A4P 1 0) (A4P 1 1) (A4P 1 2) (A4P 2 0) (A4P 2 1) (A4P 2 2))
  | 19 => pMul (A4P 3 3) (det3P (A4P 0 0) (A4P 0 1) (A4P 0 2) (A4P 1 0) (A4P 1 1) (A4P 1 2) (pZero) (A4P 2 1) (A4P 2 2))
  | 20 => det4P A4P
  | 21 => det4P (had4P A4P (mat4OfIntP T2_int))
  | 22 => det4P (had4P A4P (mat4OfIntP T2T_int))
  | 23 => det4P (had4P A4P (mat4OfIntP T4_int))
  | 24 => det4P (had4P A4P (mat4OfIntP T4T_int))
  | _ => pZero

def gen25Coeffs : List (List Int) := [
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1],
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 1, -1],
  [0, 0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1],
  [0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1],
  [1, -1, -1, 0, 1, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 0, 1, 0, -1, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
]


def linCombPermsP (cs : List Int) : MPoly :=
  (perms4.zip cs).foldl (fun acc pc => pAdd acc (pScale pc.2 (permMonP pc.1))) pZero

theorem gen25P_eq_linComb :
    (List.range 25).all (fun i => eqMPoly (gen25P i) (linCombPermsP (gen25Coeffs[i]!))) = true := rfl

theorem evalPoly_foldl_linComb {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (pcs : List ((Nat × Nat × Nat × Nat × Int) × Int)) (acc : MPoly) :
    evalPoly r env (pcs.foldl (fun a pc => pAdd a (pScale pc.2 (permMonP pc.1))) acc) =
      r.add (evalPoly r env acc)
            (sumListR r (pcs.map (fun pc => r.mul (r.ofInt pc.2) (evalPoly r env (permMonP pc.1))))) := by
  induction pcs generalizing acc with
  | nil => simp [sumListR, r.add_zero]
  | cons pc pcs ih =>
    simp only [List.foldl_cons, List.map_cons, sumListR]
    rw [ih, evalPoly_pAdd, evalPoly_pScale, r.add_assoc]

theorem gen25R_eq_linComb {R : Type} (r : OrderedCommRing R) (A : Nat → Nat → R)
    (i : Nat) (hi : i < 25) :
    gen25R r A i =
      sumListR r ((perms4.zip (gen25Coeffs[i]!)).map (fun pc => r.mul (r.ofInt pc.2) (permMonR r A pc.1))) := by
  let env : Nat → R := fun idx => A (idx / 4) (idx % 4)
  have hA : ∀ a b, a < 4 → b < 4 → evalPoly r env (A4P a b) = A a b := by
    intro a b ha hb
    simp only [A4P, evalPoly_pVar]
    have h1 : (4 * a + b) / 4 = a := by omega
    have h2 : (4 * a + b) % 4 = b := by omega
    simp [env, h1, h2]
  have hpe : ∀ p ∈ perms4, evalPoly r env (permMonP p) = permMonR r A p := by
    intro p hp
    simp only [perms4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [permMonP, permMonR, evalPoly_pMul]; repeat rw [hA _ _ (by omega) (by omega)])
  have hgen_eq : gen25P i = linCombPermsP (gen25Coeffs[i]!) := by
    have hall := List.all_eq_true.mp gen25P_eq_linComb i (List.mem_range.mpr hi)
    exact eqMPoly_eq_true hall
  have hgen_eval : evalPoly r env (gen25P i) = gen25R r A i := by
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
                  i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
                  i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl <;>
    (simp only [gen25P, gen25R, had4P, had4R, mat4OfIntP, mat4OfInt,
                evalPoly_det4P, evalPoly_det3P, evalPoly_det2P, evalPoly_pMul, evalPoly_pSub,
                evalPoly_pConst, evalPoly_pZero, det4R, det3R, det2R];
     repeat rw [hA _ _ (by omega) (by omega)])
  rw [← hgen_eval, hgen_eq, linCombPermsP, evalPoly_foldl_linComb, evalPoly_pZero, r.zero_add]
  apply sumListR_map_eq
  intro pc hpc
  have hp : pc.1 ∈ perms4 := (List.of_mem_zip hpc).1
  rw [hpe pc.1 hp]

def groupMons45 : List MPoly := [
  [([0, 0, 1, 0, 0, 1, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1], 1), ([0, 0, 1, 0, 0, 1, 2, 0, 2, 0, 0, 0, 1, 1], 1), ([0, 0, 1, 0, 0, 1, 2, 0, 2, 0, 1, 0, 1], 1), ([0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 0, 0, 1, 1, 1], 1), ([0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 1, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1], 1), ([0, 0, 1, 1, 0, 0, 2, 0, 2, 0, 0, 0, 1, 1], 1), ([0, 0, 1, 1, 0, 0, 2, 0, 2, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 1], 1), ([0, 0, 1, 1, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 2], 1), ([0, 0, 1, 1, 2, 0, 2, 2, 0, 0, 1, 0, 1, 0, 2], 1), ([1, 0, 1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1], 1), ([1, 0, 1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 1], 1), ([1, 0, 1, 0, 0, 0, 2, 0, 2, 0, 1, 0, 1], 1), ([1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 1], 1), ([1, 0, 1, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 2], 1), ([1, 0, 1, 0, 2, 0, 2, 2, 0, 0, 1, 0, 1, 0, 2], 1)],
  [([0, 0, 0, 1, 2, 0, 1, 3, 0, 0, 0, 0, 0, 1, 2], 1), ([0, 0, 0, 1, 2, 0, 1, 3, 0, 0, 0, 1, 0, 1, 1], 1), ([0, 0, 0, 1, 2, 0, 1, 3, 0, 0, 1, 0, 0, 0, 2], 1), ([0, 0, 0, 1, 2, 0, 1, 3, 0, 0, 1, 2], 1), ([0, 1, 0, 1, 1, 0, 1, 3, 0, 0, 0, 0, 0, 1, 2], 1), ([0, 1, 0, 1, 1, 0, 1, 3, 0, 0, 0, 1, 0, 1, 1], 1), ([0, 1, 0, 1, 1, 0, 1, 3, 0, 0, 1, 0, 0, 0, 2], 1), ([0, 1, 0, 1, 1, 0, 1, 3, 0, 0, 1, 2], 1), ([1, 0, 0, 0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 1, 2], 1), ([1, 0, 0, 0, 2, 0, 1, 3, 0, 0, 0, 1, 0, 1, 1], 1), ([1, 0, 0, 0, 2, 0, 1, 3, 0, 0, 1, 0, 0, 0, 2], 1), ([1, 0, 0, 0, 2, 0, 1, 3, 0, 0, 1, 2], 1), ([1, 2, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 1, 2], 1), ([1, 2, 0, 0, 0, 0, 1, 3, 0, 0, 0, 1, 0, 1, 1], 1), ([1, 2, 0, 0, 0, 0, 1, 3, 0, 0, 1, 0, 0, 0, 2], 1), ([1, 2, 0, 0, 0, 0, 1, 3, 0, 0, 1, 2], 1)],
  [([0, 0, 0, 0, 1, 0, 1, 2, 0, 1, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 1, 0, 1, 2, 0, 1, 0, 1], 1), ([0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 1, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, 1], 1), ([0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 0, 1, 0, 1], 1), ([0, 1, 0, 1, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 1, 0, 1, 0, 0, 1, 2, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 1, 0, 1, 0, 0, 1, 2, 1, 0, 0, 1, 0, 1], 1)],
  [([0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 1, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 1, 1], 1), ([0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, 1, 1], 1), ([0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 1, 0, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 1, 1], 1), ([0, 1, 0, 1, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 1], 1), ([0, 1, 0, 1, 0, 0, 1, 2, 1, 0, 1, 0, 0, 0, 1], 1), ([0, 1, 0, 1, 0, 0, 1, 2, 1, 0, 1, 1], 1)],
  [([0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 0, 1, 0, 1], 1), ([1, 0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([1, 0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 1, 0, 1], 1), ([1, 1, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([1, 1, 0, 0, 0, 0, 1, 2, 1, 0, 0, 1, 0, 0, 0, 1], 1), ([1, 1, 0, 0, 0, 0, 1, 2, 1, 0, 0, 1, 0, 1], 1)],
  [([0, 0, 0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 1, 1, 1, 2, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 1, 1, 2, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1], 1)],
  [([0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 1, 0, 0, 0, 1], 1), ([0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 1, 1], 1), ([1, 0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 1, 1], 1), ([1, 0, 0, 0, 1, 0, 1, 2, 1, 0, 1, 0, 0, 0, 1], 1), ([1, 0, 0, 0, 1, 0, 1, 2, 1, 0, 1, 1], 1), ([1, 1, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 1], 1), ([1, 1, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 0, 0, 1], 1), ([1, 1, 0, 0, 0, 0, 1, 2, 1, 0, 1, 1], 1)],
  [([0, 0, 0, 1, 2, 0, 1, 3, 0, 0, 1, 1, 0, 0, 1], 1), ([0, 1, 0, 1, 1, 0, 1, 3, 0, 0, 1, 1, 0, 0, 1], 1), ([1, 0, 0, 0, 2, 0, 1, 3, 0, 0, 1, 1, 0, 0, 1], 1), ([1, 1, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0, 1, 2], 1), ([1, 1, 0, 0, 1, 0, 1, 3, 0, 0, 0, 1, 0, 1, 1], 1), ([1, 1, 0, 0, 1, 0, 1, 3, 0, 0, 1, 0, 0, 0, 2], 1), ([1, 1, 0, 0, 1, 0, 1, 3, 0, 0, 1, 2], 1), ([1, 2, 0, 0, 0, 0, 1, 3, 0, 0, 1, 1, 0, 0, 1], 1)],
  [([0, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 1, 1], 1), ([0, 1, 1, 0, 0, 1, 2, 1, 1, 0, 1, 0, 1, 0, 1], 1), ([0, 1, 1, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 1], 1), ([0, 1, 1, 1, 0, 0, 2, 1, 1, 0, 1, 0, 1, 0, 1], 1), ([0, 1, 1, 1, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 2], 1), ([0, 1, 1, 1, 1, 0, 2, 2, 0, 0, 1, 0, 1, 0, 2], 1)],
  [([0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 0, 1, 1, 0, 0, 1], 1), ([0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 0, 1, 1, 1], 1), ([0, 0, 1, 1, 2, 0, 2, 2, 0, 0, 0, 1, 1, 1, 1], 1), ([1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 1, 1, 0, 0, 1], 1), ([1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 1, 1, 1], 1), ([1, 0, 1, 0, 2, 0, 2, 2, 0, 0, 0, 1, 1, 1, 1], 1)],
  [([0, 1, 2, 0, 0, 0, 3, 0, 0, 1, 0, 1, 2], 1), ([0, 1, 2, 0, 0, 1, 3, 0, 1, 0, 0, 1, 2, 0, 0, 1], 1), ([0, 1, 2, 0, 0, 1, 3, 0, 1, 0, 0, 1, 2, 1], 1), ([0, 1, 2, 1, 0, 0, 3, 0, 1, 0, 0, 1, 2, 0, 0, 1], 1), ([0, 1, 2, 1, 0, 0, 3, 0, 1, 0, 0, 1, 2, 1], 1), ([0, 1, 2, 1, 1, 0, 3, 1, 0, 0, 0, 1, 2, 1, 1], 1)],
  [([0, 1, 1, 0, 0, 0, 2, 1, 0, 1, 0, 1, 1], 1), ([0, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 1, 0, 0, 1], 1), ([0, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1, 1, 1], 1), ([0, 1, 1, 1, 0, 0, 2, 1, 1, 0, 0, 1, 1, 0, 0, 1], 1), ([0, 1, 1, 1, 0, 0, 2, 1, 1, 0, 0, 1, 1, 1], 1)],
  [([0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 1, 1, 1], 1), ([0, 0, 1, 1, 2, 0, 2, 2, 0, 0, 1, 1, 1, 0, 1], 1), ([1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 1, 1, 1], 1), ([1, 0, 1, 0, 2, 0, 2, 2, 0, 0, 1, 1, 1, 0, 1], 1)],
  [([1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 1], 1), ([1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 1, 0, 1, 0, 1], 1), ([1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 2], 1), ([1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 1, 0, 1, 0, 2], 1)],
  [([0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 0, 0, 1, 1, 1], 1), ([0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 1, 0, 1, 0, 1], 1), ([1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 1, 1], 1), ([1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 1, 0, 1, 0, 1], 1)],
  [([0, 1, 2, 0, 0, 1, 3, 0, 1, 0, 1, 1, 2], 1), ([0, 1, 2, 1, 0, 0, 3, 0, 1, 0, 1, 1, 2], 1), ([0, 1, 2, 1, 1, 0, 3, 1, 0, 0, 1, 1, 2, 0, 1], 1)],
  [([1, 1, 2, 0, 0, 0, 3, 0, 1, 0, 0, 1, 2, 0, 0, 1], 1), ([1, 1, 2, 0, 0, 0, 3, 0, 1, 0, 0, 1, 2, 1], 1), ([1, 1, 2, 0, 1, 0, 3, 1, 0, 0, 0, 1, 2, 1, 1], 1)],
  [([0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1], 1), ([0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 0, 1, 1, 0, 0, 1], 1), ([0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 0, 1, 1, 1], 1)],
  [([0, 1, 1, 0, 0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 1], 1), ([0, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 1], 1), ([0, 1, 1, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 1], 1)],
  [([0, 0, 1, 0, 0, 0, 2, 0, 1, 1, 0, 0, 1], 1), ([0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 0, 1, 0, 1], 1), ([0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 1], 1)],
  [([0, 0, 1, 1, 2, 0, 2, 2, 0, 0, 1, 2, 1], 1), ([1, 0, 1, 0, 2, 0, 2, 2, 0, 0, 1, 2, 1], 1)],
  [([1, 2, 1, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 2], 1), ([1, 2, 1, 0, 0, 0, 2, 2, 0, 0, 1, 0, 1, 0, 2], 1)],
  [([0, 1, 1, 0, 0, 1, 2, 1, 1, 0, 1, 1, 1], 1), ([0, 1, 1, 1, 0, 0, 2, 1, 1, 0, 1, 1, 1], 1)],
  [([1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 1, 1, 0, 0, 1], 1), ([1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 1, 1, 1], 1)],
  [([1, 1, 2, 0, 0, 0, 3, 0, 1, 0, 1, 1, 2], 1), ([1, 1, 2, 0, 1, 0, 3, 1, 0, 0, 1, 1, 2, 0, 1], 1)],
  [([0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 1, 1, 1], 1)],
  [([1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 1], 1)],
  [([1, 2, 3, 0, 0, 0, 4, 0, 0, 0, 1, 2, 3], 1)],
  [([1, 2, 2, 0, 0, 0, 3, 1, 0, 0, 0, 1, 2, 1, 1], 1)],
  [([0, 1, 2, 1, 1, 0, 3, 1, 0, 0, 1, 2, 2], 1)],
  [([0, 0, 0, 0, 0, 0, 1, 1, 1, 1], 1)],
  [([1, 1, 2, 0, 1, 0, 3, 1, 0, 0, 1, 2, 2], 1)],
  [([1, 2, 2, 0, 0, 0, 3, 1, 0, 0, 1, 1, 2, 0, 1], 1)],
  [([1, 2, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 1, 1], 1)],
  [([0, 1, 1, 1, 1, 0, 2, 2, 0, 0, 1, 2, 1], 1)],
  [([0, 1, 1, 1, 1, 0, 2, 2, 0, 0, 0, 1, 1, 1, 1], 1)],
  [([0, 1, 1, 1, 1, 0, 2, 2, 0, 0, 1, 1, 1, 0, 1], 1)],
  [([1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 0, 1, 1, 1, 1], 1)],
  [([1, 2, 2, 0, 0, 0, 3, 1, 0, 0, 1, 2, 2], 1)],
  [([1, 2, 1, 0, 0, 0, 2, 2, 0, 0, 1, 2, 1], 1)],
  [([1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 1, 2, 1], 1)],
  [([1, 2, 1, 0, 0, 0, 2, 2, 0, 0, 1, 1, 1, 0, 1], 1)],
  [([1, 1, 0, 0, 1, 0, 1, 3, 0, 0, 1, 1, 0, 0, 1], 1)],
  [([1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 1, 1, 1], 1)],
  [([1, 1, 1, 0, 1, 0, 2, 2, 0, 0, 1, 1, 1, 0, 1], 1)],
]

def groupVecs45 : List (List Int) := [
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, -2, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, -2, -2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 0, 1, 0, -1, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, -2, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, -2, -1, 1, 1, -1, -2, 2, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [2, -2, -1, 1, 1, -1, -2, 2, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, -2, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 0, 1, 0, -1, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 1, -1, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, -2, -2, 0, 2, 0, -1, 1, 1, 0, -1, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [2, -2, -2, 2, 0, 0, -1, 1, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, -2, -1, 1, 1, -1, -2, 2, 1, -1, -1, 1, 1, -1, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0],
  [1, -1, -1, 0, 1, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1],
  [1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 1, -1, -1, 1, 1, 0, -1, 0, 1, -1, -1, 0, 1, 0, -1, 1, 1, 0, -1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, -2, -2, 2, 2, -2, -2, 2, 1, -1, -1, 1, 2, -2, -1, 1, 1, -1, -2, 2, 1, -1, -1, 1],
  [2, -2, -2, 2, 2, -2, -2, 2, 2, -2, -2, 2, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1],
  [2, -2, -2, 2, 2, -2, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [2, -2, -2, 2, 2, -2, -1, 1, 1, 0, -1, 0, 1, -1, -1, 0, 1, 0, -1, 1, 1, 0, -1, 0],
  [2, -1, -2, 1, 1, -1, -1, 1, 1, 0, -1, 0, 1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [3, -3, -3, 2, 3, -2, -2, 2, 2, 0, -2, 0, 1, -1, -1, 0, 1, 0, -1, 1, 1, 0, -1, 0],
  [3, -3, -3, 3, 2, -2, -2, 2, 1, -1, -1, 1, 2, -2, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [3, -3, -3, 3, 3, -3, -2, 2, 2, -2, -2, 2, 2, -2, -2, 2, 2, -2, -2, 2, 2, -2, -2, 2],
  [3, -3, -3, 3, 3, -3, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1],
  [4, -4, -4, 4, 4, -4, -2, 2, 1, -1, -1, 1, 2, -2, -1, 1, 1, -1, -2, 2, 1, -1, -1, 1],
  [4, -4, -4, 4, 4, -4, -2, 2, 2, -2, -2, 2, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1],
  [4, -4, -4, 4, 4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4, -4, -2, 2, 2, -2, -2, 2, 1, -1, -1, 1, 1, -1, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0],
  [6, -6, -5, 5, 5, -5, -4, 4, 2, -2, -2, 2, 2, -2, -1, 1, 1, -1, -2, 2, 1, -1, -1, 1],
]

def groupDecomp45 : List (List (Int × Nat)) := [
  [(1, 1)],
  [(1, 6)],
  [(1, 11)],
  [(1, 8)],
  [(1, 7)],
  [(1, 9)],
  [(1, 6), (1, 9)],
  [(2, 6)],
  [(1, 23)],
  [(1, 24)],
  [(1, 17)],
  [(1, 17), (1, 11)],
  [(1, 21), (1, 1), (1, 16)],
  [(1, 23), (1, 1), (1, 3)],
  [(2, 1)],
  [(1, 23), (1, 5)],
  [(1, 24), (1, 2)],
  [(1, 19)],
  [(1, 18)],
  [(1, 14)],
  [(1, 21), (1, 16)],
  [(1, 23), (1, 3)],
  [(1, 23), (1, 5), (1, 8)],
  [(1, 24), (1, 2), (1, 7)],
  [(1, 20), (1, 0)],
  [(1, 21)],
  [(1, 22)],
  [(1, 20)],
  [(1, 20), (1, 12)],
  [(1, 20), (1, 15)],
  [(1, 10)],
  [(1, 20), (1, 21), (1, 16)],
  [(1, 20), (1, 22), (1, 13)],
  [(1, 20), (1, 6), (1, 12)],
  [(1, 20), (1, 6), (1, 15)],
  [(1, 4), (1, 6), (1, 17)],
  [(1, 20), (1, 23), (1, 6), (1, 15)],
  [(1, 20), (1, 24), (1, 6), (1, 12)],
  [(2, 20), (1, 6)],
  [(1, 20), (2, 6)],
  [(1, 20), (1, 21), (2, 6), (1, 16)],
  [(1, 20), (1, 22), (2, 6), (1, 13)],
  [(4, 6)],
  [(1, 20), (1, 0), (1, 6), (1, 9)],
  [(1, 20), (1, 21), (1, 22), (1, 1), (2, 6), (1, 13), (1, 16)],
]


def b4PermProdP (p : Nat × Nat × Nat × Nat × Int) : MPoly :=
  pScale p.2.2.2.2 (pMul (pMul (B4Pf 0 p.1) (B4Pf 1 p.2.1)) (pMul (B4Pf 2 p.2.2.1) (B4Pf 3 p.2.2.2.1)))

def rhsPermSumP (pidx : Nat) : MPoly :=
  (List.range 45).foldl (fun acc g => pAdd acc (pScale ((groupVecs45[g]!)[pidx]!) (groupMons45[g]!))) pZero

theorem pieceA_check :
    (List.range 24).all (fun pidx => eqMPoly (b4PermProdP (perms4[pidx]!)) (rhsPermSumP pidx)) = true := rfl

def decompCoeffAt (g pidx : Nat) : Int :=
  (groupDecomp45[g]!).foldl (fun acc wg => acc + wg.1 * ((gen25Coeffs[wg.2]!)[pidx]!)) 0

theorem pieceB_check :
    (List.range 45).all (fun g =>
      (List.range 24).all (fun pidx => eqInt (decompCoeffAt g pidx) ((groupVecs45[g]!)[pidx]!))) = true := rfl

theorem groupMons45_all_pos :
    (List.range 45).all (fun g => (groupMons45[g]!).all (fun t => isNonnegInt t.2)) = true := rfl

theorem groupDecomp45_valid :
    (List.range 45).all (fun g => (groupDecomp45[g]!).all (fun wg => isNonnegInt wg.1 && Nat.blt wg.2 25)) = true := rfl

theorem evalPoly_foldl_rhsPerm {R : Type} (r : OrderedCommRing R) (env : Nat → R)
    (pidx : Nat) (gs : List Nat) (acc : MPoly) :
    evalPoly r env (gs.foldl (fun a g => pAdd a (pScale ((groupVecs45[g]!)[pidx]!) (groupMons45[g]!))) acc) =
      r.add (evalPoly r env acc)
            (sumListR r (gs.map (fun g => r.mul (r.ofInt ((groupVecs45[g]!)[pidx]!)) (evalPoly r env (groupMons45[g]!))))) := by
  induction gs generalizing acc with
  | nil => simp [sumListR, r.add_zero]
  | cons g gs ih =>
    simp only [List.foldl_cons, List.map_cons, sumListR]
    rw [ih, evalPoly_pAdd, evalPoly_pScale, r.add_assoc]

theorem sum_foldl_decompCoeff {R : Type} (r : OrderedCommRing R) (pidx : Nat)
    (wgs : List (Int × Nat)) (acc : Int) :
    r.ofInt (wgs.foldl (fun a wg => a + wg.1 * ((gen25Coeffs[wg.2]!)[pidx]!)) acc) =
      r.add (r.ofInt acc)
            (sumListR r (wgs.map (fun wg => r.mul (r.ofInt wg.1) (r.ofInt ((gen25Coeffs[wg.2]!)[pidx]!))))) := by
  induction wgs generalizing acc with
  | nil => simp [sumListR, r.add_zero]
  | cons wg wgs ih =>
    simp only [List.foldl_cons, List.map_cons, sumListR]
    rw [ih, r.ofInt_add, r.ofInt_mul, r.add_assoc]

def evalGroupCoeffR {R : Type} (r : OrderedCommRing R) (A : Nat → Nat → R) (g : Nat) : R :=
  sumListR r ((groupDecomp45[g]!).map (fun wg => r.mul (r.ofInt wg.1) (gen25R r A wg.2)))

theorem list_zip_eq_range {α β : Type} [Inhabited α] [Inhabited β]
    (xs : List α) (ys : List β) (n : Nat) (hx : xs.length = n) (hy : ys.length = n) :
    xs.zip ys = (List.range n).map (fun i => (xs[i]!, ys[i]!)) := by
  apply List.ext_getElem
  · rw [List.length_zip, hx, hy, List.length_map, List.length_range]; omega
  · intro i hi1 hi2
    have hin : i < n := by rw [List.length_map, List.length_range] at hi2; exact hi2
    have hix : i < xs.length := by omega
    have hiy : i < ys.length := by omega
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [getElem!_pos xs i hix, getElem!_pos ys i hiy]

theorem evalGroupCoeffR_eq_permSum {R : Type} (r : OrderedCommRing R) (A : Nat → Nat → R)
    (g : Nat) (hg : g < 45) :
    evalGroupCoeffR r A g =
      sumListR r ((List.range 24).map (fun pidx => r.mul (r.ofInt ((groupVecs45[g]!)[pidx]!)) (permMonR r A (perms4[pidx]!)))) := by
  unfold evalGroupCoeffR
  have hwg_all := List.all_eq_true.mp groupDecomp45_valid g (List.mem_range.mpr hg)
  have hstep1 :
      sumListR r ((groupDecomp45[g]!).map (fun wg => r.mul (r.ofInt wg.1) (gen25R r A wg.2))) =
      sumListR r ((groupDecomp45[g]!).map (fun wg =>
        sumListR r ((List.range 24).map (fun pidx =>
          r.mul (r.mul (r.ofInt wg.1) (r.ofInt ((gen25Coeffs[wg.2]!)[pidx]!))) (permMonR r A (perms4[pidx]!)))))) := by
    apply sumListR_map_eq
    intro wg hmem
    have hpair := List.all_eq_true.mp hwg_all wg hmem
    simp only [Bool.and_eq_true] at hpair
    have hlt25 : wg.2 < 25 := Nat.le_of_ble_eq_true hpair.2
    rw [gen25R_eq_linComb r A wg.2 hlt25, ← sumListR_map_mul_left]
    have hlen_p : perms4.length = 24 := rfl
    have hlen_c : (gen25Coeffs[wg.2]!).length = 24 := by
      have hall : (List.range 25).all (fun k => Nat.beq (gen25Coeffs[k]!).length 24) = true := rfl
      exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp hall wg.2 (List.mem_range.mpr hlt25))
    rw [list_zip_eq_range perms4 (gen25Coeffs[wg.2]!) 24 hlen_p hlen_c, List.map_map]
    apply sumListR_map_eq
    intro pidx _
    simp only [Function.comp_apply, r.mul_assoc]
  rw [hstep1, sumListR_swap]
  apply sumListR_map_eq
  intro pidx hpidx
  have hpidx_lt : pidx < 24 := List.mem_range.mp hpidx
  rw [sumListR_map_mul_right]
  have hBg1 := List.all_eq_true.mp pieceB_check g (List.mem_range.mpr hg)
  have hBg := eqInt_eq_true (List.all_eq_true.mp hBg1 pidx (List.mem_range.mpr hpidx_lt))
  rw [← hBg]
  unfold decompCoeffAt
  have hsum := sum_foldl_decompCoeff r pidx (groupDecomp45[g]!) 0
  rw [r.ofInt_zero, r.zero_add] at hsum
  rw [hsum]

theorem master_identity_4x4 {R : Type} (r : OrderedCommRing R)
    (A : Nat → Nat → R) (env : Nat → R) :
    det4R r (had4R r A (B4R r env)) =
      sumListR r ((List.range 45).map (fun g => r.mul (evalPoly r env (groupMons45[g]!)) (evalGroupCoeffR r A g))) := by
  rw [det4R_eq_leibniz]
  have hlen_p : perms4.length = 24 := rfl
  have hp_eq : perms4 = (List.range 24).map (fun pidx => perms4[pidx]!) := by
    apply List.ext_getElem
    · simp [hlen_p]
    · intro n hn1 _
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem!_pos perms4 n hn1]
  have h_reidx :
      sumListR r (perms4.map (fun p => r.mul (r.ofInt p.2.2.2.2) (permMonR r (had4R r A (B4R r env)) p))) =
      sumListR r ((List.range 24).map (fun pidx =>
        r.mul (r.ofInt (perms4[pidx]!).2.2.2.2) (permMonR r (had4R r A (B4R r env)) (perms4[pidx]!)))) := by
    rw [hp_eq, List.map_map]; rfl
  rw [h_reidx]
  have hstepA :
      sumListR r ((List.range 24).map (fun pidx =>
        r.mul (r.ofInt (perms4[pidx]!).2.2.2.2) (permMonR r (had4R r A (B4R r env)) (perms4[pidx]!)))) =
      sumListR r ((List.range 24).map (fun pidx =>
        sumListR r ((List.range 45).map (fun g =>
          r.mul (evalPoly r env (groupMons45[g]!))
                (r.mul (r.ofInt ((groupVecs45[g]!)[pidx]!)) (permMonR r A (perms4[pidx]!))))))) := by
    apply sumListR_map_eq
    intro pidx hpidx
    have hp_lt : pidx < 24 := List.mem_range.mp hpidx
    have hp_bnds : (perms4[pidx]!).1 < 4 ∧ (perms4[pidx]!).2.1 < 4 ∧ (perms4[pidx]!).2.2.1 < 4 ∧ (perms4[pidx]!).2.2.2.1 < 4 := by
      have hall : (List.range 24).all (fun k =>
        Nat.blt (perms4[k]!).1 4 && Nat.blt (perms4[k]!).2.1 4 && Nat.blt (perms4[k]!).2.2.1 4 && Nat.blt (perms4[k]!).2.2.2.1 4) = true := rfl
      have h1 := List.all_eq_true.mp hall pidx (List.mem_range.mpr hp_lt)
      simp only [Bool.and_eq_true] at h1
      exact ⟨Nat.le_of_ble_eq_true h1.1.1.1, Nat.le_of_ble_eq_true h1.1.1.2, Nat.le_of_ble_eq_true h1.1.2, Nat.le_of_ble_eq_true h1.2⟩
    have hsplit :
        r.mul (r.ofInt (perms4[pidx]!).2.2.2.2) (permMonR r (had4R r A (B4R r env)) (perms4[pidx]!)) =
        r.mul (evalPoly r env (b4PermProdP (perms4[pidx]!))) (permMonR r A (perms4[pidx]!)) := by
      simp only [permMonR, had4R, b4PermProdP, evalPoly_pScale, evalPoly_pMul]
      rw [evalPoly_B4Pf r env 0 _ (by omega) hp_bnds.1,
          evalPoly_B4Pf r env 1 _ (by omega) hp_bnds.2.1,
          evalPoly_B4Pf r env 2 _ (by omega) hp_bnds.2.2.1,
          evalPoly_B4Pf r env 3 _ (by omega) hp_bnds.2.2.2]
      generalize (perms4[pidx]!).1 = c0
      generalize (perms4[pidx]!).2.1 = c1
      generalize (perms4[pidx]!).2.2.1 = c2
      generalize (perms4[pidx]!).2.2.2.1 = c3
      generalize r.ofInt (perms4[pidx]!).2.2.2.2 = s
      generalize A 0 c0 = a0; generalize A 1 c1 = a1; generalize A 2 c2 = a2; generalize A 3 c3 = a3
      generalize B4R r env 0 c0 = b0; generalize B4R r env 1 c1 = b1
      generalize B4R r env 2 c2 = b2; generalize B4R r env 3 c3 = b3
      have swap4 : ∀ x0 x1 y0 y1 : R, r.mul (r.mul x0 y0) (r.mul x1 y1) = r.mul (r.mul x0 x1) (r.mul y0 y1) := by
        intro x0 x1 y0 y1
        calc
          r.mul (r.mul x0 y0) (r.mul x1 y1)
            = r.mul x0 (r.mul y0 (r.mul x1 y1)) := r.mul_assoc _ _ _
          _ = r.mul x0 (r.mul x1 (r.mul y0 y1)) := by rw [← r.mul_assoc y0, r.mul_comm y0 x1, r.mul_assoc]
          _ = r.mul (r.mul x0 x1) (r.mul y0 y1) := (r.mul_assoc _ _ _).symm
      rw [swap4 a0 a1 b0 b1, swap4 a2 a3 b2 b3, swap4 (r.mul a0 a1) (r.mul a2 a3) (r.mul b0 b1) (r.mul b2 b3)]
      rw [r.mul_comm (r.mul (r.mul a0 a1) (r.mul a2 a3)), ← r.mul_assoc]
    rw [hsplit]
    have hA_eq := eqMPoly_eq_true (List.all_eq_true.mp pieceA_check pidx (List.mem_range.mpr hp_lt))
    rw [hA_eq, rhsPermSumP, evalPoly_foldl_rhsPerm, evalPoly_pZero, r.zero_add]
    rw [← sumListR_map_mul_right]
    apply sumListR_map_eq
    intro g _
    rw [r.mul_comm (r.ofInt _), r.mul_assoc]
  rw [hstepA, sumListR_swap]
  apply sumListR_map_eq
  intro g hg
  have hg_lt : g < 45 := List.mem_range.mp hg
  rw [sumListR_map_mul_left, ← evalGroupCoeffR_eq_permSum r A g hg_lt]

theorem hadamard_core_4x4_nonneg {R : Type} (r : OrderedCommRing R)
    (A : Nat → Nat → R) (env : Nat → R)
    (henv : ∀ i, r.le r.zero (env i))
    (hgen : ∀ k, k < 25 → r.le r.zero (gen25R r A k)) :
    r.le r.zero (det4R r (had4R r A (B4R r env))) := by
  rw [master_identity_4x4]
  apply sumListR_nonneg
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  rcases hx with ⟨g, hg, rfl⟩
  apply r.mul_nonneg
  · have hpos := List.all_eq_true.mp groupMons45_all_pos g (List.mem_range.mpr hg)
    exact evalPoly_nonneg r env henv (groupMons45[g]!) hpos
  · unfold evalGroupCoeffR
    apply sumListR_nonneg
    intro y hy
    simp only [List.mem_map] at hy
    rcases hy with ⟨wg, hwg, rfl⟩
    have hval1 := List.all_eq_true.mp groupDecomp45_valid g (List.mem_range.mpr hg)
    have hval2 := List.all_eq_true.mp hval1 wg hwg
    simp only [Bool.and_eq_true] at hval2
    have hwn : r.le r.zero (r.ofInt wg.1) := by
      cases hw : wg.1 with
      | ofNat n => exact r.ofNat_nonneg n
      | negSucc n => have hc := hval2.1; rw [hw] at hc; cases hc
    exact r.mul_nonneg _ _ hwn (hgen wg.2 (Nat.le_of_ble_eq_true hval2.2))

theorem oppenheim_tn4 {R : Type} (r : OrderedCommRing R)
    (A : Nat → Nat → R) (env : Nat → R)
    (henv : ∀ i, r.le r.zero (env i))
    (hgen : ∀ k, k < 25 → r.le r.zero (gen25R r A k)) :
    r.le (r.mul (r.mul (r.mul (A 0 0) (A 1 1)) (r.mul (A 2 2) (A 3 3)))
                (r.mul (r.mul (env 6) (env 7)) (r.mul (env 8) (env 9))))
         (det4R r (had4R r A (B4R r env))) := by
  rw [master_identity_4x4]
  have hterm_nonneg : ∀ g, g < 45 →
      r.le r.zero (r.mul (evalPoly r env (groupMons45[g]!)) (evalGroupCoeffR r A g)) := by
    intro g hg
    apply r.mul_nonneg
    · have hpos := List.all_eq_true.mp groupMons45_all_pos g (List.mem_range.mpr hg)
      exact evalPoly_nonneg r env henv (groupMons45[g]!) hpos
    · unfold evalGroupCoeffR
      apply sumListR_nonneg
      intro y hy
      simp only [List.mem_map] at hy
      rcases hy with ⟨wg, hwg, rfl⟩
      have hval1 := List.all_eq_true.mp groupDecomp45_valid g (List.mem_range.mpr hg)
      have hval2 := List.all_eq_true.mp hval1 wg hwg
      simp only [Bool.and_eq_true] at hval2
      have hwn : r.le r.zero (r.ofInt wg.1) := by
        cases hw : wg.1 with
        | ofNat n => exact r.ofNat_nonneg n
        | negSucc n => have hc := hval2.1; rw [hw] at hc; cases hc
      exact r.mul_nonneg _ _ hwn (hgen wg.2 (Nat.le_of_ble_eq_true hval2.2))
  have hle_mem : ∀ (xs : List R) (x : R), x ∈ xs → (∀ y ∈ xs, r.le r.zero y) → r.le x (sumListR r xs) := by
    intro xs x hx hall
    induction xs with
    | nil => cases hx
    | cons a as ih =>
      simp only [sumListR]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact r.le_add_of_nonneg_right (sumListR_nonneg r as (fun y hy => hall y (List.mem_cons_of_mem x hy)))
      · have h1 := ih hmem (fun y hy => hall y (List.mem_cons_of_mem a hy))
        have h2 := r.le_add_of_nonneg_left (hall a (List.mem_cons_self ..)) (b := sumListR r as)
        exact r.le_trans _ _ _ h1 h2
  have hd_eq :
      r.mul (evalPoly r env (groupMons45[30]!)) (evalGroupCoeffR r A 30) =
      r.mul (r.mul (r.mul (A 0 0) (A 1 1)) (r.mul (A 2 2) (A 3 3)))
            (r.mul (r.mul (env 6) (env 7)) (r.mul (env 8) (env 9))) := by
    have hgm : groupMons45[30]! = [([0,0,0,0,0,0,1,1,1,1], 1)] := rfl
    have hgd : groupDecomp45[30]! = [(1, 10)] := rfl
    rw [hgm, evalGroupCoeffR, hgd]
    simp only [evalPoly, evalMon, evalMon.go, OrderedCommRing.pow, sumListR, List.map_cons, List.map_nil,
               gen25R, r.ofInt_one, r.one_mul, r.mul_one, r.add_zero]
    rw [r.mul_comm]
    congr 1
    rw [r.mul_assoc]
  rw [← hd_eq]
  apply hle_mem
  · exact List.mem_map.mpr ⟨30, List.mem_range.mpr (by omega), rfl⟩
  · intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    rcases hy with ⟨g, hg, rfl⟩
    exact hterm_nonneg g hg

/-! ## Section 7: Redundancy Identities, Minimality Witnesses, and Gaussian Kernel Brackets -/

def redT1_lhs : MPoly := det4P (had4P A4P (mat4OfIntP T1_int))
def redT1_rhs : MPoly := pAdd (det4P A4P) (pMul (A4P 3 0) (det3P (A4P 0 1) (A4P 0 2) (A4P 0 3) (A4P 1 1) (A4P 1 2) (A4P 1 3) (A4P 2 1) (A4P 2 2) (A4P 2 3)))

def redVcol_lhs : MPoly := det4P (had4P A4P (mat4OfIntP Vcol_int))
def redVcol_rhs : MPoly := pAdd (det4P (had4P A4P (mat4OfIntP T2_int)))
  (pMul (A4P 3 1) (det3P (A4P 0 0) (A4P 0 2) (A4P 0 3) (A4P 1 0) (A4P 1 2) (A4P 1 3) pZero (A4P 2 2) (A4P 2 3)))

def redVrow_lhs : MPoly := det4P (had4P A4P (mat4OfIntP Vrow_int))
def redVrow_rhs : MPoly := pAdd (det4P (had4P A4P (mat4OfIntP T4_int)))
  (pMul (det2P (A4P 0 2) (A4P 0 3) (A4P 3 2) (A4P 3 3)) (det2P (A4P 1 0) (A4P 1 1) (A4P 2 0) (A4P 2 1)))

theorem redundancy_T1_poly : redT1_lhs = redT1_rhs := rfl
theorem redundancy_Vcol_poly : redVcol_lhs = redVcol_rhs := rfl
theorem redundancy_Vrow_poly : redVrow_lhs = redVrow_rhs := rfl

def det3Int (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20)

def matGet (M : List (List Int)) (r c : Nat) : Int := (M[r]!)[c]!

def det4Int (M : List (List Int)) : Int :=
  let g := matGet M
  g 0 0 * det3Int (g 1 1) (g 1 2) (g 1 3) (g 2 1) (g 2 2) (g 2 3) (g 3 1) (g 3 2) (g 3 3)
  - g 0 1 * det3Int (g 1 0) (g 1 2) (g 1 3) (g 2 0) (g 2 2) (g 2 3) (g 3 0) (g 3 2) (g 3 3)
  + g 0 2 * det3Int (g 1 0) (g 1 1) (g 1 3) (g 2 0) (g 2 1) (g 2 3) (g 3 0) (g 3 1) (g 3 3)
  - g 0 3 * det3Int (g 1 0) (g 1 1) (g 1 2) (g 2 0) (g 2 1) (g 2 2) (g 3 0) (g 3 1) (g 3 2)

def c2_4 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def c3_4 : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

def isTN4Int (M : List (List Int)) : Bool :=
  let g := matGet M
  (List.range 4).all (fun r => (List.range 4).all (fun c => g r c >= 0)) &&
  (det4Int M >= 0) &&
  c3_4.all (fun rs => c3_4.all (fun cs =>
    det3Int (g rs.1 cs.1) (g rs.1 cs.2.1) (g rs.1 cs.2.2)
            (g rs.2.1 cs.1) (g rs.2.1 cs.2.1) (g rs.2.1 cs.2.2)
            (g rs.2.2 cs.1) (g rs.2.2 cs.2.1) (g rs.2.2 cs.2.2) >= 0)) &&
  c2_4.all (fun rs => c2_4.all (fun cs =>
    g rs.1 cs.1 * g rs.2 cs.2 - g rs.1 cs.2 * g rs.2 cs.1 >= 0))

def had4Int (A B : List (List Int)) : List (List Int) :=
  List.ofFn (fun i : Fin 4 => List.ofFn (fun j : Fin 4 => matGet A i.val j.val * matGet B i.val j.val))

def T8_list : List (List (List Int)) :=
  [T1_int, T1T_int, T2_int, T2T_int, T3_int, T3T_int, T4_int, T4T_int]

def w_T1  : List (List Int) := [[1,1,0,0],[0,0,0,0],[1,2,1,0],[1,3,2,0]]
def w_T1T : List (List Int) := [[1,0,1,1],[1,0,2,3],[0,0,1,2],[0,0,0,0]]
def w_T2  : List (List Int) := [[1,1,0,0],[1,2,0,1],[1,3,0,2],[0,0,0,0]]
def w_T2T : List (List Int) := [[1,1,1,0],[1,2,3,0],[0,0,0,0],[0,1,2,0]]
def w_T3  : List (List Int) := [[0,1,1,0],[0,1,2,1],[0,1,3,2],[0,0,0,0]]
def w_T3T : List (List Int) := [[0,0,0,0],[1,1,1,0],[1,2,3,0],[0,1,2,0]]
def w_T4  : List (List Int) := [[1,1,1,0],[1,2,2,0],[0,1,2,1],[0,1,2,2]]
def w_T4T : List (List Int) := [[1,1,0,0],[1,2,1,1],[1,2,2,2],[0,0,1,2]]

def W8_list : List (List (List Int)) := [w_T1, w_T1T, w_T2, w_T2T, w_T3, w_T3T, w_T4, w_T4T]

theorem T8_all_tn4 : T8_list.all isTN4Int = true := by decide

theorem eight_witnesses_irredundant :
    (List.range 8).all (fun k =>
      isTN4Int (W8_list[k]!) &&
      (List.range 8).all (fun j =>
        isTN4Int (had4Int (W8_list[k]!) (T8_list[j]!)) == (j != k))) = true := by decide

theorem witness_T4_det_eq_neg2 : det4Int (had4Int w_T4 T4_int) = -2 := by decide
theorem witness_T4T_det_eq_neg2 : det4Int (had4Int w_T4T T4T_int) = -2 := by decide

def sub3Int (M : List (List Int)) (rs cs : Nat × Nat × Nat) : List (List Int) :=
  [[matGet M rs.1 cs.1, matGet M rs.1 cs.2.1, matGet M rs.1 cs.2.2],
   [matGet M rs.2.1 cs.1, matGet M rs.2.1 cs.2.1, matGet M rs.2.1 cs.2.2],
   [matGet M rs.2.2 cs.1, matGet M rs.2.2 cs.2.1, matGet M rs.2.2 cs.2.2]]

def W3_int  : List (List Int) := [[1,1,0],[1,1,1],[1,1,1]]
def W3T_int : List (List Int) := [[1,1,1],[1,1,1],[0,1,1]]

def eqListInt : List Int → List Int → Bool
  | [], [] => true
  | a :: as, b :: bs => eqInt a b && eqListInt as bs
  | _, _ => false

def eqMatInt : List (List Int) → List (List Int) → Bool
  | [], [] => true
  | a :: as, b :: bs => eqListInt a b && eqMatInt as bs
  | _, _ => false

theorem coverage_32_submatrices :
    let T6 := [T1_int, T1T_int, T2_int, T2T_int, T3_int, T3T_int]
    c3_4.all (fun rs => c3_4.all (fun cs =>
      T6.any (fun M => eqMatInt (sub3Int M rs cs) W3_int) &&
      T6.any (fun M => eqMatInt (sub3Int M rs cs) W3T_int))) = true := rfl

def pPow1 (k : Nat) : MPoly := if k == 0 then pOne else [([k], 1)]

def G4P (i j : Nat) : MPoly :=
  let diff := if i >= j then i - j else j - i
  pPow1 (diff * diff)

def gauss_T4_lhs : MPoly := det4P (had4P G4P (mat4OfIntP T4_int))
def gauss_T4_rhs : MPoly :=
  let r1 := pPow1 1; let r2 := pPow1 2; let r3 := pPow1 3
  let f1 := pSub pOne r2
  pMul (pMul (pMul f1 f1) (pAdd pOne (pAdd r1 r3))) (pSub pOne (pAdd r1 r3))

def gauss_T2_lhs : MPoly := det4P (had4P G4P (mat4OfIntP T2_int))
def gauss_T2_rhs : MPoly :=
  let r2 := pPow1 2; let r4 := pPow1 4; let r6 := pPow1 6; let r8 := pPow1 8; let r10 := pPow1 10
  pMul (pSub pOne r2)
       (pAdd (pAdd (pSub (pSub pOne (pScale 2 r2)) r4) r6) (pAdd r8 r10))

theorem gaussian_T4_factorization : gauss_T4_lhs = gauss_T4_rhs := rfl
theorem gaussian_T2_factorization : gauss_T2_lhs = gauss_T2_rhs := rfl

theorem rstar_lower_bracket :
    (6823278 : Int) ^ 3 + 6823278 * 10000000 ^ 2 < 10000000 ^ 3 := by decide
theorem rstar_upper_bracket :
    (6823279 : Int) ^ 3 + 6823279 * 10000000 ^ 2 > 10000000 ^ 3 := by decide
theorem rstar_coarse_upper :
    (683 : Int) ^ 3 + 683 * 1000 ^ 2 > 1000 ^ 3 ∧ (683 : Int) ^ 2 < 467 * 1000 := by decide
theorem fT2_pos_at_467_over_1000 :
    (1000 : Int) ^ 5 - 2 * 467 * 1000 ^ 4 - 467 ^ 2 * 1000 ^ 3
    + 467 ^ 3 * 1000 ^ 2 + 467 ^ 4 * 1000 + 467 ^ 5 = 19533208088107 := by decide

end HadamardCoreTN4
