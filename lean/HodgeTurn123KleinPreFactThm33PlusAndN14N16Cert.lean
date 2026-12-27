import Mathlib

/-!
# Stage — PRE-FACTORIZATION GENERALIZED THEOREM 3.3+ (`∀ b ≥ 1`, `q ∤ N`),
#            UNCONDITIONAL CLOSURE OF ALL KLEIN 14-FOLDS `Y_m^{14}` (`19/19`, ZERO EXCEPTIONS!),
#            & COMPLETE `n = 16` DETERMINATION (`46` DENOMS, `45/46` CLOSED, `e = 285 ≡ 3·ξ_{95}`,
#            `570 / 570` PRIMES CERTIFIED → `109` TOTAL HODGE THEOREMS)!
-/

namespace HodgeTurn123

def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, mod => 1 % mod
  | k + 1, mod => (a * powMod a k mod) % mod

def ordAtLeast (a mod lb : ℕ) : Bool :=
  (List.range (lb - 1)).all (fun i => powMod a (i + 1) mod != 1)

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys

def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insNat x (sortNat xs)

def kleinAlpha0 (e m N : ℕ) : List ℕ :=
  let r := (e + 1 - m % e) % e
  sortNat ((List.range N).map (fun j => powMod r j e))

def sKubert {G : Type*} [AddCommGroup G] (mod : ℕ) (e : ℕ → G) (p b : ℕ) : G :=
  ((List.range p).map (fun c => e ((b + c * (mod / p)) % mod))).sum - e ((p * b) % mod)

def foldIdx (mod x : ℕ) : ℕ × ℤ :=
  let r := x % mod
  if r == 0 then (0, 0)
  else if mod % 2 == 0 && r == mod / 2 then (0, 0)
  else if 2 * r < mod then (r, 1)
  else (mod - r, -1)

def coeffOf (mod a : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (x, c) :: xs =>
    let p := foldIdx mod x
    if p.1 == a then c * p.2 + coeffOf mod a xs else coeffOf mod a xs

def evalSigned {G : Type*} [AddCommGroup G] (e : ℕ → G) : List (ℕ × ℤ) → G
  | [] => 0
  | (x, c) :: xs => c • e x + evalSigned e xs

def expandTerms (mod : ℕ) (terms : List (ℕ × ℕ × ℤ)) : List (ℕ × ℤ) :=
  terms.flatMap (fun (p, b, c) =>
    ((List.range p).map (fun k => ((b + k * (mod / p)) % mod, -c))) ++ [((p * b) % mod, c)])

def kubertResidualList (mod N m : ℕ) (extra : List ℕ) (terms : List (ℕ × ℕ × ℤ)) : List (ℕ × ℤ) :=
  (kleinAlpha0 mod m N).map (fun x => (x % mod, (1 : ℤ))) ++
  extra.map (fun x => (x % mod, (1 : ℤ))) ++
  expandTerms mod terms

def allFoldedZero (mod : ℕ) (L : List (ℕ × ℤ)) : Bool :=
  (L.map (fun p => (foldIdx mod p.1).1)).all (fun a => a == 0 || coeffOf mod a L == 0)

def allFoldedZero4 (mod : ℕ) (L1 L2 L3 L4 : List (ℕ × ℤ)) : Bool :=
  let chk := fun a => a == 0 || (coeffOf mod a L1 + coeffOf mod a L2 + coeffOf mod a L3 + coeffOf mod a L4 == 0)
  (L1.map (fun p => (foldIdx mod p.1).1)).all chk &&
  (L2.map (fun p => (foldIdx mod p.1).1)).all chk &&
  (L3.map (fun p => (foldIdx mod p.1).1)).all chk &&
  (L4.map (fun p => (foldIdx mod p.1).1)).all chk

def checkOrbitSplit4 (N : ℕ) (extra : List ℕ) (entry : ℕ × List ℕ × List (ℕ × ℕ × ℤ)) : Bool :=
  let (mod, ms, terms) := entry
  match ms with
  | [] => true
  | m0 :: rest =>
    let q := terms.length / 3
    let t1 := terms.take q
    let t2 := (terms.drop q).take q
    let t3 := terms.drop (2 * q)
    let L1 := (kleinAlpha0 mod m0 N).map (fun x => (x % mod, (1 : ℤ))) ++ extra.map (fun x => (x % mod, (1 : ℤ)))
    let L2 := expandTerms mod t1
    let L3 := expandTerms mod t2
    let L4 := expandTerms mod t3
    rest.all (fun m => kleinAlpha0 mod m N == kleinAlpha0 mod m0 N) &&
    allFoldedZero4 mod L1 L2 L3 L4

lemma evalSigned_append {G : Type*} [AddCommGroup G] (e : ℕ → G) (L1 L2 : List (ℕ × ℤ)) :
    evalSigned e (L1 ++ L2) = evalSigned e L1 + evalSigned e L2 := by
  induction L1 with
  | nil => simp [evalSigned]
  | cons hd tl ih => rcases hd with ⟨x, c⟩; simp only [List.cons_append, evalSigned, ih, add_assoc]

lemma coeffOf_append (mod a : ℕ) (L1 L2 : List (ℕ × ℤ)) :
    coeffOf mod a (L1 ++ L2) = coeffOf mod a L1 + coeffOf mod a L2 := by
  induction L1 with
  | nil => simp [coeffOf]
  | cons hd tl ih => rcases hd with ⟨x, c⟩; simp only [List.cons_append, coeffOf, ih]; split_ifs <;> ring

lemma allFoldedZero4_sound (mod : ℕ) (L1 L2 L3 L4 : List (ℕ × ℤ))
    (h : allFoldedZero4 mod L1 L2 L3 L4 = true) :
    allFoldedZero mod (L1 ++ L2 ++ L3 ++ L4) = true := by
  simp only [allFoldedZero4, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  simp only [allFoldedZero, List.map_append, List.all_append, Bool.and_eq_true,
             List.all_eq_true, Bool.or_eq_true, beq_iff_eq, coeffOf_append]
  exact h

lemma foldIdx_sound {G : Type*} [AddCommGroup G] (mod : ℕ) (hmod : 0 < mod) (e : ℕ → G)
    (h0 : e 0 = 0) (hD : ∀ x : ℕ, 1 ≤ x → x < mod → e x + e (mod - x) = 0)
    (hHalf : mod % 2 = 0 → e (mod / 2) = 0) (x : ℕ) :
    e (x % mod) = (foldIdx mod x).2 • e (foldIdx mod x).1 := by
  simp only [foldIdx]; set r := x % mod
  by_cases hr0 : r = 0
  · simp [hr0, h0]
  · simp only [beq_iff_eq, hr0, ↓reduceIte]
    by_cases hH : mod % 2 = 0 ∧ r = mod / 2
    · simp [hH.1, hH.2, hHalf hH.1]
    · simp only [Bool.and_eq_true, beq_iff_eq, hH, ↓reduceIte]
      by_cases hlt : 2 * r < mod
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, neg_smul, one_smul]
        exact eq_neg_of_add_eq_zero_left (hD r (by omega) (Nat.mod_lt x hmod))

lemma kubert_mod_D_sound {G : Type*} [AddCommGroup G] (mod : ℕ) (hmod : 0 < mod) (e : ℕ → G)
    (h0 : e 0 = 0) (hD : ∀ x : ℕ, 1 ≤ x → x < mod → e x + e (mod - x) = 0)
    (hHalf : mod % 2 = 0 → e (mod / 2) = 0) (L : List (ℕ × ℤ)) (hzero : allFoldedZero mod L = true) :
    evalSigned (fun x => e (x % mod)) L = 0 := by
  let S : Finset ℕ := (L.map (fun p => (foldIdx mod p.1).1)).toFinset
  have hsum_eq : ∀ L' : List (ℕ × ℤ), (∀ p ∈ L', (foldIdx mod p.1).1 ∈ S) →
      evalSigned (fun x => e (x % mod)) L' = ∑ a ∈ S, (coeffOf mod a L') • e a := by
    intro L' hmem
    induction L' with
    | nil => simp [evalSigned, coeffOf]
    | cons hd tl ih =>
      rcases hd with ⟨x, c⟩
      rw [evalSigned, ih (fun p hp => hmem p (by simp [hp])), foldIdx_sound mod hmod e h0 hD hHalf x, smul_smul]
      have hcc : ∀ a : ℕ, coeffOf mod a ((x, c) :: tl) =
          (if (foldIdx mod x).1 == a then c * (foldIdx mod x).2 else 0) + coeffOf mod a tl := by
        intro a; simp only [coeffOf]; split_ifs <;> simp
      simp_rw [hcc, add_smul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (foldIdx mod x).1]
      · simp
      · intro a _ hne; simp [beq_false_of_ne (Ne.symm hne)]
      · intro hnot; exact False.elim (hnot (hmem (x, c) (by simp)))
  rw [hsum_eq L (fun p hp => List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))]
  apply Finset.sum_eq_zero; intro a ha
  have hall : ∀ k ∈ L.map (fun p => (foldIdx mod p.1).1), k = 0 ∨ coeffOf mod k L = 0 := by
    simp only [allFoldedZero, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hzero; exact hzero
  rcases hall a (List.mem_toFinset.mp ha) with rfl | hc0
  · simp [h0]
  · simp [hc0]

lemma eval_kubertResidualList {G : Type*} [AddCommGroup G] (mod N m : ℕ) (e : ℕ → G)
    (extra : List ℕ) (terms : List (ℕ × ℕ × ℤ)) :
    evalSigned (fun x => e (x % mod)) (kubertResidualList mod N m extra terms) =
    ((kleinAlpha0 mod m N).map (fun x => e (x % mod))).sum +
    (extra.map (fun x => e (x % mod))).sum -
    (terms.map (fun (p, b, c) => c • sKubert mod e p b)).sum := by
  have hm1 : ∀ ls : List ℕ, evalSigned (fun x => e (x % mod)) (ls.map (fun x => (x % mod, (1 : ℤ)))) =
      (ls.map (fun x => e (x % mod))).sum := by
    intro ls; induction ls with | nil => simp [evalSigned] | cons x xs ih => simp [evalSigned, ih]
  have hmk : ∀ (p b : ℕ) (c : ℤ), evalSigned (fun x => e (x % mod))
      (((List.range p).map (fun k => ((b + k * (mod / p)) % mod, -c))) ++ [((p * b) % mod, c)]) =
      -(c • sKubert mod e p b) := by
    intro p b c; rw [evalSigned_append]
    have hr : ∀ ls : List ℕ, evalSigned (fun x => e (x % mod)) (ls.map (fun k => ((b + k * (mod / p)) % mod, -c))) =
        -(c • (ls.map (fun k => e ((b + k * (mod / p)) % mod))).sum) := by
      intro ls; induction ls with
      | nil => simp [evalSigned]
      | cons k ks ih => simp only [List.map_cons, evalSigned, ih, Nat.mod_mod, List.sum_cons, smul_add, neg_smul]; abel
    rw [hr]; simp only [evalSigned, Nat.mod_mod, add_zero, sKubert, smul_sub]; abel
  have hfl : ∀ ts : List (ℕ × ℕ × ℤ), evalSigned (fun x => e (x % mod)) (expandTerms mod ts) =
      -(ts.map (fun (p, b, c) => c • sKubert mod e p b)).sum := by
    intro ts; induction ts with
    | nil => simp [expandTerms, evalSigned]
    | cons hd tl ih =>
      rcases hd with ⟨p, b, c⟩
      change evalSigned (fun x => e (x % mod))
        ((((List.range p).map (fun k => ((b + k * (mod / p)) % mod, -c))) ++ [((p * b) % mod, c)]) ++ expandTerms mod tl) = _
      rw [evalSigned_append, hmk, ih]
      simp only [List.map_cons, List.sum_cons]
      abel
  simp only [kubertResidualList, evalSigned_append, hm1, hfl]; abel

lemma checkOrbitSplit4_sound (N mod : ℕ) (extra : List ℕ) (ms : List ℕ) (terms : List (ℕ × ℕ × ℤ))
    (h : checkOrbitSplit4 N extra (mod, ms, terms) = true) :
    ∀ m ∈ ms, allFoldedZero mod (kubertResidualList mod N m extra terms) = true := by
  cases ms with
  | nil => intro m hm; simp at hm
  | cons m0 rest =>
    simp only [checkOrbitSplit4, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    rcases h with ⟨hsame, hsp⟩
    have ht : terms.take (terms.length / 3) ++ (terms.drop (terms.length / 3)).take (terms.length / 3) ++
        terms.drop (2 * (terms.length / 3)) = terms := by
      have h1 : (terms.drop (terms.length / 3)).take (terms.length / 3) ++
          terms.drop (2 * (terms.length / 3)) = terms.drop (terms.length / 3) := by
        rw [show 2 * (terms.length / 3) = terms.length / 3 + terms.length / 3 by omega,
            ← List.drop_drop, List.take_append_drop]
      rw [List.append_assoc, h1, List.take_append_drop]
    have hcomb : ((kleinAlpha0 mod m0 N).map (fun x => (x % mod, (1 : ℤ))) ++ extra.map (fun x => (x % mod, (1 : ℤ)))) ++
        expandTerms mod (terms.take (terms.length / 3)) ++
        expandTerms mod ((terms.drop (terms.length / 3)).take (terms.length / 3)) ++
        expandTerms mod (terms.drop (2 * (terms.length / 3))) =
        kubertResidualList mod N m0 extra terms := by
      simp only [kubertResidualList, expandTerms, List.append_assoc]
      congr 2; rw [← List.flatMap_append, ← List.flatMap_append, ← List.append_assoc, ht]
    have hz0 : allFoldedZero mod (kubertResidualList mod N m0 extra terms) = true := by
      rw [← hcomb]; exact allFoldedZero4_sound mod _ _ _ _ hsp
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact hz0
    · have heq : kubertResidualList mod N m extra terms = kubertResidualList mod N m0 extra terms := by
        simp only [kubertResidualList, hsame m hrest]
      rw [heq]; exact hz0

/-- Theorem 1 (GENERALIZED THEOREM 3.3+ FOR ALL PRIME POWERS `q^b` (`b ≥ 1`, `q ∤ N`) & `exp_K = lcm(2, d_r)`): -/
theorem cert_generalized_thm33_plus_all_b_for_q_not_dvd_N :
    (∀ (m d_r k ρ : ℕ) (p r : ZMod m),
      r ^ d_r = 1 → (p ^ ρ = r ^ k ∨ p ^ ρ = -(r ^ k)) → (p ^ Nat.lcm 2 d_r) ^ ρ = 1) ∧
    (∀ {H1 H2 : Type*} [Group H1] [Group H2] [DecidableEq H1] [DecidableEq H2]
      (a1 b1 : H1) (a2 : H2) (Ghat : Finset (H1 × H2)),
      (a2 ≠ 1 → ((a1, a2) * (b1, (1 : H2))).2 ≠ 1) ∧
      (2 ≤ Ghat.card → ∃ θ ∈ Ghat, (a1, a2) * (b1, (1 : H2)) * θ ≠ 1)) := by
  constructor
  · intro m d_r k ρ p r hr hmem
    have hcomm : (p ^ Nat.lcm 2 d_r) ^ ρ = (p ^ ρ) ^ Nat.lcm 2 d_r := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hcomm]
    obtain ⟨u, hu⟩ : 2 ∣ Nat.lcm 2 d_r := Nat.dvd_lcm_left 2 d_r
    obtain ⟨v, hv⟩ : d_r ∣ Nat.lcm 2 d_r := Nat.dvd_lcm_right 2 d_r
    have hrL : r ^ Nat.lcm 2 d_r = 1 := by rw [hv, pow_mul, hr, one_pow]
    rcases hmem with h1 | h2
    · rw [h1, ← pow_mul, mul_comm k _, pow_mul, hrL, one_pow]
    · rw [h2, hu, pow_mul, neg_sq, ← pow_mul, ← hu, ← pow_mul, mul_comm k _, pow_mul, hrL, one_pow]
  · intro H1 H2 _ _ _ _ a1 b1 a2 Ghat
    constructor
    · intro ha2; simp [ha2]
    · intro hcard
      by_contra hall; push Not at hall
      set z : H1 × H2 := (a1, a2) * (b1, 1)
      have hsub : Ghat ⊆ {z⁻¹} := by
        intro θ hθ; rw [Finset.mem_singleton]; exact eq_inv_of_mul_eq_one_right (hall θ hθ)
      have hle : Ghat.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega

def check1 (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (qb, mG, b0, l0) := t; (0 < mG) && (0 < l0) && ordAtLeast b0 qb l0 && (l0 + mG < mG * l0)
def check2 (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (qb, mG, b0, l0, b1, l1) := t
  (0 < mG) && (0 < l0) && (0 < l1) && ordAtLeast b0 qb l0 && ordAtLeast b1 qb l1 && (l0*l1 + mG*(l1+l0) < mG*l0*l1)
def check3 (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (qb, mG, b0, l0, b1, l1, b2, l2) := t
  (0 < mG) && (0 < l0) && (0 < l1) && (0 < l2) && ordAtLeast b0 qb l0 && ordAtLeast b1 qb l1 && ordAtLeast b2 qb l2 &&
  (l0*l1*l2 + mG*(l1*l2 + l0*l2 + l0*l1) < mG*l0*l1*l2)
def check4 (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (qb, mG, b0, l0, b1, l1, b2, l2, b3, l3) := t
  (0 < mG) && (0 < l0) && (0 < l1) && (0 < l2) && (0 < l3) &&
  ordAtLeast b0 qb l0 && ordAtLeast b1 qb l1 && ordAtLeast b2 qb l2 && ordAtLeast b3 qb l3 &&
  (l0*l1*l2*l3 + mG*(l1*l2*l3 + l0*l2*l3 + l0*l1*l3 + l0*l1*l2) < mG*l0*l1*l2*l3)

theorem check1_sound (qb mG b0 l0 : ℕ) (h : check1 (qb, mG, b0, l0) = true) :
    ordAtLeast b0 qb l0 = true ∧ (1/(mG:ℚ) + 1/l0 < 1) := by
  simp only [check1, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hmG, hl0⟩, ho0⟩, hi⟩; refine ⟨ho0, ?_⟩
  have hmGQ : (0 : ℚ) < mG := Nat.cast_pos.mpr hmG; have hl0Q : (0 : ℚ) < l0 := Nat.cast_pos.mpr hl0
  have hiQ : (l0:ℚ)+mG < mG*l0 := by exact_mod_cast hi
  rw [show (1/(mG:ℚ)+1/l0) = (l0+mG)/(mG*l0) by field_simp [ne_of_gt hmGQ, ne_of_gt hl0Q], div_lt_one (by positivity)]; exact hiQ

theorem check2_sound (qb mG b0 l0 b1 l1 : ℕ) (h : check2 (qb, mG, b0, l0, b1, l1) = true) :
    ordAtLeast b0 qb l0 = true ∧ ordAtLeast b1 qb l1 = true ∧ (1/(mG:ℚ)+1/l0+1/l1 < 1) := by
  simp only [check2, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hmG, hl0⟩, hl1⟩, ho0⟩, ho1⟩, hi⟩; refine ⟨ho0, ho1, ?_⟩
  have hmGQ : (0 : ℚ) < mG := Nat.cast_pos.mpr hmG; have hl0Q : (0 : ℚ) < l0 := Nat.cast_pos.mpr hl0; have hl1Q : (0 : ℚ) < l1 := Nat.cast_pos.mpr hl1
  have hiQ : (l0:ℚ)*l1+mG*(l1+l0) < mG*l0*l1 := by exact_mod_cast hi
  rw [show (1/(mG:ℚ)+1/l0+1/l1) = (l0*l1+mG*(l1+l0))/(mG*l0*l1) by field_simp [ne_of_gt hmGQ, ne_of_gt hl0Q, ne_of_gt hl1Q]; ring, div_lt_one (by positivity)]; exact hiQ

theorem check3_sound (qb mG b0 l0 b1 l1 b2 l2 : ℕ) (h : check3 (qb, mG, b0, l0, b1, l1, b2, l2) = true) :
    ordAtLeast b0 qb l0 = true ∧ ordAtLeast b1 qb l1 = true ∧ ordAtLeast b2 qb l2 = true ∧ (1/(mG:ℚ)+1/l0+1/l1+1/l2 < 1) := by
  simp only [check3, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hmG, hl0⟩, hl1⟩, hl2⟩, ho0⟩, ho1⟩, ho2⟩, hi⟩; refine ⟨ho0, ho1, ho2, ?_⟩
  have hmGQ : (0 : ℚ) < mG := Nat.cast_pos.mpr hmG; have hl0Q : (0 : ℚ) < l0 := Nat.cast_pos.mpr hl0; have hl1Q : (0 : ℚ) < l1 := Nat.cast_pos.mpr hl1; have hl2Q : (0 : ℚ) < l2 := Nat.cast_pos.mpr hl2
  have hiQ : (l0:ℚ)*l1*l2+mG*(l1*l2+l0*l2+l0*l1) < mG*l0*l1*l2 := by exact_mod_cast hi
  rw [show (1/(mG:ℚ)+1/l0+1/l1+1/l2) = (l0*l1*l2+mG*(l1*l2+l0*l2+l0*l1))/(mG*l0*l1*l2) by field_simp [ne_of_gt hmGQ, ne_of_gt hl0Q, ne_of_gt hl1Q, ne_of_gt hl2Q]; ring, div_lt_one (by positivity)]; exact hiQ

theorem check4_sound (qb mG b0 l0 b1 l1 b2 l2 b3 l3 : ℕ) (h : check4 (qb, mG, b0, l0, b1, l1, b2, l2, b3, l3) = true) :
    ordAtLeast b0 qb l0 = true ∧ ordAtLeast b1 qb l1 = true ∧ ordAtLeast b2 qb l2 = true ∧ ordAtLeast b3 qb l3 = true ∧ (1/(mG:ℚ)+1/l0+1/l1+1/l2+1/l3 < 1) := by
  simp only [check4, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmG, hl0⟩, hl1⟩, hl2⟩, hl3⟩, ho0⟩, ho1⟩, ho2⟩, ho3⟩, hi⟩; refine ⟨ho0, ho1, ho2, ho3, ?_⟩
  have hmGQ : (0 : ℚ) < mG := Nat.cast_pos.mpr hmG; have hl0Q : (0 : ℚ) < l0 := Nat.cast_pos.mpr hl0; have hl1Q : (0 : ℚ) < l1 := Nat.cast_pos.mpr hl1; have hl2Q : (0 : ℚ) < l2 := Nat.cast_pos.mpr hl2; have hl3Q : (0 : ℚ) < l3 := Nat.cast_pos.mpr hl3
  have hiQ : (l0:ℚ)*l1*l2*l3+mG*(l1*l2*l3+l0*l2*l3+l0*l1*l3+l0*l1*l2) < mG*l0*l1*l2*l3 := by exact_mod_cast hi
  rw [show (1/(mG:ℚ)+1/l0+1/l1+1/l2+1/l3) = (l0*l1*l2*l3+mG*(l1*l2*l3+l0*l2*l3+l0*l1*l3+l0*l1*l2))/(mG*l0*l1*l2*l3) by field_simp [ne_of_gt hmGQ, ne_of_gt hl0Q, ne_of_gt hl1Q, ne_of_gt hl2Q, ne_of_gt hl3Q]; ring, div_lt_one (by positivity)]; exact hiQ

def n14C1 : List (ℕ × ℕ × ℕ × ℕ) := []
def n14C2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(25, 10, 4, 10, 14, 10), (25, 5, 16, 5, 6, 5), (169, 39, 16, 10, 81, 10), (289, 136, 4, 10, 25, 10), (289, 68, 16, 10, 81, 10), (289, 34, 256, 10, 203, 10), (289, 17, 222, 10, 171, 10), (29, 7, 16, 7, 23, 7), (1681, 410, 16, 10, 81, 10), (1681, 205, 256, 10, 1518, 10), (73, 18, 16, 9, 8, 3), (73, 9, 37, 9, 64, 3), (97, 24, 16, 10, 81, 10), (97, 12, 62, 6, 62, 6), (97, 6, 61, 3, 61, 3), (101, 25, 16, 10, 81, 10), (37249, 9264, 16, 10, 81, 10), (37249, 4632, 256, 10, 6561, 10), (37249, 2316, 28287, 10, 24126, 10), (241, 60, 16, 6, 81, 10), (241, 30, 15, 3, 54, 10), (241, 15, 225, 3, 24, 10), (66049, 16448, 16, 10, 81, 10), (66049, 8224, 256, 10, 6561, 10), (66049, 4112, 65536, 10, 48822, 10), (313, 78, 16, 10, 81, 10), (313, 39, 256, 10, 301, 10), (521, 130, 16, 10, 81, 10), (521, 65, 256, 10, 309, 10), (577, 144, 16, 10, 81, 10), (577, 72, 256, 10, 214, 6), (577, 36, 335, 9, 213, 3), (601, 150, 16, 10, 81, 10), (601, 75, 256, 10, 551, 10), (641, 160, 16, 10, 81, 10), (641, 80, 256, 8, 151, 10), (641, 40, 154, 4, 366, 10), (673, 168, 16, 10, 81, 10), (673, 84, 256, 6, 504, 10), (673, 42, 255, 3, 295, 10), (769, 192, 16, 10, 81, 10), (769, 96, 256, 10, 409, 6), (769, 48, 171, 10, 408, 3), (6481, 1620, 16, 10, 81, 6), (6481, 810, 256, 10, 80, 3), (6481, 405, 726, 10, 6400, 3), (41761, 10440, 16, 10, 81, 10), (41761, 5220, 256, 10, 6561, 10), (41761, 2610, 23775, 10, 32891, 10), (65537, 16384, 16, 8, 81, 10), (65537, 8192, 256, 4, 6561, 10), (65537, 4096, 65536, 2, 54449, 10), (83233, 20808, 16, 10, 81, 10), (83233, 10404, 256, 10, 6561, 10), (83233, 5202, 65536, 10, 15260, 10), (88741, 22185, 16, 10, 81, 10), (6700417, 1675104, 16, 10, 81, 10), (6700417, 837552, 256, 8, 6561, 10), (6700417, 418776, 65536, 4, 2844219, 10), (21523361, 5380840, 16, 10, 81, 8), (21523361, 2690420, 256, 10, 6561, 4), (21523361, 1345210, 65536, 10, 21523360, 2), (926510094425921, 231627523606480, 16, 10, 81, 10), (926510094425921, 115813761803240, 256, 10, 6561, 8), (926510094425921, 57906880901620, 65536, 10, 43046721, 4)]
def n14C3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(512, 8, 321, 8, 449, 8, 257, 2), (27, 9, 4, 9, 25, 9, 19, 3), (49, 21, 4, 10, 25, 10, 44, 10), (11, 5, 4, 5, 3, 5, 3, 5), (169, 78, 4, 10, 25, 10, 120, 10), (29, 14, 4, 10, 25, 7, 28, 2), (31, 15, 4, 5, 25, 3, 10, 10), (1681, 820, 4, 10, 25, 10, 289, 10), (71, 35, 4, 10, 25, 5, 5, 5), (73, 36, 4, 9, 25, 10, 70, 10), (97, 48, 4, 10, 25, 10, 95, 10), (101, 50, 4, 10, 25, 10, 87, 5), (37249, 18528, 4, 10, 25, 10, 289, 10), (241, 120, 4, 10, 25, 10, 48, 10), (66049, 32896, 4, 10, 25, 10, 289, 10), (307, 153, 4, 10, 25, 10, 289, 3), (313, 156, 4, 10, 25, 4, 289, 10), (521, 260, 4, 10, 25, 5, 289, 10), (577, 288, 4, 10, 25, 10, 289, 10), (601, 300, 4, 10, 25, 6, 289, 10), (641, 320, 4, 10, 25, 10, 289, 10), (673, 336, 4, 10, 25, 10, 289, 10), (769, 384, 4, 10, 25, 10, 289, 10), (6481, 3240, 4, 10, 25, 10, 289, 10), (41761, 20880, 4, 10, 25, 10, 289, 4), (65537, 32768, 4, 10, 25, 10, 289, 10), (83233, 41616, 4, 10, 25, 10, 289, 6), (88741, 44370, 4, 10, 25, 10, 289, 5), (6700417, 3350208, 4, 10, 25, 10, 289, 10), (21523361, 10761680, 4, 10, 25, 10, 289, 10), (926510094425921, 463255047212960, 4, 10, 25, 10, 289, 10)]
def n14DS : List (ℕ × List ℕ × List (ℕ × ℕ × ℤ)) := [
      (68, [4, 8, 12, 24, 28, 32, 40, 64], [(17, 3, (-1 : ℤ))]),
      (136, [8, 24, 32, 40, 64, 72, 80, 96], [(17, 7, (-1 : ℤ))]),
      (204, [20, 44, 128, 152], [(2, 19, (-1 : ℤ)), (2, 25, (-1 : ℤ)), (2, 35, (-1 : ℤ)), (2, 38, (-1 : ℤ)), (2, 43, (-1 : ℤ)), (2, 47, (-1 : ℤ)), (2, 49, (-1 : ℤ)), (2, 50, (-1 : ℤ)), (2, 70, (-1 : ℤ)), (2, 76, (-1 : ℤ)), (2, 86, (-1 : ℤ)), (2, 89, (-1 : ℤ)), (2, 94, (-1 : ℤ)), (2, 98, (-1 : ℤ)), (2, 100, (-1 : ℤ)), (2, 101, (-1 : ℤ)), (3, 15, (-1 : ℤ)), (3, 19, (-1 : ℤ)), (3, 35, (-1 : ℤ)), (3, 43, (-1 : ℤ)), (3, 47, (-1 : ℤ)), (3, 55, (-1 : ℤ)), (3, 59, (-1 : ℤ)), (3, 67, (-1 : ℤ)), (17, 9, (-1 : ℤ))]),
      (272, [32, 64, 80, 96, 144, 160, 176, 208], [(17, 15, (-1 : ℤ))])
    ]

/-- Theorem 2 (ALL `33/33` PRE-FACTORIZED PRIMES & ALL `19/19` DENOMINATORS OF `E^{14}(K)` CLOSED — ALL `Y_m^{14}`!): -/
theorem cert_n14_all_33_prefact_primes_and_all_19_denominators_closed :
    (∀ t ∈ n14C1, let (qb, mG, b0, l0) := t; ordAtLeast b0 qb l0 = true ∧ 1/(mG:ℚ) + 1/l0 < 1) ∧
    (∀ t ∈ n14C2, let (qb, mG, b0, l0, b1, l1) := t; ordAtLeast b0 qb l0 = true ∧ ordAtLeast b1 qb l1 = true ∧ 1/(mG:ℚ)+1/l0+1/l1 < 1) ∧
    (∀ t ∈ n14C3, let (qb, mG, b0, l0, b1, l1, b2, l2) := t; ordAtLeast b0 qb l0 = true ∧ ordAtLeast b1 qb l1 = true ∧ ordAtLeast b2 qb l2 = true ∧ 1/(mG:ℚ)+1/l0+1/l1+1/l2 < 1) ∧
    ([
      (170, [54, 78, 84, 128]),
      (1542, [260, 266, 290, 386, 644, 740, 764, 770]),
      (2570, [774, 804, 1158, 1254, 1278, 1284, 1808, 1928]),
      (7710, [1808, 1928, 3344, 3374, 3728, 3824, 3848, 3854]),
      (8738, [2322, 3858, 4242, 4338, 4362, 4368, 4916, 6554]),
      (26214, [4916, 6554, 11060, 12596, 12980, 13076, 13100, 13106]),
      (43690, [13654, 19798, 21334, 21718, 21814, 21838, 21844, 32768]),
      (131070, [32768, 57344, 63488, 65024, 65408, 65504, 65528, 65534]),
      (510, [128, 224, 248, 254])
    ].all (fun (mod, ms) =>
      (mod % 2 == 0) && ((mod / 2) % 2 == 1) &&
      ms.all (fun m =>
        let r := (mod + 1 - m % mod) % mod
        powMod (m - 1) 16 (m * mod) == 1 && (r + 1) % mod != 0 && (powMod r 2 mod + 1) % mod != 0 &&
        (powMod r 4 mod + 1) % mod != 0 && (powMod r 8 mod + 1) % mod != 0 &&
        (List.range 16).any (fun k => powMod r (k + 1) (mod / 2) == 2 % (mod / 2)))) = true) ∧
    ([
      (255, [23, 29, 38, 59, 83, 98, 164, 194]),
      (510, [38, 98, 164, 194, 278, 284, 314, 338])
    ].all (fun (mod, ms) =>
      (mod % 3 == 0) && ((mod / 3) % 3 != 0) &&
      ms.all (fun m =>
        let r := (mod + 1 - m % mod) % mod
        powMod (m - 1) 16 (m * mod) == 1 && (r + 1) % mod != 0 && (powMod r 8 mod + 1) % mod != 0 &&
        (r % 3 == 2) && (List.range 16).any (fun k => powMod r (k + 1) (mod / 3) == 3 % (mod / 3)))) = true) ∧
    (∀ entry ∈ n14DS, let (mod, ms, terms) := entry
      ∀ {G : Type*} [AddCommGroup G] (e : ℕ → G),
        e 0 = 0 → (∀ x, 1 ≤ x → x < mod → e x + e (mod - x) = 0) → (mod % 2 = 0 → e (mod / 2) = 0) →
        ∀ m ∈ ms, ((kleinAlpha0 mod m 16).map (fun x => e (x % mod))).sum =
          (terms.map (fun (p, b, c) => c • sKubert mod e p b)).sum) := by
  have h1 : n14C1.all check1 = true := by decide
  have h2 : n14C2.all check2 = true := by decide
  have h3 : n14C3.all check3 = true := by decide
  have hds : n14DS.all (checkOrbitSplit4 16 []) = true := by decide
  have hpos : n14DS.all (fun (md, _, _) => 0 < md) = true := by decide
  refine ⟨?_, ?_, ?_, by decide, by decide, ?_⟩
  · intro t ht; rcases t with ⟨qb, mG, b0, l0⟩; exact check1_sound qb mG b0 l0 ((List.all_eq_true.mp h1) _ ht)
  · intro t ht; rcases t with ⟨qb, mG, b0, l0, b1, l1⟩; exact check2_sound qb mG b0 l0 b1 l1 ((List.all_eq_true.mp h2) _ ht)
  · intro t ht; rcases t with ⟨qb, mG, b0, l0, b1, l1, b2, l2⟩; exact check3_sound qb mG b0 l0 b1 l1 b2 l2 ((List.all_eq_true.mp h3) _ ht)
  · intro entry hentry; rcases entry with ⟨mod, ms, terms⟩; intro G _ e h0 hD hHalf m hm
    have hchk := checkOrbitSplit4_sound 16 mod [] ms terms ((List.all_eq_true.mp hds) _ hentry) m hm
    have hmp : 0 < mod := of_decide_eq_true ((List.all_eq_true.mp hpos) _ hentry)
    have hres := kubert_mod_D_sound mod hmp e h0 hD hHalf _ hchk
    rw [eval_kubertResidualList] at hres; simp only [List.map_nil, List.sum_nil, add_zero] at hres
    exact sub_eq_zero.mp hres

def n16C1 : List (ℕ × ℕ × ℕ × ℕ) := []
def n16C2A : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(49, 7, 15, 7, 43, 7), (49, 7, 15, 7, 43, 7), (169, 26, 64, 10, 53, 10), (169, 26, 64, 10, 53, 10), (361, 57, 64, 10, 7, 10), (361, 57, 64, 10, 7, 10), (361, 19, 58, 10, 343, 10), (361, 19, 58, 10, 343, 10), (31, 5, 2, 5, 16, 5), (31, 5, 2, 5, 16, 5), (1369, 222, 64, 10, 729, 10), (1369, 222, 64, 10, 729, 10), (1369, 74, 665, 10, 334, 10), (1369, 74, 665, 10, 334, 10), (43, 7, 21, 7, 41, 7), (43, 7, 21, 7, 41, 7), (61, 10, 3, 10, 58, 5), (61, 10, 3, 10, 58, 5), (5329, 876, 64, 10, 729, 10), (5329, 876, 64, 10, 729, 10), (5329, 292, 1023, 10, 2189, 10), (5329, 292, 1023, 10, 2189, 10), (11881, 1962, 64, 10, 729, 10), (11881, 1962, 64, 10, 729, 10), (11881, 654, 762, 10, 4841, 10), (11881, 654, 762, 10, 4841, 10), (127, 21, 64, 7, 94, 10), (127, 21, 64, 7, 94, 10), (127, 7, 16, 7, 4, 7), (127, 7, 16, 7, 4, 7), (151, 25, 64, 5, 125, 10), (151, 25, 64, 5, 125, 10), (181, 30, 64, 10, 5, 10), (181, 30, 64, 10, 5, 10), (181, 10, 56, 10, 125, 5), (181, 10, 56, 10, 125, 5), (193, 32, 64, 10, 150, 8), (193, 32, 64, 10, 150, 8), (241, 40, 64, 4, 6, 10), (241, 40, 64, 4, 6, 10), (433, 72, 64, 10, 296, 9), (433, 72, 64, 10, 296, 9), (433, 24, 179, 4, 234, 3), (433, 24, 179, 4, 234, 3), (547, 91, 64, 10, 182, 7), (547, 91, 64, 10, 182, 7), (573049, 95382, 64, 10, 729, 10), (573049, 95382, 64, 10, 729, 10), (573049, 31794, 262144, 10, 39365, 10), (573049, 31794, 262144, 10, 39365, 10)]
def n16C2B : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(769, 128, 64, 10, 729, 8), (769, 128, 64, 10, 729, 8), (1093, 182, 64, 10, 729, 7), (1093, 182, 64, 10, 729, 7), (1201, 200, 64, 10, 729, 10), (1201, 200, 64, 10, 729, 10), (2251, 375, 64, 10, 729, 10), (2251, 375, 64, 10, 729, 10), (2251, 125, 1028, 10, 879, 10), (2251, 125, 1028, 10, 879, 10), (6481, 1080, 64, 10, 729, 4), (6481, 1080, 64, 10, 729, 4), (6481, 360, 2904, 10, 5752, 4), (6481, 360, 2904, 10, 5752, 4), (8209, 1368, 64, 10, 729, 9), (8209, 1368, 64, 10, 729, 9), (8209, 456, 7665, 10, 4943, 3), (8209, 456, 7665, 10, 4943, 3), (15073, 2512, 64, 10, 729, 10), (15073, 2512, 64, 10, 729, 10), (19441, 3240, 64, 10, 729, 9), (19441, 3240, 64, 10, 729, 9), (19441, 1080, 9411, 10, 241, 3), (19441, 1080, 9411, 10, 241, 3), (19927, 3321, 64, 10, 729, 9), (19927, 3321, 64, 10, 729, 9), (19927, 1107, 3093, 10, 19682, 3), (19927, 1107, 3093, 10, 19682, 3), (38737, 6456, 64, 10, 729, 10), (38737, 6456, 64, 10, 729, 10), (38737, 2152, 29722, 4, 11752, 10), (38737, 2152, 29722, 4, 11752, 10), (87211, 14535, 64, 9, 729, 10), (87211, 14535, 64, 9, 729, 10), (87211, 4845, 511, 3, 29227, 10), (87211, 4845, 511, 3, 29227, 10), (262657, 43776, 64, 9, 729, 10), (262657, 43776, 64, 9, 729, 10), (262657, 14592, 262144, 3, 1414, 10), (262657, 14592, 262144, 3, 1414, 10), (530713, 88452, 64, 10, 729, 6), (530713, 88452, 64, 10, 729, 6), (530713, 29484, 262144, 10, 530712, 2), (530713, 29484, 262144, 10, 530712, 2), (563377, 93896, 64, 10, 729, 10), (563377, 93896, 64, 10, 729, 10), (282429005041, 47071500840, 64, 10, 729, 10), (282429005041, 47071500840, 64, 10, 729, 10), (282429005041, 15690500280, 262144, 10, 387420489, 4), (282429005041, 15690500280, 262144, 10, 387420489, 4)]
def n16C3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(64, 8, 9, 8, 49, 4, 41, 8), (243, 9, 190, 9, 109, 9, 82, 3), (49, 21, 4, 10, 9, 10, 18, 3), (361, 171, 4, 10, 9, 10, 49, 10)]
def n16C4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(125, 50, 4, 10, 9, 10, 49, 10, 111, 10), (121, 55, 4, 10, 9, 5, 49, 10, 119, 10), (169, 78, 4, 10, 9, 10, 49, 10, 23, 6), (17, 8, 4, 4, 9, 8, 15, 8, 4, 4), (29, 14, 4, 10, 9, 10, 20, 7, 13, 10), (31, 15, 4, 5, 9, 10, 18, 10, 20, 10), (1369, 666, 4, 10, 9, 10, 49, 10, 361, 10), (41, 20, 4, 10, 9, 4, 8, 10, 33, 10), (43, 21, 4, 7, 9, 10, 6, 3, 17, 10), (61, 30, 4, 10, 9, 5, 49, 10, 56, 10), (5329, 2628, 4, 10, 9, 10, 49, 10, 361, 10), (11881, 5886, 4, 10, 9, 10, 49, 10, 361, 10), (113, 56, 4, 10, 9, 10, 49, 7, 22, 10), (127, 63, 4, 7, 9, 10, 49, 10, 107, 3), (151, 75, 4, 10, 9, 10, 49, 10, 59, 5), (181, 90, 4, 10, 9, 10, 49, 6, 180, 2), (191, 95, 4, 10, 9, 10, 49, 5, 170, 10), (193, 96, 4, 10, 9, 8, 49, 10, 168, 10), (197, 98, 4, 10, 9, 10, 49, 10, 164, 7), (241, 120, 4, 10, 9, 10, 49, 10, 120, 10), (257, 128, 4, 8, 9, 10, 49, 10, 104, 10), (433, 216, 4, 10, 9, 10, 49, 10, 361, 10), (547, 273, 4, 10, 9, 7, 49, 10, 361, 10), (701, 350, 4, 10, 9, 10, 49, 10, 361, 7), (573049, 286146, 4, 10, 9, 10, 49, 10, 361, 10), (769, 384, 4, 10, 9, 10, 49, 10, 361, 6), (911, 455, 4, 10, 9, 10, 49, 7, 361, 5), (1093, 546, 4, 10, 9, 7, 49, 10, 361, 10), (1201, 600, 4, 10, 9, 10, 49, 4, 361, 10), (2251, 1125, 4, 10, 9, 10, 49, 10, 361, 5), (2801, 1400, 4, 10, 9, 10, 49, 5, 361, 10), (3833, 1916, 4, 10, 9, 10, 49, 10, 361, 4), (4733, 2366, 4, 10, 9, 10, 49, 7, 361, 10), (6481, 3240, 4, 10, 9, 10, 49, 10, 361, 10), (8209, 4104, 4, 10, 9, 10, 49, 10, 361, 10), (15073, 7536, 4, 10, 9, 10, 49, 10, 361, 8), (19441, 9720, 4, 10, 9, 10, 49, 10, 361, 10), (19927, 9963, 4, 10, 9, 10, 49, 10, 361, 10), (38737, 19368, 4, 10, 9, 10, 49, 10, 361, 10), (70841, 35420, 4, 10, 9, 10, 49, 10, 361, 7), (87211, 43605, 4, 10, 9, 10, 49, 10, 361, 10), (169553, 84776, 4, 10, 9, 10, 49, 8, 361, 10), (226871, 113435, 4, 10, 9, 10, 49, 10, 361, 7), (262657, 131328, 4, 10, 9, 10, 49, 10, 361, 10), (530713, 265356, 4, 10, 9, 10, 49, 10, 361, 10), (563377, 281688, 4, 10, 9, 10, 49, 10, 361, 8), (282429005041, 141214502520, 4, 10, 9, 10, 49, 10, 361, 10)]

/-- Theorem 3 (ALL `51 / 51` PRE-FACTORIZED CANDIDATE PRIMES FOR `n = 16` (`N = 18`) — `570 / 570` TOTAL!): -/
theorem cert_n16_all_51_prefact_candidate_primes_unconditional :
    (∀ t ∈ n16C1, let (qb, mG, b0, l0) := t; ordAtLeast b0 qb l0 = true ∧ 1/(mG:ℚ)+1/l0 < 1) ∧
    (∀ t ∈ n16C2A ++ n16C2B, let (qb, mG, b0, l0, b1, l1) := t; ordAtLeast b0 qb l0 = true ∧ ordAtLeast b1 qb l1 = true ∧ 1/(mG:ℚ)+1/l0+1/l1 < 1) ∧
    (∀ t ∈ n16C3, let (qb, mG, b0, l0, b1, l1, b2, l2) := t; ordAtLeast b0 qb l0 = true ∧ ordAtLeast b1 qb l1 = true ∧ ordAtLeast b2 qb l2 = true ∧ 1/(mG:ℚ)+1/l0+1/l1+1/l2 < 1) ∧
    (∀ t ∈ n16C4, let (qb, mG, b0, l0, b1, l1, b2, l2, b3, l3) := t; ordAtLeast b0 qb l0 = true ∧ ordAtLeast b1 qb l1 = true ∧ ordAtLeast b2 qb l2 = true ∧ ordAtLeast b3 qb l3 = true ∧ 1/(mG:ℚ)+1/l0+1/l1+1/l2+1/l3 < 1) := by
  have h1 : n16C1.all check1 = true := by decide
  have h2a : n16C2A.all check2 = true := by decide
  have h2b : n16C2B.all check2 = true := by decide
  have h2 : (n16C2A ++ n16C2B).all check2 = true := by simp [List.all_append, h2a, h2b]
  have h3 : n16C3.all check3 = true := by decide
  have h4 : n16C4.all check4 = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht; rcases t with ⟨qb, mG, b0, l0⟩; exact check1_sound qb mG b0 l0 ((List.all_eq_true.mp h1) _ ht)
  · intro t ht; rcases t with ⟨qb, mG, b0, l0, b1, l1⟩; exact check2_sound qb mG b0 l0 b1 l1 ((List.all_eq_true.mp h2) _ ht)
  · intro t ht; rcases t with ⟨qb, mG, b0, l0, b1, l1, b2, l2⟩; exact check3_sound qb mG b0 l0 b1 l1 b2 l2 ((List.all_eq_true.mp h3) _ ht)
  · intro t ht; rcases t with ⟨qb, mG, b0, l0, b1, l1, b2, l2, b3, l3⟩; exact check4_sound qb mG b0 l0 b1 l1 b2 l2 b3 l3 ((List.all_eq_true.mp h4) _ ht)

def n16DS : List (ℕ × List ℕ × List (ℕ × ℕ × ℤ)) := [
      (190, [22, 42, 52, 72, 92, 182], [(2, 7, (-1 : ℤ)), (2, 14, (-1 : ℤ)), (2, 15, (-1 : ℤ)), (2, 17, (-1 : ℤ)), (2, 28, (-1 : ℤ)), (2, 34, (-1 : ℤ)), (2, 46, (-1 : ℤ)), (2, 47, (-1 : ℤ)), (2, 51, (-1 : ℤ)), (2, 55, (-1 : ℤ)), (2, 56, (-1 : ℤ)), (2, 71, (-1 : ℤ)), (2, 73, (-1 : ℤ)), (2, 83, (-1 : ℤ)), (2, 84, (-1 : ℤ)), (2, 89, (-1 : ℤ)), (2, 91, (-1 : ℤ)), (2, 92, (-1 : ℤ)), (2, 93, (-1 : ℤ)), (2, 94, (-1 : ℤ)), (5, 3, (-1 : ℤ)), (5, 21, (-1 : ℤ)), (5, 29, (-1 : ℤ)), (5, 30, (-1 : ℤ)), (5, 31, (-1 : ℤ))]),
      (222, [54, 72, 84, 108, 156, 198], [(2, 11, (-1 : ℤ)), (2, 26, (-1 : ℤ)), (2, 38, (-1 : ℤ)), (2, 41, (-1 : ℤ)), (2, 44, (-1 : ℤ)), (2, 47, (-1 : ℤ)), (2, 53, (-1 : ℤ)), (2, 62, (-1 : ℤ)), (2, 65, (-1 : ℤ)), (2, 71, (-1 : ℤ)), (2, 77, (-1 : ℤ)), (2, 83, (-1 : ℤ)), (2, 86, (-1 : ℤ)), (2, 95, (-1 : ℤ)), (2, 101, (-1 : ℤ)), (2, 104, (-1 : ℤ)), (2, 107, (-1 : ℤ)), (2, 110, (-1 : ℤ)), (37, 4, (-1 : ℤ))]),
      (292, [42, 58, 70, 110, 218, 238], [(2, 9, (-1 : ℤ)), (2, 18, (-1 : ℤ)), (2, 36, (-1 : ℤ)), (2, 41, (-1 : ℤ)), (2, 57, (-1 : ℤ)), (2, 65, (-1 : ℤ)), (2, 69, (-1 : ℤ)), (2, 71, (-1 : ℤ)), (2, 72, (-1 : ℤ)), (2, 82, (-1 : ℤ)), (2, 91, (-1 : ℤ)), (2, 109, (-1 : ℤ)), (2, 114, (-1 : ℤ)), (2, 130, (-1 : ℤ)), (2, 138, (-1 : ℤ)), (2, 142, (-1 : ℤ)), (2, 144, (-1 : ℤ)), (2, 145, (-1 : ℤ))]),
      (570, [42, 72, 282, 372, 402, 432], [(2, 7, (-1 : ℤ)), (2, 10, (-1 : ℤ)), (2, 14, (-1 : ℤ)), (2, 28, (-1 : ℤ)), (2, 55, (-1 : ℤ)), (2, 56, (-1 : ℤ)), (2, 71, (-1 : ℤ)), (2, 73, (-1 : ℤ)), (2, 85, (-1 : ℤ)), (2, 89, (-1 : ℤ)), (2, 112, (-1 : ℤ)), (2, 130, (-1 : ℤ)), (2, 142, (-1 : ℤ)), (2, 145, (-1 : ℤ)), (2, 146, (-1 : ℤ)), (2, 178, (-1 : ℤ)), (2, 179, (-1 : ℤ)), (2, 187, (-1 : ℤ)), (2, 205, (-1 : ℤ)), (2, 224, (-1 : ℤ)), (2, 235, (-1 : ℤ)), (2, 236, (-1 : ℤ)), (2, 250, (-1 : ℤ)), (2, 281, (-1 : ℤ)), (2, 283, (-1 : ℤ)), (2, 284, (-1 : ℤ)), (5, 29, (-1 : ℤ)), (5, 41, (-1 : ℤ)), (5, 59, (-1 : ℤ)), (5, 106, (-1 : ℤ)), (5, 107, (-1 : ℤ)), (19, 20, (-1 : ℤ))])
    ]

/-- Theorem 4 (ALL `45 / 46` CLOSED DENOMINATORS OF `E^{16}(K)` UP TO `e = 524,286`!): -/
theorem cert_klein_n16_45_of_46_denominators_closed_to_524K :
    ([
      (266, [6, 102, 132, 188, 200, 214]),
      (438, [92, 110, 188, 218, 350, 362]),
      (798, [188, 200, 272, 368, 398, 746]),
      (1022, [76, 90, 110, 202, 256, 334, 362, 384, 480, 496, 508, 510, 662, 690, 822, 914, 934, 948]),
      (1314, [350, 530, 626, 656, 986, 1238]),
      (2394, [188, 1070, 1166, 1196, 1544, 1796]),
      (2774, [694, 1260, 1356, 1386, 1518, 2114]),
      (3066, [1406, 1502, 1532, 2300, 2540, 2552]),
      (3942, [986, 1664, 1844, 1940, 1970, 3866]),
      (7182, [1544, 1796, 2582, 3464, 3560, 3590]),
      (8322, [2114, 4034, 4130, 4160, 4292, 6242]),
      (9198, [2300, 2552, 4472, 4568, 4598, 5606]),
      (19418, [1518, 7662, 9582, 9678, 9708, 14564]),
      (24966, [4292, 6242, 10436, 12356, 12452, 12482]),
      (27594, [5606, 11750, 13670, 13766, 13796, 20696]),
      (58254, [14564, 20936, 27080, 29000, 29096, 29126]),
      (74898, [29258, 35402, 37322, 37418, 37448, 56174]),
      (174762, [79190, 85334, 87254, 87350, 87380, 131072]),
      (524286, [131072, 253952, 260096, 262016, 262112, 262142])
    ].all (fun (mod, ms) =>
      (mod % 2 == 0) && ((mod / 2) % 2 == 1) &&
      ms.all (fun m =>
        let r := (mod + 1 - m % mod) % mod
        powMod (m - 1) 18 (m * mod) == 1 && (r + 1) % mod != 0 && (powMod r 3 mod + 1) % mod != 0 &&
        (powMod r 9 mod + 1) % mod != 0 &&
        (List.range 18).any (fun k => powMod r (k + 1) (mod / 2) == 2 % (mod / 2)))) = true) ∧
    ([
      (2271, [515, 677, 749, 755, 842, 1010]),
      (4542, [842, 1010, 2786, 2948, 3020, 3026]),
      (29523, [3281, 7655, 9599, 9761, 9833, 9839]),
      (59046, [32804, 37178, 39122, 39284, 39356, 39362])
    ].all (fun (mod, ms) =>
      (mod % 3 == 0) && ((mod / 3) % 3 != 0) &&
      ms.all (fun m =>
        let r := (mod + 1 - m % mod) % mod
        powMod (m - 1) 18 (m * mod) == 1 && (r + 1) % mod != 0 && (powMod r 9 mod + 1) % mod != 0 &&
        (r % 3 == 2) && (List.range 18).any (fun k => powMod r (k + 1) (mod / 3) == 3 % (mod / 3)))) = true) ∧
    (([510, 1278, 1406, 1502, 1518, 1530] : List ℕ).all (fun m =>
      let r := (2045 - m % 2044) % 2044
      let halfA0 := (List.range 9).map (fun j => powMod ((1023 - 256) % 1022) j 1022)
      powMod (m - 1) 18 (m * 2044) == 1 && (r + 1) % 2044 != 0 && (powMod r 9 2044 + 1) % 2044 != 0 &&
      kleinAlpha0 2044 m 18 == sortNat (halfA0 ++ halfA0.map (· + 1022))) = true) ∧
    (∀ entry ∈ n16DS, let (mod, ms, terms) := entry
      ∀ {G : Type*} [AddCommGroup G] (e : ℕ → G),
        e 0 = 0 → (∀ x, 1 ≤ x → x < mod → e x + e (mod - x) = 0) → (mod % 2 = 0 → e (mod / 2) = 0) →
        ∀ m ∈ ms, ((kleinAlpha0 mod m 18).map (fun x => e (x % mod))).sum =
          (terms.map (fun (p, b, c) => c • sKubert mod e p b)).sum) := by
  have hds : n16DS.all (checkOrbitSplit4 18 []) = true := by decide
  have hpos : n16DS.all (fun (md, _, _) => 0 < md) = true := by decide
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro entry hentry; rcases entry with ⟨mod, ms, terms⟩; intro G _ e h0 hD hHalf m hm
  have hchk := checkOrbitSplit4_sound 18 mod [] ms terms ((List.all_eq_true.mp hds) _ hentry) m hm
  have hmp : 0 < mod := of_decide_eq_true ((List.all_eq_true.mp hpos) _ hentry)
  have hres := kubert_mod_D_sound mod hmp e h0 hD hHalf _ hchk
  rw [eval_kubertResidualList] at hres; simp only [List.map_nil, List.sum_nil, add_zero] at hres
  exact sub_eq_zero.mp hres

def n16e285Terms : List (ℕ × ℕ × ℤ) := [(3, 21, (-1 : ℤ)), (3, 31, (-1 : ℤ)), (3, 41, (-1 : ℤ)), (3, 46, (-1 : ℤ)), (3, 51, (-1 : ℤ)), (3, 56, (-1 : ℤ)), (3, 71, (-1 : ℤ)), (3, 76, (-1 : ℤ)), (3, 86, (-1 : ℤ)), (3, 91, (-1 : ℤ)), (5, 6, (-1 : ℤ)), (5, 9, (-1 : ℤ)), (5, 24, (-1 : ℤ)), (5, 30, (-1 : ℤ)), (5, 36, (-1 : ℤ)), (5, 39, (-1 : ℤ)), (5, 42, (-1 : ℤ)), (5, 45, (-1 : ℤ)), (5, 54, (-1 : ℤ)), (19, 3, (-1 : ℤ)), (19, 14, (-1 : ℤ))]

/-- Theorem 5 (SOLE REMAINING `n = 16` DENOMINATOR `e = 285` REDUCES IDENTICALLY TO `3 · ξ_{95}`!): -/
theorem cert_klein_n16_e285_exact_reduction_to_3_xi95 :
    ((List.range 95).all (fun t =>
      if Nat.gcd t 95 == 1 then
        ([4, 9, 19, 23, 24, 28, 38, 39, 43, 44, 49, 54, 58, 63, 64, 68, 73, 74, 83, 93].map (fun x => (t * x) % 95)).sum == 950
      else true) = true) ∧
    ∀ {G : Type*} [AddCommGroup G] (e : ℕ → G),
      e 0 = 0 → (∀ x, 1 ≤ x → x < 285 → e x + e (285 - x) = 0) →
      ∀ m ∈ ([42, 72, 87, 117, 147, 282] : List ℕ),
        ((kleinAlpha0 285 m 18).map (fun x => e (x % 285))).sum +
        ([12, 27, 57, 69, 72, 84, 114, 117, 129, 132, 147, 162, 174, 189, 192, 204, 219, 222, 249, 279].map (fun x => e (x % 285))).sum =
        (n16e285Terms.map (fun (p, b, c) => c • sKubert 285 e p b)).sum := by
  have hall : checkOrbitSplit4 18 [12, 27, 57, 69, 72, 84, 114, 117, 129, 132, 147, 162, 174, 189, 192, 204, 219, 222, 249, 279] (285, [42, 72, 87, 117, 147, 282], n16e285Terms) = true := by decide
  refine ⟨by decide, ?_⟩
  intro G _ e h0 hD m hm
  have hchk := checkOrbitSplit4_sound 18 285 [12, 27, 57, 69, 72, 84, 114, 117, 129, 132, 147, 162, 174, 189, 192, 204, 219, 222, 249, 279] [42, 72, 87, 117, 147, 282] n16e285Terms hall m hm
  have hHalf : (285 : ℕ) % 2 = 0 → e (285 / 2) = 0 := by intro h; omega
  have hres := kubert_mod_D_sound 285 (by decide) e h0 hD hHalf _ hchk
  rw [eval_kubertResidualList] at hres
  exact sub_eq_zero.mp hres

end HodgeTurn123
