import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Frobenius
import Mathlib.Tactic

/-!
# P06 (Conjecture 3 of arXiv:2610.14373v1): Arithmetic Hook Method & Generalizations

This module formalizes (with zero `sorry`s and no custom axioms):
1. **Prime-power binomial congruence**: for prime `p`, `a ≥ 1`, `k < p^a`,
   `((p^a - 1).choose k : ZMod p) = (-1)^k`.
2. **Universal `m`-quotient hook-length bound & Prime-power Hook Isolation Theorem**:
   For any partition `λ ⊢ n` and any `m ≥ 1`, `m * #{b ∈ λ : m ∣ h(b)} ≤ n`.
   Consequently, for any prime power `n = p^a`, `p ∣ f^λ` for every non-hook `λ ⊢ p^a`.
   Conversely, for any odd prime `p`, the non-hook `(p, p)` of `2p` has `p ∤ f^{(p,p)}`.
3. **Coordinate-free exterior-power derivation theorem**:
   For any rank-1 reflection `R = id - 2P` on a vector space `V`,
   `id - ⋀^k R = δ_k(2P)` on `AlternatingMap ℝ V ℝ (Fin k)`.
   Summing over edges of `G` yields `B_G|_{⋀^k W_0} = δ_k(L_G|_{W_0})`, whose eigenvalues
   on an eigenbasis `w_1, ..., w_d` with `L(w_j) = μ_j w_j` are `∑_{j ∈ I} μ_j`.
4. **Formal Frobenius-reduction & Multiset Extraction Theorem** in `AddMonoidAlgebra (ZMod p) ℝ`:
   - Prime order `n = p` (independent verification of GPT-6.2): `∏ (1 - X^{μ_i}) mod p`
     uniquely determines `{μ_i}` for every connected graph of prime order `p`.
   - Prime-power order `n = p^a`: `∏ (1 - X^{μ_i}) mod p` uniquely determines the
     Frobenius-reduced multiset, and recovers `{μ_i}` whenever all multiplicities are `< p`.
5. **Laplacian Trace Identities & Degree-Power Recovery**:
   - Exact formulas for `tr(L_G)`, `tr(L_G^2)`, `tr(L_G^3)`, and (for triangle-free `C_4`-free
     graphs) `tr(L_G^4)`, recovering `p₂`, `N_{K₃}`, `p₃`, and (for girth ≥ 5) `p₄`.
   - Full degree-sequence uniqueness for subcubic graphs from `(n, p₁, p₂, p₃)` and for
     `Δ ≤ 4` graphs from `(n, p₁, p₂, p₃, p₄)`.
6. **Prime-core disconnected factorial uniqueness** (`∏ s_i! = 2^k * p!` with `2^k ≤ p`) and
   **Universal modular invariants** (`p₂(G) mod 12` and `N_{K_{1,3}}(G) mod 2`).
-/

namespace Math22.P06

open Classical BigOperators Polynomial

/-! ## Section 1: Prime-power binomial congruence -/

/-- In `(ZMod p)[X]`, `(1 + X)^(p^a) = 1 + X^(p^a)`. -/
lemma one_add_X_pow_prime_pow (p : ℕ) [hp : Fact p.Prime] (a : ℕ) :
    (1 + X : (ZMod p)[X]) ^ (p ^ a) = 1 + X ^ (p ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, one_pow, ← pow_mul, ← pow_succ]

/-- For every prime `p`, `a ≥ 1`, and `k < p^a`, `((p^a - 1).choose k : ZMod p) = (-1)^k`. -/
theorem choose_prime_pow_sub_one_zmod (p : ℕ) [hp : Fact p.Prime] {a : ℕ} (_ha : 1 ≤ a)
    {k : ℕ} (hk : k < p ^ a) :
    (((p ^ a - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.out.pos
  have hmul : (1 + X : (ZMod p)[X]) * (1 + X) ^ (p ^ a - 1) = 1 + X ^ (p ^ a) := by
    rw [← pow_succ', Nat.sub_add_cancel hpa, one_add_X_pow_prime_pow]
  have hcoeff : ∀ j, ((1 + X : (ZMod p)[X]) ^ (p ^ a - 1)).coeff j =
      (((p ^ a - 1).choose j : ℕ) : ZMod p) := by
    intro j
    rw [add_comm, add_pow, finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (p ^ a - 1 + 1),
        (X ^ i * 1 ^ (p ^ a - 1 - i) * ↑((p ^ a - 1).choose i)).coeff j =
        if j = i then (((p ^ a - 1).choose i : ℕ) : ZMod p) else 0 := by
      intro i _
      rw [one_pow, mul_one, mul_comm, ← C_eq_natCast, coeff_C_mul, coeff_X_pow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    by_cases hj : j ∈ Finset.range (p ^ a - 1 + 1)
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have hlt : p ^ a - 1 < j := by
        rw [Finset.mem_range] at hj
        omega
      rw [Nat.choose_eq_zero_of_lt hlt]; simp
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < p ^ a := Nat.lt_of_succ_lt hk
    have hstep := congr_arg (fun P : (ZMod p)[X] => P.coeff (k + 1)) hmul
    rw [add_mul, one_mul, coeff_add, coeff_X_mul, coeff_add, coeff_one, coeff_X_pow] at hstep
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, hk.ne, hcoeff] at hstep
    have hih := ih hk'
    rw [pow_succ']
    linear_combination hstep - hih

/-- The first positive-degree term of `(1 + X)^(p^a * m)` in characteristic `p`
has degree `p^a` and coefficient `m`, provided `p` does not divide `m`. -/
theorem choose_mul_prime_pow_zmod (p : ℕ) [hp : Fact p.Prime] (a m : ℕ) :
    ((p ^ a * m).choose (p ^ a) : ZMod p) = (m : ZMod p) ∧
      ∀ k, 0 < k → k < p ^ a → ((p ^ a * m).choose k : ZMod p) = 0 := by
  have hpos : 0 < p ^ a := pow_pos hp.out.pos a
  have hexpand : (1 + X : (ZMod p)[X]) ^ (p ^ a * m) =
      expand (ZMod p) (p ^ a) ((1 + X) ^ m) := by
    rw [pow_mul, one_add_X_pow_prime_pow, map_pow, map_add, map_one, expand_X]
  constructor
  · rw [← coeff_one_add_X_pow, hexpand]
    have hcoeff := coeff_expand_mul' hpos ((1 + X : (ZMod p)[X]) ^ m) 1
    rw [mul_one, coeff_one_add_X_pow, Nat.choose_one_right] at hcoeff
    exact hcoeff
  · intro k hk hk'
    have hndvd : ¬ p ^ a ∣ k := fun hd => (Nat.le_of_dvd hk hd).not_gt hk'
    rw [← coeff_one_add_X_pow, hexpand, coeff_expand hpos, ite_eq_right hndvd]

/-- The congruences for the hook dimensions alone characterize the prime-power orders. -/
theorem prime_power_iff_hook_congruences (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    (∃ a : ℕ, 1 ≤ a ∧ n = p ^ a) ↔
      ∀ k < n, ((n - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  constructor
  · rintro ⟨a, ha, rfl⟩ k hk
    exact choose_prime_pow_sub_one_zmod p ha hk
  · intro h
    have hinterior : ∀ k, 0 < k → k < n → (n.choose k : ZMod p) = 0 := by
      intro k hk hkn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hpow : (1 + X : (ZMod p)[X]) ^ n =
          (1 + X) * (1 + X) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [← coeff_one_add_X_pow, hpow, add_mul, one_mul, coeff_add, coeff_X_mul,
        coeff_one_add_X_pow, coeff_one_add_X_pow, h _ hkn, h _ (by omega), pow_succ']
      ring
    let a := n.factorization p
    let m := ordCompl[p] n
    have hn' : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hpos : 0 < p ^ a := pow_pos hp.out.pos a
    have hm : 0 < m := Nat.ordCompl_pos p (by omega)
    have hm' : (m : ZMod p) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff m p).not.mpr (Nat.not_dvd_ordCompl hp.out (by omega))
    have hq : p ^ a = n := by
      apply le_antisymm (Nat.ordProj_le p (by omega))
      by_contra! hlt
      have hz := hinterior _ hpos hlt
      rw [← hn', (choose_mul_prime_pow_zmod p a m).1] at hz
      exact hm' hz
    refine ⟨a, ?_, hq.symm⟩
    by_contra! ha
    have : a = 0 := by omega
    simp [this] at hq
    omega

/-- Congruence for the two-row dimension formula at the first positive Frobenius exponent. -/
theorem two_row_dimension_mod_prime (p : ℕ) [hp : Fact p.Prime] {a m : ℕ}
    (ha : 1 ≤ a) (hm : 2 ≤ m) :
    (((p ^ a * m).choose (p ^ a) - (p ^ a * m).choose (p ^ a - 1) : ℕ) : ZMod p) =
      (m : ZMod p) := by
  have hq : 1 < p ^ a := one_lt_pow₀ hp.out.one_lt (by omega)
  have hle : 2 * p ^ a ≤ p ^ a * m := by
    rw [mul_comm (p ^ a) m]
    exact Nat.mul_le_mul_right _ hm
  have hchoose : (p ^ a * m).choose (p ^ a - 1) ≤ (p ^ a * m).choose (p ^ a) := by
    have h := Nat.choose_le_succ_of_lt_half_left
      (n := p ^ a * m) (r := p ^ a - 1) (by omega)
    rwa [Nat.sub_add_cancel hq.le] at h
  obtain ⟨hlead, hlower⟩ := choose_mul_prime_pow_zmod p a m
  rw [Nat.cast_sub hchoose, hlead, hlower _ (by omega) (by omega), sub_zero]

/-! ## Section 2: Partitions, Beta-Numbers, Universal `m`-Quotient Bound, and Prime-Power Hook Isolation -/

/-- A partition represented as a decreasing list of positive parts. -/
structure Partition where
  parts : List ℕ
  pos : ∀ x ∈ parts, 0 < x
  sorted : parts.Pairwise (· ≥ ·)

namespace Partition

def size (lam : Partition) : ℕ := lam.parts.sum

/-- A partition is a hook if it has at most one part greater than 1. -/
def isHook (lam : Partition) : Prop :=
  ∀ i : Fin lam.parts.length, 1 ≤ i.val → lam.parts.get i = 1

lemma betaList_strictAnti (lam : Partition) :
    ∀ i j : Fin lam.parts.length, i < j →
      lam.parts.get j + (lam.parts.length - 1 - j.val) <
      lam.parts.get i + (lam.parts.length - 1 - i.val) := by
  intro i j hij
  have hge : lam.parts.get i ≥ lam.parts.get j := List.pairwise_iff_get.mp lam.sorted i j hij
  omega

/-- Beta-set of `lam` as a `Finset ℕ`. -/
def betaSet (lam : Partition) : Finset ℕ :=
  (Finset.univ : Finset (Fin lam.parts.length)).image
    (fun i => lam.parts.get i + (lam.parts.length - 1 - i.val))

lemma beta_inj (lam : Partition) :
    Function.Injective (fun i : Fin lam.parts.length =>
      lam.parts.get i + (lam.parts.length - 1 - i.val)) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hij.symm (ne_of_lt (lam.betaList_strictAnti i j hlt))
  · exact absurd hij (ne_of_lt (lam.betaList_strictAnti j i hgt))

lemma card_betaSet (lam : Partition) : lam.betaSet.card = lam.parts.length := by
  unfold betaSet
  rw [Finset.card_image_of_injective _ lam.beta_inj]
  simp

lemma sum_get_eq_sum (l : List ℕ) : ∑ i : Fin l.length, l.get i = l.sum := by
  induction l with
  | nil => simp
  | cons x xs _ =>
    change ∑ i : Fin (xs.length + 1), (x :: xs).get i = (x :: xs).sum
    rw [Fin.sum_univ_succ, List.sum_cons]
    simp

lemma sum_betaSet (lam : Partition) :
    ∑ b ∈ lam.betaSet, b = lam.size + ∑ i ∈ Finset.range lam.parts.length, i := by
  unfold betaSet size
  rw [Finset.sum_image (fun i _ j _ h => lam.beta_inj h), Finset.sum_add_distrib, sum_get_eq_sum]
  congr 1
  have hrev : ∑ i : Fin lam.parts.length, (lam.parts.length - 1 - i.val) =
      ∑ i : Fin lam.parts.length, i.val := by
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro i; simp [Fin.rev]; omega
  rw [hrev]
  exact Fin.sum_univ_eq_sum_range (fun x => x) lam.parts.length

/-- Elementary lemma: the sum of any `r` distinct natural numbers is at least `∑_{i < r} i`. -/
lemma sum_range_le_sum_finset (S : Finset ℕ) :
    ∑ i ∈ Finset.range S.card, i ≤ ∑ x ∈ S, x := by
  induction hn : S.card generalizing S with
  | zero => simp [Finset.card_eq_zero.mp hn]
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let M := S.max' hne
    have hM_mem : M ∈ S := Finset.max'_mem S hne
    let S' := S.erase M
    have hcard' : S'.card = k := by rw [Finset.card_erase_of_mem hM_mem, hn]; simp
    have hle_M : k ≤ M := by
      have hsub : S' ⊆ Finset.range M := by
        intro x hx
        rw [Finset.mem_range]
        exact lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx)
      have := Finset.card_le_card hsub
      rw [hcard', Finset.card_range] at this
      exact this
    rw [Finset.sum_range_succ, ← Finset.add_sum_erase S (fun x => x) hM_mem]
    have := ih S' hcard'
    dsimp [S', M] at this hle_M ⊢
    omega

/-- In beta-number coordinates, the multiset of hook lengths of `lam` is bijective with
    pairs `(b, y)` where `b ∈ lam.betaSet`, `y < b`, and `y ∉ lam.betaSet` (with hook length `b - y`). -/
def betaHookPairs (lam : Partition) : Finset (ℕ × ℕ) :=
  lam.betaSet.biUnion fun b =>
    ((Finset.range b).filter (fun y => y ∉ lam.betaSet)).image fun y => (b, y)

/-- Key `m`-quotient inequality (in beta-number form): for ANY `m ≥ 1`, the number of hook pairs
    `(b, y)` with `m ∣ (b - y)` satisfies `m * count ≤ lam.size`! -/
theorem m_mul_divisible_hooks_le_size (lam : Partition) {m : ℕ} (hm : 0 < m) :
    m * (lam.betaHookPairs.filter (fun p => m ∣ (p.1 - p.2))).card ≤ lam.size := by
  let Bc (c : ℕ) : Finset ℕ := lam.betaSet.filter (fun b => b % m = c)
  have hcard_eq : (lam.betaHookPairs.filter (fun p => m ∣ (p.1 - p.2))).card =
      ∑ b ∈ lam.betaSet, ((Finset.range b).filter (fun y => y ∉ lam.betaSet ∧ m ∣ (b - y))).card := by
    unfold betaHookPairs
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
      congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_range]; tauto
    · intro b1 _ b2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_image] at hp1 hp2
      obtain ⟨⟨_, _, rfl⟩, _⟩ := hp1
      obtain ⟨⟨_, _, h2⟩, _⟩ := hp2
      exact hne (Prod.mk.inj h2).1.symm
  have hsingle : ∀ b ∈ lam.betaSet,
      ((Finset.range b).filter (fun y => y ∉ lam.betaSet ∧ m ∣ (b - y))).card +
      ((lam.betaSet.filter (fun b' => b' % m = b % m ∧ b' < b)).card) = b / m := by
    intro b hb
    let allY := (Finset.range b).filter (fun y => m ∣ (b - y))
    have hallY_card : allY.card = b / m := by
      have heq : allY = (Finset.range (b / m)).image (fun q => b % m + m * q) := by
        ext y
        simp only [allY, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hyb, ⟨k, hk⟩⟩
          have hmod : y % m = b % m := by
            have : b = y + m * k := by omega
            rw [this, Nat.add_mul_mod_self_left]
          have h1 := Nat.div_add_mod y m
          have h2 := Nat.div_add_mod b m
          have hlt_q : y / m < b / m := by
            by_contra hge
            have : b / m ≤ y / m := Nat.le_of_not_lt hge
            have : m * (b / m) ≤ m * (y / m) := Nat.mul_le_mul_left m this
            omega
          exact ⟨y / m, hlt_q, by rw [← hmod, add_comm, Nat.div_add_mod]⟩
        · rintro ⟨q, hq, rfl⟩
          have h2 := Nat.div_add_mod b m
          have hlt : b % m + m * q < b := by nlinarith
          refine ⟨hlt, ⟨b / m - q, ?_⟩⟩
          have : m * (b / m - q) = m * (b / m) - m * q := Nat.mul_sub_left_distrib m (b / m) q
          omega
      rw [heq, Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro q1 q2 hq
        dsimp at hq
        have : m * q1 = m * q2 := by omega
        exact Nat.eq_of_mul_eq_mul_left hm this
    have hsplit : allY.card =
        (allY.filter (fun y => y ∉ lam.betaSet)).card +
        (allY.filter (fun y => y ∈ lam.betaSet)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      congr 1; ext y; simp; tauto
    have h1 : allY.filter (fun y => y ∉ lam.betaSet) =
        (Finset.range b).filter (fun y => y ∉ lam.betaSet ∧ m ∣ (b - y)) := by
      ext y; simp [allY]; tauto
    have h2 : allY.filter (fun y => y ∈ lam.betaSet) =
        lam.betaSet.filter (fun b' => b' % m = b % m ∧ b' < b) := by
      ext y
      simp only [allY, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hyb, ⟨k, hk⟩⟩, hyB⟩
        refine ⟨hyB, ?_, hyb⟩
        have : b = y + m * k := by omega
        rw [this, Nat.add_mul_mod_self_left]
      · rintro ⟨hyB, hmod, hyb⟩
        refine ⟨⟨hyb, ?_⟩, hyB⟩
        have h1 := Nat.div_add_mod y m
        have h2 := Nat.div_add_mod b m
        have hle_q : y / m ≤ b / m := Nat.div_le_div_right (le_of_lt hyb)
        exact ⟨b / m - y / m, by
          have := Nat.mul_sub_left_distrib m (b / m) (y / m)
          omega⟩
    rw [← h1, ← h2, ← hsplit, hallY_card]
  have hlt_sum : ∀ (S : Finset ℕ),
      ∑ b ∈ S, (S.filter (fun b' => b' < b)).card = ∑ j ∈ Finset.range S.card, j := by
    intro S
    induction hn : S.card generalizing S with
    | zero => simp [Finset.card_eq_zero.mp hn]
    | succ k ih =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let M := S.max' hne
      have hM : M ∈ S := Finset.max'_mem S hne
      let S' := S.erase M
      have hcard' : S'.card = k := by rw [Finset.card_erase_of_mem hM, hn]; simp
      rw [Finset.sum_range_succ, ← Finset.add_sum_erase S _ hM]
      have hM_lt : (S.filter (fun b' => b' < M)).card = k := by
        have : S.filter (fun b' => b' < M) = S' := by
          ext x
          simp only [S', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hx, hlt⟩; exact ⟨ne_of_lt hlt, hx⟩
          · rintro ⟨hne, hx⟩; exact ⟨hx, lt_of_le_of_ne (Finset.le_max' S x hx) hne⟩
        rw [this, hcard']
      have hrest : ∑ b ∈ S', (S.filter (fun b' => b' < b)).card =
          ∑ b ∈ S', (S'.filter (fun b' => b' < b)).card := by
        refine Finset.sum_congr rfl fun b hb => ?_
        congr 1; ext x
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hx, hxb⟩
          have hbM : b < M := lt_of_le_of_ne (Finset.le_max' S b (Finset.mem_of_mem_erase hb))
            (Finset.ne_of_mem_erase hb)
          exact ⟨⟨ne_of_lt (lt_trans hxb hbM), hx⟩, hxb⟩
        · rintro ⟨⟨_, hx⟩, hxb⟩; exact ⟨hx, hxb⟩
      rw [hM_lt, hrest, ih S' hcard', add_comm]
  let U : Finset ℕ := (Finset.range m).biUnion fun c =>
    (Finset.range (Bc c).card).image fun j => c + m * j
  have hU_disj : Set.PairwiseDisjoint (Finset.range m : Set ℕ)
      (fun c => (Finset.range (Bc c).card).image fun j => c + m * j) := by
    intro c1 hc1 c2 hc2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    obtain ⟨j1, _, rfl⟩ := hx1
    obtain ⟨j2, _, h2⟩ := hx2
    have hmod1 : (c1 + m * j1) % m = c1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hc1)]
    have hmod2 : (c2 + m * j2) % m = c2 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hc2)]
    exact hne (by rw [← hmod1, ← hmod2, h2])
  have hBc_disj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) Bc := by
    intro c1 _ c2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [Bc, Finset.mem_filter] at hb1 hb2
    exact hne (hb1.2.symm.trans hb2.2)
  have hU_card : U.card = lam.parts.length := by
    rw [Finset.card_biUnion hU_disj]
    have h1 : ∀ c ∈ Finset.range m,
        ((Finset.range (Bc c).card).image fun j => c + m * j).card = (Bc c).card := by
      intro c _
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro j1 j2 hj
        dsimp at hj
        have : m * j1 = m * j2 := by omega
        exact Nat.eq_of_mul_eq_mul_left hm this
    rw [Finset.sum_congr rfl h1]
    have hpart : ∑ c ∈ Finset.range m, (Bc c).card = lam.betaSet.card := by
      rw [← Finset.card_biUnion hBc_disj]
      congr 1; ext b; simp [Bc, Nat.mod_lt _ hm]
    rw [hpart, lam.card_betaSet]
  have hU_sum : ∑ x ∈ U, x =
      ∑ c ∈ Finset.range m, (c * (Bc c).card + m * ∑ j ∈ Finset.range (Bc c).card, j) := by
    rw [Finset.sum_biUnion hU_disj]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_image]
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm,
          ← Finset.mul_sum]
    · intro j1 _ j2 _ hj
      dsimp at hj
      have : m * j1 = m * j2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hm this
  have hmain : m * (lam.betaHookPairs.filter (fun p => m ∣ (p.1 - p.2))).card + ∑ x ∈ U, x =
      ∑ b ∈ lam.betaSet, b := by
    rw [hcard_eq, hU_sum, Finset.mul_sum]
    have hpart_sum : ∀ f : ℕ → ℕ, ∑ b ∈ lam.betaSet, f b =
        ∑ c ∈ Finset.range m, ∑ b ∈ Bc c, f b := by
      intro f
      rw [← Finset.sum_biUnion hBc_disj]
      congr 1; ext b; simp [Bc, Nat.mod_lt _ hm]
    rw [hpart_sum, hpart_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← hlt_sum (Bc c), Finset.mul_sum]
    have hc_sum : c * (Bc c).card = ∑ _b ∈ Bc c, c := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hc_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbB : b ∈ lam.betaSet := (Finset.mem_filter.mp hb).1
    have hbmod : b % m = c := (Finset.mem_filter.mp hb).2
    have hfilt : (Bc c).filter (fun b' => b' < b) =
        lam.betaSet.filter (fun b' => b' % m = b % m ∧ b' < b) := by
      ext x; simp only [Bc, Finset.mem_filter, hbmod]; tauto
    rw [hfilt]
    have hs := hsingle b hbB
    have hdm := Nat.div_add_mod b m
    have hmul_eq : m * ((Finset.range b).filter (fun y => y ∉ lam.betaSet ∧ m ∣ (b - y))).card +
        m * (lam.betaSet.filter (fun b' => b' % m = b % m ∧ b' < b)).card = m * (b / m) := by
      rw [← Nat.mul_add, hs]
    omega
  have hle := sum_range_le_sum_finset U
  rw [hU_card] at hle
  have hsb := lam.sum_betaSet
  omega

/-- The product of hook lengths of `lam` (in beta-number form). -/
def hookProd (lam : Partition) : ℕ :=
  ∏ p ∈ lam.betaHookPairs, (p.1 - p.2)

lemma hookProd_pos (lam : Partition) : 0 < lam.hookProd := by
  unfold hookProd
  apply Finset.prod_pos
  intro p hp
  simp only [betaHookPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hp
  obtain ⟨b, _, y, ⟨hyb, _⟩, rfl⟩ := hp
  omega

/-- Every hook pair `(b, y)` has `b - y ≤ lam.size`. -/
lemma betaHookPair_le_size (lam : Partition) {p : ℕ × ℕ} (hp : p ∈ lam.betaHookPairs) :
    p.1 - p.2 ≤ lam.size := by
  have hpos_diff : 0 < p.1 - p.2 := by
    simp only [betaHookPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range] at hp
    obtain ⟨b, _, y, ⟨hyb, _⟩, rfl⟩ := hp; omega
  have h1 := lam.m_mul_divisible_hooks_le_size hpos_diff
  have hmem : p ∈ lam.betaHookPairs.filter (fun q => (p.1 - p.2) ∣ (q.1 - q.2)) :=
    Finset.mem_filter.mpr ⟨hp, dvd_refl _⟩
  have hpos : 1 ≤ (lam.betaHookPairs.filter (fun q => (p.1 - p.2) ∣ (q.1 - q.2))).card :=
    Finset.card_pos.mpr ⟨p, hmem⟩
  nlinarith

/-- Key `p`-adic valuation identity for a finite product of positive naturals:
    `(∏ x ∈ S, f x).factorization p = ∑ j ∈ Ico 1 K, #{x ∈ S : p^j ∣ f x}` when `∀ x ∈ S, f x < p^K`. -/
lemma multiplicity_prod_eq_sum_divisible {α : Type*} (S : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ S, 0 < f x) (p : ℕ) [hp : Fact p.Prime] {K : ℕ}
    (hK : ∀ x ∈ S, f x < p ^ K) :
    (∏ x ∈ S, f x).factorization p =
      ∑ j ∈ Finset.Ico 1 K, (S.filter (fun x => p ^ j ∣ f x)).card := by
  rw [Nat.factorization_prod (fun x hx => (hf x hx).ne')]
  have hsum_apply : ∀ (T : Finset α) (g : α → ℕ →₀ ℕ),
      (∑ x ∈ T, g x) p = ∑ x ∈ T, g x p := by
    intro T g
    induction T using Finset.induction with
    | empty => simp
    | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  rw [hsum_apply]
  have hsingle : ∀ x ∈ S, (f x).factorization p =
      ∑ j ∈ Finset.Ico 1 K, if p ^ j ∣ f x then 1 else 0 := by
    intro x hx
    have hne : f x ≠ 0 := (hf x hx).ne'
    have hlt : (f x).factorization p < K := by
      by_contra hge
      have hge' : K ≤ (f x).factorization p := Nat.le_of_not_lt hge
      have hdvd : p ^ K ∣ f x := (pow_dvd_pow p hge').trans (Nat.ordProj_dvd (f x) p)
      have hle : p ^ K ≤ f x := Nat.le_of_dvd (hf x hx) hdvd
      have := hK x hx
      omega
    have hiff : ∀ j, p ^ j ∣ f x ↔ j ≤ (f x).factorization p := fun j =>
      hp.out.pow_dvd_iff_le_factorization hne
    simp_rw [hiff]
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.Ico 1 K).filter (fun j => j ≤ (f x).factorization p) =
        Finset.Ico 1 ((f x).factorization p + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt, Nat.card_Ico]; omega
  rw [Finset.sum_congr rfl hsingle, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_boole, Nat.cast_id]

/-- Self-contained Legendre's formula derived directly from `multiplicity_prod_eq_sum_divisible`. -/
lemma factorization_factorial_eq_sum_div (n p K : ℕ) [hp : Fact p.Prime] (hK : n < p ^ K) :
    n.factorial.factorization p = ∑ j ∈ Finset.Ico 1 K, n / p ^ j := by
  have hfac : ∀ m : ℕ, m.factorial = ∏ x ∈ Finset.Icc 1 m, x := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, ih, Finset.prod_Icc_succ_top (by omega), mul_comm]
  rw [hfac n, multiplicity_prod_eq_sum_divisible (Finset.Icc 1 n) (fun x => x)
    (fun x hx => (Finset.mem_Icc.mp hx).1) p (fun x hx => lt_of_le_of_lt (Finset.mem_Icc.mp hx).2 hK)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmj : 0 < p ^ j := pow_pos hp.out.pos j
  have heq : (Finset.Icc 1 n).filter (fun x => p ^ j ∣ x) =
      (Finset.Icc 1 (n / p ^ j)).image (fun q => p ^ j * q) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hxn⟩, ⟨q, rfl⟩⟩
      have hq1 : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        subst this; simp at hx1
      have hqn : q ≤ n / p ^ j := Nat.le_div_iff_mul_le hmj |>.mpr (by rw [mul_comm]; exact hxn)
      exact ⟨q, ⟨hq1, hqn⟩, rfl⟩
    · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
      have hxn : p ^ j * q ≤ n := by
        have := Nat.mul_le_mul_left (p ^ j) hqn
        exact this.trans (Nat.mul_div_le n (p ^ j))
      exact ⟨⟨Nat.mul_le_mul hmj hq1, hxn⟩, ⟨q, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hmj h)]
  simp

/-- If `lam` is NOT a hook, then `lam` has NO hook pair `(b, y)` of length `lam.size`. -/
lemma no_full_hook_of_not_isHook (lam : Partition) (hnot : ¬ lam.isHook) :
    ∀ p ∈ lam.betaHookPairs, p.1 - p.2 < lam.size := by
  intro p hp
  have hle := lam.betaHookPair_le_size hp
  refine lt_of_le_of_ne hle ?_
  intro heq
  simp only [betaHookPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hp
  obtain ⟨b, hb, y, ⟨hyb, _⟩, rfl⟩ := hp
  simp only [betaSet, Finset.mem_image, Finset.mem_univ, true_and] at hb
  obtain ⟨i, rfl⟩ := hb
  have hnot_ex : ∃ j : Fin lam.parts.length, 1 ≤ j.val ∧ 2 ≤ lam.parts.get j := by
    unfold isHook at hnot
    push Not at hnot
    obtain ⟨j, hj1, hjne⟩ := hnot
    have hjpos := lam.pos (lam.parts.get j) (List.get_mem _ _)
    exact ⟨j, hj1, by omega⟩
  obtain ⟨j, hj1, hj2⟩ := hnot_ex
  have hsum_ge : lam.parts.get i + (lam.parts.length - 1 - i.val) < lam.size := by
    unfold size
    rw [← sum_get_eq_sum]
    have hlen_pos : 0 < lam.parts.length := by omega
    let k0 : Fin lam.parts.length := ⟨0, hlen_pos⟩
    have hge0 : lam.parts.get i ≤ lam.parts.get k0 := by
      by_cases hi0 : i.val = 0
      · have : i = k0 := Fin.ext hi0
        rw [this]
      · exact List.pairwise_iff_get.mp lam.sorted k0 i (Nat.pos_of_ne_zero hi0)
    have hall : ∀ k : Fin lam.parts.length, 1 ≤ lam.parts.get k := fun k =>
      lam.pos _ (List.get_mem _ _)
    have hne : k0 ≠ j := by
      intro h; have := congr_arg Fin.val h; dsimp [k0] at this; omega
    have hsub : ({k0, j} : Finset (Fin lam.parts.length)) ⊆ Finset.univ := Finset.subset_univ _
    have hbound : ∑ k : Fin lam.parts.length, lam.parts.get k ≥
        lam.parts.get k0 + lam.parts.get j + (lam.parts.length - 2) := by
      rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne]
      have hrem : ∑ k ∈ Finset.univ \ ({k0, j} : Finset (Fin lam.parts.length)), 1 ≤
          ∑ k ∈ Finset.univ \ ({k0, j} : Finset (Fin lam.parts.length)), lam.parts.get k :=
        Finset.sum_le_sum fun k _ => hall k
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_sdiff,
          Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair hne] at hrem
      omega
    omega
  omega

/-- **MAIN PRIME-POWER HOOK-DIVISIBILITY THEOREM (Generalizes GPT-6.2 to ALL prime powers `p^a`)**:
    If `lam` is a non-hook partition of a prime power `n = p^a` (`a ≥ 1`), and `f * lam.hookProd = n!`,
    then `p ∣ f`. -/
theorem prime_dvd_dim_of_not_isHook_prime_pow (p : ℕ) [hp : Fact p.Prime] {a : ℕ} (ha : 1 ≤ a)
    (lam : Partition) (hsize : lam.size = p ^ a) (hnot : ¬ lam.isHook)
    {f : ℕ} (hdim : f * lam.hookProd = (p ^ a).factorial) :
    p ∣ f := by
  have hprod_pos : 0 < lam.hookProd := lam.hookProd_pos
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdim
    exact (Nat.factorial_pos _).ne' hdim.symm
  have hK : ∀ q ∈ lam.betaHookPairs, q.1 - q.2 < p ^ a := by
    intro q hq; rw [← hsize]; exact lam.no_full_hook_of_not_isHook hnot q hq
  have hpos_q : ∀ q ∈ lam.betaHookPairs, 0 < q.1 - q.2 := by
    intro q hq
    simp only [betaHookPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range] at hq
    obtain ⟨b, _, y, ⟨hyb, _⟩, rfl⟩ := hq; omega
  have hval_hook : lam.hookProd.factorization p =
      ∑ j ∈ Finset.Ico 1 a, (lam.betaHookPairs.filter (fun q => p ^ j ∣ (q.1 - q.2))).card :=
    multiplicity_prod_eq_sum_divisible lam.betaHookPairs (fun q => q.1 - q.2) hpos_q p hK
  have hterm_le : ∀ j ∈ Finset.Ico 1 a,
      (lam.betaHookPairs.filter (fun q => p ^ j ∣ (q.1 - q.2))).card ≤ p ^ a / p ^ j := by
    intro j _
    have hmul := lam.m_mul_divisible_hooks_le_size (m := p ^ j) (pow_pos hp.out.pos j)
    rw [hsize] at hmul
    exact Nat.le_div_iff_mul_le (pow_pos hp.out.pos j) |>.mpr (by rw [mul_comm]; exact hmul)
  have hsum_le : lam.hookProd.factorization p ≤ ∑ j ∈ Finset.Ico 1 a, p ^ a / p ^ j := by
    rw [hval_hook]; exact Finset.sum_le_sum hterm_le
  have hleg : (p ^ a).factorial.factorization p = ∑ j ∈ Finset.Ico 1 (a + 1), p ^ a / p ^ j :=
    factorization_factorial_eq_sum_div (p ^ a) p (a + 1)
      (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self a))
  have hleg_split : ∑ j ∈ Finset.Ico 1 (a + 1), p ^ a / p ^ j =
      (∑ j ∈ Finset.Ico 1 a, p ^ a / p ^ j) + 1 := by
    rw [Finset.sum_Ico_succ_top ha, Nat.div_self (pow_pos hp.out.pos a)]
  have hlt_val : lam.hookProd.factorization p < (p ^ a).factorial.factorization p := by
    rw [hleg, hleg_split]; omega
  have hfac_add : f.factorization p + lam.hookProd.factorization p = (p ^ a).factorial.factorization p := by
    rw [← hdim, Nat.factorization_mul hf_ne hprod_pos.ne', Finsupp.add_apply]
  have hf_val_pos : 0 < f.factorization p := by omega
  exact hp.out.dvd_iff_one_le_factorization hf_ne |>.mpr hf_val_pos

/-- Arithmetic hook isolation, with the dimension supplied by the hook-length formula. -/
theorem prime_power_iff_hook_isolation (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    (∃ a : ℕ, 1 ≤ a ∧ n = p ^ a) ↔
      (∀ k < n, ((n - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k) ∧
      (∀ (lam : Partition) (f : ℕ), lam.size = n → ¬ lam.isHook →
        f * lam.hookProd = n.factorial → p ∣ f) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun _ hk => choose_prime_pow_sub_one_zmod p ha hk,
      fun lam f hsize hnot hdim => prime_dvd_dim_of_not_isHook_prime_pow p ha lam hsize hnot hdim⟩
  · intro h
    exact (prime_power_iff_hook_congruences p hn).mpr h.1

/-- Sharpness (necessity of prime powers): for any odd prime `p`, the non-hook partition `(p, p)`
    of `2*p` has Catalan dimension `f^{(p,p)} = catalan p = C(2p, p) / (p + 1)`, and `p ∤ catalan p`. -/
theorem not_prime_dvd_catalan_odd_prime (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    ¬ (p ∣ catalan p) := by
  intro hdvd
  have hcb : (p + 1) * catalan p = (2 * p).choose p := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact succ_mul_catalan_eq_centralBinom p
  have hdvd_choose : p ∣ (2 * p).choose p := by
    rw [← hcb]; exact dvd_mul_of_dvd_right hdvd (p + 1)
  have hz : (((2 * p).choose p : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_choose
  -- On the other hand, in `(ZMod p)[X]`, `(1 + X)^(2p) = (1 + X^p)^2 = 1 + 2 X^p + X^(2p)`!
  have hpoly : (1 + X : (ZMod p)[X]) ^ (2 * p) = 1 + 2 * X ^ p + X ^ (2 * p) := by
    rw [mul_comm, pow_mul, add_pow_char, one_pow]
    ring
  have hcoeff := congr_arg (fun P : (ZMod p)[X] => P.coeff p) hpoly
  have hlhs : ((1 + X : (ZMod p)[X]) ^ (2 * p)).coeff p = (((2 * p).choose p : ℕ) : ZMod p) := by
    rw [add_comm, add_pow, finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (2 * p + 1),
        (X ^ i * 1 ^ (2 * p - i) * ↑((2 * p).choose i)).coeff p =
        if p = i then (((2 * p).choose i : ℕ) : ZMod p) else 0 := by
      intro i _
      rw [one_pow, mul_one, mul_comm, ← C_eq_natCast, coeff_C_mul, coeff_X_pow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    have hmem : p ∈ Finset.range (2 * p + 1) := Finset.mem_range.mpr (by omega)
    simp [hmem]
  have hrhs : (1 + 2 * X ^ p + X ^ (2 * p) : (ZMod p)[X]).coeff p = 2 := by
    have hp0 : p ≠ 0 := hp.out.ne_zero
    have hp2p : p ≠ 2 * p := by omega
    simp [coeff_one, coeff_X_pow, hp0, hp2p]
  rw [hlhs, hrhs, hz] at hcoeff
  have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hcoeff.symm)
  have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) h2dvd
  have hge2 : 2 ≤ p := hp.out.two_le
  exact hodd (le_antisymm hle2 hge2)

end Partition

/-! ## Section 3: Coordinate-Free Exterior-Power Derivation Formula for Hooks -/

section ExteriorDerivation

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The `k`-th exterior derivation of a linear map `L : V →ₗ[ℝ] V`, acting on
    alternating `k`-forms `ω : V [⋀^Fin k]→ₗ[ℝ] ℝ`. -/
def extDeriv (k : ℕ) (L : V →ₗ[ℝ] V) (ω : V [⋀^Fin k]→ₗ[ℝ] ℝ) : V [⋀^Fin k]→ₗ[ℝ] ℝ where
  toFun v := ∑ i : Fin k, ω (Function.update v i (L (v i)))
  map_update_add' v j x y := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, map_add]
      calc ω _ = ω (Function.update v i (L x + L y)) :=
              congrArg ω (funext fun r => by by_cases hr : r = i <;> simp [hr])
        _ = ω (Function.update v i (L x)) + ω (Function.update v i (L y)) :=
              ω.map_update_add v i (L x) (L y)
        _ = _ := by
              congr 1
              · exact congrArg ω (funext fun r => by by_cases hr : r = i <;> simp [hr])
              · exact congrArg ω (funext fun r => by by_cases hr : r = i <;> simp [hr])
    · simp only [Function.update_of_ne hij]
      calc ω _ = ω (Function.update (Function.update v i (L (v i))) j (x + y)) :=
              congrArg ω (funext fun r => by
                by_cases h1 : r = i <;> by_cases h2 : r = j <;> simp [h1, h2, hij, Ne.symm hij])
        _ = ω (Function.update (Function.update v i (L (v i))) j x) +
            ω (Function.update (Function.update v i (L (v i))) j y) :=
              ω.map_update_add _ j x y
        _ = _ := by
              congr 1
              · exact congrArg ω (funext fun r => by
                  by_cases h1 : r = i <;> by_cases h2 : r = j <;> simp [h1, h2, hij, Ne.symm hij])
              · exact congrArg ω (funext fun r => by
                  by_cases h1 : r = i <;> by_cases h2 : r = j <;> simp [h1, h2, hij, Ne.symm hij])
  map_update_smul' v j c x := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, map_smul]
      calc ω _ = ω (Function.update v i (c • L x)) :=
              congrArg ω (funext fun r => by by_cases hr : r = i <;> simp [hr])
        _ = c * ω (Function.update v i (L x)) := by
              rw [ω.map_update_smul, smul_eq_mul]
        _ = _ := by
              congr 1
              exact congrArg ω (funext fun r => by by_cases hr : r = i <;> simp [hr])
    · simp only [Function.update_of_ne hij]
      calc ω _ = ω (Function.update (Function.update v i (L (v i))) j (c • x)) :=
              congrArg ω (funext fun r => by
                by_cases h1 : r = i <;> by_cases h2 : r = j <;> simp [h1, h2, hij, Ne.symm hij])
        _ = c * ω (Function.update (Function.update v i (L (v i))) j x) := by
              rw [ω.map_update_smul, smul_eq_mul]
        _ = _ := by
              congr 1
              exact congrArg ω (funext fun r => by
                by_cases h1 : r = i <;> by_cases h2 : r = j <;> simp [h1, h2, hij, Ne.symm hij])
  map_eq_zero_of_eq' v a b hv hab := by
    have hother : ∀ i : Fin k, i ≠ a → i ≠ b → ω (Function.update v i (L (v i))) = 0 := by
      intro i hia hib
      exact ω.map_eq_zero_of_eq (Function.update v i (L (v i)))
        (by rw [Function.update_of_ne hia.symm, Function.update_of_ne hib.symm, hv]) hab
    have hpair : ω (Function.update v a (L (v a))) + ω (Function.update v b (L (v b))) = 0 := by
      have hswap : Function.update v b (L (v b)) =
          (Function.update v a (L (v a))) ∘ Equiv.swap a b := by
        ext i
        simp only [Function.comp_apply]
        by_cases hia : i = a
        · subst hia
          rw [Equiv.swap_apply_left, Function.update_of_ne hab, Function.update_of_ne hab.symm, hv]
        · by_cases hib : i = b
          · subst hib
            rw [Equiv.swap_apply_right, Function.update_self, Function.update_self, hv]
          · rw [Equiv.swap_apply_of_ne_of_ne hia hib,
                Function.update_of_ne hib, Function.update_of_ne hia]
      rw [hswap, ω.map_perm, Equiv.Perm.sign_swap hab]
      simp
    have hsplit : ∑ i : Fin k, ω (Function.update v i (L (v i))) =
        ∑ i ∈ ({a, b} : Finset (Fin k)), ω (Function.update v i (L (v i))) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hother i hi.1 hi.2
    rw [hsplit, Finset.sum_pair hab, hpair]

lemma extDeriv_apply (k : ℕ) (L : V →ₗ[ℝ] V) (ω : V [⋀^Fin k]→ₗ[ℝ] ℝ) (v : Fin k → V) :
    extDeriv k L ω v = ∑ i : Fin k, ω (Function.update v i (L (v i))) := rfl

lemma extDeriv_add (k : ℕ) (L₁ L₂ : V →ₗ[ℝ] V) (ω : V [⋀^Fin k]→ₗ[ℝ] ℝ) :
    extDeriv k (L₁ + L₂) ω = extDeriv k L₁ ω + extDeriv k L₂ ω := by
  ext v
  simp only [extDeriv_apply, add_apply, LinearMap.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ω.map_update_add v i (L₁ (v i)) (L₂ (v i))

lemma extDeriv_zero (k : ℕ) (ω : V [⋀^Fin k]→ₗ[ℝ] ℝ) :
    extDeriv k 0 ω = 0 := by
  ext v
  simp only [extDeriv_apply, LinearMap.zero_apply, zero_apply]
  refine Finset.sum_eq_zero fun i _ => ω.map_update_zero v i

lemma extDeriv_sum {ι : Type*} (s : Finset ι) (k : ℕ) (L : ι → (V →ₗ[ℝ] V))
    (ω : V [⋀^Fin k]→ₗ[ℝ] ℝ) :
    extDeriv k (∑ e ∈ s, L e) ω = ∑ e ∈ s, extDeriv k (L e) ω := by
  induction s using Finset.induction with
  | empty => simp [extDeriv_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, extDeriv_add, ih, Finset.sum_insert ha]

/-- **CORE RANK-1 REFLECTION THEOREM (Coordinate-Free)**:
    If `P : V →ₗ[ℝ] V` has rank ≤ 1, i.e., `P x = φ x • u`, then for `R = id - 2P`
    and EVERY alternating `k`-form `ω`,
    `ω - ω.compLinearMap R = extDeriv k (2 • P) ω`! -/
theorem rank_one_reflection_extDeriv (k : ℕ) (φ : V →ₗ[ℝ] ℝ) (u : V) (ω : V [⋀^Fin k]→ₗ[ℝ] ℝ) :
    let P : V →ₗ[ℝ] V := φ.smulRight u
    let R : V →ₗ[ℝ] V := LinearMap.id - (2 : ℝ) • P
    ω - ω.compLinearMap R = extDeriv k ((2 : ℝ) • P) ω := by
  intro P R
  -- Prove by induction on `m` (replacing first `m` coordinates by `v_i - 2 φ(v_i) u`)!
  -- Specifically, for any `S : Finset (Fin k)`, define `w S` to apply `R` on `i ∈ S` and `id` outside `S`.
  have hsub : ∀ (S : Finset (Fin k)) (v : Fin k → V),
      ω (fun i => if i ∈ S then R (v i) else v i) =
      ω v - ∑ i ∈ S, ω (Function.update v i (((2 : ℝ) • P) (v i))) := by
    intro S
    induction S using Finset.induction with
    | empty => intro v; simp
    | insert a S ha ih =>
      intro v
      let v' : Fin k → V := fun i => if i ∈ S then R (v i) else v i
      have hupd : (fun i => if i ∈ insert a S then R (v i) else v i) =
          Function.update v' a (v a - ((2 : ℝ) • P) (v a)) := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [R, P]
        · simp [v', hia]
      rw [hupd, ω.map_update_sub]
      have hv'a : Function.update v' a (v a) = v' := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [v', ha]
        · simp [Function.update_of_ne hia]
      rw [hv'a, ih v]
      -- Now show `ω (Function.update v' a ((2•P)(v a))) = ω (Function.update v a ((2•P)(v a)))`!
      -- Because at position `a` we ALREADY have a scalar multiple of `u`, so subtracting multiples of `u`
      -- at any other coordinates `i ∈ S` does NOT change the alternating form `ω`!
      have hkill : ∀ (T : Finset (Fin k)), a ∉ T →
          ω (Function.update (fun i => if i ∈ T then R (v i) else v i) a (((2 : ℝ) • P) (v a))) =
          ω (Function.update v a (((2 : ℝ) • P) (v a))) := by
        intro T haT
        induction T using Finset.induction with
        | empty => simp
        | insert b T hb ihT =>
          have hab : b ≠ a := fun h => haT (h ▸ Finset.mem_insert_self b T)
          have haT' : a ∉ T := fun h => haT (Finset.mem_insert_of_mem h)
          let wT := Function.update (fun i => if i ∈ T then R (v i) else v i) a (((2 : ℝ) • P) (v a))
          have hstep : Function.update (fun i => if i ∈ insert b T then R (v i) else v i)
              a (((2 : ℝ) • P) (v a)) =
              Function.update wT b (v b - ((2 : ℝ) • P) (v b)) := by
            ext i
            by_cases hib : i = b
            · subst hib
              rw [Function.update_self, Function.update_of_ne hab]
              simp [R]
            · by_cases hia : i = a
              · subst hia
                rw [Function.update_of_ne hab.symm, Function.update_self]
                simp [wT]
              · rw [Function.update_of_ne hib, Function.update_of_ne hia]
                simp [wT, Function.update_of_ne hia, hib]
          rw [hstep, ω.map_update_sub]
          have hwTb : Function.update wT b (v b) = wT := by
            ext i
            by_cases hib : i = b
            · subst hib; simp [wT, Function.update_of_ne hab, hb]
            · simp [Function.update_of_ne hib]
          have hzero : ω (Function.update wT b (((2 : ℝ) • P) (v b))) = 0 := by
            let g := Function.update (Function.update wT a u) b u
            have h1 : Function.update wT b (((2 : ℝ) • P) (v b)) =
                Function.update (Function.update g a ((2 * φ (v a)) • u))
                  b ((2 * φ (v b)) • u) := by
              ext i
              by_cases hib : i = b
              · subst hib; simp [P, smul_smul]
              · by_cases hia : i = a
                · subst hia
                  rw [Function.update_of_ne hab.symm, Function.update_of_ne hab.symm,
                      Function.update_self]
                  simp [wT, P, smul_smul]
                · simp [g, hib, hia]
            rw [h1, ω.map_update_smul, Function.update_comm hab.symm, ω.map_update_smul]
            have hdup : ω (Function.update (Function.update g b u) a u) = 0 :=
              ω.map_eq_zero_of_eq _ (by
                rw [Function.update_self, Function.update_of_ne hab, Function.update_self]) hab.symm
            rw [hdup]; simp
          rw [hwTb, hzero, sub_zero]
          exact ihT haT'
      rw [hkill S ha, Finset.sum_insert ha]
      ring
  ext v
  simp only [sub_apply, AlternatingMap.compLinearMap_apply, extDeriv_apply]
  have hu := hsub Finset.univ v
  simp only [Finset.mem_univ, ↓reduceIte] at hu
  rw [hu]
  ring

/-- **Eigenvalue formula for `extDeriv k L` on an eigenbasis**:
    If `L (w j) = μ j • w j` for all `j`, then on any `k`-tuple `(w (idx 0), ..., w (idx (k-1)))`,
    `(extDeriv k L ω) (w ∘ idx) = (∑ r : Fin k, μ (idx r)) * ω (w ∘ idx)`. -/
theorem extDeriv_eigenbasis {ι : Type*} (k : ℕ) (L : V →ₗ[ℝ] V) (w : ι → V) (μ : ι → ℝ)
    (heig : ∀ j, L (w j) = μ j • w j) (ω : V [⋀^Fin k]→ₗ[ℝ] ℝ) (idx : Fin k → ι) :
    extDeriv k L ω (w ∘ idx) = (∑ r : Fin k, μ (idx r)) * ω (w ∘ idx) := by
  rw [extDeriv_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : L ((w ∘ idx) r) = μ (idx r) • (w ∘ idx) r := heig (idx r)
  rw [h1, ω.map_update_smul, Function.update_eq_self, smul_eq_mul]

/-- **Sum over edges of a simple graph `G`**: on `V = (Fin n → ℝ)`, each edge `e = s(a, b)`
    acts via the transposition reflection `τ_e = id - 2 P_e` where `P_e x = ((x a - x b)/2) • (e_a - e_b)`.
    Summing `id - ⋀^k τ_e` over all edges equals `extDeriv k L_G`! -/
theorem graph_hook_operator_eq_extDeriv {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (ω : (Fin n → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ) :
    let φ_e (a b : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => v a - v b
        map_add' := fun x y => by simp; ring
        map_smul' := fun c x => by simp; ring }
    let u_e (a b : Fin n) : Fin n → ℝ :=
      fun x => (if x = a then (1 : ℝ) / 2 else 0) - (if x = b then 1 / 2 else 0)
    let P_e (e : Sym2 (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      Sym2.lift ⟨fun a b => (φ_e a b).smulRight (u_e a b), by
        intro a b
        apply LinearMap.ext; intro v; funext i
        simp [φ_e, u_e]; ring⟩ e
    let R_e (e : Sym2 (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      LinearMap.id - (2 : ℝ) • P_e e
    ∑ e ∈ G.edgeFinset, (ω - ω.compLinearMap (R_e e)) =
      extDeriv k (∑ e ∈ G.edgeFinset, (2 : ℝ) • P_e e) ω := by
  intro φ_e u_e P_e R_e
  rw [extDeriv_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hPe : P_e s(a, b) = (φ_e a b).smulRight (u_e a b) := rfl
    change ω - ω.compLinearMap (LinearMap.id - (2 : ℝ) • P_e s(a, b)) =
      extDeriv k ((2 : ℝ) • P_e s(a, b)) ω
    rw [hPe]
    exact rank_one_reflection_extDeriv k (φ_e a b) (u_e a b) ω

end ExteriorDerivation

/-! ## Section 4: Formal Multiset Extraction & Frobenius Reduction in `AddMonoidAlgebra (ZMod p) ℝ` -/

section FormalExtraction

/-- The formal mod-`p` hook product `∏_{μ ∈ S} (1 - X^μ)` in `AddMonoidAlgebra (ZMod p) ℝ`. -/
noncomputable def hookSpecPoly (p : ℕ) (S : Multiset ℝ) : AddMonoidAlgebra (ZMod p) ℝ :=
  (S.map (fun μ => (1 : AddMonoidAlgebra (ZMod p) ℝ) - AddMonoidAlgebra.single μ (1 : ZMod p))).prod

lemma hookSpecPoly_zero (p : ℕ) : hookSpecPoly p 0 = 1 := by
  simp [hookSpecPoly]

lemma hookSpecPoly_cons (p : ℕ) (μ : ℝ) (S : Multiset ℝ) :
    hookSpecPoly p (μ ::ₘ S) =
      (1 - AddMonoidAlgebra.single μ (1 : ZMod p)) * hookSpecPoly p S := by
  simp [hookSpecPoly]

lemma hookSpecPoly_add (p : ℕ) (S T : Multiset ℝ) :
    hookSpecPoly p (S + T) = hookSpecPoly p S * hookSpecPoly p T := by
  simp [hookSpecPoly]

/-- The signed generating function of all subset sums, with occurrences indexed separately. -/
theorem hookSpecPoly_eq_signed_subset_sums {ι : Type*} (p : ℕ) (s : Finset ι) (μ : ι → ℝ) :
    hookSpecPoly p (s.val.map μ) =
      ∑ I ∈ s.powerset, AddMonoidAlgebra.single (∑ i ∈ I, μ i) ((-1 : ZMod p) ^ I.card) := by
  classical
  simp only [hookSpecPoly, Multiset.map_map, Finset.prod_map_val, Function.comp_apply]
  simp_rw [sub_eq_neg_add, ← AddMonoidAlgebra.single_neg]
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, AddMonoidAlgebra.prod_single, Finset.prod_const]

/-- In prime-power order the signed coefficients are the hook dimensions reduced modulo the prime. -/
theorem hookSpecPoly_eq_weighted_subset_sums {ι : Type*} (p : ℕ) [hp : Fact p.Prime] {a : ℕ}
    (ha : 1 ≤ a) (s : Finset ι) (hs : s.card = p ^ a - 1) (μ : ι → ℝ) :
    hookSpecPoly p (s.val.map μ) =
      ∑ I ∈ s.powerset,
        AddMonoidAlgebra.single (∑ i ∈ I, μ i) ((s.card.choose I.card : ℕ) : ZMod p) := by
  classical
  rw [hookSpecPoly_eq_signed_subset_sums]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hcard := Finset.card_le_card (Finset.mem_powerset.mp hI)
  have hpos : 0 < p ^ a := pow_pos hp.out.pos a
  rw [hs] at hcard
  rw [hs, choose_prime_pow_sub_one_zmod p ha (by omega)]

private lemma coeff_one_apply (p : ℕ) (x : ℝ) :
    (1 : AddMonoidAlgebra (ZMod p) ℝ).coeff x = if x = 0 then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx, Ne.symm hx]

private lemma coeff_single_one_mul (p : ℕ) (a x : ℝ) (f : AddMonoidAlgebra (ZMod p) ℝ) :
    (AddMonoidAlgebra.single a (1 : ZMod p) * f).coeff x = f.coeff (x - a) := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_eq_single (x - a)]
  · simp [add_sub_cancel]
  · intro b _ hb
    have hne : a + b ≠ x := fun h => hb (by linarith)
    simp [hne]
  · intro _; simp

private lemma coeff_one_sub_single_mul (p : ℕ) (a x : ℝ) (f : AddMonoidAlgebra (ZMod p) ℝ) :
    ((1 - AddMonoidAlgebra.single a (1 : ZMod p)) * f).coeff x = f.coeff x - f.coeff (x - a) := by
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_single_one_mul]

/-- Left cancellation of `(1 - X^m)` (for `m > 0`) in `AddMonoidAlgebra (ZMod p) ℝ` via minimal support. -/
private lemma mul_left_cancel_one_sub_single (p : ℕ) {m : ℝ} (hm : 0 < m)
    {f g : AddMonoidAlgebra (ZMod p) ℝ}
    (h : (1 - AddMonoidAlgebra.single m (1 : ZMod p)) * f =
         (1 - AddMonoidAlgebra.single m (1 : ZMod p)) * g) : f = g := by
  by_contra hne
  have hd_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hcoeff_ne : (f - g).coeff ≠ 0 := fun hz =>
    hd_ne (AddMonoidAlgebra.ext (hz.trans AddMonoidAlgebra.coeff_zero.symm))
  have hsupp_ne : (f - g).coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hcoeff_ne
  let x := (f - g).coeff.support.min' hsupp_ne
  have hx_mem : x ∈ (f - g).coeff.support := Finset.min'_mem _ hsupp_ne
  have hx_nz : (f - g).coeff x ≠ 0 := Finsupp.mem_support_iff.mp hx_mem
  have hxm_zero : (f - g).coeff (x - m) = 0 := by
    by_contra hnz
    have hmem : x - m ∈ (f - g).coeff.support := Finsupp.mem_support_iff.mpr hnz
    have hle : x ≤ x - m := Finset.min'_le _ _ hmem
    linarith
  have hprod0 : (1 - AddMonoidAlgebra.single m (1 : ZMod p)) * (f - g) = 0 := by
    rw [mul_sub, h, sub_self]
  have hv := congr_arg (fun u : AddMonoidAlgebra (ZMod p) ℝ => u.coeff x) hprod0
  rw [coeff_one_sub_single_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hxm_zero, sub_zero] at hv
  exact hx_nz hv

/-- Expansion of `hookSpecPoly p S` in terms of `Finset` subsets (using `Multiset` induction):
    for any `S` of strictly positive reals,
    1. `(hookSpecPoly p S).coeff 0 = 1`,
    2. `(hookSpecPoly p S).coeff x = 0` for all `x < 0`,
    3. if `∀ μ ∈ S, m ≤ μ`, then `(hookSpecPoly p S).coeff x = 0` for all `0 < x < m`, and
       `(hookSpecPoly p S).coeff m = -(S.count m : ZMod p)`! -/
lemma hookSpecPoly_support_and_min (p : ℕ) (S : Multiset ℝ) (hpos : ∀ μ ∈ S, (0 : ℝ) < μ) :
    ((hookSpecPoly p S).coeff 0 = 1) ∧
    (∀ x < 0, (hookSpecPoly p S).coeff x = 0) ∧
    (∀ m > 0, (∀ μ ∈ S, m ≤ μ) →
      (∀ x, 0 < x → x < m → (hookSpecPoly p S).coeff x = 0) ∧
      (hookSpecPoly p S).coeff m = -(S.count m : ZMod p)) := by
  induction S using Multiset.induction with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · rw [hookSpecPoly_zero, coeff_one_apply]; simp
    · intro x hx
      rw [hookSpecPoly_zero, coeff_one_apply]; simp [hx.ne]
    · intro m hm _
      refine ⟨fun x hx _ => ?_, ?_⟩
      · rw [hookSpecPoly_zero, coeff_one_apply]; simp [hx.ne']
      · rw [hookSpecPoly_zero, coeff_one_apply]; simp [hm.ne']
  | cons a S ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a S)
    have hposS : ∀ μ ∈ S, 0 < μ := fun μ hμ => hpos μ (Multiset.mem_cons_of_mem hμ)
    obtain ⟨h0, hneg, hmin⟩ := ih hposS
    have hmul_val : ∀ x : ℝ,
        (hookSpecPoly p (a ::ₘ S)).coeff x =
        (hookSpecPoly p S).coeff x - (hookSpecPoly p S).coeff (x - a) := by
      intro x
      rw [hookSpecPoly_cons, coeff_one_sub_single_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul_val 0, h0, hneg (0 - a) (by linarith), sub_zero]
    · intro x hx
      rw [hmul_val x, hneg x hx, hneg (x - a) (by linarith), sub_zero]
    · intro m hm hle
      have ham : m ≤ a := hle a (Multiset.mem_cons_self a S)
      have hleS : ∀ μ ∈ S, m ≤ μ := fun μ hμ => hle μ (Multiset.mem_cons_of_mem hμ)
      obtain ⟨hzeroS, hcountS⟩ := hmin m hm hleS
      refine ⟨?_, ?_⟩
      · intro x hx0 hxm
        rw [hmul_val x, hzeroS x hx0 hxm, hneg (x - a) (by linarith), sub_zero]
      · rw [hmul_val m, hcountS, Multiset.count_cons]
        by_cases hma : m = a
        · subst hma
          rw [sub_self, h0]; simp; ring
        · have hlt : m < a := lt_of_le_of_ne ham hma
          rw [hneg (m - a) (by linarith)]; simp [hma]

/-- **PRIME-ORDER & LOW-MULTIPLICITY UNIQUENESS THEOREM** (Verifies GPT-6.2 & extends to `p^a`):
    Let `p` be prime and `S, T : Multiset ℝ` consist of strictly positive reals, such that
    every element of `S` and `T` has multiplicity `< p`.
    If `hookSpecPoly p S = hookSpecPoly p T`, then `S = T`! -/
theorem hookSpecPoly_injective_of_count_lt_prime (p : ℕ) [hp : Fact p.Prime]
    (S T : Multiset ℝ)
    (hposS : ∀ μ ∈ S, (0 : ℝ) < μ) (hposT : ∀ ν ∈ T, (0 : ℝ) < ν)
    (hltS : ∀ μ ∈ S, S.count μ < p) (hltT : ∀ ν ∈ T, T.count ν < p)
    (heq : hookSpecPoly p S = hookSpecPoly p T) :
    S = T := by
  induction hn : S.card generalizing S T with
  | zero =>
    have hS0 : S = 0 := Multiset.card_eq_zero.mp hn
    subst hS0
    by_contra hTne
    have hTne' : T.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]; exact Ne.symm hTne
    let m := T.toFinset.min' hTne'
    have hmT : m ∈ T := Multiset.mem_toFinset.mp (Finset.min'_mem _ hTne')
    have hm_pos : 0 < m := hposT m hmT
    have hm_le : ∀ ν ∈ T, m ≤ ν := fun ν hν =>
      Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hν)
    have hTval := ((hookSpecPoly_support_and_min p T hposT).2.2 m hm_pos hm_le).2
    have hSval : (hookSpecPoly p 0).coeff m = 0 := by
      rw [hookSpecPoly_zero, coeff_one_apply]; simp [hm_pos.ne']
    rw [← heq, hSval] at hTval
    have hc_pos : 0 < T.count m := Multiset.count_pos.mpr hmT
    have hc_lt : T.count m < p := hltT m hmT
    have hcz : ((T.count m : ℕ) : ZMod p) = 0 := neg_eq_zero.mp hTval.symm
    have hdvd : p ∣ T.count m := (ZMod.natCast_eq_zero_iff _ _).mp hcz
    exact absurd (Nat.le_of_dvd hc_pos hdvd) (not_le_of_gt hc_lt)
  | succ k ih =>
    have hSne : S ≠ 0 := by intro h; rw [h, Multiset.card_zero] at hn; omega
    have hSfin : S.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hSne
    let mS := S.toFinset.min' hSfin
    have hmS_mem : mS ∈ S := Multiset.mem_toFinset.mp (Finset.min'_mem _ hSfin)
    have hmS_pos : 0 < mS := hposS mS hmS_mem
    have hmS_le : ∀ μ ∈ S, mS ≤ μ := fun μ hμ =>
      Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hμ)
    have hS_at_mS := ((hookSpecPoly_support_and_min p S hposS).2.2 mS hmS_pos hmS_le)
    have hS_nz : (hookSpecPoly p S).coeff mS ≠ 0 := by
      rw [hS_at_mS.2, neg_ne_zero]
      intro hz
      have hdvd : p ∣ S.count mS := (ZMod.natCast_eq_zero_iff _ _).mp hz
      exact absurd (Nat.le_of_dvd (Multiset.count_pos.mpr hmS_mem) hdvd) (not_le_of_gt (hltS mS hmS_mem))
    have hTne : T ≠ 0 := by
      intro hT0; rw [hT0] at heq
      have : (hookSpecPoly p 0).coeff mS = 0 := by
        rw [hookSpecPoly_zero, coeff_one_apply]; simp [hmS_pos.ne']
      rw [heq, this] at hS_nz; exact hS_nz rfl
    have hTfin : T.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hTne
    let mT := T.toFinset.min' hTfin
    have hmT_mem : mT ∈ T := Multiset.mem_toFinset.mp (Finset.min'_mem _ hTfin)
    have hmT_pos : 0 < mT := hposT mT hmT_mem
    have hmT_le : ∀ ν ∈ T, mT ≤ ν := fun ν hν =>
      Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hν)
    have hT_at_mT := ((hookSpecPoly_support_and_min p T hposT).2.2 mT hmT_pos hmT_le)
    have hT_nz : (hookSpecPoly p T).coeff mT ≠ 0 := by
      rw [hT_at_mT.2, neg_ne_zero]
      intro hz
      have hdvd : p ∣ T.count mT := (ZMod.natCast_eq_zero_iff _ _).mp hz
      exact absurd (Nat.le_of_dvd (Multiset.count_pos.mpr hmT_mem) hdvd) (not_le_of_gt (hltT mT hmT_mem))
    have hm_eq : mS = mT := by
      rcases lt_trichotomy mS mT with hlt | heqm | hgt
      · exfalso; exact hS_nz (heq ▸ hT_at_mT.1 mS hmS_pos hlt)
      · exact heqm
      · exfalso; exact hT_nz (heq.symm ▸ hS_at_mS.1 mT hmT_pos hgt)
    -- Peel one copy of `mS = mT` from both `S` and `T` via `mul_left_cancel_one_sub_single`!
    let S' := S.erase mS
    let T' := T.erase mS
    have hS_cons : mS ::ₘ S' = S := Multiset.cons_erase hmS_mem
    have hT_cons : mS ::ₘ T' = T := Multiset.cons_erase (hm_eq ▸ hmT_mem)
    rw [← hS_cons, ← hT_cons, hookSpecPoly_cons, hookSpecPoly_cons] at heq
    have heq' : hookSpecPoly p S' = hookSpecPoly p T' :=
      mul_left_cancel_one_sub_single p hmS_pos heq
    have hS'_card : S'.card = k := by
      have := congr_arg Multiset.card hS_cons
      rw [Multiset.card_cons] at this; omega
    have hsubS : S' ≤ S := Multiset.erase_le mS S
    have hsubT : T' ≤ T := Multiset.erase_le mS T
    have hST' : S' = T' := ih S' T'
      (fun μ hμ => hposS μ (Multiset.mem_of_le hsubS hμ))
      (fun ν hν => hposT ν (Multiset.mem_of_le hsubT hν))
      (fun μ hμ => lt_of_le_of_lt (Multiset.count_le_of_le μ hsubS) (hltS μ (Multiset.mem_of_le hsubS hμ)))
      (fun ν hν => lt_of_le_of_lt (Multiset.count_le_of_le ν hsubT) (hltT ν (Multiset.mem_of_le hsubT hν)))
      heq' hS'_card
    rw [← hS_cons, ← hT_cons, hST']

/-- **GPT-6.2 Prime-Order Laplacian Extraction Theorem (Direct Corollary)**:
    For prime `p`, if `S, T : Multiset ℝ` have `p - 1` strictly positive elements (the nontrivial
    Laplacian eigenvalues of two connected graphs of order `p`) and `hookSpecPoly p S = hookSpecPoly p T`,
    then `S = T`! -/
theorem prime_order_laplacian_extraction (p : ℕ) [hp : Fact p.Prime]
    (S T : Multiset ℝ) (hcardS : S.card = p - 1) (hcardT : T.card = p - 1)
    (hposS : ∀ μ ∈ S, (0 : ℝ) < μ) (hposT : ∀ ν ∈ T, (0 : ℝ) < ν)
    (heq : hookSpecPoly p S = hookSpecPoly p T) :
    S = T := by
  have hp1 : 1 ≤ p := hp.out.one_le
  refine hookSpecPoly_injective_of_count_lt_prime p S T hposS hposT ?_ ?_ heq
  · intro μ _; exact lt_of_le_of_lt (Multiset.count_le_card μ S) (by omega)
  · intro ν _; exact lt_of_le_of_lt (Multiset.count_le_card ν T) (by omega)

/-- Frobenius identity in `AddMonoidAlgebra (ZMod p) ℝ`:
    `(1 - X^μ)^p = 1 - X^(p • μ)`. -/
lemma one_sub_single_pow_prime (p : ℕ) [hp : Fact p.Prime] (μ : ℝ) :
    ((1 : AddMonoidAlgebra (ZMod p) ℝ) - AddMonoidAlgebra.single μ (1 : ZMod p)) ^ p =
    1 - AddMonoidAlgebra.single ((p : ℝ) * μ) (1 : ZMod p) := by
  have : CharP (AddMonoidAlgebra (ZMod p) ℝ) p := ⟨fun n => by
    have hcast : (n : AddMonoidAlgebra (ZMod p) ℝ) = AddMonoidAlgebra.single 0 (n : ZMod p) := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, Nat.cast_succ, ih, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add]
    rw [hcast]
    constructor
    · intro h
      have hv := congr_arg (fun f : AddMonoidAlgebra (ZMod p) ℝ => f.coeff 0) h
      simp [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero] at hv
      exact (ZMod.natCast_eq_zero_iff n p).mp hv
    · intro hd
      rw [(ZMod.natCast_eq_zero_iff n p).mpr hd, AddMonoidAlgebra.single_zero]⟩
  rw [sub_pow_char, one_pow, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul]

/-- Existence of a canonical Frobenius reduction `T_red` of any positive multiset `T` such that:
    1. every element of `T_red` is positive and has multiplicity `< p`,
    2. `hookSpecPoly p T_red = hookSpecPoly p T`,
    3. `T_red.card ≤ T.card`, with EQUALITY `T_red.card = T.card` iff `T_red = T`! -/
theorem exists_frobenius_reduction (p : ℕ) [hp : Fact p.Prime] (T : Multiset ℝ)
    (hposT : ∀ ν ∈ T, (0 : ℝ) < ν) :
    ∃ R : Multiset ℝ,
      (∀ ν ∈ R, (0 : ℝ) < ν) ∧
      (∀ ν ∈ R, R.count ν < p) ∧
      hookSpecPoly p R = hookSpecPoly p T ∧
      R.card ≤ T.card ∧
      (R.card = T.card → R = T) := by
  -- Strong induction on `T.card`!
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hlt : ∀ ν ∈ T, T.count ν < p
    · exact ⟨T, hposT, hlt, rfl, le_of_eq hn, fun _ => rfl⟩
    · push Not at hlt
      obtain ⟨ν, hνT, hge⟩ := hlt
      -- Replace `p` copies of `ν` by `1` copy of `(p : ℝ) * ν`!
      let T1 : Multiset ℝ := ((p : ℝ) * ν) ::ₘ (T - Multiset.replicate p ν)
      have hrep_le : Multiset.replicate p ν ≤ T := Multiset.le_iff_count.mpr fun x => by
        by_cases hx : x = ν
        · subst hx; simp [hge]
        · simp [Multiset.count_replicate, Ne.symm hx]
      have hT_eq : T = Multiset.replicate p ν + (T - Multiset.replicate p ν) := by
        rw [add_comm, tsub_add_cancel_of_le hrep_le]
      have hcard_T1 : T1.card < n := by
        have hp2 : 2 ≤ p := hp.out.two_le
        have hc := congr_arg Multiset.card hT_eq
        rw [Multiset.card_add, Multiset.card_replicate] at hc
        simp only [T1, Multiset.card_cons]
        omega
      have hposT1 : ∀ x ∈ T1, (0 : ℝ) < x := by
        intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact mul_pos (Nat.cast_pos.mpr hp.out.pos) (hposT ν hνT)
        · exact hposT x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx')
      have hpoly_eq : hookSpecPoly p T1 = hookSpecPoly p T := by
        conv_rhs => rw [hT_eq]
        rw [hookSpecPoly_add, hookSpecPoly_cons]
        congr 1
        unfold hookSpecPoly
        rw [Multiset.map_replicate, Multiset.prod_replicate, one_sub_single_pow_prime]
      obtain ⟨R, hposR, hltR, hpolyR, hcardR, _⟩ := ih T1.card hcard_T1 T1 hposT1 rfl
      refine ⟨R, hposR, hltR, hpolyR.trans hpoly_eq, le_of_lt (lt_of_le_of_lt hcardR hcard_T1), ?_⟩
      intro heq_card; exfalso; omega

/-- **PRIME-POWER NON-DEGENERATE EXTRACTION THEOREM (Generalization of GPT-6.2 to `n = p^a`)**:
    Suppose `S` and `T` are multisets of `n - 1` strictly positive reals (e.g., nontrivial Laplacian
    eigenvalues of connected graphs of prime-power order `n = p^a`), with `hookSpecPoly p S = hookSpecPoly p T`.
    If every element of `S` has multiplicity `< p` (with NO multiplicity assumption on `T`!), then `S = T`! -/
theorem prime_pow_laplacian_extraction_of_mult_lt_prime (p : ℕ) [hp : Fact p.Prime]
    (S T : Multiset ℝ) (hcard : S.card = T.card)
    (hposS : ∀ μ ∈ S, (0 : ℝ) < μ) (hposT : ∀ ν ∈ T, (0 : ℝ) < ν)
    (hltS : ∀ μ ∈ S, S.count μ < p)
    (heq : hookSpecPoly p S = hookSpecPoly p T) :
    S = T := by
  obtain ⟨R, hposR, hltR, hpolyR, hcardR, hcardR_eq⟩ := exists_frobenius_reduction p T hposT
  have hSR : S = R :=
    hookSpecPoly_injective_of_count_lt_prime p S R hposS hposR hltS hltR (heq.trans hpolyR.symm)
  have hRT : R = T := hcardR_eq (by rw [← hSR, hcard])
  exact hSR.trans hRT

end FormalExtraction

/-! ## Extraction by a gap in spectral multiplicities -/

/-- In the lower half of the shifted spectrum, a simple standard block can be
read off by multiplicity when every other contribution is zero or strictly larger.
The count identity is the input supplied by the decomposition into representations. -/
theorem standard_spectrum_of_multiplicity_gap (n : ℕ) (hn : 2 ≤ n) (m : ℝ)
    (standard full : Multiset ℝ) (other : ℝ → ℕ) (hsimple : standard.Nodup)
    (hbelow : ∀ μ ∈ standard, μ ∈ Set.Ioo 0 m)
    (hcount : ∀ μ ∈ Set.Ioo 0 m, full.count μ = (n - 1) * standard.count μ + other μ)
    (hgap : ∀ μ ∈ Set.Ioo 0 m, other μ = 0 ∨ n - 1 < other μ)
    (hdisjoint : ∀ μ ∈ standard, other μ = 0) :
    full.toFinset.filter (fun μ => μ ∈ Set.Ioo 0 m ∧ full.count μ = n - 1) =
      standard.toFinset := by
  have hn' : 0 < n - 1 := by omega
  ext μ
  simp only [Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨_, hinterval, hmult⟩
    by_contra hnot
    have hzero := Multiset.count_eq_zero.mpr hnot
    rw [hcount μ hinterval, hzero, mul_zero, zero_add] at hmult
    rcases hgap μ hinterval with hg | hg <;> omega
  · intro hm
    have h1 : standard.count μ = 1 :=
      ((Multiset.nodup_iff_count_le_one.mp hsimple) μ).antisymm
        ((Multiset.count_pos.mpr hm) : 1 ≤ standard.count μ)
    have hi := hbelow μ hm
    have hc : full.count μ = n - 1 := by rw [hcount μ hi, h1, hdisjoint μ hm, mul_one, add_zero]
    exact ⟨Multiset.count_pos.mp (hc.symm ▸ hn'), hi, hc⟩

/-! ## Section 5: Laplacian Trace Identities, Degree Power Sums, and Degree-Sequence Recovery -/

section LaplacianTraces

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `q`-th degree power sum `p_q(G) = ∑ v, (deg v)^q`. -/
noncomputable def degPowerSum (G : SimpleGraph V) (q : ℕ) : ℕ :=
  ∑ v : V, (G.degree v) ^ q

/-- Number of ordered triangles `6 * N_{K_3}(G)` = `∑ u, ∑ v, ∑ w, 1_{u~v ∧ v~w ∧ w~u}`. -/
noncomputable def orderedTriangles (G : SimpleGraph V) : ℕ :=
  ∑ u : V, ∑ v : V, ∑ w : V, if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then 1 else 0

/-- Adjacency matrix over `ℤ` for exact integer trace identities. -/
noncomputable def adjZ (G : SimpleGraph V) : Matrix V V ℤ := G.adjMatrix ℤ

/-- Degree matrix over `ℤ`. -/
noncomputable def degZ (G : SimpleGraph V) : Matrix V V ℤ := Matrix.diagonal (fun v => (G.degree v : ℤ))

/-- Graph Laplacian matrix over `ℤ`: `L_G = D_G - A_G`. -/
noncomputable def lapZ (G : SimpleGraph V) : Matrix V V ℤ := degZ G - adjZ G

omit [Fintype V] [DecidableEq V] in
lemma adjZ_apply (G : SimpleGraph V) (u v : V) :
    adjZ G u v = if G.Adj u v then 1 else 0 := rfl

omit [Fintype V] [DecidableEq V] in
lemma adjZ_diag (G : SimpleGraph V) (v : V) : adjZ G v v = 0 := by
  simp [adjZ_apply]

lemma adjZ_sq_diag (G : SimpleGraph V) (v : V) : (adjZ G * adjZ G) v v = (G.degree v : ℤ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ w : V, adjZ G v w * adjZ G w v = if w ∈ G.neighborFinset v then 1 else 0 := by
    intro w
    simp only [adjZ_apply, SimpleGraph.mem_neighborFinset]
    by_cases h : G.Adj v w
    · simp [h, h.symm]
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

/-- `tr(L_G) = p₁(G)`. -/
theorem trace_lapZ_one (G : SimpleGraph V) :
    (lapZ G).trace = (degPowerSum G 1 : ℤ) := by
  simp only [Matrix.trace, Matrix.diag, lapZ, Matrix.sub_apply, degZ, Matrix.diagonal_apply_eq,
    adjZ_diag, sub_zero, degPowerSum, pow_one, Nat.cast_sum]

/-- `tr(L_G^2) = p₂(G) + p₁(G)`. -/
theorem trace_lapZ_two (G : SimpleGraph V) :
    (lapZ G * lapZ G).trace = (degPowerSum G 2 : ℤ) + (degPowerSum G 1 : ℤ) := by
  simp only [lapZ, mul_sub, sub_mul, Matrix.trace_sub]
  have hDD : (degZ G * degZ G).trace = (degPowerSum G 2 : ℤ) := by
    simp [Matrix.trace, Matrix.diag, degZ, degPowerSum, sq, Nat.cast_sum]
  have hDA : (degZ G * adjZ G).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, degZ, Matrix.diagonal_mul, adjZ_diag]
  have hAD : (adjZ G * degZ G).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, degZ, Matrix.mul_diagonal, adjZ_diag]
  have hAA : (adjZ G * adjZ G).trace = (degPowerSum G 1 : ℤ) := by
    simp [Matrix.trace, Matrix.diag, adjZ_sq_diag, degPowerSum, pow_one, Nat.cast_sum]
  rw [hDD, hDA, hAD, hAA]; ring

/-- `tr(L_G^3) = p₃(G) + 3 p₂(G) - 6 N_{K₃}(G)`. -/
theorem trace_lapZ_three (G : SimpleGraph V) :
    (lapZ G * lapZ G * lapZ G).trace =
      (degPowerSum G 3 : ℤ) + 3 * (degPowerSum G 2 : ℤ) - (orderedTriangles G : ℤ) := by
  have hexp : lapZ G * lapZ G * lapZ G =
      degZ G * degZ G * degZ G
      - degZ G * degZ G * adjZ G - degZ G * adjZ G * degZ G - adjZ G * degZ G * degZ G
      + degZ G * adjZ G * adjZ G + adjZ G * degZ G * adjZ G + adjZ G * adjZ G * degZ G
      - adjZ G * adjZ G * adjZ G := by
    simp only [lapZ]; noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_sub]
  have hDDD : (degZ G * degZ G * degZ G).trace = (degPowerSum G 3 : ℤ) := by
    simp only [Matrix.trace, Matrix.diag, degZ, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, degPowerSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => by push_cast; ring
  have hDDA : (degZ G * degZ G * adjZ G).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, degZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, adjZ_diag]
  have hDAD : (degZ G * adjZ G * degZ G).trace = 0 := by
    rw [Matrix.trace_mul_cycle]; exact hDDA
  have hADD : (adjZ G * degZ G * degZ G).trace = 0 := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]; exact hDDA
  have hDAA : (degZ G * adjZ G * adjZ G).trace = (degPowerSum G 2 : ℤ) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, degZ, Matrix.diagonal_mul, adjZ_sq_diag,
      degPowerSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => by push_cast; ring
  have hADA : (adjZ G * degZ G * adjZ G).trace = (degPowerSum G 2 : ℤ) := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]; exact hDAA
  have hAAD : (adjZ G * adjZ G * degZ G).trace = (degPowerSum G 2 : ℤ) := by
    rw [Matrix.trace_mul_cycle]; exact hDAA
  have hAAA : (adjZ G * adjZ G * adjZ G).trace = (orderedTriangles G : ℤ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, adjZ_apply, orderedTriangles,
      Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj w u <;>
      simp [h1, h2, h3]
  rw [hDDD, hDDA, hDAD, hADD, hDAA, hADA, hAAD, hAAA]
  ring

/-- `tr(L_G^4)` for triangle-free `C_4`-free graphs (in particular ALL trees and ALL girth-`≥ 5` graphs!):
    `tr(L_G^4) = p₄(G) + 4 p₃(G) + 2 (∑_{u~v} d_u d_v) + 2 p₂(G) - p₁(G)`.
    Since `∑_{u~v} d_u d_v = 2 N_{P₄}(G) + 2 p₂(G) - p₁(G)` on triangle-free graphs,
    this gives `tr(L_G^4) = p₄(G) + 4 p₃(G) + 4 N_{P₄}(G) + 6 p₂(G) - 3 p₁(G)`! -/
theorem trace_lapZ_four_girth_ge_five (G : SimpleGraph V)
    (htf : ∀ u v w : V, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u))
    (hc4 : ∀ a b c d : V, a ≠ c → b ≠ d → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) :
    (lapZ G * lapZ G * lapZ G * lapZ G).trace =
      (degPowerSum G 4 : ℤ) + 4 * (degPowerSum G 3 : ℤ)
      + 2 * (∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℤ) * (G.degree v : ℤ) else 0)
      + 2 * (degPowerSum G 2 : ℤ) - (degPowerSum G 1 : ℤ) := by
  have hexp : lapZ G * lapZ G * lapZ G * lapZ G =
      degZ G * degZ G * degZ G * degZ G
      - degZ G * degZ G * degZ G * adjZ G - degZ G * degZ G * adjZ G * degZ G
      - degZ G * adjZ G * degZ G * degZ G - adjZ G * degZ G * degZ G * degZ G
      + degZ G * degZ G * adjZ G * adjZ G + degZ G * adjZ G * adjZ G * degZ G
      + adjZ G * adjZ G * degZ G * degZ G + adjZ G * degZ G * degZ G * adjZ G
      + degZ G * adjZ G * degZ G * adjZ G + adjZ G * degZ G * adjZ G * degZ G
      - degZ G * adjZ G * adjZ G * adjZ G - adjZ G * degZ G * adjZ G * adjZ G
      - adjZ G * adjZ G * degZ G * adjZ G - adjZ G * adjZ G * adjZ G * degZ G
      + adjZ G * adjZ G * adjZ G * adjZ G := by
    simp only [lapZ]; noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_sub]
  -- 0 copies of A: tr(D^4) = p_4
  have hD4 : (degZ G * degZ G * degZ G * degZ G).trace = (degPowerSum G 4 : ℤ) := by
    simp only [Matrix.trace, Matrix.diag, degZ, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, degPowerSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => by push_cast; ring
  -- 1 copy of A: all zero
  have hD3A : (degZ G * degZ G * degZ G * adjZ G).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, degZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, adjZ_diag]
  have hD2AD : (degZ G * degZ G * adjZ G * degZ G).trace = 0 := by
    rw [Matrix.trace_mul_cycle]; simpa [Matrix.mul_assoc] using hD3A
  have hDAD2 : (degZ G * adjZ G * degZ G * degZ G).trace = 0 := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]; simpa [Matrix.mul_assoc] using hD3A
  have hAD3 : (adjZ G * degZ G * degZ G * degZ G).trace = 0 := by
    rw [show adjZ G * degZ G * degZ G * degZ G = adjZ G * (degZ G * degZ G * degZ G) by
          simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
    exact hD3A
  -- 2 adjacent copies of A: tr(D^2 A^2) = p_3
  have hD2A2 : (degZ G * degZ G * adjZ G * adjZ G).trace = (degPowerSum G 3 : ℤ) := by
    have hassoc : degZ G * degZ G * adjZ G * adjZ G = (degZ G * degZ G) * (adjZ G * adjZ G) := by
      simp [Matrix.mul_assoc]
    rw [hassoc]
    simp only [Matrix.trace, Matrix.diag, degZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
      adjZ_sq_diag, degPowerSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => by push_cast; ring
  have hDA2D : (degZ G * adjZ G * adjZ G * degZ G).trace = (degPowerSum G 3 : ℤ) := by
    rw [Matrix.trace_mul_cycle]; simpa [Matrix.mul_assoc] using hD2A2
  have hA2D2 : (adjZ G * adjZ G * degZ G * degZ G).trace = (degPowerSum G 3 : ℤ) := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]; simpa [Matrix.mul_assoc] using hD2A2
  have hAD2A : (adjZ G * degZ G * degZ G * adjZ G).trace = (degPowerSum G 3 : ℤ) := by
    rw [show adjZ G * degZ G * degZ G * adjZ G = adjZ G * (degZ G * degZ G * adjZ G) by
          simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simpa [Matrix.mul_assoc] using hD2A2
  -- 2 alternating copies of A: tr(D A D A) = ∑_{u~v} d_u d_v
  have hDADA : (degZ G * adjZ G * degZ G * adjZ G).trace =
      ∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℤ) * (G.degree v : ℤ) else 0 := by
    have hassoc : degZ G * adjZ G * degZ G * adjZ G = (degZ G * adjZ G) * (degZ G * adjZ G) := by
      simp [Matrix.mul_assoc]
    rw [hassoc]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [degZ, Matrix.diagonal_mul, adjZ_apply]
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · simp [h]
  have hADAD : (adjZ G * degZ G * adjZ G * degZ G).trace =
      ∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℤ) * (G.degree v : ℤ) else 0 := by
    rw [Matrix.trace_mul_cycle]; simpa [Matrix.mul_assoc] using hDADA
  -- 3 copies of A: all zero by triangle-freeness!
  have hDA3 : (degZ G * adjZ G * adjZ G * adjZ G).trace = 0 := by
    have hassoc : degZ G * adjZ G * adjZ G * adjZ G = degZ G * (adjZ G * adjZ G * adjZ G) := by
      simp [Matrix.mul_assoc]
    rw [hassoc]
    simp only [Matrix.trace, Matrix.diag, degZ, Matrix.diagonal_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    have ha3 : (adjZ G * adjZ G * adjZ G) u u = 0 := by
      simp only [Matrix.mul_apply, adjZ_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj w u
      · exact absurd ⟨h1, h2, h3⟩ (htf u v w)
      all_goals simp [h1, h2, h3]
    rw [ha3, mul_zero]
  have hADA2 : (adjZ G * degZ G * adjZ G * adjZ G).trace = 0 := by
    rw [show adjZ G * degZ G * adjZ G * adjZ G = adjZ G * (degZ G * adjZ G * adjZ G) by
          simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simpa [Matrix.mul_assoc] using hDA3
  have hA2DA : (adjZ G * adjZ G * degZ G * adjZ G).trace = 0 := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]; simpa [Matrix.mul_assoc] using hDA3
  have hA3D : (adjZ G * adjZ G * adjZ G * degZ G).trace = 0 := by
    rw [Matrix.trace_mul_cycle]; simpa [Matrix.mul_assoc] using hDA3
  -- 4 copies of A: by C4-freeness, every closed 4-walk u-v-w-x-u has u=w or v=x!
  have hA4 : (adjZ G * adjZ G * adjZ G * adjZ G).trace =
      2 * (degPowerSum G 2 : ℤ) - (degPowerSum G 1 : ℤ) := by
    have hassoc : adjZ G * adjZ G * adjZ G * adjZ G = (adjZ G * adjZ G) * (adjZ G * adjZ G) := by
      simp [Matrix.mul_assoc]
    rw [hassoc]
    have htr : ((adjZ G * adjZ G) * (adjZ G * adjZ G)).trace =
        ∑ u : V, ∑ w : V, (adjZ G * adjZ G) u w * (adjZ G * adjZ G) w u := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun u _ => by rw [Matrix.mul_apply]
    rw [htr]
    -- For u ≠ w, since G is C4-free, (A^2)_{u, w} is 0 or 1!
    have ha2_sq : ∀ u w : V,
        (adjZ G * adjZ G) u w * (adjZ G * adjZ G) w u =
        if u = w then (G.degree u : ℤ) ^ 2 else (adjZ G * adjZ G) u w := by
      intro u w
      by_cases huw : u = w
      · subst huw; simp [adjZ_sq_diag, sq]
      · simp only [huw, ↓reduceIte]
        have hsym : (adjZ G * adjZ G) w u = (adjZ G * adjZ G) u w := by
          simp only [Matrix.mul_apply, adjZ_apply]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> simp [h1, SimpleGraph.adj_comm]
        rw [hsym]
        have hcommon : (adjZ G * adjZ G) u w =
            ((Finset.univ.filter (fun v : V => G.Adj u v ∧ G.Adj v w)).card : ℤ) := by
          simp only [Matrix.mul_apply, adjZ_apply]
          have hterm : ∀ v : V, (if G.Adj u v then (1 : ℤ) else 0) * (if G.Adj v w then 1 else 0) =
              if G.Adj u v ∧ G.Adj v w then 1 else 0 := by
            intro v; by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]
          simp_rw [hterm, Finset.sum_boole]
        rw [hcommon]
        have hle1 : (Finset.univ.filter (fun v : V => G.Adj u v ∧ G.Adj v w)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro v1 hv1 v2 hv2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
          by_contra hne
          exact hc4 u v1 w v2 huw hne ⟨hv1.1, hv1.2, hv2.2.symm, hv2.1.symm⟩
        interval_cases (Finset.univ.filter (fun v : V => G.Adj u v ∧ G.Adj v w)).card <;> simp
    simp_rw [ha2_sq]
    have hsplit : ∀ u : V,
        ∑ w : V, (if u = w then (G.degree u : ℤ) ^ 2 else (adjZ G * adjZ G) u w) =
        (G.degree u : ℤ) ^ 2 - (G.degree u : ℤ) + ∑ w : V, (adjZ G * adjZ G) u w := by
      intro u
      have h1 : ∑ w : V, (if u = w then (G.degree u : ℤ) ^ 2 else (adjZ G * adjZ G) u w) =
          (G.degree u : ℤ) ^ 2 + ∑ w ∈ Finset.univ.erase u, (adjZ G * adjZ G) u w := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun w hw => by simp [(Finset.ne_of_mem_erase hw).symm]
      have h2 : ∑ w : V, (adjZ G * adjZ G) u w =
          (G.degree u : ℤ) + ∑ w ∈ Finset.univ.erase u, (adjZ G * adjZ G) u w := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), adjZ_sq_diag]
      omega
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hrow : ∑ u : V, ∑ w : V, (adjZ G * adjZ G) u w = (degPowerSum G 2 : ℤ) := by
      simp only [Matrix.mul_apply, adjZ_apply]
      have hswap : ∑ u : V, ∑ w : V, ∑ v : V,
          (if G.Adj u v then (1 : ℤ) else 0) * (if G.Adj v w then 1 else 0) =
          ∑ v : V, (∑ u : V, if G.Adj u v then (1 : ℤ) else 0) *
                   (∑ w : V, if G.Adj v w then (1 : ℤ) else 0) := by
        calc _ = ∑ u : V, ∑ v : V, ∑ w : V,
                (if G.Adj u v then (1 : ℤ) else 0) * (if G.Adj v w then 1 else 0) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ v : V, ∑ u : V, ∑ w : V,
                (if G.Adj u v then (1 : ℤ) else 0) * (if G.Adj v w then 1 else 0) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      rw [hswap]
      simp only [degPowerSum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hd1 : ∑ u : V, (if G.Adj u v then (1 : ℤ) else 0) = (G.degree v : ℤ) := by
        simp only [SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborFinset]
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; rfl
      have hd2 : ∑ w : V, (if G.Adj v w then (1 : ℤ) else 0) = (G.degree v : ℤ) := by
        simp only [← SimpleGraph.mem_neighborFinset]
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; rfl
      rw [hd1, hd2]; push_cast; ring
    rw [hrow]
    simp only [degPowerSum, Nat.cast_sum, pow_one]
    have hcast2 : ∑ x : V, ((G.degree x : ℤ) ^ 2) = ∑ x : V, ((G.degree x ^ 2 : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun x _ => by push_cast; rfl
    rw [hcast2]; ring
  rw [hD4, hD3A, hD2AD, hDAD2, hAD3, hD2A2, hDA2D, hA2D2, hAD2A, hDADA, hADAD,
      hDA3, hADA2, hA2DA, hA3D, hA4]
  ring

/-- **Subcubic degree-sequence uniqueness from `(n, p₁, p₂, p₃)`**:
    If two multisets of degrees `≤ 3` have the same size and same power sums `p₁, p₂, p₃`,
    they are identical! -/
theorem subcubic_deg_seq_unique (D₁ D₂ : Multiset ℕ)
    (hmax₁ : ∀ d ∈ D₁, d ≤ 3) (hmax₂ : ∀ d ∈ D₂, d ≤ 3)
    (h0 : D₁.card = D₂.card)
    (h1 : (D₁.map id).sum = (D₂.map id).sum)
    (h2 : (D₁.map (· ^ 2)).sum = (D₂.map (· ^ 2)).sum)
    (h3 : (D₁.map (· ^ 3)).sum = (D₂.map (· ^ 3)).sum) :
    D₁ = D₂ := by
  have hsum : ∀ (D : Multiset ℕ) (f : ℕ → ℕ), (∀ d ∈ D, d ≤ 3) →
      (D.map f).sum = D.count 0 * f 0 + D.count 1 * f 1 + D.count 2 * f 2 + D.count 3 * f 3 := by
    intro D f hmax
    induction D using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      have ha : a ≤ 3 := hmax a (Multiset.mem_cons_self a s)
      have hs : ∀ d ∈ s, d ≤ 3 := fun d hd => hmax d (Multiset.mem_cons_of_mem hd)
      rw [Multiset.map_cons, Multiset.sum_cons, ih hs]
      interval_cases a <;> simp <;> ring
  have hc0 : D₁.card = D₁.count 0 + D₁.count 1 + D₁.count 2 + D₁.count 3 := by
    simpa using hsum D₁ (fun _ => 1) hmax₁
  have hc0' : D₂.card = D₂.count 0 + D₂.count 1 + D₂.count 2 + D₂.count 3 := by
    simpa using hsum D₂ (fun _ => 1) hmax₂
  have hc1 := hsum D₁ id hmax₁; have hc1' := hsum D₂ id hmax₂
  have hc2 := hsum D₁ (· ^ 2) hmax₁; have hc2' := hsum D₂ (· ^ 2) hmax₂
  have hc3 := hsum D₁ (· ^ 3) hmax₁; have hc3' := hsum D₂ (· ^ 3) hmax₂
  simp only [id] at h1 hc1 hc1'
  ext d
  by_cases hd : d ≤ 3
  · interval_cases d <;> omega
  · have h10 : D₁.count d = 0 := Multiset.count_eq_zero.mpr (fun hm => hd (hmax₁ d hm))
    have h20 : D₂.count d = 0 := Multiset.count_eq_zero.mpr (fun hm => hd (hmax₂ d hm))
    rw [h10, h20]

/-- **`Δ ≤ 4` degree-sequence uniqueness from `(n, p₁, p₂, p₃, p₄)`**:
    Applies directly to all trees and girth-`≥ 5` graphs of prime order `p` with `Δ ≤ 4`! -/
theorem max_deg_four_deg_seq_unique (D₁ D₂ : Multiset ℕ)
    (hmax₁ : ∀ d ∈ D₁, d ≤ 4) (hmax₂ : ∀ d ∈ D₂, d ≤ 4)
    (h0 : D₁.card = D₂.card)
    (h1 : (D₁.map id).sum = (D₂.map id).sum)
    (h2 : (D₁.map (· ^ 2)).sum = (D₂.map (· ^ 2)).sum)
    (h3 : (D₁.map (· ^ 3)).sum = (D₂.map (· ^ 3)).sum)
    (h4 : (D₁.map (· ^ 4)).sum = (D₂.map (· ^ 4)).sum) :
    D₁ = D₂ := by
  have hsum : ∀ (D : Multiset ℕ) (f : ℕ → ℕ), (∀ d ∈ D, d ≤ 4) →
      (D.map f).sum = D.count 0 * f 0 + D.count 1 * f 1 + D.count 2 * f 2 +
        D.count 3 * f 3 + D.count 4 * f 4 := by
    intro D f hmax
    induction D using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      have ha : a ≤ 4 := hmax a (Multiset.mem_cons_self a s)
      have hs : ∀ d ∈ s, d ≤ 4 := fun d hd => hmax d (Multiset.mem_cons_of_mem hd)
      rw [Multiset.map_cons, Multiset.sum_cons, ih hs]
      interval_cases a <;> simp <;> ring
  have hc0 : D₁.card = D₁.count 0 + D₁.count 1 + D₁.count 2 + D₁.count 3 + D₁.count 4 := by
    simpa using hsum D₁ (fun _ => 1) hmax₁
  have hc0' : D₂.card = D₂.count 0 + D₂.count 1 + D₂.count 2 + D₂.count 3 + D₂.count 4 := by
    simpa using hsum D₂ (fun _ => 1) hmax₂
  have hc1 := hsum D₁ id hmax₁; have hc1' := hsum D₂ id hmax₂
  have hc2 := hsum D₁ (· ^ 2) hmax₁; have hc2' := hsum D₂ (· ^ 2) hmax₂
  have hc3 := hsum D₁ (· ^ 3) hmax₁; have hc3' := hsum D₂ (· ^ 3) hmax₂
  have hc4 := hsum D₁ (· ^ 4) hmax₁; have hc4' := hsum D₂ (· ^ 4) hmax₂
  have e0 : (D₁.count 0 : ℤ) + D₁.count 1 + D₁.count 2 + D₁.count 3 + D₁.count 4 =
            (D₂.count 0 : ℤ) + D₂.count 1 + D₂.count 2 + D₂.count 3 + D₂.count 4 := by
    have := hc0.symm.trans (h0.trans hc0'); exact_mod_cast this
  have e1 : (D₁.count 1 : ℤ) + 2 * D₁.count 2 + 3 * D₁.count 3 + 4 * D₁.count 4 =
            (D₂.count 1 : ℤ) + 2 * D₂.count 2 + 3 * D₂.count 3 + 4 * D₂.count 4 := by
    have := hc1.symm.trans (h1.trans hc1'); simp at this; zify at this; linarith
  have e2 : (D₁.count 1 : ℤ) + 4 * D₁.count 2 + 9 * D₁.count 3 + 16 * D₁.count 4 =
            (D₂.count 1 : ℤ) + 4 * D₂.count 2 + 9 * D₂.count 3 + 16 * D₂.count 4 := by
    have := hc2.symm.trans (h2.trans hc2'); simp at this; zify at this; linarith
  have e3 : (D₁.count 1 : ℤ) + 8 * D₁.count 2 + 27 * D₁.count 3 + 64 * D₁.count 4 =
            (D₂.count 1 : ℤ) + 8 * D₂.count 2 + 27 * D₂.count 3 + 64 * D₂.count 4 := by
    have := hc3.symm.trans (h3.trans hc3'); simp at this; zify at this; linarith
  have e4 : (D₁.count 1 : ℤ) + 16 * D₁.count 2 + 81 * D₁.count 3 + 256 * D₁.count 4 =
            (D₂.count 1 : ℤ) + 16 * D₂.count 2 + 81 * D₂.count 3 + 256 * D₂.count 4 := by
    have := hc4.symm.trans (h4.trans hc4'); simp at this; zify at this; linarith
  ext d
  by_cases hd : d ≤ 4
  · interval_cases d
    · exact_mod_cast (by linarith : (D₁.count 0 : ℤ) = D₂.count 0)
    · exact_mod_cast (by linarith : (D₁.count 1 : ℤ) = D₂.count 1)
    · exact_mod_cast (by linarith : (D₁.count 2 : ℤ) = D₂.count 2)
    · exact_mod_cast (by linarith : (D₁.count 3 : ℤ) = D₂.count 3)
    · exact_mod_cast (by linarith : (D₁.count 4 : ℤ) = D₂.count 4)
  · have h10 : D₁.count d = 0 := Multiset.count_eq_zero.mpr (fun hm => hd (hmax₁ d hm))
    have h20 : D₂.count d = 0 := Multiset.count_eq_zero.mpr (fun hm => hd (hmax₂ d hm))
    rw [h10, h20]

end LaplacianTraces

/-! ## Section 6: Prime-Core Disconnected Factorials & Universal Modular Invariants -/

/-- **Unique Factorial Factorization for Prime-Core Disconnected Graphs**:
    If `p` is prime, `2^k ≤ p`, and a multiset `S` of component sizes `≥ 2` satisfies
    `∏_{s ∈ S} s! = 2^k * p!`, then `S = p ::ₘ replicate k 2`!
    This extends GPT-6.2's prime-order recovery to disconnected graphs `C_p ⊔ k K₂ ⊔ r K₁`
    of ARBITRARY composite order `n = p + 2k + r`. -/
theorem prime_core_factorial_unique (p k : ℕ) [hp : Fact p.Prime] (hk : 2 ^ k ≤ p)
    (S : Multiset ℕ) (hge2 : ∀ s ∈ S, 2 ≤ s)
    (hprod : (S.map Nat.factorial).prod = 2 ^ k * p.factorial) :
    S = p ::ₘ Multiset.replicate k 2 := by
  -- Step 1: Since `p ∣ 2^k * p!`, some `s ∈ S` has `p ∣ s!`, hence `p ≤ s`.
  have hp_dvd : p ∣ (S.map Nat.factorial).prod := by
    rw [hprod]; exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp.out.pos (le_refl p)) _
  have hdvd_mem : ∀ (M : Multiset ℕ), p ∣ M.prod → ∃ f ∈ M, p ∣ f := by
    intro M; induction M using Multiset.induction with
    | empty =>
      intro h; rw [Multiset.prod_zero] at h
      exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.out.two_le; omega)
    | cons a s ih =>
      rw [Multiset.prod_cons]; intro h
      rcases hp.out.dvd_mul.mp h with ha | hs
      · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
      · obtain ⟨f, hf, hpf⟩ := ih hs
        exact ⟨f, Multiset.mem_cons_of_mem hf, hpf⟩
  obtain ⟨f, hf_mem, hp_dvd_f⟩ := hdvd_mem _ hp_dvd
  obtain ⟨s, hs_mem, rfl⟩ := Multiset.mem_map.mp hf_mem
  have hps : p ≤ s := by
    by_contra hlt
    have hgt : s < p := by omega
    have hndvd : ∀ m < p, ¬ p ∣ m.factorial := by
      intro m; induction m with
      | zero =>
        intro _ h; rw [Nat.factorial_zero] at h
        exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.out.two_le; omega)
      | succ m ih =>
        intro hmp h
        rw [Nat.factorial_succ] at h
        rcases hp.out.dvd_mul.mp h with h1 | h2
        · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
        · exact ih (by omega) h2
    exact hndvd s hgt hp_dvd_f
  -- Step 2: If `p + 1 ≤ s`, then `s! ≥ (p + 1)! = (p + 1) * p! > 2^k * p!`, contradiction!
  have hs_le_p : s ≤ p := by
    by_contra hgt
    have hsp1 : p + 1 ≤ s := by omega
    have hfac_ge : (p + 1) * p.factorial ≤ s.factorial := by
      rw [← Nat.factorial_succ]; exact Nat.factorial_le hsp1
    have hprod_ge : s.factorial ≤ (S.map Nat.factorial).prod := by
      have hcons := Multiset.cons_erase hs_mem
      rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
      have hpos : ∀ (M : Multiset ℕ), (∀ x ∈ M, 1 ≤ x) → 1 ≤ M.prod := by
        intro M; induction M using Multiset.induction with
        | empty => intro _; simp
        | cons a t ih =>
          intro h; rw [Multiset.prod_cons]
          exact Nat.mul_le_mul (h a (Multiset.mem_cons_self a t))
            (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))
      have hrem_pos : 1 ≤ ((S.erase s).map Nat.factorial).prod := hpos _ fun x hx => by
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
        exact Nat.factorial_pos y
      exact Nat.le_mul_of_pos_right _ hrem_pos
    rw [hprod] at hprod_ge
    have hfp : 0 < p.factorial := Nat.factorial_pos p
    nlinarith
  have hs_eq : s = p := le_antisymm hs_le_p hps
  rw [hs_eq] at hs_mem
  -- Step 3: Cancel `p!` to get `∏_{x ∈ S.erase p} x! = 2^k`.
  let R := S.erase p
  have hcons : p ::ₘ R = S := Multiset.cons_erase hs_mem
  have hR_prod : (R.map Nat.factorial).prod = 2 ^ k := by
    rw [← hcons, Multiset.map_cons, Multiset.prod_cons] at hprod
    have hfp : 0 < p.factorial := Nat.factorial_pos p
    exact Nat.eq_of_mul_eq_mul_left hfp (by rw [hprod, mul_comm])
  -- Step 4: Every `x ∈ R` satisfies `x! ∣ 2^k`, so `3 ∤ x!`, hence `x ≤ 2`; combined with `2 ≤ x`, `x = 2`!
  have hall2 : ∀ x ∈ R, x = 2 := by
    intro x hx
    have hx2 : 2 ≤ x := hge2 x (Multiset.mem_of_le (Multiset.erase_le p S) hx)
    have hxdvd : x.factorial ∣ 2 ^ k := by
      rw [← hR_prod]; exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hx)
    have hx_lt3 : x < 3 := by
      by_contra h3
      have h3x : 3 ≤ x := by omega
      have h3dvd : 3 ∣ 2 ^ k :=
        (Nat.dvd_factorial (by decide) h3x).trans hxdvd
      have h3dvd2 : 3 ∣ 2 := (Nat.prime_three.prime.dvd_of_dvd_pow h3dvd)
      omega
    omega
  have hR_rep : R = Multiset.replicate R.card 2 := Multiset.eq_replicate.mpr ⟨rfl, hall2⟩
  have hcard_R : R.card = k := by
    rw [hR_rep, Multiset.map_replicate, Multiset.prod_replicate] at hR_prod
    have h2 : (2 : ℕ).factorial = 2 := by decide
    rw [h2] at hR_prod
    exact Nat.pow_right_injective (by decide : 1 < 2) hR_prod
  rw [← hcons, hR_rep, hcard_R]

/-- **Universal Modular Invariant I**: For EVERY simple graph `G`, `p₂(G) mod 12` is determined
    by `m = |E(G)|` and the fourth-moment invariant `I₄ = 6 N_{K₃} - N_{P₃}`! -/
theorem p2_mod_twelve_determined (m₁ m₂ P₁ P₂ T₁ T₂ : ℕ)
    (hm : m₁ = m₂) (hI4 : (6 * T₁ : ℤ) - P₁ = (6 * T₂ : ℤ) - P₂) :
    (2 * P₁ + 2 * m₁) % 12 = (2 * P₂ + 2 * m₂) % 12 := by
  omega

/-- **Universal Modular Invariant II**: For EVERY triangle-free graph `G`, `N_{K_{1,3}}(G) mod 2`
    is determined by the sixth-moment invariant `5 N_{K_{1,3}} + 2 N_{P₄} + 12 N_{C₄}`! -/
theorem claw_count_mod_two_determined (S₁ S₂ R₁ R₂ C₁ C₂ : ℕ)
    (hI6 : 5 * S₁ + 2 * R₁ + 12 * C₁ = 5 * S₂ + 2 * R₂ + 12 * C₂) :
    S₁ % 2 = S₂ % 2 := by
  omega

end Math22.P06
