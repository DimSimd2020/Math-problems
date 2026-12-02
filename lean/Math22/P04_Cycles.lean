import Math22.P04_TreesStars
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Transposition Cayley Spectra — Conjecture 1 (Part (ii): Cycles) (`arXiv:2610.14373v1`)

We formalize and prove (with zero `sorry`s):
For every `v ≥ 3`,
  `c_{2(v-1)}(C_v) = v * (v - 1)^2 * catalan (v - 2)`.
-/

namespace Math22.P04

open Classical

section CycleCount

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The equivalence relation of lying in the same cycle of `σ : Equiv.Perm V`. -/
def sameCycleSetoid (σ : Equiv.Perm V) : Setoid V where
  r := σ.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl σ, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Number of cycles (including fixed points) of a permutation `σ : Equiv.Perm V`. -/
noncomputable def numCycles (σ : Equiv.Perm V) : ℕ :=
  Fintype.card (Quotient (sameCycleSetoid σ))

lemma numCycles_one : numCycles (1 : Equiv.Perm V) = Fintype.card V := by
  unfold numCycles
  symm
  refine Fintype.card_congr ?_
  refine Equiv.ofBijective (fun x : V => Quotient.mk (sameCycleSetoid (1 : Equiv.Perm V)) x)
    ⟨?_, Quotient.mk_surjective⟩
  intro x y h
  have hsc : (1 : Equiv.Perm V).SameCycle x y := Quotient.exact h
  obtain ⟨k, hk⟩ := hsc
  simpa using hk

/-- Helper: every element of a finite permutation returns to itself after some positive power. -/
lemma exists_pos_pow_apply_eq_self (σ : Equiv.Perm V) (x : V) :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = x := by
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- Helper: `σ.SameCycle x y` implies there exists `k : ℕ` with `(σ ^ k) x = y`. -/
lemma exists_nat_pow_of_sameCycle {σ : Equiv.Perm V} {x y : V} (h : σ.SameCycle x y) :
    ∃ k : ℕ, (σ ^ k) x = y := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨d, hd_pos, hd⟩ := exists_pos_pow_apply_eq_self σ x
  have hper : ∀ (n : ℤ), (σ ^ (z + (d : ℤ) * n)) x = (σ ^ z) x := by
    intro n
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_mul]
    have h1 : (σ ^ (d : ℤ)) x = x := by simpa using hd
    have hpow : ∀ (m : ℤ), ((σ ^ (d : ℤ)) ^ m) x = x := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, h1, ih]
      | pred k ih =>
        rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
        have hinv : (σ ^ (d : ℤ))⁻¹ x = x := by
          apply (σ ^ (d : ℤ)).injective
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, h1]
        rw [hinv, ih]
    rw [hpow]
  let n : ℤ := max 0 (-z)
  have hnn : 0 ≤ z + (d : ℤ) * n := by
    have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast hd_pos
    have : -z ≤ n := le_max_right 0 (-z)
    have hn0 : 0 ≤ n := le_max_left 0 (-z)
    nlinarith
  refine ⟨(z + (d : ℤ) * n).toNat, ?_⟩
  have hcast : (((z + (d : ℤ) * n).toNat : ℕ) : ℤ) = z + (d : ℤ) * n := Int.toNat_of_nonneg hnn
  rw [← zpow_natCast, hcast, hper n]

/-- Helper: if an equivalence relation `R` satisfies `∀ x, R x (τ x)`, then `τ.SameCycle x y → R x y`. -/
lemma rel_of_sameCycle {τ : Equiv.Perm V} {R : V → V → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hstep : ∀ x, R x (τ x)) :
    ∀ {x y}, τ.SameCycle x y → R x y := by
  intro x y hsc
  obtain ⟨k, rfl⟩ := exists_nat_pow_of_sameCycle hsc
  clear hsc
  induction k with
  | zero => simpa using hrefl x
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact htrans _ _ _ ih (hstep _)

/-- Helper: periodicity modulo `m` when `(σ ^ m) x = x`. -/
lemma pow_mod_apply {σ : Equiv.Perm V} {x : V} {m : ℕ} (hm : (σ ^ m) x = x) (k : ℕ) :
    (σ ^ k) x = (σ ^ (k % m)) x := by
  have hfix : ∀ q, ((σ ^ m) ^ q) x = x := by
    intro q; induction q with
    | zero => simp
    | succ q ihq => rw [pow_succ', Equiv.Perm.mul_apply, ihq, hm]
  have hdiv : k = k % m + m * (k / m) := by rw [add_comm, Nat.div_add_mod]
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Equiv.Perm.mul_apply, hfix]

/-- Orbit description when merging two distinct cycles via `τ = σ * Equiv.swap a b`. -/
lemma sameCycle_mul_swap_merge {σ : Equiv.Perm V} {a b : V} (hnot : ¬ σ.SameCycle a b) :
    ∀ x y, (σ * Equiv.swap a b).SameCycle x y ↔
      σ.SameCycle x y ∨ (σ.SameCycle x a ∧ σ.SameCycle y b) ∨ (σ.SameCycle x b ∧ σ.SameCycle y a) := by
  set τ := σ * Equiv.swap a b
  have hmerge_ab : ∀ u v, ¬ σ.SameCycle u v →
      (σ * Equiv.swap u v).SameCycle u v ∧
      ∀ z, σ.SameCycle u z → (σ * Equiv.swap u v).SameCycle v z := by
    intro u v hnuv
    set τ' := σ * Equiv.swap u v
    have hex := exists_pos_pow_apply_eq_self σ u
    let m := Nat.find hex
    have hm_spec : 0 < m ∧ (σ ^ m) u = u := Nat.find_spec hex
    have hm_min : ∀ j, 0 < j → j < m → (σ ^ j) u ≠ u := fun j hj1 hj2 heq =>
      Nat.find_min hex hj2 ⟨hj1, heq⟩
    have hwalk : ∀ j, 1 ≤ j → j ≤ m → (τ' ^ j) v = (σ ^ j) u := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro _ hjm
        cases j with
        | zero =>
          simp [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        | succ r =>
          have hne_u : (σ ^ (r + 1)) u ≠ u := hm_min (r + 1) (by omega) (by omega)
          have hne_v : (σ ^ (r + 1)) u ≠ v := fun heq =>
            hnuv ⟨((r + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact heq⟩
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
          simp only [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
          symm; rw [pow_succ', Equiv.Perm.mul_apply]
    have hvu : τ'.SameCycle v u :=
      ⟨(m : ℤ), by rw [zpow_natCast]; exact (hwalk m hm_spec.1 le_rfl).trans hm_spec.2⟩
    refine ⟨hvu.symm, fun z hz => ?_⟩
    obtain ⟨k, rfl⟩ := exists_nat_pow_of_sameCycle hz
    rw [pow_mod_apply hm_spec.2 k]
    by_cases hr : k % m = 0
    · rw [hr, pow_zero, Equiv.Perm.one_apply]; exact hvu
    · have hr1 : 1 ≤ k % m := by omega
      have hr2 : k % m ≤ m := le_of_lt (Nat.mod_lt k hm_spec.1)
      exact ⟨((k % m : ℕ) : ℤ), by rw [zpow_natCast]; exact hwalk (k % m) hr1 hr2⟩
  obtain ⟨htab, ha_orb⟩ := hmerge_ab a b hnot
  have hnot_symm : ¬ σ.SameCycle b a := fun h => hnot h.symm
  obtain ⟨_, hb_orb⟩ := hmerge_ab b a hnot_symm
  have hb_orb' : ∀ z, σ.SameCycle b z → τ.SameCycle a z := by
    intro z hz; simpa [τ, Equiv.swap_comm] using hb_orb z hz
  intro x y
  constructor
  · let R (u v : V) : Prop :=
      σ.SameCycle u v ∨ (σ.SameCycle u a ∧ σ.SameCycle v b) ∨ (σ.SameCycle u b ∧ σ.SameCycle v a)
    refine rel_of_sameCycle (R := R) (fun u => Or.inl (Equiv.Perm.SameCycle.refl σ u))
      (fun u v w huv hvw => ?_) (fun u => ?_)
    · rcases huv with h1 | ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;>
        rcases hvw with h2 | ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (Or.inl ⟨h1.trans h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨h1.trans h2b, h2a⟩)
      · exact Or.inr (Or.inl ⟨h1a, h2.symm.trans h1b⟩)
      · exact (hnot (h2a.symm.trans h1b)).elim
      · exact Or.inl (h1a.trans h2a.symm)
      · exact Or.inr (Or.inr ⟨h1b, h2.symm.trans h1a⟩)
      · exact Or.inl (h1b.trans h2b.symm)
      · exact (hnot (h1a.symm.trans h2b)).elim
    · by_cases hua : u = a
      · subst hua
        refine Or.inr (Or.inl ⟨Equiv.Perm.SameCycle.refl σ u, ?_⟩)
        have : τ u = σ b := by simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        rw [this]; exact ⟨-1, by simp⟩
      · by_cases hub : u = b
        · subst hub
          refine Or.inr (Or.inr ⟨Equiv.Perm.SameCycle.refl σ u, ?_⟩)
          have : τ u = σ a := by simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          rw [this]; exact ⟨-1, by simp⟩
        · refine Or.inl ?_
          have : τ u = σ u := by simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hua hub]
          rw [this]; exact ⟨1, by simp⟩
  · rintro (hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩)
    · by_cases hxa : σ.SameCycle x a
      · exact (ha_orb x hxa.symm).symm.trans (ha_orb y (hxa.symm.trans hxy))
      · by_cases hxb : σ.SameCycle x b
        · exact (hb_orb' x hxb.symm).symm.trans (hb_orb' y (hxb.symm.trans hxy))
        · obtain ⟨k, rfl⟩ := exists_nat_pow_of_sameCycle hxy
          have heq : ∀ j : ℕ, (τ ^ j) x = (σ ^ j) x := by
            intro j
            induction j with
            | zero => simp
            | succ j ih =>
              have hne_a : (σ ^ j) x ≠ a := fun h => hxa ⟨(j : ℤ), by simpa [zpow_natCast] using h⟩
              have hne_b : (σ ^ j) x ≠ b := fun h => hxb ⟨(j : ℤ), by simpa [zpow_natCast] using h⟩
              rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
              simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
          exact ⟨(k : ℤ), by simpa [zpow_natCast] using heq k⟩
    · exact (ha_orb x hxa.symm).symm.trans (htab.symm.trans (hb_orb' y hyb.symm))
    · exact (hb_orb' x hxb.symm).symm.trans (htab.trans (ha_orb y hya.symm))

/-- Merging two distinct cycles decreases `numCycles` by 1. -/
lemma numCycles_mul_swap_merge {σ : Equiv.Perm V} {a b : V} (hnot : ¬ σ.SameCycle a b) :
    numCycles (σ * Equiv.swap a b) + 1 = numCycles σ := by
  set τ := σ * Equiv.swap a b
  let qa : Quotient (sameCycleSetoid σ) := Quotient.mk _ a
  let qb : Quotient (sameCycleSetoid σ) := Quotient.mk _ b
  have hqne : qa ≠ qb := fun h => hnot (Quotient.exact h)
  let f : Quotient (sameCycleSetoid σ) → Quotient (sameCycleSetoid τ) :=
    Quotient.lift (fun x => Quotient.mk (sameCycleSetoid τ) x) (fun x y hxy =>
      Quotient.sound ((sameCycle_mul_swap_merge hnot x y).mpr (Or.inl hxy)))
  have hbij : Function.Bijective (fun q : {q : Quotient (sameCycleSetoid σ) // q ≠ qb} => f q.1) := by
    constructor
    · rintro ⟨q₁, h1⟩ ⟨q₂, h2⟩ heq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
      have hsc : τ.SameCycle x y := Quotient.exact heq
      rw [sameCycle_mul_swap_merge hnot] at hsc
      rcases hsc with hxy | ⟨_, hyb⟩ | ⟨hxb, _⟩
      · exact Subtype.ext (Quotient.sound hxy)
      · exact (h2 (Quotient.sound hyb)).elim
      · exact (h1 (Quotient.sound hxb)).elim
    · intro qt
      obtain ⟨x, rfl⟩ := Quotient.exists_rep qt
      by_cases hxb : σ.SameCycle x b
      · refine ⟨⟨qa, hqne⟩, ?_⟩
        exact Quotient.sound ((sameCycle_mul_swap_merge hnot a x).mpr
          (Or.inr (Or.inl ⟨Equiv.Perm.SameCycle.refl σ a, hxb⟩)))
      · refine ⟨⟨Quotient.mk _ x, fun h => hxb (Quotient.exact h)⟩, rfl⟩
  have hcard1 : Fintype.card {q : Quotient (sameCycleSetoid σ) // q ≠ qb} =
      Fintype.card (Quotient (sameCycleSetoid τ)) := Fintype.card_of_bijective hbij
  have hcard2 : Fintype.card {q : Quotient (sameCycleSetoid σ) // q ≠ qb} + 1 =
      Fintype.card (Quotient (sameCycleSetoid σ)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card (Quotient (sameCycleSetoid σ)) :=
      Fintype.card_pos_iff.mpr ⟨qa⟩
    omega
  unfold numCycles
  omega

/-- Splitting one cycle into two via `swap a b` (`a ≠ b`, `σ.SameCycle a b`) increases `numCycles` by 1. -/
lemma numCycles_mul_swap_split {σ : Equiv.Perm V} {a b : V} (hab : a ≠ b) (hsc : σ.SameCycle a b) :
    numCycles (σ * Equiv.swap a b) = numCycles σ + 1 := by
  set τ := σ * Equiv.swap a b
  have hnot_τ : ¬ τ.SameCycle a b := by
    have hex : ∃ m : ℕ, 0 < m ∧ (σ ^ m) a = b := by
      obtain ⟨k, hk⟩ := exists_nat_pow_of_sameCycle hsc
      cases k with
      | zero => simp at hk; exact (hab hk).elim
      | succ k => exact ⟨k + 1, by omega, hk⟩
    let m := Nat.find hex
    have hm_spec : 0 < m ∧ (σ ^ m) a = b := Nat.find_spec hex
    have hm_min : ∀ j, 0 < j → j < m → (σ ^ j) a ≠ b := fun j hj1 hj2 heq =>
      Nat.find_min hex hj2 ⟨hj1, heq⟩
    have hne_a : ∀ j, 0 < j → j < m → (σ ^ j) a ≠ a := by
      intro j hj1 hj2 heq
      have hmj : (σ ^ (m - j)) a = b := by
        have hadd : (m - j) + j = m := by omega
        calc (σ ^ (m - j)) a = (σ ^ (m - j)) ((σ ^ j) a) := by rw [heq]
          _ = (σ ^ ((m - j) + j)) a := by rw [pow_add, Equiv.Perm.mul_apply]
          _ = (σ ^ m) a := by rw [hadd]
          _ = b := hm_spec.2
      exact hm_min (m - j) (by omega) (by omega) hmj
    have hwalk : ∀ j, 1 ≤ j → j ≤ m → (τ ^ j) b = (σ ^ j) a := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro _ hjm
        cases j with
        | zero => simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        | succ r =>
          have h1 : (σ ^ (r + 1)) a ≠ a := hne_a (r + 1) (by omega) (by omega)
          have h2 : (σ ^ (r + 1)) a ≠ b := hm_min (r + 1) (by omega) (by omega)
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
          simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
          symm; rw [pow_succ', Equiv.Perm.mul_apply]
    have hper : (τ ^ m) b = b := (hwalk m hm_spec.1 le_rfl).trans hm_spec.2
    intro hτab
    obtain ⟨k, hk⟩ := exists_nat_pow_of_sameCycle hτab.symm
    rw [pow_mod_apply hper k] at hk
    by_cases hr : k % m = 0
    · rw [hr, pow_zero, Equiv.Perm.one_apply] at hk
      exact hab hk.symm
    · have hr1 : 1 ≤ k % m := by omega
      have hr2 : k % m < m := Nat.mod_lt k hm_spec.1
      rw [hwalk (k % m) hr1 (le_of_lt hr2)] at hk
      exact hne_a (k % m) hr1 hr2 hk
  have hback := numCycles_mul_swap_merge hnot_τ
  have hcancel : τ * Equiv.swap a b = σ := by
    simp [τ, mul_assoc, Equiv.swap_mul_self]
  rw [hcancel] at hback
  exact hback.symm

end CycleCount

section MergeSplitSpanning

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma wordProd_reverse (w : List (Sym2 V)) : wordProd w.reverse = (wordProd w)⁻¹ := by
  induction w with
  | nil => simp
  | cons e t ih =>
    simp only [List.reverse_cons, wordProd_append, wordProd_cons, wordProd_nil, mul_one,
      mul_inv_rev, ih, edgeSwap_inv]

/-- Prefix product `wordProd (w.take t)`. -/
def prefProd (w : List (Sym2 V)) (t : ℕ) : Equiv.Perm V :=
  wordProd (w.take t)

lemma prefProd_succ {w : List (Sym2 V)} {t : ℕ} (ht : t < w.length) :
    prefProd w (t + 1) = prefProd w t * edgeSwap w[t] := by
  simp only [prefProd, List.take_succ_eq_append_getElem ht, wordProd_append, wordProd_cons,
    wordProd_nil, mul_one]

/-- Predicate that step `t` is a merge step (decreases cycle count by 1). -/
def isMergeStep (w : List (Sym2 V)) (t : Fin w.length) : Prop :=
  numCycles (prefProd w (t.1 + 1)) + 1 = numCycles (prefProd w t.1)

/-- Predicate that step `t` is a split step (increases cycle count by 1). -/
def isSplitStep (w : List (Sym2 V)) (t : Fin w.length) : Prop :=
  numCycles (prefProd w (t.1 + 1)) = numCycles (prefProd w t.1) + 1

/-- Every step using a non-diagonal edge is either a merge or a split (and not both). -/
lemma merge_or_split_of_not_isDiag {w : List (Sym2 V)} (hnd : ∀ e ∈ w, ¬ e.IsDiag)
    (t : Fin w.length) :
    (isMergeStep w t ∧ ¬ isSplitStep w t) ∨ (isSplitStep w t ∧ ¬ isMergeStep w t) := by
  have hne : ¬ (w[t.1]).IsDiag := hnd _ (List.getElem_mem t.2)
  have hstep := prefProd_succ t.2
  generalize he : w[t.1] = e at hne hstep
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hne
    rw [edgeSwap_mk] at hstep
    by_cases hsc : (prefProd w t.1).SameCycle a b
    · right
      have hsp := numCycles_mul_swap_split hab hsc
      rw [← hstep] at hsp
      exact ⟨hsp, by unfold isMergeStep; omega⟩
    · left
      have hmg := numCycles_mul_swap_merge hsc
      rw [← hstep] at hmg
      exact ⟨hmg, by unfold isSplitStep; omega⟩

/-- Number of merges equals number of splits in any identity word of non-diagonal edges. -/
lemma card_merges_eq_splits {w : List (Sym2 V)}
    (hnd : ∀ e ∈ w, ¬ e.IsDiag) (hprod : wordProd w = 1) :
    (Finset.univ.filter (isMergeStep w)).card = (Finset.univ.filter (isSplitStep w)).card ∧
    (Finset.univ.filter (isMergeStep w)).card + (Finset.univ.filter (isSplitStep w)).card = w.length := by
  have hdisj : Disjoint (Finset.univ.filter (isMergeStep w)) (Finset.univ.filter (isSplitStep w)) := by
    rw [Finset.disjoint_left]
    intro t hm hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hs
    rcases merge_or_split_of_not_isDiag hnd t with ⟨_, hns⟩ | ⟨_, hnm⟩
    · exact hns hs
    · exact hnm hm
  have hunion : Finset.univ.filter (isMergeStep w) ∪ Finset.univ.filter (isSplitStep w) = Finset.univ := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases merge_or_split_of_not_isDiag hnd t with ⟨hm, _⟩ | ⟨hs, _⟩
    · exact Or.inl hm
    · exact Or.inr hs
  have hsum_card : (Finset.univ.filter (isMergeStep w)).card +
      (Finset.univ.filter (isSplitStep w)).card = w.length := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have htele : ∑ t : Fin w.length,
      ((numCycles (prefProd w (t.1 + 1)) : ℤ) - (numCycles (prefProd w t.1) : ℤ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      (numCycles (prefProd w (t + 1)) : ℤ) - (numCycles (prefProd w t) : ℤ))]
    rw [Finset.sum_range_sub (fun t => (numCycles (prefProd w t) : ℤ))]
    have h0 : prefProd w 0 = 1 := by simp [prefProd]
    have hL : prefProd w w.length = 1 := by simp [prefProd, hprod]
    rw [h0, hL, sub_self]
  have hval : ∑ t : Fin w.length,
      ((numCycles (prefProd w (t.1 + 1)) : ℤ) - (numCycles (prefProd w t.1) : ℤ)) =
      ((Finset.univ.filter (isSplitStep w)).card : ℤ) -
      ((Finset.univ.filter (isMergeStep w)).card : ℤ) := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    have hm_sum : ∑ t ∈ Finset.univ.filter (isMergeStep w),
        ((numCycles (prefProd w (t.1 + 1)) : ℤ) - (numCycles (prefProd w t.1) : ℤ)) =
        -((Finset.univ.filter (isMergeStep w)).card : ℤ) := by
      have : ∀ t ∈ Finset.univ.filter (isMergeStep w),
          ((numCycles (prefProd w (t.1 + 1)) : ℤ) - (numCycles (prefProd w t.1) : ℤ)) = -1 := by
        intro t ht
        have hm : isMergeStep w t := (Finset.mem_filter.mp ht).2
        unfold isMergeStep at hm
        omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    have hs_sum : ∑ t ∈ Finset.univ.filter (isSplitStep w),
        ((numCycles (prefProd w (t.1 + 1)) : ℤ) - (numCycles (prefProd w t.1) : ℤ)) =
        ((Finset.univ.filter (isSplitStep w)).card : ℤ) := by
      have : ∀ t ∈ Finset.univ.filter (isSplitStep w),
          ((numCycles (prefProd w (t.1 + 1)) : ℤ) - (numCycles (prefProd w t.1) : ℤ)) = 1 := by
        intro t ht
        have hs : isSplitStep w t := (Finset.mem_filter.mp ht).2
        unfold isSplitStep at hs
        omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hm_sum, hs_sum]; ring
  rw [hval] at htele
  exact ⟨by omega, hsum_card⟩

/-- The graph formed by the edges used at merge steps `< k`. -/
def mergeGraph (w : List (Sym2 V)) (k : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ t : Fin w.length, t.1 < k ∧ isMergeStep w t ∧ w[t.1] = s(u, v)
  symm := ⟨fun _ _ ⟨hne, t, ht, hm, he⟩ => ⟨hne.symm, t, ht, hm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Every cycle of `prefProd w k` is contained in a connected component of `mergeGraph w k`. -/
lemma reachable_mergeGraph_of_sameCycle {w : List (Sym2 V)} (hnd : ∀ e ∈ w, ¬ e.IsDiag) :
    ∀ k ≤ w.length, ∀ x y, (prefProd w k).SameCycle x y → (mergeGraph w k).Reachable x y := by
  intro k
  induction k with
  | zero =>
    intro _ x y hsc
    have h1 : prefProd w 0 = 1 := by simp [prefProd]
    rw [h1] at hsc
    obtain ⟨z, hz⟩ := hsc
    simp only [one_zpow, Equiv.Perm.one_apply] at hz
    subst hz
    exact SimpleGraph.Reachable.refl x
  | succ k ih =>
    intro hk
    have hlt : k < w.length := by omega
    have hle_graph : mergeGraph w k ≤ mergeGraph w (k + 1) := by
      intro u v ⟨hne, t, ht, hm, he⟩
      exact ⟨hne, t, by omega, hm, he⟩
    have ih' : ∀ x y, (prefProd w k).SameCycle x y → (mergeGraph w (k + 1)).Reachable x y :=
      fun x y h => (ih (by omega) x y h).mono hle_graph
    have hstep := prefProd_succ hlt
    have hne_e : ¬ (w[k]).IsDiag := hnd _ (List.getElem_mem hlt)
    have hstep_reach : ∀ x, (mergeGraph w (k + 1)).Reachable x ((prefProd w (k + 1)) x) := by
      intro x
      rw [hstep]
      have hreach_ab : ∀ a b, w[k] = s(a, b) → (mergeGraph w (k + 1)).Reachable a b := by
        intro a b hab_eq
        have hab : a ≠ b := by
          rw [hab_eq] at hne_e; simpa [Sym2.mk_isDiag_iff] using hne_e
        by_cases hsc : (prefProd w k).SameCycle a b
        · exact ih' a b hsc
        · have hm : isMergeStep w ⟨k, hlt⟩ := by
            unfold isMergeStep
            rw [prefProd_succ hlt, hab_eq, edgeSwap_mk]
            exact numCycles_mul_swap_merge hsc
          exact SimpleGraph.Adj.reachable ⟨hab, ⟨k, hlt⟩, Nat.lt_succ_self k, hm, hab_eq⟩
      generalize he : w[k] = e at hreach_ab ⊢
      induction e using Sym2.ind with
      | _ a b =>
        have hrab := hreach_ab a b rfl
        rw [edgeSwap_mk, Equiv.Perm.mul_apply]
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_left]
          exact hrab.trans (ih' b (prefProd w k b) ⟨1, by simp⟩)
        · by_cases hxb : x = b
          · subst hxb
            rw [Equiv.swap_apply_right]
            exact hrab.symm.trans (ih' a (prefProd w k a) ⟨1, by simp⟩)
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
            exact ih' x (prefProd w k x) ⟨1, by simp⟩
    exact fun x y => rel_of_sameCycle
      (fun z => SimpleGraph.Reachable.refl z)
      (fun _ _ _ h1 h2 => h1.trans h2)
      hstep_reach

/-- Every edge appearing in `w` has its endpoints reachable in `mergeGraph w w.length`. -/
lemma reachable_mergeGraph_of_mem {w : List (Sym2 V)} (hnd : ∀ e ∈ w, ¬ e.IsDiag)
    {a b : V} (hmem : s(a, b) ∈ w) :
    (mergeGraph w w.length).Reachable a b := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hab : a ≠ b := by
    have := hnd _ hmem; simpa [Sym2.mk_isDiag_iff] using this
  by_cases hsc : (prefProd w k).SameCycle a b
  · have hle : mergeGraph w k ≤ mergeGraph w w.length := fun u v ⟨hne, t, ht, hm, he⟩ =>
      ⟨hne, t, by omega, hm, he⟩
    exact (reachable_mergeGraph_of_sameCycle hnd k (by omega) a b hsc).mono hle
  · have hm : isMergeStep w ⟨k, hk⟩ := by
      unfold isMergeStep
      rw [prefProd_succ hk, hget, edgeSwap_mk]
      exact numCycles_mul_swap_merge hsc
    exact SimpleGraph.Adj.reachable ⟨hab, ⟨k, hk⟩, hk, hm, hget⟩

/-- Any connected finite graph on `V` has at least `Fintype.card V - 1` edges. -/
lemma card_edgeFin_ge_of_connected {G : SimpleGraph V} (hc : G.Connected) :
    Fintype.card V - 1 ≤ (edgeFin G).card := by
  obtain ⟨T, hTle, hTtree⟩ := hc.exists_isTree_le
  have h1 := hTtree.card_edgeFinset
  rw [← edgeFin_eq_edgeFinset] at h1
  have hsub : edgeFin T ⊆ edgeFin G := by
    intro e he
    rw [mem_edgeFin] at he ⊢
    exact SimpleGraph.edgeSet_mono hTle he
  have hle := Finset.card_le_card hsub
  omega

/-- **Merge-edge distinctness:**
In a genus-zero identity word `w` (length `2*(|V|-1)`) using all edges of a connected graph `G`,
all `|V|-1` merge steps use DISTINCT edges of `G`. -/
lemma merge_edges_distinct {G : SimpleGraph V} (hGc : G.Connected)
    {w : List (Sym2 V)}
    (hlen : w.length = 2 * (Fintype.card V - 1))
    (hsub : ∀ e ∈ w, e ∈ edgeFin G)
    (hsurj : ∀ e ∈ edgeFin G, e ∈ w)
    (hprod : wordProd w = 1) :
    Set.InjOn (fun t : Fin w.length => w[t.1])
      (Finset.univ.filter (isMergeStep w) : Set (Fin w.length)) := by
  have hnd : ∀ e ∈ w, ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet (mem_edgeFin.mp (hsub e he))
  obtain ⟨heq_ms, hsum_ms⟩ := card_merges_eq_splits hnd hprod
  have hm_card : (Finset.univ.filter (isMergeStep w)).card = Fintype.card V - 1 := by omega
  have hmc : (mergeGraph w w.length).Connected := by
    have : Nonempty V := hGc.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hGc.preconnected u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      have hmem : s(_, _) ∈ w := hsurj _ (mem_edgeFin.mpr hadj)
      exact (reachable_mergeGraph_of_mem hnd hmem).trans ih
  have hge : Fintype.card V - 1 ≤ (edgeFin (mergeGraph w w.length)).card :=
    card_edgeFin_ge_of_connected hmc
  set M := Finset.univ.filter (isMergeStep w)
  have hsub_img : edgeFin (mergeGraph w w.length) ⊆ M.image (fun t : Fin w.length => w[t.1]) := by
    intro e he
    rw [mem_edgeFin] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨_, t, _, hm, heq⟩ := he
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, heq⟩
  have hcard_le1 : (edgeFin (mergeGraph w w.length)).card ≤ (M.image (fun t : Fin w.length => w[t.1])).card :=
    Finset.card_le_card hsub_img
  have hcard_le2 : (M.image (fun t : Fin w.length => w[t.1])).card ≤ M.card :=
    Finset.card_image_le
  have hcard_eq : (M.image (fun t : Fin w.length => w[t.1])).card = M.card := by omega
  exact Finset.injOn_of_card_image_eq hcard_eq

/-- **Split-edge distinctness (by reversal):**
All `|V|-1` split steps of `w` ALSO use DISTINCT edges of `G`. -/
lemma split_edges_distinct {G : SimpleGraph V} (hGc : G.Connected)
    {w : List (Sym2 V)}
    (hlen : w.length = 2 * (Fintype.card V - 1))
    (hsub : ∀ e ∈ w, e ∈ edgeFin G)
    (hsurj : ∀ e ∈ edgeFin G, e ∈ w)
    (hprod : wordProd w = 1) :
    Set.InjOn (fun t : Fin w.length => w[t.1])
      (Finset.univ.filter (isSplitStep w) : Set (Fin w.length)) := by
  have hrev_len : w.reverse.length = 2 * (Fintype.card V - 1) := by simpa using hlen
  have hrev_sub : ∀ e ∈ w.reverse, e ∈ edgeFin G := fun e he => hsub e (List.mem_reverse.mp he)
  have hrev_surj : ∀ e ∈ edgeFin G, e ∈ w.reverse := fun e he => List.mem_reverse.mpr (hsurj e he)
  have hrev_prod : wordProd w.reverse = 1 := by rw [wordProd_reverse, hprod, inv_one]
  have hinj_rev := merge_edges_distinct hGc hrev_len hrev_sub hrev_surj hrev_prod
  -- `prefProd w.reverse s = prefProd w (w.length - s)`!
  have hpref_rev : ∀ s ≤ w.length, prefProd w.reverse s = prefProd w (w.length - s) := by
    intro s hs
    have hsplit : w = w.take (w.length - s) ++ w.drop (w.length - s) := (List.take_append_drop _ _).symm
    have hprod_split : prefProd w (w.length - s) * wordProd (w.drop (w.length - s)) = 1 := by
      unfold prefProd; rw [← wordProd_append, ← hsplit, hprod]
    have htake_rev : w.reverse.take s = (w.drop (w.length - s)).reverse := by
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      have his : i < s := by simp at h1; omega
      simp only [List.getElem_take, List.getElem_reverse, List.getElem_drop, List.length_drop]
      congr 1; omega
    unfold prefProd
    rw [htake_rev, wordProd_reverse]
    have hdrop_inv : wordProd (w.drop (w.length - s)) = (prefProd w (w.length - s))⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod_split
    rw [hdrop_inv, inv_inv]
    rfl
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
  let r₁ : Fin w.reverse.length := ⟨w.length - 1 - t₁.1, by simp; omega⟩
  let r₂ : Fin w.reverse.length := ⟨w.length - 1 - t₂.1, by simp; omega⟩
  have hr_merge : ∀ t : Fin w.length, isSplitStep w t →
      isMergeStep w.reverse ⟨w.length - 1 - t.1, by simp; omega⟩ := by
    intro t ht
    unfold isMergeStep
    have h1 : w.length - 1 - t.1 + 1 = w.length - t.1 := by omega
    have h2 : w.length - (w.length - t.1) = t.1 := by omega
    have h3 : w.length - (w.length - 1 - t.1) = t.1 + 1 := by omega
    rw [h1, hpref_rev (w.length - t.1) (by omega), hpref_rev (w.length - 1 - t.1) (by omega), h2, h3]
    exact ht.symm
  have hr1_mem : r₁ ∈ (Finset.univ.filter (isMergeStep w.reverse) : Set (Fin w.reverse.length)) := by
    simp [r₁, hr_merge t₁ ht₁]
  have hr2_mem : r₂ ∈ (Finset.univ.filter (isMergeStep w.reverse) : Set (Fin w.reverse.length)) := by
    simp [r₂, hr_merge t₂ ht₂]
  have hget_rev : ∀ t : Fin w.length,
      w.reverse[w.length - 1 - t.1]'(by simp; omega) = w[t.1] := by
    intro t
    rw [List.getElem_reverse]
    congr 1; omega
  have heq_r : r₁ = r₂ := hinj_rev hr1_mem hr2_mem (by dsimp only [r₁, r₂]; dsimp only at heq; rw [hget_rev t₁, hget_rev t₂, heq])
  have hval := congrArg Fin.val heq_r
  simp only [r₁, r₂] at hval
  exact Fin.ext (by omega)

/-- **Lemma 3 (Multiplicity profile on any unicyclic connected graph `G` with `|E(G)| = |V|`):**
Every genus-zero identity word `w` using all edges of `G` has **exact two** edges of multiplicity 1,
and all remaining `|V| - 2` edges of multiplicity 2. -/
lemma unicyclic_multiplicity_profile {G : SimpleGraph V} (hGc : G.Connected)
    (hEcard : (edgeFin G).card = Fintype.card V)
    {w : List (Sym2 V)}
    (hlen : w.length = 2 * (Fintype.card V - 1))
    (hsub : ∀ e ∈ w, e ∈ edgeFin G)
    (hsurj : ∀ e ∈ edgeFin G, e ∈ w)
    (hprod : wordProd w = 1) :
    ∃ e₁ e₂ : Sym2 V, e₁ ∈ edgeFin G ∧ e₂ ∈ edgeFin G ∧ e₁ ≠ e₂ ∧
      ∀ e ∈ edgeFin G, w.count e = if (e = e₁ ∨ e = e₂) then 1 else 2 := by
  have hnd : ∀ e ∈ w, ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet (mem_edgeFin.mp (hsub e he))
  obtain ⟨heq_ms, hsum_ms⟩ := card_merges_eq_splits hnd hprod
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hGc.nonempty
  set M := Finset.univ.filter (isMergeStep w)
  set S := Finset.univ.filter (isSplitStep w)
  have hMcard : M.card = Fintype.card V - 1 := by omega
  have hScard : S.card = Fintype.card V - 1 := by omega
  have hinjM := merge_edges_distinct hGc hlen hsub hsurj hprod
  have hinjS := split_edges_distinct hGc hlen hsub hsurj hprod
  set EM := M.image (fun t : Fin w.length => w[t.1])
  set ES := S.image (fun t : Fin w.length => w[t.1])
  have hEM_sub : EM ⊆ edgeFin G := by
    intro e he; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he; exact hsub _ (List.getElem_mem t.2)
  have hES_sub : ES ⊆ edgeFin G := by
    intro e he; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he; exact hsub _ (List.getElem_mem t.2)
  have hEM_card : EM.card = Fintype.card V - 1 := by
    rw [Finset.card_image_of_injOn hinjM, hMcard]
  have hES_card : ES.card = Fintype.card V - 1 := by
    rw [Finset.card_image_of_injOn hinjS, hScard]
  have hdiffM : ((edgeFin G) \ EM).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEM_sub, hEcard, hEM_card]; omega
  have hdiffS : ((edgeFin G) \ ES).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hES_sub, hEcard, hES_card]; omega
  obtain ⟨e₁, he₁_eq⟩ := Finset.card_eq_one.mp hdiffM
  obtain ⟨e₂, he₂_eq⟩ := Finset.card_eq_one.mp hdiffS
  have he₁_mem : e₁ ∈ edgeFin G ∧ e₁ ∉ EM := by
    have : e₁ ∈ (edgeFin G) \ EM := by rw [he₁_eq]; simp
    exact Finset.mem_sdiff.mp this
  have he₂_mem : e₂ ∈ edgeFin G ∧ e₂ ∉ ES := by
    have : e₂ ∈ (edgeFin G) \ ES := by rw [he₂_eq]; simp
    exact Finset.mem_sdiff.mp this
  have hmem_EM : ∀ e ∈ edgeFin G, e ∈ EM ↔ e ≠ e₁ := by
    intro e he
    constructor
    · intro hm heq; exact he₁_mem.2 (heq ▸ hm)
    · intro hne
      by_contra hnm
      have : e ∈ (edgeFin G) \ EM := Finset.mem_sdiff.mpr ⟨he, hnm⟩
      rw [he₁_eq, Finset.mem_singleton] at this
      exact hne this
  have hmem_ES : ∀ e ∈ edgeFin G, e ∈ ES ↔ e ≠ e₂ := by
    intro e he
    constructor
    · intro hm heq; exact he₂_mem.2 (heq ▸ hm)
    · intro hne
      by_contra hnm
      have : e ∈ (edgeFin G) \ ES := Finset.mem_sdiff.mpr ⟨he, hnm⟩
      rw [he₂_eq, Finset.mem_singleton] at this
      exact hne this
  -- Relate `w.count e` to `(M.filter (w[t] = e)).card + (S.filter (w[t] = e)).card`!
  have hcount_eq_card : ∀ (l : List (Sym2 V)) (e : Sym2 V),
      l.count e = (Finset.univ.filter (fun t : Fin l.length => l[t.1] = e)).card := by
    intro l e
    induction l with
    | nil => simp
    | cons hd tl iht =>
      rw [List.count_cons, iht, Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert,
        Finset.filter_map]
      have hmap : (Finset.map ⟨Fin.succ, Fin.succ_injective _⟩
          (Finset.univ.filter fun p : Fin tl.length => (hd :: tl)[(Fin.succ p).1] = e)).card =
          (Finset.univ.filter fun p : Fin tl.length => tl[p.1] = e).card := by
        rw [Finset.card_map]; congr 1
      by_cases hhd : hd = e
      · simp only [Fin.val_zero, List.getElem_cons_zero, hhd, ↓reduceIte, beq_self_eq_true]
        rw [Finset.card_insert_of_notMem (by simp)]; erw [hmap]
      · simp only [Fin.val_zero, List.getElem_cons_zero, hhd, ↓reduceIte, beq_iff_eq,
          if_neg (Ne.symm hhd)]
        erw [hmap]; omega
  have hdisjMS : Disjoint M S := by
    rw [Finset.disjoint_left]; intro t hm hs
    simp only [M, S, Finset.mem_filter, Finset.mem_univ, true_and] at hm hs
    rcases merge_or_split_of_not_isDiag hnd t with ⟨_, hns⟩ | ⟨_, hnm⟩
    · exact hns hs
    · exact hnm hm
  have hunionMS : M ∪ S = Finset.univ := by
    ext t; simp only [M, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases merge_or_split_of_not_isDiag hnd t with ⟨hm, _⟩ | ⟨hs, _⟩
    · exact Or.inl hm
    · exact Or.inr hs
  have hcount_formula : ∀ e ∈ edgeFin G,
      w.count e = (if e ≠ e₁ then 1 else 0) + (if e ≠ e₂ then 1 else 0) := by
    intro e he
    rw [hcount_eq_card w e, ← hunionMS, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisjMS.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hMpart : (M.filter (fun t : Fin w.length => w[t.1] = e)).card = if e ≠ e₁ then 1 else 0 := by
      by_cases hne : e ≠ e₁
      · rw [if_pos hne]
        have hmem : e ∈ EM := (hmem_EM e he).mpr hne
        obtain ⟨t₀, ht₀M, ht₀eq⟩ := Finset.mem_image.mp hmem
        have hsing : M.filter (fun t : Fin w.length => w[t.1] = e) = {t₀} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨htM, hteq⟩ => hinjM htM ht₀M (hteq.trans ht₀eq.symm),
            fun h => h ▸ ⟨ht₀M, ht₀eq⟩⟩
        rw [hsing, Finset.card_singleton]
      · rw [if_neg hne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t htM hteq
        exact hne ((hmem_EM e he).mp (Finset.mem_image.mpr ⟨t, htM, hteq⟩))
    have hSpart : (S.filter (fun t : Fin w.length => w[t.1] = e)).card = if e ≠ e₂ then 1 else 0 := by
      by_cases hne : e ≠ e₂
      · rw [if_pos hne]
        have hmem : e ∈ ES := (hmem_ES e he).mpr hne
        obtain ⟨t₀, ht₀S, ht₀eq⟩ := Finset.mem_image.mp hmem
        have hsing : S.filter (fun t : Fin w.length => w[t.1] = e) = {t₀} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨htS, hteq⟩ => hinjS htS ht₀S (hteq.trans ht₀eq.symm),
            fun h => h ▸ ⟨ht₀S, ht₀eq⟩⟩
        rw [hsing, Finset.card_singleton]
      · rw [if_neg hne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t htS hteq
        exact hne ((hmem_ES e he).mp (Finset.mem_image.mpr ⟨t, htS, hteq⟩))
    rw [hMpart, hSpart]
  have he12 : e₁ ≠ e₂ := by
    intro heq
    have hpos : 0 < w.count e₁ := List.count_pos_iff.mpr (hsurj e₁ he₁_mem.1)
    have hf := hcount_formula e₁ he₁_mem.1
    subst heq; simp at hf; omega
  refine ⟨e₁, e₂, he₁_mem.1, he₂_mem.1, he12, fun e he => ?_⟩
  rw [hcount_formula e he]
  by_cases h1 : e = e₁ <;> by_cases h2 : e = e₂ <;> simp_all

end MergeSplitSpanning

section Interleaving

/-- Interleave two lists `xs`, `ys` according to a boolean mask `mask` (`true` pulls from `xs`, `false` from `ys`). -/
def interleaveList {α : Type*} : List Bool → List α → List α → List α
  | [], _, _ => []
  | true :: m, x :: xs, ys => x :: interleaveList m xs ys
  | false :: m, xs, y :: ys => y :: interleaveList m xs ys
  | _, _, _ => []

lemma interleaveList_map_filter {α : Type*} (p : α → Bool) (w : List α) :
    interleaveList (w.map p) (w.filter p) (w.filter (fun x => !p x)) = w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases hpa : p a <;> simp [interleaveList, List.filter_cons, hpa, ih]

lemma interleaveList_props {α : Type*} (p : α → Bool) :
    ∀ (m : List Bool) (xs ys : List α),
      m.count true = xs.length → m.count false = ys.length →
      (∀ x ∈ xs, p x = true) → (∀ y ∈ ys, p y = false) →
      (interleaveList m xs ys).map p = m ∧
      (interleaveList m xs ys).filter p = xs ∧
      (interleaveList m xs ys).filter (fun z => !p z) = ys := by
  intro m
  induction m with
  | nil =>
    intro xs ys h1 h2 _ _
    cases xs <;> cases ys <;> simp_all [interleaveList]
  | cons b m ih =>
    intro xs ys h1 h2 hxs hys
    cases b with
    | true =>
      cases xs with
      | nil => simp at h1
      | cons x xs =>
        have hpx : p x = true := hxs x (List.mem_cons_self ..)
        obtain ⟨hm, hf1, hf2⟩ := ih xs ys (by simp at h1; omega) (by simp at h2; omega)
          (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hys
        simp [interleaveList, List.filter_cons, hpx, hm, hf1, hf2]
    | false =>
      cases ys with
      | nil => simp at h2
      | cons y ys =>
        have hpy : p y = false := hys y (List.mem_cons_self ..)
        obtain ⟨hm, hf1, hf2⟩ := ih xs ys (by simp at h1; omega) (by simp at h2; omega)
          hxs (fun z hz => hys z (List.mem_cons_of_mem _ hz))
        simp [interleaveList, List.filter_cons, hpy, hm, hf1, hf2]

/-- The set of boolean lists of length `n` with `k` `true`s has cardinality `n.choose k`. -/
noncomputable def boolMasks (n k : ℕ) : Finset (List Bool) :=
  (wordsOfLen ({true, false} : Finset Bool) n).filter fun m => m.count true = k

lemma card_boolMasks (n k : ℕ) : (boolMasks n k).card = n.choose k := by
  have hcard_pc : ((Finset.univ : Finset (Fin n)).powersetCard k).card = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_pc]
  refine Finset.card_bij (fun m _ => Finset.univ.filter fun i : Fin n =>
      if h : i.1 < m.length then m[i.1] = true else false) ?_ ?_ ?_
  · intro m hm
    simp only [boolMasks, Finset.mem_filter, mem_wordsOfLen] at hm
    obtain ⟨⟨hlen, _⟩, hcnt⟩ := hm
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    -- Count of `i : Fin n` with `m[i] = true` equals `m.count true`!
    have hcount_fin : ∀ (l : List Bool),
        (Finset.univ.filter fun i : Fin l.length => l[i.1] = true).card = l.count true := by
      intro l
      induction l with
      | nil => simp
      | cons b t iht =>
        rw [List.count_cons, Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert,
          Finset.filter_map]
        have hmap : (Finset.map ⟨Fin.succ, Fin.succ_injective _⟩
            (Finset.univ.filter fun p : Fin t.length => (b :: t)[(Fin.succ p).1] = true)).card =
            (Finset.univ.filter fun p : Fin t.length => t[p.1] = true).card := by
          rw [Finset.card_map]; congr 1
        cases b
        · simp only [Fin.val_zero, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte]
          erw [hmap]; simp [iht]
        · simp only [Fin.val_zero, List.getElem_cons_zero, ↓reduceIte, beq_self_eq_true]
          rw [Finset.card_insert_of_notMem (by simp)]; erw [hmap]; omega
    subst hlen
    have : (Finset.univ.filter fun i : Fin m.length =>
        if h : i.1 < m.length then m[i.1] = true else false) =
        (Finset.univ.filter fun i : Fin m.length => m[i.1] = true) := by
      ext i; simp [i.2]
    rw [this, hcount_fin, hcnt]
  · intro m₁ h1 m₂ h2 heq
    simp only [boolMasks, Finset.mem_filter, mem_wordsOfLen] at h1 h2
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    have hmem := Finset.ext_iff.mp heq ⟨i, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hi1, dif_pos hi2] at hmem
    cases hb1 : m₁[i] <;> cases hb2 : m₂[i] <;> simp_all
  · intro I hI
    rw [Finset.mem_powersetCard] at hI
    let m : List Bool := List.ofFn (fun i : Fin n => decide (i ∈ I))
    have hmlen : m.length = n := by simp [m]
    have hm_cnt : m.count true = k := by
      have hcount_ofFn : ∀ (r : ℕ) (f : Fin r → Bool),
          (List.ofFn f).count true = (Finset.univ.filter fun i : Fin r => f i = true).card := by
        intro r
        induction r with
        | zero => intro f; simp
        | succ r ihr =>
          intro f
          rw [List.ofFn_succ, List.count_cons, ihr, Fin.univ_succ, Finset.cons_eq_insert,
            Finset.filter_insert, Finset.filter_map]
          have hmap : (Finset.map ⟨Fin.succ, Fin.succ_injective _⟩
              (Finset.univ.filter fun p : Fin r => f (Fin.succ p) = true)).card =
              (Finset.univ.filter fun p : Fin r => f p.succ = true).card := by
            rw [Finset.card_map]
          cases hf0 : f 0
          · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]; erw [hmap]; simp
          · simp only [↓reduceIte, beq_self_eq_true]
            rw [Finset.card_insert_of_notMem (by simp)]; erw [hmap]
      rw [hcount_ofFn]
      have : (Finset.univ.filter fun i : Fin n => decide (i ∈ I) = true) = I := by
        ext i; simp
      rw [this, hI.2]
    refine ⟨m, ?_, ?_⟩
    · simp only [boolMasks, Finset.mem_filter, mem_wordsOfLen]
      exact ⟨⟨hmlen, fun b _ => by cases b <;> simp⟩, hm_cnt⟩
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos (show i.1 < m.length by omega)]
      simp [m]

/-- Commuting filter lemma for `wordProd`: if every `p`-edge commutes with every `!p`-edge in `w`,
then `wordProd w = wordProd (w.filter p) * wordProd (w.filter (!p ·))`. -/
lemma wordProd_eq_mul_filter {V : Type*} [DecidableEq V] (p : Sym2 V → Bool) (w : List (Sym2 V))
    (hcomm : ∀ e₁ ∈ w, ∀ e₂ ∈ w, p e₁ = true → p e₂ = false →
      edgeSwap e₁ * edgeSwap e₂ = edgeSwap e₂ * edgeSwap e₁) :
    wordProd w = wordProd (w.filter p) * wordProd (w.filter (fun e => !p e)) := by
  induction w with
  | nil => simp
  | cons e t ih =>
    have iht := ih (fun e₁ h1 e₂ h2 => hcomm e₁ (List.mem_cons_of_mem _ h1) e₂ (List.mem_cons_of_mem _ h2))
    cases hpe : p e
    · -- `p e = false`: `e` commutes with every element of `t.filter p`!
      simp only [wordProd_cons, List.filter_cons, hpe, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, iht]
      have hct : edgeSwap e * wordProd (t.filter p) = wordProd (t.filter p) * edgeSwap e := by
        have hsub_comm : ∀ u : List (Sym2 V),
            (∀ g ∈ u, edgeSwap e * edgeSwap g = edgeSwap g * edgeSwap e) →
            edgeSwap e * wordProd u = wordProd u * edgeSwap e := by
          intro u hu
          induction u with
          | nil => simp
          | cons g r ihr =>
            simp only [wordProd_cons]
            rw [← mul_assoc, hu g (List.mem_cons_self ..), mul_assoc,
              ihr (fun g' hg' => hu g' (List.mem_cons_of_mem _ hg')), ← mul_assoc]
        apply hsub_comm
        intro g hg
        rw [List.mem_filter] at hg
        exact (hcomm g (List.mem_cons_of_mem _ hg.1) e (List.mem_cons_self ..) hg.2 hpe).symm
      rw [← mul_assoc, hct, mul_assoc]
    · simp only [wordProd_cons, List.filter_cons, hpe, ↓reduceIte, Bool.not_true,
        Bool.false_eq_true, iht, mul_assoc]

end Interleaving

section PathWords

/-- Standard path edge `s(r, r+1)` in `Fin v` for `r + 1 < v`. -/
def pathEdge (v : ℕ) (r : ℕ) (hr : r + 1 < v) : Sym2 (Fin v) :=
  s(⟨r, by omega⟩, ⟨r + 1, hr⟩)

lemma pathEdge_inj {v r₁ r₂ : ℕ} (h1 : r₁ + 1 < v) (h2 : r₂ + 1 < v)
    (heq : pathEdge v r₁ h1 = pathEdge v r₂ h2) : r₁ = r₂ := by
  simp only [pathEdge, Sym2.eq_iff, Fin.mk.injEq] at heq
  omega

/-- The ordered list of path edges `[pathEdge lo, ..., pathEdge (hi - 1)]` on `[lo, hi]`. -/
def ascPathWord (v : ℕ) (lo hi : ℕ) (hhi : hi < v) : List (Sym2 (Fin v)) :=
  (List.range (hi - lo)).attach.map fun ⟨k, hk⟩ =>
    pathEdge v (lo + k) (by rw [List.mem_range] at hk; omega)

lemma ascPathWord_eq_nil {v lo hi : ℕ} (hhi : hi < v) (h : hi ≤ lo) :
    ascPathWord v lo hi hhi = [] := by
  have : hi - lo = 0 := by omega
  simp [ascPathWord, this]

lemma ascPathWord_succ {v lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi + 1 < v) :
    ascPathWord v lo (hi + 1) hhi =
      ascPathWord v lo hi (by omega) ++ [pathEdge v hi hhi] := by
  have hsub : hi + 1 - lo = (hi - lo) + 1 := by omega
  apply List.ext_getElem
  · simp [ascPathWord, hsub]
  · intro i h1 h2
    simp only [ascPathWord, List.length_map, List.length_attach, List.length_range] at h1
    by_cases hilt : i < hi - lo
    · rw [List.getElem_append_left (by simpa [ascPathWord] using hilt)]
      simp [ascPathWord, pathEdge]
    · have hi_eq : i = hi - lo := by omega
      rw [List.getElem_append_right (by simpa [ascPathWord] using (le_of_not_gt hilt))]
      simp only [ascPathWord, List.length_map, List.length_attach, List.length_range, hi_eq,
        Nat.sub_self, List.getElem_singleton, List.getElem_map, List.getElem_attach,
        List.getElem_range]
      simp only [pathEdge, Sym2.eq_iff]; left
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩

lemma wordProd_ascPathWord_apply_hi {v lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < v) :
    wordProd (ascPathWord v lo hi hhi) ⟨hi, hhi⟩ = ⟨lo, by omega⟩ := by
  induction hi with
  | zero =>
    have hlo0 : lo = 0 := by omega
    subst hlo0
    simp [ascPathWord_eq_nil]
  | succ hi ih =>
    by_cases hle : lo ≤ hi
    · rw [ascPathWord_succ hle hhi, wordProd_append, wordProd_cons, wordProd_nil, mul_one,
        Equiv.Perm.mul_apply, pathEdge, edgeSwap_mk, Equiv.swap_apply_right]
      exact ih hle (by omega)
    · have heq : lo = hi + 1 := by omega
      subst heq
      simp [ascPathWord_eq_nil]

lemma wordProd_ascPathWord_mul_reverse {v lo hi : ℕ} (hhi : hi < v) :
    wordProd (ascPathWord v lo hi hhi) * wordProd (ascPathWord v lo hi hhi).reverse = 1 := by
  rw [wordProd_reverse, mul_inv_cancel]

lemma mem_ascPathWord_iff {v lo hi : ℕ} (hhi : hi < v) (e : Sym2 (Fin v)) :
    e ∈ ascPathWord v lo hi hhi ↔
      ∃ (r : ℕ) (hr : r + 1 < v), lo ≤ r ∧ r < hi ∧ e = pathEdge v r hr := by
  simp only [ascPathWord, List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨lo + k, by omega, by omega, by omega, rfl⟩
  · rintro ⟨r, hr, h1, h2, rfl⟩
    exact ⟨r - lo, by omega, by simp only [pathEdge, Sym2.eq_iff]; left; exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩⟩

lemma count_ascPathWord {v lo hi : ℕ} (hhi : hi < v) (r : ℕ) (hr : r + 1 < v) :
    (ascPathWord v lo hi hhi).count (pathEdge v r hr) = if lo ≤ r ∧ r < hi then 1 else 0 := by
  have hnodup : (ascPathWord v lo hi hhi).Nodup := by
    unfold ascPathWord
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr List.nodup_range)]
    rintro ⟨k₁, h1⟩ _ ⟨k₂, h2⟩ _ heq
    have h1' : k₁ < hi - lo := List.mem_range.mp h1
    have h2' : k₂ < hi - lo := List.mem_range.mp h2
    have hkeq : lo + k₁ = lo + k₂ := pathEdge_inj (by omega) (by omega) heq
    exact Subtype.ext (by dsimp only; omega)
  by_cases h : lo ≤ r ∧ r < hi
  · rw [if_pos h, List.Nodup.count hnodup, if_pos ((mem_ascPathWord_iff hhi _).mpr ⟨r, hr, h.1, h.2, rfl⟩)]
  · rw [if_neg h, List.count_eq_zero]
    intro hm
    obtain ⟨r', hr', h1, h2, heq⟩ := (mem_ascPathWord_iff hhi _).mp hm
    have := pathEdge_inj hr hr' heq
    omega

/-- **Cut lemma on a path:** if a word `w` in path edges omits `pathEdge r`, then `wordProd w`
preserves `{x : Fin v | x.1 ≤ r}`. -/
lemma path_word_preserves_cut {v r : ℕ} (hr : r + 1 < v) {w : List (Sym2 (Fin v))}
    (hsub : ∀ e ∈ w, ∃ (j : ℕ) (hj : j + 1 < v), j ≠ r ∧ e = pathEdge v j hj) :
    ∀ x : Fin v, x.1 ≤ r ↔ (wordProd w x).1 ≤ r := by
  refine wordProd_preserves_set (S := {x : Fin v | x.1 ≤ r}) ?_
  intro e he a b hab
  obtain ⟨j, hj, hjne, heq⟩ := hsub e he
  rw [heq] at hab
  simp only [pathEdge, Sym2.eq_iff] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Set.mem_setOf_eq] <;> constructor <;> intro h <;> omega

/-- **Lemma 4 (Unique single-use path word):**
If `w` uses each edge `pathEdge lo, ..., pathEdge (hi - 1)` ONCE (and no other edges)
and satisfies `wordProd w ⟨hi, _⟩ = ⟨lo, _⟩`, then `w = ascPathWord v lo hi hhi`. -/
lemma unique_single_use_path_word {v : ℕ} :
    ∀ d : ℕ, ∀ lo hi (hhi : hi < v), hi - lo = d → (hlo : lo ≤ hi) →
      ∀ w : List (Sym2 (Fin v)),
        (∀ e, w.count e =
          if ∃ (r : ℕ) (hr : r + 1 < v), lo ≤ r ∧ r < hi ∧ e = pathEdge v r hr then 1 else 0) →
        wordProd w ⟨hi, hhi⟩ = ⟨lo, by omega⟩ →
        w = ascPathWord v lo hi hhi := by
  intro d
  induction d with
  | zero =>
    intro lo hi hhi hd hlo w hcnt _
    have heq : lo = hi := by omega
    subst heq
    rw [ascPathWord_eq_nil hhi le_rfl]
    cases w with
    | nil => rfl
    | cons e t =>
      have h0 := hcnt e
      have hfalse : ¬ ∃ (r : ℕ) (_ : r + 1 < v), lo ≤ r ∧ r < lo ∧ e = pathEdge v r ‹_› := by
        rintro ⟨r, _, h1, h2, _⟩; omega
      rw [if_neg hfalse, List.count_cons_self] at h0; omega
  | succ d ih =>
    intro lo hi hhi hd hlo w hcnt hmap
    have hhi_pos : 1 ≤ hi := by omega
    set hi' := hi - 1
    have hhi_eq : hi = hi' + 1 := by omega
    have hhi'_lt : hi' + 1 < v := by omega
    set eLast := pathEdge v hi' hhi'_lt
    have hc_last : w.count eLast = 1 := by
      rw [hcnt eLast, if_pos ⟨hi', hhi'_lt, by omega, by omega, rfl⟩]
    obtain ⟨w₁, w₂, hw_eq, hnot1, hnot2⟩ := split_of_count_eq_one hc_last
    -- Every edge in `w₁` or `w₂` is `pathEdge r` with `lo ≤ r < hi'`!
    have hsub_12 : ∀ e ∈ w₁ ++ w₂, ∃ (r : ℕ) (hr : r + 1 < v), lo ≤ r ∧ r < hi' ∧ e = pathEdge v r hr := by
      intro e he
      have hpos : 0 < w.count e := List.count_pos_iff.mpr (by rw [hw_eq]; simp at he ⊢; tauto)
      have hcond : ∃ (r : ℕ) (hr : r + 1 < v), lo ≤ r ∧ r < hi ∧ e = pathEdge v r hr := by
        by_contra hnot
        have := hcnt e; rw [if_neg hnot] at this; omega
      obtain ⟨r, hr, h1, h2, rfl⟩ := hcond
      have hne : r ≠ hi' := by
        intro hr_eq
        have he_eq : pathEdge v r hr = eLast := by subst hr_eq; rfl
        rw [List.mem_append] at he
        rcases he with h | h
        · exact hnot1 (he_eq ▸ h)
        · exact hnot2 (he_eq ▸ h)
      exact ⟨r, hr, h1, by omega, rfl⟩
    -- Notice `w₂` must be EMPTY! Why?
    -- Every edge in `w₂` has `r < hi'`, so `⟨hi, hhi⟩ ∉ e`, so `wordProd w₂ ⟨hi, hhi⟩ = ⟨hi, hhi⟩`.
    -- Then `edgeSwap eLast ⟨hi, hhi⟩ = ⟨hi', _⟩`, so `wordProd w₁ ⟨hi', _⟩ = ⟨lo, _⟩`!
    -- Therefore EVERY edge `pathEdge r` (`lo ≤ r < hi'`) MUST appear in `w₁` (by `path_word_preserves_cut`),
    -- so `w₂` contains NO edges, hence `w₂ = []`!
    have hfix2 : wordProd w₂ ⟨hi, hhi⟩ = ⟨hi, hhi⟩ := by
      apply wordProd_apply_of_not_mem
      intro e he
      obtain ⟨r, hr, _, h2, rfl⟩ := hsub_12 e (List.mem_append_right w₁ he)
      simp only [pathEdge, Sym2.mem_iff, Fin.mk.injEq, not_or]; omega
    have hmap1 : wordProd w₁ ⟨hi', by omega⟩ = ⟨lo, by omega⟩ := by
      rw [hw_eq, wordProd_append, wordProd_append, wordProd_cons, wordProd_nil, mul_one] at hmap
      simp only [Equiv.Perm.mul_apply, hfix2, eLast, pathEdge, edgeSwap_mk] at hmap
      have hsw : Equiv.swap (⟨hi', by omega⟩ : Fin v) ⟨hi' + 1, hhi'_lt⟩ ⟨hi, hhi⟩ = ⟨hi', by omega⟩ := by
        have hmk : (⟨hi, hhi⟩ : Fin v) = ⟨hi' + 1, hhi'_lt⟩ := Fin.ext hhi_eq
        rw [hmk, Equiv.swap_apply_right]
      rwa [hsw] at hmap
    have hmem1 : ∀ r (hr : r + 1 < v), lo ≤ r → r < hi' → pathEdge v r hr ∈ w₁ := by
      intro r hr h1 h2
      by_contra hnm
      have hpres := path_word_preserves_cut hr (w := w₁) (fun e he => by
        obtain ⟨j, hj, _, _, rfl⟩ := hsub_12 e (List.mem_append_left w₂ he)
        exact ⟨j, hj, fun h => hnm (by subst h; exact he), rfl⟩) ⟨hi', by omega⟩
      rw [hmap1] at hpres
      simp at hpres; omega
    have hw2_nil : w₂ = [] := by
      cases w₂ with
      | nil => rfl
      | cons e t =>
        obtain ⟨r, hr, h1, h2, rfl⟩ := hsub_12 e (by simp)
        have h1_mem := hmem1 r hr h1 h2
        have htot := hcnt (pathEdge v r hr)
        rw [if_pos ⟨r, hr, h1, by omega, rfl⟩, hw_eq] at htot
        simp only [List.count_append, List.count_cons_self] at htot
        have hp1 : 0 < w₁.count (pathEdge v r hr) := List.count_pos_iff.mpr h1_mem
        omega
    subst hw2_nil
    have hcnt1 : ∀ e, w₁.count e =
        if ∃ (r : ℕ) (hr : r + 1 < v), lo ≤ r ∧ r < hi' ∧ e = pathEdge v r hr then 1 else 0 := by
      intro e
      by_cases hcond : ∃ (r : ℕ) (hr : r + 1 < v), lo ≤ r ∧ r < hi' ∧ e = pathEdge v r hr
      · rw [if_pos hcond]
        obtain ⟨r, hr, h1, h2, rfl⟩ := hcond
        have htot := hcnt (pathEdge v r hr)
        have hne : pathEdge v r hr ≠ eLast := fun h => by
          have := pathEdge_inj hr hhi'_lt h; omega
        rw [if_pos ⟨r, hr, h1, by omega, rfl⟩, hw_eq] at htot
        simp only [List.count_append, List.count_singleton, beq_iff_eq, if_neg hne.symm,
          List.count_nil] at htot
        omega
      · rw [if_neg hcond, List.count_eq_zero]
        intro hm
        exact hcond (hsub_12 e (List.mem_append_left [] hm))
    have hw1_eq := ih lo hi' (by omega) (by omega) (by omega) w₁ hcnt1 hmap1
    have hhi_cast : ascPathWord v lo hi hhi = ascPathWord v lo (hi' + 1) hhi'_lt := by
      congr 1
    rw [hw_eq, List.append_nil, hw1_eq, hhi_cast, ascPathWord_succ (by omega) hhi'_lt]

/-- Mirror version: unique word using each `pathEdge lo, ..., pathEdge (hi - 1)` ONCE mapping `lo ↦ hi`
is `(ascPathWord v lo hi hhi).reverse`. -/
lemma unique_single_use_path_word_rev {v lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < v)
    {w : List (Sym2 (Fin v))}
    (hcnt : ∀ e, w.count e =
      if ∃ (r : ℕ) (hr : r + 1 < v), lo ≤ r ∧ r < hi ∧ e = pathEdge v r hr then 1 else 0)
    (hmap : wordProd w ⟨lo, by omega⟩ = ⟨hi, hhi⟩) :
    w = (ascPathWord v lo hi hhi).reverse := by
  have hrev_cnt : ∀ e, w.reverse.count e =
      if ∃ (r : ℕ) (hr : r + 1 < v), lo ≤ r ∧ r < hi ∧ e = pathEdge v r hr then 1 else 0 := by
    intro e; rw [List.count_reverse]; exact hcnt e
  have hrev_map : wordProd w.reverse ⟨hi, hhi⟩ = ⟨lo, by omega⟩ := by
    rw [wordProd_reverse]
    apply (wordProd w).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hmap]
  have heq := unique_single_use_path_word (hi - lo) lo hi hhi rfl hlo w.reverse hrev_cnt hrev_map
  have := congrArg List.reverse heq
  simpa using this

end PathWords

section CyclesConjecture1ii

/-- The cycle graph `C_v` on `Fin v` (`v ≥ 3`). -/
def cycleGraph (v : ℕ) : SimpleGraph (Fin v) where
  Adj x y := x ≠ y ∧ ((x.1 + 1) % v = y.1 ∨ (y.1 + 1) % v = x.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The `r`-th edge of `C_v`: `s(r, (r + 1) % v)`. -/
def cycleEdge (v : ℕ) (hv : 3 ≤ v) (r : Fin v) : Sym2 (Fin v) :=
  s(r, ⟨(r.1 + 1) % v, Nat.mod_lt _ (by omega)⟩)

lemma cycleEdge_mem_edgeFin {v : ℕ} (hv : 3 ≤ v) (r : Fin v) :
    cycleEdge v hv r ∈ edgeFin (cycleGraph v) := by
  rw [mem_edgeFin]
  refine ⟨?_, Or.inl rfl⟩
  intro heq
  have hval := congrArg Fin.val heq
  simp only at hval
  by_cases hr : r.1 + 1 < v
  · rw [Nat.mod_eq_of_lt hr] at hval; omega
  · have hr' : r.1 + 1 = v := by omega
    rw [hr', Nat.mod_self] at hval; omega

lemma cycleEdge_injective {v : ℕ} (hv : 3 ≤ v) : Function.Injective (cycleEdge v hv) := by
  intro r₁ r₂ heq
  simp only [cycleEdge, Sym2.eq_iff, Fin.ext_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext h1
  · exfalso
    by_cases hr1 : r₁.1 + 1 < v <;> by_cases hr2 : r₂.1 + 1 < v
    · rw [Nat.mod_eq_of_lt hr1] at h2; rw [Nat.mod_eq_of_lt hr2] at h1; omega
    · have : r₂.1 + 1 = v := by omega
      rw [this, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt hr1] at h2; omega
    · have : r₁.1 + 1 = v := by omega
      rw [this, Nat.mod_self] at h2; rw [Nat.mod_eq_of_lt hr2] at h1; omega
    · have : r₁.1 + 1 = v := by omega
      have : r₂.1 + 1 = v := by omega
      rw [this, Nat.mod_self] at h1; omega

lemma edgeFin_cycleGraph {v : ℕ} (hv : 3 ≤ v) :
    edgeFin (cycleGraph v) = Finset.univ.image (cycleEdge v hv) := by
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro he
    rw [mem_edgeFin] at he
    induction e using Sym2.ind with
    | _ x y =>
      rcases he with ⟨_, h1 | h2⟩
      · refine ⟨x, ?_⟩
        simp only [cycleEdge, Sym2.eq_iff]; left
        exact ⟨trivial, Fin.ext h1⟩
      · refine ⟨y, ?_⟩
        simp only [cycleEdge, Sym2.eq_iff]; right
        exact ⟨trivial, Fin.ext h2⟩
  · rintro ⟨r, rfl⟩
    exact cycleEdge_mem_edgeFin hv r

lemma card_edgeFin_cycleGraph {v : ℕ} (hv : 3 ≤ v) :
    (edgeFin (cycleGraph v)).card = v := by
  rw [edgeFin_cycleGraph hv, Finset.card_image_of_injective _ (cycleEdge_injective hv),
    Finset.card_univ, Fintype.card_fin]

lemma cycleGraph_connected {v : ℕ} (hv : 3 ≤ v) : (cycleGraph v).Connected := by
  have h0 : ∀ k (hk : k < v), (cycleGraph v).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (cycleGraph v).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        refine ⟨by intro h; simp at h, Or.inl ?_⟩
        exact Nat.mod_eq_of_lt hk
      exact (ih (by omega)).trans hadj.reachable
  haveI : Nonempty (Fin v) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun x y => (h0 x.1 x.2).symm.trans (h0 y.1 y.2)⟩

/-- Conjugation of `wordProd` under relabeling vertices by a permutation `σ : Equiv.Perm V`. -/
lemma wordProd_map_sym2 {V : Type*} [DecidableEq V] (σ : Equiv.Perm V) (w : List (Sym2 V)) :
    wordProd (w.map (Sym2.map σ)) = σ * wordProd w * σ⁻¹ := by
  induction w with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons, wordProd_cons, ih]
    have hconj : edgeSwap (Sym2.map σ e) = σ * edgeSwap e * σ⁻¹ := by
      induction e using Sym2.ind with
      | _ a b =>
        change edgeSwap s(σ a, σ b) = σ * edgeSwap s(a, b) * σ⁻¹; rw [edgeSwap_mk, edgeSwap_mk]
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases h1 : x = σ a
        · subst h1; simp
        · by_cases h2 : x = σ b
          · subst h2; simp
          · have hinv : σ (σ⁻¹ x) = x := by
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
            have h1' : σ⁻¹ x ≠ a := fun h => h1 (by rw [← h, hinv])
            have h2' : σ⁻¹ x ≠ b := fun h => h2 (by rw [← h, hinv])
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2', hinv]
    rw [hconj]; group

/-- Cyclic rotation permutation on `Fin v`: `k ↦ (k + shift) % v`. -/
def rotPerm (v : ℕ) (hv : 3 ≤ v) (shift : ℕ) : Equiv.Perm (Fin v) where
  toFun k := ⟨(k.1 + shift) % v, Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.1 + (v - shift % v)) % v, Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    apply Fin.ext; dsimp only
    have h1 : (k.1 + shift) % v + (v - shift % v) ≡ k.1 + (shift % v + (v - shift % v)) [MOD v] := by
      have : (k.1 + shift) % v ≡ k.1 + shift % v [MOD v] := by
        rw [Nat.ModEq, Nat.mod_mod]; exact Nat.ModEq.add_left k.1 (Nat.mod_modEq shift v).symm
      simpa [add_assoc] using this.add_right (v - shift % v)
    have h2 : shift % v + (v - shift % v) = v := by have := Nat.mod_lt shift (by omega : 0 < v); omega
    rw [Nat.ModEq] at h1
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  right_inv k := by
    apply Fin.ext; dsimp only
    have h1 : (k.1 + (v - shift % v)) % v + shift ≡ k.1 + ((v - shift % v) + shift % v) [MOD v] := by
      have ha : (k.1 + (v - shift % v)) % v ≡ k.1 + (v - shift % v) [MOD v] := Nat.mod_modEq _ _
      have hb : shift ≡ shift % v [MOD v] := (Nat.mod_modEq shift v).symm
      simpa [add_assoc] using ha.add hb
    have h2 : (v - shift % v) + shift % v = v := by have := Nat.mod_lt shift (by omega : 0 < v); omega
    rw [Nat.ModEq] at h1
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]

/-- The set of genus-zero identity words on `C_v` (as lists of length `2*(v-1)`). -/
noncomputable def cycleWords (v : ℕ) : Finset (List (Sym2 (Fin v))) :=
  (wordsOfLen (edgeFin (cycleGraph v)) (2 * (v - 1))).filter fun w =>
    (∀ e ∈ edgeFin (cycleGraph v), e ∈ w) ∧ wordProd w = 1

/-- The set of path edges `{pathEdge 0, ..., pathEdge (v - 2)}`. -/
noncomputable def pathEdgeSet (v : ℕ) (hv : 3 ≤ v) : Finset (Sym2 (Fin v)) :=
  Finset.univ.image fun r : Fin (v - 1) => pathEdge v r.1 (by omega)

/-- The set of path words of length `2 * v - 3` using every path edge with product `swap 0 (v - 1)`. -/
noncomputable def pathWords (v : ℕ) (hv : 3 ≤ v) : Finset (List (Sym2 (Fin v))) :=
  (wordsOfLen (pathEdgeSet v hv) (2 * v - 3)).filter fun u =>
    (∀ e ∈ pathEdgeSet v hv, e ∈ u) ∧
    wordProd u = Equiv.swap ⟨0, by omega⟩ ⟨v - 1, by omega⟩

lemma pathEdge_mem_cycleGraph {v : ℕ} (hv : 3 ≤ v) (r : Fin (v - 1)) :
    pathEdge v r.1 (by omega) = cycleEdge v hv ⟨r.1, by omega⟩ := by
  simp only [pathEdge, cycleEdge, Sym2.eq_iff]
  left; refine ⟨trivial, Fin.ext ?_⟩
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- `Sym2.map (rotPerm v hv (r + 1))` maps `s(0, v-1)` to `cycleEdge v hv r` and `pathEdgeSet` to `(edgeFin (cycleGraph v)).erase (cycleEdge v hv r)`. -/
lemma rotPerm_maps_end_edge {v : ℕ} (hv : 3 ≤ v) (r : Fin v) :
    Sym2.map (rotPerm v hv (r.1 + 1)) s(⟨0, by omega⟩, ⟨v - 1, by omega⟩) = cycleEdge v hv r := by
  change s(rotPerm v hv (r.1 + 1) ⟨0, by omega⟩, rotPerm v hv (r.1 + 1) ⟨v - 1, by omega⟩) = cycleEdge v hv r; simp only [rotPerm, Equiv.coe_fn_mk, cycleEdge, Sym2.eq_iff]
  right
  constructor
  · apply Fin.ext; dsimp only; rw [zero_add]
  · apply Fin.ext; dsimp only
    have : v - 1 + (r.1 + 1) = r.1 + v := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]

lemma rotPerm_maps_pathEdge {v : ℕ} (hv : 3 ≤ v) (r : Fin v) (j : Fin (v - 1)) :
    Sym2.map (rotPerm v hv (r.1 + 1)) (pathEdge v j.1 (by omega)) =
      cycleEdge v hv ⟨(j.1 + (r.1 + 1)) % v, Nat.mod_lt _ (by omega)⟩ := by
  change s(rotPerm v hv (r.1 + 1) ⟨j.1, by omega⟩, rotPerm v hv (r.1 + 1) ⟨j.1 + 1, by omega⟩) = cycleEdge v hv ⟨(j.1 + (r.1 + 1)) % v, Nat.mod_lt _ (by omega)⟩; simp only [rotPerm, Equiv.coe_fn_mk, cycleEdge, Sym2.eq_iff]
  left
  refine ⟨trivial, Fin.ext ?_⟩
  dsimp only
  have h1 : (j.1 + (r.1 + 1)) % v + 1 ≡ j.1 + 1 + (r.1 + 1) [MOD v] := by
    have := (Nat.mod_modEq (j.1 + (r.1 + 1)) v).add_right 1
    simpa [add_assoc, add_comm, add_left_comm] using this
  exact h1.symm

lemma rotPerm_maps_pathEdgeSet {v : ℕ} (hv : 3 ≤ v) (r : Fin v) :
    (pathEdgeSet v hv).image (Sym2.map (rotPerm v hv (r.1 + 1))) =
      (edgeFin (cycleGraph v)).erase (cycleEdge v hv r) := by
  ext e
  simp only [Finset.mem_image, pathEdgeSet, Finset.mem_univ, true_and, Finset.mem_erase,
    edgeFin_cycleGraph hv]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [rotPerm_maps_pathEdge]
    refine ⟨?_, ⟨⟨(j.1 + (r.1 + 1)) % v, Nat.mod_lt _ (by omega)⟩, rfl⟩⟩
    intro heq
    have hval := congrArg Fin.val (cycleEdge_injective hv heq)
    dsimp only at hval
    have hmod : (j.1 + (r.1 + 1)) % v = r.1 := hval
    -- Impossible because `1 ≤ j.1 + 1 ≤ v - 1`!
    by_cases hlt : j.1 + r.1 + 1 < v
    · have : (j.1 + (r.1 + 1)) % v = j.1 + r.1 + 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have : (j.1 + (r.1 + 1)) % v = j.1 + r.1 + 1 - v := by
        have hlt2 : j.1 + r.1 + 1 - v < v := by omega
        have heq_add : j.1 + (r.1 + 1) = (j.1 + r.1 + 1 - v) + v := by omega
        rw [heq_add, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      omega
  · rintro ⟨hne, s, rfl⟩
    have hsr : s ≠ r := fun h => hne (by rw [h])
    let jval := (s.1 + v - (r.1 + 1)) % v
    have hjlt : jval < v - 1 := by
      have h1 : jval < v := Nat.mod_lt _ (by omega)
      have hne_last : jval ≠ v - 1 := by
        intro hlast
        have hmod : (s.1 + v - (r.1 + 1)) % v = v - 1 := hlast
        -- Then `s.1 ≡ r.1 [MOD v]`, so `s = r`, contradiction!
        have hadd : (s.1 + v - (r.1 + 1)) + (r.1 + 1) = s.1 + v := by omega
        have hcongr : (s.1 + v - (r.1 + 1)) % v + (r.1 + 1) ≡ s.1 + v [MOD v] := by
          have h0 := (Nat.mod_modEq (s.1 + v - (r.1 + 1)) v).add_right (r.1 + 1)
          rwa [hadd] at h0
        rw [hmod] at hcongr
        have hl : v - 1 + (r.1 + 1) = r.1 + v := by omega
        rw [hl, Nat.ModEq, Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt s.2] at hcongr
        exact hsr (Fin.ext hcongr.symm)
      omega
    refine ⟨pathEdge v jval (by omega), ⟨⟨jval, hjlt⟩, rfl⟩, ?_⟩
    have hrm := rotPerm_maps_pathEdge hv r ⟨jval, hjlt⟩
    dsimp only at hrm
    rw [hrm]
    congr 1; apply Fin.ext; dsimp only
    have hadd : (s.1 + v - (r.1 + 1)) + (r.1 + 1) = s.1 + v := by omega
    have hcongr : jval + (r.1 + 1) ≡ (s.1 + v - (r.1 + 1)) + (r.1 + 1) [MOD v] :=
      (Nat.mod_modEq (s.1 + v - (r.1 + 1)) v).add_right (r.1 + 1)
    rw [hadd, Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt s.2] at hcongr
    exact hcongr

/-- **Step 2 (Double-counting reduction):**
`(cycleWords v).card = v * (v - 1) * (pathWords v hv).card`. -/
lemma card_cycleWords_eq {v : ℕ} (hv : 3 ≤ v) :
    (cycleWords v).card = v * (v - 1) * (pathWords v hv).card := by
  let L := 2 * (v - 1)
  have hL_pos : 0 < L := by omega
  -- Consider the Finset of marked pairs `(w, i)` where `w ∈ cycleWords v` and `w[i]` has count 1 in `w`.
  let Pairs : Finset (List (Sym2 (Fin v)) × Fin L) :=
    ((cycleWords v) ×ˢ (Finset.univ : Finset (Fin L))).filter fun p =>
      if h : p.2.1 < p.1.length then p.1.count p.1[p.2.1] = 1 else false
  -- (A) `Pairs.card = 2 * (cycleWords v).card`!
  have hPairs_left : Pairs.card = 2 * (cycleWords v).card := by
    have hpart : Pairs = (cycleWords v).biUnion fun w =>
        (Finset.univ.filter fun i : Fin L =>
          if h : i.1 < w.length then w.count w[i.1] = 1 else false).image (fun i => (w, i)) := by
      ext ⟨w, i⟩
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq, true_and]
      constructor
      · intro ⟨hw, h1⟩; exact ⟨w, hw, i, h1, rfl, rfl⟩
      · rintro ⟨w', hw', i', h1, rfl, rfl⟩; exact ⟨hw', h1⟩
    rw [hpart, Finset.card_biUnion]
    · have heach : ∀ w ∈ cycleWords v,
          ((Finset.univ.filter fun i : Fin L =>
            if h : i.1 < w.length then w.count w[i.1] = 1 else false).image (fun i => (w, i))).card = 2 := by
        intro w hw
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        simp only [cycleWords, Finset.mem_filter, mem_wordsOfLen] at hw
        obtain ⟨⟨hlen, hsub⟩, hsurj, hprod⟩ := hw
        obtain ⟨e₁, e₂, he₁, he₂, he12, hprof⟩ :=
          unicyclic_multiplicity_profile (cycleGraph_connected hv) ((card_edgeFin_cycleGraph hv).trans (Fintype.card_fin v).symm)
            (by simpa [Fintype.card_fin] using hlen) hsub hsurj hprod
        have hc1 : w.count e₁ = 1 := by rw [hprof e₁ he₁]; simp
        have hc2 : w.count e₂ = 1 := by rw [hprof e₂ he₂]; simp
        obtain ⟨i₁, hi₁, hgi₁⟩ := List.getElem_of_mem (List.count_pos_iff.mp (by omega : 0 < w.count e₁))
        obtain ⟨i₂, hi₂, hgi₂⟩ := List.getElem_of_mem (List.count_pos_iff.mp (by omega : 0 < w.count e₂))
        have hi12 : (⟨i₁, by omega⟩ : Fin L) ≠ ⟨i₂, by omega⟩ := by
          intro h; have hv_eq : i₁ = i₂ := congrArg Fin.val h
          have hgi : w[i₁] = w[i₂] := by congr 1
          exact he12 (hgi₁.symm.trans (hgi.trans hgi₂))
        have hfilt_eq : (Finset.univ.filter fun i : Fin L =>
            if h : i.1 < w.length then w.count w[i.1] = 1 else false) =
            {⟨i₁, by omega⟩, ⟨i₂, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos (show i.1 < w.length by omega),
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hcnt
            have he_mem : w[i.1]'(by omega) ∈ edgeFin (cycleGraph v) := hsub _ (List.getElem_mem _)
            have hp := hprof _ he_mem
            rw [hcnt] at hp
            have hor : w[i.1]'(by omega) = e₁ ∨ w[i.1]'(by omega) = e₂ := by
              by_contra hnot; rw [if_neg hnot] at hp; omega
            rcases hor with hEq | hEq
            · left
              -- `i.1 = i₁` since `w.count e₁ = 1`!
              by_contra hne
              have hval_ne : i.1 ≠ i₁ := fun h => hne (Fin.ext h)
              have hsub2 : [e₁, e₁].Sublist w := by
                have hlt : min i.1 i₁ < max i.1 i₁ := by omega
                have ha : min i.1 i₁ < w.length := by omega
                have hb : max i.1 i₁ < w.length := by omega
                have hga : w[min i.1 i₁] = e₁ := by rcases min_choice i.1 i₁ with h | h <;> simp [h, hEq, hgi₁]
                have hgb : w[max i.1 i₁] = e₁ := by rcases max_choice i.1 i₁ with h | h <;> simp [h, hEq, hgi₁]
                have hsp : w = w.take (min i.1 i₁ + 1) ++ w.drop (min i.1 i₁ + 1) := (List.take_append_drop _ _).symm
                have h1 : [e₁].Sublist (w.take (min i.1 i₁ + 1)) := singleton_sublist_of_mem (List.mem_iff_getElem.mpr
                  ⟨min i.1 i₁, by simp; omega, by simp [hga]⟩)
                have h2 : [e₁].Sublist (w.drop (min i.1 i₁ + 1)) := singleton_sublist_of_mem (List.mem_iff_getElem.mpr
                  ⟨max i.1 i₁ - (min i.1 i₁ + 1), by simp; omega, by
                    simp only [List.getElem_drop]; have : min i.1 i₁ + 1 + (max i.1 i₁ - (min i.1 i₁ + 1)) = max i.1 i₁ := by omega
                    simp [this, hgb]⟩)
                have h12 := h1.append h2; rw [← hsp] at h12; simpa using h12
              have := hsub2.count_le e₁; simp [hc1] at this
            · right
              by_contra hne
              have hval_ne : i.1 ≠ i₂ := fun h => hne (Fin.ext h)
              have hsub2 : [e₂, e₂].Sublist w := by
                have hlt : min i.1 i₂ < max i.1 i₂ := by omega
                have ha : min i.1 i₂ < w.length := by omega
                have hb : max i.1 i₂ < w.length := by omega
                have hga : w[min i.1 i₂] = e₂ := by rcases min_choice i.1 i₂ with h | h <;> simp [h, hEq, hgi₂]
                have hgb : w[max i.1 i₂] = e₂ := by rcases max_choice i.1 i₂ with h | h <;> simp [h, hEq, hgi₂]
                have hsp : w = w.take (min i.1 i₂ + 1) ++ w.drop (min i.1 i₂ + 1) := (List.take_append_drop _ _).symm
                have h1 : [e₂].Sublist (w.take (min i.1 i₂ + 1)) := singleton_sublist_of_mem (List.mem_iff_getElem.mpr
                  ⟨min i.1 i₂, by simp; omega, by simp [hga]⟩)
                have h2 : [e₂].Sublist (w.drop (min i.1 i₂ + 1)) := singleton_sublist_of_mem (List.mem_iff_getElem.mpr
                  ⟨max i.1 i₂ - (min i.1 i₂ + 1), by simp; omega, by
                    simp only [List.getElem_drop]; have : min i.1 i₂ + 1 + (max i.1 i₂ - (min i.1 i₂ + 1)) = max i.1 i₂ := by omega
                    simp [this, hgb]⟩)
                have h12 := h1.append h2; rw [← hsp] at h12; simpa using h12
              have := hsub2.count_le e₂; simp [hc2] at this
          · rintro (rfl | rfl)
            · simp [hgi₁, hc1]
            · simp [hgi₂, hc2]
        rw [hfilt_eq, Finset.card_pair hi12]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
      exact hne (Prod.mk.inj heq).1.symm
  -- (B) `Pairs.card = v * L * (pathWords v hv).card` via explicit bijection with `(Fin v × Fin L) ×ˢ (pathWords v hv)`!
  have hPairs_right : Pairs.card = v * L * (pathWords v hv).card := by
    have hcard_rhs : (((Finset.univ : Finset (Fin v)) ×ˢ (Finset.univ : Finset (Fin L))) ×ˢ (pathWords v hv)).card =
        v * L * (pathWords v hv).card := by
      simp [Finset.card_product]
    rw [← hcard_rhs]
    symm
    -- Forward map: `((r, i), u) ↦ (rotRight i (cycleEdge r :: u.map (Sym2.map (rotPerm (r + 1)))), i)`
    let rotRight (i : Fin L) (w₀ : List (Sym2 (Fin v))) : List (Sym2 (Fin v)) :=
      w₀.drop (L - i.1) ++ w₀.take (L - i.1)
    let rotLeft (i : Fin L) (w : List (Sym2 (Fin v))) : List (Sym2 (Fin v)) :=
      w.drop i.1 ++ w.take i.1
    have hrot_lr : ∀ (i : Fin L) (w₀ : List (Sym2 (Fin v))), w₀.length = L →
        rotLeft i (rotRight i w₀) = w₀ := by
      intro i w₀ hlen
      simp only [rotLeft, rotRight]
      have hlen1 : (w₀.drop (L - i.1)).length = i.1 := by simp [hlen]; omega
      have h1 : (w₀.drop (L - i.1) ++ w₀.take (L - i.1)).drop i.1 = w₀.take (L - i.1) := by
        rw [List.drop_append_of_le_length (le_of_eq hlen1.symm)]
        simp [List.drop_eq_nil_of_le (le_of_eq hlen1)]
      have h2 : (w₀.drop (L - i.1) ++ w₀.take (L - i.1)).take i.1 = w₀.drop (L - i.1) := by
        rw [List.take_append_of_le_length (le_of_eq hlen1.symm)]
        exact List.take_of_length_le (le_of_eq hlen1)
      rw [h1, h2, List.take_append_drop]
    have hrot_rl : ∀ (i : Fin L) (w : List (Sym2 (Fin v))), w.length = L →
        rotRight i (rotLeft i w) = w := by
      intro i w hlen
      simp only [rotLeft, rotRight]
      have hlen1 : (w.drop i.1).length = L - i.1 := by simp [hlen]
      have h1 : (w.drop i.1 ++ w.take i.1).drop (L - i.1) = w.take i.1 := by
        rw [List.drop_append_of_le_length (le_of_eq hlen1.symm)]
        simp [List.drop_eq_nil_of_le (le_of_eq hlen1)]
      have h2 : (w.drop i.1 ++ w.take i.1).take (L - i.1) = w.drop i.1 := by
        rw [List.take_append_of_le_length (le_of_eq hlen1.symm)]
        exact List.take_of_length_le (le_of_eq hlen1)
      rw [h1, h2, List.take_append_drop]
    have hrot_get : ∀ (i : Fin L) (w₀ : List (Sym2 (Fin v))) (hlen : w₀.length = L),
        (rotRight i w₀)[i.1]'(by simp [rotRight, hlen]) = w₀[0]'(by omega) := by
      intro i w₀ hlen
      simp only [rotRight]
      have h1 : (w₀.drop (L - i.1)).length = i.1 := by simp [hlen]; omega
      rw [List.getElem_append_right (by omega)]
      simp [h1]
    have hrot_count : ∀ (i : Fin L) (w₀ : List (Sym2 (Fin v))) (e : Sym2 (Fin v)),
        (rotRight i w₀).count e = w₀.count e := by
      intro i w₀ e
      simp only [rotRight, List.count_append]
      rw [add_comm, ← List.count_append, List.take_append_drop]
    have hrot_prod : ∀ (i : Fin L) (w₀ : List (Sym2 (Fin v))),
        wordProd w₀ = 1 → wordProd (rotRight i w₀) = 1 := by
      intro i w₀ hp
      simp only [rotRight, wordProd_append]
      have h1 : wordProd (w₀.take (L - i.1)) * wordProd (w₀.drop (L - i.1)) = 1 := by
        rw [← wordProd_append, List.take_append_drop, hp]
      exact mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right h1)
    have hrotL_prod : ∀ (i : Fin L) (w : List (Sym2 (Fin v))),
        wordProd w = 1 → wordProd (rotLeft i w) = 1 := by
      intro i w hp
      simp only [rotLeft, wordProd_append]
      have h1 : wordProd (w.take i.1) * wordProd (w.drop i.1) = 1 := by
        rw [← wordProd_append, List.take_append_drop, hp]
      exact mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right h1)
    let fwd : (Fin v × Fin L) × List (Sym2 (Fin v)) → List (Sym2 (Fin v)) × Fin L :=
      fun ⟨⟨r, i⟩, u⟩ => (rotRight i (cycleEdge v hv r :: u.map (Sym2.map (rotPerm v hv (r.1 + 1)))), i)
    refine Finset.card_bij (fun x _ => fwd x) ?_ ?_ ?_
    · rintro ⟨⟨r, i⟩, u⟩ hx
      simp only [Finset.mem_product, Finset.mem_univ, true_and, pathWords, Finset.mem_filter,
        mem_wordsOfLen] at hx
      obtain ⟨⟨hulen, husub⟩, husurj, huprod⟩ := hx
      set σ := rotPerm v hv (r.1 + 1)
      set w₀ := cycleEdge v hv r :: u.map (Sym2.map σ)
      have hw₀_len : w₀.length = L := by simp [w₀, hulen, L]; omega
      have hmap_sub : ∀ e ∈ u.map (Sym2.map σ), e ∈ (edgeFin (cycleGraph v)).erase (cycleEdge v hv r) := by
        intro e he
        rw [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
        rw [← rotPerm_maps_pathEdgeSet hv r]
        exact Finset.mem_image.mpr ⟨e', husub e' he', rfl⟩
      have hnot_er : cycleEdge v hv r ∉ u.map (Sym2.map σ) := fun hm =>
        (Finset.mem_erase.mp (hmap_sub _ hm)).1 rfl
      have hw₀_prod : wordProd w₀ = 1 := by
        simp only [w₀, wordProd_cons, wordProd_map_sym2, huprod]
        have hconj : σ * Equiv.swap ⟨0, by omega⟩ ⟨v - 1, by omega⟩ * σ⁻¹ = edgeSwap (cycleEdge v hv r) := by
          have h1 : edgeSwap (Sym2.map σ s(⟨0, by omega⟩, ⟨v - 1, by omega⟩)) =
              σ * edgeSwap s(⟨0, by omega⟩, ⟨v - 1, by omega⟩) * σ⁻¹ := by
            have := wordProd_map_sym2 σ [s(⟨0, by omega⟩, ⟨v - 1, by omega⟩)]
            simpa using this
          rw [rotPerm_maps_end_edge hv r] at h1
          simpa using h1.symm
        rw [hconj, edgeSwap_mul_self]
      have hw_mem : rotRight i w₀ ∈ cycleWords v := by
        simp only [cycleWords, Finset.mem_filter, mem_wordsOfLen]
        refine ⟨⟨by simp [rotRight, hw₀_len, L], fun e he => ?_⟩, fun e he => ?_, hrot_prod i w₀ hw₀_prod⟩
        · have he0 : e ∈ w₀ := by
            have : (rotRight i w₀).count e = w₀.count e := hrot_count i w₀ e
            exact List.count_pos_iff.mp (this ▸ List.count_pos_iff.mpr he)
          rcases List.mem_cons.mp he0 with rfl | htail
          · exact cycleEdge_mem_edgeFin hv r
          · exact (Finset.mem_erase.mp (hmap_sub e htail)).2
        · have he0 : e ∈ w₀ := by
            by_cases her : e = cycleEdge v hv r
            · subst her; exact List.mem_cons_self ..
            · apply List.mem_cons_of_mem
              have he_er : e ∈ (edgeFin (cycleGraph v)).erase (cycleEdge v hv r) :=
                Finset.mem_erase.mpr ⟨her, he⟩
              rw [← rotPerm_maps_pathEdgeSet hv r] at he_er
              obtain ⟨e', he'P, rfl⟩ := Finset.mem_image.mp he_er
              exact List.mem_map.mpr ⟨e', husurj e' he'P, rfl⟩
          have : (rotRight i w₀).count e = w₀.count e := hrot_count i w₀ e
          exact List.count_pos_iff.mp (this.symm ▸ List.count_pos_iff.mpr he0)
      simp only [Pairs, fwd, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨hw_mem, ?_⟩
      have hlen_r : (rotRight i w₀).length = L := by simp [rotRight, hw₀_len]
      rw [dif_pos (show i.1 < (rotRight i w₀).length by omega), hrot_get i w₀ hw₀_len,
        hrot_count i w₀]
      simp [w₀, List.count_cons_self, List.count_eq_zero.mpr hnot_er]
    · rintro ⟨⟨r₁, i₁⟩, u₁⟩ h1 ⟨⟨r₂, i₂⟩, u₂⟩ h2 heq
      simp only [fwd, Prod.mk.injEq] at heq
      obtain ⟨hw_eq, rfl⟩ := heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, pathWords, Finset.mem_filter,
        mem_wordsOfLen] at h1 h2
      have hlen1 : (cycleEdge v hv r₁ :: u₁.map (Sym2.map (rotPerm v hv (r₁.1 + 1)))).length = L := by
        simp [h1.1.1, L]; omega
      have hlen2 : (cycleEdge v hv r₂ :: u₂.map (Sym2.map (rotPerm v hv (r₂.1 + 1)))).length = L := by
        simp [h2.1.1, L]; omega
      have hw0_eq := congrArg (rotLeft i₁) hw_eq
      rw [hrot_lr i₁ _ hlen1, hrot_lr i₁ _ hlen2] at hw0_eq
      simp only [List.cons.injEq] at hw0_eq
      have hr : r₁ = r₂ := cycleEdge_injective hv hw0_eq.1
      subst hr
      have hu : u₁ = u₂ := by
        have hinj : Function.Injective (Sym2.map (rotPerm v hv (r₁.1 + 1))) :=
          Sym2.map.injective (rotPerm v hv (r₁.1 + 1)).injective
        exact List.map_injective_iff.mpr hinj hw0_eq.2
      subst hu; rfl
    · rintro ⟨w, i⟩ hp
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      obtain ⟨hw, hcnt_i⟩ := hp
      have hw' := hw
      simp only [cycleWords, Finset.mem_filter, mem_wordsOfLen] at hw'
      obtain ⟨⟨hwlen, hwsub⟩, hwsurj, hwprod⟩ := hw'
      rw [dif_pos (show i.1 < w.length by omega)] at hcnt_i
      have hei_mem : w[i.1]'(by omega) ∈ edgeFin (cycleGraph v) := hwsub _ (List.getElem_mem _)
      rw [edgeFin_cycleGraph hv, Finset.mem_image] at hei_mem
      obtain ⟨r, _, hr_eq⟩ := hei_mem
      set w₀ := rotLeft i w
      have hw0_len : w₀.length = L := by simp [w₀, rotLeft, hwlen]; omega
      have hw0_head : w₀[0]'(by omega) = cycleEdge v hv r := by
        simp only [w₀, rotLeft]
        rw [List.getElem_append_left (by simp [hwlen]; omega)]
        simp [hr_eq]
      cases hw0_cases : w₀ with
      | nil => simp [hw0_cases] at hw0_len; omega
      | cons hd tl =>
        have hhd : hd = cycleEdge v hv r := by
          have := hw0_head; simp [hw0_cases] at this; exact this
        subst hhd
        set σ := rotPerm v hv (r.1 + 1)
        let u : List (Sym2 (Fin v)) := tl.map (Sym2.map (σ⁻¹ : Equiv.Perm (Fin v)))
        have hcnt_w0 : w₀.count (cycleEdge v hv r) = 1 := by
          have : w₀.count (cycleEdge v hv r) = w.count (cycleEdge v hv r) := by
            simp only [w₀, rotLeft, List.count_append]
            rw [add_comm, ← List.count_append, List.take_append_drop]
          rw [this, hr_eq]; exact hcnt_i
        have hnot_tl : cycleEdge v hv r ∉ tl := by
          rw [hw0_cases, List.count_cons_self] at hcnt_w0
          exact List.count_eq_zero.mp (by omega)
        have htl_sub : ∀ e ∈ tl, e ∈ (edgeFin (cycleGraph v)).erase (cycleEdge v hv r) := by
          intro e he
          refine Finset.mem_erase.mpr ⟨fun h => hnot_tl (h ▸ he), ?_⟩
          have : e ∈ w₀ := by rw [hw0_cases]; exact List.mem_cons_of_mem _ he
          have : e ∈ w := by
            simp only [w₀, rotLeft, List.mem_append] at this
            rcases this with h | h
            · exact List.mem_of_mem_drop h
            · exact List.mem_of_mem_take h
          exact hwsub e this
        have htl_surj : ∀ e ∈ (edgeFin (cycleGraph v)).erase (cycleEdge v hv r), e ∈ tl := by
          intro e he
          obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he
          have hew : e ∈ w := hwsurj e heG
          have hew0 : e ∈ w₀ := by
            have h1 : w = w.take i.1 ++ w.drop i.1 := (List.take_append_drop _ _).symm
            rw [h1, List.mem_append] at hew
            simp only [w₀, rotLeft, List.mem_append]
            exact hew.symm
          rw [hw0_cases, List.mem_cons] at hew0
          exact hew0.resolve_left hne
        have hu_mem : u ∈ pathWords v hv := by
          simp only [pathWords, Finset.mem_filter, mem_wordsOfLen]
          have hu_len : u.length = 2 * v - 3 := by
            have : tl.length + 1 = L := by rw [← hw0_len, hw0_cases]; simp
            simp [u]; omega
          have hu_sub : ∀ e ∈ u, e ∈ pathEdgeSet v hv := by
            intro e he
            rw [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
            have h1 := htl_sub e' he'
            rw [← rotPerm_maps_pathEdgeSet hv r, Finset.mem_image] at h1
            obtain ⟨g, hg, rfl⟩ := h1
            have : Sym2.map (σ⁻¹ : Equiv.Perm (Fin v)) (Sym2.map σ g) = g := by
              rw [Sym2.map_map]
              have hid : (⇑(σ⁻¹ : Equiv.Perm (Fin v)) ∘ ⇑σ) = id := by
                ext x; rw [Function.comp_apply, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
              rw [hid, Sym2.map_id]; rfl
            rwa [this]
          have hu_surj : ∀ e ∈ pathEdgeSet v hv, e ∈ u := by
            intro e he
            have h1 : Sym2.map σ e ∈ (edgeFin (cycleGraph v)).erase (cycleEdge v hv r) := by
              rw [← rotPerm_maps_pathEdgeSet hv r]; exact Finset.mem_image.mpr ⟨e, he, rfl⟩
            have h2 := htl_surj _ h1
            rw [List.mem_map]
            refine ⟨Sym2.map σ e, h2, ?_⟩
            rw [Sym2.map_map]
            have hid : (⇑(σ⁻¹ : Equiv.Perm (Fin v)) ∘ ⇑σ) = id := by
              ext x; rw [Function.comp_apply, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
            rw [hid, Sym2.map_id]; rfl
          have hu_prod : wordProd u = Equiv.swap ⟨0, by omega⟩ ⟨v - 1, by omega⟩ := by
            have hw0_prod : wordProd w₀ = 1 := hrotL_prod i w hwprod
            rw [hw0_cases, wordProd_cons] at hw0_prod
            have htl_prod : wordProd tl = edgeSwap (cycleEdge v hv r) := by
              have h1 := eq_inv_of_mul_eq_one_right hw0_prod
              rwa [edgeSwap_inv] at h1
            simp only [u, wordProd_map_sym2, htl_prod]
            have h1 : edgeSwap (Sym2.map (σ⁻¹ : Equiv.Perm (Fin v)) (cycleEdge v hv r)) =
                σ⁻¹ * edgeSwap (cycleEdge v hv r) * (σ⁻¹)⁻¹ := by
              have := wordProd_map_sym2 σ⁻¹ [cycleEdge v hv r]; simpa using this
            rw [← h1]
            have h2 : Sym2.map (σ⁻¹ : Equiv.Perm (Fin v)) (cycleEdge v hv r) = s(⟨0, by omega⟩, ⟨v - 1, by omega⟩) := by
              rw [← rotPerm_maps_end_edge hv r, Sym2.map_map]
              have hid : (⇑(σ⁻¹ : Equiv.Perm (Fin v)) ∘ ⇑σ) = id := by
                ext x; rw [Function.comp_apply, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
              rw [hid, Sym2.map_id]; rfl
            rw [h2, edgeSwap_mk]
          exact ⟨⟨hu_len, hu_sub⟩, hu_surj, hu_prod⟩
        refine ⟨((r, i), u), by simp [hu_mem], ?_⟩
        simp only [fwd, Prod.mk.injEq, and_true]
        have hmap_back : u.map (Sym2.map σ) = tl := by
          simp only [u, List.map_map]
          conv_rhs => rw [← List.map_id tl]
          apply List.map_congr_left
          intro e _
          change Sym2.map σ (Sym2.map (σ⁻¹ : Equiv.Perm (Fin v)) e) = e
          rw [Sym2.map_map]
          have hid : (⇑σ ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin v))) = id := by
            ext x; rw [Function.comp_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
          rw [hid, Sym2.map_id]; rfl
        rw [hmap_back, ← hw0_cases]
        exact hrot_rl i w hwlen
  have h2eq : 2 * (cycleWords v).card = 2 * (v * (v - 1) * (pathWords v hv).card) := by
    rw [← hPairs_left, hPairs_right]; simp [L]; ring
  omega

/-- **Step 3 (Exact evaluation of `pathWords`):**
`(pathWords v hv).card = (2 * (v - 2)).choose (v - 2)`. -/
lemma card_pathWords_eq {v : ℕ} (hv : 3 ≤ v) :
    (pathWords v hv).card = (2 * (v - 2)).choose (v - 2) := by
  have hsum_sq := Nat.sum_range_choose_sq (v - 2)
  have hsub1 : v - 2 + 1 = v - 1 := by omega
  rw [hsub1] at hsum_sq
  rw [← hsum_sq]
  -- Partition `pathWords v hv` by `a ∈ range (v - 1)` where `pathEdge v a` occurs ONCE in `u`!
  let isLeft (a : ℕ) (e : Sym2 (Fin v)) : Bool :=
    decide (∃ (j : ℕ) (hj : j + 1 < v), j < a ∧ e = pathEdge v j hj)
  let buildWord (a : ℕ) (ha : a + 1 < v) (m₁ m₂ : List Bool) : List (Sym2 (Fin v)) :=
    let α₁ := ascPathWord v 0 a (by omega)
    let β₁ := (ascPathWord v (a + 1) (v - 1) (by omega)).reverse
    let α₂ := α₁.reverse
    let β₂ := ascPathWord v (a + 1) (v - 1) (by omega)
    interleaveList m₁ α₁ β₁ ++ [pathEdge v a ha] ++ interleaveList m₂ α₂ β₂
  let piece (a : ℕ) : Finset (List (Sym2 (Fin v))) :=
    if ha : a + 1 < v then
      ((boolMasks (v - 2) a) ×ˢ (boolMasks (v - 2) a)).image fun m => buildWord a ha m.1 m.2
    else ∅
  -- Helper: `isLeft a` on `ascPathWord v 0 a` is `true`, on `ascPathWord v (a+1) (v-1)` is `false`!
  have hL_true : ∀ a (ha : a + 1 < v), ∀ e ∈ ascPathWord v 0 a (by omega), isLeft a e = true := by
    intro a ha e he
    obtain ⟨r, hr, _, h2, rfl⟩ := (mem_ascPathWord_iff _ e).mp he
    simp only [isLeft, decide_eq_true_eq]; exact ⟨r, hr, h2, rfl⟩
  have hR_false : ∀ a (ha : a + 1 < v), ∀ e ∈ ascPathWord v (a + 1) (v - 1) (by omega), isLeft a e = false := by
    intro a ha e he
    obtain ⟨r, hr, h1, _, rfl⟩ := (mem_ascPathWord_iff _ e).mp he
    simp only [isLeft, decide_eq_false_iff_not]
    rintro ⟨j, hj, hja, heq⟩
    have := pathEdge_inj hr hj heq; omega
  have hL_len : ∀ a (ha : a + 1 < v), (ascPathWord v 0 a (by omega)).length = a := by
    intro a ha; simp [ascPathWord]
  have hR_len : ∀ a (ha : a + 1 < v), (ascPathWord v (a + 1) (v - 1) (by omega)).length = v - 2 - a := by
    intro a ha; simp [ascPathWord]; omega
  -- Helper: any edge in `L_a` commutes with any edge in `R_a`!
  have hLR_comm : ∀ a (ha : a + 1 < v), ∀ e₁ ∈ pathEdgeSet v hv, ∀ e₂ ∈ pathEdgeSet v hv,
      isLeft a e₁ = true → isLeft a e₂ = false → e₂ ≠ pathEdge v a ha →
      edgeSwap e₁ * edgeSwap e₂ = edgeSwap e₂ * edgeSwap e₁ := by
    intro a ha e₁ h1 e₂ h2 hl1 hl2 hne2
    simp only [isLeft, decide_eq_true_eq] at hl1
    obtain ⟨j₁, hj₁, hj1a, rfl⟩ := hl1
    simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at h2
    obtain ⟨j₂, rfl⟩ := h2
    have hj2_gt : a < j₂.1 := by
      have hne : j₂.1 ≠ a := fun h => hne2 (by simp [pathEdge, h])
      have hnotlt : ¬ j₂.1 < a := fun hlt => by
        simp only [isLeft, decide_eq_false_iff_not] at hl2
        exact hl2 ⟨j₂.1, by omega, hlt, rfl⟩
      omega
    apply edgeSwap_comm_of_disjoint
    intro x hx1 hx2
    simp only [pathEdge, Sym2.mem_iff] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
      (have hv' := congrArg Fin.val h; dsimp only at hv'; omega)
  -- Helper: check `wordProd (buildWord a ha m₁ m₂) = swap 0 (v - 1)`!
  have hbuild_prod : ∀ a (ha : a + 1 < v) (m₁ m₂ : List Bool),
      m₁ ∈ boolMasks (v - 2) a → m₂ ∈ boolMasks (v - 2) a →
      wordProd (buildWord a ha m₁ m₂) = Equiv.swap ⟨0, by omega⟩ ⟨v - 1, by omega⟩ := by
    intro a ha m₁ m₂ hm1 hm2
    simp only [boolMasks, Finset.mem_filter, mem_wordsOfLen] at hm1 hm2
    have hm1_f : m₁.count false = v - 2 - a := by
      have hsum : m₁.count true + m₁.count false = m₁.length := by
        have := sum_count_eq_length (S := ({true, false} : Finset Bool)) hm1.1.2
        simpa using this
      omega
    have hm2_f : m₂.count false = v - 2 - a := by
      have hsum : m₂.count true + m₂.count false = m₂.length := by
        have := sum_count_eq_length (S := ({true, false} : Finset Bool)) hm2.1.2
        simpa using this
      omega
    set α₁ := ascPathWord v 0 a (by omega)
    set β₁ := (ascPathWord v (a + 1) (v - 1) (by omega)).reverse
    set α₂ := α₁.reverse
    set β₂ := ascPathWord v (a + 1) (v - 1) (by omega)
    have hprops1 := interleaveList_props (isLeft a) m₁ α₁ β₁
      (by rw [hm1.2, hL_len a ha]) (by rw [hm1_f]; simp [β₁, hR_len a ha])
      (hL_true a ha) (fun y hy => hR_false a ha y (List.mem_reverse.mp hy))
    have hprops2 := interleaveList_props (isLeft a) m₂ α₂ β₂
      (by rw [hm2.2, List.length_reverse, hL_len a ha]) (by rw [hm2_f, hR_len a ha])
      (fun x hx => hL_true a ha x (List.mem_reverse.mp hx)) (hR_false a ha)
    have hmem_il : ∀ u : List (Sym2 (Fin v)),
        u.filter (isLeft a) = α₁ ∨ u.filter (isLeft a) = α₂ →
        u.filter (fun e => !isLeft a e) = β₁ ∨ u.filter (fun e => !isLeft a e) = β₂ →
        ∀ e ∈ u, e ∈ pathEdgeSet v hv ∧ e ≠ pathEdge v a ha := by
      intro u hfl hfr e he
      cases hle : isLeft a e
      · have heR : e ∈ u.filter (fun g => !isLeft a g) := List.mem_filter.mpr ⟨he, by simp [hle]⟩
        have heB : e ∈ ascPathWord v (a + 1) (v - 1) (by omega) := by
          rcases hfr with h | h <;> rw [h] at heR
          · exact List.mem_reverse.mp heR
          · exact heR
        obtain ⟨r, hr, h1, h2, rfl⟩ := (mem_ascPathWord_iff _ e).mp heB
        refine ⟨Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩,
          fun h => by have := pathEdge_inj hr ha h; omega⟩
      · have heL : e ∈ u.filter (isLeft a) := List.mem_filter.mpr ⟨he, hle⟩
        have heA : e ∈ ascPathWord v 0 a (by omega) := by
          rcases hfl with h | h <;> rw [h] at heL
          · exact heL
          · exact List.mem_reverse.mp heL
        obtain ⟨r, hr, h1, h2, rfl⟩ := (mem_ascPathWord_iff _ e).mp heA
        refine ⟨Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩,
          fun h => by have := pathEdge_inj hr ha h; omega⟩
    have hwp1 : wordProd (interleaveList m₁ α₁ β₁) = wordProd α₁ * wordProd β₁ := by
      have hsub1 := hmem_il _ (Or.inl hprops1.2.1) (Or.inl hprops1.2.2)
      rw [wordProd_eq_mul_filter (isLeft a) _ (fun e₁ h1 e₂ h2 hl1 hl2 =>
        hLR_comm a ha e₁ (hsub1 e₁ h1).1 e₂ (hsub1 e₂ h2).1 hl1 hl2 (hsub1 e₂ h2).2),
        hprops1.2.1, hprops1.2.2]
    have hwp2 : wordProd (interleaveList m₂ α₂ β₂) = wordProd α₂ * wordProd β₂ := by
      have hsub2 := hmem_il _ (Or.inr hprops2.2.1) (Or.inr hprops2.2.2)
      rw [wordProd_eq_mul_filter (isLeft a) _ (fun e₁ h1 e₂ h2 hl1 hl2 =>
        hLR_comm a ha e₁ (hsub2 e₁ h1).1 e₂ (hsub2 e₂ h2).1 hl1 hl2 (hsub2 e₂ h2).2),
        hprops2.2.1, hprops2.2.2]
    -- Now check on every `z : Fin v`!
    have hA_fix_B : ∀ z : Fin v, a < z.1 → wordProd α₁ z = z ∧ wordProd α₂ z = z := by
      intro z hz
      have hn1 : ∀ e ∈ α₁, z ∉ e := fun e he hze => by
        obtain ⟨r, hr, _, h2, rfl⟩ := (mem_ascPathWord_iff _ e).mp he
        simp only [pathEdge, Sym2.mem_iff] at hze
        rcases hze with rfl | rfl <;> dsimp only at hz <;> omega
      exact ⟨wordProd_apply_of_not_mem hn1,
        wordProd_apply_of_not_mem (fun e he => hn1 e (List.mem_reverse.mp he))⟩
    have hB_fix_A : ∀ z : Fin v, z.1 ≤ a → wordProd β₁ z = z ∧ wordProd β₂ z = z := by
      intro z hz
      have hn2 : ∀ e ∈ β₂, z ∉ e := fun e he hze => by
        obtain ⟨r, hr, h1, _, rfl⟩ := (mem_ascPathWord_iff _ e).mp he
        simp only [pathEdge, Sym2.mem_iff] at hze
        rcases hze with rfl | rfl <;> dsimp only at hz <;> omega
      exact ⟨wordProd_apply_of_not_mem (fun e he => hn2 e (List.mem_reverse.mp he)),
        wordProd_apply_of_not_mem hn2⟩
    have hα_inv : wordProd α₁ * wordProd α₂ = 1 := wordProd_ascPathWord_mul_reverse _
    have hβ_inv : wordProd β₁ * wordProd β₂ = 1 := by
      simp only [β₁, β₂, wordProd_reverse, inv_mul_cancel]
    have hα1_a : wordProd α₁ ⟨a, by omega⟩ = ⟨0, by omega⟩ :=
      wordProd_ascPathWord_apply_hi (Nat.zero_le a) (by omega)
    have hα2_0 : wordProd α₂ ⟨0, by omega⟩ = ⟨a, by omega⟩ := by
      apply (wordProd α₁).injective
      rw [← Equiv.Perm.mul_apply, hα_inv, Equiv.Perm.one_apply, hα1_a]
    have hβ2_end : wordProd β₂ ⟨v - 1, by omega⟩ = ⟨a + 1, ha⟩ :=
      wordProd_ascPathWord_apply_hi (by omega) (by omega)
    have hβ1_a1 : wordProd β₁ ⟨a + 1, ha⟩ = ⟨v - 1, by omega⟩ := by
      apply (wordProd β₂).injective
      rw [← Equiv.Perm.mul_apply]
      have hinv' : wordProd β₂ * wordProd β₁ = 1 := by simp [β₁, β₂, wordProd_reverse]
      rw [hinv', Equiv.Perm.one_apply, hβ2_end]
    have hα_pres_A : ∀ z : Fin v, z.1 ≤ a → (wordProd α₂ z).1 ≤ a := by
      intro z hz; by_contra hgt
      have hfix := (hA_fix_B (wordProd α₂ z) (by omega)).1
      have h1 : wordProd α₁ (wordProd α₂ z) = z := by
        rw [← Equiv.Perm.mul_apply, hα_inv, Equiv.Perm.one_apply]
      rw [hfix] at h1; rw [h1] at hgt; omega
    have hβ_pres_B : ∀ z : Fin v, a < z.1 → a < (wordProd β₂ z).1 := by
      intro z hz; by_contra hle
      have hfix := (hB_fix_A (wordProd β₂ z) (by omega)).1
      have h1 : wordProd β₁ (wordProd β₂ z) = z := by
        rw [← Equiv.Perm.mul_apply, hβ_inv, Equiv.Perm.one_apply]
      rw [hfix] at h1; rw [h1] at hle; omega
    change wordProd (interleaveList m₁ α₁ β₁ ++ [pathEdge v a ha] ++ interleaveList m₂ α₂ β₂) = _
    simp only [wordProd_append, wordProd_cons, wordProd_nil, mul_one, hwp1, hwp2]
    ext z
    simp only [Equiv.Perm.mul_apply, pathEdge, edgeSwap_mk]
    by_cases hza : z.1 ≤ a
    · rw [(hB_fix_A z hza).2]
      by_cases hz0 : z = ⟨0, by omega⟩
      · rw [hz0, hα2_0, Equiv.swap_apply_left, hβ1_a1, (hA_fix_B ⟨v - 1, by omega⟩ (by dsimp only; omega)).1,
          Equiv.swap_apply_left]
      · have hne_a : wordProd α₂ z ≠ ⟨a, by omega⟩ := fun h => hz0 ((wordProd α₂).injective (h.trans hα2_0.symm))
        have hle_a : (wordProd α₂ z).1 ≤ a := hα_pres_A z hza
        have hne_a1 : wordProd α₂ z ≠ ⟨a + 1, ha⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_a1, (hB_fix_A _ hle_a).1]
        have h1 : wordProd α₁ (wordProd α₂ z) = z := by
          rw [← Equiv.Perm.mul_apply, hα_inv, Equiv.Perm.one_apply]
        have hzne_end : z ≠ ⟨v - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [h1, Equiv.swap_apply_of_ne_of_ne hz0 hzne_end]
    · have hza' : a < z.1 := by omega
      have hlt_b := hβ_pres_B z hza'
      rw [(hA_fix_B _ hlt_b).2]
      by_cases hzv : z = ⟨v - 1, by omega⟩
      · rw [hzv, hβ2_end, Equiv.swap_apply_right, (hB_fix_A ⟨a, by omega⟩ le_rfl).1, hα1_a,
          Equiv.swap_apply_right]
      · have hne_a1 : wordProd β₂ z ≠ ⟨a + 1, ha⟩ := fun h => hzv ((wordProd β₂).injective (h.trans hβ2_end.symm))
        have hne_a : wordProd β₂ z ≠ ⟨a, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_a1]
        have h1 : wordProd β₁ (wordProd β₂ z) = z := by
          rw [← Equiv.Perm.mul_apply, hβ_inv, Equiv.Perm.one_apply]
        have hzne_0 : z ≠ ⟨0, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [h1, (hA_fix_B z hza').1, Equiv.swap_apply_of_ne_of_ne hzne_0 hzv]
  -- Decomposition: `pathWords v hv = (Finset.range (v - 1)).biUnion piece`!
  have hdecomp : pathWords v hv = (Finset.range (v - 1)).biUnion piece := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, piece]
    constructor
    · intro hu
      have hu' := hu
      simp only [pathWords, Finset.mem_filter, mem_wordsOfLen] at hu'
      obtain ⟨⟨hulen, husub⟩, husurj, huprod⟩ := hu'
      -- Prepend `eLast = s(0, v - 1) = cycleEdge v hv (v - 1)` to get a word in `cycleWords v`!
      set e0 := cycleEdge v hv ⟨v - 1, by omega⟩
      have he0_eq : e0 = s(⟨0, by omega⟩, ⟨v - 1, by omega⟩) := by
        simp only [e0, cycleEdge, Sym2.eq_iff]; right
        refine ⟨trivial, Fin.ext ?_⟩
        dsimp only
        have : v - 1 + 1 = v := by omega
        rw [this, Nat.mod_self]
      have hcu_sub : ∀ e ∈ e0 :: u, e ∈ edgeFin (cycleGraph v) := by
        intro e he
        rcases List.mem_cons.mp he with rfl | htail
        · exact cycleEdge_mem_edgeFin hv _
        · have := husub e htail
          simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at this
          obtain ⟨j, rfl⟩ := this
          rw [pathEdge_mem_cycleGraph hv j]
          exact cycleEdge_mem_edgeFin hv _
      have hcu_surj : ∀ e ∈ edgeFin (cycleGraph v), e ∈ e0 :: u := by
        intro e he
        rw [edgeFin_cycleGraph hv, Finset.mem_image] at he
        obtain ⟨j, _, rfl⟩ := he
        by_cases hj : j.1 = v - 1
        · have hj_eq : j = ⟨v - 1, by omega⟩ := Fin.ext hj
          rw [hj_eq]; exact List.mem_cons_self ..
        · apply List.mem_cons_of_mem
          have hpe : pathEdge v j.1 (by omega) = cycleEdge v hv j := by
            have := pathEdge_mem_cycleGraph hv ⟨j.1, by omega⟩; simpa using this
          rw [← hpe]
          exact husurj _ (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
      have hcu_prod : wordProd (e0 :: u) = 1 := by
        rw [wordProd_cons, huprod, he0_eq, edgeSwap_mk, Equiv.swap_mul_self]
      obtain ⟨e₁, e₂, he₁, he₂, he12, hprof⟩ :=
        unicyclic_multiplicity_profile (cycleGraph_connected hv) ((card_edgeFin_cycleGraph hv).trans (Fintype.card_fin v).symm)
          (by simp [hulen, Fintype.card_fin]; omega) hcu_sub hcu_surj hcu_prod
      have he0_not_u : e0 ∉ u := by
        intro hm
        have := husub e0 hm
        simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at this
        obtain ⟨j, hj⟩ := this
        rw [pathEdge_mem_cycleGraph hv j] at hj
        have := congrArg Fin.val (cycleEdge_injective hv hj)
        dsimp only at this; omega
      have hc_e0 : (e0 :: u).count e0 = 1 := by
        rw [List.count_cons_self, List.count_eq_zero.mpr he0_not_u]
      have he0_is : e0 = e₁ ∨ e0 = e₂ := by
        have hp := hprof e0 (cycleEdge_mem_edgeFin hv _)
        rw [hc_e0] at hp; by_contra hnot; rw [if_neg hnot] at hp; omega
      -- Let `e_uniq` be the OTHER single-occurrence edge!
      obtain ⟨e_uniq, heu_mem, heu_ne, hu_cnt⟩ :
          ∃ e_uniq ∈ pathEdgeSet v hv, e_uniq ≠ e0 ∧
            ∀ e ∈ pathEdgeSet v hv, u.count e = if e = e_uniq then 1 else 2 := by
        have hother : ∃ e_u ∈ edgeFin (cycleGraph v), e_u ≠ e0 ∧
            ∀ e ∈ edgeFin (cycleGraph v), e ≠ e0 → (e0 :: u).count e = if e = e_u then 1 else 2 := by
          rcases he0_is with rfl | rfl
          · refine ⟨e₂, he₂, he12.symm, fun e he hne => ?_⟩
            rw [hprof e he]; simp [hne]
          · refine ⟨e₁, he₁, he12, fun e he hne => ?_⟩
            rw [hprof e he]; simp [hne]
        obtain ⟨e_u, heu_G, heu_ne0, hcu_cnt⟩ := hother
        have heu_P : e_u ∈ pathEdgeSet v hv := by
          rw [edgeFin_cycleGraph hv, Finset.mem_image] at heu_G
          obtain ⟨j, _, rfl⟩ := heu_G
          have hj : j.1 < v - 1 := by
            by_contra hge
            have hj2 := j.2; have : j = ⟨v - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            exact heu_ne0 (by rw [this])
          have hpe := pathEdge_mem_cycleGraph hv ⟨j.1, hj⟩
          exact Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, by simpa using hpe⟩
        refine ⟨e_u, heu_P, heu_ne0, fun e heP => ?_⟩
        have he_ne0 : e ≠ e0 := fun h => he0_not_u (h ▸ husurj e heP)
        have heG : e ∈ edgeFin (cycleGraph v) := by
          simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at heP
          obtain ⟨j, rfl⟩ := heP; rw [pathEdge_mem_cycleGraph hv j]; exact cycleEdge_mem_edgeFin hv _
        have h1 := hcu_cnt e heG he_ne0
        rw [List.count_cons_of_ne he_ne0.symm] at h1
        exact h1
      simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at heu_mem
      obtain ⟨⟨a, ha_lt⟩, rfl⟩ := heu_mem
      have ha : a + 1 < v := by omega
      have hc_a : u.count (pathEdge v a ha) = 1 := by
        have := hu_cnt (pathEdge v a ha) (Finset.mem_image.mpr ⟨⟨a, ha_lt⟩, Finset.mem_univ _, rfl⟩)
        simpa using this
      obtain ⟨u₁, u₂, hu_split, hnot1, hnot2⟩ := split_of_count_eq_one hc_a
      -- Filter `u₁, u₂` into `L_a` (`α₁, α₂`) and `R_a` (`β₁, β₂`)!
      set α₁ := u₁.filter (isLeft a)
      set β₁ := u₁.filter (fun e => !isLeft a e)
      set α₂ := u₂.filter (isLeft a)
      set β₂ := u₂.filter (fun e => !isLeft a e)
      have hu1_sub : ∀ e ∈ u₁, e ∈ pathEdgeSet v hv ∧ e ≠ pathEdge v a ha := fun e he =>
        ⟨husub e (by rw [hu_split]; simp [he]), fun h => hnot1 (h ▸ he)⟩
      have hu2_sub : ∀ e ∈ u₂, e ∈ pathEdgeSet v hv ∧ e ≠ pathEdge v a ha := fun e he =>
        ⟨husub e (by rw [hu_split]; simp [he]), fun h => hnot2 (h ▸ he)⟩
      have hwp1 : wordProd u₁ = wordProd α₁ * wordProd β₁ :=
        wordProd_eq_mul_filter (isLeft a) u₁ (fun e₁ h1 e₂ h2 hl1 hl2 =>
          hLR_comm a ha e₁ (hu1_sub e₁ h1).1 e₂ (hu1_sub e₂ h2).1 hl1 hl2 (hu1_sub e₂ h2).2)
      have hwp2 : wordProd u₂ = wordProd α₂ * wordProd β₂ :=
        wordProd_eq_mul_filter (isLeft a) u₂ (fun e₁ h1 e₂ h2 hl1 hl2 =>
          hLR_comm a ha e₁ (hu2_sub e₁ h1).1 e₂ (hu2_sub e₂ h2).1 hl1 hl2 (hu2_sub e₂ h2).2)
      -- Action of `α₁, α₂` fixes `{z | a < z.1}`, action of `β₁, β₂` fixes `{z | z.1 ≤ a}`!
      have hA_fix : ∀ (wL : List (Sym2 (Fin v))), (∀ e ∈ wL, isLeft a e = true) →
          ∀ z : Fin v, a < z.1 → wordProd wL z = z := by
        intro wL hwL z hz
        apply wordProd_apply_of_not_mem
        intro e he hze
        have h1 := hwL e he; simp only [isLeft, decide_eq_true_eq] at h1
        obtain ⟨j, hj, hja, rfl⟩ := h1
        simp only [pathEdge, Sym2.mem_iff] at hze
        rcases hze with rfl | rfl <;> dsimp only at hz <;> omega
      have hB_fix : ∀ (wR : List (Sym2 (Fin v))),
          (∀ e ∈ wR, e ∈ pathEdgeSet v hv ∧ e ≠ pathEdge v a ha ∧ isLeft a e = false) →
          ∀ z : Fin v, z.1 ≤ a → wordProd wR z = z := by
        intro wR hwR z hz
        apply wordProd_apply_of_not_mem
        intro e he hze
        obtain ⟨hP, hne, hnf⟩ := hwR e he
        simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at hP
        obtain ⟨j, rfl⟩ := hP
        have hjgt : a < j.1 := by
          have h1 : j.1 ≠ a := fun h => hne (by simp [pathEdge, h])
          have h2 : ¬ j.1 < a := fun hlt => by
            simp only [isLeft, decide_eq_false_iff_not] at hnf
            exact hnf ⟨j.1, by omega, hlt, rfl⟩
          omega
        simp only [pathEdge, Sym2.mem_iff] at hze
        rcases hze with rfl | rfl <;> dsimp only at hz <;> omega
      have hα1_fix := hA_fix α₁ (fun e he => (List.mem_filter.mp he).2)
      have hα2_fix := hA_fix α₂ (fun e he => (List.mem_filter.mp he).2)
      have hβ1_fix := hB_fix β₁ (fun e he => by
        obtain ⟨hm, hf⟩ := List.mem_filter.mp he
        exact ⟨(hu1_sub e hm).1, (hu1_sub e hm).2, by simpa using hf⟩)
      have hβ2_fix := hB_fix β₂ (fun e he => by
        obtain ⟨hm, hf⟩ := List.mem_filter.mp he
        exact ⟨(hu2_sub e hm).1, (hu2_sub e hm).2, by simpa using hf⟩)
      -- Also `α₁, α₂` preserve `A = {z | z.1 ≤ a}` and `β₁, β₂` preserve `B = {z | a < z.1}`!
      have hα_inA : ∀ (wL : List (Sym2 (Fin v))), (∀ z : Fin v, a < z.1 → wordProd wL z = z) →
          ∀ z : Fin v, z.1 ≤ a → (wordProd wL z).1 ≤ a := by
        intro wL hfix z hz; by_contra hgt
        have heq := (wordProd wL).injective (hfix (wordProd wL z) (by omega))
        rw [heq] at hgt; omega
      have hβ_inB : ∀ (wR : List (Sym2 (Fin v))), (∀ z : Fin v, z.1 ≤ a → wordProd wR z = z) →
          ∀ z : Fin v, a < z.1 → a < (wordProd wR z).1 := by
        intro wR hfix z hz; by_contra hle
        have heq := (wordProd wR).injective (hfix (wordProd wR z) (by omega))
        rw [heq] at hle; omega
      -- Evaluate `wordProd u = swap 0 (v - 1)` on `0` and `v - 1`!
      have hu_eval : ∀ z : Fin v,
          wordProd α₁ (wordProd β₁ (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ (wordProd α₂ (wordProd β₂ z)))) =
            Equiv.swap ⟨0, by omega⟩ ⟨v - 1, by omega⟩ z := by
        intro z
        have := congrArg (fun σ : Equiv.Perm (Fin v) => σ z) huprod
        rw [hu_split, wordProd_append, wordProd_append, wordProd_cons, wordProd_nil, mul_one,
          hwp1, hwp2] at this
        simpa [pathEdge, Equiv.Perm.mul_apply] using this
      -- Step A: `wordProd α₂ 0 = a` and `wordProd β₁ (a+1) = v - 1`!
      have h0_eval := hu_eval ⟨0, by omega⟩
      rw [hβ2_fix ⟨0, by omega⟩ (Nat.zero_le a), Equiv.swap_apply_left] at h0_eval
      have hα2_0 : wordProd α₂ ⟨0, by omega⟩ = ⟨a, by omega⟩ := by
        by_contra hne
        have hle : (wordProd α₂ ⟨0, by omega⟩).1 ≤ a := hα_inA α₂ hα2_fix ⟨0, by omega⟩ (Nat.zero_le a)
        have hne1 : wordProd α₂ ⟨0, by omega⟩ ≠ ⟨a + 1, ha⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne hne1, hβ1_fix _ hle] at h0_eval
        have hle2 : (wordProd α₁ (wordProd α₂ ⟨0, by omega⟩)).1 ≤ a := hα_inA α₁ hα1_fix _ hle
        rw [h0_eval] at hle2; dsimp only at hle2; omega
      have hβ1_a1 : wordProd β₁ ⟨a + 1, ha⟩ = ⟨v - 1, by omega⟩ := by
        rw [hα2_0, Equiv.swap_apply_left] at h0_eval
        have hgt : a < (wordProd β₁ ⟨a + 1, ha⟩).1 := hβ_inB β₁ hβ1_fix ⟨a + 1, ha⟩ (by dsimp only; omega)
        rwa [hα1_fix _ hgt] at h0_eval
      -- Step B: `wordProd β₂ (v - 1) = a + 1` and `wordProd α₁ a = 0`!
      have hv_eval := hu_eval ⟨v - 1, by omega⟩
      rw [Equiv.swap_apply_right] at hv_eval
      have hβ2_in : a < (wordProd β₂ ⟨v - 1, by omega⟩).1 := hβ_inB β₂ hβ2_fix ⟨v - 1, by omega⟩ (by omega)
      rw [hα2_fix _ hβ2_in] at hv_eval
      have hβ2_end : wordProd β₂ ⟨v - 1, by omega⟩ = ⟨a + 1, ha⟩ := by
        by_contra hne
        have hne0 : wordProd β₂ ⟨v - 1, by omega⟩ ≠ ⟨a, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne] at hv_eval
        have hgt2 : a < (wordProd β₁ (wordProd β₂ ⟨v - 1, by omega⟩)).1 := hβ_inB β₁ hβ1_fix _ hβ2_in
        rw [hα1_fix _ hgt2] at hv_eval
        rw [hv_eval] at hgt2; dsimp only at hgt2; omega
      have hα1_a : wordProd α₁ ⟨a, by omega⟩ = ⟨0, by omega⟩ := by
        rw [hβ2_end, Equiv.swap_apply_right, hβ1_fix ⟨a, by omega⟩ le_rfl] at hv_eval
        exact hv_eval
      -- Now deduce that every edge of `L_a` occurs ONCE in `α₁` and ONCE in `α₂`,
      -- and every edge of `R_a` occurs ONCE in `β₁` and ONCE in `β₂`!
      have hmem_α1 : ∀ r (hr : r + 1 < v), r < a → pathEdge v r hr ∈ α₁ := by
        intro r hr hra
        by_contra hnm
        have hpres := path_word_preserves_cut hr (w := α₁) (fun e he => by
          have h1 := (List.mem_filter.mp he).2; simp only [isLeft, decide_eq_true_eq] at h1
          obtain ⟨j, hj, _, rfl⟩ := h1
          exact ⟨j, hj, fun h => hnm (by subst h; exact he), rfl⟩) ⟨a, by omega⟩
        rw [hα1_a] at hpres; simp at hpres; omega
      have hmem_α2 : ∀ r (hr : r + 1 < v), r < a → pathEdge v r hr ∈ α₂ := by
        intro r hr hra
        by_contra hnm
        have hpres := path_word_preserves_cut hr (w := α₂) (fun e he => by
          have h1 := (List.mem_filter.mp he).2; simp only [isLeft, decide_eq_true_eq] at h1
          obtain ⟨j, hj, _, rfl⟩ := h1
          exact ⟨j, hj, fun h => hnm (by subst h; exact he), rfl⟩) ⟨0, by omega⟩
        rw [hα2_0] at hpres; simp at hpres; omega
      have hmem_β1 : ∀ r (hr : r + 1 < v), a + 1 ≤ r → r < v - 1 → pathEdge v r hr ∈ β₁ := by
        intro r hr h1 h2
        by_contra hnm
        have hpres := path_word_preserves_cut hr (w := β₁) (fun e he => by
          have hm := (hu1_sub e (List.mem_filter.mp he).1).1
          simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at hm
          obtain ⟨j, rfl⟩ := hm
          exact ⟨j.1, by omega, fun h => hnm (by subst h; exact he), rfl⟩) ⟨a + 1, ha⟩
        rw [hβ1_a1] at hpres; simp at hpres; omega
      have hmem_β2 : ∀ r (hr : r + 1 < v), a + 1 ≤ r → r < v - 1 → pathEdge v r hr ∈ β₂ := by
        intro r hr h1 h2
        by_contra hnm
        have hpres := path_word_preserves_cut hr (w := β₂) (fun e he => by
          have hm := (hu2_sub e (List.mem_filter.mp he).1).1
          simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at hm
          obtain ⟨j, rfl⟩ := hm
          exact ⟨j.1, by omega, fun h => hnm (by subst h; exact he), rfl⟩) ⟨v - 1, by omega⟩
        rw [hβ2_end] at hpres; simp at hpres; omega
      -- Deduce exact counts of `α₁, α₂, β₁, β₂` from `hu_cnt`!
      have hcnt_α : ∀ e,
          α₁.count e = (if ∃ (r : ℕ) (hr : r + 1 < v), 0 ≤ r ∧ r < a ∧ e = pathEdge v r hr then 1 else 0) ∧
          α₂.count e = (if ∃ (r : ℕ) (hr : r + 1 < v), 0 ≤ r ∧ r < a ∧ e = pathEdge v r hr then 1 else 0) := by
        intro e
        by_cases hc : ∃ (r : ℕ) (hr : r + 1 < v), 0 ≤ r ∧ r < a ∧ e = pathEdge v r hr
        · rw [if_pos hc]
          obtain ⟨r, hr, _, hra, rfl⟩ := hc
          have hL : isLeft a (pathEdge v r hr) = true := by simp only [isLeft, decide_eq_true_eq]; exact ⟨r, hr, hra, rfl⟩
          have hne : pathEdge v r hr ≠ pathEdge v a ha := fun h => by
            have := pathEdge_inj hr ha h; omega
          have htot := hu_cnt (pathEdge v r hr) (Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩)
          rw [if_neg hne, hu_split] at htot
          simp only [List.count_append, List.count_singleton, beq_iff_eq, if_neg hne.symm] at htot
          have h1 : α₁.count (pathEdge v r hr) = u₁.count (pathEdge v r hr) := by
            simp [α₁, List.count_filter, hL]
          have h2 : α₂.count (pathEdge v r hr) = u₂.count (pathEdge v r hr) := by
            simp [α₂, List.count_filter, hL]
          have hp1 : 0 < α₁.count (pathEdge v r hr) := List.count_pos_iff.mpr (hmem_α1 r hr hra)
          have hp2 : 0 < α₂.count (pathEdge v r hr) := List.count_pos_iff.mpr (hmem_α2 r hr hra)
          omega
        · rw [if_neg hc]
          have hnf : isLeft a e = false := by
            simp only [isLeft, decide_eq_false_iff_not]
            rintro ⟨r, hr, hra, rfl⟩; exact hc ⟨r, hr, Nat.zero_le r, hra, rfl⟩
          constructor <;> rw [List.count_eq_zero] <;> intro hm <;>
            (have := (List.mem_filter.mp hm).2; rw [hnf] at this; exact Bool.false_ne_true this)
      have hcnt_β : ∀ e,
          β₁.count e = (if ∃ (r : ℕ) (hr : r + 1 < v), a + 1 ≤ r ∧ r < v - 1 ∧ e = pathEdge v r hr then 1 else 0) ∧
          β₂.count e = (if ∃ (r : ℕ) (hr : r + 1 < v), a + 1 ≤ r ∧ r < v - 1 ∧ e = pathEdge v r hr then 1 else 0) := by
        intro e
        by_cases hc : ∃ (r : ℕ) (hr : r + 1 < v), a + 1 ≤ r ∧ r < v - 1 ∧ e = pathEdge v r hr
        · rw [if_pos hc]
          obtain ⟨r, hr, h1r, h2r, rfl⟩ := hc
          have hR : isLeft a (pathEdge v r hr) = false := by
            simp only [isLeft, decide_eq_false_iff_not]
            rintro ⟨j, hj, hja, heq⟩; have := pathEdge_inj hr hj heq; omega
          have hne : pathEdge v r hr ≠ pathEdge v a ha := fun h => by
            have := pathEdge_inj hr ha h; omega
          have htot := hu_cnt (pathEdge v r hr) (Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩)
          rw [if_neg hne, hu_split] at htot
          simp only [List.count_append, List.count_singleton, beq_iff_eq, if_neg hne.symm] at htot
          have h1 : β₁.count (pathEdge v r hr) = u₁.count (pathEdge v r hr) := by
            simp [β₁, List.count_filter, hR]
          have h2 : β₂.count (pathEdge v r hr) = u₂.count (pathEdge v r hr) := by
            simp [β₂, List.count_filter, hR]
          have hp1 : 0 < β₁.count (pathEdge v r hr) := List.count_pos_iff.mpr (hmem_β1 r hr h1r h2r)
          have hp2 : 0 < β₂.count (pathEdge v r hr) := List.count_pos_iff.mpr (hmem_β2 r hr h1r h2r)
          omega
        · rw [if_neg hc]
          constructor <;> rw [List.count_eq_zero] <;> intro hm
          · obtain ⟨hm1, hf⟩ := List.mem_filter.mp hm
            have ⟨hP, hne⟩ := hu1_sub e hm1
            simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at hP
            obtain ⟨j, rfl⟩ := hP
            have hjgt : a + 1 ≤ j.1 := by
              have h1 : j.1 ≠ a := fun h => hne (by simp [pathEdge, h])
              have h2 : ¬ j.1 < a := fun hlt => by
                simp only [Bool.not_eq_true', isLeft, decide_eq_false_iff_not] at hf
                exact hf ⟨j.1, by omega, hlt, rfl⟩
              omega
            exact hc ⟨j.1, by omega, hjgt, j.2, rfl⟩
          · obtain ⟨hm2, hf⟩ := List.mem_filter.mp hm
            have ⟨hP, hne⟩ := hu2_sub e hm2
            simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at hP
            obtain ⟨j, rfl⟩ := hP
            have hjgt : a + 1 ≤ j.1 := by
              have h1 : j.1 ≠ a := fun h => hne (by simp [pathEdge, h])
              have h2 : ¬ j.1 < a := fun hlt => by
                simp only [Bool.not_eq_true', isLeft, decide_eq_false_iff_not] at hf
                exact hf ⟨j.1, by omega, hlt, rfl⟩
              omega
            exact hc ⟨j.1, by omega, hjgt, j.2, rfl⟩
      -- Apply Lemma 4 (`unique_single_use_path_word` & `_rev`) to pin down ALL FOUR subwords!
      have hα1_eq : α₁ = ascPathWord v 0 a (by omega) :=
        unique_single_use_path_word a 0 a (by omega) (by omega) (Nat.zero_le a) α₁
          (fun e => (hcnt_α e).1) hα1_a
      have hα2_eq : α₂ = (ascPathWord v 0 a (by omega)).reverse :=
        unique_single_use_path_word_rev (Nat.zero_le a) (by omega)
          (fun e => (hcnt_α e).2) hα2_0
      have hβ2_eq : β₂ = ascPathWord v (a + 1) (v - 1) (by omega) :=
        unique_single_use_path_word (v - 1 - (a + 1)) (a + 1) (v - 1) (by omega) rfl (by omega) β₂
          (fun e => (hcnt_β e).2) hβ2_end
      have hβ1_eq : β₁ = (ascPathWord v (a + 1) (v - 1) (by omega)).reverse :=
        unique_single_use_path_word_rev (by omega) (by omega)
          (fun e => (hcnt_β e).1) hβ1_a1
      -- Reconstruct `u = buildWord a ha (u₁.map (isLeft a)) (u₂.map (isLeft a))`!
      refine ⟨a, ha_lt, ?_⟩
      rw [dif_pos ha, Finset.mem_image]
      let m₁ := u₁.map (isLeft a)
      let m₂ := u₂.map (isLeft a)
      have hm_count_true : ∀ (w' : List (Sym2 (Fin v))),
          (w'.map (isLeft a)).count true = (w'.filter (isLeft a)).length := by
        intro w'; induction w' with
        | nil => simp
        | cons x t iht => cases h : isLeft a x <;> simp [List.filter_cons, h, iht]
      have hm_count_false : ∀ (w' : List (Sym2 (Fin v))),
          (w'.map (isLeft a)).count false = (w'.filter (fun e => !isLeft a e)).length := by
        intro w'; induction w' with
        | nil => simp
        | cons x t iht => cases h : isLeft a x <;> simp [List.filter_cons, h, iht]
      have hlen_m : ∀ (m : List Bool), m.length = m.count true + m.count false := by
        intro m
        have := sum_count_eq_length (S := ({true, false} : Finset Bool)) (w := m)
          (fun b _ => by cases b <;> simp)
        simpa using this.symm
      have hm1_mem : m₁ ∈ boolMasks (v - 2) a := by
        simp only [boolMasks, Finset.mem_filter, mem_wordsOfLen]
        have ht : m₁.count true = a := by rw [hm_count_true]; change α₁.length = a; rw [hα1_eq, hL_len a ha]
        have hf : m₁.count false = v - 2 - a := by
          rw [hm_count_false]; change β₁.length = v - 2 - a; rw [hβ1_eq]; simp [hR_len a ha]
        exact ⟨⟨by rw [hlen_m, ht, hf]; omega, fun b _ => by cases b <;> simp⟩, ht⟩
      have hm2_mem : m₂ ∈ boolMasks (v - 2) a := by
        simp only [boolMasks, Finset.mem_filter, mem_wordsOfLen]
        have ht : m₂.count true = a := by rw [hm_count_true]; change α₂.length = a; rw [hα2_eq]; simp [hL_len a ha]
        have hf : m₂.count false = v - 2 - a := by
          rw [hm_count_false]; change β₂.length = v - 2 - a; rw [hβ2_eq, hR_len a ha]
        exact ⟨⟨by rw [hlen_m, ht, hf]; omega, fun b _ => by cases b <;> simp⟩, ht⟩
      refine ⟨(m₁, m₂), Finset.mem_product.mpr ⟨hm1_mem, hm2_mem⟩, ?_⟩
      dsimp only [buildWord]
      rw [← hα2_eq, ← hα1_eq, ← hβ1_eq, ← hβ2_eq,
        interleaveList_map_filter, interleaveList_map_filter, ← hu_split]
    · -- Reverse inclusion: every `buildWord a ha m₁ m₂` is in `pathWords v hv`!
      rintro ⟨a, ha_lt, hu⟩
      have ha : a + 1 < v := by omega
      rw [dif_pos ha, Finset.mem_image] at hu
      obtain ⟨⟨m₁, m₂⟩, hm, rfl⟩ := hu
      obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hm
      have hm1' := hm1; have hm2' := hm2
      simp only [boolMasks, Finset.mem_filter, mem_wordsOfLen] at hm1' hm2'
      have hm1_f : m₁.count false = v - 2 - a := by
        have := sum_count_eq_length (S := ({true, false} : Finset Bool)) hm1'.1.2; simp at this; omega
      have hm2_f : m₂.count false = v - 2 - a := by
        have := sum_count_eq_length (S := ({true, false} : Finset Bool)) hm2'.1.2; simp at this; omega
      set α₁ := ascPathWord v 0 a (by omega)
      set β₁ := (ascPathWord v (a + 1) (v - 1) (by omega)).reverse
      set α₂ := α₁.reverse
      set β₂ := ascPathWord v (a + 1) (v - 1) (by omega)
      have hp1 := interleaveList_props (isLeft a) m₁ α₁ β₁
        (by rw [hm1'.2, hL_len a ha]) (by rw [hm1_f]; simp [β₁, hR_len a ha])
        (hL_true a ha) (fun y hy => hR_false a ha y (List.mem_reverse.mp hy))
      have hp2 := interleaveList_props (isLeft a) m₂ α₂ β₂
        (by rw [hm2'.2, List.length_reverse, hL_len a ha]) (by rw [hm2_f, hR_len a ha])
        (fun x hx => hL_true a ha x (List.mem_reverse.mp hx)) (hR_false a ha)
      simp only [pathWords, Finset.mem_filter, mem_wordsOfLen]
      refine ⟨⟨?_, ?_⟩, ?_, hbuild_prod a ha m₁ m₂ hm1 hm2⟩
      · have hlen1 : (interleaveList m₁ α₁ β₁).length = v - 2 := by
          have := congrArg List.length hp1.1; simp [hm1'.1.1] at this; exact this
        have hlen2 : (interleaveList m₂ α₂ β₂).length = v - 2 := by
          have := congrArg List.length hp2.1; simp [hm2'.1.1] at this; exact this
        change (interleaveList m₁ α₁ β₁ ++ [pathEdge v a ha] ++ interleaveList m₂ α₂ β₂).length = 2 * v - 3
        simp only [List.length_append, List.length_singleton, hlen1, hlen2]; omega
      · intro e he
        simp only [buildWord, List.mem_append, List.mem_singleton] at he
        rcases he with (h1 | rfl) | h2
        · cases hl : isLeft a e
          · have : e ∈ β₁ := hp1.2.2 ▸ List.mem_filter.mpr ⟨h1, by simp [hl]⟩
            obtain ⟨r, hr, _, h2r, rfl⟩ := (mem_ascPathWord_iff _ e).mp (List.mem_reverse.mp this)
            exact Finset.mem_image.mpr ⟨⟨r, h2r⟩, Finset.mem_univ _, rfl⟩
          · have : e ∈ α₁ := hp1.2.1 ▸ List.mem_filter.mpr ⟨h1, hl⟩
            obtain ⟨r, hr, _, h2r, rfl⟩ := (mem_ascPathWord_iff _ e).mp this
            exact Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨a, ha_lt⟩, Finset.mem_univ _, rfl⟩
        · cases hl : isLeft a e
          · have : e ∈ β₂ := hp2.2.2 ▸ List.mem_filter.mpr ⟨h2, by simp [hl]⟩
            obtain ⟨r, hr, _, h2r, rfl⟩ := (mem_ascPathWord_iff _ e).mp this
            exact Finset.mem_image.mpr ⟨⟨r, h2r⟩, Finset.mem_univ _, rfl⟩
          · have : e ∈ α₂ := hp2.2.1 ▸ List.mem_filter.mpr ⟨h2, hl⟩
            obtain ⟨r, hr, _, h2r, rfl⟩ := (mem_ascPathWord_iff _ e).mp (List.mem_reverse.mp this)
            exact Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩
      · intro e he
        simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨j, rfl⟩ := he
        simp only [buildWord, List.mem_append, List.mem_singleton]
        by_cases hj1 : j.1 < a
        · left; left
          have hmemA : pathEdge v j.1 (by omega) ∈ α₁ :=
            (mem_ascPathWord_iff _ _).mpr ⟨j.1, by omega, Nat.zero_le _, hj1, rfl⟩
          rw [← hp1.2.1] at hmemA
          exact (List.mem_filter.mp hmemA).1
        · by_cases hj2 : j.1 = a
          · left; right; simp [pathEdge, hj2]
          · right
            have hmemB : pathEdge v j.1 (by omega) ∈ β₂ :=
              (mem_ascPathWord_iff _ _).mpr ⟨j.1, by omega, by omega, j.2, rfl⟩
            rw [← hp2.2.2] at hmemB
            exact (List.mem_filter.mp hmemB).1
  -- Disjointness across `a` and exact cardinality of each `piece a`!
  have hcount_in_build : ∀ a (ha : a + 1 < v) (m₁ m₂ : List Bool),
      m₁ ∈ boolMasks (v - 2) a → m₂ ∈ boolMasks (v - 2) a →
      (buildWord a ha m₁ m₂).count (pathEdge v a ha) = 1 := by
    intro a ha m₁ m₂ hm1 hm2
    simp only [boolMasks, Finset.mem_filter, mem_wordsOfLen] at hm1 hm2
    have hm1_f : m₁.count false = v - 2 - a := by
      have := sum_count_eq_length (S := ({true, false} : Finset Bool)) hm1.1.2; simp at this; omega
    have hm2_f : m₂.count false = v - 2 - a := by
      have := sum_count_eq_length (S := ({true, false} : Finset Bool)) hm2.1.2; simp at this; omega
    have hp1 := interleaveList_props (isLeft a) m₁ (ascPathWord v 0 a (by omega))
      (ascPathWord v (a + 1) (v - 1) (by omega)).reverse
      (by rw [hm1.2, hL_len a ha]) (by rw [hm1_f]; simp [hR_len a ha])
      (hL_true a ha) (fun y hy => hR_false a ha y (List.mem_reverse.mp hy))
    have hp2 := interleaveList_props (isLeft a) m₂ (ascPathWord v 0 a (by omega)).reverse
      (ascPathWord v (a + 1) (v - 1) (by omega))
      (by rw [hm2.2]; simp [hL_len a ha]) (by rw [hm2_f, hR_len a ha])
      (fun x hx => hL_true a ha x (List.mem_reverse.mp hx)) (hR_false a ha)
    have hna_L : isLeft a (pathEdge v a ha) = false := by
      simp only [isLeft, decide_eq_false_iff_not]
      rintro ⟨j, hj, hja, heq⟩; have := pathEdge_inj ha hj heq; omega
    have hnot1 : pathEdge v a ha ∉ interleaveList m₁ (ascPathWord v 0 a (by omega))
        (ascPathWord v (a + 1) (v - 1) (by omega)).reverse := by
      intro hm
      have h1 : pathEdge v a ha ∈ (ascPathWord v (a + 1) (v - 1) (by omega)).reverse :=
        hp1.2.2 ▸ List.mem_filter.mpr ⟨hm, by simp [hna_L]⟩
      obtain ⟨r, hr, h1r, _, heq⟩ := (mem_ascPathWord_iff _ _).mp (List.mem_reverse.mp h1)
      have := pathEdge_inj ha hr heq; omega
    have hnot2 : pathEdge v a ha ∉ interleaveList m₂ (ascPathWord v 0 a (by omega)).reverse
        (ascPathWord v (a + 1) (v - 1) (by omega)) := by
      intro hm
      have h2 : pathEdge v a ha ∈ ascPathWord v (a + 1) (v - 1) (by omega) :=
        hp2.2.2 ▸ List.mem_filter.mpr ⟨hm, by simp [hna_L]⟩
      obtain ⟨r, hr, h1r, _, heq⟩ := (mem_ascPathWord_iff _ _).mp h2
      have := pathEdge_inj ha hr heq; omega
    simp [buildWord, List.count_append, List.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]
  have hdisj : (Finset.range (v - 1) : Set ℕ).PairwiseDisjoint piece := by
    intro a₁ ha₁ a₂ ha₂ hne
    change Disjoint (piece a₁) (piece a₂)
    rw [Finset.disjoint_left]
    intro u h1 h2
    have ha1 : a₁ + 1 < v := by rw [Finset.mem_coe, Finset.mem_range] at ha₁; omega
    have ha2 : a₂ + 1 < v := by rw [Finset.mem_coe, Finset.mem_range] at ha₂; omega
    simp only [piece, dif_pos ha1, dif_pos ha2, Finset.mem_image, Finset.mem_product] at h1 h2
    obtain ⟨⟨m₁, m₂⟩, ⟨hm1, hm2⟩, rfl⟩ := h1
    obtain ⟨⟨n₁, n₂⟩, ⟨hn1, hn2⟩, heq⟩ := h2
    -- In `buildWord a₁`, `pathEdge a₂` occurs TWICE (since `a₂ ≠ a₁`), contradicting `hcount_in_build a₂`!
    have hcnt2 : (buildWord a₁ ha1 m₁ m₂).count (pathEdge v a₂ ha2) = 1 := by
      rw [← heq]; exact hcount_in_build a₂ ha2 n₁ n₂ hn1 hn2
    -- Compute `(buildWord a₁ ha₁ m₁ m₂).count (pathEdge v a₂ ha2) = 2`!
    have hm1' := hm1; have hm2' := hm2
    simp only [boolMasks, Finset.mem_filter, mem_wordsOfLen] at hm1' hm2'
    have hm1_f : m₁.count false = v - 2 - a₁ := by
      have := sum_count_eq_length (S := ({true, false} : Finset Bool)) hm1'.1.2; simp at this; omega
    have hm2_f : m₂.count false = v - 2 - a₁ := by
      have := sum_count_eq_length (S := ({true, false} : Finset Bool)) hm2'.1.2; simp at this; omega
    have hp1 := interleaveList_props (isLeft a₁) m₁ (ascPathWord v 0 a₁ (by omega))
      (ascPathWord v (a₁ + 1) (v - 1) (by omega)).reverse
      (by rw [hm1'.2, hL_len a₁ ha1]) (by rw [hm1_f]; simp [hR_len a₁ ha1])
      (hL_true a₁ ha1) (fun y hy => hR_false a₁ ha1 y (List.mem_reverse.mp hy))
    have hp2 := interleaveList_props (isLeft a₁) m₂ (ascPathWord v 0 a₁ (by omega)).reverse
      (ascPathWord v (a₁ + 1) (v - 1) (by omega))
      (by rw [hm2'.2]; simp [hL_len a₁ ha1]) (by rw [hm2_f, hR_len a₁ ha1])
      (fun x hx => hL_true a₁ ha1 x (List.mem_reverse.mp hx)) (hR_false a₁ ha1)
    by_cases hlt : a₂ < a₁
    · have hL2 : isLeft a₁ (pathEdge v a₂ ha2) = true := by simp only [isLeft, decide_eq_true_eq]; exact ⟨a₂, ha2, hlt, rfl⟩
      have hc1 : (interleaveList m₁ (ascPathWord v 0 a₁ (by omega))
          (ascPathWord v (a₁ + 1) (v - 1) (by omega)).reverse).count (pathEdge v a₂ ha2) = 1 := by
        have := List.count_filter (p := isLeft a₁) (a := pathEdge v a₂ ha2)
          (l := interleaveList m₁ (ascPathWord v 0 a₁ (by omega))
            (ascPathWord v (a₁ + 1) (v - 1) (by omega)).reverse) hL2
        rw [hp1.2.1, count_ascPathWord] at this
        simpa [hlt] using this.symm
      have hc2 : (interleaveList m₂ (ascPathWord v 0 a₁ (by omega)).reverse
          (ascPathWord v (a₁ + 1) (v - 1) (by omega))).count (pathEdge v a₂ ha2) = 1 := by
        have := List.count_filter (p := isLeft a₁) (a := pathEdge v a₂ ha2)
          (l := interleaveList m₂ (ascPathWord v 0 a₁ (by omega)).reverse
            (ascPathWord v (a₁ + 1) (v - 1) (by omega))) hL2
        rw [hp2.2.1, List.count_reverse, count_ascPathWord] at this
        simpa [hlt] using this.symm
      simp only [buildWord, List.count_append, hc1, hc2] at hcnt2; omega
    · have hgt : a₁ + 1 ≤ a₂ := by omega
      have hR2 : isLeft a₁ (pathEdge v a₂ ha2) = false := by
        simp only [isLeft, decide_eq_false_iff_not]
        rintro ⟨j, hj, hja, heq'⟩; have := pathEdge_inj ha2 hj heq'; omega
      have hc1 : (interleaveList m₁ (ascPathWord v 0 a₁ (by omega))
          (ascPathWord v (a₁ + 1) (v - 1) (by omega)).reverse).count (pathEdge v a₂ ha2) = 1 := by
        have := List.count_filter (p := fun e => !isLeft a₁ e) (a := pathEdge v a₂ ha2)
          (l := interleaveList m₁ (ascPathWord v 0 a₁ (by omega))
            (ascPathWord v (a₁ + 1) (v - 1) (by omega)).reverse) (by simp [hR2])
        rw [hp1.2.2, List.count_reverse, count_ascPathWord] at this
        simpa [hgt, show a₂ < v - 1 by omega] using this.symm
      have hc2 : (interleaveList m₂ (ascPathWord v 0 a₁ (by omega)).reverse
          (ascPathWord v (a₁ + 1) (v - 1) (by omega))).count (pathEdge v a₂ ha2) = 1 := by
        have := List.count_filter (p := fun e => !isLeft a₁ e) (a := pathEdge v a₂ ha2)
          (l := interleaveList m₂ (ascPathWord v 0 a₁ (by omega)).reverse
            (ascPathWord v (a₁ + 1) (v - 1) (by omega))) (by simp [hR2])
        rw [hp2.2.2, count_ascPathWord] at this
        simpa [hgt, show a₂ < v - 1 by omega] using this.symm
      simp only [buildWord, List.count_append, hc1, hc2] at hcnt2; omega
  rw [hdecomp, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun a ha_mem => ?_
  have ha : a + 1 < v := by rw [Finset.mem_range] at ha_mem; omega
  simp only [piece, dif_pos ha]
  rw [Finset.card_image_of_injOn, Finset.card_product, card_boolMasks, sq]
  rintro ⟨m₁, m₂⟩ h1 ⟨n₁, n₂⟩ h2 heq
  simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
  -- Extract `m₁ = n₁` and `m₂ = n₂` by splitting at the unique occurrence of `pathEdge v a ha`!
  have hcnt_m := hcount_in_build a ha m₁ m₂ h1.1 h1.2
  have hcnt_n := hcount_in_build a ha n₁ n₂ h2.1 h2.2
  have hnot_m1 : pathEdge v a ha ∉ interleaveList m₁ (ascPathWord v 0 a (by omega))
      (ascPathWord v (a + 1) (v - 1) (by omega)).reverse := by
    simp only [buildWord, List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at hcnt_m
    exact List.count_eq_zero.mp (by omega)
  have hnot_n1 : pathEdge v a ha ∉ interleaveList n₁ (ascPathWord v 0 a (by omega))
      (ascPathWord v (a + 1) (v - 1) (by omega)).reverse := by
    simp only [buildWord, List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at hcnt_n
    exact List.count_eq_zero.mp (by omega)
  obtain ⟨hu1_eq, hu2_eq⟩ := split_first_unique (by simpa [buildWord, List.append_assoc] using heq)
    hnot_m1 hnot_n1
  have hm_eq : ∀ (m n : List Bool) (xs ys : List (Sym2 (Fin v))),
      m ∈ boolMasks (v - 2) a → n ∈ boolMasks (v - 2) a →
      xs.length = a → ys.length = v - 2 - a →
      (∀ x ∈ xs, isLeft a x = true) → (∀ y ∈ ys, isLeft a y = false) →
      interleaveList m xs ys = interleaveList n xs ys → m = n := by
    intro m n xs ys hm hn hxs hys hxt hyf hil
    simp only [boolMasks, Finset.mem_filter, mem_wordsOfLen] at hm hn
    have hmf : m.count false = v - 2 - a := by
      have := sum_count_eq_length (S := ({true, false} : Finset Bool)) hm.1.2; simp at this; omega
    have hnf : n.count false = v - 2 - a := by
      have := sum_count_eq_length (S := ({true, false} : Finset Bool)) hn.1.2; simp at this; omega
    have hpm := (interleaveList_props (isLeft a) m xs ys (by omega) (by omega) hxt hyf).1
    have hpn := (interleaveList_props (isLeft a) n xs ys (by omega) (by omega) hxt hyf).1
    rw [← hpm, hil, hpn]
  exact Prod.ext
    (hm_eq m₁ n₁ _ _ h1.1 h2.1 (hL_len a ha) (by simp [hR_len a ha])
      (hL_true a ha) (fun y hy => hR_false a ha y (List.mem_reverse.mp hy)) hu1_eq)
    (hm_eq m₂ n₂ _ _ h1.2 h2.2 (by simp [hL_len a ha]) (hR_len a ha)
      (fun x hx => hL_true a ha x (List.mem_reverse.mp hx)) (hR_false a ha) hu2_eq)

/-- The genus-zero transposition word count `c_{2(v-1)}(C_v)`. -/
noncomputable def c_cycle (v : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin (2 * (v - 1)) → Sym2 (Fin v) =>
    (∀ i, w i ∈ edgeFin (cycleGraph v)) ∧
    (∀ e ∈ edgeFin (cycleGraph v), ∃ i, w i = e) ∧
    wordProd (List.ofFn w) = 1).card

/-- **Conjecture 1(ii) (`arXiv:2610.14373v1`) — Exact formula for cycles:**
For every `v ≥ 3`, `c_{2(v-1)}(C_v) = v * (v - 1)^2 * catalan (v - 2)`. -/
theorem conjecture1_cycles (v : ℕ) (hv : 3 ≤ v) :
    c_cycle v = v * (v - 1) ^ 2 * catalan (v - 2) := by
  have hbij : c_cycle v = (cycleWords v).card := by
    unfold c_cycle
    refine Finset.card_bij (fun w _ => List.ofFn w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [cycleWords, Finset.mem_filter, mem_wordsOfLen]
      exact ⟨⟨by simp, fun e he => by rw [List.mem_ofFn] at he; rcases he with ⟨i, rfl⟩; exact hw.1 i⟩,
        fun e he => by rw [List.mem_ofFn]; exact hw.2.1 e he, hw.2.2⟩
    · intro w₁ _ w₂ _ heq; exact List.ofFn_injective heq
    · intro l hl
      simp only [cycleWords, Finset.mem_filter, mem_wordsOfLen] at hl
      obtain ⟨⟨hlen, hsub⟩, hsurj, hprod⟩ := hl
      let w : Fin (2 * (v - 1)) → Sym2 (Fin v) := fun i => l[i.1]'(by omega)
      have hof : List.ofFn w = l := by
        apply List.ext_getElem (by simp [hlen])
        intro i h1 h2; simp [w]
      refine ⟨w, ?_, hof⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => hsub _ (List.getElem_mem _), fun e he => ?_, by rw [hof]; exact hprod⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hsurj e he)
      exact ⟨⟨i, by omega⟩, rfl⟩
  rw [hbij, card_cycleWords_eq hv, card_pathWords_eq hv]
  have hcat : (v - 1) * catalan (v - 2) = (2 * (v - 2)).choose (v - 2) := by
    have h1 := succ_mul_catalan_eq_centralBinom (v - 2)
    have h2 : v - 2 + 1 = v - 1 := by omega
    rw [h2] at h1
    simpa [Nat.centralBinom] using h1
  rw [← hcat]
  ring

end CyclesConjecture1ii

end Math22.P04
