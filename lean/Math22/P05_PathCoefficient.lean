import Math22.P04_TreesStars
import Mathlib.Algebra.Polynomial.Coeff

/-! Colouring double-occurrence words on a forest and the linear coefficient
of the colouring polynomial for a path. Path edges are numbered from zero. -/

namespace Math22.TranspositionMoments

open Math22.P04 Polynomial

section Forest

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- In a double-occurrence word on a forest, every monochromatic subword
has identity product exactly when incident interlacing edges have different colours. -/
theorem colored_wordProd_iff {G : SimpleGraph V} (hG : G.IsAcyclic)
    {w : List (Sym2 V)} (hw : DoubleOccurrence (edgeFin G) w) (color : Sym2 V → C) :
    (∀ c, wordProd (w.filter fun e => decide (color e = c)) = 1) ↔
      ∀ a b : Sym2 V, a ≠ b → (∃ x, x ∈ a ∧ x ∈ b) →
        [a,b,a,b].Sublist w → color a ≠ color b := by
  classical
  let graph (c : C) := G.deleteEdges {e | color e ≠ c}
  have hcount (c : C) : DoubleOccurrence (edgeFin (graph c))
      (w.filter fun e => decide (color e = c)) := by
    intro e
    have hmem : e ∈ edgeFin (graph c) ↔ e ∈ edgeFin G ∧ color e = c := by
      simp [graph, edgeFin, SimpleGraph.edgeSet_deleteEdges]
    by_cases h : color e = c
    · simpa [h, hmem] using hw e
    · have hnot : e ∉ w.filter (fun f => decide (color f = c)) := by simp [h]
      simp [List.count_eq_zero.mpr hnot, hmem, h]
  have localIff (c : C) :
      wordProd (w.filter fun e => decide (color e = c)) = 1 ↔
        ∀ x : V, NonCrossing (incidentSubword x (w.filter fun e => decide (color e = c))) := by
    constructor
    · apply nonCrossing_of_wordProd_eq_one_acyclic _ (graph c) _
          (hG.anti (SimpleGraph.deleteEdges_le _)) rfl (hcount c)
    · exact wordProd_eq_one_of_nonCrossing _ _ _ rfl (hcount c)
  constructor
  · intro h a b hab ⟨x, hxa, hxb⟩ hs hc
    apply (localIff _ |>.mp (h (color b))) x a b hab
    simpa [incidentSubword, hxa, hxb, hc] using
      ((hs.filter (fun e => decide (color e = color b))).filter (fun e => decide (x ∈ e)))
  · intro h c
    apply (localIff c).mpr
    intro x a b hab hs
    have ha := hs.subset (show a ∈ [a,b,a,b] by simp)
    have hb := hs.subset (show b ∈ [a,b,a,b] by simp)
    simp only [incidentSubword, List.mem_filter, decide_eq_true_eq] at ha hb
    have hs' : [a,b,a,b].Sublist w :=
      (hs.trans (List.filter_sublist (p := fun e => decide (x ∈ e)))).trans List.filter_sublist
    exact h a b hab ⟨x, ha.2, hb.2⟩ hs' (ha.1.2.trans hb.1.2.symm)

end Forest

/-- An edge in the crossing graph of a word on consecutive path-edge labels. -/
def crossing (w : List ℕ) (i : ℕ) : Prop :=
  [i, i+1, i, i+1].Sublist w ∨ [i+1, i, i+1, i].Sublist w

instance (w : List ℕ) (i : ℕ) : Decidable (crossing w i) := by
  unfold crossing
  infer_instance

/-- Flags mark the edges present in a subgraph of a path. After the first
colour, each flagged step excludes the preceding colour. -/
noncomputable def tailPolynomial : List Bool → ℤ[X]
  | [] => 1
  | b :: bs => (if b then X - 1 else X) * tailPolynomial bs

noncomputable def coloringPolynomial (flags : List Bool) : ℤ[X] := X * tailPolynomial flags

private theorem tailPolynomial_constant (flags : List Bool) :
    (tailPolynomial flags).coeff 0 =
      if false ∈ flags then 0 else (-1 : ℤ) ^ flags.length := by
  induction flags with
  | nil => simp [tailPolynomial]
  | cons b bs ih =>
    cases b <;> by_cases h : false ∈ bs <;>
      simp [tailPolynomial, sub_mul, ih, h, pow_succ, mul_comm]

theorem coloringPolynomial_linear (flags : List Bool) :
    (coloringPolynomial flags).coeff 1 =
      if false ∈ flags then 0 else (-1 : ℤ) ^ flags.length := by
  simpa [coloringPolynomial] using tailPolynomial_constant flags

/-- All distinct words over the specified path edges using each edge twice. -/
noncomputable def pathDoubleWords (j : ℕ) : Finset (List ℕ) := by
  classical
  exact (wordsOfLen (Finset.range j) (2*j)).filter (DoubleOccurrence (Finset.range j))

def crossingFlags (r : ℕ) (w : List ℕ) : List Bool :=
  (List.range r).map fun i => decide (crossing w i)

/-- Sum of the colouring polynomials over all top-degree words of the path
with `r+1` edges. -/
noncomputable def pathColorSum (r : ℕ) : ℤ[X] :=
  ∑ w ∈ pathDoubleWords (r+1), coloringPolynomial (crossingFlags r w)

private theorem adjacent_sublist_range {i j : ℕ} (h : i+1 < j) :
    [i,i+1].Sublist (List.range j) := by
  have hi : [i].Sublist (List.range (i+1)) := List.singleton_sublist.mpr (by simp)
  have hpair := hi.append (List.Sublist.refl [i+1])
  exact (show [i,i+1].Sublist (List.range (i+2)) by rwa [List.range_succ (n := i+1)]).trans
    (List.range_sublist.mpr (by omega))

private theorem all_crossing_witness (r : ℕ) :
    ∃ w ∈ pathDoubleWords (r+1), false ∉ crossingFlags r w := by
  classical
  let l := List.range (r+1)
  refine ⟨l ++ l, Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr ⟨by simp [l]; omega, ?_⟩, ?_⟩, ?_⟩
  · simp [l]
  · intro i
    by_cases hi : i < r+1 <;> simp [l, List.count_range, hi]
  · intro h
    obtain ⟨i, hi, hf⟩ := List.mem_map.mp h
    have hs := adjacent_sublist_range (i := i) (j := r+1) (by have := List.mem_range.mp hi; omega)
    have hc : crossing (l ++ l) i := Or.inl (hs.append hs)
    simp [hc] at hf

/-- A signed, strictly positive count. The witness is two successive copies
of the increasing list of edge labels. -/
theorem pathColorSum_linear (r : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (pathColorSum r).coeff 1 = (-1 : ℤ)^r * n := by
  classical
  let W := (pathDoubleWords (r+1)).filter fun w => false ∉ crossingFlags r w
  obtain ⟨w, hw, hc⟩ := all_crossing_witness r
  refine ⟨W.card, Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw,hc⟩⟩, ?_⟩
  rw [pathColorSum, finsetSum_coeff]
  simp_rw [coloringPolynomial_linear]
  have hlen (w : List ℕ) : (crossingFlags r w).length = r := by simp [crossingFlags]
  simp_rw [hlen]
  calc
    _ = ∑ w ∈ pathDoubleWords (r+1),
        if false ∉ crossingFlags r w then (-1 : ℤ)^r else 0 := by
          apply Finset.sum_congr rfl
          intro w hw
          by_cases h : false ∈ crossingFlags r w <;> simp [h]
    _ = _ := by rw [← Finset.sum_filter]; simp [W, mul_comm]

theorem pathColorSum_linear_ne_zero (r : ℕ) : (pathColorSum r).coeff 1 ≠ 0 := by
  obtain ⟨n, hn, h⟩ := pathColorSum_linear r
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by exact_mod_cast hn.ne')

end Math22.TranspositionMoments
