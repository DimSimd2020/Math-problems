import Math22.P04_TreesStars
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.Partition.Finpartition

/-! # Support coloring polynomials for transposition words -/

namespace Math22.P05

open Classical BigOperators Polynomial P04

/-- Take the letters of a word in the given block of positions, in their original order. -/
def partitionSubword {α : Type*} {n : ℕ} (w : Fin n → α) (block : Finset (Fin n)) : List α :=
  ((List.finRange n).filter fun i => decide (i ∈ block)).map w

theorem mem_partitionSubword {α : Type*} {n : ℕ} {w : Fin n → α}
    {block : Finset (Fin n)} {a : α} : a ∈ partitionSubword w block ↔ ∃ i ∈ block, w i = a := by
  simp [partitionSubword]

theorem partitionSubword_sublist {α : Type*} {n : ℕ}
    (w : Fin n → α) (block : Finset (Fin n)) : (partitionSubword w block).Sublist (List.ofFn w) := by
  rw [List.ofFn_eq_map]
  exact List.filter_sublist.map w

@[simp] theorem partitionSubword_univ {α : Type*} {n : ℕ} (w : Fin n → α) :
    partitionSubword w Finset.univ = List.ofFn w := by
  rw [partitionSubword, List.ofFn_eq_map]
  simp

@[simp] theorem partitionSubword_length {α : Type*} {n : ℕ}
    (w : Fin n → α) (block : Finset (Fin n)) :
    (partitionSubword w block).length = block.card := by
  rw [partitionSubword, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  simp

theorem count_partitionSubword {α : Type*} [DecidableEq α] {n : ℕ}
    (w : Fin n → α) (block : Finset (Fin n)) (e : α) :
    (partitionSubword w block).count e = (block.filter fun i => w i = e).card := by
  rw [List.count_eq_length_filter, partitionSubword, List.filter_map, List.length_map,
    List.filter_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  congr 1
  ext i
  simp [and_comm, Function.comp_def]

/-- A partition is admissible when the subword on each block multiplies to the identity.
Assigning distinct colors to its blocks gives the falling-factorial contribution. -/
noncomputable def admissiblePartitions {V : Type*} [DecidableEq V] {n : ℕ}
    (w : Fin n → Sym2 V) : Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
  Finset.univ.filter fun P => ∀ b ∈ P.parts, wordProd (partitionSubword w b) = 1

/-- Words with support equal to the edge set, including words with nonidentity total product. -/
noncomputable def coveringWords {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    Finset (Fin n → Sym2 V) :=
  Finset.univ.filter fun w =>
    (∀ i, w i ∈ edgeFin G) ∧ (∀ e ∈ edgeFin G, ∃ i, w i = e)

/-- A word's coloring polynomial, grouped by the partition into nonempty color classes. -/
noncomputable def wordColorPolynomial {V : Type*} [DecidableEq V] {n : ℕ}
    (w : Fin n → Sym2 V) : ℤ[X] :=
  ∑ P ∈ admissiblePartitions w,
    ∏ j ∈ Finset.range P.parts.card, (X - C (j : ℤ))

/-- The sum of the coloring polynomials of words covering exactly the edge set. -/
noncomputable def supportColorPolynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) : ℤ[X] :=
  ∑ w ∈ coveringWords G n, wordColorPolynomial w

/-- The coloring polynomial of all words using edges of the graph. -/
noncomputable def momentColorPolynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) : ℤ[X] :=
  ∑ w ∈ (Finset.univ.filter fun w : Fin n → Sym2 V => ∀ i, w i ∈ edgeFin G),
    wordColorPolynomial w

/-- Grouping by the edge support gives an exact polynomial identity. -/
theorem momentColorPolynomial_eq_sum_supports {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) :
    momentColorPolynomial G n = ∑ A ∈ (edgeFin G).powerset,
      supportColorPolynomial (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))) n := by
  classical
  let words := Finset.univ.filter fun w : Fin n → Sym2 V => ∀ i, w i ∈ edgeFin G
  let edges (w : Fin n → Sym2 V) := Finset.univ.image w
  have hmaps : ∀ w ∈ words, edges w ∈ (edgeFin G).powerset := by
    intro w hw
    apply Finset.mem_powerset.mpr
    simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hw i
  change (∑ w ∈ words, wordColorPolynomial w) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hA' := Finset.mem_powerset.mp hA
  have hedge : edgeFin (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))) = A := by
    ext e
    rw [mem_edgeFin, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨And.left, fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFin.mp (hA' he))⟩⟩
  unfold supportColorPolynomial
  apply Finset.sum_congr _ fun _ _ => rfl
  ext w
  simp only [words, edges, coveringWords, hedge, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hw⟩
    refine ⟨fun i => hw ▸ Finset.mem_image_of_mem w (Finset.mem_univ i), fun e he => ?_⟩
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (hw.symm ▸ he)
    exact ⟨i, heq⟩
  · rintro ⟨hsub, hcover⟩
    refine ⟨fun i => hA' (hsub i), Finset.Subset.antisymm ?_ ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hsub i
    · intro e he
      obtain ⟨i, rfl⟩ := hcover e he
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The support coefficient `[X¹]` in the cumulant expansion. -/
noncomputable def supportCumulant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) : ℤ :=
  (supportColorPolynomial G n).coeff 1

/-- Positions have the same part exactly when they receive the same color. -/
noncomputable def colorPartition {n k : ℕ} (c : Fin n → Fin k) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (Setoid.ker c)

theorem mem_colorPartition_part {n k : ℕ} (c : Fin n → Fin k) (i j : Fin n) :
    j ∈ (colorPartition c).part i ↔ c i = c j :=
  Finpartition.mem_part_ofSetoid_iff_rel

private theorem colorPartition_eq_iff {n k : ℕ} {c : Fin n → Fin k}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    colorPartition c = P ↔ ∀ i j, c i = c j ↔ P.part i = P.part j := by
  have hpart (Q : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
      j ∈ Q.part i ↔ Q.part i = Q.part j :=
    (Q.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).trans eq_comm
  constructor
  · intro h i j
    rw [← h, ← hpart, mem_colorPartition_part]
  · intro h
    have hsame (i : Fin n) : (colorPartition c).part i = P.part i := by
      ext j
      rw [mem_colorPartition_part, h, hpart]
    apply Finpartition.ext
    ext b
    constructor
    · intro hb
      obtain ⟨i, _, rfl⟩ := (colorPartition c).part_surjOn hb
      rw [hsame]
      simp
    · intro hb
      obtain ⟨i, _, rfl⟩ := P.part_surjOn hb
      rw [← hsame]
      simp

private noncomputable def coloringFiberEquiv {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (k : ℕ) :
    {c : Fin n → Fin k // colorPartition c = P} ≃ (P.parts ↪ Fin k) := by
  let part (i : Fin n) : P.parts := ⟨P.part i, P.part_mem.mpr (Finset.mem_univ _)⟩
  let rep (b : P.parts) : Fin n := (P.nonempty_of_mem_parts b.2).choose
  have hrep (b : P.parts) : part (rep b) = b :=
    Subtype.ext (P.part_eq_of_mem b.2 (P.nonempty_of_mem_parts b.2).choose_spec)
  have hpart {i j : Fin n} : part i = part j ↔ P.part i = P.part j :=
    Subtype.ext_iff
  refine
    { toFun := fun c => ⟨fun b => c.val (rep b), ?_⟩
      invFun := fun f => ⟨fun i => f (part i), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro b b' h
    have he := (colorPartition_eq_iff.mp c.2 _ _).mp h
    simpa only [hrep] using hpart.mpr he
  · exact colorPartition_eq_iff.mpr fun _ _ => f.injective.eq_iff.trans hpart
  · intro c
    apply Subtype.ext
    funext i
    exact (colorPartition_eq_iff.mp c.2 _ _).mpr (hpart.mp (hrep (part i)))
  · intro f
    apply Function.Embedding.ext
    intro b
    exact congrArg f (hrep b)

/-- Valid colorings with `k` available colors. The subword in every color must have
identity product, and unused colors give the empty subword. -/
noncomputable def admissibleColorings {V : Type*} [DecidableEq V] {n : ℕ}
    (w : Fin n → Sym2 V) (k : ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter fun c => ∀ j,
    wordProd (partitionSubword w (Finset.univ.filter fun i => c i = j)) = 1

private theorem part_eq_colorFiber {n k : ℕ} (c : Fin n → Fin k) (i : Fin n) :
    (colorPartition c).part i = Finset.univ.filter fun j => c j = c i := by
  ext j
  simp [mem_colorPartition_part, eq_comm]

theorem mem_admissibleColorings_iff {V : Type*} [DecidableEq V] {n k : ℕ}
    {w : Fin n → Sym2 V} {c : Fin n → Fin k} :
    c ∈ admissibleColorings w k ↔ colorPartition c ∈ admissiblePartitions w := by
  classical
  simp only [admissibleColorings, admissiblePartitions, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h b hb
    obtain ⟨i, _, rfl⟩ := (colorPartition c).part_surjOn hb
    rw [part_eq_colorFiber]
    exact h (c i)
  · intro h j
    by_cases hj : ∃ i, c i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [← part_eq_colorFiber]
      exact h _ ((colorPartition c).part_mem.mpr (Finset.mem_univ i))
    · have hEmpty : (Finset.univ.filter fun i => c i = j) = ∅ := by
        ext i
        have hi : c i ≠ j := fun h => hj ⟨i, h⟩
        simp [hi]
      simp [hEmpty, partitionSubword]

private theorem eval_color_fallingFactorial (k b : ℕ) :
    (∏ j ∈ Finset.range b, (X - C (j : ℤ))).eval (k : ℤ) =
      (k.descFactorial b : ℤ) := by
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  by_cases hb : b ≤ k
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j hj =>
      (Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hb)).symm
  · have hkb : k < b := Nat.lt_of_not_ge hb
    rw [Nat.descFactorial_of_lt hkb, Nat.cast_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hkb) (sub_self _)

theorem eval_wordColorPolynomial {V : Type*} [DecidableEq V] {n : ℕ}
    (w : Fin n → Sym2 V) (k : ℕ) :
    (wordColorPolynomial w).eval (k : ℤ) = ((admissibleColorings w k).card : ℤ) := by
  classical
  rw [wordColorPolynomial, eval_finsetSum, Finset.card_eq_sum_card_fiberwise
    (fun c hc => mem_admissibleColorings_iff.mp hc), Nat.cast_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [eval_color_fallingFactorial]
  suffices h : ((admissibleColorings w k).filter (fun c => colorPartition c = P)).card =
      k.descFactorial P.parts.card by rw [h]
  let e : ((admissibleColorings w k).filter (fun c => colorPartition c = P)) ≃
      {c : Fin n → Fin k // colorPartition c = P} :=
    { toFun := fun c => ⟨c.val, (Finset.mem_filter.mp c.2).2⟩
      invFun := fun c => ⟨c.val, Finset.mem_filter.mpr
        ⟨mem_admissibleColorings_iff.mpr (c.2.symm ▸ hP), c.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Fintype.card ↥((admissibleColorings w k).filter (fun c => colorPartition c = P)) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (P.parts ↪ Fin k) := Fintype.card_congr (e.trans (coloringFiberEquiv P k))
    _ = _ := by rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]

/-- Evaluation at a natural number counts all valid colorings of covering words. -/
theorem supportColorPolynomial_eval {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n k : ℕ) :
    (supportColorPolynomial G n).eval (k : ℤ) =
      ∑ w ∈ coveringWords G n, ((admissibleColorings w k).card : ℤ) := by
  rw [supportColorPolynomial, eval_finsetSum]
  exact Finset.sum_congr rfl fun w _ => eval_wordColorPolynomial w k

end Math22.P05
