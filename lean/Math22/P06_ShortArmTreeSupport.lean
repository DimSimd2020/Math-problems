import Math22.P06_ShortArmBranching

/-!
The fully graph-theoretic support classification underlying Theorem 2.1:
for any connected tree support on at most m+2 vertices, the second
difference of genuine copy counts is zero, except for the path of
length m+1 where it equals -1.
-/

namespace Math22.P06

open Classical Math22.P05 Math22.P05.Spider SimpleGraph

theorem shortArm_tree_copyCount_secondDiff {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree)
    (m L : ℕ) (hm : 2 ≤ m) (hL : m + 1 ≤ L)
    (hmin : 2 ≤ Fintype.card W)
    (hmax : Fintype.card W ≤ m + 2) :
    (∃ u, 3 ≤ T.degree u) ∧
        (((graph (shortArmLengths (m + 1) L)).copyCount T : ℤ) -
          2 * ((graph (shortArmLengths m L)).copyCount T : ℤ) +
          ((graph (shortArmLengths (m - 1) L)).copyCount T : ℤ) = 0) ∨
      (∃ iT : SimpleGraph.pathGraph (Fintype.card W) ≃g T,
        (((graph (shortArmLengths (m + 1) L)).copyCount T : ℤ) -
          2 * ((graph (shortArmLengths m L)).copyCount T : ℤ) +
          ((graph (shortArmLengths (m - 1) L)).copyCount T : ℤ) =
          if Fintype.card W = m + 2 then -1 else 0)) := by
  classical
  by_cases hu : ∃ u, 3 ≤ T.degree u
  · exact Or.inl ⟨hu, shortArm_branching_copyCount_secondDiff T hT.connected
      hu m L hm hL hmax⟩
  · have hdeg : ∀ v : W, T.degree v ≤ 2 := by
      intro v
      have hv : ¬ 3 ≤ T.degree v := fun h => hu ⟨v,h⟩
      omega
    haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i⟩ := isTree_of_deg_le_two_iso_pathGraph T hT hdeg
    let k := Fintype.card W - 1
    have hcard : Fintype.card W = k + 1 := by dsimp [k]; omega
    have iT : SimpleGraph.pathGraph (k + 1) ≃g T := hcard ▸ i
    have h₁ := Math22.P05.copyCount_eq_of_source_iso
      (graph (shortArmLengths (m + 1) L)) iT
    have h₂ := Math22.P05.copyCount_eq_of_source_iso
      (graph (shortArmLengths m L)) iT
    have h₃ := Math22.P05.copyCount_eq_of_source_iso
      (graph (shortArmLengths (m - 1) L)) iT
    have hdiff := shortArm_copyCount_secondDiff m L k hm hL (by omega) (by omega)
    rw [h₁, h₂, h₃] at hdiff
    have heq : (k = m + 1) ↔ (Fintype.card W = m + 2) := by dsimp [k]; omega
    rw [if_congr heq (by rfl) (by rfl)] at hdiff
    exact Or.inr ⟨hcard ▸ i, hdiff⟩

end Math22.P06
