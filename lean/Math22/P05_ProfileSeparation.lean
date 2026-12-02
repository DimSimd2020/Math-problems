import Math22.P05_GirthReconstruction
import Math22.P05_TreeCumulants

/-! # A general separation criterion for support profiles
The common final step of the spider reconstruction and shortest-cycle arguments. -/

namespace Math22.P05

open Classical BigOperators SimpleGraph TranspositionMoments

/-- At fixed order, if all other weighted support counts agree, a nonzero support
weight determines the remaining count. -/
theorem shapeCopies_eq_of_single_weighted_difference {V : Type*}
    [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {n : ℕ}
    (c : SupportShape V) (hw : shapeWeight n c ≠ 0)
    (hrest : ∀ s : SupportShape V, s ≠ c →
      shapeWeight n s = 0 ∨ shapeCopies G s = shapeCopies H s)
    (hc : cayleyCumulant G n = cayleyCumulant H n) :
    shapeCopies G c = shapeCopies H c := by
  classical
  have hsums :
      (∑ s ∈ Finset.univ.erase c, shapeWeight n s * (shapeCopies G s : ℤ)) =
        ∑ s ∈ Finset.univ.erase c, shapeWeight n s * (shapeCopies H s : ℤ) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rcases hrest s (Finset.ne_of_mem_erase hs) with hw' | hcount
    · simp [hw']
    · rw [hcount]
  have hgSum := Finset.sum_erase_add (s := Finset.univ)
    (fun s => shapeWeight n s * (shapeCopies G s : ℤ)) (Finset.mem_univ c)
  have hhSum := Finset.sum_erase_add (s := Finset.univ)
    (fun s => shapeWeight n s * (shapeCopies H s : ℤ)) (Finset.mem_univ c)
  rw [cayleyCumulant_eq_sum_copy_profiles, cayleyCumulant_eq_sum_copy_profiles,
    ← hgSum, ← hhSum, hsums] at hc
  exact_mod_cast mul_left_cancel₀ hw (add_left_cancel hc)

/-- The first weight of an active tree with at least one edge cannot vanish. -/
theorem tree_shapeWeight_ne_zero {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (F : SimpleGraph V) (T : SimpleGraph W)
    (i : T ≃g activeGraph F) (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card) :
    shapeWeight (2 * T.edgeFinset.card) (shape F) ≠ 0 := by
  rw [shapeWeight_eq_of_iso F i]
  intro hz
  have h := tree_supportCumulant_sign T hT he
  rw [hz, mul_zero] at h
  exact (lt_irrefl 0) h

/-- Consequently, at the first differing tree profile its copy count must also
agree whenever all other profiles have zero weight or equal counts. -/
theorem tree_shapeCopies_eq_of_cayleySpectrum_eq {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G H : SimpleGraph V} (F : SimpleGraph V) (T : SimpleGraph W)
    (i : T ≃g activeGraph F) (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card)
    (hs : cayleySpectrum G = cayleySpectrum H)
    (hrest : ∀ s : SupportShape V, s ≠ shape F →
      shapeWeight (2 * T.edgeFinset.card) s = 0 ∨
      shapeCopies G s = shapeCopies H s) :
    shapeCopies G (shape F) = shapeCopies H (shape F) :=
  shapeCopies_eq_of_single_weighted_difference (shape F)
    (tree_shapeWeight_ne_zero F T i hT he) hrest
    (cayleyCumulant_eq_of_cayleySpectrum_eq rfl hs _)

end Math22.P05
