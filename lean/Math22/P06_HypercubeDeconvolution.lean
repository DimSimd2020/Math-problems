import Mathlib

namespace Math22.P06

open AddMonoidAlgebra

/-- Spectral factor of a k-dimensional hypercube, with step 2
in the real exponent group ring. -/
noncomputable def hypercubeFactor (k : ℕ) : AddMonoidAlgebra ℤ ℝ :=
  (1 + AddMonoidAlgebra.single (2 : ℝ) (1 : ℤ)) ^ k

theorem hypercubeBase_ne_zero :
    (1 + AddMonoidAlgebra.single (2 : ℝ) (1 : ℤ) :
      AddMonoidAlgebra ℤ ℝ) ≠ 0 := by
  intro heq
  have h := congrArg (fun f : AddMonoidAlgebra ℤ ℝ => (AddMonoidAlgebra.coeff f) 0) heq
  simp [AddMonoidAlgebra.one_def] at h

theorem hypercubeFactor_ne_zero (k : ℕ) : hypercubeFactor k ≠ 0 := by
  unfold hypercubeFactor
  exact pow_ne_zero k hypercubeBase_ne_zero

/-- Cancelling the hypercube factor loses no spectrum information,
provided the full formal spectral sums were established first. -/
theorem cancel_hypercubeFactor (f g : AddMonoidAlgebra ℤ ℝ) (k : ℕ)
    (h : hypercubeFactor k * f = hypercubeFactor k * g) : f = g := by
  exact mul_left_cancel₀ (hypercubeFactor_ne_zero k) h

/-- Even with a repeated-component scalar, deconvolution is valid. -/
theorem cancel_hypercubeFactor_with_scalar (f g : AddMonoidAlgebra ℤ ℝ)
    (k : ℕ) (n : ℤ) (hn : n ≠ 0)
    (h : (AddMonoidAlgebra.single (0 : ℝ) n * hypercubeFactor k) * f =
      (AddMonoidAlgebra.single (0 : ℝ) n * hypercubeFactor k) * g) : f = g := by
  apply mul_left_cancel₀ ?_ h
  exact mul_ne_zero (by
    intro hz
    have hval := congrArg (fun p : AddMonoidAlgebra ℤ ℝ => (AddMonoidAlgebra.coeff p) 0) hz
    simp at hval
    exact hn hval) (hypercubeFactor_ne_zero k)


/-- The formal sum of real spectral values, with integer multiplicities. -/
noncomputable def spectralSeries (S : Multiset ℝ) : AddMonoidAlgebra ℤ ℝ :=
  (S.map fun x => AddMonoidAlgebra.single x (1 : ℤ)).sum

theorem spectralSeries_coeff (S : Multiset ℝ) (x : ℝ) :
    (AddMonoidAlgebra.coeff (spectralSeries S)) x = (S.count x : ℤ) := by
  induction S using Multiset.induction_on with
  | empty => simp [spectralSeries]
  | cons a S ih =>
    simp only [spectralSeries, Multiset.map_cons, Multiset.sum_cons]
    change (AddMonoidAlgebra.single a (1 : ℤ)).coeff x +
      (spectralSeries S).coeff x = ((Multiset.count x (a ::ₘ S) : ℕ) : ℤ)
    rw [ih]
    by_cases hx : x = a <;> simp [Multiset.count_cons, hx, eq_comm, add_comm]

theorem spectralSeries_injective : Function.Injective spectralSeries := by
  intro S T heq
  apply Multiset.ext.mpr
  intro x
  have h := congrArg
    (fun f : AddMonoidAlgebra ℤ ℝ => (AddMonoidAlgebra.coeff f) x) heq
  rw [spectralSeries_coeff, spectralSeries_coeff] at h
  exact_mod_cast h

/-- Full multiset cancellation of the hypercube factor and its
number of connected-component copies, without any condition that
individual eigenvalues be distinct. -/
theorem cancel_hypercube_spectra (S T : Multiset ℝ) (k : ℕ)
    (n : ℤ) (hn : n ≠ 0)
    (h : (AddMonoidAlgebra.single (0 : ℝ) n * hypercubeFactor k) *
        spectralSeries S =
      (AddMonoidAlgebra.single (0 : ℝ) n * hypercubeFactor k) *
        spectralSeries T) : S = T := by
  apply spectralSeries_injective
  exact cancel_hypercubeFactor_with_scalar _ _ k n hn h

end Math22.P06
