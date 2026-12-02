import Math22.P06_HypercubeDeconvolution

/-!
Spectral sum of a Cartesian product is the convolution of spectral sums.
At the level of formal integer sums, this supplies the algebraic
tensor-product factorisation used in Theorem 1.5.
-/

namespace Math22.P06
open AddMonoidAlgebra

noncomputable def spectralConvolution (S T : Multiset ℝ) : Multiset ℝ :=
  S.bind (fun x => T.map (fun y => x + y))

theorem spectralSeries_add (S T : Multiset ℝ) :
    spectralSeries (S + T) = spectralSeries S + spectralSeries T := by
  simp [spectralSeries]

theorem spectralSeries_singleton (x : ℝ) :
    spectralSeries ({x} : Multiset ℝ) = AddMonoidAlgebra.single x 1 := by
  simp [spectralSeries]

theorem spectralSeries_cons (x : ℝ) (S : Multiset ℝ) :
    spectralSeries (x ::ₘ S) = AddMonoidAlgebra.single x 1 + spectralSeries S := by
  simp [spectralSeries]

theorem spectralSeries_translate (x : ℝ) (T : Multiset ℝ) :
    spectralSeries (T.map (fun y => x + y)) =
      AddMonoidAlgebra.single x 1 * spectralSeries T := by
  induction T using Multiset.induction_on with
  | empty => simp [spectralSeries]
  | cons y T ih =>
    simp only [Multiset.map_cons, spectralSeries_cons]
    rw [ih, mul_add, AddMonoidAlgebra.single_mul_single]
    simp

theorem spectralSeries_convolution (S T : Multiset ℝ) :
    spectralSeries (spectralConvolution S T) =
      spectralSeries S * spectralSeries T := by
  induction S using Multiset.induction_on with
  | empty => simp [spectralConvolution, spectralSeries]
  | cons x S ih =>
    simp only [spectralConvolution, Multiset.cons_bind]
    rw [spectralSeries_add, spectralSeries_translate]
    have ih' := ih
    dsimp only [spectralConvolution] at ih'
    rw [ih', spectralSeries_cons, add_mul]

theorem spectralConvolution_single_zero (T : Multiset ℝ) :
    spectralConvolution ({0} : Multiset ℝ) T = T := by
  simp [spectralConvolution]

noncomputable def twoPointSpectrum : Multiset ℝ := {0, 2}

theorem spectralSeries_twoPoint :
    spectralSeries twoPointSpectrum =
      (1 + AddMonoidAlgebra.single (2 : ℝ) (1 : ℤ)) := by
  simp [spectralSeries, twoPointSpectrum, AddMonoidAlgebra.one_def]

noncomputable def cubeSpectrum : ℕ → Multiset ℝ
  | 0 => {0}
  | n + 1 => spectralConvolution twoPointSpectrum (cubeSpectrum n)

theorem spectralSeries_cubeSpectrum (n : ℕ) :
    spectralSeries (cubeSpectrum n) = hypercubeFactor n := by
  induction n with
  | zero => simp [cubeSpectrum, hypercubeFactor, spectralSeries, AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [cubeSpectrum, spectralSeries_convolution, spectralSeries_twoPoint, ih]
    simp [hypercubeFactor, pow_succ, mul_comm]

/-- Every hypercube convolution can be cancelled exactly, with repetitions. -/
theorem convolution_cube_injective (S T : Multiset ℝ) (n : ℕ)
    (h : spectralConvolution (cubeSpectrum n) S =
      spectralConvolution (cubeSpectrum n) T) : S = T := by
  apply spectralSeries_injective
  have heq := congrArg spectralSeries h
  simp only [spectralSeries_convolution, spectralSeries_cubeSpectrum] at heq
  exact cancel_hypercubeFactor _ _ n heq

end Math22.P06
