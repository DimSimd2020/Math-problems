import Math22.P06_HeterogeneousDegree

namespace Math22.P06

theorem squareDegreeSum_inst_independent {X : Type*} [Finite X]
    (G : SimpleGraph X) (a b : Fintype X) :
    @HeterogeneousWedge.squareDegreeSum X a G =
      @HeterogeneousWedge.squareDegreeSum X b G := by
  classical
  have heq : @Finset.univ X a = @Finset.univ X b := by
    ext x
    simp
  unfold HeterogeneousWedge.squareDegreeSum
  exact congrArg (fun s : Finset X =>
    s.sum (fun x => (Nat.card (G.neighborSet x)) ^ 2)) heq


/-- A canonical degree-square sum independent of any particular Fintype
enumeration. This avoids accidental non-definitional Fintype choices
in iterated rooted graph gluing. -/
noncomputable def canonicalSquareDegreeSum {X : Type*}
    [Finite X] (G : SimpleGraph X) : ℕ := by
  letI : Fintype X := Fintype.ofFinite X
  exact HeterogeneousWedge.squareDegreeSum G

theorem squareDegreeSum_eq_canonical {X : Type*}
    [Fintype X] (G : SimpleGraph X) :
    HeterogeneousWedge.squareDegreeSum G = canonicalSquareDegreeSum G := by
  classical
  unfold canonicalSquareDegreeSum
  exact squareDegreeSum_inst_independent G _ _

end Math22.P06
