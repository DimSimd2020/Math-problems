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

end Math22.P06
