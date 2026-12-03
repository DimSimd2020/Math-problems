import Math22.P06_HeterogeneousWedge

/-!
The precise radius bound for a connected subgraph copy meeting the
gluing center (class A of the proof of Theorem 2.1).
This proof applies to arbitrary connected supports, including cyclic ones.
-/

namespace Math22.P06

/-- In a connected finite support, the image of any pair of vertices under
a graph homomorphism has distance at most the support's edge count. -/
theorem connected_hom_dist_le_edges {V W : Type*} [Fintype V]
    (F : SimpleGraph V) (hF : F.Connected)
    (G : SimpleGraph W) (f : F →g G) (u v : V) :
    G.dist (f u) (f v) ≤ F.edgeSet.ncard := by
  classical
  obtain ⟨p, hp, _⟩ := hF.exists_path_of_dist u v
  calc
    G.dist (f u) (f v) ≤ (p.map f).length := SimpleGraph.dist_le _
    _ = p.length := p.length_map f
    _ ≤ F.edgeSet.ncard := hp.isTrail.length_le_ncard_edgeSet

/-- Any connected copy touching the central glued vertex is contained
in the closed edge-count ball around that center. -/
theorem glued_copy_touches_root_local {I : Type*}
    {W : I → Type*} {V : Type*} [Fintype V]
    (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i)
    (F : SimpleGraph V) (hF : F.Connected)
    (f : F →g HeterogeneousWedge.graph H root)
    (u₀ : V) (hroot : f u₀ = none) (R : ℕ)
    (hedges : F.edgeSet.ncard ≤ R) :
    ∀ v : V, (HeterogeneousWedge.graph H root).dist none (f v) ≤ R := by
  intro v
  have h := connected_hom_dist_le_edges F hF
    (HeterogeneousWedge.graph H root) f u₀ v
  simpa only [hroot] using le_trans h hedges

end Math22.P06
