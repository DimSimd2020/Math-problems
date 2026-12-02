import Math22.P05_RankedTreeCriterion

/-!
The concrete H-shaped graph is a tree.
This proof uses a reusable graph-theoretic acyclicity criterion based on
a rank with a unique predecessor at each non-root vertex.
-/

namespace Math22.P05.HTree

def rank {a b s c d : ℕ} : Vertex a b s c d → ℕ
  | .inl n => n.val
  | .inr p => attachDepth s p.1 + p.2.val + 1

theorem rank_edge_step (a b s c d : ℕ)
    {u v : Vertex a b s c d} (h : (graph a b s c d).Adj u v) :
    rank u + 1 = rank v ∨ rank v + 1 = rank u := by
  cases u with
  | inl x =>
    cases v with
    | inl y => exact h
    | inr y =>
      change x.val = attachDepth s y.1 ∧ y.2.val = 0 at h
      change x.val + 1 = attachDepth s y.1 + y.2.val + 1 ∨
        attachDepth s y.1 + y.2.val + 1 + 1 = x.val
      omega
  | inr x =>
    cases v with
    | inl y =>
      change y.val = attachDepth s x.1 ∧ x.2.val = 0 at h
      change attachDepth s x.1 + x.2.val + 1 + 1 = y.val ∨
        y.val + 1 = attachDepth s x.1 + x.2.val + 1
      omega
    | inr y =>
      change x.1 = y.1 ∧
        (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) at h
      rcases h with ⟨hxy, hh⟩
      have hAttach := congrArg (attachDepth s) hxy
      change attachDepth s x.1 + x.2.val + 1 + 1 =
          attachDepth s y.1 + y.2.val + 1 ∨
        attachDepth s y.1 + y.2.val + 1 + 1 =
          attachDepth s x.1 + x.2.val + 1
      omega

theorem rank_unique_lower (a b s c d : ℕ)
    {u v w : Vertex a b s c d}
    (hu : (graph a b s c d).Adj u v)
    (hw : (graph a b s c d).Adj w v)
    (hlu : rank u < rank v) (hlw : rank w < rank v) : u = w := by
  cases v with
  | inl y =>
    cases u with
    | inl x =>
      cases w with
      | inl z =>
        change x.val + 1 = y.val ∨ y.val + 1 = x.val at hu
        change z.val + 1 = y.val ∨ y.val + 1 = z.val at hw
        apply congrArg Sum.inl
        apply Fin.ext
        change x.val < y.val at hlu
        change z.val < y.val at hlw
        omega
      | inr p =>
        change y.val = attachDepth s p.1 ∧ p.2.val = 0 at hw
        change attachDepth s p.1 + p.2.val + 1 < y.val at hlw
        omega
    | inr p =>
      change y.val = attachDepth s p.1 ∧ p.2.val = 0 at hu
      change attachDepth s p.1 + p.2.val + 1 < y.val at hlu
      omega
  | inr q =>
    cases u with
    | inl x =>
      cases w with
      | inl z =>
        change x.val = attachDepth s q.1 ∧ q.2.val = 0 at hu
        change z.val = attachDepth s q.1 ∧ q.2.val = 0 at hw
        exact congrArg Sum.inl (Fin.ext (hu.1.trans hw.1.symm))
      | inr p =>
        change x.val = attachDepth s q.1 ∧ q.2.val = 0 at hu
        change p.1 = q.1 ∧
          (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) at hw
        change attachDepth s p.1 + p.2.val + 1 <
          attachDepth s q.1 + q.2.val + 1 at hlw
        have hAttach := congrArg (attachDepth s) hw.1
        omega
    | inr p =>
      cases w with
      | inl x =>
        change x.val = attachDepth s q.1 ∧ q.2.val = 0 at hw
        change p.1 = q.1 ∧
          (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) at hu
        change attachDepth s p.1 + p.2.val + 1 <
          attachDepth s q.1 + q.2.val + 1 at hlu
        have hAttach := congrArg (attachDepth s) hu.1
        omega
      | inr r =>
        change p.1 = q.1 ∧
          (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) at hu
        change r.1 = q.1 ∧
          (r.2.val + 1 = q.2.val ∨ q.2.val + 1 = r.2.val) at hw
        change attachDepth s p.1 + p.2.val + 1 <
          attachDepth s q.1 + q.2.val + 1 at hlu
        change attachDepth s r.1 + r.2.val + 1 <
          attachDepth s q.1 + q.2.val + 1 at hlw
        have hidx : p.1 = r.1 := hu.1.trans hw.1.symm
        have hval : p.2.val = r.2.val := by
          have hpAttach := congrArg (attachDepth s) hu.1
          have hrAttach := congrArg (attachDepth s) hw.1
          omega
        have hp : p = r := by
          cases p with
          | mk ip dp =>
            cases r with
            | mk ir dr =>
              dsimp only at hidx hval
              cases hidx
              congr 1
              exact Fin.ext hval
        exact congrArg Sum.inr hp

theorem graph_acyclic (a b s c d : ℕ) :
    (graph a b s c d).IsAcyclic := by
  exact Math22.P05.acyclic_of_unique_lower_neighbor (graph a b s c d)
    rank (rank_edge_step a b s c d) (rank_unique_lower a b s c d)

theorem graph_isTree (a b s c d : ℕ) :
    (graph a b s c d).IsTree :=
  ⟨graph_connected a b s c d, graph_acyclic a b s c d⟩

end Math22.P05.HTree
