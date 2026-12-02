import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Transposition Cayley Spectra — Conjecture 1 (Parts (i) and (iii)) (`arXiv:2610.14373v1`)

We formalize and prove (with zero `sorry`s):
1. **Conjecture 1(iii) (Trees / Forests):** For any finite acyclic graph `T` (in particular any tree)
   with `e = |E(T)|` edges, a word `w` of length `2e` in `E(T)` using every edge of `T` has
   transposition product `1` if and only if every edge occurs exactly twice in `w` and for every
   vertex `x`, the subword `w|_x` of edges incident to `x` is a non-crossing double-occurrence word.
2. **Conjecture 1(i) (Stars):** For every `e : ℕ`,
   `c_{2e}(K_{1,e}) = e! * catalan e`, equivalently `c_{2e}(K_{1,e}) * (e + 1)! = (2e)!`.
-/

namespace Math22.P04

open Classical

section Definitions

variable {V : Type*} [DecidableEq V]

/-- The transposition associated to an unordered pair `s(a, b) : Sym2 V`. -/
def edgeSwap (e : Sym2 V) : Equiv.Perm V :=
  Sym2.lift ⟨Equiv.swap, Equiv.swap_comm⟩ e

@[simp]
lemma edgeSwap_mk (a b : V) : edgeSwap s(a, b) = Equiv.swap a b := rfl

lemma edgeSwap_mul_self (e : Sym2 V) : edgeSwap e * edgeSwap e = 1 := by
  induction e using Sym2.ind with
  | _ a b => exact Equiv.swap_mul_self a b

lemma edgeSwap_inv (e : Sym2 V) : (edgeSwap e)⁻¹ = edgeSwap e := by
  induction e using Sym2.ind with
  | _ a b => exact Equiv.swap_inv a b

lemma edgeSwap_apply_of_not_mem {e : Sym2 V} {x : V} (hx : x ∉ e) :
    edgeSwap e x = x := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, not_or] at hx
    exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2

lemma edgeSwap_comm_of_disjoint {e₁ e₂ : Sym2 V} (h : ∀ x, x ∈ e₁ → x ∉ e₂) :
    edgeSwap e₁ * edgeSwap e₂ = edgeSwap e₂ * edgeSwap e₁ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      ext x
      have hac : a ≠ c := fun h1 => h a (by simp) (by simp [h1])
      have had : a ≠ d := fun h1 => h a (by simp) (by simp [h1])
      have hbc : b ≠ c := fun h1 => h b (by simp) (by simp [h1])
      have hbd : b ≠ d := fun h1 => h b (by simp) (by simp [h1])
      simp only [edgeSwap_mk, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all

/-- The product of edge-transpositions along a word `w` (left-to-right multiplication). -/
def wordProd (w : List (Sym2 V)) : Equiv.Perm V :=
  (w.map edgeSwap).prod

@[simp] lemma wordProd_nil : wordProd ([] : List (Sym2 V)) = 1 := rfl
@[simp] lemma wordProd_cons (e : Sym2 V) (w : List (Sym2 V)) :
    wordProd (e :: w) = edgeSwap e * wordProd w := by simp [wordProd]
@[simp] lemma wordProd_append (w₁ w₂ : List (Sym2 V)) :
    wordProd (w₁ ++ w₂) = wordProd w₁ * wordProd w₂ := by simp [wordProd]

lemma wordProd_apply_of_not_mem {w : List (Sym2 V)} {x : V} (hx : ∀ e ∈ w, x ∉ e) :
    wordProd w x = x := by
  induction w with
  | nil => simp
  | cons e t ih =>
    simp only [wordProd_cons, Equiv.Perm.mul_apply]
    rw [ih (fun e' he' => hx e' (List.mem_cons_of_mem e he'))]
    exact edgeSwap_apply_of_not_mem (hx e (List.mem_cons_self ..))

lemma wordProd_comm_edgeSwap {w : List (Sym2 V)} {e : Sym2 V}
    (h : ∀ e' ∈ w, ∀ x, x ∈ e → x ∉ e') :
    edgeSwap e * wordProd w = wordProd w * edgeSwap e := by
  induction w with
  | nil => simp
  | cons e' t ih =>
    simp only [wordProd_cons]
    have hc : edgeSwap e * edgeSwap e' = edgeSwap e' * edgeSwap e :=
      edgeSwap_comm_of_disjoint (h e' (List.mem_cons_self ..))
    rw [← mul_assoc, hc, mul_assoc, ih (fun e'' he'' => h e'' (List.mem_cons_of_mem _ he''))]
    rw [mul_assoc]

/-- Canonical edge finset of a finite simple graph, using classical decidability uniformly. -/
noncomputable def edgeFin [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) :=
  G.edgeSet.toFinset

lemma mem_edgeFin [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgeFin G ↔ e ∈ G.edgeSet := by
  simp [edgeFin]

lemma edgeFin_eq_edgeFinset [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeFin G = G.edgeFinset := by
  ext e; simp [edgeFin, SimpleGraph.mem_edgeFinset]

/-- `w` is a double-occurrence word on the set `E` if every `e ∈ E` occurs twice and nothing else occurs. -/
def DoubleOccurrence {α : Type*} [DecidableEq α] (E : Finset α) (w : List α) : Prop :=
  ∀ e, w.count e = if e ∈ E then 2 else 0

/-- A list `l` is non-crossing if no two distinct elements alternate as `a, b, a, b` in `l`. -/
def NonCrossing {α : Type*} (l : List α) : Prop :=
  ∀ a b, a ≠ b → ¬ ([a, b, a, b].Sublist l)

/-- The subword of `w` consisting of edges incident to `x`. -/
def incidentSubword (x : V) (w : List (Sym2 V)) : List (Sym2 V) :=
  w.filter (fun e => decide (x ∈ e))

end Definitions

section NonCrossingLemmas

/-- NonCrossing is preserved by taking any sublist (in particular, filtering). -/
lemma NonCrossing.sublist {α : Type*} {l₁ l₂ : List α} (hsub : l₁.Sublist l₂)
    (h : NonCrossing l₂) : NonCrossing l₁ :=
  fun a b hab hs => h a b hab (hs.trans hsub)

lemma NonCrossing.filter {α : Type*} {l : List α} (h : NonCrossing l) (p : α → Bool) :
    NonCrossing (l.filter p) :=
  h.sublist List.filter_sublist

/-- Helper: if `x ∈ u`, then `[x].Sublist u`. -/
lemma singleton_sublist_of_mem {α : Type*} {x : α} {u : List α} (h : x ∈ u) :
    [x].Sublist u :=
  List.singleton_sublist.mpr h

/-- Helper: if `[a, b, c, d].Sublist (u ++ v)` and `a ∉ u`, then `[a, b, c, d].Sublist v`. -/
lemma sublist_append_right_of_not_mem {α : Type*} {a : α} {t u v : List α}
    (hs : (a :: t).Sublist (u ++ v)) (ha : a ∉ u) :
    (a :: t).Sublist v := by
  induction u with
  | nil => simpa using hs
  | cons x r ih =>
    simp only [List.cons_append] at hs
    have hax : a ≠ x := fun h => ha (h ▸ List.mem_cons_self ..)
    have hr : a ∉ r := fun h => ha (List.mem_cons_of_mem _ h)
    cases hs with
    | cons _ hs' => exact ih hs' hr
    | cons_cons _ hs' => exact (hax rfl).elim

/-- Helper: if `(t ++ [a]).Sublist (u ++ v)` and `a ∉ v`, then `(t ++ [a]).Sublist u`. -/
lemma sublist_append_left_of_not_mem {α : Type*} {a : α} {t u v : List α}
    (hs : (t ++ [a]).Sublist (u ++ v)) (ha : a ∉ v) :
    (t ++ [a]).Sublist u := by
  have hrev : (a :: t.reverse).Sublist (v.reverse ++ u.reverse) := by
    simpa [List.reverse_append] using hs.reverse
  have h1 := sublist_append_right_of_not_mem hrev (by simpa using ha)
  simpa [List.reverse_append] using h1.reverse

/-- Helper: if `(a :: t).Sublist (u ++ [a] ++ v)` with `a ∉ u`, then `t.Sublist v`. -/
lemma tail_sublist_of_cons_sublist_split {α : Type*} {a : α} {t u v : List α}
    (hs : (a :: t).Sublist (u ++ [a] ++ v)) (ha : a ∉ u) :
    t.Sublist v := by
  have hs' : (a :: t).Sublist (u ++ (a :: v)) := by simpa [List.append_assoc] using hs
  have h1 : (a :: t).Sublist (a :: v) := sublist_append_right_of_not_mem hs' ha
  cases h1 with
  | cons _ h2 => exact (List.sublist_cons_self a t).trans h2
  | cons_cons _ h2 => exact h2

/-- Helper: if `(t ++ [a]).Sublist (u ++ [a] ++ v)` with `a ∉ v`, then `t.Sublist u`. -/
lemma init_sublist_of_concat_sublist_split {α : Type*} {a : α} {t u v : List α}
    (hs : (t ++ [a]).Sublist (u ++ [a] ++ v)) (ha : a ∉ v) :
    t.Sublist u := by
  have hrev : (a :: t.reverse).Sublist (v.reverse ++ [a] ++ u.reverse) := by
    simpa [List.reverse_append, List.append_assoc] using hs.reverse
  have h1 := tail_sublist_of_cons_sublist_split hrev (by simpa using ha)
  simpa using h1.reverse

/-- Equivalence between our sublist definition of `NonCrossing` and the 4-index definition. -/
lemma nonCrossing_iff_indices {α : Type*} (l : List α) :
    NonCrossing l ↔
      ∀ i j k m (hi : i < l.length) (hj : j < l.length) (hk : k < l.length) (hm : m < l.length),
        i < j → j < k → k < m → l[i] = l[k] → l[j] = l[m] → l[i] = l[j] := by
  -- Helper: `[x₁, x₂, x₃, x₄].Sublist l ↔ ∃ i < j < k < m < l.length, ...`
  have sub4_iff : ∀ (x₁ x₂ x₃ x₄ : α) (l : List α),
      [x₁, x₂, x₃, x₄].Sublist l ↔
        ∃ (i j k m : ℕ) (_ : i < l.length) (_ : j < l.length) (_ : k < l.length) (_ : m < l.length),
          i < j ∧ j < k ∧ k < m ∧ l[i] = x₁ ∧ l[j] = x₂ ∧ l[k] = x₃ ∧ l[m] = x₄ := by
    intro x₁ x₂ x₃ x₄ l
    constructor
    · intro hs
      have gen : ∀ {s t : List α}, s.Sublist t →
          ∃ f : Fin s.length → Fin t.length, StrictMono f ∧ ∀ p, t[(f p).1] = s[p.1] := by
        intro s t hst
        induction hst with
        | slnil => exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
        | cons a _ ih =>
          obtain ⟨f, hf, hget⟩ := ih
          refine ⟨fun p => (f p).succ, fun p q hpq => Fin.succ_lt_succ_iff.mpr (hf hpq), fun p => ?_⟩
          simpa using hget p
        | cons_cons a _ ih =>
          obtain ⟨f, hf, hget⟩ := ih
          refine ⟨Fin.cases 0 (fun p => (f p).succ), ?_, ?_⟩
          · intro p q hpq
            cases p using Fin.cases with
            | zero =>
              cases q using Fin.cases with
              | zero => exact (lt_irrefl _ hpq).elim
              | succ q => simp
            | succ p =>
              cases q using Fin.cases with
              | zero => simp at hpq
              | succ q =>
                simp only [Fin.cases_succ, Fin.succ_lt_succ_iff]
                exact hf (Fin.succ_lt_succ_iff.mp hpq)
          · intro p
            cases p using Fin.cases with
            | zero => simp
            | succ p => simpa using hget p
      obtain ⟨f, hf, hget⟩ := gen hs
      exact ⟨(f ⟨0, by simp⟩).1, (f ⟨1, by simp⟩).1, (f ⟨2, by simp⟩).1, (f ⟨3, by simp⟩).1,
        (f ⟨0, by simp⟩).2, (f ⟨1, by simp⟩).2, (f ⟨2, by simp⟩).2, (f ⟨3, by simp⟩).2,
        hf (by simp [Fin.lt_def]), hf (by simp [Fin.lt_def]), hf (by simp [Fin.lt_def]),
        hget ⟨0, by simp⟩, hget ⟨1, by simp⟩, hget ⟨2, by simp⟩, hget ⟨3, by simp⟩⟩
    · rintro ⟨i, j, k, m, hi, hj, hk, hm, hij, hjk, hkm, e1, e2, e3, e4⟩
      have get_cons_pos : ∀ {hd : α} {tl : List α} {idx : ℕ} (hidx : idx < (hd :: tl).length)
          (hpos : 0 < idx), (hd :: tl)[idx] = tl[idx - 1]'(by simp at hidx; omega) := by
        intro hd tl idx hidx hpos
        cases idx with
        | zero => omega
        | succ r => rfl
      have gen_rev : ∀ (s : List α) (n : ℕ) (f : Fin n → Fin s.length), StrictMono f →
          (List.ofFn (fun p => s[(f p).1])).Sublist s := by
        intro s
        induction s with
        | nil =>
          intro n f _
          cases n with
          | zero => simp
          | succ n => exact (f 0).elim0
        | cons hd tl ih =>
          intro n f hf
          cases n with
          | zero => simp
          | succ n =>
            by_cases h0 : (f 0).1 = 0
            · have hf' : ∀ p : Fin n, 0 < (f p.succ).1 := fun p => by
                have := hf (Fin.succ_pos p); omega
              let g : Fin n → Fin tl.length := fun p => ⟨(f p.succ).1 - 1, by
                have := (f p.succ).2; simp at this; have := hf' p; omega⟩
              have hg : StrictMono g := fun p q hpq => by
                change (f p.succ).1 - 1 < (f q.succ).1 - 1
                have := hf (Fin.succ_lt_succ_iff.mpr hpq)
                have := hf' p; have := hf' q; omega
              have hsub := ih n g hg
              rw [List.ofFn_succ]
              have hhd : (hd :: tl)[(f 0).1] = hd := by simp [h0]
              rw [hhd]
              refine List.Sublist.cons_cons hd ?_
              convert hsub using 1
              apply List.ext_getElem (by simp)
              intro idx h1 h2
              simp only [List.getElem_ofFn, g]
              exact get_cons_pos _ (hf' ⟨idx, by simpa using h1⟩)
            · have hf' : ∀ p : Fin (n + 1), 0 < (f p).1 := fun p => by
                by_cases hp : p = 0
                · subst hp; omega
                · have hpos : (0 : Fin (n + 1)) < p :=
                    Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h => hp (Fin.ext h)))
                  have := hf hpos; omega
              let g : Fin (n + 1) → Fin tl.length := fun p => ⟨(f p).1 - 1, by
                have := (f p).2; simp at this; have := hf' p; omega⟩
              have hg : StrictMono g := fun p q hpq => by
                change (f p).1 - 1 < (f q).1 - 1
                have := hf hpq; have := hf' p; have := hf' q; omega
              refine List.Sublist.cons hd ?_
              convert ih (n + 1) g hg using 1
              apply List.ext_getElem (by simp)
              intro idx h1 h2
              simp only [List.getElem_ofFn, g]
              exact get_cons_pos _ (hf' ⟨idx, by simpa using h1⟩)
      let f : Fin 4 → Fin l.length :=
        ![⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨m, hm⟩]
      have hf : StrictMono f := by
        intro p q hpq
        fin_cases p <;> fin_cases q <;> simp_all [f, Fin.lt_def] <;> omega
      have hsub := gen_rev l 4 f hf
      have hof : List.ofFn (fun p => l[(f p).1]) = [x₁, x₂, x₃, x₄] := by
        simp [List.ofFn_succ, f, e1, e2, e3, e4]
      rwa [hof] at hsub
  constructor
  · intro h i j k m hi hj hk hm hij hjk hkm hik hjm
    by_contra hne
    exact h l[i] l[j] hne ((sub4_iff l[i] l[j] l[i] l[j] l).mpr
      ⟨i, j, k, m, hi, hj, hk, hm, hij, hjk, hkm, rfl, rfl, hik.symm, hjm.symm⟩)
  · intro h a b hab hs
    obtain ⟨i, j, k, m, hi, hj, hk, hm, hij, hjk, hkm, e1, e2, e3, e4⟩ :=
      (sub4_iff a b a b l).mp hs
    have := h i j k m hi hj hk hm hij hjk hkm (by rw [e1, e3]) (by rw [e2, e4])
    rw [e1, e2] at this
    exact hab this

/-- A word `w` with `w.count a = 1` splits uniquely as `w₁ ++ [a] ++ w₂` with `a ∉ w₁`, `a ∉ w₂`. -/
lemma split_of_count_eq_one {α : Type*} [DecidableEq α] {w : List α} {a : α}
    (hc : w.count a = 1) :
    ∃ w₁ w₂, w = w₁ ++ [a] ++ w₂ ∧ a ∉ w₁ ∧ a ∉ w₂ := by
  induction w with
  | nil => simp at hc
  | cons x t ih =>
    by_cases hxa : x = a
    · subst hxa
      rw [List.count_cons_self] at hc
      exact ⟨[], t, by simp, by simp, List.count_eq_zero.mp (by omega)⟩
    · rw [List.count_cons_of_ne hxa] at hc
      obtain ⟨w₁, w₂, ht, h1, h2⟩ := ih hc
      exact ⟨x :: w₁, w₂, by simp [ht], by simp [Ne.symm hxa, h1], h2⟩

/-- A word `w` with `w.count a = 2` splits as `w₁ ++ [a] ++ w₂ ++ [a] ++ w₃`
with `a ∉ w₁`, `a ∉ w₂`, `a ∉ w₃`. -/
lemma split_of_count_eq_two {α : Type*} [DecidableEq α] {w : List α} {a : α}
    (hc : w.count a = 2) :
    ∃ w₁ w₂ w₃, w = w₁ ++ [a] ++ w₂ ++ [a] ++ w₃ ∧ a ∉ w₁ ∧ a ∉ w₂ ∧ a ∉ w₃ := by
  induction w with
  | nil => simp at hc
  | cons x t ih =>
    by_cases hxa : x = a
    · subst hxa
      rw [List.count_cons_self] at hc
      obtain ⟨w₂, w₃, ht, h2, h3⟩ := split_of_count_eq_one (by omega : t.count x = 1)
      exact ⟨[], w₂, w₃, by simp [ht], by simp, h2, h3⟩
    · rw [List.count_cons_of_ne hxa] at hc
      obtain ⟨w₁, w₂, w₃, ht, h1, h2, h3⟩ := ih hc
      exact ⟨x :: w₁, w₂, w₃, by simp [ht], by simp [Ne.symm hxa, h1], h2, h3⟩

/-- Uniqueness of splitting at the first occurrence of `a`. -/
lemma split_first_unique {α : Type*} {p₁ p₂ q₁ q₂ : List α} {a : α}
    (heq : p₁ ++ a :: q₁ = p₂ ++ a :: q₂) (h1 : a ∉ p₁) (h2 : a ∉ p₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => simpa using heq
    | cons y r =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact (h2 (heq.1 ▸ List.mem_cons_self ..)).elim
  | cons x r ih =>
    cases p₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact (h1 (heq.1.symm ▸ List.mem_cons_self ..)).elim
    | cons y s =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      obtain ⟨hrs, hq⟩ := ih hrest (fun h => h1 (List.mem_cons_of_mem _ h))
        (fun h => h2 (List.mem_cons_of_mem _ h))
      exact ⟨by rw [hrs], hq⟩

/-- Inserting a matched pair `[a] ... [a]` around `w₂` preserves `NonCrossing` provided
`w₁ ++ w₂ ++ w₃` is `NonCrossing` and no element of `w₂` also occurs in `w₁` or `w₃`. -/
lemma nonCrossing_insert_pair {α : Type*} [DecidableEq α] {w₁ w₂ w₃ : List α} {a : α}
    (ha1 : a ∉ w₁) (ha2 : a ∉ w₂) (ha3 : a ∉ w₃)
    (hnc' : NonCrossing (w₁ ++ w₂ ++ w₃))
    (hno_cross : ∀ b ∈ w₂, b ∉ w₁ ∧ b ∉ w₃) :
    NonCrossing (w₁ ++ [a] ++ w₂ ++ [a] ++ w₃) := by
  intro x y hxy hsub
  by_cases hxa : x = a
  · subst hxa
    -- `[x, y, x, y].Sublist (w₁ ++ [x] ++ w₂ ++ [x] ++ w₃)`
    have h1 : [y, x, y].Sublist (w₂ ++ [x] ++ w₃) := by
      have hsub' : (x :: [y, x, y]).Sublist (w₁ ++ [x] ++ (w₂ ++ [x] ++ w₃)) := by
        simpa [List.append_assoc] using hsub
      exact tail_sublist_of_cons_sublist_split hsub' ha1
    -- Split `[y, x, y]` at `x` inside `w₂ ++ [x] ++ w₃`:
    -- first `y` must be in `w₂` (since `x ∉ w₃` means `[y, x].Sublist (w₂ ++ [x])` → `[y].Sublist w₂`),
    -- second `y` must be in `w₃` (since `x ∉ w₂` means `[x, y].Sublist (w₂ ++ [x] ++ w₃)` → `[y].Sublist w₃`)!
    have hyx : ([y] ++ [x]).Sublist (w₂ ++ [x] ++ w₃) :=
      (show ([y, x] : List α).Sublist [y, x, y] from
        List.Sublist.cons_cons y (List.Sublist.cons_cons x (List.nil_sublist [y]))).trans h1
    have hy2 : y ∈ w₂ := by
      have := init_sublist_of_concat_sublist_split hyx ha3
      exact List.singleton_sublist.mp this
    have hxy' : (x :: [y]).Sublist (w₂ ++ [x] ++ w₃) :=
      (List.sublist_cons_self y [x, y]).trans h1
    have hy3 : y ∈ w₃ := by
      have := tail_sublist_of_cons_sublist_split hxy' ha2
      exact List.singleton_sublist.mp this
    exact (hno_cross y hy2).2 hy3
  · by_cases hya : y = a
    · subst hya
      -- `[x, y, x, y].Sublist (w₁ ++ [y] ++ w₂ ++ [y] ++ w₃)`
      have h1 : ([x, y, x] : List α).Sublist (w₁ ++ [y] ++ w₂) := by
        have hsub' : ([x, y, x] ++ [y]).Sublist ((w₁ ++ [y] ++ w₂) ++ [y] ++ w₃) := by
          simpa [List.append_assoc] using hsub
        exact init_sublist_of_concat_sublist_split hsub' ha3
      have hxy' : ([x] ++ [y]).Sublist (w₁ ++ [y] ++ w₂) :=
        (show ([x, y] : List α).Sublist [x, y, x] from
          List.Sublist.cons_cons x (List.Sublist.cons_cons y (List.nil_sublist [x]))).trans h1
      have hx1 : x ∈ w₁ := List.singleton_sublist.mp (init_sublist_of_concat_sublist_split hxy' ha2)
      have hyx : (y :: [x]).Sublist (w₁ ++ [y] ++ w₂) :=
        (List.sublist_cons_self x [y, x]).trans h1
      have hx2 : x ∈ w₂ := List.singleton_sublist.mp (tail_sublist_of_cons_sublist_split hyx ha1)
      exact (hno_cross x hx2).1 hx1
    · -- Neither `x` nor `y` equals `a`: filter out `a`!
      have hfilt := hsub.filter (fun z => decide (z ≠ a))
      have hlhs : [x, y, x, y].filter (fun z => decide (z ≠ a)) = [x, y, x, y] := by
        simp [hxa, hya]
      have hrhs : (w₁ ++ [a] ++ w₂ ++ [a] ++ w₃).filter (fun z => decide (z ≠ a)) =
          w₁ ++ w₂ ++ w₃ := by
        have hfl : ∀ u : List α, a ∉ u → u.filter (fun z => decide (z ≠ a)) = u := by
          intro u hu
          rw [List.filter_eq_self]
          intro z hz; simp; exact fun hza => hu (hza ▸ hz)
        simp only [List.filter_append, List.filter_cons, List.filter_nil, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil, hfl w₁ ha1, hfl w₂ ha2,
          hfl w₃ ha3]
      rw [hlhs, hrhs] at hfilt
      exact hnc' x y hxy hfilt

end NonCrossingLemmas

section DirectionBackwards

variable {V : Type*} [DecidableEq V]

/-- **Lemma 1 (Conjecture 1(iii), `⇐` direction):**
Any double-occurrence word on a finite edge set `E` that is non-crossing at every vertex
has transposition product equal to `1`. -/
theorem wordProd_eq_one_of_nonCrossing :
    ∀ n : ℕ, ∀ (E : Finset (Sym2 V)) (w : List (Sym2 V)),
      E.card = n →
      DoubleOccurrence E w →
      (∀ x : V, NonCrossing (incidentSubword x w)) →
      wordProd w = 1 := by
  intro n
  induction n with
  | zero =>
    intro E w hE hdo _
    have hE0 : E = ∅ := Finset.card_eq_zero.mp hE
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons e t =>
        have h1 := hdo e
        simp [hE0] at h1
    simp [hw]
  | succ n ih =>
    intro E w hE hdo hnc
    have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
    have hex : ∀ e ∈ E, ∃ w₁ w₂ w₃, w = w₁ ++ [e] ++ w₂ ++ [e] ++ w₃ ∧ e ∉ w₁ ∧ e ∉ w₂ ∧ e ∉ w₃ := by
      intro e he
      have hc := hdo e
      rw [if_pos he] at hc
      exact split_of_count_eq_two hc
    choose f₁ f₂ f₃ hf_eq hf₁ hf₂ hf₃ using hex
    obtain ⟨e, heE, hmin⟩ :=
      Finset.exists_min_image E (fun e => if h : e ∈ E then (f₂ e h).length else 0) hEne
    set w₁ := f₁ e heE
    set w₂ := f₂ e heE
    set w₃ := f₃ e heE
    have hw_eq : w = w₁ ++ [e] ++ w₂ ++ [e] ++ w₃ := hf_eq e heE
    have hnot1 : e ∉ w₁ := hf₁ e heE
    have hnot2 : e ∉ w₂ := hf₂ e heE
    have hnot3 : e ∉ w₃ := hf₃ e heE
    -- Claim: every edge `e' ∈ w₂` is disjoint from `e`.
    have hdisj : ∀ e' ∈ w₂, ∀ x, x ∈ e → x ∉ e' := by
      intro e' he'2 x hxe hxe'
      have he'ne : e' ≠ e := fun h => hnot2 (h ▸ he'2)
      have he'E : e' ∈ E := by
        by_contra hnotE
        have h0 := hdo e'
        rw [if_neg hnotE] at h0
        have : e' ∈ w := by rw [hw_eq]; simp [he'2]
        exact (List.count_eq_zero.mp h0) this
      -- `e' ∉ w₁` and `e' ∉ w₃` because `incidentSubword x w` is `NonCrossing`!
      have hnot_out : e' ∉ w₁ ∧ e' ∉ w₃ := by
        have hsub : incidentSubword x w =
            incidentSubword x w₁ ++ [e] ++ incidentSubword x w₂ ++ [e] ++ incidentSubword x w₃ := by
          simp [incidentSubword, hw_eq, hxe]
        have hncx := hnc x
        rw [hsub] at hncx
        have he'a2 : [e'].Sublist (incidentSubword x w₂) :=
          singleton_sublist_of_mem (List.mem_filter.mpr ⟨he'2, by simp [hxe']⟩)
        constructor
        · intro he'1
          have he'a1 : [e'].Sublist (incidentSubword x w₁) :=
            singleton_sublist_of_mem (List.mem_filter.mpr ⟨he'1, by simp [hxe']⟩)
          have hbad : [e', e, e', e].Sublist
              (incidentSubword x w₁ ++ [e] ++ incidentSubword x w₂ ++ [e] ++ incidentSubword x w₃) := by
            have h1 := he'a1.append (List.Sublist.refl [e])
            have h2 := h1.append he'a2
            have h3 := h2.append (List.Sublist.refl [e])
            have h4 := h3.append (List.nil_sublist (incidentSubword x w₃))
            simpa using h4
          exact hncx e' e he'ne hbad
        · intro he'3
          have he'a3 : [e'].Sublist (incidentSubword x w₃) :=
            singleton_sublist_of_mem (List.mem_filter.mpr ⟨he'3, by simp [hxe']⟩)
          have hbad : [e, e', e, e'].Sublist
              (incidentSubword x w₁ ++ [e] ++ incidentSubword x w₂ ++ [e] ++ incidentSubword x w₃) := by
            have h1 := (List.nil_sublist (incidentSubword x w₁)).append (List.Sublist.refl [e])
            have h2 := h1.append he'a2
            have h3 := h2.append (List.Sublist.refl [e])
            have h4 := h3.append he'a3
            simpa using h4
          exact hncx e e' he'ne.symm hbad
      -- Both occurrences of `e'` lie strictly inside `w₂`, contradicting minimality of `w₂.length`!
      have hc2 : w₂.count e' = 2 := by
        have htot := hdo e'
        rw [if_pos he'E, hw_eq] at htot
        simp only [List.count_append, List.count_singleton, beq_iff_eq,
          if_neg he'ne.symm] at htot
        have hc1 : w₁.count e' = 0 := List.count_eq_zero.mpr hnot_out.1
        have hc3 : w₃.count e' = 0 := List.count_eq_zero.mpr hnot_out.2
        omega
      obtain ⟨u₁, u₂, u₃, hu_eq, hu1, hu2, hu3⟩ := split_of_count_eq_two hc2
      have hcomb : (w₁ ++ [e] ++ u₁) ++ e' :: (u₂ ++ e' :: (u₃ ++ [e] ++ w₃)) =
          (f₁ e' he'E) ++ e' :: ((f₂ e' he'E) ++ e' :: (f₃ e' he'E)) := by
        have hA : w = (w₁ ++ [e] ++ u₁) ++ e' :: (u₂ ++ e' :: (u₃ ++ [e] ++ w₃)) := by
          rw [hw_eq, hu_eq]; simp [List.append_assoc]
        have hB : w = (f₁ e' he'E) ++ e' :: ((f₂ e' he'E) ++ e' :: (f₃ e' he'E)) := by
          simpa [List.append_assoc] using hf_eq e' he'E
        rw [← hA, hB]
      have hnotin_pre : e' ∉ (w₁ ++ [e] ++ u₁) := by simp [hnot_out.1, he'ne, hu1]
      obtain ⟨_, htail⟩ := split_first_unique hcomb hnotin_pre (hf₁ e' he'E)
      obtain ⟨hmid_eq, _⟩ := split_first_unique htail hu2 (hf₂ e' he'E)
      have hle := hmin e' he'E
      simp only [dif_pos heE, dif_pos he'E] at hle
      change w₂.length ≤ (f₂ e' he'E).length at hle
      have hlen_w2 : w₂.length = u₁.length + 1 + u₂.length + 1 + u₃.length := by
        rw [hu_eq]; simp; omega
      rw [← hmid_eq] at hle
      omega
    -- Cancel the two occurrences of `e`!
    have hcomm : edgeSwap e * wordProd w₂ = wordProd w₂ * edgeSwap e :=
      wordProd_comm_edgeSwap hdisj
    have hprod : wordProd w = wordProd (w₁ ++ w₂ ++ w₃) := by
      rw [hw_eq]
      simp only [wordProd_append, wordProd_cons, wordProd_nil, mul_one]
      calc wordProd w₁ * edgeSwap e * wordProd w₂ * edgeSwap e * wordProd w₃
          = wordProd w₁ * (edgeSwap e * wordProd w₂) * edgeSwap e * wordProd w₃ := by group
        _ = wordProd w₁ * (wordProd w₂ * edgeSwap e) * edgeSwap e * wordProd w₃ := by rw [hcomm]
        _ = wordProd w₁ * wordProd w₂ * (edgeSwap e * edgeSwap e) * wordProd w₃ := by group
        _ = wordProd w₁ * wordProd w₂ * wordProd w₃ := by rw [edgeSwap_mul_self, mul_one]
    rw [hprod]
    apply ih (E.erase e) (w₁ ++ w₂ ++ w₃)
    · rw [Finset.card_erase_of_mem heE, hE]; omega
    · intro e'
      by_cases h' : e' = e
      · subst h'
        simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
          List.count_append, List.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2,
          List.count_eq_zero.mpr hnot3]
      · have hc := hdo e'
        rw [hw_eq] at hc
        simp only [List.count_append, List.count_singleton, beq_iff_eq, if_neg (Ne.symm h')] at hc
        simp only [Finset.mem_erase, ne_eq, h', not_false_eq_true, true_and, List.count_append]
        omega
    · intro x
      have hf_eq' : incidentSubword x (w₁ ++ w₂ ++ w₃) =
          (incidentSubword x w).filter (fun g => decide (g ≠ e)) := by
        rw [hw_eq]
        simp only [incidentSubword, List.filter_append, List.filter_cons, List.filter_nil]
        have hfl : ∀ u : List (Sym2 V), e ∉ u →
            (u.filter (fun g => decide (x ∈ g))).filter (fun g => decide (g ≠ e)) =
            u.filter (fun g => decide (x ∈ g)) := by
          intro u hu
          rw [List.filter_eq_self]
          intro g hg
          simp only [List.mem_filter, decide_eq_true_eq] at hg
          simp only [decide_eq_true_eq]
          exact fun hge => hu (hge ▸ hg.1)
        rw [hfl w₁ hnot1, hfl w₂ hnot2, hfl w₃ hnot3]
        by_cases hxe : x ∈ e <;> simp [hxe]
      rw [hf_eq']
      exact (hnc x).filter _

end DirectionBackwards

section DirectionForwards

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `G` is acyclic and `f = s(u, v)` is an edge of `G`, then `u` and `v` are not reachable
from each other in `G.deleteEdges {f}`. -/
lemma not_reachable_deleteEdges_of_isAcyclic {G : SimpleGraph V} (hA : G.IsAcyclic)
    {u v : V} (hadj : G.Adj u v) :
    ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
  SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_edge_isBridge.mp hA hadj)

/-- If `S ⊆ V` is closed under all edges appearing in `w`, then `wordProd w` preserves `S`. -/
lemma wordProd_preserves_set {w : List (Sym2 V)} {S : Set V}
    (hS : ∀ e ∈ w, ∀ a b, e = s(a, b) → (a ∈ S ↔ b ∈ S)) :
    ∀ x, x ∈ S ↔ wordProd w x ∈ S := by
  induction w with
  | nil => intro x; simp
  | cons e t ih =>
    intro x
    rw [wordProd_cons, Equiv.Perm.mul_apply]
    rw [ih (fun e' he' => hS e' (List.mem_cons_of_mem _ he'))]
    induction e using Sym2.ind with
    | _ a b =>
      have hab := hS s(a, b) (List.mem_cons_self ..) a b rfl
      simp only [edgeSwap_mk, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1; exact hab
      · subst h2; exact hab.symm
      · rfl

/-- **Lemma 2 (Bridge multiplicity ≥ 2):**
In an acyclic graph `G`, if a word `w` in `E(G)` has `wordProd w = 1` and uses an edge `f`,
then `f` occurs at least twice in `w`. -/
lemma count_ge_two_of_isAcyclic {G : SimpleGraph V} (hA : G.IsAcyclic)
    {w : List (Sym2 V)} {f : Sym2 V}
    (hw_sub : ∀ e ∈ w, e ∈ edgeFin G)
    (hf_mem : f ∈ w)
    (hprod : wordProd w = 1) :
    2 ≤ w.count f := by
  by_contra hlt
  have hpos : 0 < w.count f := List.count_pos_iff.mpr hf_mem
  have hc1 : w.count f = 1 := by omega
  obtain ⟨w₁, w₂, hw_eq, hf1, hf2⟩ := split_of_count_eq_one hc1
  have hfE : f ∈ edgeFin G := hw_sub f hf_mem
  induction f using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := mem_edgeFin.mp hfE
    let G' := G.deleteEdges {s(u, v)}
    let S : Set V := {x | G'.Reachable u x}
    have hclosed : ∀ (u_list : List (Sym2 V)), (∀ e ∈ u_list, e ∈ edgeFin G) → s(u, v) ∉ u_list →
        ∀ e ∈ u_list, ∀ a b, e = s(a, b) → (a ∈ S ↔ b ∈ S) := by
      intro ul hsub hnot e he a b hab
      subst hab
      have hadj_ab : G.Adj a b := mem_edgeFin.mp (hsub _ he)
      have hne : s(a, b) ≠ s(u, v) := fun h => hnot (h ▸ he)
      have hadj' : G'.Adj a b := by
        simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hadj_ab, hne⟩
      exact ⟨fun h => h.trans hadj'.reachable, fun h => h.trans hadj'.symm.reachable⟩
    have hsub1 : ∀ e ∈ w₁, e ∈ edgeFin G := fun e he => hw_sub e (by rw [hw_eq]; simp [he])
    have hsub2 : ∀ e ∈ w₂, e ∈ edgeFin G := fun e he => hw_sub e (by rw [hw_eq]; simp [he])
    have hP1 := wordProd_preserves_set (hclosed w₁ hsub1 hf1)
    have hP2 := wordProd_preserves_set (hclosed w₂ hsub2 hf2)
    let x := (wordProd w₂)⁻¹ u
    have hinv_u : wordProd w₂ ((wordProd w₂)⁻¹ u) = u := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have hxS : x ∈ S := by
      rw [hP2 x]
      change G'.Reachable u (wordProd w₂ ((wordProd w₂)⁻¹ u))
      rw [hinv_u]
    have hwxS : wordProd w x ∈ S := by rw [hprod]; simpa using hxS
    rw [hw_eq, wordProd_append, wordProd_append, wordProd_cons, wordProd_nil, mul_one] at hwxS
    simp only [Equiv.Perm.mul_apply, x, hinv_u, edgeSwap_mk,
      Equiv.swap_apply_left] at hwxS
    have hvS : v ∈ S := (hP1 v).mpr hwxS
    exact not_reachable_deleteEdges_of_isAcyclic hA hadj hvS

/-- Any finite acyclic graph with at least one edge has a vertex of degree 1. -/
lemma exists_degree_one_of_isAcyclic_nonempty {G : SimpleGraph V} (hA : G.IsAcyclic)
    (hne : (edgeFin G).Nonempty) :
    ∃ u : V, ∃! x : V, G.Adj u x := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
    have hadj_ab : G.Adj a b := mem_edgeFin.mp he
    haveI : Nonempty V := ⟨a⟩
    obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
    have hp_pos : 0 < p.length := by
      have h1 := hmax a b (SimpleGraph.Walk.cons hadj_ab .nil) (by simp [hadj_ab.ne])
      simp at h1
      omega
    have hnil : ¬ p.Nil := by
      intro h
      rw [SimpleGraph.Walk.nil_iff_length_eq.mp h] at hp_pos
      omega
    refine ⟨u, p.snd, p.adj_snd hnil, fun w hadj => ?_⟩
    apply hA.eq_snd_of_adj_start hp hadj
    by_contra hnm
    have hlen := hmax w v (p.cons hadj.symm) (hp.cons hnm)
    simp at hlen

/-- Excursion lemma: if `G'` is acyclic, `w₁ ++ w₂ ++ w₃` is a double-occurrence word on `G'`
that is non-crossing at `x`, and `wordProd w₂ x = x`, then no edge incident to `x` crosses the
boundary of `w₂` (every `g ∈ w₂` with `x ∈ g` satisfies `g ∉ w₁ ∧ g ∉ w₃`). -/
lemma excursion_lemma {G' : SimpleGraph V} (hA' : G'.IsAcyclic)
    {w₁ w₂ w₃ : List (Sym2 V)} {x : V}
    (hsub : ∀ e ∈ w₁ ++ w₂ ++ w₃, e ∈ edgeFin G')
    (hdo' : DoubleOccurrence (edgeFin G') (w₁ ++ w₂ ++ w₃))
    (hnc' : NonCrossing (incidentSubword x (w₁ ++ w₂ ++ w₃)))
    (hfix : wordProd w₂ x = x) :
    ∀ g ∈ w₂, x ∈ g → g ∉ w₁ ∧ g ∉ w₃ := by
  have hbranch : ∀ g ∈ edgeFin G', x ∈ g →
      ∃ C : Set V, x ∉ C ∧ (edgeSwap g x ∈ C) ∧
        (∀ e ∈ edgeFin G', e ≠ g → ∀ a b, e = s(a, b) → (a ∈ C ↔ b ∈ C)) := by
    intro g hg hxg
    induction g using Sym2.ind with
    | _ a b =>
      have hadj : G'.Adj a b := mem_edgeFin.mp hg
      simp only [Sym2.mem_iff] at hxg
      rcases hxg with hxa | hxb
      · subst hxa
        refine ⟨{z | (G'.deleteEdges {s(x, b)}).Reachable b z}, ?_, ?_, ?_⟩
        · intro hrx
          exact not_reachable_deleteEdges_of_isAcyclic hA' hadj hrx.symm
        · simp [SimpleGraph.Reachable.refl]
        · intro e he hne c d hcd
          subst hcd
          have hadj_cd : G'.Adj c d := mem_edgeFin.mp he
          have hadj' : (G'.deleteEdges {s(x, b)}).Adj c d := by
            simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨hadj_cd, hne⟩
          exact ⟨fun h => h.trans hadj'.reachable, fun h => h.trans hadj'.symm.reachable⟩
      · subst hxb
        refine ⟨{z | (G'.deleteEdges {s(a, x)}).Reachable a z}, ?_, ?_, ?_⟩
        · intro hrx
          exact not_reachable_deleteEdges_of_isAcyclic hA' hadj hrx
        · simp [SimpleGraph.Reachable.refl]
        · intro e he hne c d hcd
          subst hcd
          have hadj_cd : G'.Adj c d := mem_edgeFin.mp he
          have hadj' : (G'.deleteEdges {s(a, x)}).Adj c d := by
            simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨hadj_cd, hne⟩
          exact ⟨fun h => h.trans hadj'.reachable, fun h => h.trans hadj'.symm.reachable⟩
  let pos (t : ℕ) : V := wordProd (w₂.drop t) x
  have hpos_end : pos w₂.length = x := by simp [pos]
  have hpos_start : pos 0 = x := by simpa [pos] using hfix
  have hpos_step : ∀ t (ht : t < w₂.length), pos t = edgeSwap w₂[t] (pos (t + 1)) := by
    intro t ht
    simp only [pos]
    rw [List.drop_eq_getElem_cons ht, wordProd_cons, Equiv.Perm.mul_apply]
  -- If `pos (t + 1) = x` and `x ∈ w₂[t]`, then `w₂[t]` must appear again at some `s < t` with `pos s = x`!
  have hreturn : ∀ t (ht : t < w₂.length), pos (t + 1) = x → x ∈ w₂[t] →
      ∃ s, s < t ∧ ∃ (hs : s < w₂.length), w₂[s] = w₂[t] ∧ pos s = x := by
    intro t ht hpt1 hxgt
    set g := w₂[t]
    have hg_mem : g ∈ edgeFin G' := hsub g (by simp [g, List.getElem_mem ht])
    obtain ⟨C, hxC, hgxC, hpres⟩ := hbranch g hg_mem hxgt
    have hptC : pos t ∈ C := by rw [hpos_step t ht, hpt1]; exact hgxC
    let S_out := (Finset.range t).filter (fun k => pos k ∉ C)
    have hSne : S_out.Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by rwa [hpos_start]⟩⟩
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      exact hxC (hpos_start ▸ hptC)
    let s := S_out.max' hSne
    have hs_mem : s ∈ S_out := Finset.max'_mem S_out hSne
    have hs_lt : s < t := Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1
    have hs_notC : pos s ∉ C := (Finset.mem_filter.mp hs_mem).2
    have hs_len : s < w₂.length := by omega
    have hs1_C : pos (s + 1) ∈ C := by
      by_cases hu : s + 1 = t
      · rwa [hu]
      · by_contra huC
        have : s + 1 ∈ S_out := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), huC⟩
        have := Finset.le_max' S_out (s + 1) this
        omega
    have hws_eq : w₂[s] = g := by
      by_contra hne
      have hws_G : w₂[s] ∈ edgeFin G' := hsub _ (by simp [List.getElem_mem hs_len])
      have hstep := hpos_step s hs_len
      have hpr : pos (s + 1) ∈ C ↔ edgeSwap w₂[s] (pos (s + 1)) ∈ C := by
        have h1 : ∀ a b, w₂[s] = s(a, b) → (a ∈ C ↔ b ∈ C) := hpres w₂[s] hws_G hne
        generalize w₂[s] = e at h1 ⊢
        induction e using Sym2.ind with
        | _ a b =>
          have hab := h1 a b rfl
          simp only [edgeSwap_mk, Equiv.swap_apply_def]
          split_ifs with ha hb
          · rw [ha]; exact hab
          · rw [hb]; exact hab.symm
          · rfl
      exact hs_notC (hstep ▸ hpr.mp hs1_C)
    have hps_eq_x : pos s = x := by
      have hstep := hpos_step s hs_len
      rw [hws_eq] at hstep
      have hmemg : pos (s + 1) ∈ g := by
        by_contra hnm
        rw [edgeSwap_apply_of_not_mem hnm] at hstep
        exact hs_notC (hstep ▸ hs1_C)
      generalize hg_gen : g = e at hxgt hmemg hstep
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hxgt hmemg
        rw [hstep, edgeSwap_mk]
        rcases hxgt with rfl | rfl <;> rcases hmemg with h1 | h1
        · exact (hxC (h1 ▸ hs1_C)).elim
        · rw [h1, Equiv.swap_apply_right]
        · rw [h1, Equiv.swap_apply_left]
        · exact (hxC (h1 ▸ hs1_C)).elim
    exact ⟨s, hs_lt, hs_len, hws_eq, hps_eq_x⟩
  -- Helper: from three indices `s < i < t` in `w₂` with `x` in all three edges,
  -- `[w₂[s], w₂[i], w₂[t]]` is a sublist of `incidentSubword x w₂`!
  have sub3_inc : ∀ s i t (hs : s < w₂.length) (hi : i < w₂.length) (ht : t < w₂.length),
      s < i → i < t → x ∈ w₂[s] → x ∈ w₂[i] → x ∈ w₂[t] →
      [w₂[s], w₂[i], w₂[t]].Sublist (incidentSubword x w₂) := by
    intro s i t hs hi ht hsi hit hxs hxi hxt
    -- Prove `[w₂[s], w₂[i], w₂[t]].Sublist w₂`, then filter!
    have hsub_w2 : [w₂[s], w₂[i], w₂[t]].Sublist w₂ := by
      have hsplit1 : w₂ = w₂.take (s + 1) ++ w₂.drop (s + 1) := (List.take_append_drop _ _).symm
      have h1 : [w₂[s]].Sublist (w₂.take (s + 1)) := by
        apply singleton_sublist_of_mem
        rw [List.mem_iff_getElem]
        exact ⟨s, by simp; omega, by simp⟩
      have hsplit2 : w₂.drop (s + 1) = (w₂.drop (s + 1)).take (i - s) ++ (w₂.drop (s + 1)).drop (i - s) :=
        (List.take_append_drop _ _).symm
      have h2 : [w₂[i]].Sublist ((w₂.drop (s + 1)).take (i - s)) := by
        apply singleton_sublist_of_mem
        rw [List.mem_iff_getElem]
        refine ⟨i - (s + 1), by simp; omega, ?_⟩
        simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
      have h3 : [w₂[t]].Sublist ((w₂.drop (s + 1)).drop (i - s)) := by
        apply singleton_sublist_of_mem
        rw [List.mem_iff_getElem]
        refine ⟨t - (i + 1), by simp; omega, ?_⟩
        simp only [List.getElem_drop]
        congr 1; omega
      have h23 := h2.append h3
      rw [← hsplit2] at h23
      have h123 := h1.append h23
      rw [← hsplit1] at h123
      simpa using h123
    have hfilt := hsub_w2.filter (fun e => decide (x ∈ e))
    simpa [incidentSubword, hxs, hxi, hxt] using hfilt
  -- Helper: if `w₂[j] = w₂[i]` with `j ≠ i`, then `2 ≤ w₂.count w₂[i]`.
  have count_ge_two_of_ne : ∀ i j (hi : i < w₂.length) (hj : j < w₂.length),
      i ≠ j → w₂[i] = w₂[j] → 2 ≤ w₂.count w₂[i] := by
    intro i j hi hj hne heq
    have hlt : min i j < max i j := by omega
    set a := min i j
    set b := max i j
    have ha : a < w₂.length := by omega
    have hb : b < w₂.length := by omega
    have hga : w₂[a] = w₂[i] := by
      rcases min_choice i j with h | h <;> simp [a, h, heq]
    have hgb : w₂[b] = w₂[i] := by
      rcases max_choice i j with h | h <;> simp [b, h, heq]
    have hsub : [w₂[i], w₂[i]].Sublist w₂ := by
      have hsp : w₂ = w₂.take (a + 1) ++ w₂.drop (a + 1) := (List.take_append_drop _ _).symm
      have h1 : [w₂[i]].Sublist (w₂.take (a + 1)) := by
        apply singleton_sublist_of_mem
        rw [List.mem_iff_getElem]
        exact ⟨a, by simp; omega, by simp [hga]⟩
      have h2 : [w₂[i]].Sublist (w₂.drop (a + 1)) := by
        apply singleton_sublist_of_mem
        rw [List.mem_iff_getElem]
        refine ⟨b - (a + 1), by simp; omega, ?_⟩
        simp only [List.getElem_drop]
        have : a + 1 + (b - (a + 1)) = b := by omega
        simp [this, hgb]
      have h12 := h1.append h2
      rw [← hsp] at h12
      simpa using h12
    have := hsub.count_le w₂[i]
    simpa using this
  -- Main claim: for every `g ∈ w₂` with `x ∈ g`, `g ∉ w₁ ∧ g ∉ w₃`.
  intro g hg hxg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hfinish_of_pair : ∀ j (hj : j < w₂.length), j ≠ i → w₂[j] = w₂[i] →
      w₂[i] ∉ w₁ ∧ w₂[i] ∉ w₃ := by
    intro j hj hji hgj
    have hc2 := count_ge_two_of_ne i j hi hj hji.symm hgj.symm
    have hgE : w₂[i] ∈ edgeFin G' := hsub _ (by simp [List.getElem_mem hi])
    have htot := hdo' w₂[i]
    rw [if_pos hgE, List.count_append, List.count_append] at htot
    exact ⟨List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩
  by_cases hpi1 : pos (i + 1) = x
  · obtain ⟨s, hst, hs_len, hws, _⟩ := hreturn i hi hpi1 hxg
    exact hfinish_of_pair s hs_len (by omega) hws
  · let S_x := (Finset.Icc (i + 1) w₂.length).filter (fun k => pos k = x)
    have hSx_ne : S_x.Nonempty := ⟨w₂.length, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hpos_end⟩⟩
    let k₀ := S_x.min' hSx_ne
    have hk0_mem : k₀ ∈ S_x := Finset.min'_mem S_x hSx_ne
    have hk0_ge : i + 1 ≤ k₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk0_mem).1).1
    have hk0_le : k₀ ≤ w₂.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk0_mem).1).2
    have hk0_pos : pos k₀ = x := (Finset.mem_filter.mp hk0_mem).2
    have hk0_gt : i + 1 < k₀ := by
      by_contra hle
      have : k₀ = i + 1 := by omega
      exact hpi1 (this ▸ hk0_pos)
    let t := k₀ - 1
    have ht_len : t < w₂.length := by omega
    have ht_gt : i < t := by omega
    have hpt1 : pos (t + 1) = x := by
      have : t + 1 = k₀ := by omega
      rwa [this]
    have hpt_ne : pos t ≠ x := by
      intro hpx
      have : t ∈ S_x := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpx⟩
      have := Finset.min'_le S_x t this
      omega
    have hxgt : x ∈ w₂[t] := by
      by_contra hnm
      have := hpos_step t ht_len
      rw [hpt1, edgeSwap_apply_of_not_mem hnm] at this
      exact hpt_ne this
    obtain ⟨s, hst, hs_len, hws, hps_x⟩ := hreturn t ht_len hpt1 hxgt
    have hs_le_i : s ≤ i := by
      by_contra hlt
      have : s ∈ S_x := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hps_x⟩
      have := Finset.min'_le S_x s this
      omega
    by_cases hsi : s = i
    · exact hfinish_of_pair t ht_len (by omega) (hsi ▸ hws.symm)
    · by_cases heq : w₂[i] = w₂[t]
      · exact hfinish_of_pair t ht_len (by omega) heq.symm
      · -- `s < i < t` and `w₂[s] = w₂[t] ≠ w₂[i]`: directly contradict `hnc'` if `w₂[i] ∈ w₁` or `w₂[i] ∈ w₃`!
        have hsub3 : [w₂[t], w₂[i], w₂[t]].Sublist (incidentSubword x w₂) := by
          have := sub3_inc s i t hs_len hi ht_len (by omega) ht_gt (hws ▸ hxgt) hxg hxgt
          rwa [hws] at this
        have hinc_eq : incidentSubword x (w₁ ++ w₂ ++ w₃) =
            incidentSubword x w₁ ++ incidentSubword x w₂ ++ incidentSubword x w₃ := by
          simp [incidentSubword]
        rw [hinc_eq] at hnc'
        constructor
        · intro hmem1
          have h1 : [w₂[i]].Sublist (incidentSubword x w₁) :=
            singleton_sublist_of_mem (List.mem_filter.mpr ⟨hmem1, by simp [hxg]⟩)
          have hbad : [w₂[i], w₂[t], w₂[i], w₂[t]].Sublist
              (incidentSubword x w₁ ++ incidentSubword x w₂ ++ incidentSubword x w₃) := by
            have := (h1.append hsub3).append (List.nil_sublist (incidentSubword x w₃))
            simpa using this
          exact hnc' w₂[i] w₂[t] heq hbad
        · intro hmem3
          have h3 : [w₂[i]].Sublist (incidentSubword x w₃) :=
            singleton_sublist_of_mem (List.mem_filter.mpr ⟨hmem3, by simp [hxg]⟩)
          have hbad : [w₂[t], w₂[i], w₂[t], w₂[i]].Sublist
              (incidentSubword x w₁ ++ incidentSubword x w₂ ++ incidentSubword x w₃) := by
            have := ((List.nil_sublist (incidentSubword x w₁)).append hsub3).append h3
            simpa using this
          exact hnc' w₂[t] w₂[i] (Ne.symm heq) hbad

/-- Main induction for the `⇒` direction of Conjecture 1(iii), for all finite acyclic graphs. -/
theorem nonCrossing_of_wordProd_eq_one_acyclic :
    ∀ n : ℕ, ∀ (G : SimpleGraph V) (w : List (Sym2 V)),
      G.IsAcyclic →
      (edgeFin G).card = n →
      DoubleOccurrence (edgeFin G) w →
      wordProd w = 1 →
      ∀ x : V, NonCrossing (incidentSubword x w) := by
  intro n
  induction n with
  | zero =>
    intro G w _ hE hdo _ x
    have hE0 : edgeFin G = ∅ := Finset.card_eq_zero.mp hE
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons e t =>
        have h1 := hdo e; simp [hE0] at h1
    simp [hw, incidentSubword, NonCrossing]
  | succ n ih =>
    intro G w hA hE hdo hprod
    obtain ⟨u, x, hux, hux_uniq⟩ :=
      exists_degree_one_of_isAcyclic_nonempty hA (Finset.card_pos.mp (by omega))
    set f := s(u, x)
    have hfE : f ∈ edgeFin G := mem_edgeFin.mpr hux
    have hcf : w.count f = 2 := by have := hdo f; rwa [if_pos hfE] at this
    obtain ⟨w₁, w₂, w₃, hw_eq, hf1, hf2, hf3⟩ := split_of_count_eq_two hcf
    set G' := G.deleteEdges {f}
    have hA' : G'.IsAcyclic := hA.anti (SimpleGraph.deleteEdges_le _)
    have hE'_eq : edgeFin G' = (edgeFin G).erase f := by
      ext e
      simp only [G', edgeFin, Set.mem_toFinset, Finset.mem_erase, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_diff, Set.mem_singleton_iff]
      tauto
    have hE'_card : (edgeFin G').card = n := by
      rw [hE'_eq, Finset.card_erase_of_mem hfE, hE]; omega
    have hu_not_G' : ∀ e ∈ edgeFin G', u ∉ e := by
      intro e he hue
      rw [hE'_eq, Finset.mem_erase] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := mem_edgeFin.mp he.2
        simp only [Sym2.mem_iff] at hue
        rcases hue with rfl | rfl
        · have hb : b = x := hux_uniq b hadj
          exact he.1 (by simp [f, hb])
        · have ha : a = x := hux_uniq a hadj.symm
          exact he.1 (by simp [f, ha, Sym2.eq_swap])
    have hw'_do : DoubleOccurrence (edgeFin G') (w₁ ++ w₂ ++ w₃) := by
      intro e
      by_cases hef : e = f
      · subst hef
        simp [hE'_eq, List.count_append, List.count_eq_zero.mpr hf1,
          List.count_eq_zero.mpr hf2, List.count_eq_zero.mpr hf3]
      · have hc := hdo e
        rw [hw_eq] at hc
        simp only [List.count_append, List.count_singleton, beq_iff_eq, if_neg (Ne.symm hef)] at hc
        simp only [hE'_eq, Finset.mem_erase, ne_eq, hef, not_false_eq_true, true_and, List.count_append]
        omega
    have hw'_sub : ∀ e ∈ w₁ ++ w₂ ++ w₃, e ∈ edgeFin G' := by
      intro e he
      by_contra hnot
      have h0 := hw'_do e
      rw [if_neg hnot] at h0
      exact (List.count_eq_zero.mp h0) he
    have hu_not_1 : ∀ e ∈ w₁, u ∉ e := fun e he => hu_not_G' e (hw'_sub e (by simp [he]))
    have hu_not_2 : ∀ e ∈ w₂, u ∉ e := fun e he => hu_not_G' e (hw'_sub e (by simp [he]))
    have hu_not_3 : ∀ e ∈ w₃, u ∉ e := fun e he => hu_not_G' e (hw'_sub e (by simp [he]))
    have hfix_u1 : wordProd w₁ u = u := wordProd_apply_of_not_mem hu_not_1
    have hfix_u2 : wordProd w₂ u = u := wordProd_apply_of_not_mem hu_not_2
    have hfix_u3 : wordProd w₃ u = u := wordProd_apply_of_not_mem hu_not_3
    have hfix_x2 : wordProd w₂ x = x := by
      have hu_eq : wordProd w u = u := by rw [hprod]; rfl
      rw [hw_eq] at hu_eq
      simp only [wordProd_append, wordProd_cons, wordProd_nil, mul_one,
        Equiv.Perm.mul_apply, hfix_u3] at hu_eq
      simp only [f, edgeSwap_mk, Equiv.swap_apply_left] at hu_eq
      have h1 : Equiv.swap u x (wordProd w₂ x) = u := by
        apply (wordProd w₁).injective
        rw [hu_eq, hfix_u1]
      calc wordProd w₂ x = Equiv.swap u x (Equiv.swap u x (wordProd w₂ x)) := by simp
        _ = Equiv.swap u x u := by rw [h1]
        _ = x := Equiv.swap_apply_left u x
    have hconj : edgeSwap f * wordProd w₂ * edgeSwap f = wordProd w₂ := by
      ext z
      simp only [Equiv.Perm.mul_apply, f, edgeSwap_mk]
      by_cases hzu : z = u
      · subst hzu; simp [hfix_x2, hfix_u2]
      · by_cases hzx : z = x
        · subst hzx; simp [hfix_u2, hfix_x2]
        · rw [Equiv.swap_apply_of_ne_of_ne hzu hzx]
          have h1 : wordProd w₂ z ≠ u := fun h => hzu ((wordProd w₂).injective (h.trans hfix_u2.symm))
          have h2 : wordProd w₂ z ≠ x := fun h => hzx ((wordProd w₂).injective (h.trans hfix_x2.symm))
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
    have hprod' : wordProd (w₁ ++ w₂ ++ w₃) = 1 := by
      rw [← hprod, hw_eq]
      simp only [wordProd_append, wordProd_cons, wordProd_nil, mul_one]
      calc wordProd w₁ * wordProd w₂ * wordProd w₃
          = wordProd w₁ * (edgeSwap f * wordProd w₂ * edgeSwap f) * wordProd w₃ := by rw [hconj]
        _ = wordProd w₁ * edgeSwap f * wordProd w₂ * edgeSwap f * wordProd w₃ := by group
    have hnc' := ih G' (w₁ ++ w₂ ++ w₃) hA' hE'_card hw'_do hprod'
    intro y
    by_cases hyu : y = u
    · subst hyu
      have hinc_u : incidentSubword y w = [f, f] := by
        rw [hw_eq]
        simp only [incidentSubword, List.filter_append, List.filter_cons, List.filter_nil]
        have hf_y : y ∈ f := by simp [f]
        have hf_empty : ∀ l : List (Sym2 V), (∀ e ∈ l, y ∉ e) →
            l.filter (fun e => decide (y ∈ e)) = [] := by
          intro l hl; rw [List.filter_eq_nil_iff]; intro e he; simp [hl e he]
        rw [hf_empty w₁ hu_not_1, hf_empty w₂ hu_not_2, hf_empty w₃ hu_not_3]
        simp [hf_y]
      rw [hinc_u]
      intro a b _ hs
      have hlen := hs.length_le
      simp at hlen
    · by_cases hyx : y = x
      · subst hyx
        have hno_cross := excursion_lemma hA' hw'_sub hw'_do (hnc' y) hfix_x2
        have hinc_w : incidentSubword y w =
            incidentSubword y w₁ ++ [f] ++ incidentSubword y w₂ ++ [f] ++ incidentSubword y w₃ := by
          rw [hw_eq]
          simp [incidentSubword, f]
        rw [hinc_w]
        apply nonCrossing_insert_pair
        · intro h; exact hf1 (List.mem_filter.mp h).1
        · intro h; exact hf2 (List.mem_filter.mp h).1
        · intro h; exact hf3 (List.mem_filter.mp h).1
        · simpa [incidentSubword] using hnc' y
        · intro b hb
          simp only [incidentSubword, List.mem_filter, decide_eq_true_eq] at hb ⊢
          obtain ⟨h1, h3⟩ := hno_cross b hb.1 hb.2
          exact ⟨fun h => h1 h.1, fun h => h3 h.1⟩
      · have hyf : y ∉ f := by simp [f, hyu, hyx]
        have hinc_eq : incidentSubword y w = incidentSubword y (w₁ ++ w₂ ++ w₃) := by
          rw [hw_eq]
          simp [incidentSubword, hyf]
        rw [hinc_eq]
        exact hnc' y

/-- Sum of counts of elements in a finite set `S` over a list `w` with all elements in `S` equals `w.length`. -/
lemma sum_count_eq_length {α : Type*} [DecidableEq α] {S : Finset α} {w : List α}
    (hsub : ∀ a ∈ w, a ∈ S) :
    ∑ a ∈ S, w.count a = w.length := by
  induction w with
  | nil => simp
  | cons x t ih =>
    have hx : x ∈ S := hsub x (List.mem_cons_self ..)
    rw [List.length_cons, ← ih (fun a ha => hsub a (List.mem_cons_of_mem _ ha))]
    have hsplit : ∑ a ∈ S, (x :: t).count a =
        ∑ a ∈ S, (t.count a + if a = x then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hax : a = x
      · subst hax; simp [List.count_cons_self]
      · rw [List.count_cons_of_ne (Ne.symm hax), if_neg hax, add_zero]
    rw [hsplit, Finset.sum_add_distrib]
    simp [hx]

/-- **Conjecture 1(iii) (`arXiv:2610.14373v1`), for any finite acyclic graph `T`:** -/
theorem acyclic_wordProd_eq_one_iff {T : SimpleGraph V} (hA : T.IsAcyclic)
    {w : List (Sym2 V)}
    (hlen : w.length = 2 * (edgeFin T).card)
    (hsub : ∀ e ∈ w, e ∈ edgeFin T)
    (hsurj : ∀ e ∈ edgeFin T, e ∈ w) :
    wordProd w = 1 ↔
      DoubleOccurrence (edgeFin T) w ∧ ∀ x : V, NonCrossing (incidentSubword x w) := by
  constructor
  · intro hprod
    have hge : ∀ e ∈ edgeFin T, 2 ≤ w.count e := fun e he =>
      count_ge_two_of_isAcyclic hA hsub (hsurj e he) hprod
    have hsum_eq := sum_count_eq_length hsub
    have hdo : DoubleOccurrence (edgeFin T) w := by
      intro e
      by_cases he : e ∈ edgeFin T
      · rw [if_pos he]
        have hsum_le : ∑ g ∈ edgeFin T, 2 = ∑ g ∈ edgeFin T, w.count g := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, ← hlen, hsum_eq]
        exact ((Finset.sum_eq_sum_iff_of_le hge).mp hsum_le e he).symm
      · rw [if_neg he]
        exact List.count_eq_zero.mpr (fun hm => he (hsub e hm))
    exact ⟨hdo, nonCrossing_of_wordProd_eq_one_acyclic (edgeFin T).card T w hA rfl hdo hprod⟩
  · rintro ⟨hdo, hnc⟩
    exact wordProd_eq_one_of_nonCrossing (edgeFin T).card (edgeFin T) w rfl hdo hnc

/-- **Conjecture 1(iii) (`arXiv:2610.14373v1`) for Trees:** -/
theorem conjecture1_trees {T : SimpleGraph V} (hT : T.IsTree) [Fintype T.edgeSet]
    {w : List (Sym2 V)}
    (hlen : w.length = 2 * T.edgeFinset.card)
    (hsub : ∀ e ∈ w, e ∈ T.edgeFinset)
    (hsurj : ∀ e ∈ T.edgeFinset, e ∈ w) :
    wordProd w = 1 ↔
      DoubleOccurrence T.edgeFinset w ∧ ∀ x : V, NonCrossing (incidentSubword x w) := by
  rw [← edgeFin_eq_edgeFinset T] at hlen hsub hsurj ⊢
  exact acyclic_wordProd_eq_one_iff hT.isAcyclic hlen hsub hsurj

end DirectionForwards

section StarsConjecture1i

/-- All words of length `k` over a finite set `S` (as a `Finset (List α)`). -/
noncomputable def wordsOfLen {α : Type*} [DecidableEq α] (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => S.biUnion fun a => (wordsOfLen S k).image (a :: ·)

lemma mem_wordsOfLen {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ} {w : List α} :
    w ∈ wordsOfLen S k ↔ w.length = k ∧ ∀ a ∈ w, a ∈ S := by
  induction k generalizing w with
  | zero =>
    simp only [wordsOfLen, Finset.mem_singleton]
    cases w <;> simp
  | succ k ih =>
    simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_image, ih]
    cases w with
    | nil => simp
    | cons x t =>
      constructor
      · rintro ⟨a, haS, u, ⟨hu_len, hu_sub⟩, hcons⟩
        simp only [List.cons.injEq] at hcons
        rcases hcons with ⟨rfl, rfl⟩
        exact ⟨by simp [hu_len], fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact haS
          · exact hu_sub b hb'⟩
      · rintro ⟨hlen, hsub⟩
        exact ⟨x, hsub x (List.mem_cons_self ..), t,
          ⟨by simpa using hlen, fun b hb => hsub b (List.mem_cons_of_mem _ hb)⟩, rfl⟩

/-- The finite set of non-crossing double-occurrence words on a finite alphabet `S`. -/
noncomputable def ncWords {α : Type*} [DecidableEq α] (S : Finset α) : Finset (List α) :=
  (wordsOfLen S (2 * S.card)).filter fun w => DoubleOccurrence S w ∧ NonCrossing w

lemma mem_ncWords {α : Type*} [DecidableEq α] {S : Finset α} {w : List α} :
    w ∈ ncWords S ↔ DoubleOccurrence S w ∧ NonCrossing w := by
  simp only [ncWords, Finset.mem_filter, mem_wordsOfLen, and_iff_right_iff_imp]
  rintro ⟨hdo, _⟩
  have hsub : ∀ a ∈ w, a ∈ S := by
    intro a ha
    by_contra hnot
    have h0 := hdo a; rw [if_neg hnot] at h0
    exact (List.count_eq_zero.mp h0) ha
  refine ⟨?_, hsub⟩
  rw [← sum_count_eq_length hsub]
  calc ∑ a ∈ S, w.count a = ∑ _a ∈ S, 2 := Finset.sum_congr rfl fun a ha => by rw [hdo a, if_pos ha]
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Counting theorem: `|(ncWords S)| = (|S|)! * catalan |S|`. -/
theorem card_ncWords {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ S : Finset α, S.card = n →
      (ncWords S).card = n.factorial * catalan n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hScard
    cases n with
    | zero =>
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hScard
      subst hS0
      have heq : ncWords (∅ : Finset α) = {[]} := by
        ext w
        simp only [mem_ncWords, Finset.mem_singleton]
        constructor
        · rintro ⟨hdo, _⟩
          cases w with
          | nil => rfl
          | cons x _ => have := hdo x; simp at this
        · rintro rfl
          exact ⟨fun _ => by simp, fun _ _ _ hs => by have := hs.length_le; simp at this⟩
      rw [heq, Finset.card_singleton, Nat.factorial_zero, catalan_zero]
    | succ m =>
      -- Partition `ncWords S` by the first letter `a ∈ S`, the set `T ⊆ S.erase a` of letters inside
      -- the matched pair `(a, a)`, the inside word `u ∈ ncWords T`, and the outside word
      -- `v ∈ ncWords ((S.erase a) \ T)`!
      let piece (a : α) (T : Finset α) : Finset (List α) :=
        ((ncWords T) ×ˢ (ncWords ((S.erase a) \ T))).image fun uv => a :: (uv.1 ++ [a] ++ uv.2)
      have hdecomp : ncWords S =
          S.biUnion fun a => (S.erase a).powerset.biUnion fun T => piece a T := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_powerset, piece, Finset.mem_image,
          Finset.mem_product, Prod.exists, mem_ncWords]
        constructor
        · rintro ⟨hdo, hnc⟩
          -- `w` is nonempty since `S.card = m + 1 > 0`
          have hwne : w ≠ [] := by
            intro hnil
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have := hdo x; simp [hnil, hx] at this
          cases w with
          | nil => exact (hwne rfl).elim
          | cons a rest =>
            have haS : a ∈ S := by
              by_contra hnot
              have := hdo a; rw [if_neg hnot, List.count_cons_self] at this; omega
            have hca : rest.count a = 1 := by
              have := hdo a; rw [if_pos haS, List.count_cons_self] at this; omega
            obtain ⟨u, v, hrest, hau, hav⟩ := split_of_count_eq_one hca
            subst hrest
            -- Let `T = u.toFinset`. Show `T ⊆ S.erase a`, `u ∈ ncWords T`, `v ∈ ncWords ((S.erase a) \ T)`!
            let T := u.toFinset
            have hTsub : T ⊆ S.erase a := by
              intro b hb
              rw [List.mem_toFinset] at hb
              rw [Finset.mem_erase]
              refine ⟨fun hba => hau (hba ▸ hb), ?_⟩
              by_contra hnot
              have := hdo b
              rw [if_neg hnot] at this
              have hbmem : b ∈ a :: (u ++ [a] ++ v) := by simp [hb]
              exact (List.count_eq_zero.mp this) hbmem
            have hdisj_uv : ∀ b ∈ u, b ∉ v := by
              intro b hbu hbv
              have hba : b ≠ a := fun h => hau (h ▸ hbu)
              have hbad : [a, b, a, b].Sublist (a :: (u ++ [a] ++ v)) := by
                have h1 := (singleton_sublist_of_mem hbu).append (List.Sublist.refl [a])
                have h2 := h1.append (singleton_sublist_of_mem hbv)
                exact List.Sublist.cons_cons a (by simpa [List.append_assoc] using h2)
              exact hnc a b hba.symm hbad
            have hu_do : DoubleOccurrence T u := by
              intro b
              by_cases hbu : b ∈ u
              · rw [if_pos (List.mem_toFinset.mpr hbu)]
                have hbS : b ∈ S := (Finset.mem_erase.mp (hTsub (List.mem_toFinset.mpr hbu))).2
                have hba : b ≠ a := (Finset.mem_erase.mp (hTsub (List.mem_toFinset.mpr hbu))).1
                have htot := hdo b
                rw [if_pos hbS, List.count_cons_of_ne hba.symm] at htot
                simp only [List.count_append, List.count_singleton, beq_iff_eq,
                  if_neg hba.symm] at htot
                have hv0 : v.count b = 0 := List.count_eq_zero.mpr (hdisj_uv b hbu)
                omega
              · rw [if_neg (by simpa [T] using hbu)]
                exact List.count_eq_zero.mpr hbu
            have hv_do : DoubleOccurrence ((S.erase a) \ T) v := by
              intro b
              by_cases hb : b ∈ (S.erase a) \ T
              · rw [if_pos hb]
                rw [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset] at hb
                have htot := hdo b
                rw [if_pos hb.1.2, List.count_cons_of_ne hb.1.1.symm] at htot
                simp only [List.count_append, List.count_singleton, beq_iff_eq,
                  if_neg hb.1.1.symm] at htot
                have hu0 : u.count b = 0 := List.count_eq_zero.mpr hb.2
                omega
              · rw [if_neg hb]
                rw [List.count_eq_zero]
                intro hbv
                apply hb
                rw [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]
                refine ⟨⟨fun hba => hav (hba ▸ hbv), ?_⟩, fun hbu => hdisj_uv b hbu hbv⟩
                by_contra hnot
                have h0 := hdo b; rw [if_neg hnot] at h0
                exact (List.count_eq_zero.mp h0) (by simp [hbv])
            have hu_nc : NonCrossing u := hnc.sublist (by
              have := (List.Sublist.refl u).append (List.nil_sublist ([a] ++ v))
              exact List.Sublist.cons a (by simpa [List.append_assoc] using this))
            have hv_nc : NonCrossing v := hnc.sublist (by
              have := (List.nil_sublist (u ++ [a])).append (List.Sublist.refl v)
              exact List.Sublist.cons a (by simpa [List.append_assoc] using this))
            exact ⟨a, haS, T, hTsub, u, v, ⟨⟨hu_do, hu_nc⟩, ⟨hv_do, hv_nc⟩⟩, rfl⟩
        · rintro ⟨a, haS, T, hTsub, u, v, ⟨⟨hu_do, hu_nc⟩, ⟨hv_do, hv_nc⟩⟩, rfl⟩
          have haT : a ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
          have hau : a ∉ u := by
            have := hu_do a; rw [if_neg haT] at this; exact List.count_eq_zero.mp this
          have hav : a ∉ v := by
            have := hv_do a; simp at this; exact List.count_eq_zero.mp this
          have hdisj : ∀ b ∈ u, b ∉ v := by
            intro b hbu hbv
            have hbT : b ∈ T := by
              by_contra hnot
              have := hu_do b; rw [if_neg hnot] at this
              exact (List.count_eq_zero.mp this) hbu
            have hbV : b ∈ (S.erase a) \ T := by
              by_contra hnot
              have := hv_do b; rw [if_neg hnot] at this
              exact (List.count_eq_zero.mp this) hbv
            exact (Finset.mem_sdiff.mp hbV).2 hbT
          constructor
          · intro b
            by_cases hba : b = a
            · subst hba
              rw [if_pos haS, List.count_cons_self]
              simp [List.count_append, List.count_eq_zero.mpr hau, List.count_eq_zero.mpr hav]
            · rw [List.count_cons_of_ne (Ne.symm hba)]
              simp only [List.count_append, List.count_singleton, beq_iff_eq, if_neg (Ne.symm hba)]
              have hu := hu_do b
              have hv := hv_do b
              by_cases hbS : b ∈ S
              · rw [if_pos hbS]
                by_cases hbT : b ∈ T
                · rw [if_pos hbT] at hu
                  have : b ∉ (S.erase a) \ T := fun h => (Finset.mem_sdiff.mp h).2 hbT
                  rw [if_neg this] at hv
                  omega
                · rw [if_neg hbT] at hu
                  have : b ∈ (S.erase a) \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hba, hbS⟩, hbT⟩
                  rw [if_pos this] at hv
                  omega
              · rw [if_neg hbS]
                have hbT : b ∉ T := fun h => hbS (Finset.mem_erase.mp (hTsub h)).2
                have hbV : b ∉ (S.erase a) \ T := fun h => hbS (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2
                rw [if_neg hbT] at hu; rw [if_neg hbV] at hv; omega
          · -- `a :: (u ++ [a] ++ v) = [] ++ [a] ++ u ++ [a] ++ v`
            have hnc_uv : NonCrossing (u ++ v) := by
              intro x y hxy hs
              -- Since `u` and `v` are disjoint, any `[x, y, x, y]` sublist of `u ++ v`
              -- must lie completely in `u` or completely in `v`!
              by_cases hxu : x ∈ u
              · have hxv : x ∉ v := hdisj x hxu
                by_cases hyu : y ∈ u
                · have hyv : y ∉ v := hdisj y hyu
                  -- Since `y ∉ v`, `[x, y, x, y] = [x, y, x] ++ [y]` must be a sublist of `u`!
                  exact hu_nc x y hxy (sublist_append_left_of_not_mem (t := [x, y, x]) (by simpa using hs) hyv)
                · -- `x ∉ v` and `y ∉ u`: `[y, x, y].Sublist (u ++ v)` forces `[y, x, y].Sublist v`
                  -- so `x ∈ v`, contradiction!
                  have h1 : (y :: [x, y]).Sublist (u ++ v) := (List.sublist_cons_self x [y, x, y]).trans hs
                  have h2 := sublist_append_right_of_not_mem h1 hyu
                  exact hxv (h2.subset (by simp))
              · -- `x ∉ u`: `(x :: [y, x, y]).Sublist (u ++ v)` forces `[x, y, x, y].Sublist v`!
                exact hv_nc x y hxy (sublist_append_right_of_not_mem hs hxu)
            have := nonCrossing_insert_pair (w₁ := []) (w₂ := u) (w₃ := v) (a := a)
              (by simp) hau hav (by simpa using hnc_uv) (fun b hb => ⟨by simp, hdisj b hb⟩)
            simpa [List.append_assoc] using this
      -- Now compute cardinality via disjointness and injectivity!
      have hcard_piece : ∀ a ∈ S, ∀ T ∈ (S.erase a).powerset,
          (piece a T).card = (ncWords T).card * (ncWords ((S.erase a) \ T)).card := by
        intro a _ T hT
        rw [Finset.mem_powerset] at hT
        have haT : a ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
        rw [Finset.card_image_of_injOn, Finset.card_product]
        rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_product, mem_ncWords] at h1 h2
        simp only [List.cons.injEq] at heq
        have ha1 : a ∉ u₁ := by
          have := h1.1.1 a; rw [if_neg haT] at this; exact List.count_eq_zero.mp this
        have ha2 : a ∉ u₂ := by
          have := h2.1.1 a; rw [if_neg haT] at this; exact List.count_eq_zero.mp this
        have heq' : u₁ ++ a :: v₁ = u₂ ++ a :: v₂ := by simpa [List.append_assoc] using heq
        obtain ⟨hu, hv⟩ := split_first_unique heq' ha1 ha2
        exact Prod.ext hu hv
      have hdisj_T : ∀ a ∈ S, ((S.erase a).powerset : Set (Finset α)).PairwiseDisjoint (piece a) := by
        intro a _ T₁ hT₁ T₂ hT₂ hne
        rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
        change Disjoint (piece a T₁) (piece a T₂)
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [piece, Finset.mem_image, Finset.mem_product, Prod.exists, mem_ncWords] at hw1 hw2
        obtain ⟨u₁, v₁, ⟨⟨hu1, _⟩, _⟩, rfl⟩ := hw1
        obtain ⟨u₂, v₂, ⟨⟨hu2, _⟩, _⟩, heq⟩ := hw2
        simp only [List.cons.injEq] at heq
        have ha1 : a ∉ u₁ := by
          have haT1 : a ∉ T₁ := fun h => (Finset.mem_erase.mp (hT₁ h)).1 rfl
          have := hu1 a; rw [if_neg haT1] at this; exact List.count_eq_zero.mp this
        have ha2 : a ∉ u₂ := by
          have haT2 : a ∉ T₂ := fun h => (Finset.mem_erase.mp (hT₂ h)).1 rfl
          have := hu2 a; rw [if_neg haT2] at this; exact List.count_eq_zero.mp this
        obtain ⟨hu_eq, _⟩ := split_first_unique (by simpa [List.append_assoc] using heq) ha2 ha1
        apply hne
        ext b
        have h1 := hu1 b; have h2 := hu2 b; rw [hu_eq] at h2
        by_cases hb1 : b ∈ T₁ <;> by_cases hb2 : b ∈ T₂ <;> simp_all
      have hdisj_a : (S : Set α).PairwiseDisjoint
          (fun a => (S.erase a).powerset.biUnion fun T => piece a T) := by
        intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_biUnion, piece, Finset.mem_image] at hw1 hw2
        obtain ⟨_, _, _, _, rfl⟩ := hw1
        obtain ⟨_, _, _, _, heq⟩ := hw2
        simp only [List.cons.injEq] at heq
        exact hne heq.1.symm
      rw [hdecomp, Finset.card_biUnion hdisj_a]
      have hinner : ∀ a ∈ S,
          ((S.erase a).powerset.biUnion fun T => piece a T).card = m.factorial * catalan (m + 1) := by
        intro a haS
        rw [Finset.card_biUnion (hdisj_T a haS)]
        have hEr_card : (S.erase a).card = m := by rw [Finset.card_erase_of_mem haS, hScard]; omega
        have hstep1 : ∑ T ∈ (S.erase a).powerset, (piece a T).card =
            ∑ T ∈ (S.erase a).powerset,
              (T.card.factorial * catalan T.card) *
              ((m - T.card).factorial * catalan (m - T.card)) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [hcard_piece a haS T hT]
          have hTsub := Finset.mem_powerset.mp hT
          have hTle : T.card ≤ m := hEr_card ▸ Finset.card_le_card hTsub
          have hdiff : ((S.erase a) \ T).card = m - T.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hEr_card]
          rw [ih T.card (by omega) T rfl, ih (m - T.card) (by omega) ((S.erase a) \ T) hdiff]
        rw [hstep1]
        -- Group the sum over `T ∈ (S.erase a).powerset` by `k = T.card ∈ range (m + 1)`!
        have hpow : (S.erase a).powerset =
            (Finset.range (m + 1)).biUnion (fun k => (S.erase a).powersetCard k) := by
          ext T
          simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_powersetCard]
          constructor
          · intro hsub
            exact ⟨T.card, by have := Finset.card_le_card hsub; omega, hsub, rfl⟩
          · rintro ⟨_, _, hsub, _⟩; exact hsub
        rw [hpow, Finset.sum_biUnion]
        · have hstep2 : ∑ k ∈ Finset.range (m + 1),
              ∑ T ∈ (S.erase a).powersetCard k,
                (T.card.factorial * catalan T.card) *
                ((m - T.card).factorial * catalan (m - T.card)) =
              ∑ k ∈ Finset.range (m + 1),
                m.factorial * (catalan k * catalan (m - k)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkle : k ≤ m := by rw [Finset.mem_range] at hk; omega
            calc ∑ T ∈ (S.erase a).powersetCard k,
                    (T.card.factorial * catalan T.card) *
                    ((m - T.card).factorial * catalan (m - T.card))
                = ∑ _T ∈ (S.erase a).powersetCard k,
                    (k.factorial * catalan k) * ((m - k).factorial * catalan (m - k)) := by
                  refine Finset.sum_congr rfl fun T hT => ?_
                  rw [(Finset.mem_powersetCard.mp hT).2]
              _ = m.choose k * ((k.factorial * catalan k) * ((m - k).factorial * catalan (m - k))) := by
                  rw [Finset.sum_const, Finset.card_powersetCard, hEr_card, smul_eq_mul]
              _ = (m.choose k * k.factorial * (m - k).factorial) * (catalan k * catalan (m - k)) := by ring
              _ = m.factorial * (catalan k * catalan (m - k)) := by
                  rw [Nat.choose_mul_factorial_mul_factorial hkle]
          rw [hstep2, ← Finset.mul_sum, catalan_succ,
            Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (m - i))]
        · intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro T h1 h2
          exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      calc ∑ a ∈ S, ((S.erase a).powerset.biUnion fun T => piece a T).card
          = ∑ _a ∈ S, (m.factorial * catalan (m + 1)) := Finset.sum_congr rfl hinner
        _ = (m + 1) * (m.factorial * catalan (m + 1)) := by
            rw [Finset.sum_const, hScard, smul_eq_mul]
        _ = (m + 1).factorial * catalan (m + 1) := by
            rw [Nat.factorial_succ]; ring

/-- The star graph `K_{1, e}` on `Fin (e + 1)` with center `0` and leaves `1, ..., e`. -/
def starGraph (e : ℕ) : SimpleGraph (Fin (e + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

lemma starGraph_isTree (e : ℕ) : (starGraph e).IsTree := by
  constructor
  · refine ⟨fun u v => ?_⟩
    by_cases hu : u = 0
    · by_cases hv : v = 0
      · subst hu hv; exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨hu, hv⟩)
    · by_cases hv : v = 0
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨hv, hu⟩)
      · exact (SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hu⟩)).trans
          (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hv⟩))
  · intro v c hc
    have hlen := hc.three_le_length
    have hnodup := hc.support_nodup
    have hadj01 : (starGraph e).Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
    have hadj12 : (starGraph e).Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
    have hadj23 : (starGraph e).Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
    have hne_get : ∀ i j, 1 ≤ i → i < j → j ≤ c.length → c.getVert i ≠ c.getVert j := by
      intro i j hi hij hj heq
      have hlen_tail : c.support.tail.length = c.length := by simp
      have hi' : i - 1 < c.support.tail.length := by omega
      have hj' : j - 1 < c.support.tail.length := by omega
      have hget : ∀ k (hk1 : 1 ≤ k) (hk2 : k ≤ c.length),
          c.support.tail[k - 1]'(by omega) = c.getVert k := by
        intro k hk1 hk2
        have h1 : c.support[k]'(by simp; omega) = c.getVert k :=
          (SimpleGraph.Walk.getVert_eq_support_getElem c hk2).symm
        rw [← h1, List.getElem_tail]
        congr 1; omega
      have h := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i - 1, hi'⟩) (a₂ := ⟨j - 1, hj'⟩)
        (by dsimp only; rw [hget i hi (by omega), hget j (by omega) hj, heq])
      simp at h; omega
    by_cases h0 : c.getVert 0 = 0
    · have h1 : c.getVert 1 ≠ 0 := by rcases hadj01 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
      have h2 : c.getVert 2 = 0 := by rcases hadj12 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
      have hend : c.getVert c.length = 0 := by
        rw [SimpleGraph.Walk.getVert_length, ← SimpleGraph.Walk.getVert_zero c, h0]
      exact hne_get 2 c.length (by omega) (by omega) le_rfl (h2.trans hend.symm)
    · have h1 : c.getVert 1 = 0 := by rcases hadj01 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
      have h2 : c.getVert 2 ≠ 0 := by rcases hadj12 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
      have h3 : c.getVert 3 = 0 := by rcases hadj23 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
      exact hne_get 1 3 (by omega) (by omega) (by omega) (h1.trans h3.symm)

lemma card_edgeFin_starGraph (e : ℕ) : (edgeFin (starGraph e)).card = e := by
  have htree := starGraph_isTree e
  have h1 := htree.card_edgeFinset
  rw [← edgeFin_eq_edgeFinset] at h1
  simp at h1
  omega

/-- The genus-zero transposition word count `c_{2e}(K_{1,e})`. -/
noncomputable def c_star (e : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin (2 * e) → Sym2 (Fin (e + 1)) =>
    (∀ i, w i ∈ edgeFin (starGraph e)) ∧
    (∀ a ∈ edgeFin (starGraph e), ∃ i, w i = a) ∧
    wordProd (List.ofFn w) = 1).card

/-- **Conjecture 1(i) (`arXiv:2610.14373v1`) — Exact formula for stars:**
`c_{2e}(K_{1,e}) = e! * catalan e`. -/
theorem conjecture1_stars (e : ℕ) :
    c_star e = e.factorial * catalan e := by
  have hcardE : (edgeFin (starGraph e)).card = e := card_edgeFin_starGraph e
  rw [← card_ncWords e (edgeFin (starGraph e)) hcardE]
  unfold c_star
  refine Finset.card_bij (fun w _ => List.ofFn w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hsub, hsurj, hprod⟩ := hw
    have hiff := acyclic_wordProd_eq_one_iff (starGraph_isTree e).isAcyclic
      (w := List.ofFn w) (by simp [hcardE])
      (fun a ha => by rw [List.mem_ofFn] at ha; rcases ha with ⟨i, rfl⟩; exact hsub i)
      (fun a ha => by rw [List.mem_ofFn]; exact hsurj a ha)
    obtain ⟨hdo, hnc⟩ := hiff.mp hprod
    rw [mem_ncWords]
    refine ⟨hdo, ?_⟩
    -- Every edge of `starGraph e` contains the center `0`, so `incidentSubword 0 (List.ofFn w) = List.ofFn w`!
    have hinc0 : incidentSubword (0 : Fin (e + 1)) (List.ofFn w) = List.ofFn w := by
      unfold incidentSubword
      rw [List.filter_eq_self]
      intro a ha
      rw [List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      have hadj := mem_edgeFin.mp (hsub i)
      generalize hw_i : w i = edge at hadj ⊢
      induction edge using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, starGraph] at hadj
        simp only [decide_eq_true_eq, Sym2.mem_iff]
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    rw [← hinc0]
    exact hnc 0
  · intro w₁ _ w₂ _ heq
    exact List.ofFn_injective heq
  · intro l hl
    rw [mem_ncWords] at hl
    obtain ⟨hdo, hnc⟩ := hl
    have hsub_l : ∀ a ∈ l, a ∈ edgeFin (starGraph e) := by
      intro a ha
      by_contra hnot
      have h0 := hdo a; rw [if_neg hnot] at h0
      exact (List.count_eq_zero.mp h0) ha
    have hlen_l : l.length = 2 * e := by
      rw [← sum_count_eq_length hsub_l]
      calc ∑ a ∈ edgeFin (starGraph e), l.count a
          = ∑ _a ∈ edgeFin (starGraph e), 2 :=
            Finset.sum_congr rfl fun a ha => by rw [hdo a, if_pos ha]
        _ = 2 * e := by rw [Finset.sum_const, hcardE, smul_eq_mul, mul_comm]
    let w : Fin (2 * e) → Sym2 (Fin (e + 1)) := fun i => l[i.1]'(by omega)
    have hof : List.ofFn w = l := by
      apply List.ext_getElem (by simp [hlen_l])
      intro i hi1 hi2
      simp [w]
    refine ⟨w, ?_, hof⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i => hsub_l _ (List.getElem_mem _), fun a ha => ?_, ?_⟩
    · have ha_mem : a ∈ l := by
        rw [← List.count_pos_iff, hdo a, if_pos ha]; omega
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha_mem
      exact ⟨⟨i, by omega⟩, rfl⟩
    · rw [hof]
      exact wordProd_eq_one_of_nonCrossing (edgeFin (starGraph e)).card (edgeFin (starGraph e)) l
        rfl hdo (fun x => hnc.filter _)

/-- Equivalent factorial form of Conjecture 1(i): `c_{2e}(K_{1,e}) * (e + 1)! = (2e)!`. -/
theorem conjecture1_stars_factorial (e : ℕ) :
    c_star e * (e + 1).factorial = (2 * e).factorial := by
  rw [conjecture1_stars]
  have h1 : (e + 1) * catalan e = (2 * e).choose e := by
    simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom e
  have h2 := Nat.choose_mul_factorial_mul_factorial (show e ≤ 2 * e by omega)
  have hsub : 2 * e - e = e := by omega
  rw [hsub] at h2
  calc e.factorial * catalan e * (e + 1).factorial
      = e.factorial * catalan e * ((e + 1) * e.factorial) := by rw [Nat.factorial_succ]
    _ = ((e + 1) * catalan e) * e.factorial * e.factorial := by ring
    _ = (2 * e).choose e * e.factorial * e.factorial := by rw [h1]
    _ = (2 * e).factorial := h2

end StarsConjecture1i

end Math22.P04
