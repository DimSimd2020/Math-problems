import Math22.P05_ProfileSeparation
import Mathlib.Data.Multiset.Filter

/-! # Spider reconstruction: arithmetic and truncation
The multiplicity of each positive arm length can be recovered successively from
the centered second differences of the path profile. -/

namespace Math22.P05.Spider

open Classical BigOperators

/-- Twice the number of ordered-by-length, distinct-arm pairs of total length L.
The diagonal correction removes pairs consisting of the same arm. -/
def pairNumerator (a : ℕ → ℤ) (L : ℕ) : ℤ :=
  (∑ j ∈ Finset.Icc 1 (L - 1), a j * a (L - j)) -
    if 2 ∣ L then a (L / 2) else 0

/-- The diagonal correction at L=0 is irrelevant: all reconstruction orders are positive. -/
theorem pairNumerator_eq_of_prefix {a b : ℕ → ℤ} {L : ℕ}
    (hL : 0 < L) (h : ∀ j < L, a j = b j) :
    pairNumerator a L = pairNumerator b L := by
  unfold pairNumerator
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [h j (by omega), h (L-j) (by omega)]
  · split_ifs with he
    · exact h (L / 2) (by omega)
    · rfl

/-- Twice the centered second difference of the spider path-count formula at k=L+1. -/
def secondProfile (d : ℕ) (a : ℕ → ℤ) (L : ℕ) : ℤ :=
  -2 * ((d : ℤ) - 2) * a L + pairNumerator a L

/-- At the first differing arm length the twice-second-difference differs. -/
theorem secondProfile_ne_of_first_difference {a b : ℕ → ℤ} {L d : ℕ}
    (hd : 3 ≤ d) (hL : 0 < L) (hprev : ∀ j < L, a j = b j)
    (hne : a L ≠ b L) :
    secondProfile d a L ≠ secondProfile d b L := by
  intro he
  unfold secondProfile at he
  rw [pairNumerator_eq_of_prefix hL hprev] at he
  have hh : -2 * ((d : ℤ) - 2) * a L = -2 * ((d : ℤ) - 2) * b L :=
    add_right_cancel he
  have hnon : -2 * ((d : ℤ) - 2) ≠ 0 := by omega
  exact hne (mul_left_cancel₀ hnon hh)

/-- The positive arm multiplicities are uniquely determined by the second profile,
with the zero-length multiplicity fixed to zero. -/
theorem multiplicity_eq_of_secondProfile_eq {a b : ℕ → ℤ} {d : ℕ}
    (hd : 3 ≤ d) (hzero : a 0 = b 0)
    (he : ∀ L > 0, secondProfile d a L = secondProfile d b L) : a = b := by
  funext L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases hz : L = 0
    · simpa [hz] using hzero
    · by_contra hn
      exact secondProfile_ne_of_first_difference hd (by omega) ih hn (he L (by omega))

def armMultiplicity (a : Multiset ℕ) (L : ℕ) : ℤ := a.count L

/-- Recovery of the unordered arm-length multiset from its arithmetic second profile. -/
theorem arms_eq_of_secondProfile_eq {a b : Multiset ℕ}
    (hd : 3 ≤ a.card) (ha : 0 ∉ a) (hb : 0 ∉ b)
    (he : ∀ L > 0, secondProfile a.card (armMultiplicity a) L =
      secondProfile a.card (armMultiplicity b) L) : a = b := by
  have hzero : armMultiplicity a 0 = armMultiplicity b 0 := by
    simp [armMultiplicity, Multiset.count_eq_zero_of_notMem ha,
      Multiset.count_eq_zero_of_notMem hb]
  have h := multiplicity_eq_of_secondProfile_eq hd hzero he
  apply Multiset.ext.mpr
  intro n
  have hh := congrFun h n
  unfold armMultiplicity at hh
  exact_mod_cast hh

/-- The truncated arm-length multiset: all long arms are shortened to L. -/
def truncate (L : ℕ) (a : Multiset ℕ) : Multiset ℕ := a.map (min L)

theorem truncate_count_lt {a : Multiset ℕ} {L j : ℕ} (hj : j < L) :
    (truncate L a).count j = a.count j := by
  unfold truncate
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    have hiff : min L x = j ↔ x = j := by omega
    by_cases hx : x = j
    · simp [hx, min_eq_right hj.le, ih]
    · have hnx : min L x ≠ j := fun h => hx (hiff.mp h)
      simp [Ne.symm hx, Ne.symm hnx, ih]

theorem truncate_count_gt {a : Multiset ℕ} {L j : ℕ} (hj : L < j) :
    (truncate L a).count j = 0 := by
  apply Multiset.count_eq_zero_of_notMem
  intro h
  obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp h
  omega

/-- Equal arm count and equal multiplicities below L imply identical truncated spiders. -/
theorem truncate_eq_of_prefix {a b : Multiset ℕ} {L : ℕ}
    (hc : a.card = b.card) (h : ∀ j < L, a.count j = b.count j) :
    truncate L a = truncate L b := by
  classical
  have hn : ∀ j ≠ L, (truncate L a).count j = (truncate L b).count j := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [truncate_count_lt hlt, truncate_count_lt hlt, h j hlt]
    · rw [truncate_count_gt hgt, truncate_count_gt hgt]
  have hf : (truncate L a).filter (· ≠ L) = (truncate L b).filter (· ≠ L) := by
    apply Multiset.ext.mpr
    intro j
    by_cases hj : j = L
    · simp [hj, Multiset.count_filter]
    · simp [Multiset.count_filter, hj, hn j hj]
  have hcard : (truncate L a).card = (truncate L b).card := by simpa [truncate] using hc
  have ha := Multiset.card_eq_countP_add_countP (p := (· = L)) (truncate L a)
  have hb := Multiset.card_eq_countP_add_countP (p := (· = L)) (truncate L b)
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter] at ha hb
  have heqa : ((truncate L a).filter (· = L)).card = (truncate L a).count L := by
    simpa only [eq_comm] using (Multiset.count_eq_card_filter_eq (truncate L a) L).symm
  have heqb : ((truncate L b).filter (· = L)).card = (truncate L b).count L := by
    simpa only [eq_comm] using (Multiset.count_eq_card_filter_eq (truncate L b) L).symm
  rw [heqa, hf] at ha
  rw [heqb] at hb
  apply Multiset.ext.mpr
  intro j
  by_cases hj : j = L
  · subst j
    exact Nat.add_right_cancel (ha.symm.trans (hcard.trans hb))
  · exact hn j hj

/-- The arithmetic path profile determines the arms if it satisfies the exact
centered-difference identity. The graph-to-profile identity is a separate lemma. -/
theorem arms_eq_of_path_profile_eq {a b : Multiset ℕ} (hd : 3 ≤ a.card)
    (hc : a.card = b.card) (ha : 0 ∉ a) (hb : 0 ∉ b)
    (P Q : ℕ → ℤ)
    (hP : ∀ L > 0, 2 * (P (L+2) - 2*P (L+1) + P L) =
      secondProfile a.card (armMultiplicity a) L)
    (hQ : ∀ L > 0, 2 * (Q (L+2) - 2*Q (L+1) + Q L) =
      secondProfile b.card (armMultiplicity b) L)
    (hPQ : P = Q) : a = b := by
  apply arms_eq_of_secondProfile_eq hd ha hb
  intro L hL
  rw [← hP L hL, hc, ← hQ L hL, hPQ]

end Math22.P05.Spider
