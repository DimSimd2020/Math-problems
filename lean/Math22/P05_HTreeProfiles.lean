import Math22.P05_HTreeDiagonal

/-! # Algebraic H-tree path-count and paired-branch profile identities (§3.4).

The path formula below is the algebraic part of Lemma A. Its identification
with graph-copy counts is a separate combinatorial obligation.
-/ 
namespace Math22.P05.HTreePairings

def ramp (x : ℤ) : ℤ := max x 0

def spike (x : ℤ) : ℤ := if x = 0 then 1 else 0

theorem ramp_secondDiff (x : ℤ) :
    ramp (x + 1) - 2 * ramp x + ramp (x - 1) = spike x := by
  unfold ramp spike
  by_cases h : x = 0
  · subst x; decide
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with h | h
    · rw [max_eq_right (by omega), max_eq_right (by omega), max_eq_right (by omega)]
      norm_num
    · rw [max_eq_left (by omega), max_eq_left (by omega), max_eq_left (by omega)]
      ring

/-- Number of paths traversing two positive arms, expressed by inclusion-exclusion. -/
def twoArmProfile (a b k : ℤ) : ℤ :=
  ramp (k - 1) - ramp (k - 1 - a) - ramp (k - 1 - b) + ramp (k - 1 - a - b)

def armProfile (a k : ℤ) : ℤ := ramp (a + 1 - k)

def hPathProfile (a b s c d k : ℤ) : ℤ :=
  armProfile a k + armProfile b k + armProfile s k +
    armProfile c k + armProfile d k +
  twoArmProfile a b k + twoArmProfile a s k + twoArmProfile b s k +
  twoArmProfile c d k + twoArmProfile c s k + twoArmProfile d s k +
  twoArmProfile a c (k - s) + twoArmProfile a d (k - s) +
  twoArmProfile b c (k - s) + twoArmProfile b d (k - s)

def secondDiff (f : ℤ → ℤ) (k : ℤ) : ℤ :=
  f (k + 1) - 2 * f k + f (k - 1)

theorem secondDiff_armProfile (a k : ℤ) :
    secondDiff (armProfile a) k = spike (a + 1 - k) := by
  unfold secondDiff armProfile
  have h := ramp_secondDiff (a + 1 - k)
  rw [show a + 1 - (k + 1) = a + 1 - k - 1 by ring,
      show a + 1 - (k - 1) = a + 1 - k + 1 by ring]
  linarith

theorem secondDiff_twoArmProfile (a b k : ℤ) :
    secondDiff (twoArmProfile a b) k =
      spike (k - 1) - spike (k - 1 - a) - spike (k - 1 - b) +
        spike (k - 1 - a - b) := by
  unfold secondDiff twoArmProfile
  have h0 := ramp_secondDiff (k - 1)
  have h1 := ramp_secondDiff (k - 1 - a)
  have h2 := ramp_secondDiff (k - 1 - b)
  have h3 := ramp_secondDiff (k - 1 - a - b)
  simp only [show k + 1 - 1 = k - 1 + 1 by ring]
  rw [show k - 1 + 1 - a = k - 1 - a + 1 by ring,
    show k - 1 + 1 - b = k - 1 - b + 1 by ring,
    show k - 1 - a + 1 - b = k - 1 - a - b + 1 by ring,
    show k - 1 - 1 - a = k - 1 - a - 1 by ring,
    show k - 1 - 1 - b = k - 1 - b - 1 by ring,
    show k - 1 - a - 1 - b = k - 1 - a - b - 1 by ring]
  linarith

theorem spike_neg (x : ℤ) : spike (-x) = spike x := by
  unfold spike
  simp

private theorem secondDiff_add (f g : ℤ → ℤ) (k : ℤ) :
    secondDiff (fun x => f x + g x) k = secondDiff f k + secondDiff g k := by
  unfold secondDiff
  ring

private theorem secondDiff_shift (f : ℤ → ℤ) (s k : ℤ) :
    secondDiff (fun x => f (x - s)) k = secondDiff f (k - s) := by
  unfold secondDiff
  dsimp only
  rw [show k + 1 - s = k - s + 1 by ring,
    show k - 1 - s = k - s - 1 by ring]

private theorem arm_spike (a k : ℤ) : spike (a + 1 - k) = spike (k - 1 - a) := by
  rw [show a + 1 - k = -(k - 1 - a) by ring, spike_neg]

/-- Lemma A: exact second difference of the algebraic H-tree path profile. -/
theorem hPathProfile_secondDiff (a b s c d k : ℤ) (hk : 2 ≤ k) :
    secondDiff (hPathProfile a b s c d) k =
      -spike (k - 1 - a) - spike (k - 1 - b) -
      spike (k - 1 - c) - spike (k - 1 - d) +
      spike (k - 1 - s) + spike (k - 1 - a - b) + spike (k - 1 - c - d) -
      spike (k - 1 - a - s) - spike (k - 1 - b - s) -
      spike (k - 1 - c - s) - spike (k - 1 - d - s) +
      spike (k - 1 - a - s - c) + spike (k - 1 - a - s - d) +
      spike (k - 1 - b - s - c) + spike (k - 1 - b - s - d) := by
  unfold hPathProfile
  simp only [secondDiff_add, secondDiff_shift, secondDiff_armProfile, secondDiff_twoArmProfile, arm_spike]
  have hzero : spike (k - 1) = 0 := by
    unfold spike
    rw [if_neg (by omega)]
  rw [hzero]
  simp only [show k - s - 1 = k - 1 - s by ring,
    show k - 1 - s - a = k - 1 - a - s by ring,
    show k - 1 - s - b = k - 1 - b - s by ring,
    show k - 1 - s - c = k - 1 - c - s by ring,
    show k - 1 - s - d = k - 1 - d - s by ring]
  ring

end Math22.P05.HTreePairings
