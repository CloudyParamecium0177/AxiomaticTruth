import Std

namespace PropSnd.Shift

/-- The unsigned distance between the two row indices. -/
def gap (a i : Nat) : Nat := if a ≤ i then i - a else a - i

/-- A positive common multiple of all positive row distances below `b`. -/
def period : Nat → Nat
  | 0 => 1
  | b + 1 => (b + 1) * period b

theorem period_pos (b : Nat) : 0 < period b := by
  induction b with
  | zero => decide
  | succ b ih => exact Nat.mul_pos (Nat.succ_pos b) ih

theorem dvd_period {d b : Nat} (hd : 0 < d) (hb : d ≤ b) : d ∣ period b := by
  induction b with
  | zero => omega
  | succ b ih =>
    change d ∣ (b + 1) * period b
    by_cases h : d = b + 1
    · subst d
      exact Nat.dvd_mul_right (b + 1) (period b)
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) (b + 1)

theorem gap_pos {a i : Nat} (h : a ≠ i) : 0 < gap a i := by
  unfold gap
  split <;> omega

theorem gap_dvd_period {b a i : Nat} (ha : a < b) (hi : i < b) (hne : a ≠ i) :
    gap a i ∣ period b := by
  apply dvd_period (gap_pos hne)
  unfold gap
  split <;> omega

/-- The truth condition for the guard after instantiating its free variable. -/
def Guard (Z : Nat → Prop) (b K a i : Nat) : Prop :=
  ∀ s, s < b + K + 1 → (Z (s + a) ↔ Z (s + i))

universe u

/-- Compose actual maps along `b, b + d, ..., b + K`, where `d = gap a i`.
The choice of the next edge, its orientation, and the number of steps are
all computed from natural numbers. The divisibility hypothesis is used only
to identify the final vertex. -/
def iterateWindowOfDvd {A : Nat → Type u} {b K a i : Nat}
    (ha : a < b) (hi : i < b) (hne : a ≠ i) (hd : gap a i ∣ K)
    (both : ∀ s, s < b + K + 1 →
      (A (s + a) → A (s + i)) × (A (s + i) → A (s + a))) : A b → A (b + K) := by
  let d := gap a i
  have hdpos : 0 < d := gap_pos hne
  let step (n : Nat) (hbn : b ≤ n) (hn : n < b + K) : A n → A (n + d) :=
    if h : a ≤ i then by
      have hstart : n - a + a = n := by omega
      have hend : n - a + i = n + d := by
        simp only [d, gap, if_pos h]
        omega
      simpa only [hstart, hend] using (both (n - a) (by omega)).1
    else by
      have hstart : n - i + i = n := by omega
      have hend : n - i + a = n + d := by
        simp only [d, gap, if_neg h]
        omega
      simpa only [hstart, hend] using (both (n - i) (by omega)).2
  let walk : (j : Nat) → d * j ≤ K → A b → A (b + d * j) :=
    Nat.rec (motive := fun j => d * j ≤ K → A b → A (b + d * j))
      (by intro _ x; simpa using x)
      (fun j prev bound x => by
        have hbnd : d * j + d ≤ K := by simpa only [Nat.mul_succ] using bound
        have atPrev := prev (by omega) x
        have atNext := step (b + d * j) (by omega) (by omega) atPrev
        simpa only [Nat.mul_succ, Nat.add_assoc] using atNext)
  have finalVertex : d * (K / d) = K := Nat.mul_div_cancel' hd
  simpa only [finalVertex] using walk (K / d) (Nat.le_of_eq finalVertex)

def iterateWindow {A : Nat → Type u} {b a i : Nat}
    (ha : a < b) (hi : i < b) (hne : a ≠ i)
    (both : ∀ s, s < b + period b + 1 →
      (A (s + a) → A (s + i)) × (A (s + i) → A (s + a))) :
    A b → A (b + period b) :=
  iterateWindowOfDvd ha hi hne (gap_dvd_period ha hi hne) both

theorem guard_endpoints_of_dvd {Z : Nat → Prop} {b K a i : Nat}
    (ha : a < b) (hi : i < b) (hne : a ≠ i) (hd : gap a i ∣ K)
    (hg : Guard Z b K a i) : Z b ↔ Z (b + K) := by
  let f := iterateWindowOfDvd (A := fun n => PLift (Z b ↔ Z n)) ha hi hne hd
    (fun s hs => ⟨fun e => ⟨e.down.trans (hg s hs)⟩,
                  fun e => ⟨e.down.trans (hg s hs).symm⟩⟩)
  exact (f ⟨Iff.rfl⟩).down

theorem guard_endpoints {Z : Nat → Prop} {b a i : Nat}
    (ha : a < b) (hi : i < b) (hne : a ≠ i)
    (hg : Guard Z b (period b) a i) : Z b ↔ Z (b + period b) :=
  guard_endpoints_of_dvd ha hi hne (gap_dvd_period ha hi hne) hg

theorem guard_iff_eq {Z : Nat → Prop} {b a i : Nat}
    (ha : a < b) (hi : i < b) (htrue : Z b) (hfalse : ¬ Z (b + period b)) :
    Guard Z b (period b) a i ↔ a = i := by
  constructor
  · intro hg
    by_cases heq : a = i
    · exact heq
    · exact False.elim (hfalse ((guard_endpoints ha hi heq hg).mp htrue))
  · intro heq
    subst i
    intro _ _
    exact Iff.rfl

end PropSnd.Shift
