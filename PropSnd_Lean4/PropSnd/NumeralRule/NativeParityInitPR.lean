import PropSnd.NumeralRule.NativeRankReflectionPR
import PropSnd.NumeralRule.PositiveHistoryInitialLob

/-! Both signs use the *same* rank r=a+1 and D=PA+L_z. The additional
theory D+q_r is used for distribution; the two deduction outputs and
Löb are evaluated back in D. In particular, Löb is never instantiated
with the marked seed or the amended even seed as its base. -/
namespace PropSnd.NumeralRule.NativeRankSource
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Arithmetic.Object
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PositiveHistory WitnessVectorBase CountableWitness
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem initial {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0) (p z a : V) :
    InitialLob T p z a := by
  dsimp only [InitialLob]
  rw [Parity.q_exact,FreeGenerator.atCode_eq]
  exact lob ct (a+1) (vectorPrefixTheory p z)

/-- Common initialization argument. The ordinary guard is supplied by
the appropriate parity branch, never inferred merely from the truth of
a premise of the relevant theory. -/
theorem guard_consistent {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    (adj : Adjacent T) (p z a σ : V) (hσ : Sent σ)
    (guard : VBase (concat (vectorPrefixTheory p z)
        (Parity.q vectorNamedProvability (vectorPrefixTheory p z) (a+1)))
      (Code.imp (Parity.pre vectorNamedProvability (vectorPrefixTheory p z) (a+1)) σ))
    (prev : ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) a))
    (now : ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) (a+1))) :
    ¬ T (Internal.atCode vectorNamedProvability (a+1) (concat (vectorPrefixTheory p z) σ)
      (Code.neg (Code.eqn 0 0))) := by
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  let D := vectorPrefixTheory p z
  let b := vectorNamedProvability
  let q := Parity.q b D (a+1)
  let C := Parity.pre b D (a+1)
  let ω := Code.neg (Parity.q b D a)
  let B := concat D q
  let w : V := Code.neg (Code.eqn 0 0)
  let P := fun K u => T (Internal.atCode b (a+1) K u)
  have hC : Sent C := Parity.sent_pre b D (a+1)
  have hω : Sent ω := sentNeg _ (Parity.sent_q b D a)
  have hq : Sent q := Parity.sent_q _ _ _
  have hw : Sent w := sentNeg _ sentZeroEq
  have add : ∀ u, P D u → P B u := Internal.truth_atCode_transport_base cl θ b b D B (a+1)
    (fun u _ => vector_base_append_mono D q u)
  have tω : P D ω := adj D a ((cl.neg _ (Parity.sent_q b D a)).mpr prev)
  have tC : P D C := truth_rank_succ_postcompose cl D a ω C hω hC (vector_low_through D a) tω
  have tσ : P B σ := truth_rank_succ_postcompose cl B a C σ hC hσ guard (add _ tC)
  intro contradiction
  have h₁ : P D (Code.imp σ w) := deduct ct (a+1) D σ w hσ hw contradiction
  have h₂ : P B w := distribute ct (a+1) B σ w hσ hw tσ (add _ h₁)
  have h₃ : P D (Code.imp q w) := deduct ct (a+1) D q w hq hw h₂
  exact now (initial ct p z a h₃)

open private vectorPrefix_nth from PropSnd.NumeralRule.PositiveHistoryVectorParity

/-- For each standard n use a separate standard odd rank 2(n+1)+1.
No odd disjunct is asserted to be true in the source. -/
theorem odd_seed {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    (adj : Adjacent T) (p z : V) (hp : Nonstandard p) (pref : T (signedPrefix p z)) :
    ∀ n : ℕ, ¬ Level VBase n (markedSeed p z) (Code.neg (Code.eqn 0 0)) := by
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  let D := vectorPrefixTheory p z
  let w : V := Code.neg (Code.eqn 0 0)
  have hd : ∀ i < len D, Sent (nth D i) ∧ T (nth D i) := by
    intro i hi
    rw [vectorPrefix_nth p z i hi]
    exact ⟨signedPrefix_sent z p,pref⟩
  have noQuery (a : ℕ) : ¬ T (Parity.q vectorNamedProvability D (a : V)) := by
    rw [Parity.q_exact,FreeGenerator.atCode_eq]
    intro h
    have h' : Level VBase a D w :=
      (Internal.truth_atCode_standard cl vectorNamedProvability a D w).mp h
    exact (cl.neg _ sentZeroEq).mp (vector_named_level_sound ct hd a h') cl.atomTrue
  intro n h
  let a : ℕ := 2*(n+1)
  have odd : ((a:V)+1)%2=1 := by
    rw [show (a:V) = 2*((n:V)+1) by simp [a]]
    rw [add_comm,mod_add_mul' _ _ (zero_lt_two : (0:V)<2)]
    exact mod_eq_self_of_lt one_lt_two
  have bound : (a:V)+1≤p := by
    rw [← Nat.cast_succ]
    exact (hp (a+1)).le
  have reject := guard_consistent ct adj p z (a:V) (vectorSigma p z 1)
    (vectorSigma_sent p z 1) (vector_odd_guard D _ p odd bound)
    (noQuery a) (by rw [← Nat.cast_succ]; exact noQuery (a+1))
  have hnr : n ≤ a+1 := by dsimp [a]; omega
  have h' := (Internal.truth_atCode_standard cl vectorNamedProvability (a+1) (markedSeed p z) w).mpr
    (level_mono VBase hnr h)
  exact reject (by rw [← Nat.cast_succ]; exact h')

/-- The exact first failure and its predecessor are retained together.
The predecessor is *not* an independently chosen nonstandard rank. -/
structure FirstOdd (T : V → Prop) (p z r : V) : Prop where
  bound : r+1 ≤ p
  odd : (r+1)%2 = 1
  even : r%2 = 0
  large : Nonstandard r
  hit : T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) (r+1))
  first : ∀ j < r+1, ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) j)
  consistent : ¬T (Internal.atCode vectorNamedProvability r (vectorInitialTheory p z)
    (Code.neg (Code.eqn 0 0)))

theorem firstOdd_unique {T : V → Prop} {p z r s : V}
    (h : FirstOdd T p z r) (k : FirstOdd T p z s) : r = s := by
  apply le_antisymm
  · exact le_of_not_gt (fun hs => h.first _ ((add_lt_add_iff_right (1:V)).mpr hs) k.hit)
  · exact le_of_not_gt (fun hr => k.first _ ((add_lt_add_iff_right (1:V)).mpr hr) h.hit)

theorem even_seed {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    (adj : Adjacent T) (p z : V) (pref : T (signedPrefix p z))
    (active : T (vectorSigma p z 1)) : ∃ r, FirstOdd T p z r := by
  obtain ⟨h,hcap,odd,big,hit,minimal⟩ := vectorSigmaOne_first_nonstandard_CT0 ct p z pref active
  let r : V := 2*(h/2)
  have hh : r+1 = h := by
    have ee := div_add_mod h (2:V)
    rw [odd] at ee
    exact ee
  have rb : Nonstandard r := by
    intro n
    apply (add_lt_add_iff_right (1:V)).mp
    rw [hh,←Nat.cast_succ]
    exact big (n+1)
  have even : r%2 = 0 := mod_eq_zero_iff_dvd.mpr ⟨h/2,rfl⟩
  have hr : r < h := by rw [←hh]; exact lt_add_one _
  obtain ⟨a,ae⟩ := (zero_or_succ r).resolve_left (ne_of_gt (by simpa only [Nat.cast_zero] using rb 0))
  have acap : a+1 ≤ p := ae ▸ hr.le.trans hcap
  have aeven : (a+1)%2=0 := ae ▸ even
  have aeLt : a+1<h := ae ▸ hr
  refine ⟨r,by rwa [hh],by rwa [hh],even,rb,by rwa [hh],by rwa [hh],?_⟩
  rw [ae]
  exact guard_consistent ct adj p z a (vectorSigma p z 0) (vectorSigma_sent p z 0)
    (vector_even_guard (vectorPrefixTheory p z) _ p aeven acap)
    (minimal _ ((lt_add_one a).trans aeLt)) (minimal _ aeLt)

end
end PropSnd.NumeralRule.NativeRankSource
