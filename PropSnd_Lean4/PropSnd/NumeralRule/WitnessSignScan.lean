import PropSnd.NumeralRule.WitnessVectorDeduction
import PropSnd.NumeralRule.PositiveHistoryEta

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open private tableBound_eval from PropSnd.NumeralRule.PositiveHistoryEta
open private two from PropSnd.NumeralRule.WitnessTable
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000

private noncomputable def bitAt (z i : V) : V :=
  (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫

private theorem bitAt_eq (z i : V) : bitAt z i = (z / Exp.exp i) % 2 := by
  simp [bitAt,signBit,tableBound_eval,two,Program.constant,one_add_one_eq_two]
private theorem bitAt_one (z i : V) : bitAt z i = 1 ↔ i∈z := by
  rw [bitAt_eq,mem_iff_bit,Bit,LenBit.iff_rem]
private theorem bitAt_zero (z i : V) : bitAt z i = 0 ↔ i∉z := by
  rw [bitAt_eq,mem_iff_bit,Bit,not_lenbit_iff_rem]
private theorem bitAt_congr {z z' i : V} (h : i∈z ↔ i∈z') : bitAt z i = bitAt z' i := by
  by_cases H : i∈z
  · rw [(bitAt_one _ _).mpr H,(bitAt_one _ _).mpr (h.mp H)]
  · rw [(bitAt_zero _ _).mpr H,(bitAt_zero _ _).mpr (fun h' => H (h.mpr h'))]

/-- Changing a bit beyond the scanned segment changes no prior decision,
witness-instance row, or consumed witness count. -/
theorem scanSteps_bits_congr (k z z' w : V) :
    ∀ n, (∀ i < n, i∈z ↔ i∈z') →
      scanSteps k ⟪z,w⟫ n = scanSteps k ⟪z',w⟫ n := by
  classical
  apply paInd
  · unfold scanSteps
    arith_def
  · simp
  · intro n ih hn
    have hs := ih (fun i hi => hn i (hi.trans (lt_add_one _)))
    have hb := bitAt_congr (hn n (lt_add_one n))
    rw [scanSteps_recurrence,scanSteps_recurrence]
    simp only [pi₁_pair,pi₂_pair,hs]
    change (if Sent n then if bitAt z n = 1 then _ else _ else _) =
      (if Sent n then if bitAt z' n = 1 then _ else _ else _)
    rw [hb]

private theorem pos_signed_step (k z w n : V) (h : Sent n) (hbit : n∈z) :
    π₁ (scanSteps k ⟪z,w⟫ (n+1)) = concat (π₁ (scanSteps k ⟪z,w⟫ n)) n := by
  rw [scanSteps_recurrence]
  have hb := (bitAt_one _ _).mpr hbit
  unfold bitAt at hb
  simp [h,hb]
  split <;> simp

private theorem neg_signed_step (k z w n : V) (h : Sent n) (hbit : n∉z) :
    π₁ (scanSteps k ⟪z,w⟫ (n+1)) = concat (π₁ (scanSteps k ⟪z,w⟫ n)) (Code.neg n) := by
  rw [scanSteps_recurrence]
  have hb := (bitAt_zero _ _).mpr hbit
  unfold bitAt at hb
  simp [h,hb]

/-- PA induction on the *arithmetic* predicate C builds a code for
all sign decisions up to an arbitrary internal length. This theorem
does not choose any existential witnesses. -/
theorem signScan (C : V → Prop) [Language.DefinablePred ℒₒᵣ C]
    (choice : ∀ k u, C k → Sent u → C (concat k u) ∨ C (concat k (Code.neg u)))
    (k w : V) (hk : C k) :
    ∀ n : V, ∃ z < Exp.exp n,
      (∀ i < n, ¬Sent i → i∉z) ∧ C (π₁ (scanSteps k ⟪z,w⟫ n)) := by
  apply paInd
  · unfold scanSteps
    arith_def
  · exact ⟨0,by simp,by simp,by simpa using hk⟩
  · intro n ih
    obtain ⟨z,hz,hcan,hC⟩ := ih
    have hno : n∉z := not_mem_of_lt_exp hz
    have hsmall : z < Exp.exp (n+1) := hz.trans (exp_monotone.mpr (lt_add_one n))
    by_cases hu : Sent n
    · rcases choice _ n hC hu with hpos | hneg
      · let z' : V := insert n z
        have hstep : z' = z + Exp.exp n := by simp [z',insert_eq,bitInsert,hno]
        have hz' : z' < Exp.exp (n+1) := by
          rw [hstep,exp_succ,two_mul]
          exact add_lt_add_right hz _
        have hcan' : ∀ i < n+1, ¬Sent i → i∉z' := by
          intro i hi hfalse
          unfold z'
          rw [mem_bitInsert_iff]
          rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
          · exact fun ho => ho.elim hi.ne (hcan _ hi hfalse)
          · exact (hfalse hu).elim
        have he := scanSteps_bits_congr k z' z w n (fun i hi => by
          simp [z',hi.ne])
        refine ⟨z',hz',hcan',?_⟩
        rw [pos_signed_step k z' w n hu (by simp [z']),he]
        exact hpos
      · refine ⟨z,hsmall,?_,?_⟩
        · intro i hi hn
          rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
          · exact hcan i hi hn
          · exact hno
        · rwa [neg_signed_step k z w n hu hno]
    · refine ⟨z,hsmall,?_,?_⟩
      · intro i hi hn
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
        · exact hcan i hi hn
        · exact hno
      · rw [scanSteps_recurrence,if_neg hu]
        exact hC

end PropSnd.NumeralRule.WitnessTable
