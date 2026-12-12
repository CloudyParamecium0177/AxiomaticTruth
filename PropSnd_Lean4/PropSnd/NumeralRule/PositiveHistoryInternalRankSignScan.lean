import PropSnd.NumeralRule.PositiveHistoryRankDeduction
import PropSnd.NumeralRule.PositiveHistoryRankAnd
import PropSnd.NumeralRule.PositiveHistoryInitGuard
import PropSnd.NumeralRule.WitnessVectorSignChoice
import PropSnd.NumeralRule.PositiveHistoryLocalInduction

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.WitnessTable
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1750000
set_option maxRecDepth 4000

theorem truth_rank_postcompose {T : V → Prop} (cl : Clauses T)
    (k n p q : V) (hp : Sent p) (hq : Sent q) (hc : VBase k (Code.imp p q)) :
    T (Internal.atCode vectorNamedProvability n k p) →
    T (Internal.atCode vectorNamedProvability n k q) := by
  rcases zero_or_succ n with rfl | ⟨i,rfl⟩
  · intro H
    have t := (Internal.truth_atCode_standard cl vectorNamedProvability 0 k p).mp
      (by simpa only [Nat.cast_zero] using H)
    have r := (Internal.truth_atCode_standard cl vectorNamedProvability 0 k q).mpr
      ⟨hq,vector_base_mp hc t.2⟩
    simpa only [Nat.cast_zero] using r
  · exact truth_rank_succ_postcompose cl k i p q hp hq hc

theorem rankChoice {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (r k u w : V) (hu : Sent u) (hw : Sent w)
    (H : ¬T (Internal.atCode vectorNamedProvability r k w)) :
    ¬T (Internal.atCode vectorNamedProvability r (concat k u) w) ∨
    ¬T (Internal.atCode vectorNamedProvability r (concat k (Code.neg u)) w) := by
  by_cases h : T (Internal.atCode vectorNamedProvability r (concat k u) w)
  · right
    intro hc
    have hp := truth_rank_deduction_forward cl θ r k u w hu hw h
    have hq := truth_rank_deduction_forward cl θ r k (Code.neg u) w (sentNeg _ hu) hw hc
    have sp := sentImp _ _ hu hw
    have sq := sentImp _ _ (sentNeg _ hu) hw
    have both := truth_rank_and cl θ r k (imp u w) (imp (Code.neg u) w) sp sq hp hq
    exact H (truth_rank_postcompose cl k r _ _ (sentAnd _ _ sp sq) hw
      (vector_base_branch k u w) both)
  · exact Or.inl h

open private pos_signed_step neg_signed_step bitAt bitAt_zero from PropSnd.NumeralRule.WitnessSignScan

private def CodeScanAt (C : V → Prop) (k w n : V) : Prop :=
  ∃ z < Exp.exp n, (∀ i<n, ¬Sent i → i∉z) ∧ C (π₁ (scanSteps k ⟪z,w⟫ n))

private theorem codeScan_succ (C : V → Prop)
    (choice : ∀ k u, C k → Sent u → C (concat k u) ∨ C (concat k (Code.neg u)))
    (k w n : V) (ih : CodeScanAt C k w n) : CodeScanAt C k w (n+1) := by
  classical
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

open private initialState from PropSnd.NumeralRule.WitnessTable
private def signedKProg : Program := .fst (.recN initialState advance)

private theorem signedKProg_eval (n k z w : V) :
    signedKProg.eval ⟪n,⟪k,⟪z,w⟫⟫⟫ = π₁ (scanSteps k ⟪z,w⟫ n) := by
  simp [signedKProg,scanSteps]

private def scanCanonical : Semisentence ℒₒᵣ 2 :=
  “n z. ∃ a, !pairDef a n z ∧ !(canonicalP (.fst .arg) (.snd .arg)).graph 1 a”

private theorem scanCanonical_read (n z : V) :
    Semiformula.Evalbm V ![n,z] scanCanonical ↔ CanonicalSignTable n z := by
  simp [scanCanonical,(Program.impl (V:=V) (canonicalP (.fst .arg) (.snd .arg))).spec.iff]
  change (1 = (canonicalP (.fst .arg) (.snd .arg)).eval ⟪n,z⟫) ↔ _
  rw [eq_comm,canonicalP_read]
  simp

private def scanStateK : Semisentence ℒₒᵣ 5 :=
  “n k z w j. ∃ a b c, !pairDef a z w ∧ !pairDef b k a ∧ !pairDef c n b ∧ !signedKProg.graph j c”

private theorem scanStateK_read (n k z w j : V) :
    Semiformula.Evalbm V ![n,k,z,w,j] scanStateK ↔ j = π₁ (scanSteps k ⟪z,w⟫ n) := by
  simp [scanStateK,(Program.impl (V:=V) signedKProg).spec.iff,signedKProg_eval]

open private eval_lift from PropSnd.Arithmetic.Theory
open private dedRankQuery dedRankQuery_read from PropSnd.NumeralRule.PositiveHistoryRankDeduction

set_option allowUnsafeReducibility true
attribute [local irreducible] scanStateK scanCanonical dedRankQuery vectorNamedProvability

private noncomputable def scanRankCondition : Semisentence L 5 :=
  “n k w r out. ∃ z j, !(lift scanCanonical) n z ∧ !(lift scanStateK) n k z w j ∧
    ¬!(dedRankQuery vectorNamedProvability) r j out”

private theorem scanRankCondition_read (P : V → Prop) (n k w r out : V) :
    Semiformula.Eval (expanded P) ![n,k,w,r,out] Empty.elim scanRankCondition ↔
    CodeScanAt (fun j => ¬P (Internal.atCode vectorNamedProvability r j out)) k w n := by
  have eC (z j : V) : (fun a : Fin 2 => Semiterm.val (expanded P) ![j,z,n,k,w,r,out] Empty.elim (![#2,#1] a)) = ![n,z] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ => rfl
  have eS (z j : V) : (fun a : Fin 5 => Semiterm.val (expanded P) ![j,z,n,k,w,r,out] Empty.elim (![#2,#3,#1,#4,#0] a)) = ![n,k,z,w,j] := by
    funext a; fin_cases a <;> rfl
  have eQ (z j : V) : (fun a : Fin 3 => Semiterm.val (expanded P) ![j,z,n,k,w,r,out] Empty.elim (![#5,#0,#6] a)) = ![r,j,out] := by
    funext a; fin_cases a <;> rfl
  simp [scanRankCondition,eval_lift,eC,eS,eQ,scanCanonical_read,scanStateK_read,dedRankQuery_read,
    CodeScanAt,CanonicalSignTable]
  constructor
  · rintro ⟨z,⟨hz,hcan⟩,ht⟩
    exact ⟨z,hz,fun i hi hn => (bitAt_zero z i).mp (hcan i hi hn),ht⟩
  · rintro ⟨z,hz,hcan,ht⟩
    exact ⟨z,⟨hz,fun i hi hn => (bitAt_zero z i).mpr (hcan i hi hn)⟩,ht⟩

/-- Actual sign table at an arbitrary internal rank. The only source truth
queries go to the single bounded-depth rank chart. -/
theorem rankSignScan {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (r k n w out : V) (hw : Sent out)
    (H : ¬T (Internal.atCode vectorNamedProvability r k out)) :
    ∃ z < Exp.exp n, (∀ i<n, ¬Sent i → i∉z) ∧
      ¬T (Internal.atCode vectorNamedProvability r (π₁ (scanSteps k ⟪z,w⟫ n)) out) := by
  let b := vectorNamedProvability
  let d := logicalDepth (FreeGenerator.p b r)
  let L := localTruthAt T d
  let C : V → Prop := fun j => ¬ L (Internal.atCode b r j out)
  have agree (j : V) : L (Internal.atCode b r j out) ↔ T (Internal.atCode b r j out) :=
    localLiteralRank_agreement cl θ b r r j out le_rfl
  let pars : Fin 4 → V := ![k,w,r,out]
  have read (n : V) :
      Semiformula.Eval (expanded L) (n :> pars) Empty.elim scanRankCondition ↔
      CodeScanAt C k w n := scanRankCondition_read L n k w r out
  have done := localTruthAt_fullInduction cl θ d scanRankCondition pars (by
    apply (read 0).mpr
    refine ⟨0,by simp,by simp,?_⟩
    rw [scanSteps_zero,pi₁_pair]
    exact fun h => H ((agree k).mp h)) (by
    intro n ih
    apply (read (n+1)).mpr
    apply codeScan_succ C ?_ k w n ((read n).mp ih)
    intro j u hc hu
    have H0 := rankChoice cl θ r j u out hu hw (fun h => hc ((agree j).mpr h))
    rcases H0 with l | rr
    · exact Or.inl (fun hp => l ((agree _).mp hp))
    · exact Or.inr (fun hp => rr ((agree _).mp hp)))
  obtain ⟨z,hz,hCan,hz'⟩ := (read n).mp (done n)
  exact ⟨z,hz,hCan,fun hp => hz' ((agree _).mpr hp)⟩

end PropSnd.NumeralRule.PositiveHistory
