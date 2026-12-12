
import PropSnd.NumeralRule.PositiveHistoryQueryBound
import PropSnd.NumeralRule.PositiveHistoryLocalInduction
import PropSnd.NumeralRule.PositiveHistoryChoice
import PropSnd.NumeralRule.PositiveHistoryCodedTrace
import PropSnd.NumeralRule.PositiveHistoryGrowth
import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.PositiveHistoryStop
import PropSnd.NumeralRule.PositiveHistoryNextBound
import PropSnd.NumeralRule.PositiveHistorySourceBits
set_option maxRecDepth 2048
set_option maxHeartbeats 150000
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private eval_lift from PropSnd.Arithmetic.Theory

open PropSnd.NumeralRule.WitnessTable

open private powTwo from PropSnd.NumeralRule.WitnessTable
open private power_exp power from PropSnd.NumeralRule.PositiveHistorySourceBits
open private eval_lift eval_tr from PropSnd.Arithmetic.Theory

def sourceCapP : Program := .testLt (.snd .arg) (powTwo (.plus (.fst .arg) .one))
def sourceCapDef : Semisentence ℒₒᵣ 2 :=
  “b z. ∃ d, !pairDef d b z ∧ !sourceCapP.graph 1 d”
def sourceBitP : Program := signBit (.fst .arg) (.snd .arg)
def sourceBitDef : Semisentence ℒₒᵣ 2 :=
  “z p. ∃ d, !pairDef d z p ∧ !sourceBitP.graph 1 d”

def growthSourceTable : Semisentence L 2 :=
  “b z. !(lift sourceCapDef) b z ∧
    (∀ p, ¬ (b < p) → (!(lift sourceBitDef) z p ↔ (!(lift sentenceDef) p ∧ !tr p)))”

theorem sourceCapDef_read (b z : V) :
    Semiformula.Evalbm V ![b,z] sourceCapDef ↔ z < Exp.exp (b+1) := by
  have h : Semiformula.Evalbm V ![b,z] sourceCapDef ↔ sourceCapP.eval ⟪b,z⟫ = 1 := by
    simp [sourceCapDef,(Program.impl (V:=V) sourceCapP).spec.iff,eq_comm]
  rw [h]
  have K : (powTwo (.plus (.fst .arg) .one)).eval ⟪b,z⟫ = power (b+1) := by
    simp [power,powTwo,Program.loop]
  simp [sourceCapP,K,power_exp]

theorem sourceBitDef_read (z p : V) :
    Semiformula.Evalbm V ![z,p] sourceBitDef ↔ sourceBitP.eval ⟪z,p⟫ = 1 := by
  simp [sourceBitDef,(Program.impl (V:=V) sourceBitP).spec.iff,eq_comm]

theorem growthSourceTable_read (P : V → Prop) (b z : V) :
    Semiformula.Eval (expanded P) ![b,z] Empty.elim growthSourceTable ↔
    z < Exp.exp (b+1) ∧ ∀ p ≤ b, sourceBitP.eval ⟪z,p⟫ = 1 ↔ Sent p ∧ P p := by
  have hv (p : V) : (fun i : Fin 2 =>
    Semiterm.val (expanded P) ![p,b,z] Empty.elim (![#2,#0] i)) = ![z,p] := by
    funext i; fin_cases i <;> rfl
  have h1 (p : V) : (fun _ : Fin 1 => p) = ![p] := by funext i; fin_cases i; rfl
  have hc : (fun i : Fin 2 => Semiterm.val (expanded P) ![b,z] Empty.elim (![#0,#1] i)) =
      ![b,z] := by funext i; fin_cases i <;> rfl
  simp [growthSourceTable,eval_lift,eval_tr,hv,h1,hc,sourceCapDef_read,sourceBitDef_read]

theorem growthSourceTable_exists_unique {U : V → Prop}
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB) (b : V) :
    ∃! z, Semiformula.Eval (expanded U) ![b,z] Empty.elim growthSourceTable := by
  have H := canonical_source_prefix_exact ind (b+1)
  obtain ⟨z,hz,hu⟩ := H
  refine ⟨z,(growthSourceTable_read U b z).mpr ⟨hz.1,fun p hp => hz.2 p (lt_succ_iff_le.mpr hp)⟩,?_⟩
  intro t ht
  have h' := (growthSourceTable_read U b t).mp ht
  exact hu t ⟨h'.1,fun p hp => h'.2 p (lt_succ_iff_le.mp hp)⟩

set_option allowUnsafeReducibility true
attribute [local irreducible] Program.eval historyQueryBound
theorem growthSourceTable_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s b z : V) (hbs : b ≤ s) :
    Semiformula.Eval (expanded (localTruthAt U (historyQueryBound base valid ext s))) ![b,z] Empty.elim growthSourceTable ↔
      Semiformula.Eval (expanded U) ![b,z] Empty.elim growthSourceTable := by
  rw [growthSourceTable_read,growthSourceTable_read]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  apply iff_congr Iff.rfl
  apply and_congr_right
  intro hs
  unfold localTruthAt
  exact historyQuery_agreement_raw cl θ base valid ext s p (hp.trans hbs) hs

attribute [local irreducible] historyChoice historySuccess historyWitness
 
def historyStep (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext majorant : Semisentence ℒₒᵣ 4)
    (srcTable : Semisentence L 2) : Semisentence L 3 :=
  “s c y. ∃ p w k b e k' b' e' j v z g a,
     !(lift historyStateDef) c p w k b e ∧ !(lift historyStateDef) y p w k' b' e' ∧
     !(lift historyEvidenceDef) e' j v z g a ∧ ¬ (s < p) ∧ b < s ∧
     !(historyChoice base valid ext) k b w p j v ∧ !(lift updateFormula) k b v k' ∧
     !srcTable b z ∧ !growthLeast b g ∧ !(lift majorant) b g a s ∧
     !(lift nextBoundGraph) b v k' z g a b'”

theorem historyStep_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext majorant : Semisentence ℒₒᵣ 4)
    (srcTable : Semisentence L 2) (s c y : V) :
    TraceStep P (historyStep base valid ext majorant srcTable) s c y ↔
    ∃ p w k b e k' b' e' j v z g a : V,
      c = historyState p w k b e ∧ y = historyState p w k' b' e' ∧
      e' = historyEvidence j v z g a ∧ p ≤ s ∧ b < s ∧
      Semiformula.Eval (expanded P) ![k,b,w,p,j,v] Empty.elim (historyChoice base valid ext) ∧
      k' = updateP.eval ⟪k,⟪b,v⟫⟫ ∧ Semiformula.Eval (expanded P) ![b,z] Empty.elim srcTable ∧
      Semiformula.Eval (expanded P) ![b,g] Empty.elim growthLeast ∧
      Semiformula.Evalbm V ![b,g,a,s] majorant ∧ b' = nextBound b v k' z g a := by
  have h1 (p w k b e k' b' e' j v z g a : V) : (fun i : Fin 6 =>
      Semiterm.val (expanded P) ![a,g,z,v,j,e',b',k',e,b,k,w,p,s,c,y] Empty.elim (![#14,#12,#11,#10,#9,#8] i)) =
      ![c,p,w,k,b,e] := by funext i; fin_cases i <;> rfl
  have h2 (p w k b e k' b' e' j v z g a : V) : (fun i : Fin 6 =>
      Semiterm.val (expanded P) ![a,g,z,v,j,e',b',k',e,b,k,w,p,s,c,y] Empty.elim (![#15,#12,#11,#7,#6,#5] i)) =
      ![y,p,w,k',b',e'] := by funext i; fin_cases i <;> rfl
  have h3 (p w k b e k' b' e' j v z g a : V) : (fun i : Fin 6 =>
      Semiterm.val (expanded P) ![a,g,z,v,j,e',b',k',e,b,k,w,p,s,c,y] Empty.elim (![#5,#4,#3,#2,#1,#0] i)) =
      ![e',j,v,z,g,a] := by funext i; fin_cases i <;> rfl
  have h4 (p w k b e k' b' e' j v z g a : V) : (fun i : Fin 6 =>
      Semiterm.val (expanded P) ![a,g,z,v,j,e',b',k',e,b,k,w,p,s,c,y] Empty.elim (![#10,#9,#11,#12,#4,#3] i)) =
      ![k,b,w,p,j,v] := by funext i; fin_cases i <;> rfl
  have h5 (p w k b e k' b' e' j v z g a : V) : (fun i : Fin 4 =>
      Semiterm.val (expanded P) ![a,g,z,v,j,e',b',k',e,b,k,w,p,s,c,y] Empty.elim (![#10,#9,#3,#7] i)) =
      ![k,b,v,k'] := by funext i; fin_cases i <;> rfl
  have h6 (p w k b e k' b' e' j v z g a : V) : (fun i : Fin 2 =>
      Semiterm.val (expanded P) ![a,g,z,v,j,e',b',k',e,b,k,w,p,s,c,y] Empty.elim (![#9,#2] i)) =
      ![b,z] := by funext i; fin_cases i <;> rfl
  have h7 (p w k b e k' b' e' j v z g a : V) : (fun i : Fin 2 =>
      Semiterm.val (expanded P) ![a,g,z,v,j,e',b',k',e,b,k,w,p,s,c,y] Empty.elim (![#9,#1] i)) =
      ![b,g] := by funext i; fin_cases i <;> rfl
  have h8 (p w k b e k' b' e' j v z g a : V) : (fun i : Fin 4 =>
      Semiterm.val (expanded P) ![a,g,z,v,j,e',b',k',e,b,k,w,p,s,c,y] Empty.elim (![#9,#1,#0,#13] i)) =
      ![b,g,a,s] := by funext i; fin_cases i <;> rfl
  have h9 (p w k b e k' b' e' j v z g a : V) : (fun i : Fin 7 =>
      Semiterm.val (expanded P) ![a,g,z,v,j,e',b',k',e,b,k,w,p,s,c,y] Empty.elim (![#9,#3,#7,#2,#1,#0,#6] i)) =
      ![b,v,k',z,g,a,b'] := by funext i; fin_cases i <;> rfl
  simp [TraceStep,historyStep,eval_lift,h1,h2,h3,h4,h5,h6,h7,h8,h9,
    historyStateDef_read,historyEvidenceDef_read,updateFormula_read,nextBoundGraph_read]

theorem historyStep_rises (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext majorant : Semisentence ℒₒᵣ 4)
    (srcTable : Semisentence L 2) (s c y : V)
    (h : TraceStep P (historyStep base valid ext majorant srcTable) s c y) :
    historyRank c < historyRank y := by
  obtain ⟨p,w,k,b,e,k',b',e',j,v,z,g,a,rfl,rfl,_,_,_,_,_,_,_,_,rfl⟩ :=
    (historyStep_read P base valid ext majorant srcTable s c y).mp h
  rw [historyRank_state,historyRank_state]
  exact (nextBound_inequalities b v k' z g a).1

theorem historyStep_persists (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext majorant : Semisentence ℒₒᵣ 4)
    (srcTable : Semisentence L 2) (s c y : V)
    (h : TraceStep P (historyStep base valid ext majorant srcTable) s c y) :
    π₁ c = π₁ y ∧ π₁ (π₂ c) = π₁ (π₂ y) := by
  obtain ⟨p,w,k,b,e,k',b',e',j,v,z,g,a,rfl,rfl,_⟩ :=
    (historyStep_read P base valid ext majorant srcTable s c y).mp h
  simp [historyState]

theorem historyStep_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext majorant : Semisentence ℒₒᵣ 4)
    (srcTable : Semisentence L 2) (s c y : V)
    (srcAgree : ∀ b ≤ s, ∀ z : V,
      Semiformula.Eval (expanded (localTruthAt U (historyQueryBound base valid ext s))) ![b,z] Empty.elim srcTable ↔
      Semiformula.Eval (expanded U) ![b,z] Empty.elim srcTable) :
    TraceStep (localTruthAt U (historyQueryBound base valid ext s))
      (historyStep base valid ext majorant srcTable) s c y ↔
    TraceStep U (historyStep base valid ext majorant srcTable) s c y := by
  rw [historyStep_read,historyStep_read]
  constructor
  · rintro ⟨p,w,k,b,e,k',b',e',j,v,z,g,a,he,hy,hE,hp,hb,hc,hk,hz,hg,ha,hb'⟩
    exact ⟨p,w,k,b,e,k',b',e',j,v,z,g,a,he,hy,hE,hp,hb,
      (historyChoice_agreement cl θ base valid ext s k b w p j v hp).mp hc,hk,
      (srcAgree b hb.le z).mp hz,(growthLeast_agreement cl θ base valid ext s b g hb.le).mp hg,ha,hb'⟩
  · rintro ⟨p,w,k,b,e,k',b',e',j,v,z,g,a,he,hy,hE,hp,hb,hc,hk,hz,hg,ha,hb'⟩
    exact ⟨p,w,k,b,e,k',b',e',j,v,z,g,a,he,hy,hE,hp,hb,
      (historyChoice_agreement cl θ base valid ext s k b w p j v hp).mpr hc,hk,
      (srcAgree b hb.le z).mpr hz,(growthLeast_agreement cl θ base valid ext s b g hb.le).mpr hg,ha,hb'⟩

theorem historyStep_exists {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext majorant : Semisentence ℒₒᵣ 4)
    (srcTable : Semisentence L 2) (s p w k b e : V)
    (hp : p ≤ s)
    (srcExists : ∀ b ≤ s, ∃ z, Semiformula.Eval (expanded U) ![b,z] Empty.elim srcTable)
    (AExists : ∀ b g : V, ∃ a : V, Semiformula.Evalbm V ![b,g,a,s] majorant)
    (run : ¬ TraceStop U (historyStop base valid ext) s (historyState p w k b e)) :
    ∃ y, TraceStep U (historyStep base valid ext majorant srcTable) s (historyState p w k b e) y := by
  classical
  have h := mt (historyStop_state U base valid ext s p w k b e).mpr run
  have hb : b < s := lt_of_not_ge (fun hl => h (Or.inl hl))
  have hpos : ∃ j ≤ p, U (exQ 1 (historyMatrix base valid ext k b w j)) := by
    by_contra hn
    apply h
    apply Or.inr
    apply (historyFailure_read U base valid ext k b w p).mpr
    intro j hj hu
    exact hn ⟨j,hj,hu⟩
  obtain ⟨j,v,hc⟩ := (historyChoice_exists_iff cl θ base valid ext s k b w p hp).mpr hpos
  obtain ⟨z,hz⟩ := srcExists b hb.le
  obtain ⟨g,hg⟩ := growthLeast_exists cl θ base valid ext s b hb.le
  obtain ⟨a,ha⟩ := AExists b g
  let k' := updateP.eval (⟪k,⟪b,v⟫⟫ : V)
  let b' := nextBound b v k' z g a
  let e' := historyEvidence j v z g a
  refine ⟨historyState p w k' b' e', (historyStep_read U base valid ext majorant srcTable s _ _).mpr ?_⟩
  exact ⟨p,w,k,b,e,k',b',e',j,v,z,g,a,rfl,rfl,rfl,hp,hb,hc,rfl,hz,hg,ha,rfl⟩

private theorem historyWalk_p_persists (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext majorant : Semisentence ℒₒᵣ 4)
    (srcTable : Semisentence L 2) (s k h : V)
    (hh : TraceWalk P (historyStep base valid ext majorant srcTable) s k h) :
    ∀ i < len h, π₁ (nth h i) = π₁ k := by
  apply paInd
  · arith_def
  · intro _
    rw [hh.2.1]
  · intro i ih hi
    have H := historyStep_persists P base valid ext majorant srcTable s _ _ (hh.2.2 i hi)
    exact H.1.symm.trans (ih ((lt_add_one _).trans hi))

/-- A concrete transition history under the arithmetic majorant graph.
The terminal event is either reaching the input bound or failure of
all levels; that failure is not eliminated here. -/
theorem history_exists_stopped {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext majorant : Semisentence ℒₒᵣ 4)
    (srcTable : Semisentence L 2) (s p w k b : V) (hp : p ≤ s)
    (srcExists : ∀ b ≤ s, ∃ z, Semiformula.Eval (expanded U) ![b,z] Empty.elim srcTable)
    (srcAgree : ∀ b ≤ s, ∀ z : V,
      Semiformula.Eval (expanded (localTruthAt U (historyQueryBound base valid ext s))) ![b,z] Empty.elim srcTable ↔
      Semiformula.Eval (expanded U) ![b,z] Empty.elim srcTable)
    (AExists : ∀ b g : V, ∃ a : V, Semiformula.Evalbm V ![b,g,a,s] majorant) :
    ∃ h, TraceWalk U (historyStep base valid ext majorant srcTable) s (historyState p w k b 0) h ∧
      TraceStopped U (historyStop base valid ext) s h := by
  let A := historyStep base valid ext majorant srcTable
  let B := historyStop base valid ext
  let d := historyQueryBound base valid ext s
  let P := localTruthAt U d
  let q := historyState p w k b 0
  have adv (h : V) (hw : TraceWalk P A s q h) (j : V) (hj : j+1 = len h)
      (hs : ¬TraceStop P B s (nth h j)) : ∃ y, TraceStep P A s (nth h j) y := by
    have hjl : j < len h := by rw [←hj]; exact lt_add_one _
    have hpp := historyWalk_p_persists P base valid ext majorant srcTable s q h hw j hjl
    obtain ⟨p',w',k',b',e',he⟩ := historyState_decomp (nth h j)
    have hpp' : p' = p := by
      rw [he] at hpp
      simpa [q,historyState] using hpp
    have hp' : p' ≤ s := hpp'.symm ▸ hp
    have hf : ¬TraceStop U B s (historyState p' w' k' b' e') := fun H => hs (he.symm ▸
      (historyStop_agreement cl θ base valid ext s p' w' k' b' e' hp').mpr H)
    obtain ⟨y,hy⟩ := historyStep_exists cl θ base valid ext majorant srcTable s p' w' k' b' e' hp' srcExists AExists hf
    exact ⟨y,(historyStep_agreement cl θ base valid ext majorant srcTable s _ _ srcAgree).mpr (he.symm ▸ hy)⟩
  have hbnd (x : V) (H : ¬TraceStop P B s x) : historyRank x < s := by
    obtain ⟨p',w',k',b',e',rfl⟩ := historyState_decomp x
    rw [historyRank_state]
    exact lt_of_not_ge (fun hl => H ((historyStop_state P base valid ext s p' w' k' b' e').mpr (Or.inl hl)))
  obtain ⟨h,hw,⟨j,hj,hs⟩⟩ := localTrace_terminates cl θ d s q A B historyRank adv
    (historyStep_rises P base valid ext majorant srcTable s) hbnd
  have hjl : j < len h := by rw [←hj]; exact lt_add_one _
  have hpp := historyWalk_p_persists P base valid ext majorant srcTable s q h hw j hjl
  obtain ⟨p',w',k',b',e',he⟩ := historyState_decomp (nth h j)
  have hpp' : p' = p := by
    rw [he] at hpp
    simpa [q,historyState] using hpp
  have hp' : p' ≤ s := hpp'.symm ▸ hp
  refine ⟨h,⟨hw.1,hw.2.1,fun i hi => ?_⟩,⟨j,hj,?_⟩⟩
  · exact (historyStep_agreement cl θ base valid ext majorant srcTable s _ _ srcAgree).mp (hw.2.2 i hi)
  · rw [he]
    exact (historyStop_agreement cl θ base valid ext s p' w' k' b' e' hp').mp (he ▸ hs)

/-- A history uses the canonical source table, the exact paper table
update, and the actual bound recurrence. A majorant is supplied solely
as a total arithmetic graph. No successful-trace terminal theorem is
assumed or inferred. -/
theorem history_exists_stopped_actual {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (base : Semisentence ℒₒᵣ 2) (majorant : Semisentence ℒₒᵣ 4)
    (s p w k b : V) (hp : p ≤ s)
    (AExists : ∀ b g : V, ∃ a : V, Semiformula.Evalbm V ![b,g,a,s] majorant) :
    ∃ h, TraceWalk U (historyStep base validFormula updateFormula majorant growthSourceTable)
      s (historyState p w k b 0) h ∧
      TraceStopped U (historyStop base validFormula updateFormula) s h := by
  apply history_exists_stopped cl θ base validFormula updateFormula majorant growthSourceTable s p w k b hp
  · intro t ht
    exact (growthSourceTable_exists_unique ind t).exists
  · intro t ht z
    exact growthSourceTable_agreement cl θ base validFormula updateFormula s t z ht
  · exact AExists

end PropSnd.NumeralRule.PositiveHistory
