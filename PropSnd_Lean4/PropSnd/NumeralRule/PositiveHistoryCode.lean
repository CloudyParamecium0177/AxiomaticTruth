import PropSnd.NumeralRule.PositiveHistoryTransition
import PropSnd.NumeralRule.PositiveHistoryQuoteProgram
import Mathlib.Tactic.FinCases
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessTable
open scoped LO.FirstOrder.Arithmetic
open Code
open private eval_lift from PropSnd.Arithmetic.Theory
set_option maxRecDepth 2048
set_option maxHeartbeats 150000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def historyEndPositiveP : Program :=
  .call sourceBitP (.pair (.fst (.fst .arg)) (.snd .arg))

def historyEndPositiveDef : Semisentence ℒₒᵣ 2 :=
  “v s. ∃ a, !pairDef a v s ∧ !historyEndPositiveP.graph 1 a”

theorem historyEndPositiveDef_read (v s : V) :
    Semiformula.Evalbm V ![v,s] historyEndPositiveDef ↔ sourceBitP.eval ⟪π₁ v,s⟫ = 1 := by
  have h : Semiformula.Evalbm V ![v,s] historyEndPositiveDef ↔ historyEndPositiveP.eval ⟪v,s⟫ = 1 := by
    simp [historyEndPositiveDef,(Program.impl (V:=V) historyEndPositiveP).spec.iff,eq_comm]
  rw [h]
  simp [historyEndPositiveP]

/-- Positive history in the incoming-evidence representation. The
terminal table is tested at the first covering state without a growth
call. Earlier selected tables and growth evidence remain in the list. -/
def historyPositive (base : Semisentence ℒₒᵣ 2) (majorant : Semisentence ℒₒᵣ 4) : Semisentence L 5 :=
  let A := historyStep base validFormula updateFormula majorant growthSourceTable
  “s p w k b. ∃ seed h n i c k' b' e j v, !(lift historyStateDef) seed p w k b 0 ∧
    !(traceWalkFormula A) h s seed ∧ !(lift lenDef) n h ∧ i+1=n ∧ !(lift nthDef) c h i ∧
    !(lift historyStateDef) c p w k' b' e ∧ ¬ (b' < s) ∧
    !(historyChoice base validFormula updateFormula) k' b' w p j v ∧
    !(lift sentenceDef) s ∧ !(lift historyEndPositiveDef) v s”

theorem historyPositive_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (majorant : Semisentence ℒₒᵣ 4) (s p w k b : V) :
    Semiformula.Eval (expanded P) ![s,p,w,k,b] Empty.elim (historyPositive base majorant) ↔
      ∃ h i k' b' e j v,
        TraceWalk P (historyStep base validFormula updateFormula majorant growthSourceTable)
          s (historyState p w k b 0) h ∧
        i+1=len h ∧ nth h i = historyState p w k' b' e ∧ s ≤ b' ∧
        Semiformula.Eval (expanded P) ![k',b',w,p,j,v] Empty.elim (historyChoice base validFormula updateFormula) ∧
        Sent s ∧ sourceBitP.eval ⟪π₁ v,s⟫ = 1 := by
  have h1 (seed h n i c k' b' e j v : V) : (fun r : Fin 6 =>
      Semiterm.val (expanded P) ![v,j,e,b',k',c,i,n,h,seed,s,p,w,k,b] Empty.elim (![#9,#11,#12,#13,#14,((0:ℕ) : Semiterm L Empty 15)] r)) =
      ![seed,p,w,k,b,0] := by funext r; fin_cases r <;> rfl
  have h2 (seed h n i c k' b' e j v : V) : (fun r : Fin 3 =>
      Semiterm.val (expanded P) ![v,j,e,b',k',c,i,n,h,seed,s,p,w,k,b] Empty.elim (![#8,#10,#9] r)) =
      ![h,s,seed] := by funext r; fin_cases r <;> rfl
  have h3 (seed h n i c k' b' e j v : V) : (fun r : Fin 3 =>
      Semiterm.val (expanded P) ![v,j,e,b',k',c,i,n,h,seed,s,p,w,k,b] Empty.elim (![#5,#8,#6] r)) =
      ![c,h,i] := by funext r; fin_cases r <;> rfl
  have h4 (seed h n i c k' b' e j v : V) : (fun r : Fin 6 =>
      Semiterm.val (expanded P) ![v,j,e,b',k',c,i,n,h,seed,s,p,w,k,b] Empty.elim (![#5,#11,#12,#4,#3,#2] r)) =
      ![c,p,w,k',b',e] := by funext r; fin_cases r <;> rfl
  have h5 (seed h n i c k' b' e j v : V) : (fun r : Fin 6 =>
      Semiterm.val (expanded P) ![v,j,e,b',k',c,i,n,h,seed,s,p,w,k,b] Empty.elim (![#4,#3,#12,#11,#1,#0] r)) =
      ![k',b',w,p,j,v] := by funext r; fin_cases r <;> rfl
  have h7 (seed h n i c k' b' e j v : V) : (fun r : Fin 2 =>
      Semiterm.val (expanded P) ![v,j,e,b',k',c,i,n,h,seed,s,p,w,k,b] Empty.elim (![#0,#10] r)) =
      ![v,s] := by funext r; fin_cases r <;> rfl
  simp [historyPositive,eval_lift,h1,h2,h3,h4,h5,h7,historyStateDef_read,
    traceWalkFormula_read,historyEndPositiveDef_read]

theorem historyPositive_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (majorant : Semisentence ℒₒᵣ 4)
    (s p w k b : V) (hp : p ≤ s) :
    Semiformula.Eval (expanded (localTruthAt U (historyQueryBound base validFormula updateFormula s)))
      ![s,p,w,k,b] Empty.elim (historyPositive base majorant) ↔
    Semiformula.Eval (expanded U) ![s,p,w,k,b] Empty.elim (historyPositive base majorant) := by
  rw [historyPositive_read,historyPositive_read]
  have step (c y : V) := historyStep_agreement cl θ base validFormula updateFormula majorant growthSourceTable
    s c y (fun t ht z => growthSourceTable_agreement cl θ base validFormula updateFormula s t z ht)
  constructor
  · rintro ⟨h,i,k',b',e,j,v,hw,hi,he,hb,hc,hs,hv⟩
    exact ⟨h,i,k',b',e,j,v,⟨hw.1,hw.2.1,fun i hi => (step _ _).mp (hw.2.2 i hi)⟩,
      hi,he,hb,(historyChoice_agreement cl θ base validFormula updateFormula s k' b' w p j v hp).mp hc,hs,hv⟩
  · rintro ⟨h,i,k',b',e,j,v,hw,hi,he,hb,hc,hs,hv⟩
    exact ⟨h,i,k',b',e,j,v,⟨hw.1,hw.2.1,fun i hi => (step _ _).mpr (hw.2.2 i hi)⟩,
      hi,he,hb,(historyChoice_agreement cl θ base validFormula updateFormula s k' b' w p j v hp).mpr hc,hs,hv⟩

open private dx_closed from PropSnd.Reflection.GlobalNamedFixedChart
open private closedTerm_value_env from PropSnd.NumeralRule.PositiveHistorySourceAtom

/-- Fixed arithmetic code generator for B with numeric parameters s,p,
w,K₀,b₀. Majorant names an arithmetic graph, and is never evaluated
during code generation. -/
noncomputable def historyPositiveP (base : Semisentence ℒₒᵣ 2)
    (majorant : Semisentence ℒₒᵣ 4) : Program :=
  let d := .call (historyQueryBoundP base validFormula updateFormula) (.fst .arg)
  let c := .call localSatP d
  qfWithP c 2 ![.num (.fst .arg),.num (.fst (.snd .arg)),.num (.fst (.snd (.snd .arg))),
    .num (.fst (.snd (.snd (.snd .arg)))),.num (.snd (.snd (.snd (.snd .arg))))] (historyPositive base majorant)

noncomputable def historyPositiveCode (base : Semisentence ℒₒᵣ 2)
    (majorant : Semisentence ℒₒᵣ 4) (s p w k b : V) : V :=
  (historyPositiveP base majorant).eval ⟪s,⟪p,⟪w,⟪k,b⟫⟫⟫⟫

theorem historyPositiveCode_exact (base : Semisentence ℒₒᵣ 2)
    (majorant : Semisentence ℒₒᵣ 4) (s p w k b : V) :
    historyPositiveCode base majorant s p w k b =
      qfWith (localSatCode (historyQueryBound base validFormula updateFormula s))
        2 (fun i => num (![s,p,w,k,b] i)) (historyPositive base majorant) := by
  simp only [historyPositiveCode,historyPositiveP,eval_qfWithP,Program.eval_call,Program.eval_fst,
    Program.eval_arg,pi₁_pair]
  congr 1
  funext i
  fin_cases i <;> simp

theorem historyPositiveCode_primrec (base : Semisentence ℒₒᵣ 2)
    (majorant : Semisentence ℒₒᵣ 4) :
    Primrec (Native.run (historyPositiveP base majorant)) := Native.run_primrec _

theorem historyPositiveCode_sent (base : Semisentence ℒₒᵣ 2)
    (majorant : Semisentence ℒₒᵣ 4) (s p w k b : V) :
    Sent (historyPositiveCode base majorant s p w k b) := by
  rw [historyPositiveCode_exact]
  intro x r
  exact qfWith_fixed _ x r (localSatCode_only _) 2 _ _ (fun i => num_closed (![s,p,w,k,b] i) x r)

theorem historyPositiveCode_truth {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (majorant : Semisentence ℒₒᵣ 4)
    (s p w k b : V) (hp : p ≤ s) :
    U (historyPositiveCode base majorant s p w k b) ↔
      Semiformula.Eval (expanded U) ![s,p,w,k,b] Empty.elim (historyPositive base majorant) := by
  let d := historyQueryBound base validFormula updateFormula s
  let a : Fin 5 → V := fun i => num (![s,p,w,k,b] i)
  rw [← dx_closed (T:=U) (historyPositiveCode_sent base majorant s p w k b) 0,historyPositiveCode_exact]
  change Dx (Dof U) (qfWith (localSatCode d) 2 a (historyPositive base majorant)) 0 ↔ _
  have hz (e : V) (i : Fin 5) : tvalE e (a i) = (![s,p,w,k,b] i) := by
    rw [closedTerm_value_env _ _ (num_closed _),val_num]
  have fresh : SlotFresh 2 5 a := by
    intro i m _ e v
    rw [hz,hz]
  have h0 (i : Fin 5) (r : V) : replaceTerm 0 r (a i) = a i := num_closed _ _ _
  rw [qfWith_read cl θ _ (localSatCode_only d) 2 (by decide) _ a fresh h0]
  have he : (fun x => U (replace 0 (num x) (localSatCode d))) = localTruthAt U d := by
    funext x
    rw [localTruthAt,localSatInstance_exact]
  rw [he,funext (hz 0)]
  exact historyPositive_agreement cl θ base majorant s p w k b hp

end PropSnd.NumeralRule.PositiveHistory
