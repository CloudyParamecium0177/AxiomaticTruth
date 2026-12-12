
import PropSnd.NumeralRule.PositiveHistoryQueryBound
import PropSnd.NumeralRule.PositiveHistoryLocalInduction
import PropSnd.NumeralRule.PositiveHistoryChoice
import PropSnd.NumeralRule.PositiveHistoryCodedTrace
import PropSnd.NumeralRule.PositiveHistoryGrowth
import Mathlib.Tactic.FinCases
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

set_option allowUnsafeReducibility true
attribute [local irreducible] Program.eval historyQueryBound historyChoice historySuccess historyWitness

noncomputable def historyState (p w k b e : V) : V :=
  ⟪p,⟪w,⟪k,⟪b,e⟫⟫⟫⟫

noncomputable def historyEvidence (j v z g a : V) : V :=
  ⟪j,⟪v,⟪z,⟪g,a⟫⟫⟫⟫

def historyStateDef : Semisentence ℒₒᵣ 6 :=
  “c p w k b e. ∃ r₁ r₂ r₃, !pairDef r₁ b e ∧ !pairDef r₂ k r₁ ∧
    !pairDef r₃ w r₂ ∧ !pairDef c p r₃”

def historyEvidenceDef : Semisentence ℒₒᵣ 6 :=
  “c j v z g a. ∃ r₁ r₂ r₃, !pairDef r₁ g a ∧ !pairDef r₂ z r₁ ∧
    !pairDef r₃ v r₂ ∧ !pairDef c j r₃”

theorem historyStateDef_read (c p w k b e : V) :
    Semiformula.Evalbm V ![c,p,w,k,b,e] historyStateDef ↔ c = historyState p w k b e := by
  simp [historyStateDef,historyState]

theorem historyEvidenceDef_read (c j v z g a : V) :
    Semiformula.Evalbm V ![c,j,v,z,g,a] historyEvidenceDef ↔ c = historyEvidence j v z g a := by
  simp [historyEvidenceDef,historyEvidence]

noncomputable def historyRank (c : V) : V :=
  π₁ (π₂ (π₂ (π₂ c)))

instance : Language.DefinableFunction₁ ℒₒᵣ (historyRank (V:=V)) := by
  unfold historyRank
  arith_def

@[simp] theorem historyRank_state (p w k b e : V) : historyRank (historyState p w k b e) = b := by
  simp [historyRank,historyState]

theorem historyState_decomp (c : V) :
    ∃ p w k b e, c = historyState p w k b e := by
  exact ⟨π₁ c,π₁ (π₂ c),π₁ (π₂ (π₂ c)),historyRank c,π₂ (π₂ (π₂ (π₂ c))),by simp [historyState,historyRank]⟩

theorem historyState_inj {p w k b e p' w' k' b' e' : V}
    (h : historyState p w k b e = historyState p' w' k' b' e') :
    p=p' ∧ w=w' ∧ k=k' ∧ b=b' ∧ e=e' := by
  simp [historyState] at h
  exact h

theorem historyChoice_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s k b w p j v : V) (hp : p ≤ s) :
    Semiformula.Eval (expanded (localTruthAt U (historyQueryBound base valid ext s))) ![k,b,w,p,j,v]
      Empty.elim (historyChoice base valid ext) ↔
    Semiformula.Eval (expanded U) ![k,b,w,p,j,v] Empty.elim (historyChoice base valid ext) := by
  rw [historyChoice_read,historyChoice_read]
  apply and_congr_right
  intro hj
  have hs (i : V) (hi : i ≤ p) := historyQuery_agreement_choice cl θ base valid ext s k b w i (hi.trans hp)
  have hi (a : V) := historyQuery_agreement_instance cl θ base valid ext s k b w j a (hj.trans hp)
  unfold localTruthAt
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨(hs j hj).mp h1,fun i ji ip h => h2 i ji ip ((hs i ip).mpr h),
      (hi v).mp h3,fun a av h => h4 a av ((hi a).mpr h)⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨(hs j hj).mpr h1,fun i ji ip h => h2 i ji ip ((hs i ip).mp h),
      (hi v).mpr h3,fun a av h => h4 a av ((hi a).mp h)⟩

def historyFailure (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Semisentence L 4 :=
  “k b w p. ∀ j, ¬ (p < j) → ¬ !(historySuccess base valid ext) k b w j”

theorem historyFailure_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (k b w p : V) :
    Semiformula.Eval (expanded P) ![k,b,w,p] Empty.elim (historyFailure base valid ext) ↔
      ∀ j ≤ p, ¬ P (exQ 1 (historyMatrix base valid ext k b w j)) := by
  have h (j : V) : (fun i : Fin 4 =>
     Semiterm.val (expanded P) ![j,k,b,w,p] Empty.elim (![#1,#2,#3,#0] i)) = ![k,b,w,j] := by
    funext i; fin_cases i <;> rfl
  simp [historyFailure,h,historySuccess_read]

theorem historyFailure_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s k b w p : V) (hp : p ≤ s) :
    Semiformula.Eval (expanded (localTruthAt U (historyQueryBound base valid ext s))) ![k,b,w,p]
      Empty.elim (historyFailure base valid ext) ↔
    Semiformula.Eval (expanded U) ![k,b,w,p] Empty.elim (historyFailure base valid ext) := by
  rw [historyFailure_read,historyFailure_read]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  unfold localTruthAt
  exact (historyQuery_agreement_choice cl θ base valid ext s k b w j (hj.trans hp)).not

def historyStop (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Semisentence L 2 :=
  “s c. ∃ p w k b e, !(lift historyStateDef) c p w k b e ∧
    (¬ (b < s) ∨ !(historyFailure base valid ext) k b w p)”

theorem historyStop_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s c : V) :
    Semiformula.Eval (expanded P) ![s,c] Empty.elim (historyStop base valid ext) ↔
      ∃ p w k b e, c = historyState p w k b e ∧
        (s ≤ b ∨ Semiformula.Eval (expanded P) ![k,b,w,p] Empty.elim (historyFailure base valid ext)) := by
  have h1 (p w k b e : V) : (fun i : Fin 6 =>
      Semiterm.val (expanded P) ![e,b,k,w,p,s,c] Empty.elim (![#6,#4,#3,#2,#1,#0] i)) =
      ![c,p,w,k,b,e] := by funext i; fin_cases i <;> rfl
  have h2 (p w k b e : V) : (fun i : Fin 4 =>
      Semiterm.val (expanded P) ![e,b,k,w,p,s,c] Empty.elim (![#2,#1,#3,#4] i)) =
      ![k,b,w,p] := by funext i; fin_cases i <;> rfl
  simp [historyStop,eval_lift,h1,h2,historyStateDef_read]

theorem historyStop_state (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s p w k b e : V) :
    TraceStop P (historyStop base valid ext) s (historyState p w k b e) ↔
    (s ≤ b ∨ Semiformula.Eval (expanded P) ![k,b,w,p] Empty.elim (historyFailure base valid ext)) := by
  rw [TraceStop,historyStop_read]
  constructor
  · rintro ⟨p',w',k',b',e',he,hh⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := historyState_inj he
    exact hh
  · intro H
    exact ⟨p,w,k,b,e,rfl,H⟩

theorem historyStop_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s p w k b e : V) (hp : p ≤ s) :
    TraceStop (localTruthAt U (historyQueryBound base valid ext s))
      (historyStop base valid ext) s (historyState p w k b e) ↔
    TraceStop U (historyStop base valid ext) s (historyState p w k b e) := by
  rw [historyStop_state,historyStop_state,historyFailure_agreement cl θ base valid ext s k b w p hp]

end PropSnd.NumeralRule.PositiveHistory
