import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.PositiveHistoryTerminalArithmetic
import PropSnd.NumeralRule.NativeLiteralConcatProof
import PropSnd.NumeralRule.NativeReplaceCell

namespace PropSnd.NumeralRule.NativeDeductionTerminalSeed
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open WitnessVectorBase PositiveHistory NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 900000
open private eval_terminal from PropSnd.NumeralRule.Interpretation
open private all_matrix_only from PropSnd.NumeralRule.WitnessVectorDeduction
open private graph_eval from PropSnd.NumeralRule.NativeLiteralConcatProof

private abbrev NT : Semisentence ℒₒᵣ 3 := normalFormula (Internal.terminal vectorNamedProvability)
private abbrev IG : Semisentence ℒₒᵣ 3 := normalFormula vectorImpGraph
private abbrev SG : Semisentence ℒₒᵣ 1 := normalFormula sentenceDef
private abbrev CG : Semisentence ℒₒᵣ 3 := NativeLiteralConcatProof.graph

def forwardMatrix : Semisentence ℒₒᵣ 7 :=
  “!CG #5 #6 #4 → !SG #4 → !IG #2 #4 #3 → !IG #0 #4 #1 → !NT #5 #3 #1 → !NT #6 #2 #0”
def forwardSeed : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' ∀' ∀' ∀' forwardMatrix

def reverseMatrix : Semisentence ℒₒᵣ 6 :=
  “!CG #4 #5 #3 → !SG #2 → !IG #1 #3 #2 → !NT #5 #1 #0 → !NT #4 #2 #0”
def reverseSeed : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' ∀' ∀' reverseMatrix

private theorem forward_semantic (K v w m : V) (hv : Sent v)
    (H : Semiformula.Evalbm V ![concat K v,w,m] NT) :
    Semiformula.Evalbm V ![K,imp v w,imp v m] NT := by
  obtain ⟨hw,hm,ht⟩ :=
    (eval_terminal _ _ _ _).mp ((normalFormula_eval _ _).mp H)
  apply (normalFormula_eval _ _).mpr
  apply (eval_terminal _ _ _ _).mpr
  refine ⟨sentImp _ _ hv hw, ?_, vector_base_succ_forward hv ht⟩
  apply sent_all
  intro x t hx
  rw [sub_imp,hv x t,all_matrix_only hm x t hx]

private theorem reverse_semantic (K v w m : V) (hw : Sent w)
    (H : Semiformula.Evalbm V ![K,imp v w,m] NT) :
    Semiformula.Evalbm V ![concat K v,w,m] NT := by
  obtain ⟨_,hm,ht⟩ :=
    (eval_terminal _ _ _ _).mp ((normalFormula_eval _ _).mp H)
  exact (normalFormula_eval _ _).mpr ((eval_terminal _ _ _ _).mpr
    ⟨hw,hm,vector_base_succ_reverse ht⟩)

theorem pa_forwardSeed : (𝗣𝗔 : ArithmeticTheory) ⊢ forwardSeed := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] forwardSeed
  simp [forwardSeed, forwardMatrix]
  intro K J v w u m n hC hv hU hN hT
  have eC : (fun j => FirstOrder.Semiterm.val (standardModel M) ![n,m,u,w,v,J,K] Empty.elim
      (![ (#5 : ClosedSemiterm ℒₒᵣ 7),#6,#4] j)) = ![J,K,v] := by
    funext j; fin_cases j <;> rfl
  have eU : (fun j => FirstOrder.Semiterm.val (standardModel M) ![n,m,u,w,v,J,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 7),#4,#3] j)) = ![u,v,w] := by
    funext j; fin_cases j <;> rfl
  have eN : (fun j => FirstOrder.Semiterm.val (standardModel M) ![n,m,u,w,v,J,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 7),#4,#1] j)) = ![n,v,m] := by
    funext j; fin_cases j <;> rfl
  have eP : (fun j => FirstOrder.Semiterm.val (standardModel M) ![n,m,u,w,v,J,K] Empty.elim
      (![ (#5 : ClosedSemiterm ℒₒᵣ 7),#3,#1] j)) = ![J,w,m] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![n,m,u,w,v,J,K] Empty.elim
      (![ (#6 : ClosedSemiterm ℒₒᵣ 7),#2,#0] j)) = ![K,u,n] := by
    funext j; fin_cases j <;> rfl
  rw [eC,graph_eval] at hC
  rw [eU,normalFormula_eval,vectorImpGraph_read] at hU
  rw [eN,normalFormula_eval,vectorImpGraph_read] at hN
  rw [eP] at hT
  rw [eQ]
  change u = imp v w at hU
  change n = imp v m at hN
  subst J u n
  exact forward_semantic K v w m (by simpa using (normalFormula_eval _ _).mp hv) hT

theorem pa_reverseSeed : (𝗣𝗔 : ArithmeticTheory) ⊢ reverseSeed := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] reverseSeed
  simp [reverseSeed, reverseMatrix]
  intro K J v w u m hC hw hU hT
  have eC : (fun j => FirstOrder.Semiterm.val (standardModel M) ![m,u,w,v,J,K] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 6),#5,#3] j)) = ![J,K,v] := by
    funext j; fin_cases j <;> rfl
  have eU : (fun j => FirstOrder.Semiterm.val (standardModel M) ![m,u,w,v,J,K] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 6),#3,#2] j)) = ![u,v,w] := by
    funext j; fin_cases j <;> rfl
  have eP : (fun j => FirstOrder.Semiterm.val (standardModel M) ![m,u,w,v,J,K] Empty.elim
      (![ (#5 : ClosedSemiterm ℒₒᵣ 6),#1,#0] j)) = ![K,u,m] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![m,u,w,v,J,K] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 6),#2,#0] j)) = ![J,w,m] := by
    funext j; fin_cases j <;> rfl
  rw [eC,graph_eval] at hC
  rw [eU,normalFormula_eval,vectorImpGraph_read] at hU
  rw [eP] at hT
  rw [eQ]
  change u = imp v w at hU
  subst J u
  exact reverse_semantic K v w m (by simpa using (normalFormula_eval _ _).mp hw) hT

open private eval_range from PropSnd.NumeralRule.Interpretation
private abbrev RG : Semisentence ℒₒᵣ 2 := normalFormula Internal.inRange

def rangeMatrix : Semisentence ℒₒᵣ 4 :=
  “!SG #3 → !IG #1 #3 #2 → !RG #1 #0 → ∃' (!RG #3 #0 ∧ !IG #1 #4 #0)”
def rangeSeed : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' rangeMatrix

private theorem range_semantic (v m n y : V) (hv : Sent v)
    (hi : n = imp v m) (h : Semiformula.Evalbm V ![n,y] RG) :
    ∃ x, Semiformula.Evalbm V ![m,x] RG ∧ y = imp v x := by
  obtain ⟨a,ha⟩ := (eval_range n y).mp ((normalFormula_eval _ _).mp h)
  refine ⟨replace 0 (num a) m,(normalFormula_eval _ _).mpr ((eval_range _ _).mpr ⟨a,rfl⟩),?_⟩
  rw [ha,hi,sub_imp,hv]

theorem pa_rangeSeed : (𝗣𝗔 : ArithmeticTheory) ⊢ rangeSeed := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] rangeSeed
  simp [rangeSeed,rangeMatrix]
  intro v m n y hv hG hR
  have eG : (fun j => FirstOrder.Semiterm.val (standardModel M) ![y,n,m,v] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 4),#3,#2] j)) = ![n,v,m] := by
    funext j; fin_cases j <;> rfl
  have eR : (fun j => FirstOrder.Semiterm.val (standardModel M) ![y,n,m,v] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 4),#0] j)) = ![n,y] := by
    funext j; fin_cases j <;> rfl
  rw [eG,normalFormula_eval,vectorImpGraph_read] at hG
  rw [eR] at hR
  obtain ⟨x,hX,hY⟩ := range_semantic v m n y (by simpa using (normalFormula_eval _ _).mp hv) hG hR
  have eX : (fun j => FirstOrder.Semiterm.val (standardModel M) ![x,y,n,m,v] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 5),#0] j)) = ![m,x] := by
    funext j; fin_cases j <;> rfl
  have eY : (fun j => FirstOrder.Semiterm.val (standardModel M) ![x,y,n,m,v] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 5),#4,#0] j)) = ![y,v,x] := by
    funext j; fin_cases j <;> rfl
  refine ⟨x,?_⟩
  rw [eX,eY]
  exact ⟨hX,(normalFormula_eval _ _).mpr ((vectorImpGraph_read _).mpr hY)⟩

def monoTerminalBody : Semisentence ℒₒᵣ 3 :=
  (CG ⇜ ![#0,#2,#1]) ➝ (∀' ∀' “!NT #4 #1 #0 → !NT #2 #1 #0”)

def monoTerminalSeed : Sentence ℒₒᵣ := ∀' ∀' ∀' monoTerminalBody

theorem pa_monoTerminalSeed : (𝗣𝗔 : ArithmeticTheory) ⊢ monoTerminalSeed := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] monoTerminalSeed
  simp [monoTerminalSeed,monoTerminalBody]
  intro K v J hC w m hT
  have eC : (fun j => FirstOrder.Semiterm.val (standardModel M) ![J,v,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1] j)) = ![J,K,v] := by
    funext j; fin_cases j <;> rfl
  have eP : (fun j => FirstOrder.Semiterm.val (standardModel M) ![m,w,J,v,K] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#1,#0] j)) = ![K,w,m] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![m,w,J,v,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 5),#1,#0] j)) = ![J,w,m] := by
    funext j; fin_cases j <;> rfl
  rw [eC,graph_eval] at hC
  rw [eP] at hT
  rw [eQ]
  subst J
  obtain ⟨hw,hm,ht⟩ :=
    (eval_terminal _ _ _ _).mp ((normalFormula_eval _ _).mp hT)
  exact (normalFormula_eval _ _).mpr ((eval_terminal _ _ _ _).mpr
    ⟨hw,hm,vector_base_append_mono K v _ ht⟩)

section MonoCode
open LO.FirstOrder.Arithmetic.Bootstrapping
open FinitePAProof NativeProofNumeralSpecialize
open private subst_closed_slots checkedState from PropSnd.NumeralRule.NativeReplaceCell
attribute [local instance] PAInductionRecognizer.paDeltaOne
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local notation "N" => NativeProofNumeralSpecialize.SNum

def monoTerminalCore : Semisentence ℒₒᵣ 3 :=
  ∀' ∀' “!NT #4 #1 #0 → !NT #2 #1 #0”

theorem monoTerminalBody_eq :
    monoTerminalBody = (CG ⇜ ![#0,#2,#1]) ➝ monoTerminalCore := rfl

def monoTerminalTarget (K v : V) : F V 0 :=
  (⌜monoTerminalCore⌝ : F V 3).subst ![N (concat K v),N v,N K]

private def monoTerminalProofNat : Nat := ⌜pa_monoTerminalSeed.get⌝
private def monoTerminalTargetNat : Nat := ⌜monoTerminalSeed⌝

private def add (x xs : Program) : Program := .plus (.pair x xs) .one
private def monoTerminalArgs : Program :=
  add (.fst .arg) (add (.snd .arg) (add (.snoc (.fst .arg) (.snd .arg)) .zero))

private def monoTerminalFull : Program :=
  .call (binderFold 3)
    (.pair (.pair (.constant monoTerminalProofNat) (.constant monoTerminalTargetNat)) monoTerminalArgs)

def monoTerminalStateP : Program :=
  .call mpState (.pair (.call monoTerminalFull .arg) (.call NativeLiteralConcatProof.concatProof .arg))

theorem monoTerminalStateP_primrec : Primrec (Native.run monoTerminalStateP) :=
  Native.run_primrec _

private theorem monoSeedShape :
    (monoTerminalTargetNat : V) = (∀' ∀' ∀' (⌜monoTerminalBody⌝ : F V 3)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) monoTerminalSeed
  exact h.trans (by simp [monoTerminalSeed,FirstOrder.Sentence.quote_eq])

private theorem monoSeedProof :
    Proof 0 (monoTerminalProofNat:V) (monoTerminalTargetNat:V) := by
  rw [proof_empty]
  unfold monoTerminalProofNat monoTerminalTargetNat
  rw [FirstOrder.Sentence.coe_quote_eq_quote (V:=V) monoTerminalSeed,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) pa_monoTerminalSeed.get

private theorem monoFull_exact (K v : V) :
    monoTerminalFull.eval ⟪K,v⟫ =
      (binderFold 3).eval ⟪⟪(monoTerminalProofNat:V),(monoTerminalTargetNat:V)⟫,?[K,v,concat K v]⟫ := by
  simp only [monoTerminalFull,monoTerminalArgs,add,Program.eval_call,Program.eval_pair,Program.eval_constant,
    Program.eval_fst,Program.eval_snd,Program.eval_plus,Program.eval_one,Program.eval_zero,
    Program.eval_snoc,Program.eval_arg,pi₁_pair,pi₂_pair,←adjoin_def]

attribute [local irreducible] monoTerminalBody monoTerminalProofNat monoTerminalTargetNat binderFold in
private theorem monoFull_valid (K v : V) :
    Proof 0 (π₁ (monoTerminalFull.eval ⟪K,v⟫)) (π₂ (monoTerminalFull.eval ⟪K,v⟫)) ∧
    π₂ (monoTerminalFull.eval ⟪K,v⟫) =
      ((⌜monoTerminalBody⌝ : F V 3).subst ![N (concat K v),N v,N K]).val := by
  let B : F V 3 := ⌜monoTerminalBody⌝
  have ef : (monoTerminalTargetNat : V) = (∀' ∀' ∀' B).val := monoSeedShape
  have hd : Proof 0 (monoTerminalProofNat:V) (monoTerminalTargetNat:V) := monoSeedProof
  have hp : Prefix 3 (monoTerminalTargetNat:V) := by
    rw [ef]
    exact .succ (.succ (.succ (.zero B.isSemiformula.isUFormula)))
  have ht := binderFold_three_target (monoTerminalProofNat:V) K v (concat K v) B
  rw [←ef] at ht
  rw [monoFull_exact]
  exact ⟨binderFold_checked (0:V) 3 _ _ _ hp hd,ht⟩

private theorem monoTerminal_literal (K v : V) :
    ((⌜monoTerminalBody⌝ : F V 3).subst ![N (concat K v),N v,N K]) =
      (NativeLiteralConcatProof.targetF K v ➝ monoTerminalTarget K v) := by
  let ts : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 :=
    ![N (concat K v),N v,N K]
  have heC := subst_closed_slots CG
      (![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1]) ts
      ![N (concat K v),N K,N v] (by intro i; fin_cases i <;> simp [ts])
  simp only [monoTerminalBody_eq,NativeLiteralConcatProof.targetF,monoTerminalTarget,
    LCWQIsoGödelQuote.imply,Bootstrapping.Semiformula.substs_imp]
  exact congrArg₂ (fun a b : F V 0 => a ➝ b) heC rfl

theorem monoTerminalStateP_checked (K v : V) :
    Proof 0 (π₁ (monoTerminalStateP.eval ⟪K,v⟫)) (π₂ (monoTerminalStateP.eval ⟪K,v⟫)) ∧
    π₂ (monoTerminalStateP.eval ⟪K,v⟫) = (monoTerminalTarget K v).val := by
  let a := NativeLiteralConcatProof.targetF K v
  let b := monoTerminalTarget K v
  have h := monoFull_valid K v
  have he : π₂ (monoTerminalFull.eval ⟪K,v⟫) = (a ➝ b).val :=
    h.2.trans (congrArg (fun z : F V 0 => z.val) (monoTerminal_literal K v))
  have hs := checkedState (p:=a) (q:=b) h.1 he (NativeLiteralConcatProof.concatProof_checked K v)
  have hp : Proof 0 (π₁ (monoTerminalStateP.eval ⟪K,v⟫)) b.val := by
    simpa only [monoTerminalStateP,Program.eval_call,Program.eval_pair,Program.eval_arg] using hs.1
  have hq : π₂ (monoTerminalStateP.eval ⟪K,v⟫) = b.val := by
    simpa only [monoTerminalStateP,Program.eval_call,Program.eval_pair,Program.eval_arg] using hs.2
  exact ⟨hq.symm ▸ hp,hq⟩

end MonoCode



end
end PropSnd.NumeralRule.NativeDeductionTerminalSeed
