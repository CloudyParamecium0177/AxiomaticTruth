import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeLiteralMulAddGraph
import PropSnd.NumeralRule.NativeMPState
import PropSnd.NumeralRule.NativeFixedNormalize
import PropSnd.NumeralRule.NativeSentenceBounded

namespace PropSnd.NumeralRule.NativeReplaceCell
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Definability
open NativeProofNumeralSpecialize FinitePAProof NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1450000
set_option maxRecDepth 12000

private def termProg : Program :=
  Program.replaceTerm (.fst .arg) .zero (.snd .arg)

def termGraph : Semisentence ℒₒᵣ 3 := normalFormula (binaryApp termProg)

def formulaGraph : Semisentence ℒₒᵣ 3 :=
  normalFormula (“z x f. !(ternaryApp subProg) z x 0 f”)

theorem termGraph_read (z x t : V) :
    Semiformula.Evalbm V ![z,x,t] termGraph ↔ z = replaceTerm x 0 t := by
  rw [termGraph,normalFormula_eval,eval_binaryApp]
  simp [termProg]

theorem formulaGraph_read (z x f : V) :
    Semiformula.Evalbm V ![z,x,f] formulaGraph ↔ z = replace x 0 f := by
  simp only [formulaGraph,normalFormula_eval]
  change Semiformula.Eval (standardModel V) ![z,x,f] Empty.elim
      ((ternaryApp subProg) ⇜ ![(#0 : ClosedSemiterm ℒₒᵣ 3),#1,↑(0:Nat),#2]) ↔ _
  rw [Semiformula.eval_substs]
  have he : (fun i => Semiterm.val (standardModel V) ![z,x,f] Empty.elim
      (![(#0 : ClosedSemiterm ℒₒᵣ 3),#1,↑(0:Nat),#2] i)) = ![z,x,0,f] := by
    funext i; fin_cases i <;> simp [standardModel]
  rw [he]
  exact eval_ternaryApp subProg ![z,x,0,f]

def termF (z x t : V) : F V 0 :=
  (⌜termGraph⌝ : F V 3).subst ![SNum z,SNum x,SNum t]

def formulaF (z x f : V) : F V 0 :=
  (⌜formulaGraph⌝ : F V 3).subst ![SNum z,SNum x,SNum f]

private def zeroM : Semisentence ℒₒᵣ 3 := “!termGraph 0 #0 0”

private theorem zeroPA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' zeroM) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [zeroM,models_iff]
  intro a b x
  have hv : (fun i => Semiterm.val (standardModel M) ![x,b,a] Empty.elim
      (![(↑(0:Nat) : ClosedSemiterm ℒₒᵣ 3),#0,↑(0:Nat)] i)) = ![0,x,0] := by
    funext i; fin_cases i <;> simp [standardModel]
  rw [hv]
  exact (termGraph_read _ _ _).mpr (by simp)

private def A (a b : Program) : Program := .plus (.pair a b) .one
private def triple (a b c : Program) : Program := A a (A b (A c .zero))
private def oneSeed (p : Semisentence ℒₒᵣ 3) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' p)) : Program :=
  .call (binderFold 3) (.pair (.pair (.constant ⌜d.get⌝) (.constant ⌜(∀' ∀' ∀' p : Sentence ℒₒᵣ)⌝)) .arg)

def zeroState : Program := .call (oneSeed zeroM zeroPA) (triple .zero .zero .arg)
def zeroProof : Program := .fst zeroState

theorem zeroProof_primrec : Primrec (Native.run zeroProof) := Native.run_primrec _

private theorem subst_quote_slots {n m : Nat} (p : Semisentence ℒₒᵣ n)
    (w : Fin n → SyntacticSemiterm ℒₒᵣ m)
    (x : Bootstrapping.SemitermVec V ℒₒᵣ m 0)
    (y : Bootstrapping.SemitermVec V ℒₒᵣ n 0)
    (hw : ∀ i, (⌜w i⌝ : Bootstrapping.Semiterm V ℒₒᵣ m).subst x = y i) :
    (⌜(Rewriting.emb p : SyntacticSemiformula ℒₒᵣ n) ⇜ w⌝ : F V m).subst x = (⌜p⌝ : F V n).subst y := by
  rw [Semiformula.typed_quote_substs (V:=V) (L:=ℒₒᵣ) w (Rewriting.emb p),
    Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  exact congrArg (fun t : Bootstrapping.SemitermVec V ℒₒᵣ n 0 => (⌜p⌝ : F V n).subst t) (funext hw)


private theorem quote_closed_slots {n m : Nat} (p : Semisentence ℒₒᵣ n)
    (w : Fin n → ClosedSemiterm ℒₒᵣ m) :
    (⌜p ⇜ w⌝ : F V m) = (⌜((Rewriting.emb p : SyntacticSemiformula ℒₒᵣ n) ⇜
          (fun i => (Rew.emb (w i) : SyntacticSemiterm ℒₒᵣ m)))⌝ : F V m) := by
  rw [FirstOrder.Sentence.typed_quote_def (L:=ℒₒᵣ) (V:=V) (p ⇜ w)]
  apply congrArg (fun φ : SyntacticSemiformula ℒₒᵣ m => (⌜φ⌝ : F V m))
  change (Rew.emb (L:=ℒₒᵣ) ▹ (Rew.subst w ▹ p)) =
    Rew.subst (fun i => (Rew.emb (w i) : SyntacticSemiterm ℒₒᵣ m)) ▹
      (Rew.emb ▹ p)
  rw [←TransitiveRewriting.comp_app,←TransitiveRewriting.comp_app]
  apply FirstOrder.Semiformula.ext_rewAux'
  ext i
  · simp [Rew.comp_app]
  · exact Empty.elim i

private theorem subst_closed_slots {n m : Nat} (p : Semisentence ℒₒᵣ n)
    (w : Fin n → ClosedSemiterm ℒₒᵣ m)
    (x : Bootstrapping.SemitermVec V ℒₒᵣ m 0)
    (y : Bootstrapping.SemitermVec V ℒₒᵣ n 0)
    (hw : ∀ i, (⌜(Rew.emb (w i) : SyntacticSemiterm ℒₒᵣ m)⌝ :
        Bootstrapping.Semiterm V ℒₒᵣ m).subst x = y i) :
    (⌜p ⇜ w⌝ : F V m).subst x = (⌜p⌝ : F V n).subst y := by
  rw [quote_closed_slots]
  exact subst_quote_slots p _ x y hw

private theorem useMP_checked
    {p q : F V 0} {d t : V} (hd : Proof 0 (π₁ d) (π₂ d))
    (hf : π₂ d = (p ➝ q).val) (ht : Proof 0 t p.val) :
    Proof 0 (π₁ (mpState.eval ⟪d,t⟫)) q.val ∧ π₂ (mpState.eval ⟪d,t⟫) = q.val := by
  rw [Bootstrapping.Semiformula.imp_def p q] at hf
  exact (mpState_checked p.isSemiformula q.isSemiformula hf hd ht).symm

private theorem useMP_next {p q : F V 0} {d t : V}
    (hd : Proof 0 (π₁ d) (p ➝ q).val ∧ π₂ d = (p ➝ q).val)
    (ht : Proof 0 t p.val) :
    Proof 0 (π₁ (mpState.eval ⟪d,t⟫)) q.val ∧ π₂ (mpState.eval ⟪d,t⟫) = q.val :=
  useMP_checked (hd.2 ▸ hd.1) hd.2 ht



private theorem quotation (p : Semisentence ℒₒᵣ 3) :
    ((⌜(∀' ∀' ∀' p : Sentence ℒₒᵣ)⌝ : Nat):V) = (∀' ∀' ∀' (⌜p⌝ : F V 3)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' p : Sentence ℒₒᵣ)
  exact h.trans (by simp [FirstOrder.Sentence.quote_eq])

private theorem seeded (p : Semisentence ℒₒᵣ 3)
    (d : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' p)) (a b c : V) :
    let s := (oneSeed p d).eval (?[a,b,c]:V)
    Proof 0 (π₁ s) (π₂ s) ∧ π₂ s = ((⌜p⌝ : F V 3).subst ![SNum c,SNum b,SNum a]).val := by
  have hp : Prefix 3 (∀' ∀' ∀' (⌜p⌝ : F V 3)).val :=
    .succ (.succ (.succ (.zero (⌜p⌝ : F V 3).isSemiformula.isUFormula)))
  have hd : Proof 0 ((⌜d.get⌝ : Nat):V) (∀' ∀' ∀' (⌜p⌝ : F V 3)).val := by
    rw [proof_empty,←quotation p]
    have he := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' p : Sentence ℒₒᵣ)
    rw [he,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
    exact proof_of_quote_proof (V:=V) d.get
  simp only [oneSeed,Program.eval_call,Program.eval_pair,Program.eval_constant,Program.eval_arg,quotation]
  exact ⟨binderFold_checked (0:V) 3 _ _ _ hp hd,binderFold_three_target _ _ _ _ _⟩

private theorem zeroSemiterm :
    (𝕹 (0:V) : Bootstrapping.Semiterm V ℒₒᵣ 0) = SNum (0:V) := by
  apply Bootstrapping.Semiterm.ext
  simp [SNum,PropSnd.Definability.successorNumeral_zero]

private theorem oneSemiterm :
    (𝕹 (0:V) + 𝕹 (1:V) : Bootstrapping.Semiterm V ℒₒᵣ 0) = SNum (1:V) := by
  apply Bootstrapping.Semiterm.ext
  simp [SNum]
  calc
    _ = PropSnd.Definability.successorNumeral ((0:V)+1) := by
      rw [PropSnd.Definability.successorNumeral_succ,PropSnd.Definability.successorNumeral_zero]
    _ = _ := by rw [zero_add]


private theorem zero_literal (x : V) :
    ((⌜zeroM⌝ : F V 3).subst ![SNum x,SNum (0:V),SNum 0]) = termF 0 x 0 := by
  unfold zeroM termF
  exact subst_closed_slots termGraph
    (![(↑(0:Nat) : ClosedSemiterm ℒₒᵣ 3),#0,↑(0:Nat)])
    ![SNum x,SNum (0:V),SNum 0] ![SNum (0:V),SNum x,SNum 0]
    (by intro i; fin_cases i <;> simp [zeroSemiterm])

theorem zeroState_checked (x : V) :
    Proof 0 ((zeroProof).eval x) (termF 0 x 0).val ∧
      π₂ (zeroState.eval x) = (termF 0 x 0).val := by
  have h := seeded zeroM zeroPA (0:V) 0 x
  dsimp only at h
  have he := h.2.trans (congrArg (fun a : F V 0 => a.val) (zero_literal x))
  change _ = (termF 0 x 0).val at he
  have hd : Proof 0 (π₁ ((oneSeed zeroM zeroPA).eval (?[0,0,x]:V))) (termF 0 x 0).val := by
    rw [←he]
    exact h.1
  simpa only [zeroProof,zeroState,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,
    Program.eval_arg,Program.eval_zero,Program.eval_one,Program.eval_fst,←adjoin_def] using ⟨hd,he⟩

#print axioms zeroProof_primrec
#print axioms zeroState_checked

private theorem checkedState {p q : F V 0} {d t : V}
    (hd : Proof 0 (π₁ d) (π₂ d)) (hf : π₂ d = (p ➝ q).val) (ht : Proof 0 t p.val) :
    Proof 0 (π₁ (mpState.eval ⟪d,t⟫)) q.val ∧ π₂ (mpState.eval ⟪d,t⟫) = q.val := by
  rw [Bootstrapping.Semiformula.imp_def p q] at hf
  exact (mpState_checked p.isSemiformula q.isSemiformula hf hd ht).symm

private theorem checkedNext {p q : F V 0} {d t : V}
    (hd : Proof 0 (π₁ d) (p ➝ q).val ∧ π₂ d = (p ➝ q).val)
    (ht : Proof 0 t p.val) :
    Proof 0 (π₁ (mpState.eval ⟪d,t⟫)) q.val ∧ π₂ (mpState.eval ⟪d,t⟫) = q.val :=
  checkedState (hd.2 ▸ hd.1) hd.2 ht


private def stdS {n : Nat} (t : ClosedSemiterm ℒₒᵣ n) : ClosedSemiterm ℒₒᵣ n :=
   ‘!!t + 1’
private def twoStd {n : Nat} : ClosedSemiterm ℒₒᵣ n :=
  stdS (stdS ↑(0:Nat))
private def fourStd {n : Nat} : ClosedSemiterm ℒₒᵣ n := stdS (stdS twoStd)

private theorem tags_literal {n : Nat} (w : Bootstrapping.SemitermVec V ℒₒᵣ n 0) :
    (⌜(Rew.emb (twoStd (n:=n)) : SyntacticSemiterm ℒₒᵣ n)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ n).subst w = SNum (2:V) ∧
    (⌜(Rew.emb (fourStd (n:=n)) : SyntacticSemiterm ℒₒᵣ n)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ n).subst w = SNum (4:V) := by
  rw [←FirstOrder.Semiterm.empty_typed_quote_def (V:=V) twoStd,
      ←FirstOrder.Semiterm.empty_typed_quote_def (V:=V) fourStd]
  constructor <;> apply Bootstrapping.Semiterm.ext
  · have h1 : successorNumeral (1:V) = (𝟎 : V) ^+ (𝟏 : V) := by
      have h := successorNumeral_succ (0:V)
      simpa [successorNumeral_zero] using h
    simp [twoStd,stdS,SNum]
    rw [show (2:V) = 1+1 by norm_num,successorNumeral_succ,h1]
  · have h1 : successorNumeral (1:V) = (𝟎 : V) ^+ (𝟏 : V) := by
      have h := successorNumeral_succ (0:V)
      simpa [successorNumeral_zero] using h
    simp [fourStd,twoStd,stdS,SNum]
    rw [show (4:V) = 3+1 by norm_num,successorNumeral_succ,
      show (3:V) = 2+1 by norm_num,successorNumeral_succ,
      show (2:V) = 1+1 by norm_num,successorNumeral_succ,h1]

local notation "TG" => NativeLiteralMulAddGraph.graph
private def succM : Semisentence ℒₒᵣ 5 :=
  “!termGraph #2 #4 #3 → !TG #1 #3 !!fourStd !!twoStd →
      !TG #0 #2 !!fourStd !!twoStd → !termGraph #0 #4 #1”

private theorem succPA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' ∀' ∀' succM) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [succM,models_iff]
  intro x t u r s h ht hs
  have h₀ : (fun i => Semiterm.val (standardModel M) ![s,r,u,t,x] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 5),#4,#3] i)) = ![u,x,t] := by
    funext i; fin_cases i <;> rfl
  have h₁ : (fun i => Semiterm.val (standardModel M) ![s,r,u,t,x] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 5),#3,fourStd,twoStd] i)) = ![r,t,4,2] := by
    funext i; fin_cases i <;> simp [fourStd,twoStd,stdS,standardModel] <;> norm_num
  have h₂ : (fun i => Semiterm.val (standardModel M) ![s,r,u,t,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 5),#2,fourStd,twoStd] i)) = ![s,u,4,2] := by
    funext i; fin_cases i <;> simp [fourStd,twoStd,stdS,standardModel] <;> norm_num
  have h₃ : (fun i => Semiterm.val (standardModel M) ![s,r,u,t,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 5),#4,#1] i)) = ![s,x,r] := by
    funext i; fin_cases i <;> rfl
  rw [h₀] at h
  rw [h₁] at ht
  rw [h₂] at hs
  rw [h₃]
  have hu := (termGraph_read u x t).mp h
  have hr : r = succ t := (NativeLiteralMulAddGraph.graph_read r t 4 2).mp ht
  have hS : s = succ u := (NativeLiteralMulAddGraph.graph_read s u 4 2).mp hs
  apply (termGraph_read s x r).mpr
  rw [hr,sub_succ,←hu]
  exact hS

private def five (a b c d e : Program) : Program := A a (A b (A c (A d (A e .zero))))
private def mulAdd2 (p : Program) : Program :=
  .call NativeLiteralMulAddGraph.mulAddProof (.pair p (.pair (.constant 4) (.constant 2)))

private def term0P (x t : Program) : Program :=
  Program.replaceTerm x .zero t

private def succTag (t : Program) : Program := Program.succTerm t

private theorem succTag_exact (t : Program) (e : V) :
    (succTag t).eval e = succ (t.eval e) := by
  simp [succTag,Program.succTerm,Program.tag,succ]

private def succSeed : Program :=
  let x := Program.fst .arg
  let t := Program.snd .arg
  let u := term0P x t
  .call (binderFold 5) (.pair (.pair (.constant ⌜succPA.get⌝)
    (.constant ⌜(∀' ∀' ∀' ∀' ∀' succM : Sentence ℒₒᵣ)⌝)) (five x t u (succTag t) (succTag u)))

def succState : Program :=
  let x := Program.fst .arg
  let t := Program.fst (.snd .arg)
  let d := Program.snd (.snd .arg)
  let u := term0P x t
  .call mpState (.pair (.call mpState (.pair (.call mpState (.pair (.call succSeed (.pair x t)) d))
      (mulAdd2 t))) (mulAdd2 u))

theorem succState_primrec : Primrec (Native.run succState) := Native.run_primrec _



private theorem tagLiteral {n : Nat} (w : Bootstrapping.SemitermVec V ℒₒᵣ n 0)
    (a b : ClosedSemiterm ℒₒᵣ n) (t : V)
    (ha : (⌜(Rew.emb a : SyntacticSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).subst w = SNum (succ t))
    (hb : (⌜(Rew.emb b : SyntacticSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).subst w = SNum t) :
    (⌜TG ⇜ ![a,b,fourStd,twoStd]⌝ : F V n).subst w =
      NativeLiteralMulAddGraph.targetF t 4 2 := by
  unfold NativeLiteralMulAddGraph.targetF
  apply subst_closed_slots TG
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact (tags_literal w).2
  · exact (tags_literal w).1

private theorem succLiteral (x t u : V) :
    ((⌜succM⌝ : F V 5).subst ![SNum (succ u),SNum (succ t),SNum u,SNum t,SNum x]) =
      (termF u x t ➝ NativeLiteralMulAddGraph.targetF t 4 2 ➝
       NativeLiteralMulAddGraph.targetF u 4 2 ➝ termF (succ u) x (succ t)) := by
  simp [succM,termF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 :=
     ![SNum (succ u),SNum (succ t),SNum u,SNum t,SNum x]
  refine ⟨?_,?_,?_,?_⟩
  · exact subst_closed_slots termGraph ![(#2 : ClosedSemiterm ℒₒᵣ 5),#4,#3] w
      ![SNum u,SNum x,SNum t] (by intro i; fin_cases i <;> simp [w])
  · exact tagLiteral w #1 #3 t (by simp [w]) (by simp [w])
  · exact tagLiteral w #0 #2 u (by simp [w]) (by simp [w])
  · exact subst_closed_slots termGraph ![(#0 : ClosedSemiterm ℒₒᵣ 5),#4,#1] w
      ![SNum (succ u),SNum x,SNum (succ t)] (by intro i; fin_cases i <;> simp [w])

private theorem succQuote :
    ((⌜(∀' ∀' ∀' ∀' ∀' succM : Sentence ℒₒᵣ)⌝ : Nat):V) =
      (∀' ∀' ∀' ∀' ∀' (⌜succM⌝ : F V 5)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V)
    (∀' ∀' ∀' ∀' ∀' succM : Sentence ℒₒᵣ)
  exact h.trans (by simp [FirstOrder.Sentence.quote_eq])

private theorem succSeed_checked (x t : V) :
    let u := replaceTerm x 0 t
    let s := succSeed.eval ⟪x,t⟫
    Proof 0 (π₁ s) (π₂ s) ∧
      π₂ s = ((⌜succM⌝ : F V 5).subst ![SNum (succ u),SNum (succ t),SNum u,SNum t,SNum x]).val := by
  have hD : Proof 0 ((⌜succPA.get⌝ : Nat):V) (∀' ∀' ∀' ∀' ∀' (⌜succM⌝ : F V 5)).val := by
    rw [proof_empty,←succQuote,
      FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' ∀' ∀' succM : Sentence ℒₒᵣ),
      coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
    exact proof_of_quote_proof (V:=V) succPA.get
  have hP : Prefix 5 (∀' ∀' ∀' ∀' ∀' (⌜succM⌝ : F V 5)).val :=
    .succ (.succ (.succ (.succ (.succ (.zero (⌜succM⌝ : F V 5).isSemiformula.isUFormula)))))
  simp only [succSeed,term0P,succTag_exact,five,A,Program.eval_call,Program.eval_pair,Program.eval_constant,
    Program.eval_fst,Program.eval_snd,Program.eval_plus,Program.eval_one,Program.eval_zero,
    Program.eval_arg,pi₁_pair,pi₂_pair,←adjoin_def,succQuote,interp_replaceT]
  exact ⟨binderFold_checked (0:V) 5 _ _ _ hP hD,binderFold_five_target _ _ _ _ _ _ _⟩

theorem succState_checked (x t d : V)
    (h : Proof 0 d (termF (replaceTerm x 0 t) x t).val) :
    Proof 0 (π₁ (succState.eval ⟪x,t,d⟫)) (termF (replaceTerm x 0 (succ t)) x (succ t)).val ∧
      π₂ (succState.eval ⟪x,t,d⟫) = (termF (replaceTerm x 0 (succ t)) x (succ t)).val := by
  let u := replaceTerm x 0 t
  let p : F V 0 := termF u x t
  let q : F V 0 := NativeLiteralMulAddGraph.targetF t 4 2
  let r : F V 0 := NativeLiteralMulAddGraph.targetF u 4 2
  let s : F V 0 := termF (succ u) x (succ t)
  have hs := succSeed_checked x t
  dsimp only at hs
  have hLiter : ((⌜succM⌝ : F V 5).subst
      ![SNum (succ u),SNum (succ t),SNum u,SNum t,SNum x]) = (p ➝ q ➝ r ➝ s) :=
    succLiteral x t u
  have he : π₂ (succSeed.eval ⟪x,t⟫) = (p ➝ q ➝ r ➝ s).val := by
    exact hs.2.trans (congrArg (fun a : F V 0 => a.val) hLiter)
  have hc := checkedState (p:=p) (q:=q ➝ r ➝ s) hs.1 he h
  have ht := checkedNext (p:=q) (q:=r ➝ s) hc (NativeLiteralMulAddGraph.mulAddProof_checked t 4 2)
  have hu := checkedNext (p:=r) (q:=s) ht (NativeLiteralMulAddGraph.mulAddProof_checked u 4 2)
  have hex : succState.eval ⟪x,t,d⟫ =
      mpState.eval ⟪mpState.eval ⟪mpState.eval ⟪succSeed.eval ⟪x,t⟫,d⟫,
          NativeLiteralMulAddGraph.mulAddProof.eval ⟪t,4,2⟫⟫,
          NativeLiteralMulAddGraph.mulAddProof.eval ⟪u,4,2⟫⟫ := by
    simp only [succState,term0P,mulAdd2,Program.eval_call,Program.eval_pair,Program.eval_fst,
      Program.eval_snd,Program.eval_arg,Program.eval_constant,Program.eval_zero,pi₁_pair,pi₂_pair,
      Nat.cast_ofNat,interp_replaceT,u]
  rw [hex,sub_succ]
  exact hu

#print axioms succState_primrec
#print axioms succState_checked


private def termRow : Program :=
  let k := Program.k
  let x := Program.par
  let data := Program.minus k .one
  let p := Program.quot data (.constant 4)
  let r := Program.modulo data (.constant 4)
  let prev := Program.fst (.entry Program.acc p)
  .condEq k .zero (.call zeroState x)
    (.condEq r .one (.call succState (.pair x (.pair p prev))) .zero)

def termState : Program := Program.byCode termRow (.snd .arg) (.fst .arg)
def termProof : Program := .fst termState

theorem termProof_primrec : Primrec (Native.run termProof) := Native.run_primrec _

private theorem termRow_eq (x t : V) :
    termState.eval ⟪x,t⟫ = termRow.eval ⟪t,⟪Program.tab termRow t x,x⟫⟫ := by
  unfold termState
  simp only [Program.eval_below,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]

private theorem termState_zero (x : V) : termState.eval ⟪x,0⟫ = zeroState.eval x := by
  rw [termRow_eq]
  simp [termRow,Program.k,Program.par]

private theorem termState_succ (x t : V) :
    termState.eval ⟪x,succ t⟫ = succState.eval ⟪x,t,π₁ (termState.eval ⟪x,t⟫)⟫ := by
  have ht : t < succ t := tag_lt t 2 (by decide)
  have hP : succ t - 1 = t*4+1 := by simpa using pred_tag t 1
  have hD : (succ t - 1)/4 = t := by rw [hP]; simpa using tag_div t 1 (by decide)
  have hM : (succ t - 1)%4 = (1:V) := by rw [hP]; simp
  have hread : (Program.tab termRow (succ t) x).[t] = termState.eval ⟪x,t⟫ := by
    rw [Program.tab_entry _ _ _ _ ht,termRow_eq]
  rw [termRow_eq]
  generalize Program.tab termRow (succ t) x = H at hread ⊢
  simp [termRow,Program.k,Program.par,Program.acc,ne_of_gt ((zero_le t).trans_lt ht),hD,hM,hread]

private def termTargetProgram : Program :=
  let p := Program.fst .arg
  let q := Program.fst (.snd .arg)
  let r := Program.snd (.snd .arg)
  .snd (.call (binderFold 3) (.pair (.pair .zero (.constant ⌜(∀' ∀' ∀' termGraph : Sentence ℒₒᵣ)⌝))
    (triple r q p)))

private theorem termTarget_exact (z x t : V) :
    termTargetProgram.eval ⟪z,x,t⟫ = (termF z x t).val := by
  simp only [termTargetProgram,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_one,Program.eval_zero,
    Program.eval_constant,pi₁_pair,pi₂_pair,←adjoin_def,quotation,binderFold_three_target]
  rfl

private def numTarget : Program :=
   .call termTargetProgram (.pair (Program.num (.snd .arg)) (.pair (.fst .arg) (Program.num (.snd .arg))))

private theorem numTarget_exact (x n : V) :
    numTarget.eval ⟪x,n⟫ = (termF (num n) x (num n)).val := by
  simp only [numTarget,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,interp_num,termTarget_exact]

/-- The first genuinely recursive path through the dispatcher: native proofs
for literal successor numerals of arbitrary model-internal length. -/
theorem numeralState_checked (x n : V) :
    Proof 0 (termProof.eval ⟪x,num n⟫) (termF (num n) x (num n)).val ∧
      π₂ (termState.eval ⟪x,num n⟫) = (termF (num n) x (num n)).val := by
  suffices h : ∀ k : V, (𝗣𝗔 : ArithmeticTheory).Proof (termProof.eval ⟪x,num k⟫) (numTarget.eval ⟪x,k⟫) ∧
      π₂ (termState.eval ⟪x,num k⟫) = numTarget.eval ⟪x,k⟫ by
    have hh := h n
    rw [numTarget_exact] at hh
    exact ⟨(proof_empty _ _).mpr hh.1,hh.2⟩
  apply paInd
  · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ
       ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
    arith_def
  · rw [numTarget_exact,show num (0:V) = 0 by simp [Code.num]]
    have h := zeroState_checked x
    change (𝗣𝗔 : ArithmeticTheory).Proof (π₁ (termState.eval ⟪x,0⟫)) _ ∧ _
    rw [termState_zero]
    exact ⟨(proof_empty _ _).mp h.1,h.2⟩
  · intro k ih
    rw [numTarget_exact] at ih ⊢
    have h : Proof 0 (π₁ (termState.eval ⟪x,num k⟫)) (termF (replaceTerm x 0 (num k)) x (num k)).val := by
      rw [sub_num]
      exact (proof_empty _ _).mpr ih.1
    have hnext := succState_checked x (num k) _ h
    have hn : num (k+1) = succ (num k) := by simp [Code.num,shift_succ]
    rw [←hn,sub_num] at hnext
    change (𝗣𝗔 : ArithmeticTheory).Proof (π₁ (termState.eval ⟪x,num (k+1)⟫)) _ ∧ _
    have hr : termState.eval ⟪x,num (k+1)⟫ =
        succState.eval ⟪x,num k,π₁ (termState.eval ⟪x,num k⟫)⟫ := by
      rw [hn,termState_succ]
    rw [←hr] at hnext
    exact ⟨(proof_empty _ _).mp hnext.1,hnext.2⟩

#print axioms termProof_primrec
#print axioms numeralState_checked

private def groundCellM : Semisentence ℒₒᵣ 3 :=
  “!(NativeSentenceBounded.cell) #0 0”

private theorem groundCellPA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' groundCellM) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [groundCellM,models_iff]
  intro a b x
  have hv : (fun i => Semiterm.val (standardModel M) ![x,b,a] Empty.elim
      (![(#0 : ClosedSemiterm ℒₒᵣ 3),↑(0:Nat)] i)) = ![x,0] := by
    funext i; fin_cases i <;> simp [standardModel]
  rw [hv]
  have h0 : eqn (0:M) 0 = 0 := by simp [eqn,pair]
  have h := sub_eqn x (0:M) (0:M) (0:M)
  rw [Code.sub_zero,h0] at h
  exact (NativeSentenceBounded.cell_eval _ _).mpr h

def groundCellState : Program :=
  .call (oneSeed groundCellM groundCellPA) (triple .zero .zero .arg)

def groundCellProof : Program := .fst groundCellState

def cellTargetF (x f : V) : F V 0 :=
  (⌜NativeSentenceBounded.cell⌝ : F V 2).subst ![SNum x,SNum f]

theorem groundCellProof_primrec : Primrec (Native.run groundCellProof) := Native.run_primrec _

private theorem groundCell_literal (x : V) :
    ((⌜groundCellM⌝ : F V 3).subst ![SNum x,SNum (0:V),SNum 0]) = cellTargetF x 0 := by
  unfold groundCellM cellTargetF
  exact subst_closed_slots NativeSentenceBounded.cell
    (![(#0 : ClosedSemiterm ℒₒᵣ 3),↑(0:Nat)])
    ![SNum x,SNum (0:V),SNum 0] ![SNum x,SNum (0:V)]
      (by intro i; fin_cases i <;> simp [zeroSemiterm])

theorem groundCellState_checked (x : V) :
    Proof 0 (groundCellProof.eval x) (cellTargetF x 0).val ∧
      π₂ (groundCellState.eval x) = (cellTargetF x 0).val := by
  have h := seeded groundCellM groundCellPA (0:V) 0 x
  dsimp only at h
  have he := h.2.trans (congrArg (fun a : F V 0 => a.val) (groundCell_literal x))
  change _ = (cellTargetF x 0).val at he
  have hd : Proof 0 (π₁ ((oneSeed groundCellM groundCellPA).eval (?[0,0,x]:V))) (cellTargetF x 0).val := by
    rw [←he]
    exact h.1
  simpa only [groundCellProof,groundCellState,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,
    Program.eval_arg,Program.eval_zero,Program.eval_one,Program.eval_fst,←adjoin_def] using ⟨hd,he⟩

#print axioms groundCellProof_primrec
#print axioms groundCellState_checked


private def oneStd {n : Nat} : ClosedSemiterm ℒₒᵣ n := stdS ↑(0:Nat)

private theorem oneTag_literal {n : Nat} (w : Bootstrapping.SemitermVec V ℒₒᵣ n 0) :
    (⌜(Rew.emb (oneStd (n:=n)) : SyntacticSemiterm ℒₒᵣ n)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ n).subst w = SNum (1:V) := by
  rw [←FirstOrder.Semiterm.empty_typed_quote_def (V:=V) oneStd]
  apply Bootstrapping.Semiterm.ext
  have h := successorNumeral_succ (0:V)
  simpa [oneStd,stdS,SNum,successorNumeral_zero] using h.symm

private def negateM : Semisentence ℒₒᵣ 3 :=
  “!(NativeSentenceBounded.cell) #2 #1 → !TG #0 #1 !!fourStd !!oneStd →
      !(NativeSentenceBounded.cell) #2 #0”

private theorem negatePA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' negateM) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [negateM,models_iff]
  intro x p f h ht
  have h₀ : (fun i => Semiterm.val (standardModel M) ![f,p,x] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3),#1] i)) = ![x,p] := by
    funext i; fin_cases i <;> rfl
  have h₁ : (fun i => Semiterm.val (standardModel M) ![f,p,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),#1,fourStd,oneStd] i)) = ![f,p,4,1] := by
    funext i; fin_cases i <;> simp [fourStd,twoStd,oneStd,stdS,standardModel]; norm_num
  have h₂ : (fun i => Semiterm.val (standardModel M) ![f,p,x] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3),#0] i)) = ![x,f] := by
    funext i; fin_cases i <;> rfl
  rw [h₀] at h
  rw [h₁] at ht
  rw [h₂]
  have he := (NativeSentenceBounded.cell_eval x p).mp h
  have hf : f = neg p := (NativeLiteralMulAddGraph.graph_read f p 4 1).mp ht
  apply (NativeSentenceBounded.cell_eval x f).mpr
  rw [hf,Code.sub_neg,he]

private def negSeed : Program :=
  let x := Program.fst .arg
  let p := Program.snd .arg
  .call (oneSeed negateM negatePA) (triple x p (.neg p))

def negateState : Program :=
  let x := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let d := Program.snd (.snd .arg)
  let s := .call mpState (.pair (.call negSeed (.pair x p)) d)
  .call mpState (.pair s (.call NativeLiteralMulAddGraph.mulAddProof
    (.pair p (.pair (.constant 4) .one))))

theorem negateState_primrec : Primrec (Native.run negateState) := Native.run_primrec _

private theorem negateLiteral (x p : V) :
    ((⌜negateM⌝ : F V 3).subst ![SNum (neg p),SNum p,SNum x]) =
      (cellTargetF x p ➝ NativeLiteralMulAddGraph.targetF p 4 1 ➝ cellTargetF x (neg p)) := by
  simp [negateM,cellTargetF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 := ![SNum (neg p),SNum p,SNum x]
  refine ⟨?_,?_,?_⟩
  · exact subst_closed_slots NativeSentenceBounded.cell ![(#2 : ClosedSemiterm ℒₒᵣ 3),#1]
      w ![SNum x,SNum p] (by intro i; fin_cases i <;> simp [w])
  · unfold NativeLiteralMulAddGraph.targetF
    have hm := subst_closed_slots TG ![(#0 : ClosedSemiterm ℒₒᵣ 3),#1,fourStd,oneStd]
      w ![SNum (neg p),SNum p,SNum (4:V),SNum (1:V)]
        (by intro i; fin_cases i
            · simp [w]
            · simp [w]
            · exact (tags_literal w).2
            · exact oneTag_literal w)
    exact hm
  · exact subst_closed_slots NativeSentenceBounded.cell ![(#2 : ClosedSemiterm ℒₒᵣ 3),#0]
      w ![SNum x,SNum (neg p)] (by intro i; fin_cases i <;> simp [w])

theorem negateState_checked (x p d : V) (h : Proof 0 d (cellTargetF x p).val) :
    Proof 0 (π₁ (negateState.eval ⟪x,p,d⟫)) (cellTargetF x (neg p)).val ∧
      π₂ (negateState.eval ⟪x,p,d⟫) = (cellTargetF x (neg p)).val := by
  let a : F V 0 := cellTargetF x p
  let b : F V 0 := NativeLiteralMulAddGraph.targetF p 4 1
  let c : F V 0 := cellTargetF x (neg p)
  have hseed : negSeed.eval ⟪x,p⟫ = (oneSeed negateM negatePA).eval (?[x,p,neg p]:V) := by
    simp only [negSeed,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,Program.eval_fst,
      Program.eval_snd,Program.eval_arg,Program.eval_zero,Program.eval_one,pi₁_pair,pi₂_pair,
      ←adjoin_def,interp_neg]
  have hs := seeded negateM negatePA x p (neg p)
  dsimp only at hs
  rw [←hseed] at hs
  have hl : ((⌜negateM⌝ : F V 3).subst ![SNum (neg p),SNum p,SNum x]) = (a ➝ b ➝ c) :=
    negateLiteral x p
  have he : π₂ (negSeed.eval ⟪x,p⟫) = (a ➝ b ➝ c).val :=
    hs.2.trans (congrArg (fun z : F V 0 => z.val) hl)
  have hi := checkedState (p:=a) (q:=b ➝ c) hs.1 he h
  have hh := checkedNext (p:=b) (q:=c) hi (NativeLiteralMulAddGraph.mulAddProof_checked p 4 1)
  simpa only [negateState,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_constant,Program.eval_one,pi₁_pair,pi₂_pair,Nat.cast_ofNat,c] using hh

#print axioms negateState_primrec
#print axioms negateState_checked


private def formulaRow : Program :=
  let k := Program.k
  let x := Program.par
  let p := Program.quot k (.constant 4)
  let r := Program.modulo k (.constant 4)
  let d := Program.fst (.entry Program.acc p)
  .condEq k .zero (.call groundCellState x)
    (.condEq r .one (.call negateState (.pair x (.pair p d))) .zero)

def formulaState : Program := Program.byCode formulaRow (.snd .arg) (.fst .arg)
def cellProof : Program := .fst formulaState

private theorem formulaState_row (x f : V) :
    formulaState.eval ⟪x,f⟫ = formulaRow.eval ⟪f,⟪Program.tab formulaRow f x,x⟫⟫ := by
  unfold formulaState
  simp only [Program.eval_below,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]

private theorem formulaState_zero (x : V) :
    formulaState.eval ⟪x,0⟫ = groundCellState.eval x := by
  rw [formulaState_row]
  simp [formulaRow,Program.k,Program.par]

private theorem formulaState_neg (x p : V) :
    formulaState.eval ⟪x,neg p⟫ = negateState.eval ⟪x,p,π₁ (formulaState.eval ⟪x,p⟫)⟫ := by
  have hlt : p < neg p := by simpa [Code.neg] using tag_lt p 1 (by decide)
  have hread : (Program.tab formulaRow (neg p) x).[p] = formulaState.eval ⟪x,p⟫ := by
    rw [Program.tab_entry _ _ _ _ hlt,formulaState_row]
  rw [formulaState_row]
  generalize Program.tab formulaRow (neg p) x = H at hread ⊢
  have hd : neg p / 4 = p := by simpa [Code.neg] using tag_div p 1 (by decide)
  have hm : neg p % 4 = (1:V) := by simp [Code.neg]
  simp [formulaRow,Program.k,Program.par,Program.acc,ne_of_gt ((zero_le p).trans_lt hlt),hd,hm,hread]

private def iterNegP : Program := .recN .zero (.neg Program.acc)
def iterNeg (n : V) : V := iterNegP.eval ⟪n,0⟫

private theorem iterNeg_zero : iterNeg (0:V) = 0 := by simp [iterNeg,iterNegP]
private theorem iterNeg_succ (n : V) : iterNeg (n+1) = neg (iterNeg n) := by
  unfold iterNeg iterNegP
  rw [Program.eval_rec_succ]
  simp [Program.acc]

private def cellTargetProgram : Program :=
  let x := Program.fst .arg
  let p := Program.snd .arg
  let m : Semisentence ℒₒᵣ 3 := “!(NativeSentenceBounded.cell) #1 #0”
  .snd (.call (binderFold 3) (.pair (.pair .zero (.constant ⌜(∀' ∀' ∀' m : Sentence ℒₒᵣ)⌝))
    (triple .zero x p)))

private theorem cellTarget_exact (x f : V) :
    cellTargetProgram.eval ⟪x,f⟫ = (cellTargetF x f).val := by
  simp only [cellTargetProgram,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_one,Program.eval_zero,
    Program.eval_constant,pi₁_pair,pi₂_pair,←adjoin_def,quotation,binderFold_three_target]
  exact congrArg (fun z : F V 0 => z.val)
    (subst_closed_slots NativeSentenceBounded.cell ![(#1 : ClosedSemiterm ℒₒᵣ 3),#0]
      ![SNum f,SNum x,SNum (0:V)] ![SNum x,SNum f] (by intro i; fin_cases i <;> simp))

theorem cellProof_primrec : Primrec (Native.run cellProof) := Native.run_primrec _

private def iterWrap (p : Program) : Program :=
  .call p (.pair (.fst .arg) (.call iterNegP (.pair (.snd .arg) .zero)))

private theorem iterWrap_exact (p : Program) (x n : V) :
    (iterWrap p).eval ⟪x,n⟫ = p.eval ⟪x,iterNeg n⟫ := by
  simp only [iterWrap,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_zero,pi₁_pair,pi₂_pair,iterNeg]

private theorem arith_iter (p q : Program) (x : V)
    (hz : (𝗣𝗔 : ArithmeticTheory).Proof (p.eval ⟪x,0⟫) (q.eval ⟪x,0⟫))
    (hs : ∀ k : V, (𝗣𝗔 : ArithmeticTheory).Proof (p.eval ⟪x,k⟫) (q.eval ⟪x,k⟫) →
      (𝗣𝗔 : ArithmeticTheory).Proof (p.eval ⟪x,k+1⟫) (q.eval ⟪x,k+1⟫)) :
    ∀ k : V, (𝗣𝗔 : ArithmeticTheory).Proof (p.eval ⟪x,k⟫) (q.eval ⟪x,k⟫) := by
  apply paInd
  · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
    arith_def
  · exact hz
  · exact hs

/-- A native checked replacement cell proof at every internal depth of the
old negation constructor, starting at the exact equality leaf. -/
theorem closedNegationCell_checked (x n : V) :
    Proof 0 (cellProof.eval ⟪x,iterNeg n⟫) (cellTargetF x (iterNeg n)).val := by
  apply (proof_empty _ _).mpr
  have hz : (𝗣𝗔 : ArithmeticTheory).Proof ((iterWrap cellProof).eval ⟪x,0⟫)
      ((iterWrap cellTargetProgram).eval ⟪x,0⟫) := by
    rw [iterWrap_exact,iterWrap_exact,iterNeg_zero,cellTarget_exact]
    change (𝗣𝗔 : ArithmeticTheory).Proof (π₁ (formulaState.eval ⟪x,0⟫)) _
    rw [formulaState_zero]
    exact (proof_empty _ _).mp (groundCellState_checked x).1
  have hs (k : V)
      (h : (𝗣𝗔 : ArithmeticTheory).Proof ((iterWrap cellProof).eval ⟪x,k⟫)
        ((iterWrap cellTargetProgram).eval ⟪x,k⟫)) :
      (𝗣𝗔 : ArithmeticTheory).Proof ((iterWrap cellProof).eval ⟪x,k+1⟫)
        ((iterWrap cellTargetProgram).eval ⟪x,k+1⟫) := by
    rw [iterWrap_exact,iterWrap_exact,cellTarget_exact] at h ⊢
    have hi : Proof 0 (π₁ (formulaState.eval ⟪x,iterNeg k⟫)) (cellTargetF x (iterNeg k)).val :=
      (proof_empty _ _).mpr h
    have hh := negateState_checked x (iterNeg k) (π₁ (formulaState.eval ⟪x,iterNeg k⟫)) hi
    change (𝗣𝗔 : ArithmeticTheory).Proof (π₁ (formulaState.eval ⟪x,iterNeg (k+1)⟫)) _
    rw [iterNeg_succ,formulaState_neg]
    exact (proof_empty _ _).mp hh.1
  have h := arith_iter (iterWrap cellProof) (iterWrap cellTargetProgram) x hz hs n
  rw [iterWrap_exact,iterWrap_exact,cellTarget_exact] at h
  exact h

#print axioms closedNegationCell_checked
#print axioms cellProof_primrec


private def threeStd {n : Nat} : ClosedSemiterm ℒₒᵣ n := stdS twoStd

private theorem threeTag_literal {n : Nat} (w : Bootstrapping.SemitermVec V ℒₒᵣ n 0) :
    (⌜(Rew.emb (threeStd (n:=n)) : SyntacticSemiterm ℒₒᵣ n)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ n).subst w = SNum (3:V) := by
  rw [←FirstOrder.Semiterm.empty_typed_quote_def (V:=V) threeStd]
  apply Bootstrapping.Semiterm.ext
  have h1 : successorNumeral (1:V) = (𝟎 : V) ^+ (𝟏 : V) := by
    have h := successorNumeral_succ (0:V)
    simpa [successorNumeral_zero] using h
  simp [threeStd,twoStd,stdS,SNum]
  rw [show (3:V) = 2+1 by norm_num,successorNumeral_succ,
    show (2:V) = 1+1 by norm_num,successorNumeral_succ,h1]

local notation "PG" => NativeLiteralPairProof.graph

private def boundM : Semisentence ℒₒᵣ 4 :=
  “!PG #1 #3 #2 → !TG #0 #1 !!fourStd !!threeStd →
      !(NativeSentenceBounded.cell) #3 #0”

private theorem boundPA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' ∀' boundM) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [boundM,models_iff]
  intro x p a f h ht
  have h₀ : (fun i => Semiterm.val (standardModel M) ![f,a,p,x] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 4),#3,#2] i)) = ![a,x,p] := by
    funext i; fin_cases i <;> rfl
  have h₁ : (fun i => Semiterm.val (standardModel M) ![f,a,p,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 4),#1,fourStd,threeStd] i)) = ![f,a,4,3] := by
    funext i; fin_cases i <;> simp [fourStd,threeStd,twoStd,stdS,standardModel]
    all_goals first | exact_mod_cast (by decide : (1:Nat)+1+1=3) | exact_mod_cast (by decide : (1:Nat)+1+1+1=4)
  have h₂ : (fun i => Semiterm.val (standardModel M) ![f,a,p,x] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4),#0] i)) = ![x,f] := by
    funext i; fin_cases i <;> rfl
  rw [h₀] at h
  rw [h₁] at ht
  rw [h₂]
  have he : a = ⟪x,p⟫ := pair_defined.iff.mp ((normalFormula_eval _ _).mp h)
  have hf : f = allQ x p := by
    rw [(NativeLiteralMulAddGraph.graph_read f a 4 3).mp ht,he,allQ]
  apply (NativeSentenceBounded.cell_eval x f).mpr
  rw [hf,Code.sub_allQ,if_pos rfl]

private theorem allQCode_exact (y p : Program) (e : V) :
    (Program.allQ y p).eval e = allQ (y.eval e) (p.eval e) := by
  simp [Program.allQ,Program.tag,allQ]

private def four (a b c d : Program) : Program := A a (A b (A c (A d .zero)))
private def boundSeed : Program :=
  let x := Program.fst .arg
  let p := Program.snd .arg
  let a := .pair x p
  .call (binderFold 4) (.pair
     (.pair (.constant ⌜boundPA.get⌝) (.constant ⌜(∀' ∀' ∀' ∀' boundM : Sentence ℒₒᵣ)⌝))
     (four x p a (.allQ x p)))

def boundState : Program :=
  let s := .call mpState (.pair (.call boundSeed .arg) (.call NativeLiteralPairProof.pairProof .arg))
  .call mpState (.pair s (.call NativeLiteralMulAddGraph.mulAddProof
    (.pair .arg (.pair (.constant 4) (.constant 3)))))

def boundProof : Program := .fst boundState

theorem boundProof_primrec : Primrec (Native.run boundProof) := Native.run_primrec _

private theorem boundLiteral (x p : V) :
    ((⌜boundM⌝ : F V 4).subst ![SNum (allQ x p),SNum ⟪x,p⟫,SNum p,SNum x]) =
      (NativeLiteralPairProof.targetF x p ➝ NativeLiteralMulAddGraph.targetF ⟪x,p⟫ 4 3 ➝
        cellTargetF x (allQ x p)) := by
  simp [boundM,cellTargetF,NativeLiteralPairProof.targetF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![SNum (allQ x p),SNum ⟪x,p⟫,SNum p,SNum x]
  refine ⟨?_,?_,?_⟩
  · exact subst_closed_slots PG ![(#1 : ClosedSemiterm ℒₒᵣ 4),#3,#2] w
      ![SNum ⟪x,p⟫,SNum x,SNum p] (by intro i; fin_cases i <;> simp [w])
  · unfold NativeLiteralMulAddGraph.targetF
    exact subst_closed_slots TG ![(#0 : ClosedSemiterm ℒₒᵣ 4),#1,fourStd,threeStd] w
      ![SNum (allQ x p),SNum ⟪x,p⟫,SNum (4:V),SNum (3:V)]
        (by intro i; fin_cases i
            · simp [w]
            · simp [w]
            · exact (tags_literal w).2
            · exact threeTag_literal w)
  · exact subst_closed_slots NativeSentenceBounded.cell ![(#3 : ClosedSemiterm ℒₒᵣ 4),#0] w
      ![SNum x,SNum (allQ x p)] (by intro i; fin_cases i <;> simp [w])

private theorem boundQuote :
    ((⌜(∀' ∀' ∀' ∀' boundM : Sentence ℒₒᵣ)⌝ : Nat):V) =
      (∀' ∀' ∀' ∀' (⌜boundM⌝ : F V 4)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V)
    (∀' ∀' ∀' ∀' boundM : Sentence ℒₒᵣ)
  exact h.trans (by simp [FirstOrder.Sentence.quote_eq])

private theorem boundSeed_checked (x p : V) :
    let s := boundSeed.eval ⟪x,p⟫
    Proof 0 (π₁ s) (π₂ s) ∧
      π₂ s = ((⌜boundM⌝ : F V 4).subst ![SNum (allQ x p),SNum ⟪x,p⟫,SNum p,SNum x]).val := by
  have hD : Proof 0 ((⌜boundPA.get⌝ : Nat):V) (∀' ∀' ∀' ∀' (⌜boundM⌝ : F V 4)).val := by
    rw [proof_empty,←boundQuote,
      FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' ∀' boundM : Sentence ℒₒᵣ),
      coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
    exact proof_of_quote_proof (V:=V) boundPA.get
  have hP : Prefix 4 (∀' ∀' ∀' ∀' (⌜boundM⌝ : F V 4)).val :=
    .succ (.succ (.succ (.succ (.zero (⌜boundM⌝ : F V 4).isSemiformula.isUFormula))))
  simp only [boundSeed,four,A,Program.eval_call,Program.eval_pair,Program.eval_constant,
    Program.eval_fst,Program.eval_snd,Program.eval_plus,Program.eval_one,Program.eval_zero,
    Program.eval_arg,pi₁_pair,pi₂_pair,←adjoin_def,boundQuote,allQCode_exact]
  exact ⟨binderFold_checked (0:V) 4 _ _ _ hP hD,binderFold_four_target _ _ _ _ _ _⟩

/-- Certifies literal fixedness under a binder of the replaced variable.
The body p is arbitrary, with no occurrence/fixedness premise. -/
theorem boundState_checked (x p : V) :
    Proof 0 (boundProof.eval ⟪x,p⟫) (cellTargetF x (allQ x p)).val ∧
      π₂ (boundState.eval ⟪x,p⟫) = (cellTargetF x (allQ x p)).val := by
  let a : F V 0 := NativeLiteralPairProof.targetF x p
  let b : F V 0 := NativeLiteralMulAddGraph.targetF ⟪x,p⟫ 4 3
  let c : F V 0 := cellTargetF x (allQ x p)
  have hs := boundSeed_checked x p
  dsimp only at hs
  have he : π₂ (boundSeed.eval ⟪x,p⟫) = (a ➝ b ➝ c).val :=
    hs.2.trans (congrArg (fun z : F V 0 => z.val) (boundLiteral x p))
  have hi := checkedState (p:=a) (q:=b ➝ c) hs.1 he (NativeLiteralPairProof.pairProof_checked x p)
  have hh := checkedNext (p:=b) (q:=c) hi (NativeLiteralMulAddGraph.mulAddProof_checked ⟪x,p⟫ 4 3)
  have HX : boundState.eval ⟪x,p⟫ = mpState.eval
      ⟪mpState.eval ⟪boundSeed.eval ⟪x,p⟫,NativeLiteralPairProof.pairProof.eval ⟪x,p⟫⟫,
        NativeLiteralMulAddGraph.mulAddProof.eval ⟪⟪x,p⟫,4,3⟫⟫ := by
    simp only [boundState,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_constant,
      Nat.cast_ofNat]
  simp only [boundProof,Program.eval_fst,HX]
  exact hh

#print axioms boundState_checked
#print axioms boundProof_primrec


private def binOp (mul : Bool) (t u : V) : V :=
  if mul then Code.mul t u else Code.add t u

private def binTag (mul : Bool) : Nat := if mul then 4 else 3

private theorem binOp_affine (mul : Bool) (t u : V) :
    binOp mul t u = ⟪t,u⟫*4+(binTag mul:V) := by cases mul <;> rfl

private theorem binOp_fixed (mul : Bool) (x t u : V)
    (ht : replaceTerm x 0 t = t) (hu : replaceTerm x 0 u = u) :
    replaceTerm x 0 (binOp mul t u) = binOp mul t u := by
  cases mul <;> simp [binOp,ht,hu]

private def binStd {n : Nat} (mul : Bool) : ClosedSemiterm ℒₒᵣ n :=
  if mul then fourStd else threeStd

private theorem binStd_literal {n : Nat} (mul : Bool)
    (w : Bootstrapping.SemitermVec V ℒₒᵣ n 0) :
    (⌜(Rew.emb (binStd mul (n:=n)) : SyntacticSemiterm ℒₒᵣ n)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ n).subst w = SNum (binTag mul:V) := by
  cases mul
  · exact threeTag_literal w
  · exact (tags_literal w).2

private def binM (mul : Bool) : Semisentence ℒₒᵣ 5 :=
  “!termGraph #3 #4 #3 → !termGraph #2 #4 #2 → !PG #1 #3 #2 →
    !TG #0 #1 !!fourStd !!(binStd mul) → !termGraph #0 #4 #0”

private theorem binPA (mul : Bool) : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' ∀' ∀' binM mul) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [binM,models_iff]
  intro x t u a z ht hu hp hz
  have h₀ : (fun i => Semiterm.val (standardModel M) ![z,a,u,t,x] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 5),#4,#3] i)) = ![t,x,t] := by
    funext i; fin_cases i <;> rfl
  have h₁ : (fun i => Semiterm.val (standardModel M) ![z,a,u,t,x] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 5),#4,#2] i)) = ![u,x,u] := by
    funext i; fin_cases i <;> rfl
  have h₂ : (fun i => Semiterm.val (standardModel M) ![z,a,u,t,x] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 5),#3,#2] i)) = ![a,t,u] := by
    funext i; fin_cases i <;> rfl
  have h₃ : (fun i => Semiterm.val (standardModel M) ![z,a,u,t,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 5),#1,fourStd,binStd mul] i)) = ![z,a,4,(binTag mul:M)] := by
    funext i
    fin_cases i <;> cases mul <;> simp [binStd,binTag,fourStd,threeStd,twoStd,stdS,standardModel]
    all_goals first | exact_mod_cast (by decide : (1:Nat)+1+1=3) | exact_mod_cast (by decide : (1:Nat)+1+1+1=4)
  have h₄ : (fun i => Semiterm.val (standardModel M) ![z,a,u,t,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 5),#4,#0] i)) = ![z,x,z] := by
    funext i; fin_cases i <;> rfl
  rw [h₀] at ht
  rw [h₁] at hu
  rw [h₂] at hp
  rw [h₃] at hz
  rw [h₄]
  have hA : a = ⟪t,u⟫ := pair_defined.iff.mp ((normalFormula_eval _ _).mp hp)
  have hZ : z = binOp mul t u := by
    rw [(NativeLiteralMulAddGraph.graph_read z a 4 (binTag mul:M)).mp hz,hA,binOp_affine]
  apply (termGraph_read z x z).mpr
  rw [hZ]
  exact binOp_fixed mul x t u ((termGraph_read t x t).mp ht).symm
    ((termGraph_read u x u).mp hu).symm |>.symm

private def bProg (mul : Bool) (t u : Program) : Program :=
  if mul then Program.mulTerm t u else Program.addTerm t u

private theorem bProg_eval (mul : Bool) (t u : Program) (e : V) :
    (bProg mul t u).eval e = binOp mul (t.eval e) (u.eval e) := by
  cases mul <;> simp [bProg,binOp,Program.mulTerm,Program.addTerm,Program.tag,Code.mul,Code.add]

private def binSeed (mul : Bool) : Program :=
  let x := Program.fst .arg
  let t := Program.fst (.snd .arg)
  let u := Program.snd (.snd .arg)
  .call (binderFold 5) (.pair (.pair (.constant ⌜(binPA mul).get⌝)
    (.constant ⌜(∀' ∀' ∀' ∀' ∀' binM mul : Sentence ℒₒᵣ)⌝))
    (five x t u (.pair t u) (bProg mul t u)))

/-- Input ⟪x,t,u,d_t,d_u⟫. Both child proofs must certify literal
fixedness; the parent code is calculated by the actual old affine tag. -/
def binState (mul : Bool) : Program :=
  let x := Program.fst .arg
  let t := Program.fst (.snd .arg)
  let u := Program.fst (.snd (.snd .arg))
  let d := Program.fst (.snd (.snd (.snd .arg)))
  let e := Program.snd (.snd (.snd (.snd .arg)))
  let tu := .pair t u
  let s₁ := .call mpState (.pair (.call (binSeed mul) (.pair x (.pair t u))) d)
  let s₂ := .call mpState (.pair s₁ e)
  let s₃ := .call mpState (.pair s₂ (.call NativeLiteralPairProof.pairProof tu))
  .call mpState (.pair s₃ (.call NativeLiteralMulAddGraph.mulAddProof
    (.pair tu (.pair (.constant 4) (.constant (binTag mul))))))

theorem binState_primrec (mul : Bool) : Primrec (Native.run (binState mul)) := Native.run_primrec _

private theorem binLiteral (mul : Bool) (x t u : V) :
    let z := binOp mul t u
    ((⌜binM mul⌝ : F V 5).subst ![SNum z,SNum ⟪t,u⟫,SNum u,SNum t,SNum x]) =
      (termF t x t ➝ termF u x u ➝ NativeLiteralPairProof.targetF t u ➝
       NativeLiteralMulAddGraph.targetF ⟪t,u⟫ 4 (binTag mul:V) ➝ termF z x z) := by
  dsimp only
  simp [binM,termF,NativeLiteralPairProof.targetF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 :=
     ![SNum (binOp mul t u),SNum ⟪t,u⟫,SNum u,SNum t,SNum x]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact subst_closed_slots termGraph ![(#3 : ClosedSemiterm ℒₒᵣ 5),#4,#3] w
      ![SNum t,SNum x,SNum t] (by intro i; fin_cases i <;> simp [w])
  · exact subst_closed_slots termGraph ![(#2 : ClosedSemiterm ℒₒᵣ 5),#4,#2] w
      ![SNum u,SNum x,SNum u] (by intro i; fin_cases i <;> simp [w])
  · exact subst_closed_slots PG ![(#1 : ClosedSemiterm ℒₒᵣ 5),#3,#2] w
      ![SNum ⟪t,u⟫,SNum t,SNum u] (by intro i; fin_cases i <;> simp [w])
  · unfold NativeLiteralMulAddGraph.targetF
    rw [←binOp_affine]
    exact subst_closed_slots TG ![(#0 : ClosedSemiterm ℒₒᵣ 5),#1,fourStd,binStd mul] w
      ![SNum (binOp mul t u),SNum ⟪t,u⟫,SNum (4:V),SNum (binTag mul:V)]
        (by intro i; fin_cases i
            · simp [w]
            · simp [w]
            · exact (tags_literal w).2
            · exact binStd_literal mul w)
  · exact subst_closed_slots termGraph ![(#0 : ClosedSemiterm ℒₒᵣ 5),#4,#0] w
      ![SNum (binOp mul t u),SNum x,SNum (binOp mul t u)] (by intro i; fin_cases i <;> simp [w])

private theorem binQuote (mul : Bool) :
    ((⌜(∀' ∀' ∀' ∀' ∀' binM mul : Sentence ℒₒᵣ)⌝ : Nat):V) =
      (∀' ∀' ∀' ∀' ∀' (⌜binM mul⌝ : F V 5)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V)
    (∀' ∀' ∀' ∀' ∀' binM mul : Sentence ℒₒᵣ)
  exact h.trans (by simp [FirstOrder.Sentence.quote_eq])

private theorem binSeed_checked (mul : Bool) (x t u : V) :
    let s := (binSeed mul).eval ⟪x,t,u⟫
    Proof 0 (π₁ s) (π₂ s) ∧
      π₂ s = ((⌜binM mul⌝ : F V 5).subst ![SNum (binOp mul t u),SNum ⟪t,u⟫,SNum u,SNum t,SNum x]).val := by
  have hD : Proof 0 ((⌜(binPA mul).get⌝ : Nat):V) (∀' ∀' ∀' ∀' ∀' (⌜binM mul⌝ : F V 5)).val := by
    rw [proof_empty,←binQuote,
      FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' ∀' ∀' binM mul : Sentence ℒₒᵣ),
      coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
    exact proof_of_quote_proof (V:=V) (binPA mul).get
  have hP : Prefix 5 (∀' ∀' ∀' ∀' ∀' (⌜binM mul⌝ : F V 5)).val :=
    .succ (.succ (.succ (.succ (.succ (.zero (⌜binM mul⌝ : F V 5).isSemiformula.isUFormula)))))
  simp only [binSeed,five,A,Program.eval_call,Program.eval_pair,Program.eval_constant,
    Program.eval_fst,Program.eval_snd,Program.eval_plus,Program.eval_one,Program.eval_zero,
    Program.eval_arg,pi₁_pair,pi₂_pair,←adjoin_def,binQuote,bProg_eval]
  exact ⟨binderFold_checked (0:V) 5 _ _ _ hP hD,binderFold_five_target _ _ _ _ _ _ _⟩

theorem binState_checked (mul : Bool) (x t u d e : V) (ht : Proof 0 d (termF t x t).val)
    (hu : Proof 0 e (termF u x u).val) :
    let z := binOp mul t u
    Proof 0 (π₁ ((binState mul).eval ⟪x,t,u,d,e⟫)) (termF z x z).val ∧
      π₂ ((binState mul).eval ⟪x,t,u,d,e⟫) = (termF z x z).val := by
  let a : F V 0 := termF t x t
  let b : F V 0 := termF u x u
  let c : F V 0 := NativeLiteralPairProof.targetF t u
  let f : F V 0 := NativeLiteralMulAddGraph.targetF ⟪t,u⟫ 4 (binTag mul:V)
  let g : F V 0 := termF (binOp mul t u) x (binOp mul t u)
  have hs := binSeed_checked mul x t u
  dsimp only at hs
  have he : π₂ ((binSeed mul).eval ⟪x,t,u⟫) = (a ➝ b ➝ c ➝ f ➝ g).val :=
    hs.2.trans (congrArg (fun z : F V 0 => z.val) (binLiteral mul x t u))
  have h₁ := checkedState (p:=a) (q:=b ➝ c ➝ f ➝ g) hs.1 he ht
  have h₂ := checkedNext (p:=b) (q:=c ➝ f ➝ g) h₁ hu
  have h₃ := checkedNext (p:=c) (q:=f ➝ g) h₂ (NativeLiteralPairProof.pairProof_checked t u)
  have hh := checkedNext (p:=f) (q:=g) h₃
    (NativeLiteralMulAddGraph.mulAddProof_checked ⟪t,u⟫ 4 (binTag mul:V))
  have EX : (binState mul).eval ⟪x,t,u,d,e⟫ = mpState.eval
      ⟪mpState.eval ⟪mpState.eval ⟪mpState.eval ⟪(binSeed mul).eval ⟪x,t,u⟫,d⟫,e⟫,
        NativeLiteralPairProof.pairProof.eval ⟪t,u⟫⟫,
          NativeLiteralMulAddGraph.mulAddProof.eval ⟪⟪t,u⟫,4,(binTag mul:V)⟫⟫ := by
    simp only [binState,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
      Program.eval_arg,Program.eval_constant,pi₁_pair,pi₂_pair,Nat.cast_ofNat]
  dsimp only
  rw [EX]
  exact hh

theorem addState_checked (x t u d e : V) (ht : Proof 0 d (termF t x t).val)
    (hu : Proof 0 e (termF u x u).val) :
    Proof 0 (π₁ ((binState false).eval ⟪x,t,u,d,e⟫)) (termF (Code.add t u) x (Code.add t u)).val :=
  (binState_checked false x t u d e ht hu).1

theorem mulState_checked (x t u d e : V) (ht : Proof 0 d (termF t x t).val)
    (hu : Proof 0 e (termF u x u).val) :
    Proof 0 (π₁ ((binState true).eval ⟪x,t,u,d,e⟫)) (termF (Code.mul t u) x (Code.mul t u)).val :=
  (binState_checked true x t u d e ht hu).1

#print axioms binState_primrec
#print axioms addState_checked
#print axioms mulState_checked


private def ltExternal (swap : Bool) : Semisentence ℒₒᵣ 2 :=
  if swap then (NativeLiteralLessProof.ltExternal ⇜ ![#1,#0]) else NativeLiteralLessProof.ltExternal

private def neqM (swap : Bool) : Semisentence ℒₒᵣ 3 :=
  “!(ltExternal swap) #1 #0 → #1 ≠ #0”

private theorem neqPA (swap : Bool) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' neqM swap) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [neqM,models_iff]
  intro c a b h he
  subst b
  have hv : (fun i => Semiterm.val (standardModel M) ![a,a,c] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 3),#0] i)) = ![a,a] := by
    funext i; fin_cases i <;> rfl
  rw [hv] at h
  have heval : Semiformula.Evalbm M ![a,a] NativeLiteralLessProof.ltExternal := by
    cases swap
    · exact h
    · change Semiformula.Eval (standardModel M) ![a,a] Empty.elim
        (NativeLiteralLessProof.ltExternal ⇜ ![(#1 : ClosedSemiterm ℒₒᵣ 2),#0]) at h
      rw [Semiformula.eval_substs] at h
      have hv : (fun i => Semiterm.val (standardModel M) ![a,a] Empty.elim
          (![ (#1 : ClosedSemiterm ℒₒᵣ 2),#0] i)) = ![a,a] := by
        funext i; fin_cases i <;> rfl
      rwa [hv] at h
  change ∃ d : M, d+1+a=a at heval
  obtain ⟨d,hd⟩ := heval
  have h₁ : a + 1 ≤ d+1+a := by
    rw [show d+1+a=d+(a+1) by ac_rfl]
    exact le_add_self
  exact (not_lt_of_ge (hd ▸ h₁)) (lt_add_one _)

private def neqSeed (swap : Bool) : Program :=
  .call (oneSeed (neqM swap) (neqPA swap)) (triple .zero (.fst .arg) (.snd .arg))

private def branchProof (swap : Bool) : Program :=
  let s := .call (neqSeed swap) .arg
  let inp := if swap then Program.pair (.snd .arg) (.fst .arg) else .arg
  .fst (.call mpState (.pair s (.call NativeLiteralLessProof.ltProof inp)))

def neqProof : Program :=
  .condEq (.minus (.snd .arg) (.fst .arg)) .zero (branchProof true) (branchProof false)

def neqF (a b : V) : F V 0 := SNum a ≉ SNum b

theorem neqProof_primrec : Primrec (Native.run neqProof) := Native.run_primrec _

private def lF (a b : V) : F V 0 :=
  (⌜NativeLiteralLessProof.ltExternal⌝ : F V 2).subst ![SNum a,SNum b]

private theorem neqLiteral (swap : Bool) (a b : V) :
    ((⌜neqM swap⌝ : F V 3).subst ![SNum b,SNum a,SNum (0:V)]) =
      ((if swap then lF b a else lF a b) ➝ neqF a b) := by
  simp [neqM,neqF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 := ![SNum b,SNum a,SNum (0:V)]
  have hs (g : Semisentence ℒₒᵣ 2) := subst_closed_slots g
    ![(#1 : ClosedSemiterm ℒₒᵣ 3),#0] w ![SNum a,SNum b] (by intro i; fin_cases i <;> simp [w])
  cases swap
  · exact hs _
  · rw [hs]
    unfold lF ltExternal
    exact subst_closed_slots NativeLiteralLessProof.ltExternal
      ![(#1 : ClosedSemiterm ℒₒᵣ 2),#0] ![SNum a,SNum b] ![SNum b,SNum a]
      (by intro i; fin_cases i <;> simp)

private theorem neqSeed_checked (swap : Bool) (a b : V) :
    let s := (neqSeed swap).eval ⟪a,b⟫
    Proof 0 (π₁ s) (π₂ s) ∧ π₂ s = ((⌜neqM swap⌝ : F V 3).subst ![SNum b,SNum a,SNum (0:V)]).val := by
  simp only [neqSeed,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,Program.eval_zero,Program.eval_one,pi₁_pair,pi₂_pair,←adjoin_def]
  exact seeded (neqM swap) (neqPA swap) (0:V) a b

private theorem neqBranch_checked (swap : Bool) (a b : V)
    (h : if swap then b<a else a<b) :
    Proof 0 ((branchProof swap).eval ⟪a,b⟫) (neqF a b).val := by
  let p : F V 0 := if swap then lF b a else lF a b
  let q : F V 0 := neqF a b
  let inp : Program := if swap then .pair (.snd .arg) (.fst .arg) else .arg
  have hs := neqSeed_checked swap a b
  dsimp only at hs
  have he : π₂ ((neqSeed swap).eval ⟪a,b⟫) = (p ➝ q).val :=
    hs.2.trans (congrArg (fun z : F V 0 => z.val) (neqLiteral swap a b))
  have hp : Proof 0 (NativeLiteralLessProof.ltProof.eval (inp.eval ⟪a,b⟫)) p.val := by
    cases swap
    · have hh := NativeLiteralLessProof.ltProof_checked a b h
      rw [NativeLiteralLessProof.target_eq_external] at hh
      exact hh
    · have hh := NativeLiteralLessProof.ltProof_checked b a h
      rw [NativeLiteralLessProof.target_eq_external] at hh
      simpa only [inp,p,Bool.true_eq,if_true,Program.eval_pair,Program.eval_snd,Program.eval_fst,
        Program.eval_arg,pi₁_pair,pi₂_pair,lF] using hh
  have hh := checkedState (p:=p) (q:=q) hs.1 he hp
  simpa only [branchProof,Program.eval_fst,Program.eval_call,Program.eval_pair,Program.eval_arg,inp,q] using hh.1

theorem neqProof_checked (a b : V) (h : a ≠ b) :
    Proof 0 (neqProof.eval ⟪a,b⟫) (neqF a b).val := by
  simp only [neqProof,Program.eval_condEq,Program.eval_minus,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_zero,pi₁_pair,pi₂_pair]
  by_cases hab : b ≤ a
  · rw [if_pos (tsub_eq_zero_of_le hab)]
    exact neqBranch_checked true a b (lt_of_le_of_ne hab h.symm)
  · have hz : b-a ≠ 0 := fun hz => hab (tsub_eq_zero_iff_le.mp hz)
    rw [if_neg hz]
    exact neqBranch_checked false a b (lt_of_not_ge hab)

#print axioms neqProof_checked
#print axioms neqProof_primrec


private def varM : Semisentence ℒₒᵣ 3 :=
  “#2 ≠ #1 → !TG #0 #1 !!fourStd !!oneStd → !termGraph #0 #2 #0”

private theorem varPA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' varM) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [varM,models_iff]
  intro x v z hn ht
  have h₁ : (fun i => Semiterm.val (standardModel M) ![z,v,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),#1,fourStd,oneStd] i)) = ![z,v,4,1] := by
    funext i; fin_cases i <;> simp [fourStd,twoStd,oneStd,stdS,standardModel]; norm_num
  have h₂ : (fun i => Semiterm.val (standardModel M) ![z,v,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),#2,#0] i)) = ![z,x,z] := by
    funext i; fin_cases i <;> rfl
  rw [h₁] at ht
  rw [h₂]
  have hz : z = variableTerm v := (NativeLiteralMulAddGraph.graph_read z v 4 1).mp ht
  apply (termGraph_read z x z).mpr
  rw [hz,sub_variableTerm,if_neg (fun h => hn h.symm)]

private def vCode (v : Program) := Program.varTerm v
private theorem vCode_read (v : Program) (x : V) : (vCode v).eval x = variableTerm (v.eval x) := by
  simp [vCode,Program.varTerm,Program.tag,variableTerm]

private def varSeed : Program :=
  .call (oneSeed varM varPA) (triple (.fst .arg) (.snd .arg) (vCode (.snd .arg)))

def varState : Program :=
  let a := .call mpState (.pair (.call varSeed .arg) (.call neqProof .arg))
  .call mpState (.pair a (.call NativeLiteralMulAddGraph.mulAddProof
    (.pair (.snd .arg) (.pair (.constant 4) .one))))

theorem varState_primrec : Primrec (Native.run varState) := Native.run_primrec _

private theorem varLiteral (x v : V) :
    ((⌜varM⌝ : F V 3).subst ![SNum (variableTerm v),SNum v,SNum x]) =
      (neqF x v ➝ NativeLiteralMulAddGraph.targetF v 4 1 ➝
        termF (variableTerm v) x (variableTerm v)) := by
  simp [varM,termF,neqF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 := ![SNum (variableTerm v),SNum v,SNum x]
  constructor
  · unfold NativeLiteralMulAddGraph.targetF
    exact subst_closed_slots TG ![(#0 : ClosedSemiterm ℒₒᵣ 3),#1,fourStd,oneStd] w
      ![SNum (variableTerm v),SNum v,SNum (4:V),SNum (1:V)]
        (by intro i; fin_cases i
            · simp [w]
            · simp [w]
            · exact (tags_literal w).2
            · exact oneTag_literal w)
  · exact subst_closed_slots termGraph ![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#0] w
      ![SNum (variableTerm v),SNum x,SNum (variableTerm v)] (by intro i; fin_cases i <;> simp [w])

theorem varState_checked (x v : V) (hn : x ≠ v) :
    let t := variableTerm v
    Proof 0 (π₁ (varState.eval ⟪x,v⟫)) (termF t x t).val ∧
      π₂ (varState.eval ⟪x,v⟫) = (termF t x t).val := by
  let a : F V 0 := neqF x v
  let b : F V 0 := NativeLiteralMulAddGraph.targetF v 4 1
  let c : F V 0 := termF (variableTerm v) x (variableTerm v)
  have hx : varSeed.eval ⟪x,v⟫ = (oneSeed varM varPA).eval (?[x,v,variableTerm v]:V) := by
    simp only [varSeed,triple,A,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
      Program.eval_snd,Program.eval_plus,Program.eval_one,Program.eval_zero,pi₁_pair,pi₂_pair,
      ←adjoin_def,vCode_read]
  have hs := seeded varM varPA x v (variableTerm v)
  dsimp only at hs
  rw [←hx] at hs
  have he : π₂ (varSeed.eval ⟪x,v⟫) = (a ➝ b ➝ c).val :=
    hs.2.trans (congrArg (fun z : F V 0 => z.val) (varLiteral x v))
  have hr := checkedState (p:=a) (q:=b➝c) hs.1 he (neqProof_checked x v hn)
  have hh := checkedNext (p:=b) (q:=c) hr (NativeLiteralMulAddGraph.mulAddProof_checked v 4 1)
  simpa only [varState,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_snd,pi₂_pair,
    Program.eval_constant,Program.eval_one,Nat.cast_ofNat,c] using hh

#print axioms varState_checked
#print axioms varState_primrec

private def fixedTermRow : Program :=
  let k := Program.k
  let x := Program.par
  let z := Program.minus k .one
  let p := Program.quot z (.constant 4)
  let r := Program.modulo z (.constant 4)
  let read := fun a => Program.fst (.entry Program.acc a)
  let u := Program.fst p
  let v := Program.snd p
  let input := .pair x (.pair u (.pair v (.pair (read u) (read v))))
  .condEq k .zero (.call zeroState x)
    (.condEq r .zero (.call varState (.pair x p))
      (.condEq r .one (.call succState (.pair x (.pair p (read p))))
        (.condEq r (.constant 2) (.call (binState false) input)
          (.call (binState true) input))))

def fixedTermState : Program := Program.byCode fixedTermRow (.snd .arg) (.fst .arg)
def fixedTermProof : Program := .fst fixedTermState

theorem fixedTermProof_primrec : Primrec (Native.run fixedTermProof) := Native.run_primrec _

private theorem fixedRow_eq (x t : V) :
    fixedTermState.eval ⟪x,t⟫ = fixedTermRow.eval ⟪t,⟪Program.tab fixedTermRow t x,x⟫⟫ := by
  unfold fixedTermState
  simp only [Program.eval_below,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]

private theorem fixedTerm_zero (x : V) : fixedTermState.eval ⟪x,0⟫ = zeroState.eval x := by
  rw [fixedRow_eq]
  simp [fixedTermRow,Program.k,Program.par]

private theorem fixedTerm_var (x v : V) :
    fixedTermState.eval ⟪x,variableTerm v⟫ = varState.eval ⟪x,v⟫ := by
  have hlt : v < variableTerm v := by simpa [variableTerm] using tag_lt v 1 (by decide)
  have hd : (variableTerm v - 1)/4 = v := by
    have he : variableTerm v - 1 = v*4+0 := by simp [variableTerm]
    rw [he]
    simp
  have hm : (variableTerm v - 1)%4 = 0 := by
    have he : variableTerm v - 1 = v*4+0 := by simp [variableTerm]
    rw [he]
    simp
  rw [fixedRow_eq]
  simp [fixedTermRow,Program.k,Program.par,ne_of_gt ((zero_le v).trans_lt hlt),hd,hm]

private theorem fixedTerm_succ (x t : V) :
    fixedTermState.eval ⟪x,succ t⟫ = succState.eval ⟪x,t,π₁ (fixedTermState.eval ⟪x,t⟫)⟫ := by
  have ht : t < succ t := tag_lt t 2 (by decide)
  have hP : succ t - 1 = t*4+1 := by simpa using pred_tag t 1
  have hD : (succ t - 1)/4 = t := by rw [hP]; simpa using tag_div t 1 (by decide)
  have hM : (succ t - 1)%4 = (1:V) := by rw [hP]; simp
  have hread : (Program.tab fixedTermRow (succ t) x).[t] = fixedTermState.eval ⟪x,t⟫ := by
    rw [Program.tab_entry _ _ _ _ ht,fixedRow_eq]
  rw [fixedRow_eq]
  generalize Program.tab fixedTermRow (succ t) x = H at hread ⊢
  simp [fixedTermRow,Program.k,Program.par,Program.acc,ne_of_gt ((zero_le t).trans_lt ht),hD,hM,hread]

private theorem binChildren_lt (mul : Bool) (t u : V) : t < binOp mul t u ∧ u < binOp mul t u := by
  have h : ⟪t,u⟫ < binOp mul t u := by
    rw [binOp_affine]
    exact tag_lt _ (binTag mul) (by cases mul <;> decide)
  exact ⟨(le_pair_left _ _).trans_lt h,(le_pair_right _ _).trans_lt h⟩

private theorem fixedTerm_bin (mul : Bool) (x t u : V) :
    fixedTermState.eval ⟪x,binOp mul t u⟫ =
      (binState mul).eval ⟪x,t,u,π₁ (fixedTermState.eval ⟪x,t⟫),π₁ (fixedTermState.eval ⟪x,u⟫)⟫ := by
  have hg := binChildren_lt mul t u
  have ht : (Program.tab fixedTermRow (binOp mul t u) x).[t] = fixedTermState.eval ⟪x,t⟫ := by
    rw [Program.tab_entry _ _ _ _ hg.1,fixedRow_eq]
  have hu : (Program.tab fixedTermRow (binOp mul t u) x).[u] = fixedTermState.eval ⟪x,u⟫ := by
    rw [Program.tab_entry _ _ _ _ hg.2,fixedRow_eq]
  have hp : (binOp mul t u - 1)/4 = ⟪t,u⟫ := by
    cases mul
    · change (⟪t,u⟫*4+3-1)/4 = ⟪t,u⟫
      rw [show ⟪t,u⟫*4+3-1 = ⟪t,u⟫*4+2 by simpa using pred_tag ⟪t,u⟫ 2]
      simpa using tag_div ⟪t,u⟫ 2 (by decide)
    · change (⟪t,u⟫*4+4-1)/4 = ⟪t,u⟫
      rw [show ⟪t,u⟫*4+4-1 = ⟪t,u⟫*4+3 by simpa using pred_tag ⟪t,u⟫ 3]
      simpa using tag_div ⟪t,u⟫ 3 (by decide)
  rw [fixedRow_eq]
  generalize Program.tab fixedTermRow (binOp mul t u) x = H at ht hu ⊢
  have hn : binOp mul t u ≠ 0 := ne_of_gt ((zero_le t).trans_lt hg.1)
  cases mul
  · have hm : (binOp false t u - 1)%4 = (2:V) := by
      change (⟪t,u⟫*4+3-1)%4 = _
      rw [show ⟪t,u⟫*4+3-1 = ⟪t,u⟫*4+2 by simpa using pred_tag ⟪t,u⟫ 2]
      simpa using tag_mod ⟪t,u⟫ 2 (by decide)
    simp [fixedTermRow,Program.k,Program.par,Program.acc,hn,hp,hm,ht,hu]
  · have hm : (binOp true t u - 1)%4 = (3:V) := by
      change (⟪t,u⟫*4+4-1)%4 = _
      rw [show ⟪t,u⟫*4+4-1 = ⟪t,u⟫*4+3 by simpa using pred_tag ⟪t,u⟫ 3]
      simpa using tag_mod ⟪t,u⟫ 3 (by decide)
    simp [fixedTermRow,Program.k,Program.par,Program.acc,hn,hp,hm,ht,hu]

private theorem cancel_succ {a b : V} (h : succ a = succ b) : a=b := by
  have h₄ : (4:V) ≠ 0 := by exact_mod_cast (by decide : (4:Nat) ≠ 0)
  exact (mul_left_inj' h₄).mp (add_right_cancel h)

private theorem cancel_bin (mul : Bool) {a b c d : V} (h : binOp mul a b = binOp mul c d) :
    a=c ∧ b=d := by
  rw [binOp_affine,binOp_affine] at h
  have h₄ : (4:V) ≠ 0 := by exact_mod_cast (by decide : (4:Nat) ≠ 0)
  have hp := (mul_left_inj' h₄).mp (add_right_cancel h)
  exact ⟨by simpa only [pi₁_pair] using congrArg (fun p => π₁ p) hp,by simpa only [pi₂_pair] using congrArg (fun p => π₂ p) hp⟩

private def fixedTermTargetP : Program :=
  .call termTargetProgram (.pair (.snd .arg) (.pair (.fst .arg) (.snd .arg)))

private theorem fixedTermTarget_exact (x t : V) :
    fixedTermTargetP.eval ⟪x,t⟫ = (termF t x t).val := by
  simp only [fixedTermTargetP,Program.eval_call,Program.eval_pair,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,termTarget_exact]

/-- Complete native proof production for fixedness of arbitrary internal old
term codes. The premise is the actual arithmetic fixed-point equation. -/
theorem fixedTermProof_checked (x t : V) (h : replaceTerm x 0 t = t) :
    Proof 0 (fixedTermProof.eval ⟪x,t⟫) (termF t x t).val := by
  suffices H : ∀ u : V, replaceTerm x 0 u = u →
      (𝗣𝗔 : ArithmeticTheory).Proof (fixedTermProof.eval ⟪x,u⟫) (fixedTermTargetP.eval ⟪x,u⟫) by
    have hh := H t h
    rw [fixedTermTarget_exact] at hh
    exact (proof_empty _ _).mpr hh
  apply paStrong
  · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ
       ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
    unfold replaceTerm
    arith_def
  intro u ih he
  rw [fixedTermTarget_exact,←proof_empty]
  change Proof 0 (π₁ (fixedTermState.eval ⟪x,u⟫)) (termF u x u).val
  rcases termCases u with rfl | ⟨v,rfl⟩ | ⟨v,rfl⟩ | ⟨v,w,rfl⟩ | ⟨v,w,rfl⟩
  · rw [fixedTerm_zero]
    exact (zeroState_checked x).1
  · rw [fixedTerm_var]
    have hv : x ≠ v := by
      intro e
      subst v
      rw [sub_variableTerm,if_pos rfl] at he
      have hlt : x < variableTerm x := by simpa [variableTerm] using tag_lt x 1 (by decide)
      exact (ne_of_gt ((zero_le x).trans_lt hlt)) he.symm
    exact (varState_checked x v hv).1
  · rw [fixedTerm_succ]
    rw [sub_succ] at he
    have hv := cancel_succ he
    have hh := ih v (tag_lt v 2 (by decide)) hv
    rw [fixedTermTarget_exact] at hh
    have h' : Proof 0 (π₁ (fixedTermState.eval ⟪x,v⟫)) (termF (replaceTerm x 0 v) x v).val := by
      rw [hv]
      exact (proof_empty _ _).mpr hh
    have hstep := (succState_checked x v _ h').1
    rw [sub_succ,hv] at hstep
    exact hstep
  · have e : binOp false (replaceTerm x 0 v) (replaceTerm x 0 w) = binOp false v w := by
      rw [Code.sub_add] at he
      exact he
    have h₀ := cancel_bin false e
    have hlt := binChildren_lt false v w
    have h₁ := ih v hlt.1 h₀.1
    have h₂ := ih w hlt.2 h₀.2
    rw [fixedTermTarget_exact] at h₁ h₂
    change Proof 0 (π₁ (fixedTermState.eval ⟪x,binOp false v w⟫)) _
    rw [fixedTerm_bin]
    exact addState_checked x v w _ _ ((proof_empty _ _).mpr h₁) ((proof_empty _ _).mpr h₂)
  · have e : binOp true (replaceTerm x 0 v) (replaceTerm x 0 w) = binOp true v w := by
      rw [Code.sub_mul] at he
      exact he
    have h₀ := cancel_bin true e
    have hlt := binChildren_lt true v w
    have h₁ := ih v hlt.1 h₀.1
    have h₂ := ih w hlt.2 h₀.2
    rw [fixedTermTarget_exact] at h₁ h₂
    change Proof 0 (π₁ (fixedTermState.eval ⟪x,binOp true v w⟫)) _
    rw [fixedTerm_bin]
    exact mulState_checked x v w _ _ ((proof_empty _ _).mpr h₁) ((proof_empty _ _).mpr h₂)

#print axioms fixedTermProof_primrec
#print axioms fixedTermProof_checked

end
end PropSnd.NumeralRule.NativeReplaceCell