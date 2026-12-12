import PropSnd.NumeralRule.PositiveHistoryVectorNegativeSeed
import PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero
import PropSnd.NumeralRule.WitnessVectorSignChoice

namespace PropSnd.NumeralRule.NativeVectorNegativeSeed
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Definability
open NamedEncode NativeAbstraction NativeFixedNormalize WitnessVectorBase PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 480000
set_option maxRecDepth 3500

private abbrev V0 : Semisentence ℒₒᵣ 2 := normalFormula (stage vectorNamedProvability 0)
private abbrev NT : Semisentence ℒₒᵣ 3 := normalFormula (Internal.terminal vectorNamedProvability)
private abbrev NR : Semisentence ℒₒᵣ 2 := normalFormula Internal.inRange

def rawVectorOne : Semisentence ℒₒᵣ 2 :=
  V0 ⋎ (∃' ((NT ⇜ ![#1,#2,#0]) ⋏
     (∀' ((NR ⇜ ![#1,#0]) ➝ (V0 ⇜ ![#2,#0])))))

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem evalT (K p m : V) :
    Semiformula.Evalbm V ![m,K,p] (NT ⇜ ![#1,#2,#0]) ↔ Semiformula.Evalbm V ![K,p,m] NT := by
  have e : (fun i => FirstOrder.Semiterm.val (standardModel V) ![m,K,p] Empty.elim
    (![ (#1 : ClosedSemiterm ℒₒᵣ 3), #2, #0] i)) = ![K,p,m] := by
    funext i
    fin_cases i <;> rfl
  change Semiformula.Evalbm V _ _ ↔ _
  simp [e]

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem evalR (K p m u : V) :
    Semiformula.Evalbm V ![u,m,K,p] (NR ⇜ ![#1,#0]) ↔ Semiformula.Evalbm V ![m,u] NR := by
  have e : (fun i => FirstOrder.Semiterm.val (standardModel V) ![u,m,K,p] Empty.elim
    (![ (#1 : ClosedSemiterm ℒₒᵣ 4), #0] i)) = ![m,u] := by
    funext i
    fin_cases i <;> rfl
  simp [e]

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem evalQ (K p m u : V) :
    Semiformula.Evalbm V ![u,m,K,p] (V0 ⇜ ![#2,#0]) ↔ Semiformula.Evalbm V ![K,u] V0 := by
  have e : (fun i => FirstOrder.Semiterm.val (standardModel V) ![u,m,K,p] Empty.elim
    (![ (#2 : ClosedSemiterm ℒₒᵣ 4), #0] i)) = ![K,u] := by
    funext i
    fin_cases i <;> rfl
  simp [e]

open private eval_range eval_terminal from PropSnd.NumeralRule.Interpretation in
theorem rawVectorOne_eval (K p : V) :
    Semiformula.Evalbm V ![K,p] rawVectorOne ↔ Semiformula.Evalbm V ![K,p] (stage vectorNamedProvability 1) := by
  rw [eval_stage]
  let P := fun k w : V => Semiformula.Evalbm V ![k,w] vectorNamedProvability
  change _ ↔ Level P 1 K p
  have eRaw :
      Semiformula.Evalbm V ![K,p] rawVectorOne ↔
      Level P 0 K p ∨ ∃ m, (Sent p ∧ Sent (allQ 0 m) ∧ P K (imp (allQ 0 m) p)) ∧
        ∀ u, (∃ x, u = replace 0 (num x) m) → Level P 0 K u := by
    simp only [rawVectorOne,LogicalConnective.HomClass.map_or, Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and, Semiformula.eval_all,LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.or_eq,LogicalConnective.Prop.and_eq]
    change (Semiformula.Evalbm V ![K,p] V0 ∨ ∃ m,
      Semiformula.Evalbm V ![m,K,p] (NT ⇜ ![#1,#2,#0]) ∧
      ∀ u, Semiformula.Evalbm V ![u,m,K,p] (NR ⇜ ![#1,#0]) →
        Semiformula.Evalbm V ![u,m,K,p] (V0 ⇜ ![#2,#0])) ↔ _
    simp only [evalT,evalR,evalQ,normalFormula_eval,eval_stage,eval_range,eval_terminal,P]
  rw [eRaw]
  change (_ ∨ _) ↔ (Level P 0 K p ∨ _)
  apply or_congr_right
  constructor
  · rintro ⟨m,⟨hp,hm,ht⟩,hi⟩
    exact ⟨hp,m,hm,fun x => hi _ ⟨x,rfl⟩,ht⟩
  · rintro ⟨hp,m,hm,hi,ht⟩
    exact ⟨m,⟨hp,hm,ht⟩,fun u ⟨x,e⟩ => e.symm ▸ hi x⟩

/-- Arithmetic rather than original-truth negative lifting at rank zero, on
the exact vector presentation. Uses a concrete ordinary terminal proof
to transport the literal conclusion across the two checkers. -/
theorem vectorZero_negative (K p : V) (h : ¬VBase K p) :
    Level VBase 1 K (Code.neg (Internal.atCode vectorNamedProvability 0 K p)) := by
  let J := vectorToSeq K
  let a := Code.neg (Internal.atCode namedProvability 0 J p)
  have eq (w : V) : Semiformula.Evalbm V ![J,w] namedProvability ↔ VBase K w := by
    change Semiformula.Evalbm V ![J,w] namedProvability ↔
      Semiformula.Evalbm V ![K,w] vectorNamedProvability
    exact (namedProvability_exact ![J,w]).trans (vectorNamedProvability_exact ![K,w]).symm
  have ha := (eval_stage namedProvability 1 J a).mp
    (NativeNegativeBase.negativeZero J p (fun H => h ((eq p).mp H)))
  have hb : Level VBase 1 K a := by
    rcases ha with H | ⟨hs,m,hm,hi,ht⟩
    · exact Or.inl ⟨H.1,(eq a).mp H.2⟩
    · exact Or.inr ⟨hs,m,hm,fun u => ⟨(hi u).1,(eq _).mp (hi u).2⟩,(eq _).mp ht⟩
  exact vector_level_postcompose 1 (sentNeg _ (Internal.sent_atCode vectorNamedProvability 0 K p))
    (vectorZero_negative_ordinary K p) hb

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend
open private vectorZero_open from PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero
open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport

private def W0 (K : V) : Bootstrapping.SemitermVec V ℒₒᵣ 2 1 := ![(SNum K).bShift,#'0]

theorem vectorOne_open (K : V) :
    oneMatrix 0 (Internal.template vectorNamedProvability 1 K) =
      (⌜rawVectorOne⌝ : F V 2).subst (W0 K) := by
  have e := openSuccessor_exact (0:V) K
  rw [zero_add] at e
  have h : oneMatrix 0 (Internal.template vectorNamedProvability 1 K) =
      openSuccessor K (Internal.template vectorNamedProvability 0 K) := by
    apply Bootstrapping.Semiformula.ext
    exact e
  rw [h,rawVectorOne]
  simp only [LCWQIsoGödelQuote.or,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,
    LCWQIsoGödelQuote.all,LCWQIsoGödelQuote.imply,quoteSubst,
    Bootstrapping.Semiformula.substs_or,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_and,Bootstrapping.Semiformula.substs_all,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs]
  simp [openSuccessor,openTerminal,openRange,vectorZero_open,W0,Bootstrapping.SemitermVec.q,
    Matrix.comp_vecCons',FirstOrder.Semiterm.empty_typed_quote_bvar,Fin.succ,
    Bootstrapping.Semiformula.substs_substs]
  congr 1
  funext i
  fin_cases i
  · apply Bootstrapping.Semiterm.ext
    change termSubst ℒₒᵣ (?[ (^#0 : V)]) (termBShift ℒₒᵣ (successorNumeral K)) =
        termBShift ℒₒᵣ (termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral K)))
    have hv : IsSemitermVec ℒₒᵣ (1:V) 3 (?[ (^#0 : V)]) := by simp
    simp only [successorNumeral_termBShift,successorNumeral_termSubst K hv]
  · rfl

private abbrev SNT : Semisentence ℒₒᵣ 1 := normalFormula sentenceDef

private def vectorNegativeZeroP : Program :=
  .neg (.call (Internal.atProgram vectorNamedProvability) (.pair .zero .arg))

private def vectorNegativeZeroGraph : Semisentence ℒₒᵣ 3 := binaryApp vectorNegativeZeroP

private abbrev G0 : Semisentence ℒₒᵣ 3 := normalFormula vectorNegativeZeroGraph

def seedMatrixExternal : Semisentence ℒₒᵣ 1 :=
  ∀' (((SNT ⇜ ![#0]) ⋏ ∼(V0 ⇜ ![#1,#0])) ➝
      (∃' ((G0 ⇜ ![#0,#2,#1]) ⋏ (rawVectorOne ⇜ ![#2,#0]))))

def seedExternal : Sentence ℒₒᵣ := ∀' seedMatrixExternal

theorem paSeedExternal : (𝗣𝗔 : ArithmeticTheory) ⊢ seedExternal := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [seedExternal,seedMatrixExternal,models_iff]
  intro K p hs hn
  have eS : (fun _ : Fin 1 => p) = ![p] := by
    funext i
    fin_cases i ; rfl
  have e0 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![p,K] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 2), #0] i)) = ![K,p] := by
    funext i
    fin_cases i <;> rfl
  rw [eS] at hs
  rw [e0] at hn
  have hs' : Sent p := by
    have h := (normalFormula_eval sentenceDef ![p]).mp hs
    simpa using h
  have he : ¬VBase K p := fun H =>
    hn ((normalFormula_eval _ _).mpr ((eval_stage vectorNamedProvability 0 K p).mpr ⟨hs',H⟩))
  let q := Code.neg (Internal.atCode vectorNamedProvability 0 K p)
  have e1 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3), #2, #1] i)) = ![q,K,p] := by
    funext i
    fin_cases i <;> rfl
  have e2 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3), #0] i)) = ![K,q] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨q, ?_, ?_⟩
  · rw [e1]
    apply (normalFormula_eval vectorNegativeZeroGraph ![q,K,p]).mpr
    simp [vectorNegativeZeroGraph,vectorNegativeZeroP,q]
  · rw [e2,rawVectorOne_eval,eval_stage]
    exact vectorZero_negative K p he

/-- Actual vector rank formulas, with the argument left bound and K fixed. -/
def literalSeed (K : V) : F V 0 :=
  ∀' (((⌜SNT⌝ : F V 1) ⋏ ∼oneMatrix 0 (Internal.template vectorNamedProvability 0 K)) ➝
    (∃' (((⌜G0⌝ : F V 3).subst ![#'0,(SNum K).bShift.bShift,#'1]) ⋏
      ((oneMatrix 0 (Internal.template vectorNamedProvability 1 K)).subst
        (![ #'0 ] : Bootstrapping.SemitermVec V ℒₒᵣ 1 2)))))

theorem literalSeed_formula_exact (K : V) :
    (⌜seedMatrixExternal⌝ : F V 1).subst ![SNum K] = literalSeed K := by
  rw [literalSeed,vectorZero_open,vectorOne_open]
  simp [seedMatrixExternal,quoteSubst,Bootstrapping.Semiformula.substs_substs,W0,
    Bootstrapping.SemitermVec.q,Matrix.comp_vecCons',Fin.succ]
  congr 1
  funext i
  fin_cases i
  · apply Bootstrapping.Semiterm.ext
    change termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral K)) =
        termSubst ℒₒᵣ (?[ (^#0 : V)]) (termBShift ℒₒᵣ (successorNumeral K))
    have hv := Bootstrapping.SemitermVec.isSemitermVec (L:=ℒₒᵣ) (![ #'0 ] :
      Bootstrapping.SemitermVec V ℒₒᵣ 1 2)
    have hv' : IsSemitermVec ℒₒᵣ (1:V) 2 (?[ (^#0 : V)]) := by
      simpa only [Nat.cast_one,Nat.cast_ofNat, Bootstrapping.SemitermVec.val,
        Bootstrapping.Semiterm.bvar,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_zero] using hv
    simp only [successorNumeral_termBShift,successorNumeral_termSubst K hv']
  · rfl

end
end PropSnd.NumeralRule.NativeVectorNegativeSeed
