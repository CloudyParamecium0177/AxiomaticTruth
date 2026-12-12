import TruthLib.Arithmetic.PredicateLanguage
import TruthLib.EAPaperFixedCompilerGraph
import TruthLib.EAPaperInstanceGraphClosing
import TruthLib.EAFixedGraphWords
import Foundation.FirstOrder.Tarski.Model

/-! The actual parameter-free object-language formulas for the two
interpretations. The source predicate is a single relation with the
specified arity; satisfaction is binary, not a unary pair-code predicate. -/
set_option linter.style.haveILetI false

namespace TruthLib.EAPaperDefinitionFormulas
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open EAPaperFixedCompilerGraph EAPaperLeafChildGraph EAPaperInstanceGraph
open TruthLib.EAStrings

section header
open EAFieldLexer EAWordConstructors
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
set_option maxHeartbeats 1300000 in
theorem existsZeroHeader : variableToken (9:V) 0 = 50 := by
  rw [variableToken,show nameWidth (0:V)=0 by simp [nameWidth]]
  change append (append (append (block 4 9) (block 0 (EA.under 0))) (block 1 0)) (block 0 0) = _
  have h0 : block (0:V) 0 = 1 := by simp [block]
  have hu : EA.under (0:V) = 0 := by simp [EA.under]
  rw [hu,h0,append_one (block_pos ..), append_one (append_pos ..),
    append_block (block_pos ..) (by simp : (0:V) < Exp.exp 1)]
  have hexp : Exp.exp (4:V)=16 := by
    rw [show (4:V)=1+1+1+1 by norm_num,EA.exp_add,EA.exp_add,EA.exp_add]
    simp
    norm_num
  simp [block,hexp]
  norm_num

theorem attachExistsZero (f : V) : append 50 f = EAFixedGraphWords.ex 0 f := by
  unfold EAFixedGraphWords.ex EAFixedGraphWords.bind
  rw [existsZeroHeader]

end header

/-- The actual quantified-sentence compiler for either target convention. -/
noncomputable def paperCompile (closed : Bool) : ArithmeticSemisentence 2 :=
  compilerGraph closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph
    (if closed then Jterm else Jnum)

/-- CS→CT: D is read at the generated F and its one-element
canonical assignment. No arithmetical parameter is supplied. -/
noncomputable def truthFromSatisfaction (closed : Bool) : Semisentence (Expanded 2) 1 :=
  let g : Semisentence (Expanded 2) 2 := liftAr (paperCompile closed)
  let h : Semisentence (Expanded 2) 2 := liftAr mkSeq₁Def.val
  “s. ∃ f, ∃ a, !g f s ∧ !h a s ∧ !(sourceAtom 2) f a”

def bindZeroGraph : ArithmeticSemisentence 2 :=
  “b f. !appendGraph.val b 50 f”

/-- CT→CS: close by actual numerals, compile the closed result using the
numeral target, and apply source truth to the literal numerator instance
of F. A binder token for ∃x with x=0 has leading-one word 50. -/
noncomputable def satisfactionFromTruth : Semisentence (Expanded 1) 2 :=
  let cl : Semisentence (Expanded 1) 3 := liftAr EAPaperInstanceGraphClosing.closingGraph
  let fg : Semisentence (Expanded 1) 2 := liftAr (paperCompile false)
  let inst : Semisentence (Expanded 1) 3 := liftAr Jnum
  let cat : Semisentence (Expanded 1) 2 := liftAr bindZeroGraph
  “s a. ∃ c, ∃ f, ∃ b, ∃ z, !cl c s a ∧ !fg f c ∧ !cat b f ∧ !inst b c z ∧
    !(sourceAtom 1) z”

section evaluation
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem truthFromSatisfaction_eval (closed : Bool) (D : V → V → Prop) (s : V) :
    (truthFromSatisfaction closed).Eval
      (s := expandedStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim ↔
      ∃ f, (V ⊧/![f,s] (paperCompile closed)) ∧ D f !⟦s⟧ := by
  letI : Tarski.Structure (PredLang 2) V := predicateStructure (fun v => D (v 0) (v 1))
  simp [truthFromSatisfaction,liftAr_eval,sourceAtom_eval,EA.mkSeq₁_defined.iff]

/-- The header graph tests that the suffix is a genuine nonempty code.
The composition and the stand-alone unary formula use precisely this test. -/
theorem bindZeroGraph_eval (v : Fin 2 → V) :
    (V ⊧/v bindZeroGraph) ↔ 0 < v 1 ∧ v 0 = append 50 (v 1) := by
  have pos : (0 : V) < 50 := by exact_mod_cast (by decide : (0 : ℕ) < 50)
  simp [bindZeroGraph,eval_appendGraph,numeral_eq_natCast,pos]

theorem satisfactionFromTruth_eval (T : V → Prop) (s a : V) :
    satisfactionFromTruth.Eval (s := expandedStructure (fun v => T (v 0))) ![s,a] Empty.elim ↔
       ∃ c f b z, (V ⊧/![c,s,a] EAPaperInstanceGraphClosing.closingGraph) ∧
         (V ⊧/![f,c] (paperCompile false)) ∧
         (0 < f ∧ b = append 50 f) ∧ (V ⊧/![b,c,z] Jnum) ∧ T z := by
  letI : Tarski.Structure (PredLang 1) V := predicateStructure (fun v => T (v 0))
  simp [satisfactionFromTruth,liftAr_eval,sourceAtom_eval,bindZeroGraph_eval]

/-- Evaluation of the actual object-language predicate is the intended
closed-root graph plus a single call to the original binary predicate. -/
theorem truthFromSatisfaction_readout (closed : Bool) (D : V → V → Prop) (s : V) :
    (truthFromSatisfaction closed).Eval
      (s := expandedStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim ↔
      ∃ i, ClosedRoot s i ∧
        D (EAFormulaTemplates.F
          (EAFixedGraphWords.templates closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph
            (if closed then Jterm else Jnum))
          EATypedFormulaTemplates.skeleton (EAFieldLexer.rawTokens s) i) !⟦s⟧ := by
  rw [truthFromSatisfaction_eval]
  constructor
  · rintro ⟨f,hf,hD⟩
    rcases (compilerGraph_spec closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph
      (if closed then Jterm else Jnum) ![f,s]).1 hf with ⟨t,n,i,ht,hn,hi,hs,he,hc,hcode⟩
    dsimp at ht hcode
    subst t
    exact ⟨i,⟨hi.trans hn,hs,he,hc⟩,hcode ▸ hD⟩
  · rintro ⟨i,hi,hD⟩
    let t := EAFieldLexer.rawTokens s
    let f := EAFormulaTemplates.F
      (EAFixedGraphWords.templates closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph
        (if closed then Jterm else Jnum))
      EATypedFormulaTemplates.skeleton t i
    refine ⟨f,?_,hD⟩
    exact (compilerGraph_spec closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph
      (if closed then Jterm else Jnum) ![f,s]).2
      ⟨t,EA.lh t,i,rfl,rfl,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,rfl⟩

end evaluation

end TruthLib.EAPaperDefinitionFormulas
