import TruthLib.EAPaperLanguage

/-! Change the witness convention in a unary truth predicate. The target
selects the compiler's instance graph; the *source query* is always an
actual numeral instance. This distinction matters without regularity. -/
namespace TruthLib.EAPaperReverseEndpoint
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperDefinitionFormulas

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def rebaseGraphRead (target : Bool) (T : V → Prop) (s : V) : Prop :=
  ∃ f z, (V ⊧/![f,s] (paperCompile target)) ∧ 0 < f ∧
    (V ⊧/![EAFixedGraphWords.ex 0 f,s,z] EAPaperInstanceGraph.Jnum) ∧ T z

/-- The intermediate predicate of Paper III, Theorem 4. -/
def numeralTruthGraphRead (T : V → Prop) (s : V) : Prop := rebaseGraphRead false T s

end TruthLib.EAPaperReverseEndpoint

namespace TruthLib.EATruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open EAPaperDefinitionFormulas EAPaperLanguage EAPaperReverseEndpoint

/-- A single parameter-free formula for *both* source witness conventions.
The numeral is inserted in the compiled F-word, not substituted for an
arbitrary co-valued term in a sentence asserted by the source. -/
noncomputable def rebaseTruth (target : Bool) : PF 1 1 :=
  let fg : Semisentence (Expanded 1) 2 := liftAr (paperCompile target)
  let inst : Semisentence (Expanded 1) 3 := liftAr EAPaperInstanceGraph.Jnum
  let cat : Semisentence (Expanded 1) 2 := liftAr bindZeroGraph
  lower (“s. ∃ f, ∃ b, ∃ z, !fg f s ∧ !cat b f ∧ !inst b s z ∧ !(sourceAtom 1) z” :
    Semisentence (Expanded 1) 1)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem rebaseTruth_eval (target : Bool) (T : V → Prop) (s : V) :
    (rebaseTruth target).Eval (s := paperStructure (fun v => T (v 0))) ![s] Empty.elim ↔
      rebaseGraphRead target T s := by
  let _ : Tarski.Structure (PredLang 1) V := predicateStructure (fun v => T (v 0))
  unfold rebaseTruth
  rw [lower_eval]
  unfold rebaseGraphRead
  simp [liftAr_eval,sourceAtom_eval,bindZeroGraph_eval,attachExistsZero,and_assoc]

/-- Literally the numeral case, not just an equivalent formula. -/
noncomputable def numeralOfTruth : PF 1 1 := rebaseTruth false

theorem numeralOfTruth_eval (T : V → Prop) (s : V) :
    numeralOfTruth.Eval (s := paperStructure (fun v => T (v 0))) ![s] Empty.elim ↔
      numeralTruthGraphRead T s :=
  rebaseTruth_eval false T s

end TruthLib.EATruth
