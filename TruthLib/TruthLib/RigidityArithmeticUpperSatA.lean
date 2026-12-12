import TruthLib.RigidityArithmeticUpperSatCode
import TruthLib.RigidityArithmeticUpperNormalizerCorrect
import Mathlib.Tactic.NormNum

/-! Literal code of the arithmetical `Sat_a(p,e)` family for the
specified compiler's internal fixed-cutoff pullback. This file
constructs actual formula codes, not a uniform external arithmetic
truth predicate. Correctness in the interpreted model is separate. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The stated cutoff is checked on the source code via the literal
compiler graph and its exact pullback. The chosen prefix and matrix
come from the same native result state. -/
noncomputable def frontGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “a v m p e. ∃ n c d, !lenDef n e ∧ !sigmaPullbackGraph a n p ∧
    !compileGraph c n p ∧ !pi₁Def d c ∧ !pi₁Def v d ∧ !pi₂Def m d”

theorem frontGraph_iff (a v m p e : M) :
    frontGraph.val.Eval ![a,v,m,p,e] Empty.elim ↔
      SigmaPullback a (len e) p ∧
        v = π₁ (π₁ (compile (len e) p)) ∧ m = π₂ (π₁ (compile (len e) p)) := by
  simp [frontGraph,sigmaPullbackGraph_iff,compileGraph_iff,Matrix.comp_vecCons'']

/-- Under ∃v∃m the actual slots are m,v,p,e. The cutoff is a genuine
closed numeral term, even when its input arithmetical value is
nonstandard. -/
noncomputable def frontArgs (a : M) : M :=
  ?[numeral a,(^#(1:M)),(^#(0:M)),(^#(2:M)),(^#(3:M))]

noncomputable def readerArgs (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : M :=
  ?[(^#(1:M)),(^#(3:M)),(^#(0:M))]

theorem frontArgs_wellFormed (a : M) : IsSemitermVec ℒₒᵣ (5:M) 4 (frontArgs a) := by
  have h3 : IsSemiterm ℒₒᵣ (4:M) (^#(3:M)) := by simp; norm_num
  have h2 : IsSemiterm ℒₒᵣ (4:M) (^#(2:M)) := by simp; norm_num
  have h0 : IsSemiterm ℒₒᵣ (4:M) (^#(0:M)) := by simp
  have h1 : IsSemiterm ℒₒᵣ (4:M) (^#(1:M)) := by simp
  have hnil : IsSemitermVec ℒₒᵣ (0:M) 4 0 := by simp
  have h := ((((hnil.adjoin h3).adjoin h2).adjoin h0).adjoin h1).adjoin (numeral_semiterm 4 a)
  have e : (0:M)+1+1+1+1+1 = 5 := by norm_num
  simpa only [e,frontArgs] using h

theorem readerArgs_wellFormed :
    IsSemitermVec ℒₒᵣ (3:M) 4 (readerArgs M) := by
  simp [readerArgs]
  norm_num

noncomputable def satCode (a : M) : M :=
  ^∃ (^∃ (subst ℒₒᵣ (frontArgs a) (⌜frontGraph.val⌝ : M) ^⋏
    subst ℒₒᵣ (readerArgs M) (sigmaReaderCode a)))

theorem satCode_wellFormed (a : M) : IsSemiformula ℒₒᵣ (2:M) (satCode a) := by
  have hf := (Sentence.quote_isSemiformula (V := M) frontGraph.val).subst (frontArgs_wellFormed a)
  have hs := (reader_wellFormed a).1.subst (readerArgs_wellFormed (M := M))
  have hn : (2:M)+1+1 = 4 := by norm_num
  simp [satCode,hn,hf,hs]

noncomputable def satSemiformula (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
  ⟨satCode a,satCode_wellFormed a⟩

theorem satSemiformula_val (a : M) : (satSemiformula a).val = satCode a := rfl

end TruthLib.RigidityArithmeticUpper.SatBlock
