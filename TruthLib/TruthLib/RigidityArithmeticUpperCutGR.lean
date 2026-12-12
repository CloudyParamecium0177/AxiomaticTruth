import TruthLib.RigidityArithmeticUpperRelativeOldRangeTrace
import TruthLib.RigidityArithmeticUpperNormalizerCorrect
import TruthLib.RigidityArithmeticUpperCutQuotes

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (T : ArithmeticTheory) [T.Δ₁]

noncomputable def finiteReflectionProof : ArithmeticSemisentence 2 :=
  “f p. ∃ s, !insertDef s p 0 ∧ !(finiteRelativeDerivable T) f s”

theorem finiteReflectionProof_iff (f p : M) :
    (M ⊧/![f,p] (finiteReflectionProof T)) ↔ RelativeProvable T (fun r => r ∈ f) p := by
  simp [finiteReflectionProof,finiteRelativeDerivable_iff,RelativeDerivable,RelativeProvable,
    singleton_eq_insert,emptyset_def]

abbrev cutConst {n : ℕ} : ClosedSemiterm L n :=
  FirstOrder.Semiterm.func (.inr .cutoff) ![]

abbrev cutZero {n : ℕ} : ClosedSemiterm L n :=
  FirstOrder.Semiterm.func (.inl (Language.Zero.zero : (ℒₒᵣ).Func 0)) ![]

def cutoffSatAt {n : ℕ} (i j : Fin n) : Semisentence L n :=
  FirstOrder.Semiformula.rel (.inr .sat) ![#i,#j]

def cutoffTrueAt {n : ℕ} (i : Fin n) : Semisentence L n :=
  FirstOrder.Semiformula.rel (.inr .sat) ![#i,cutZero]

noncomputable def cutoffSentenceAt {n : ℕ} (i : Fin n) : Semisentence L n :=
  (FirstOrder.Semiformula.lMap inclusion (Arithmetic.Bootstrapping.isSentence ℒₒᵣ).val)/[#i]

def cutoffPremiss {I : Tarski.Structure L M} (p : M) : Prop :=
  (ℒₒᵣ).IsSentence p ∧ I.rel (.inr .sat) ![p,0]

noncomputable def cutoffSentScope : Semisentence L 1 :=
  cutoffSentenceAt 0 ⋏ (FirstOrder.Semiformula.lMap inclusion sigmaPullbackGraph.val)/[cutConst,cutZero,#0]

noncomputable def cutoffGR : Sentence L :=
  ∀¹ (cutoffSentScope 🡒
    ((∃¹ ((FirstOrder.Semiformula.lMap inclusion (finiteReflectionProof T))/[#0,#1] ⋏
      (∀¹ ((FirstOrder.Semiformula.lMap inclusion bitDef.val)/[#0,#1] 🡒 (cutoffSentenceAt 0 ⋏ cutoffTrueAt 0))))) 🡒
     cutoffTrueAt 0))

/-- This classifier matches exactly the one explicit native Cut-language
sentence, using the unchanged lower arithmetic proof checker. -/
def cutoffGRAxiom (p : M) : Prop := p = (⌜cutoffGR T⌝ : M)

theorem cutoffGRAxiom_sentential {p : M} (h : cutoffGRAxiom T p) : L.IsSentence p := by
  obtain rfl : p = (⌜cutoffGR T⌝ : M) := h
  exact Language.IsSemisentence.quote (V:=M) (cutoffGR T)

variable [I : Tarski.Structure L M]
variable (hI : I.lMap inclusion = (inferInstance : Tarski.Structure ℒₒᵣ M))


noncomputable def cutoffValue : M := I.func (.inr .cutoff) ![]

def cutoffTrue (p : M) : Prop := I.rel (.inr .sat) ![p,0]

include hI in
omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem cutZero_readout {n : ℕ} (v : Fin n → M) :
    (cutZero : ClosedSemiterm L n).val v Empty.elim = (0:M) := by
  have e := congrArg (fun J : Tarski.Structure ℒₒᵣ M => J.func Language.Zero.zero ![]) hI
  change I.func (.inl Language.Zero.zero) (fun i : Fin 0 =>
    (( ![] : Fin 0 → ClosedSemiterm L n) i).val v Empty.elim) = (0:M)
  have hv : (fun i : Fin 0 => (( ![] : Fin 0 → ClosedSemiterm L n) i).val v Empty.elim) = ![] := by
    funext i
    exact Fin.elim0 i
  rw [hv]
  exact e

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem cutConst_readout {n : ℕ} (v : Fin n → M) :
    (cutConst : ClosedSemiterm L n).val v Empty.elim = cutoffValue (I:=I) := by
  change I.func (.inr .cutoff) (fun i : Fin 0 =>
    (( ![] : Fin 0 → ClosedSemiterm L n) i).val v Empty.elim) = I.func (.inr .cutoff) ![]
  congr 1
  funext i
  exact Fin.elim0 i

include hI in
omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem cutoffTrueAt_readout {n : ℕ} (i : Fin n) (v : Fin n → M) :
    (cutoffTrueAt i).Evalb v ↔ cutoffTrue (I:=I) (v i) := by
  unfold cutoffTrueAt cutoffTrue
  change I.rel (.inr .sat) (fun j => (![ #i, cutZero] j : ClosedSemiterm L n).val v Empty.elim) ↔ _
  have e : (fun j => (![ #i, cutZero] j : ClosedSemiterm L n).val v Empty.elim) = ![v i, (0:M)] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ k =>
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      exact cutZero_readout (I:=I) hI v
  rw [e]

include hI in
theorem cutoffGR_readout :
    (cutoffGR T).Evalb (![] : Fin 0 → M) ↔
      ∀ p, (ℒₒᵣ).IsSentence p ∧ SigmaPullback (cutoffValue (I:=I)) 0 p →
        (∃ f : M, RelativeProvable T (· ∈ f) p ∧ ∀ q ∈ f, cutoffPremiss (I:=I) q) →
        cutoffTrue (I:=I) p := by
  simp only [cutoffGR,FirstOrder.Semiformula.Evalb,FirstOrder.Semiformula.eval_all]
  simp [cutoffSentScope,cutoffSentenceAt,cutoffPremiss,cutoffTrue,FirstOrder.Semiformula.eval_substs,eval_lift inclusion hI,
    cutoffTrueAt_readout (I:=I) hI,cutZero_readout (I:=I) hI,cutConst_readout,sigmaPullbackGraph_iff,
    finiteReflectionProof_iff,bit_defined.iff,Matrix.comp_vecCons'']

include hI in
theorem cutoffGR_readout_relative
    (hcode : LocallyCoded (cutoffPremiss (I:=I))) :
    (cutoffGR T).Evalb (![] : Fin 0 → M) ↔
      ∀ p, (ℒₒᵣ).IsSentence p ∧ SigmaPullback (cutoffValue (I:=I)) 0 p →
        RelativeProvable T (cutoffPremiss (I:=I)) p → cutoffTrue (I:=I) p := by
  rw [cutoffGR_readout (I:=I) T hI]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  apply imp_congr_left
  have hf := relativeProvable_iff_finite T hcode (p:=p)
  simpa only [and_comm] using hf.symm

end TruthLib.RigidityArithmeticUpper.CutLanguage
