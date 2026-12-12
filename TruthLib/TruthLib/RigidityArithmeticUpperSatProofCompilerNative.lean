import TruthLib.RigidityArithmeticUpperSatProofCompilerLocal

/-! Arbitrary-rank normalization in the native PA proof predicate. Internal Σ₁ structural induction on the original code propagates two accepted proofs and absence of free names for both matrices. This is proof existence, not an extracted derivation program. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 550000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem nativePair_compile {n p : M} (hp : (ℒₒᵣ).IsSemisentence n p) :
    NativePair n p (compile n p) := by
  suffices h : (ℒₒᵣ).IsSemisentence n p → NativePair n p (compile n p) from h hp
  apply IsSemiformula.sigma1_structural_induction (L:=ℒₒᵣ)
    (P:=fun n p => (ℒₒᵣ).IsSemisentence n p → NativePair n p (compile n p))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp.isSemiformula
  · unfold NativePair NativeOutput NativeClosedView NativeOpenIff viewCode
    definability
  · intro n k r v hr hv h
    rw [compile_atom hr hv.isUTerm]
    exact nativePair_leaf h
  · intro n k r v hr hv h
    rw [compile_natom hr hv.isUTerm]
    exact nativePair_leaf h
  · intro n h
    rw [compile_verum]
    exact nativePair_leaf h
  · intro n h
    rw [compile_falsum]
    exact nativePair_leaf h
  · intro n p q hp hq ihp ihq h
    obtain ⟨hl,hr⟩ := Language.IsSemisentence.and_iff.mp h
    rw [compile_and hp.isUFormula hq.isUFormula]
    exact ((ihp hl).joined (ihq hr) true hp hq (compile_stateView hp) (compile_stateView hq)).favored h
  · intro n p q hp hq ihp ihq h
    obtain ⟨hl,hr⟩ := Language.IsSemisentence.or_iff.mp h
    rw [compile_or hp.isUFormula hq.isUFormula]
    exact ((ihp hl).joined (ihq hr) false hp hq (compile_stateView hp) (compile_stateView hq)).favored h
  · intro n p hp ih h
    have hc := Language.IsSemisentence.all_iff.mp h
    rw [compile_all hp.isUFormula]
    exact ((ih hc).quantifyAll hc (compile_stateView hp)).favored h
  · intro n p hp ih h
    have hc := Language.IsSemisentence.exs_iff.mp h
    rw [compile_exs hp.isUFormula]
    exact ((ih hc).quantifyExs hc (compile_stateView hp)).favored h

/-- No standard bound on the source arity, syntax depth or number
of alternating blocks. Both matrices remain free-name closed. -/
theorem provable_native_compile_both {n p : M} (hp : (ℒₒᵣ).IsSemisentence n p) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) p)
        (subst ℒₒᵣ (fvarVec n) (viewCode (π₁ (compile n p))))) ∧
    Provable (𝗣𝗔 : ArithmeticTheory)
      (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) p)
        (subst ℒₒᵣ (fvarVec n) (viewCode (π₂ (compile n p))))) :=
  ⟨(nativePair_compile hp).1.2,(nativePair_compile hp).2.2⟩

theorem provable_native_compile_sentence {p : M} (hp : (ℒₒᵣ).IsSentence p) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ p (viewCode (π₁ (compile 0 p)))) ∧
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ p (viewCode (π₂ (compile 0 p)))) := by
  have h := nativePair_compile hp
  exact ⟨h.1.2.closed hp.isSemiformula h.1.1.wrapped.isSemiformula,
    h.2.2.closed hp.isSemiformula h.2.1.wrapped.isSemiformula⟩

end TruthLib.RigidityArithmeticUpper.SatBlock
