import TruthLib.RigidityReflectionSpecifiedStageCut

/-! Exact native Foundation derivation-tree window. The theory and all
native proof numbers are kept fixed; later a bounded checker can certify
the individual native rule rows of this window. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (T : ArithmeticTheory) [T.Δ₁]

def NativeProofWindow (d p S : V) : Prop :=
  fstIdx d = {p} ∧ d ∈ S ∧
     ∀ i ∈ S, Derivation.Phi T {j : V | j ∈ S} i

theorem nativeDerivationWindow_complete (d : V) (hd : Derivation T d) :
    ∃ S : V, d ∈ S ∧ ∀ i ∈ S, Derivation.Phi T {j : V | j ∈ S} i := by
  let f := Derivation.construction (V := V) T
  change f.Fixpoint ![] d at hd
  obtain ⟨s,hs⟩ := (f.fixpoint_iff_succ (v := ![])).mp hd
  refine ⟨f.limSeq ![] (s+1),hs,?_⟩
  intro i hi
  have hrow := (f.mem_limSeq_succ_iff (v := ![])).mp hi |>.2
  exact f.monotone (fun j hj => f.limSeq_cumulative (v := ![]) (by simp) hj) hrow

theorem nativeDerivationWindow_sound (S : V)
    (hr : ∀ i ∈ S, Derivation.Phi T {j : V | j ∈ S} i) :
    ∀ d : V, d ∈ S → Derivation T d := by
  intro d
  induction d using ISigma1.pi1_order_induction
  · definability
  case ind d ih =>
    intro hd
    let f := Derivation.construction (V := V) T
    have hp : f.Φ ![] {j : V | j ∈ S} d := hr d hd
    have hc : f.Φ ![] {j : V | j ∈ S ∧ j < d} d :=
      Fixpoint.Construction.StrongFinite.strong_finite (c := f) hp
    change f.Fixpoint ![] d
    apply f.case.mpr
    exact f.monotone (C := {j : V | j ∈ S ∧ j < d})
      (C' := {j : V | f.Fixpoint ![] j}) (fun j hj => ih j hj.2 hj.1) hc

theorem nativeProofWindow_exact (d p : V) :
    (∃ S : V, NativeProofWindow T d p S) ↔ Proof T d p := by
  constructor
  · rintro ⟨S,e,h,hr⟩
    exact ⟨e,nativeDerivationWindow_sound T S hr d h⟩
  · rintro ⟨e,h⟩
    obtain ⟨S,hm,hr⟩ := nativeDerivationWindow_complete T d h
    exact ⟨S,e,hm,hr⟩

theorem specifiedStage_sameProofWindow (d p : V) :
    (∃ S : V, NativeProofWindow specifiedStageAxiomTheory d p S) ↔
      Proof specifiedStageAxiomTheory d p :=
  nativeProofWindow_exact _ _ _

#print axioms nativeProofWindow_exact
#print axioms specifiedStage_sameProofWindow
end
end TruthLib.RigidityFullReflection
