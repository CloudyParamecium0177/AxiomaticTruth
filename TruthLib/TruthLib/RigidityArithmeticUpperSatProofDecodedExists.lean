import TruthLib.RigidityArithmeticUpperSatProofPackForward

/-! The one-variable packed and raw bounded readers agree by a native PA
proof, uniformly at internal length and matrix codes. Here the only
quantifier being compared is the single coded tuple quantifier, not
already an unbounded block of individual coordinates. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 650000

theorem dec_surjective_internal {W : Type*} [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (s : W) : ∃ a : W, dec a = s := by
  induction s using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => exact ⟨0,dec_zero⟩
  case adjoin x s ih =>
    obtain ⟨a,rfl⟩ := ih
    exact ⟨ppair x a,dec_ppair x a⟩

noncomputable def decodedExistsCompare : ArithmeticSemisentence 2 :=
  “k p. (∃ a, !assignmentLengthDef.val k a ∧ !psatDef.val a p) ↔
    (∃ s, !lenDef.val k s ∧ !boundedSatisfied.sigma.val s p)”

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def nativeRawBoundedSat {n : ℕ} (p : M) (e : Bootstrapping.Semiterm M ℒₒᵣ n) :
    Bootstrapping.Semiformula M ℒₒᵣ n :=
  (⌜boundedSatisfied.sigma.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![e, 𝕹 p]

theorem decodedExistsCompare_iff {W : Type*} [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (k p : W) : W ⊧/![k,p] decodedExistsCompare := by
  have hl (k a : W) : (W ⊧/![k,a] assignmentLengthDef.val) ↔ k = len (dec a) := by
    simp [assignmentLengthDef,Matrix.comp_vecCons'']
  have hb (s p : W) : (W ⊧/![s,p] boundedSatisfied.sigma.val) ↔ BoundedSatisfied s p :=
    (BoundedSatisfied.defined (V := W)).iff_delta_sigma
  rw [show (W ⊧/![k,p] decodedExistsCompare) ↔
      ((∃ a, k = len (dec a) ∧ BoundedSatisfied (dec a) p) ↔
       ∃ s, k = len s ∧ BoundedSatisfied s p) by
    simp [decodedExistsCompare,LogicalConnective.Prop.iff_eq,Matrix.comp_vecCons'',hl,hb]]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨dec a,ha⟩
  · rintro ⟨s,hs⟩
    obtain ⟨a,rfl⟩ := dec_surjective_internal s
    exact ⟨a,hs⟩

theorem tprovable_decodedExistsCompare (k p : M) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⌜decodedExistsCompare⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 k,𝕹 p] :=
  tprovable_subst_numeral_of_models (T := (𝗣𝗔 : ArithmeticTheory)) (φ := decodedExistsCompare)
    (fun W _ _ e => by
      have he : (![e 0,e 1] : Fin 2 → W) = e := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        have hj : j = 0 := Fin.eq_zero j
        subst j
        rfl
      exact (congrArg (fun v : Fin 2 → W => W ⊧/v decodedExistsCompare) he).mp
        (decodedExistsCompare_iff (e 0) (e 1))) ![k,p]

end TruthLib.RigidityArithmeticUpper.SatBlock
