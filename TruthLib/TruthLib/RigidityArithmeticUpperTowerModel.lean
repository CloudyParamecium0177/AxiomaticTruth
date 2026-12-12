import TruthLib.ModernPAReflectionClosed
import TruthLib.RigidityArithmeticUpperTowerCT0
import TruthLib.RigidityArithmeticUpperTowerCompact
import TruthLib.RigidityArithmeticUpperTowerSuccessor

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open CutLanguage
set_option maxHeartbeats 2200000
set_option maxRecDepth 2200

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem closed_single {t : M} (ht : (ℒₒᵣ).IsClosedSemiterm 0 t) :
    ClosedList (?[t] : M) := by
  intro i hi
  have hi' : i = 0 := lt_one_iff_eq_zero.mp (by simpa using hi)
  subst i
  simpa using ht

theorem NativeCT0.regular₁ {T : M → Prop} (h : NativeCT0 T) {p t u : M}
    (hp : (ℒₒᵣ).IsSemisentence 1 p)
    (ht : (ℒₒᵣ).IsClosedSemiterm 0 t) (hu : (ℒₒᵣ).IsClosedSemiterm 0 u)
    (he : termVal (0:M) t = termVal (0:M) u) :
    T (substs1 ℒₒᵣ t p) ↔ T (substs1 ℒₒᵣ u p) := by
  apply h.regular (p:=p) (closed_single ht) (closed_single hu) (by simpa using hp) (by simp)
  intro i hi
  have hi' : i = 0 := lt_one_iff_eq_zero.mp (by simpa using hi)
  subst i
  simpa using he

/-- The truth predicate in a countable model, with actual bit tables for
its arbitrary bounded initial segments. These tables will be constructed,
not assumed, for the model delivered by the tower theorem. -/
structure CountableCT where
  carrier : Type
  [arith : ORingStructure carrier]
  [pa : carrier↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  [small : Countable carrier]
  T : carrier → Prop
  ct : NativeCT0 T
  coded : LocallyCoded T

attribute [instance] CountableCT.arith CountableCT.pa CountableCT.small

/-- No restriction to quoted standard conclusions or standard proofs. -/
theorem CountableCT.reflects (A : CountableCT) {p : A.carrier}
    (hp : (ℒₒᵣ).IsSentence p) (pr : Provable 𝗣𝗔 p) : A.T p :=
  FirstOrderReflection.PA_reflects_of_regular_trace
    (traceInduction_of_locallyCoded A.coded) A.ct.clauses A.ct.negate A.ct.regular₁ hp pr

theorem CountableCT.consistent (A : CountableCT) :
    A.carrier↓[ℒₒᵣ] ⊧ 𝗣𝗔.consistent.val :=
  FirstOrderReflection.PA_consistency_of_regular_trace
    (traceInduction_of_locallyCoded A.coded) A.ct.clauses A.ct.negate A.ct.regular₁

theorem model_of_seed (seed : ∀ n, ∃ A : Node, LiteralStage n A.cut A.sat ∧
    ∀ φ : ArithmeticSentence, (A.carrier↓[ℒₒᵣ] ⊧ φ ↔ M↓[ℒₒᵣ] ⊧ φ)) :
    ∃ A : CountableCT, ∀ φ : ArithmeticSentence,
      (A.carrier↓[ℒₒᵣ] ⊧ φ ↔ M↓[ℒₒᵣ] ⊧ φ) := by
  obtain ⟨P,hp,h⟩ := literal_panels
    (fun A => ∀ φ : ArithmeticSentence, (A.carrier↓[ℒₒᵣ] ⊧ φ ↔ M↓[ℒₒᵣ] ⊧ φ)) seed
  let F := (Compact.ladder P).fragments (Compact.covers P h)
  let A : CountableCT := {
    carrier := (Compact.ladder P).thin.Limit
    T := F.TrueSentence
    ct := F.native_ct0 ((Compact.ladder P).terms (Compact.covers P h))
    coded := F.locally_coded }
  refine ⟨A,?_⟩
  intro φ
  constructor
  · intro hφ
    obtain ⟨k,hk⟩ := ((Compact.los_sentence P 0 φ).mp
      (((Compact.ladder P).preserves_arithmetic φ).mp hφ)).exists
    exact (hp k φ).mp hk
  · intro hφ
    exact Compact.preserves P φ fun k => (hp k φ).mpr hφ

end TruthLib.RigidityArithmeticUpper.Tower
