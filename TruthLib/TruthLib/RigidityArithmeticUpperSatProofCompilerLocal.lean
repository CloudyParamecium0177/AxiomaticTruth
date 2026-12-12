import TruthLib.RigidityArithmeticUpperSatProofOpenBinder

/-! Native PA normalization invariant and exact local deductions for the two outputs. The state carries both positive-first and negative-first proofs at the same original arity. -/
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

def NativeOutput (n p a : M) : Prop :=
  NativeClosedView n a ∧ NativeOpenIff n p (viewCode a)

def NativePair (n p r : M) : Prop :=
  NativeOutput n p (π₁ r) ∧ NativeOutput n p (π₂ r)

theorem nativePair_leaf {n p : M} (hp : (ℒₒᵣ).IsSemisentence n p) : NativePair n p (leaf p) := by
  simp only [NativePair,NativeOutput,NativeClosedView,viewCode,leaf,pi₁_pair,pi₂_pair,len_nil,add_zero,wrap_nil]
  exact ⟨⟨hp,NativeOpenIff.refl hp.isSemiformula⟩,hp,NativeOpenIff.refl hp.isSemiformula⟩

theorem NativePair.favored {n p r : M} (h : NativePair n p r) (hp : (ℒₒᵣ).IsSemisentence n p) :
    NativePair n p (favorBounded p r) := by
  by_cases hb : IsBounded p <;> simp [favorBounded,hb,h,nativePair_leaf hp]

theorem NativePair.joined {n p q a b : M} (ha : NativePair n p a) (hb : NativePair n q b)
    (d : Bool) (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q)
    (hA : StateView n a) (hB : StateView n b) :
    NativePair n (frontierBoolCode d p q) (joins d n a b) := by
  have hF := frontierBoolCode_typed d hp hq
  have hL := viewCode_wellFormed hA.1
  have hR := viewCode_wellFormed hB.1
  have hL' := viewCode_wellFormed hA.2.1
  have hR' := viewCode_wellFormed hB.2.1
  simp only [NativePair,joins,pi₁_pair,pi₂_pair]
  refine ⟨⟨ha.1.1.joined hb.1.1 d,?_⟩,ha.2.1.piJoined hb.2.1 d,?_⟩
  · exact (ha.1.2.boolean hb.1.2 d hp hq hL hR).chain (NativeOpenIff.sigmaMerge d hA.1 hB.1)
      hF (frontierBoolCode_typed d hL hR) (viewCode_wellFormed (sigJoin_view d hA.1 hB.1))
  · exact (ha.2.2.boolean hb.2.2 d hp hq hL' hR').chain (NativeOpenIff.piMerge d hA.2.1 hB.2.1)
      hF (frontierBoolCode_typed d hL' hR') (viewCode_wellFormed (piJoin_view d hA.2.1 hB.2.1))

theorem NativePair.quantifyAll {n p a : M} (h : NativePair (n+1) p a)
    (hp : (ℒₒᵣ).IsSemisentence (n+1) p) (ha : StateView (n+1) a) :
    NativePair n (^∀ p) (bindPi n a) := by
  have hc := h.2.1.prepended 1
  have hv := prepend_view ha.2.1 (b:=1) (Or.inr rfl)
  have hb : NativeOpenIff n (^∀ p) (viewCode (prepend 1 (π₂ a))) := by
    simpa [viewCode,prepend] using h.2.2.bind hp h.2.1.wrapped 1
  simp only [NativePair,bindPi,pi₁_pair,pi₂_pair]
  refine ⟨⟨hc.canonical,?_⟩,hc,hb⟩
  exact hb.chain (NativeOpenIff.canonize hv) (IsSemiformula.all.mpr hp.isSemiformula)
    (viewCode_wellFormed hv) (viewCode_wellFormed (canon_view hv))

theorem NativePair.quantifyExs {n p a : M} (h : NativePair (n+1) p a)
    (hp : (ℒₒᵣ).IsSemisentence (n+1) p) (ha : StateView (n+1) a) :
    NativePair n (^∃ p) (bindSig n a) := by
  have hc := h.1.1.prepended 0
  have hv := prepend_view ha.1 (b:=0) (Or.inl rfl)
  have hb : NativeOpenIff n (^∃ p) (viewCode (prepend 0 (π₁ a))) := by
    simpa [viewCode,prepend] using h.1.2.bind hp h.1.1.wrapped 0
  simp only [NativePair,bindSig,pi₁_pair,pi₂_pair]
  refine ⟨⟨hc,hb⟩,hc.dualized.canonical.dualized,?_⟩
  exact hb.chain (NativeOpenIff.dualCanonize hv) (IsSemiformula.exs.mpr hp.isSemiformula)
    (viewCode_wellFormed hv) (viewCode_wellFormed (dual_view (canon_view (dual_view hv))))

end TruthLib.RigidityArithmeticUpper.SatBlock
