import TruthLib.ModelTheory.EndChains
import TruthLib.RigidityArithmeticUpperTowerBase

/-! Every stage remains an elementary initial segment of the union. The proof factors each element below an old bound through the individual predecessor embeddings. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 600000

namespace Stages
variable (C : Stages) {m n : ℕ}

noncomputable def transit (h : m ≤ n) : C.dom m → C.dom n := C.chain.map h

@[simp] theorem transit_self (x : C.dom m) : C.transit le_rfl x = x :=
  C.chain.map_self x

theorem transit_succ (h : m ≤ n) (x : C.dom m) :
    C.transit (h.trans n.le_succ) x = C.step n (C.transit h x) :=
  C.chain.map_succ h x

@[simp] theorem point_transit (h : m ≤ n) (x : C.dom m) :
    C.point n (C.transit h x) = C.point m x := C.chain.of_map h x

@[simp] theorem point_step (x : C.dom m) :
    C.point (m+1) (C.step m x) = C.point m x := by
  simpa only [C.transit_succ (le_refl m),C.transit_self] using
    C.point_transit ((le_refl m).trans m.le_succ) x

theorem point_injective (n : ℕ) : Function.Injective (C.point n) :=
  Tarski.Structure.EmbeddingClass.map_inj (C.chain.of n)

theorem point_lt (x y : C.dom n) : C.point n x < C.point n y ↔ x < y := by
  have h := C.chain.rel_mk (n:=n) Language.LT.lt ![x,y]
  change C.raw.rel Language.LT.lt (C.point n ∘ ![x,y]) ↔ x < y at h
  change C.raw.rel Language.LT.lt ![C.point n x,C.point n y] ↔ x < y
  rw [show C.point n ∘ ![x,y] = ![C.point n x,C.point n y] by apply funext; simp [Fin.forall_fin_succ]] at h
  exact h

theorem transit_initial (h : m ≤ n) (x : C.dom m) (y : C.dom n) (hy : y < C.transit h x) :
    ∃ z, C.transit h z = y := by
  have hi := ModelTheory.EndChains.map_initial C.chain (ℬ:=ℬ[<, ℒₒᵣ])
    (fun i => (C.step i).isInitial) h
  exact hi.initial (R:=Semiformula.Operator.LT.lt) (Set.mem_singleton _) x y hy

theorem point_initial (x : C.dom n) (y : C.Limit) (hy : y < C.point n x) :
    ∃ z, C.point n z = y := by
  have hi := ModelTheory.EndChains.of_initial C.chain (ℬ:=ℬ[<, ℒₒᵣ])
    (fun i => (C.step i).isInitial) n
  apply hi.initial (R:=Semiformula.Operator.LT.lt) (Set.mem_singleton _)
    (show C.chain n from x) y
  exact hy

noncomputable def embedding (n : ℕ) : C.dom n ↪ₛ[ℒₒᵣ] C.Limit where
  toFun := C.point n
  toFun_inj := C.point_injective n
  func' := by
    intro k f v
    have hs := C.limit_structure; unfold inferInstance at hs; rw [hs]
    exact (C.chain.func_mk (n:=n) f v).symm
  rel' := by
    intro k r v h
    have hs := C.limit_structure; unfold inferInstance at hs; rw [hs]
    exact (C.chain.rel_mk (n:=n) r v).mpr h
  rel_inv' := by
    intro k r v h
    have hs := C.limit_structure; unfold inferInstance at hs; rw [hs] at h
    exact (C.chain.rel_mk (n:=n) r v).mp h

noncomputable def stageEnd (n : ℕ) : C.dom n ⊆ₑ C.Limit :=
  EndExtension.ofInitial (C.embedding n) C.point_initial

theorem stageEnd_elementary (n : ℕ) :
    IsElementary (fun {_} _ => True) (C.stageEnd n).emb := by
  intro k φ _ e f
  change φ.Eval (C.point n ∘ e) (C.point n ∘ f) ↔ _
  have hs := C.limit_structure; unfold inferInstance at hs; rw [hs]
  exact C.chain.isElementary_of n (φ:=φ) trivial e f

instance limit_pa : (C.Limit)↓[ℒₒᵣ] ⊧* 𝗣𝗔 :=
  ⟨fun φ h => (IsElementary.models_iff (C.stageEnd_elementary 0) φ).mpr <|
    Semantics.modelsSet_iff.mp (C.pa 0) h⟩

end Stages

end TruthLib.RigidityArithmeticUpper.Tower
