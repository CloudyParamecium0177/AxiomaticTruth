import TruthLib.RigidityArithmeticUpperRelativeEndEmbedding
import TruthLib.RigidityArithmeticUpperSatCSInherit

/-! A countable arithmetic direct limit of elementary end extensions. We retain the actual stage embeddings, not just elementary equivalence of the endpoints. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 600000

/-- Arithmetic data of successive relative Henkin extensions. -/
structure Stages where
  dom : ℕ → Type
  [arith : ∀ i, ORingStructure (dom i)]
  [pa : ∀ i, (dom i)↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  [small : ∀ i, Countable (dom i)]
  step : ∀ i, dom i ⊆ₑ dom (i+1)
  elem : ∀ i, IsElementary (fun {_} _ => True) (step i).emb

attribute [instance] Stages.arith Stages.pa Stages.small

namespace Stages
variable (C : Stages)

def chain : ElementaryChain ℒₒᵣ where
  chain := C.dom
  step i := ⟨(C.step i).emb,C.elem i⟩

def Limit := C.chain.Union

noncomputable def point (i : ℕ) : C.dom i → C.Limit := C.chain.of i

theorem represented (i : ℕ) (y : C.Limit) : ∃ j ≥ i, ∃ x, y = C.point j x :=
  by
    obtain ⟨j,h,x,hx⟩ := C.chain.exists_eq_of_le i y
    exact ⟨j,h,x,hx⟩

instance limit_countable : Countable C.Limit := by
  let f : (Σ i, C.dom i) → C.Limit := fun z => C.point z.1 z.2
  apply Function.Surjective.countable (f:=f)
  intro y
  obtain ⟨j,_,x,rfl⟩ := C.represented 0 y
  exact ⟨⟨j,x⟩,rfl⟩

@[instance_reducible] noncomputable def raw : Tarski.Structure ℒₒᵣ C.Limit :=
  (inferInstance : Tarski.Structure ℒₒᵣ C.chain.Union)

noncomputable instance limit_arith : ORingStructure C.Limit where
  zero := C.raw.func Language.Zero.zero ![]
  one := C.raw.func Language.One.one ![]
  add a b := C.raw.func Language.Add.add ![a,b]
  mul a b := C.raw.func Language.Mul.mul ![a,b]
  lt a b := C.raw.rel Language.LT.lt ![a,b]

theorem raw_eq (x y : C.Limit) : C.raw.rel Language.Eq.eq ![x,y] ↔ x = y := by
  obtain ⟨i,_,a,rfl⟩ := C.represented 0 x
  obtain ⟨j,h,b,rfl⟩ := C.represented i y
  have he : C.point i a = C.point j (C.chain.map h a) := (C.chain.of_map h a).symm
  rw [he]
  have hr := C.chain.rel_mk (n:=j) Language.Eq.eq ![C.chain.map h a,b]
  have hh : C.raw.rel Language.Eq.eq ![C.point j (C.chain.map h a),C.point j b] ↔
      C.chain.map h a = b := by
    change C.raw.rel Language.Eq.eq (C.point j ∘ ![C.chain.map h a,b]) ↔
      (C.chain.map h a : C.dom j) = b at hr
    rw [show C.point j ∘ ![C.chain.map h a,b] = ![C.point j (C.chain.map h a),C.point j b] by apply funext; simp [Fin.forall_fin_succ]] at hr
    exact hr
  exact hh.trans (Tarski.Structure.EmbeddingClass.map_inj (C.chain.of j)).eq_iff.symm

theorem limit_structure :
    (inferInstance : Tarski.Structure ℒₒᵣ C.Limit) = C.raw := by
  ext k f v
  · cases f with
    | zero => rw [Matrix.empty_eq v]; rfl
    | one => rw [Matrix.empty_eq v]; rfl
    | add => rw [Matrix.fun_eq_vec_two v]; rfl
    | mul => rw [Matrix.fun_eq_vec_two v]; rfl
  · cases f with
    | eq =>
      rw [Matrix.fun_eq_vec_two v]
      exact (C.raw_eq _ _).symm
    | lt => rw [Matrix.fun_eq_vec_two v]; rfl

end Stages

end TruthLib.RigidityArithmeticUpper.Tower
