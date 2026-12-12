import TruthLib.RigidityArithmeticUpperSatProofOpenBinder

/-! Internal uniqueness and specialization of the actual arithmetic front graph. The assignment argument may be a term with free variables. -/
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

noncomputable def nativeFrontAt (a p : M) (v m e : Term M ℒₒᵣ) : Formula M ℒₒᵣ :=
  (⌜frontGraph.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 5).subst ![𝕹 a,v,m,𝕹 p,e]

private noncomputable def nativeFrontUniqueLaw : ArithmeticSemisentence 7 :=
  “a p e v m w r. !frontGraph.val a v m p e → !frontGraph.val a w r p e →
    r = m ∧ (w = v ∧ ⊤)”

private theorem eval_nativeFrontUniqueLaw (u : Fin 7 → M) :
    M ⊧/u nativeFrontUniqueLaw := by
  simp [nativeFrontUniqueLaw,frontGraph_iff,Matrix.comp_vecCons'',LogicalConnective.Prop.arrow_eq]
  grind

theorem tprovable_nativeFront_unique (a p : M) (e v m w r : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeFrontAt a p v m e 🡒 nativeFrontAt a p w r e 🡒
      ((r ≐ m) ⋏ ((w ≐ v) ⋏ ⊤)) := by
  have h := tprovable_subst_of_PA_models (F:=nativeFrontUniqueLaw)
    (fun _ _ _ u => eval_nativeFrontUniqueLaw u)
    (![𝕹 a,𝕹 p,e,v,m,w,r] : Bootstrapping.SemitermVec M ℒₒᵣ 7 0)
  simpa [nativeFrontUniqueLaw,nativeFrontAt,typed_quote_rew_subst,
    Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail,equal_eq_equals] using h

theorem tprovable_nativeFront_numeral {a v m p e : M}
    (hf : M ⊧/![a,v,m,p,e] frontGraph.val) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeFrontAt a p (𝕹 v) (𝕹 m) (𝕹 e) := by
  have h := tprovable_subst_numeral_of_sigma1 (T:=(𝗣𝗔 : ArithmeticTheory)) frontGraph
    (w:=![a,v,m,p,e]) hf
  have he : (fun i : Fin 5 => (𝕹 (![a,v,m,p,e] i) : Term M ℒₒᵣ)) = ![𝕹 a,𝕹 v,𝕹 m,𝕹 p,𝕹 e] := by
    apply funext
    simp [Fin.forall_fin_succ]
  rw [he] at h
  exact h

theorem tprovable_nativeFront_shift {a p v m : M} {e : Term M ℒₒᵣ}
    (hf : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeFrontAt a p (𝕹 v) (𝕹 m) e) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeFrontAt a p (𝕹 v) (𝕹 m) e.shift := by
  simpa [nativeFrontAt,Bootstrapping.Semiformula.shift_substs,typed_quote_shift,
    Matrix.vecHead,Matrix.vecTail] using TProof.shift! hf

end TruthLib.RigidityArithmeticUpper.SatBlock
