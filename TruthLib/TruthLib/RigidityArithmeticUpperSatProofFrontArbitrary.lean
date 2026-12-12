import TruthLib.RigidityArithmeticUpperSatProofFrontFrame

/-! The actual front graph is discharged at every internal cutoff. The term instance uses only an object proof of assignment length; the numeral instances require just the source cutoff. -/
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

noncomputable def nativeLengthAt (n : M) (e : Term M ℒₒᵣ) : Formula M ℒₒᵣ :=
  (⌜lenDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 n,e]

private noncomputable def frontAtLength : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “a v m p n. ∃ c d, !sigmaPullbackGraph a n p ∧
    !compileGraph c n p ∧ !pi₁Def d c ∧ !pi₁Def v d ∧ !pi₂Def m d”

private theorem frontAtLength_iff (a v m p n : M) :
    (M ⊧/![a,v,m,p,n] frontAtLength.val) ↔
      SigmaPullback a n p ∧ v = π₁ (π₁ (compile n p)) ∧ m = π₂ (π₁ (compile n p)) := by
  simp [frontAtLength,sigmaPullbackGraph_iff,compileGraph_iff,Matrix.comp_vecCons'']

private noncomputable def frontLengthLaw : ArithmeticSemisentence 6 :=
  “a v m p n e. !frontAtLength.val a v m p n → !lenDef.val n e → !frontGraph.val a v m p e”

private theorem eval_frontLengthLaw (w : Fin 6 → M) : M ⊧/w frontLengthLaw := by
  simp [frontLengthLaw,frontAtLength_iff,frontGraph_iff,Matrix.comp_vecCons'',LogicalConnective.Prop.arrow_eq]
  grind

theorem tprovable_frontAt_length {a n p : M} (hp : SigmaPullback a n p) (e : Term M ℒₒᵣ) :
    let c := π₁ (compile n p)
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeLengthAt n e 🡒
      nativeFrontAt a p (𝕹 (π₁ c)) (𝕹 (π₂ c)) e := by
  let v := π₁ (π₁ (compile n p))
  let m := π₂ (π₁ (compile n p))
  have h := tprovable_subst_of_PA_models (F:=frontLengthLaw)
    (fun _ _ _ u => eval_frontLengthLaw u) (![𝕹 a,𝕹 v,𝕹 m,𝕹 p,𝕹 n,e] :
      Bootstrapping.SemitermVec M ℒₒᵣ 6 0)
  have g := tprovable_subst_numeral_of_sigma1 (T:=(𝗣𝗔 : ArithmeticTheory)) frontAtLength
    (w:=![a,v,m,p,n]) ((frontAtLength_iff a v m p n).mpr ⟨hp,rfl,rfl⟩)
  have hv : (fun i : Fin 5 => (𝕹 (![a,v,m,p,n] i) : Term M ℒₒᵣ)) = ![𝕹 a,𝕹 v,𝕹 m,𝕹 p,𝕹 n] := by
    apply funext
    simp [Fin.forall_fin_succ]
  rw [hv] at g
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⌜frontAtLength.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 5).subst ![𝕹 a,𝕹 v,𝕹 m,𝕹 p,𝕹 n] 🡒
        nativeLengthAt n e 🡒 nativeFrontAt a p (𝕹 v) (𝕹 m) e := by
    simpa [frontLengthLaw,nativeFrontAt,nativeLengthAt,typed_quote_rew_subst,
      Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] using h
  exact h' ⨀ g

theorem tprovable_nativeSatAt_compiled {a n p : M} (hp : SigmaPullback a n p) {e : Term M ℒₒᵣ}
    (he : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeLengthAt n e) :
    let c := π₁ (compile n p)
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeSatAt a p e 🡘 nativeSigmaAt a (π₁ c) (π₂ c) e :=
  tprovable_nativeSatAt_reader (tprovable_frontAt_length hp e ⨀ he)

theorem tprovable_nativeSatAt_numeral {a p e : M} (hp : SigmaPullback a (len e) p) :
    let c := π₁ (compile (len e) p)
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeSatAt a p (𝕹 e) 🡘 nativeSigmaAt a (π₁ c) (π₂ c) (𝕹 e) :=
  tprovable_nativeSatAt_reader (tprovable_nativeFront_numeral ((frontGraph_iff _ _ _ _ _).mpr
    ⟨hp,rfl,rfl⟩))

theorem tprovable_satClosed_compiled {a p : M} (hp : SigmaPullback a 0 p) :
    let c := π₁ (compile 0 p)
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ satClosedInstance a p 🡘 nativeSigmaAt a (π₁ c) (π₂ c) (𝕹 0) := by
  simpa only [nativeSatAt,satClosedInstance,len_nil] using
    tprovable_nativeSatAt_numeral (e:=(0:M)) (by simpa using hp : SigmaPullback a (len 0) p)

end TruthLib.RigidityArithmeticUpper.SatBlock
