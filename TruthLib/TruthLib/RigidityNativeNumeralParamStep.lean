import TruthLib.RigidityNativeNumeralCertificate
import TruthLib.RigidityFormulaSubstitutionSound
import Foundation.FirstOrder.Arithmetic.Bootstrapping.FixedPoint

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] nativeNumeralCertificate substCertificate

def nativeNumeralParamStep : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “N C B x p y.
    ∃ w < C, ∃ v < w, ∃ d < w, ∃ e < d,
      !adjoinDef w v d ∧ !adjoinDef d e 0 ∧ !qqBvarDef e 0 ∧
      !nativeNumeralCertificate N x v ∧ !substCertificate C B w p y”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem actual_num_param_vec (x : V) :
    matrixToVec (numeral x :> fun i : Fin 1 ↦ qqBvar i) = ?[numeral x, ^#0] := by
  simp [matrixToVec_succ, Matrix.vecHead, Matrix.vecTail]

theorem nativeNumeralParamStep_eval (N C B x p y : V) :
    (V ⊧/![N,C,B,x,p,y] nativeNumeralParamStep.val) ↔
      ∃ u : V, (?[u,^#0] : V) < C ∧
        (V ⊧/![N,x,u] nativeNumeralCertificate.val) ∧
        (V ⊧/![C,B,?[u,^#0],p,y] substCertificate.val) := by
  simp [nativeNumeralParamStep, Semiformula.Evalb, Matrix.comp_vecCons',
    Matrix.constant_eq_singleton, Function.comp_def, Matrix.empty_eq]

theorem nativeNumeralParamStep_sound (N C B x p y : V) (hp : IsUFormula ℒₒᵣ p)
    (h : V ⊧/![N,C,B,x,p,y] nativeNumeralParamStep.val) :
    y = substNumeralParams 1 p x := by
  obtain ⟨u,_,hN,hC⟩ := (nativeNumeralParamStep_eval _ _ _ _ _ _).mp h
  have vv := (nativeNumeralCertificate_iff x u).mp ⟨N,hN⟩
  subst u
  have hV : IsUTermVec ℒₒᵣ (len (?[numeral x, ^#0] : V)) (?[numeral x,^#0] : V) := by
    have h : IsUTermVec ℒₒᵣ (2 : V) (?[numeral x,^#0] : V) :=
      IsUTermVec.two_iff.mpr ⟨_,_,by simp,by simp,rfl⟩
    rwa [←h.lh]
  rw [substNumeralParams, actual_num_param_vec]
  exact substCertificate_sound _ _ _ _ _ hp hV hC

theorem nativeNumeralParamStep_from_subst (C B x p y : V)
    (h : V ⊧/![C,B,?[numeral x,^#0],p,y] substCertificate.val) :
    ∃ N : V, V ⊧/![N,C,B,x,p,y] nativeNumeralParamStep.val := by
  obtain ⟨N,hN⟩ := nativeNumeralCertificate_complete x
  have hr := (substCertificate_eval C B _ p y).mp h |>.1
  have hb : (?[numeral x,^#0] : V) < C :=
    (le_pair_left _ _).trans_lt (lt_of_mem hr)
  exact ⟨N,(nativeNumeralParamStep_eval _ _ _ _ _ _).mpr ⟨_,hb,hN,h⟩⟩

end TruthLib.RigidityFullReflection
