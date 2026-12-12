import TruthLib.RigidityNativeNumeralCertificate
import TruthLib.RigidityFormulaSubstitutionComplete
import Foundation.FirstOrder.Arithmetic.Bootstrapping.FixedPoint

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
attribute [local irreducible] nativeNumeralCertificate substCertificate

/-- Literal native substitution of a numeral into one free slot. -/
def nativeSingleNumeralSubst : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “N C B x p y. ∃ w < C, ∃ v < w, !adjoinDef w v 0 ∧
      !nativeNumeralCertificate N x v ∧ !substCertificate C B w p y”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem nativeSingleNumeralSubst_eval (N C B x p y : V) :
    (V ⊧/![N,C,B,x,p,y] nativeSingleNumeralSubst.val) ↔
      ∃ u : V, (?[u] : V) < C ∧
        (V ⊧/![N,x,u] nativeNumeralCertificate.val) ∧
        (V ⊧/![C,B,?[u],p,y] substCertificate.val) := by
  simp [nativeSingleNumeralSubst,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def,Matrix.empty_eq]

private theorem nativeNumeralSingleton_legal (x : V) :
    IsUTermVec ℒₒᵣ (len (?[numeral x] : V)) (?[numeral x] : V) := by
  let h : IsSemitermVec ℒₒᵣ 1 0 (?[numeral x] : V) := by simp
  have v := h.isUTerm
  rwa [← v.lh]

theorem nativeSingleNumeralSubst_exact (x p y : V) (hp : IsUFormula ℒₒᵣ p) :
    (∃ N C B : V, V ⊧/![N,C,B,x,p,y] nativeSingleNumeralSubst.val) ↔ y = substNumeral p x := by
  constructor
  · rintro ⟨N,C,B,h⟩
    obtain ⟨u,_,hN,hC⟩ := (nativeSingleNumeralSubst_eval _ _ _ _ _ _).mp h
    have he := (nativeNumeralCertificate_iff x u).mp ⟨N,hN⟩
    subst u
    exact substCertificate_sound C B _ p y hp (nativeNumeralSingleton_legal x) hC
  · rintro rfl
    obtain ⟨N,hN⟩ := nativeNumeralCertificate_complete x
    obtain ⟨C,B,hC⟩ := substCertificate_complete (?[numeral x]) p (nativeNumeralSingleton_legal x) hp
    have hroot := (substCertificate_eval C B _ _ _).mp hC |>.1
    have hbound : (?[numeral x] : V) < C :=
      (le_pair_left _ _).trans_lt (lt_of_mem hroot)
    exact ⟨N,C,B,(nativeSingleNumeralSubst_eval _ _ _ _ _ _).mpr ⟨_,hbound,hN,hC⟩⟩

#print axioms nativeSingleNumeralSubst_exact
end
end TruthLib.RigidityFullReflection
