import TruthLib.RigidityNativeContextShift

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] freeShiftFormulaCertificate nativeSingleTermSubst
def nativeFreeCertificate : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “K p u. ∃ f < K, ∃ s < K, ∃ A < K, ∃ B < K, ∃ C < K, ∃ D < K,
    !qqFvarDef f 0 ∧ !freeShiftFormulaCertificate A B p s ∧ !nativeSingleTermSubst C D f s u”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem nativeFreeCertificate_exact (p y : V) (hp : IsUFormula ℒₒᵣ p) :
    (∃ K : V, V ⊧/![K,p,y] nativeFreeCertificate.val) ↔ y = free ℒₒᵣ p := by
  simp [nativeFreeCertificate, Semiformula.Evalb, Matrix.comp_vecCons',
    Matrix.constant_eq_singleton, Function.comp_def]
  constructor
  · rintro ⟨K,f,_,s,_,A,_,B,_,C,_,D,_,hf,hs,h⟩
    change f = (^&0 : V) at hf
    subst f
    have e := (freeShiftFormulaCertificate_iff _ _ hp).mp ⟨A,B,hs⟩
    subst s
    exact (nativeSingleTermSubst_exact _ _ _ (by simp) hp.shift).mp ⟨C,D,h⟩
  · rintro rfl
    obtain ⟨A,B,hs⟩ := freeShiftFormulaCertificate_complete p hp
    obtain ⟨C,D,h⟩ := (nativeSingleTermSubst_exact (^&0) _ _ (by simp) hp.shift).mpr rfl
    let s : V := shift ℒₒᵣ p
    let f : V := ^&0
    let K := max (max f s) (max (max A B) (max C D)) + 1
    refine ⟨K,f,?_,s,?_,A,?_,B,?_,C,?_,D,?_,rfl,hs,h⟩
    · exact ((le_max_left f s).trans (le_max_left ..)).trans_lt (lt_add_one _)
    · exact ((le_max_right f s).trans (le_max_left ..)).trans_lt (lt_add_one _)
    · exact (((le_max_left A B).trans (le_max_left ..)).trans (le_max_right ..)).trans_lt (lt_add_one _)
    · exact (((le_max_right A B).trans (le_max_left ..)).trans (le_max_right ..)).trans_lt (lt_add_one _)
    · exact (((le_max_left C D).trans (le_max_right ..)).trans (le_max_right ..)).trans_lt (lt_add_one _)
    · exact (((le_max_right C D).trans (le_max_right ..)).trans (le_max_right ..)).trans_lt (lt_add_one _)

#print axioms nativeFreeCertificate_exact
end
end TruthLib.RigidityFullReflection
