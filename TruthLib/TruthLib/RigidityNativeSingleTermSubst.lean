import TruthLib.RigidityFormulaSubstitutionComplete

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] substCertificate

def nativeSingleTermSubst : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “C B t p y. ∃ w < C, !adjoinDef w t 0 ∧ !substCertificate C B w p y”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem nativeSingleTermSubst_eval (C B t p y : V) :
    (V ⊧/![C,B,t,p,y] nativeSingleTermSubst.val) ↔
      (?[t] : V) < C ∧ V ⊧/![C,B,?[t],p,y] substCertificate.val := by
  simp [nativeSingleTermSubst,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def,Matrix.empty_eq]

private theorem nativeTermSingleton_legal (t : V) (ht : IsUTerm ℒₒᵣ t) :
    IsUTermVec ℒₒᵣ (len (?[t] : V)) (?[t] : V) := by
  have h : IsSemitermVec ℒₒᵣ 1 (termBV ℒₒᵣ t) (?[t] : V) := by simp [ht.isSemiterm]
  have hv := h.isUTerm
  rwa [← hv.lh]

theorem nativeSingleTermSubst_exact (t p y : V) (ht : IsUTerm ℒₒᵣ t) (hp : IsUFormula ℒₒᵣ p) :
    (∃ C B : V, V ⊧/![C,B,t,p,y] nativeSingleTermSubst.val) ↔
      y = substs1 ℒₒᵣ t p := by
  constructor
  · rintro ⟨C,B,h⟩
    have hb := (nativeSingleTermSubst_eval _ _ _ _ _).mp h |>.2
    exact substCertificate_sound C B _ p y hp (nativeTermSingleton_legal t ht) hb
  · rintro rfl
    obtain ⟨C,B,hC⟩ := substCertificate_complete (?[t]) p (nativeTermSingleton_legal t ht) hp
    have hr := (substCertificate_eval C B _ _ _).mp hC |>.1
    exact ⟨C,B,(nativeSingleTermSubst_eval _ _ _ _ _).mpr
      ⟨(le_pair_left _ _).trans_lt (lt_of_mem hr),hC⟩⟩

#print axioms nativeSingleTermSubst_exact
end
end TruthLib.RigidityFullReflection
