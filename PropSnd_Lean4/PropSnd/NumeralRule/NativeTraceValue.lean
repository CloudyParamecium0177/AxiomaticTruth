import PropSnd.NumeralRule.NativeTraceTerms

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability
open ATPortableBounded.GroundTrace
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000


open CanonicalTermValue

theorem termValue_def : Language.DefinableFunction₂ ℒₒᵣ (fun (_ t : V) => value 0 0 t) := by
  haveI : 𝚺₁-Function₃ (fun t b a : V => value b a t) := valueDefined.to_definable
  haveI : Language.DefinableFunction₃ ℒₒᵣ (fun t b a : V => value b a t) := fromSigma
  exact Language.DefinableFunction₃.comp (F := fun t b a : V => value b a t)
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.const 0) (Language.DefinableFunction.const 0)

theorem eval_of_TT {t : V} (ht : TT 0 t) : Eval t (value 0 0 t) := by
  haveI : Language.DefinableRel ℒₒᵣ (fun k x : V => k = 0 ∧ TT 0 x) := by
    unfold TT; arith_def
  haveI := termValue_def (V:=V)
  obtain ⟨T,hT⟩ := make_table (fun k x : V => k = 0 ∧ TT 0 x)
    (fun (_ x : V) => value 0 0 x) t
  refine ⟨T, (hT _ _ _).mpr ⟨by simp,⟨rfl,ht⟩,rfl⟩, ?_⟩
  intro x v hv
  obtain ⟨hx,⟨_,h⟩,rfl⟩ := (hT _ _ _).mp hv
  rw [add_zero] at hx
  have child (a : V) (ha : TT 0 a) (hlt : a < x) : T.seen 0 a (value 0 0 a) :=
    (hT _ _ _).mpr ⟨by simpa using hlt.le.trans hx, ⟨rfl,ha⟩,rfl⟩
  rcases term_cases h with ⟨i,hi,_⟩ | ⟨f,hf,e⟩ | ⟨f,y,z,hf,hy,hz,e,hxy,hxz⟩
  · exact (not_lt_of_ge (zero_le i) hi).elim
  · subst x
    rcases hf with rfl | rfl
    · refine .inl ⟨(cst_code _).symm,?_⟩
      simpa [Bootstrapping.Arithmetic.zero,qqFunc_absolute,qqFuncN_eq_qqFunc,coe_zeroIndex_eq] using
        value_zero (0:V) 0
    · refine .inr (.inl ⟨(cst_code _).symm,?_⟩)
      simpa [Bootstrapping.Arithmetic.one,qqFunc_absolute,qqFuncN_eq_qqFunc,coe_oneIndex_eq] using
        value_one (0:V) 0
  · refine .inr (.inr ⟨y,z,_,_,child y hy hxy,child z hz hxz,?_⟩)
    subst x
    rcases hf with rfl | rfl
    · exact .inl ⟨(bin_code _ _ _).symm,value_add _ _ _ _ hy.1.isUTerm hz.1.isUTerm⟩
    · refine .inr ⟨(bin_code _ _ _).symm,?_⟩
      simpa only [qqMul,coe_mulIndex_eq] using value_mul 0 0 _ _ hy.1.isUTerm hz.1.isUTerm

end
end PropSnd.NumeralRule.NativeTrace
