import PropSnd.NumeralRule.NativeTraceMode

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


open NamedEncode NativeOpen

theorem term_rows {r : Option V} (hr : allowed r) {B : V} {T : Table V} (hT : TermTable r B T)
    (k x y : V) (hy : T.seen k x y) : TermRow r T k x y := by
  obtain ⟨hB,hx,rfl⟩ := (hT _ _ _).mp hy
  rcases term_cases hx with ⟨i,hi,rfl⟩ | ⟨f,hf,rfl⟩ | ⟨f,t,u,hf,ht,hu,rfl,h₁,h₂⟩
  · cases r with
    | none => exact .inl ⟨i,hi,(bv_code i).symm,(bv_code i).symm⟩
    | some z =>
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
      · exact .inl ⟨i,h,(bv_code i).symm,by rw [termResult,termOut_bvar,if_neg h.ne,bv_code]⟩
      · exact .inr (.inl ⟨by rw [termResult,termOut_bvar,if_pos rfl],(bv_code i).symm⟩)
  · refine .inr (.inr (.inl ⟨f,hf,(cst_code f).symm,?_⟩))
    rw [cst_code]
    cases r with
    | none => rfl
    | some z =>
      obtain ⟨w,hw⟩ := stack_exists (z:=z) hr k
      have hf' : (ℒₒᵣ).IsFunc (0:V) f := funcs.mpr ⟨.inl rfl,hf⟩
      rw [termResult,termOut_exact _ _ _ _ hw hx.1,termSubst_func hf' (by simp),termSubstVec_nil (L:=ℒₒᵣ)]
  · refine .inr (.inr (.inr ⟨f,t,u,_,_,hf,hT.child hB ht h₁,hT.child hB hu h₂,
      (bin_code f t u).symm,?_⟩))
    rw [bin_code]
    cases r with
    | none => rfl
    | some z =>
      obtain ⟨w,hw⟩ := stack_exists (z:=z) hr k
      have hf' : (ℒₒᵣ).IsFunc (2:V) f := funcs.mpr ⟨.inr rfl,hf⟩
      have hv : IsUTermVec ℒₒᵣ (2:V) (?[t,u]) := by simp [ht.1.isUTerm,hu.1.isUTerm]
      rw [termResult,termOut_exact _ _ _ _ hw hx.1,termSubst_func hf' hv,
        termSubstVec_cons₂ ht.1.isUTerm hu.1.isUTerm,
        termResult,termOut_exact _ _ _ _ hw ht.1,termResult,termOut_exact _ _ _ _ hw hu.1]

end
end PropSnd.NumeralRule.NativeTrace
