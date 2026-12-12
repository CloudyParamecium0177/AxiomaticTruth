import PropSnd.NumeralRule.NativeBindStack
import PropSnd.NumeralRule.NativeAbstractionNeg

namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeAbstraction PropSnd.Definability
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 2000000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem stack_iff (d r w : V) : Stack d r w ↔
    IsSemitermVec ℒₒᵣ (d+1) d w ∧ (∀ i < d, w.[i] = ^#i) ∧ w.[d] = r :=
  ⟨fun h => ⟨h.legal,h.keep,h.value⟩,fun ⟨h,i,j⟩ => ⟨h,i,j⟩⟩

instance stack_definable : Language.DefinableRel₃ ℒₒᵣ (Stack : V → V → V → Prop) := by
  have h : Language.Definable ℒₒᵣ (fun v : Fin 3 → V =>
    IsSemitermVec ℒₒᵣ (v 0+1) (v 0) (v 2) ∧
      (∀ i < v 0, (v 2).[i] = ^#i) ∧ (v 2).[v 0] = v 1) := by arith_def
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ, fun v => (hφ v).trans (stack_iff _ _ _).symm⟩

theorem swapStackFormula {d r w u p : V} (x y : V) (hw : Stack d r w) (hu : Stack (d+1) r u)
    (hs : termBShift ℒₒᵣ r = r) (hr : ∀ d, absTerm d y r = r) (hp : IsSemiformula ℒₒᵣ d p) :
    subst ℒₒᵣ u (abstractFree (d+1) x (abstractFree d y p)) =
      if x=y then abstractFree d y p else abstractFree d y (subst ℒₒᵣ w (abstractFree d x p)) := by
  let P := fun p : V => ∀ d w u, Stack d r w → Stack (d+1) r u → IsSemiformula ℒₒᵣ d p →
    subst ℒₒᵣ u (abstractFree (d+1) x (abstractFree d y p)) =
      if x=y then abstractFree d y p else abstractFree d y (subst ℒₒᵣ w (abstractFree d x p))
  suffices h : ∀ b : V, ∀ p < b, P p from h (p+1) p (lt_add_one p) d w u hw hu hp
  apply paInd
  · unfold P
    by_cases e : x=y <;> simp only [e,if_true,if_false] <;> arith_def
  · intro p hp; exact (not_lt_of_ge (zero_le p) hp).elim
  · intro b ih p hpLt D W U HW HU HP
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hpLt) with h | he
    · exact ih p h D W U HW HU HP
    subst p
    rcases (IsSemiformula.case_iff (L:=ℒₒᵣ)).mp HP with ⟨k,R,v,hR,hv,e⟩ | ⟨k,R,v,hR,hv,e⟩ | e | e |
      ⟨p,q,hp,hq,e⟩ | ⟨p,q,hp,hq,e⟩ | ⟨p,hp,e⟩ | ⟨p,hp,e⟩
    · subst b
      have h₁ := absTerms_arity y hv
      have h₂ := absTerms_arity x h₁
      have h₃ := absTerms_arity x hv
      have h₄ := HW.legal.termSubstVec h₃
      rw [abstractFree_rel D y hR hv.isUTerm, abstractFree_rel (D+1) x hR h₁.isUTerm,
        substs_rel (w:=U) hR h₂.isUTerm, abstractFree_rel D x hR hv.isUTerm, substs_rel (w:=W) hR h₃.isUTerm,
        abstractFree_rel D y hR h₄.isUTerm]
      by_cases h : x=y <;> simp only [h,if_true,if_false] <;> congr 1 <;>
        simpa only [h,if_true,if_false] using swapStackTerms x y HW HU (hr D) hv
    · subst b
      have h₁ := absTerms_arity y hv
      have h₂ := absTerms_arity x h₁
      have h₃ := absTerms_arity x hv
      have h₄ := HW.legal.termSubstVec h₃
      rw [abstractFree_nrel D y hR hv.isUTerm, abstractFree_nrel (D+1) x hR h₁.isUTerm,
        substs_nrel (w:=U) hR h₂.isUTerm, abstractFree_nrel D x hR hv.isUTerm, substs_nrel (w:=W) hR h₃.isUTerm,
        abstractFree_nrel D y hR h₄.isUTerm]
      by_cases h : x=y <;> simp only [h,if_true,if_false] <;> congr 1 <;>
        simpa only [h,if_true,if_false] using swapStackTerms x y HW HU (hr D) hv
    · subst b; simp [abstractFree_verum]
    · subst b; simp [abstractFree_falsum]
    · subst b
      have ep := ih p (lt_K!_left p q) D W U HW HU hp
      have eq := ih q (lt_K!_right p q) D W U HW HU hq
      have hp' := abstractFree_arity y hp
      have hq' := abstractFree_arity y hq
      have hp'' := abstractFree_arity x hp'
      have hq'' := abstractFree_arity x hq'
      have hs1 := abstractFree_arity x hp
      have hs2 := abstractFree_arity x hq
      have hs3 := IsSemiformula.subst hs1 HW.legal
      have hs4 := IsSemiformula.subst hs2 HW.legal
      rw [abstractFree_and D y hp.isUFormula hq.isUFormula,
        abstractFree_and (D+1) x hp'.isUFormula hq'.isUFormula,
        substs_and (w:=U) hp''.isUFormula hq''.isUFormula,ep,eq,
        abstractFree_and D x hp.isUFormula hq.isUFormula,
        substs_and (w:=W) hs1.isUFormula hs2.isUFormula,abstractFree_and D y hs3.isUFormula hs4.isUFormula]
      by_cases e : x=y <;> simp [e]
    · subst b
      have ep := ih p (lt_or_left p q) D W U HW HU hp
      have eq := ih q (lt_or_right p q) D W U HW HU hq
      have hp' := abstractFree_arity y hp
      have hq' := abstractFree_arity y hq
      have hp'' := abstractFree_arity x hp'
      have hq'' := abstractFree_arity x hq'
      have hs1 := abstractFree_arity x hp
      have hs2 := abstractFree_arity x hq
      have hs3 := IsSemiformula.subst hs1 HW.legal
      have hs4 := IsSemiformula.subst hs2 HW.legal
      rw [abstractFree_or D y hp.isUFormula hq.isUFormula,
        abstractFree_or (D+1) x hp'.isUFormula hq'.isUFormula,
        substs_or (w:=U) hp''.isUFormula hq''.isUFormula,ep,eq,
        abstractFree_or D x hp.isUFormula hq.isUFormula,
        substs_or (w:=W) hs1.isUFormula hs2.isUFormula,abstractFree_or D y hs3.isUFormula hs4.isUFormula]
      by_cases e : x=y <;> simp [e]
    · subst b
      have ep := ih p (lt_forall p) (D+1) (qVec ℒₒᵣ W) (qVec ℒₒᵣ U) (HW.qVec hs) (HU.qVec hs) hp
      have hp' := abstractFree_arity y hp
      have hp'' := abstractFree_arity x hp'
      have hs1 := abstractFree_arity x hp
      have hs2 := IsSemiformula.subst hs1 HW.legal.qVec
      rw [abstractFree_all D y hp.isUFormula,abstractFree_all (D+1) x hp'.isUFormula,
        substs_all (w:=U) hp''.isUFormula,ep,abstractFree_all D x hp.isUFormula,
        substs_all (w:=W) hs1.isUFormula,abstractFree_all D y hs2.isUFormula]
      by_cases e : x=y <;> simp [e]
    · subst b
      have ep := ih p (lt_exists p) (D+1) (qVec ℒₒᵣ W) (qVec ℒₒᵣ U) (HW.qVec hs) (HU.qVec hs) hp
      have hp' := abstractFree_arity y hp
      have hp'' := abstractFree_arity x hp'
      have hs1 := abstractFree_arity x hp
      have hs2 := IsSemiformula.subst hs1 HW.legal.qVec
      rw [abstractFree_ex D y hp.isUFormula,abstractFree_ex (D+1) x hp'.isUFormula,
        substs_ex (w:=U) hp''.isUFormula,ep,abstractFree_ex D x hp.isUFormula,
        substs_ex (w:=W) hs1.isUFormula,abstractFree_ex D y hs2.isUFormula]
      by_cases e : x=y <;> simp [e]

end
end PropSnd.NumeralRule.NamedEncode
