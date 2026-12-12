import TruthLib.RigidityArithmeticUpperSatBooleanCS

/-! Literal negation exchanges the actual compiler's two output
states, with the checked prefix-and-matrix dual on each. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

instance dual.definable : 𝚺ᴬ₁-Function₁ (dual : M → M) :=
  (show 𝚺ᴬ₁-Function₁ (dual : M → M) via dualGraph from .mk fun v => by
    have he : (![v 0,v 1] : Fin 2 → M) = v := (Matrix.fun_eq_vec_two v).symm
    rw [←he]
    exact dualGraph_iff (v 0) (v 1)).to_definable

noncomputable def swapDual (a : M) : M := ⟪dual (π₂ a),dual (π₁ a)⟫

instance swapDual.definable : 𝚺ᴬ₁-Function₁ (swapDual : M → M) := by
  unfold swapDual
  definability

theorem dual_dual {n a : M} (ha : View n a) : dual (dual a) = ⟪π₁ a,π₂ a⟫ := by
  simp [dual,dualData,flip_flip ha.1,ha.2.2.isUFormula.neg_neg]

/-- Normalizer states contain literal prefix–matrix pairs, not arbitrary Gödel numbers. -/
theorem dual_dual_pair {n v p : M} (ha : View n (⟪v,p⟫ : M)) : dual (dual (⟪v,p⟫ : M)) = ⟪v,p⟫ := by
  simpa only [pi₁_pair,pi₂_pair] using dual_dual ha

theorem dual_preserves_join_eq {n a b : M} (d : Bool)
    (ha : View n a) (hb : View n b) :
    dual (dual (sigJoin d n a b)) = sigJoin d n a b := by
  unfold sigJoin joinData
  exact dual_dual_pair (sigJoin_view d ha hb)

theorem dual_prepend (a b : M) :
    dual (prepend b a) = prepend (flipBit b) (dual a) := by
  simp [dual,dualData,prepend,flip_adjoin]

theorem swapDual_leaf (p : M) : swapDual (leaf p) = leaf (neg ℒₒᵣ p) := by
  simp [swapDual,leaf,dual,dualData]

theorem swapDual_favorBounded {p r : M} (hp : IsUFormula ℒₒᵣ p) :
    swapDual (favorBounded p r) = favorBounded (neg ℒₒᵣ p) (swapDual r) := by
  have h : IsBounded (neg ℒₒᵣ p) ↔ IsBounded p := by
    refine ⟨fun h => ?_,fun h => h.neg hp⟩
    simpa only [hp.neg_neg] using h.neg hp.neg
  by_cases hb : IsBounded p
  · simp [favorBounded,h,hb,swapDual_leaf]
  · simp [favorBounded,h,hb]

/-- The compiler always returns literal pairs in both components. -/
theorem compiler_pair_components {n p : M} (hOrig : IsSemiformula ℒₒᵣ n p) :
    ⟪π₁ (π₁ (compile n p)),π₂ (π₁ (compile n p))⟫ = π₁ (compile n p) ∧
      ⟪π₁ (π₂ (compile n p)),π₂ (π₂ (compile n p))⟫ = π₂ (compile n p) := by
  have hF (r : M)
      (h : ⟪π₁ (π₁ r),π₂ (π₁ r)⟫ = π₁ r ∧ ⟪π₁ (π₂ r),π₂ (π₂ r)⟫ = π₂ r) :
      ⟪π₁ (π₁ (favorBounded p r)),π₂ (π₁ (favorBounded p r))⟫ = π₁ (favorBounded p r) ∧
      ⟪π₁ (π₂ (favorBounded p r)),π₂ (π₂ (favorBounded p r))⟫ = π₂ (favorBounded p r) := by
    by_cases hb : IsBounded p <;> simp [favorBounded,hb,leaf,h]
  rcases IsSemiformula.case_iff.mp hOrig with ⟨k,s,w,hs,hw,rfl⟩ | ⟨k,s,w,hs,hw,rfl⟩ | rfl | rfl |
    ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · simp [compile_atom hs hw.isUTerm,leaf]
  · simp [compile_natom hs hw.isUTerm,leaf]
  · simp [leaf]
  · simp [leaf]
  · rw [compile_and hp.isUFormula hq.isUFormula]
    exact hF _ (by simp [joins,sigJoin,piJoin,dual,dualData,joinData])
  · rw [compile_or hp.isUFormula hq.isUFormula]
    exact hF _ (by simp [joins,sigJoin,piJoin,dual,dualData,joinData])
  · rw [compile_all hp.isUFormula]
    exact hF _ (by simp [bindPi,canon,canonData,joinData,prepend])
  · rw [compile_exs hp.isUFormula]
    exact hF _ (by simp [bindSig,prepend,dual,dualData])

theorem joins_swapDual {n a b : M} (d : Bool) (ha : StateView n a) (hb : StateView n b)
    (hA : ⟪π₁ (π₁ a),π₂ (π₁ a)⟫ = π₁ a) (hB : ⟪π₁ (π₁ b),π₂ (π₁ b)⟫ = π₁ b) :
    joins (!d) n (swapDual a) (swapDual b) = swapDual (joins d n a b) := by
  simp only [joins,swapDual,piJoin,pi₁_pair,pi₂_pair,Bool.not_not,dual_dual ha.1,dual_dual hb.1,hA,hB]
  rw [dual_preserves_join_eq (!d) (dual_view ha.2.1) (dual_view hb.2.1)]

theorem bindPi_swapDual {n a : M} (ha : StateView (n+1) a) :
    bindPi n (swapDual a) = swapDual (bindSig n a) := by
  let s := prepend 0 (π₁ a)
  have hs := prepend_view ha.1 (b := 0) (Or.inl rfl)
  have hC := canon_view (dual_view hs)
  have h : dual (dual (canon n (dual s))) = canon n (dual s) := by
    unfold canon canonData joinData
    apply dual_dual_pair (n := n)
    exact hC
  simp only [bindPi,swapDual,bindSig,pi₁_pair,pi₂_pair]
  rw [show prepend 1 (dual (π₁ a)) = dual s by simp [s,dual_prepend,flipBit]]
  exact congrArg (fun z : M => ⟪z,dual s⟫) h.symm

theorem bindSig_swapDual {n a : M} (ha : StateView (n+1) a) :
    bindSig n (swapDual a) = swapDual (bindPi n a) := by
  let p := prepend 1 (π₂ a)
  have hp := prepend_view ha.2.1 (b := 1) (Or.inr rfl)
  have h : dual (dual p) = p := by
    unfold p prepend
    exact dual_dual_pair (n := n) hp
  simp only [bindPi,swapDual,bindSig,pi₁_pair,pi₂_pair]
  rw [show prepend 0 (dual (π₂ a)) = dual p by simp [p,dual_prepend,flipBit]]
  rw [h]

theorem compile_neg_swapDual {n p : M} (hp : IsSemiformula ℒₒᵣ n p) :
    compile n (neg ℒₒᵣ p) = swapDual (compile n p) := by
  apply IsSemiformula.pi1_structural_induction (L := ℒₒᵣ)
    (P := fun n p => compile n (neg ℒₒᵣ p) = swapDual (compile n p)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k r v hr hv
    rw [neg_rel hr hv.isUTerm,compile_natom hr hv.isUTerm,compile_atom hr hv.isUTerm,swapDual_leaf,
      neg_rel hr hv.isUTerm]
  · intro n k r v hr hv
    rw [neg_nrel hr hv.isUTerm,compile_atom hr hv.isUTerm,compile_natom hr hv.isUTerm,swapDual_leaf,
      neg_nrel hr hv.isUTerm]
  · intro n; simp [swapDual_leaf]
  · intro n; simp [swapDual_leaf]
  · intro n p q hp hq ihp ihq
    rw [neg_and hp.isUFormula hq.isUFormula,compile_or hp.isUFormula.neg hq.isUFormula.neg,
      compile_and hp.isUFormula hq.isUFormula,ihp,ihq,swapDual_favorBounded (by simp [hp.isUFormula,hq.isUFormula])]
    rw [neg_and hp.isUFormula hq.isUFormula]
    exact congrArg (favorBounded _) (joins_swapDual true (compile_stateView hp) (compile_stateView hq)
      (compiler_pair_components hp).1 (compiler_pair_components hq).1)
  · intro n p q hp hq ihp ihq
    rw [neg_or hp.isUFormula hq.isUFormula,compile_and hp.isUFormula.neg hq.isUFormula.neg,
      compile_or hp.isUFormula hq.isUFormula,ihp,ihq,swapDual_favorBounded (by simp [hp.isUFormula,hq.isUFormula])]
    rw [neg_or hp.isUFormula hq.isUFormula]
    exact congrArg (favorBounded _) (joins_swapDual false (compile_stateView hp) (compile_stateView hq)
      (compiler_pair_components hp).1 (compiler_pair_components hq).1)
  · intro n p hp ih
    rw [neg_all hp.isUFormula,compile_exs hp.isUFormula.neg,compile_all hp.isUFormula,ih,
      swapDual_favorBounded (by simp [hp.isUFormula]),neg_all hp.isUFormula,
      bindSig_swapDual (compile_stateView hp)]
  · intro n p hp ih
    rw [neg_ex hp.isUFormula,compile_all hp.isUFormula.neg,compile_exs hp.isUFormula,ih,
      swapDual_favorBounded (by simp [hp.isUFormula]),neg_ex hp.isUFormula,
      bindPi_swapDual (compile_stateView hp)]

end TruthLib.RigidityArithmeticUpper.SatBlock
