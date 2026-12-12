import TruthLib.RigidityNativeAxiomReplacement
import AlphaCentauri.Reflection.UniformReflection.Internal

namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 900000

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (A B U : ArithmeticTheory) [A.Δ₁] [B.Δ₁] [U.Δ₁]

noncomputable def nativeReflectionMatrix (k q : V) : V :=
  imp ℒₒᵣ (subst ℒₒᵣ (^#0 ∷ numeral q ∷ bvarVec 1 k) (ssnumsCode k))
    (imp ℒₒᵣ (subst ℒₒᵣ ?[^#0] ⌜(provable A).val⌝) (subst ℒₒᵣ (bvarVec 1 k) q))

theorem nativeReflectionMatrix_typed {k q : V} (hq : (ℒₒᵣ).IsSemisentence k q) :
    (ℒₒᵣ).IsSemisentence (k+1) (nativeReflectionMatrix A k q) := by
  unfold nativeReflectionMatrix
  have hb : IsSemitermVec ℒₒᵣ k (k + 1) (bvarVec 1 k) := IsSemitermVec.bvarVec (by rw [add_comm])
  have hc : (ℒₒᵣ).IsSemisentence (k + 1 + 1) (ssnumsCode k) := by
    simpa [add_assoc, one_add_one_eq_two] using isSemisentence_ssnumsCode (V := V) k
  have hv : termShiftVec ℒₒᵣ (k + 1 + 1) (^#0 ∷ numeral q ∷ bvarVec 1 k) =
      ^#0 ∷ numeral q ∷ bvarVec 1 k := by
    rw [termShiftVec_cons (by simp) (by simp [hb.isUTerm]),
      termShiftVec_cons (by simp) hb.isUTerm, termShiftVec_bvarVec 1 k]
    simp
  rw [Language.IsSemisentence.imp_iff, Language.IsSemisentence.imp_iff]
  exact ⟨hc.subst (by simp [hb]) hv, (Language.IsSemisentence.quote _).subst (by simp) (by simp),
    hq.subst hb (termShiftVec_bvarVec 1 k)⟩

noncomputable def nativeProvabilityAtZero : Formula V ℒₒᵣ :=
  (⌜(provable A).val⌝ : Semiformula V ℒₒᵣ 1).subst ![Semiterm.fvar 0]

/-- A target proof of the contravariant provability implication transports
a native reflection schema with arbitrary internal parameter count. -/
theorem nativeReflection_transport {k q : V} (hq : (ℒₒᵣ).IsSemisentence k q)
    (hPr : U.internalize V ⊢ nativeProvabilityAtZero B 🡒 nativeProvabilityAtZero A)
    (hA : Provable U (uniformReflectionCode A k q)) :
    Provable U (uniformReflectionCode B k q) := by
  let pA := nativeReflectionMatrix A k q
  let pB := nativeReflectionMatrix B k q
  have hAT := nativeReflectionMatrix_typed A hq
  have hBT := nativeReflectionMatrix_typed B hq
  let VA : Formula V ℒₒᵣ := ⟨subst ℒₒᵣ (fvarVec (k+1)) pA,
    hAT.isSemiformula.subst (isSemitermVec_fvarVec _ _)⟩
  let VB : Formula V ℒₒᵣ := ⟨subst ℒₒᵣ (fvarVec (k+1)) pB,
    hBT.isSemiformula.subst (isSemitermVec_fvarVec _ _)⟩
  have hfk := isSemitermVec_fvarVec (L := ℒₒᵣ) k (0 : V)
  have hfc : IsSemitermVec ℒₒᵣ (k+1+1) 0 (^&0 ∷ numeral q ∷ termShiftVec ℒₒᵣ k (fvarVec k)) := by
    simp [hfk.termShiftVec]
  have hct : IsSemiformula ℒₒᵣ (k+1+1) (ssnumsCode k) := by
    simpa [add_assoc, one_add_one_eq_two] using (isSemisentence_ssnumsCode (V := V) k).isSemiformula
  let C : Formula V ℒₒᵣ := ⟨_,hct.subst hfc⟩
  let Q : Formula V ℒₒᵣ := ⟨_,(hq.isSemiformula.subst hfk).shift⟩
  have eVA : VA = C 🡒 (nativeProvabilityAtZero A 🡒 Q) := by
    apply Semiformula.ext
    exact subst_fvarVec_uniformReflectionMatrix (U := A) hq
  have eVB : VB = C 🡒 (nativeProvabilityAtZero B 🡒 Q) := by
    apply Semiformula.ext
    exact subst_fvarVec_uniformReflectionMatrix (U := B) hq
  have h : U.internalize V ⊢ VA 🡒 VB := by
    rw [eVA,eVB]
    generalize hX : nativeProvabilityAtZero (V := V) A = X at hPr ⊢
    generalize hY : nativeProvabilityAtZero (V := V) B = Y at hPr ⊢
    generalize hC : C = D
    generalize hQ : Q = R
    cl_prover [hPr]
  have hs := Derivable.insert_neg_of_imp (tprovable_iff_provable.mp h).toDerivable
  have hh := Derivable.neg_qqAlls_qqAlls hBT hAT (by simpa [VA,VB] using hs)
  have eA : uniformReflectionCode A k q = qqAlls pA (k+1) := by
    rw [qqAlls_succ']; rfl
  have eB : uniformReflectionCode B k q = qqAlls pB (k+1) := by
    rw [qqAlls_succ']; rfl
  rw [eA] at hA
  rw [eB]
  apply Derivable.toProvable
  apply Derivable.cut (qqAlls pA (k+1))
  · have fA : IsFormula ℒₒᵣ (qqAlls pA (k+1)) :=
      IsSemiformula.qqAlls (by simpa using hAT.isSemiformula)
    have fB : IsFormula ℒₒᵣ (qqAlls pB (k+1)) :=
      IsSemiformula.qqAlls (by simpa using hBT.isSemiformula)
    exact Derivable.wk (IsFormulaSet.insert_iff.mpr ⟨fA,IsFormulaSet.insert_iff.mpr ⟨fB,by simp⟩⟩)
      (by
        intro z hz
        have hz' : z = qqAlls pA (k+1) := by simpa using hz
        subst z
        simp)
      hA.toDerivable
  · simpa [VA,VB] using hh

#print axioms nativeReflection_transport
end
end TruthLib.RigidityFullReflection
