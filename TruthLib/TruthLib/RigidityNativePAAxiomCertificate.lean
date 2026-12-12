import TruthLib.RigidityNativePAMinusList
import TruthLib.RigidityNativeFormulaBVCertificate

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] universalIterationCertificate freeShiftFormulaCertificate
  bvCertificate nativeFvarVecCertificate substCertificate nativeInductionBodyCertificate scopedFormulaCertificate

def nativePAInductionCertificate : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “R p.
    ∃ m <⁺ p, ∃ b <⁺ p,
      ∃ P < R, ∃ C < R, ∃ D < R, ∃ W < R, ∃ X < R, ∃ Y < R,
      !universalIterationCertificate P b m p ∧ !scopedFormulaCertificate C D m b ∧
      !bvCertificate W b m ∧ !freeShiftFormulaCertificate X Y b b ∧
      ∃ fv < R, ∃ H < R, ∃ J < R, !nativeFvarVecCertificate H J m fv ∧
      ∃ s < R, ∃ K < R, ∃ L < R, !substCertificate K L fv b s ∧
      ∃ k <⁺ s, ∃ E < R, ∃ F < R, ∃ Z < R,
        !scopedFormulaCertificate E F 1 k ∧ !nativeInductionBodyCertificate Z k s”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local notation "Eval" => Semiformula.Evalb

private theorem nativePAInductionCertificate_eval (R p : V) :
    (V ⊧/![R,p] nativePAInductionCertificate.val) ↔
    ∃ m ≤ p, ∃ b ≤ p, ∃ P < R, ∃ C < R, ∃ D < R, ∃ W < R, ∃ X < R, ∃ Y < R,
      Eval ![P,b,m,p] universalIterationCertificate.val ∧
      Eval ![C,D,m,b] scopedFormulaCertificate.val ∧ Eval ![W,b,m] bvCertificate.val ∧
      Eval ![X,Y,b,b] freeShiftFormulaCertificate.val ∧
      ∃ fv < R, ∃ H < R, ∃ J < R, Eval ![H,J,m,fv] nativeFvarVecCertificate.val ∧
      ∃ s < R, ∃ K < R, ∃ L < R, Eval ![K,L,fv,b,s] substCertificate.val ∧
      ∃ k ≤ s, ∃ E < R, ∃ F < R, ∃ Z < R,
        Eval ![E,F,1,k] scopedFormulaCertificate.val ∧ Eval ![Z,k,s] nativeInductionBodyCertificate.val := by
  have n1 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x
      (Semiterm.Operator.numeral ℒₒᵣ 1).term = 1 := by rfl
  simp [nativePAInductionCertificate,Semiformula.Evalb,Semiterm.Operator.val,n1,
    Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private theorem paLeafBound (xs : List V) : ∃ B : V, ∀ x ∈ xs, x < B := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons t xs ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max t B + 1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | he
    · exact (le_max_left ..).trans_lt (lt_add_one _)
    · exact ((hB x he).le.trans (le_max_right ..)).trans_lt (lt_add_one _)

private theorem fvarVecLegal (m : V) : IsUTermVec ℒₒᵣ (len (fvarVec m)) (fvarVec m) := by
  simpa using (isSemitermVec_fvarVec (L := ℒₒᵣ) m 0).isUTerm

theorem nativePAInductionCertificate_exact (p : V) :
    (∃ R : V, V ⊧/![R,p] nativePAInductionCertificate.val) ↔ InductionR (fun _ => True) p := by
  constructor
  · rintro ⟨R,h⟩
    obtain ⟨m,hm,b,hb,P,_,C,_,D,_,W,_,X,_,Y,_,hP,hC,hW,hX,
      fv,_,H,_,J,_,hF,s,_,K,_,L,_,hS,k,hk,E,_,F,_,Z,_,hK,hI⟩ :=
        (nativePAInductionCertificate_eval _ _).mp h
    have hs := (scopedFormulaCertificate_iff m b).mp ⟨C,D,hC⟩
    have eP := (universalIterationCertificate_iff b m p).mp ⟨P,hP⟩
    have eBV := (bvCertificate_exact b m hs.isUFormula).mp ⟨W,hW⟩
    have esh := (freeShiftFormulaCertificate_iff b b hs.isUFormula).mp ⟨X,Y,hX⟩
    have ev := (nativeFvarVecCertificate_iff m fv).mp ⟨H,J,hF⟩
    subst fv
    have eS := (substCertificate_iff _ _ _ (fvarVecLegal m) hs.isUFormula).mp ⟨K,L,hS⟩
    subst s
    have hKF := (scopedFormulaCertificate_iff 1 k).mp ⟨E,F,hK⟩
    exact ⟨m,hm,b,hb,eP,hs.isUFormula,esh.symm,eBV,k,hk,hKF,trivial,
      (nativeInductionBodyCertificate_iff k _ hKF).mp ⟨Z,hI⟩⟩
  · rintro ⟨m,hm,b,hb,eP,hbU,esh,eBV,k,hk,hK,_,eI⟩
    have hbS : IsSemiformula ℒₒᵣ m b := eBV ▸ hbU.isSemiformula
    obtain ⟨P,hP⟩ := (universalIterationCertificate_iff b m p).mpr eP
    obtain ⟨C,D,hC⟩ := (scopedFormulaCertificate_iff m b).mpr hbS
    obtain ⟨W,hW⟩ := (bvCertificate_exact b m hbU).mpr eBV
    obtain ⟨X,Y,hX⟩ := (freeShiftFormulaCertificate_iff b b hbU).mpr esh.symm
    let fv := fvarVec m
    let s := subst ℒₒᵣ fv b
    obtain ⟨H,J,hF⟩ := (nativeFvarVecCertificate_iff m fv).mpr rfl
    obtain ⟨K,L,hS⟩ := (substCertificate_iff fv b s (fvarVecLegal m) hbU).mpr rfl
    obtain ⟨E,F,hKF⟩ := (scopedFormulaCertificate_iff 1 k).mpr hK
    obtain ⟨Z,hI⟩ := (nativeInductionBodyCertificate_iff k s hK).mpr eI
    obtain ⟨R,hR⟩ := paLeafBound [P,C,D,W,X,Y,fv,H,J,s,K,L,E,F,Z]
    exact ⟨R,(nativePAInductionCertificate_eval R p).mpr
      ⟨m,hm,b,hb,P,hR _ (by simp),C,hR _ (by simp),D,hR _ (by simp),
        W,hR _ (by simp),X,hR _ (by simp),Y,hR _ (by simp),hP,hC,hW,hX,
        fv,hR _ (by simp),H,hR _ (by simp),J,hR _ (by simp),hF,s,hR _ (by simp),
        K,hR _ (by simp),L,hR _ (by simp),hS,k,hk,E,hR _ (by simp),F,hR _ (by simp),Z,hR _ (by simp),hKF,hI⟩⟩

end

def nativePAAxiomCertificate : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “R p. !(rawAxiomCodeList nativePAMinusList) p ∨ !nativePAInductionCertificate R p”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

attribute [local irreducible] rawAxiomCodeList nativePAInductionCertificate

theorem nativePAAxiomCertificate_exact (p : V) :
    (∃ R : V, V ⊧/![R,p] nativePAAxiomCertificate.val) ↔ p ∈ 𝗣𝗔.Δ₁Class := by
  rw [Peano.mem_Δ₁Class_iff,← nativePAMinusList_check,← nativePAInductionCertificate_exact]
  simp [nativePAAxiomCertificate,Semiformula.Evalb]
  constructor
  · rintro ⟨R,h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨R,h⟩
  · rintro (h | ⟨R,h⟩)
    · exact ⟨0,Or.inl h⟩
    · exact ⟨R,Or.inr h⟩

#print axioms nativePAInductionCertificate_exact
#print axioms nativePAAxiomCertificate_exact
end
end TruthLib.RigidityFullReflection
