import TruthLib.RigidityNativeFormulaSet
import TruthLib.RigidityNativeFreeCertificate

/-! The actual ten native Foundation rule shapes using bounded raw witnesses.
The leaf checker is supplied as a concrete bounded arithmetic formula. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] negCertificate nativeFreeCertificate contextShiftCertificate
  scopedTermCertificate nativeSingleTermSubst nativeFormulaSetCertificate scopedFormulaCertificate

def directProofRow (axiomCheck : 𝚺ᴬ₀.Semisentence 2) : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “K d C.
    (∃ fst < K, !fstIdxDef fst d ∧ ∃ I < K, !nativeFormulaSetCertificate I fst) ∧
    ( (∃ s < d, ∃ p < d, !axLGraph d s p ∧ p ∈ s ∧ ∃ np < K, (∃ B < K, !negCertificate B p np) ∧ np ∈ s) ∨
      (∃ s < d, !verumIntroGraph d s ∧ ∃ vrm < K, !qqVerumDef vrm ∧ vrm ∈ s) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
        !andIntroGraph d s p q dp dq ∧ (∃ and < K, !qqAndDef and p q ∧ and ∈ s) ∧
          (∃ c < K, !fstIdxDef c dp ∧ !insertDef c p s ∧ dp ∈ C) ∧
          (∃ c < K, !fstIdxDef c dq ∧ !insertDef c q s ∧ dq ∈ C)) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dpq < d,
        !orIntroGraph d s p q dpq ∧ (∃ or < K, !qqOrDef or p q ∧ or ∈ s) ∧
        ∃ c < K, !fstIdxDef c dpq ∧ ∃ c' < K, !insertDef c' q s ∧ !insertDef c p c' ∧ dpq ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ dp < d,
        !allIntroGraph d s p dp ∧ (∃ all < K, !qqAllDef all p ∧ all ∈ s) ∧
        ∃ c < K, !fstIdxDef c dp ∧ ∃ fp < K, (∃ B < K, !nativeFreeCertificate B p fp) ∧ ∃ ss < K, (∃ B < K, !contextShiftCertificate B s ss) ∧
        !insertDef c fp ss ∧ dp ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ t < d, ∃ dp < d,
        !exsIntroGraph d s p t dp ∧ (∃ ex < K, !qqExsDef ex p ∧ ex ∈ s) ∧
        (∃ B < K, !scopedTermCertificate B 0 t) ∧ ∃ c < K, !fstIdxDef c dp ∧ ∃ pt < K, (∃ B < K, ∃ J < K, !nativeSingleTermSubst B J t p pt) ∧
        !insertDef c pt s ∧ dp ∈ C) ∨
      (∃ s < d, ∃ d' < d,
        !wkRuleGraph d s d' ∧ ∃ c < K, !fstIdxDef c d' ∧ !bitSubsetDef c s ∧ d' ∈ C) ∨
      (∃ s < d, ∃ d' < d,
        !shiftRuleGraph d s d' ∧ ∃ c < K, !fstIdxDef c d' ∧ (∃ I < K, !nativeFormulaSetCertificate I c) ∧ (∃ B < K, !contextShiftCertificate B c s) ∧ d' ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ d₁ < d, ∃ d₂ < d,
        !cutRuleGraph d s p d₁ d₂ ∧ (∃ B < K, ∃ I < K, !scopedFormulaCertificate B I 0 p) ∧
        (∃ c < K, !fstIdxDef c d₁ ∧ !insertDef c p s ∧ d₁ ∈ C) ∧
        (∃ c < K, !fstIdxDef c d₂ ∧ ∃ np < K, (∃ B < K, !negCertificate B p np) ∧ !insertDef c np s ∧ d₂ ∈ C)) ∨
      (∃ s < d, ∃ p < d,
        !axmGraph d s p ∧ p ∈ s ∧ (∃ w < K, !axiomCheck w p)) )”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (T : ArithmeticTheory) [T.Δ₁]

theorem directProofRow_sound (axiomCheck : 𝚺ᴬ₀.Semisentence 2)
    (hAx : ∀ w p : V, (V ⊧/![w,p] axiomCheck.val) → p ∈ T.Δ₁Class)
    (K d C : V) (h : V ⊧/![K,d,C] (directProofRow axiomCheck).val) :
    Derivation.Phi T {j : V | j ∈ C} d := by
  unfold Derivation.Phi
  have num0 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x
      (Semiterm.Operator.numeral ℒₒᵣ 0).term = 0 := by rfl
  simp [directProofRow,Semiformula.Evalb,Semiterm.Operator.val,num0,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def,Matrix.empty_eq] at h
  obtain ⟨⟨_,K₀,_,ht⟩,H⟩ := h
  have hs := (nativeFormulaSetCertificate_iff (fstIdx d)).mp ⟨K₀,ht⟩
  refine ⟨hs,?_⟩
  rcases H with (⟨s,_,p,_,rfl,hp,u,_,⟨D,_,e⟩,hu⟩ | ⟨s,_,hd,_,h⟩ |
    ⟨s,_,p,_,q,_,dp,_,dq,_,hd,⟨_,hm⟩,⟨_,ep,hp⟩,_,eq,hq⟩ |
    ⟨s,_,p,_,q,_,i,_,hd,⟨_,hm⟩,_,_,e,hi⟩ |
    ⟨s,_,p,_,i,_,rfl,⟨_,hm⟩,_,u,_,⟨F,_,hf⟩,ss,_,⟨S,_,hz⟩,e,hi⟩ |
    ⟨s,_,p,_,t,_,i,_,rfl,⟨_,hm⟩,⟨H,_,ht⟩,_,u,_,⟨A,_,B,_,h⟩,e,hi⟩ |
    ⟨s,_,i,_,hd,_,h,hi⟩ |
    ⟨s,_,i,_,hd,_,⟨A,_,hA⟩,⟨B,_,hB⟩,hi⟩ |
    ⟨s,_,p,_,i,_,j,_,hd,⟨A,_,B,_,hB⟩,⟨_,ei,hi⟩,_,np,_,⟨D,_,ee⟩,ej,hj⟩ |
    ⟨s,_,p,_,hd,hp,w,_,hw⟩)
  · have hs' : IsFormulaSet ℒₒᵣ s := by simpa using hs
    have e' := (negCertificate_iff p u (hs' p hp).isUFormula).mp ⟨D,e⟩
    disj 1
    exact ⟨s,p,rfl,hp,e' ▸ hu⟩
  · disj 2
    exact ⟨s,hd,h⟩
  · disj 3
    exact ⟨s,p,q,dp,dq,hd,hm,⟨ep,hp⟩,eq,hq⟩
  · disj 4
    exact ⟨s,p,q,i,hd,hm,e,hi⟩
  · have hs' : IsFormulaSet ℒₒᵣ s := by simpa using hs
    have hp := IsSemiformula.all.mp (hs' _ hm)
    have ef := (nativeFreeCertificate_exact p u hp.isUFormula).mp ⟨F,hf⟩
    have ez := (contextShiftCertificate_iff s ss (fun q hq => (hs' q hq).isUFormula)).mp ⟨S,hz⟩
    disj 5
    exact ⟨s,p,i,rfl,hm,by simpa only [ef,ez] using e,hi⟩
  · have hs' : IsFormulaSet ℒₒᵣ s := by simpa using hs
    have hp := IsSemiformula.exs.mp (hs' _ hm)
    have ht' := (scopedTermCertificate_iff 0 t).mp ⟨H,ht⟩
    have ee := (nativeSingleTermSubst_exact t p u ht'.isUTerm hp.isUFormula).mp ⟨A,B,h⟩
    disj 6
    exact ⟨s,p,t,i,rfl,hm,ht',by simpa only [ee] using e,hi⟩
  · disj 7
    exact ⟨s,i,hd,h,hi⟩
  · have H := (nativeFormulaSetCertificate_iff _).mp ⟨A,hA⟩
    have ep := (contextShiftCertificate_iff (fstIdx i) s (fun q hq => (H q hq).isUFormula)).mp ⟨B,hB⟩
    disj 8
    exact ⟨s,i,hd,ep,hi⟩
  · have hp := (scopedFormulaCertificate_iff 0 p).mp ⟨A,B,hB⟩
    have ep := (negCertificate_iff p np hp.isUFormula).mp ⟨D,ee⟩
    disj 9
    exact ⟨s,p,i,j,hd,⟨ei,hi⟩,by simpa only [ep] using ej,hj⟩
  · disj 10
    exact ⟨s,p,hd,hp,hAx w p hw⟩

private theorem finiteBound (xs : List V) : ∃ K : V, ∀ x ∈ xs, x < K := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons t xs ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨max t K + 1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_left ..).trans_lt (lt_add_one _)
    · exact ((hK x hmem).le.trans (le_max_right ..)).trans_lt (lt_add_one _)

theorem directProofRow_complete (axiomCheck : 𝚺ᴬ₀.Semisentence 2)
    (hAx : ∀ p : V, p ∈ T.Δ₁Class → ∃ w : V, V ⊧/![w,p] axiomCheck.val)
    (d C : V) (h : Derivation.Phi T {j : V | j ∈ C} d)
    (hC : ∀ i ∈ C, IsFormulaSet ℒₒᵣ (fstIdx i)) :
    ∃ K : V, V ⊧/![K,d,C] (directProofRow axiomCheck).val := by
  obtain ⟨hs,h⟩ := h
  have main (d K I : V) (hD : fstIdx d < K) (hI : I < K)
      (ht : V ⊧/![I,fstIdx d] nativeFormulaSetCertificate.val) :
      fstIdx d < K ∧ ∃ I < K, V ⊧/![I,fstIdx d] nativeFormulaSetCertificate.val := ⟨hD,I,hI,ht⟩
  obtain ⟨I,ht⟩ := (nativeFormulaSetCertificate_iff _).mpr hs
  have num0 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x
      (Semiterm.Operator.numeral ℒₒᵣ 0).term = 0 := by rfl
  simp [directProofRow,Semiformula.Evalb,Semiterm.Operator.val,num0,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def,Matrix.empty_eq]
  rcases h with (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hv⟩ |
    ⟨s,p,q,i,j,rfl,hpq,⟨e,hi⟩,e',hj⟩ | ⟨s,p,q,i,rfl,hpq,e,hi⟩ |
    ⟨s,p,i,rfl,hp,e,hi⟩ | ⟨s,p,t,i,rfl,hp,hterm,e,hi⟩ |
    ⟨s,i,rfl,e,hi⟩ | ⟨s,i,rfl,e,hi⟩ |
    ⟨s,p,i,j,rfl,⟨ei,hi⟩,ej,hj⟩ | ⟨s,p,rfl,hp,ha⟩)
  · have hs' : IsFormulaSet ℒₒᵣ s := by simpa using hs
    obtain ⟨D,hD⟩ := negCertificate_complete p (hs' p hp).isUFormula
    obtain ⟨K,hK⟩ := finiteBound [s,I,neg ℒₒᵣ p,D]
    refine ⟨K,?_,?_⟩
    · simpa using main (axL s p) K I (by simpa using hK s (by simp)) (hK I (by simp)) ht
    · disj 1
      exact ⟨s,by simp,p,by simp,rfl,hp,_,hK _ (by simp),⟨D,hK _ (by simp),hD⟩,hn⟩
  · obtain ⟨K,hK⟩ := finiteBound [s,I,(^⊤ : V)]
    refine ⟨K,?_,?_⟩
    · simpa using main (verumIntro s) K I (by simpa using hK s (by simp)) (hK I (by simp)) ht
    · disj 2
      exact ⟨s,by simp,rfl,hK _ (by simp),hv⟩
  · obtain ⟨K,hK⟩ := finiteBound [s,I,p ^⋏ q,fstIdx i,fstIdx j]
    refine ⟨K,?_,?_⟩
    · simpa using main (andIntro s p q i j) K I (by simpa using hK s (by simp)) (hK I (by simp)) ht
    · disj 3
      exact ⟨s,by simp,p,by simp,q,by simp,i,by simp,j,by simp,rfl,
        ⟨hK _ (by simp),hpq⟩,⟨hK _ (by simp),e,hi⟩,hK _ (by simp),e',hj⟩
  · obtain ⟨K,hK⟩ := finiteBound [s,I,p ^⋎ q,fstIdx i,insert q s]
    refine ⟨K,?_,?_⟩
    · simpa using main (orIntro s p q i) K I (by simpa using hK s (by simp)) (hK I (by simp)) ht
    · disj 4
      exact ⟨s,by simp,p,by simp,q,by simp,i,by simp,rfl,
        ⟨hK _ (by simp),hpq⟩,hK _ (by simp),hK _ (by simp),e,hi⟩
  · have hs' : IsFormulaSet ℒₒᵣ s := by simpa using hs
    have hl := IsSemiformula.all.mp (hs' _ hp)
    obtain ⟨F,hF⟩ := (nativeFreeCertificate_exact p _ hl.isUFormula).mpr rfl
    obtain ⟨J,hJ⟩ := (contextShiftCertificate_iff s _ (fun q hq => (hs' q hq).isUFormula)).mpr rfl
    obtain ⟨K,hK⟩ := finiteBound [s,I,^∀p,fstIdx i,free ℒₒᵣ p,F,setShift ℒₒᵣ s,J]
    refine ⟨K,?_,?_⟩
    · simpa using main (allIntro s p i) K I (by simpa using hK s (by simp)) (hK I (by simp)) ht
    · disj 5
      exact ⟨s,by simp,p,by simp,i,by simp,rfl,⟨hK _ (by simp),hp⟩,hK _ (by simp),
        _,hK _ (by simp),⟨F,hK _ (by simp),hF⟩,_,hK _ (by simp),⟨J,hK _ (by simp),hJ⟩,e,hi⟩
  · have hs' : IsFormulaSet ℒₒᵣ s := by simpa using hs
    have hl := IsSemiformula.exs.mp (hs' _ hp)
    obtain ⟨A,hA⟩ := (scopedTermCertificate_iff 0 t).mpr hterm
    obtain ⟨B,D,hBD⟩ := (nativeSingleTermSubst_exact t p _ hterm.isUTerm hl.isUFormula).mpr rfl
    obtain ⟨K,hK⟩ := finiteBound [s,I,^∃p,A,fstIdx i,substs1 ℒₒᵣ t p,B,D]
    refine ⟨K,?_,?_⟩
    · simpa using main (exsIntro s p t i) K I (by simpa using hK s (by simp)) (hK I (by simp)) ht
    · disj 6
      exact ⟨s,by simp,p,by simp,t,by simp,i,by simp,rfl,⟨hK _ (by simp),hp⟩,
        ⟨A,hK _ (by simp),hA⟩,hK _ (by simp),_,hK _ (by simp),⟨B,hK _ (by simp),D,hK _ (by simp),hBD⟩,e,hi⟩
  · obtain ⟨K,hK⟩ := finiteBound [s,I,fstIdx i]
    refine ⟨K,?_,?_⟩
    · simpa using main (wkRule s i) K I (by simpa using hK s (by simp)) (hK I (by simp)) ht
    · disj 7
      exact ⟨s,by simp,i,by simp,rfl,hK _ (by simp),e,hi⟩
  · have hfs := hC i hi
    obtain ⟨A,hA⟩ := (nativeFormulaSetCertificate_iff _).mpr hfs
    obtain ⟨J,hJ⟩ := (contextShiftCertificate_iff _ s (fun q hq => (hfs q hq).isUFormula)).mpr e
    obtain ⟨K,hK⟩ := finiteBound [s,I,fstIdx i,A,J]
    refine ⟨K,?_,?_⟩
    · simpa using main (shiftRule s i) K I (by simpa using hK s (by simp)) (hK I (by simp)) ht
    · disj 8
      exact ⟨s,by simp,i,by simp,rfl,hK _ (by simp),⟨A,hK _ (by simp),hA⟩,⟨J,hK _ (by simp),hJ⟩,hi⟩
  · have hfs := hC i hi
    have hp := hfs p (by rw [ei]; simp)
    obtain ⟨A,B,hAB⟩ := (scopedFormulaCertificate_iff 0 p).mpr hp
    obtain ⟨D,hD⟩ := negCertificate_complete p hp.isUFormula
    obtain ⟨K,hK⟩ := finiteBound [s,I,A,B,fstIdx i,fstIdx j,neg ℒₒᵣ p,D]
    refine ⟨K,?_,?_⟩
    · simpa using main (cutRule s p i j) K I (by simpa using hK s (by simp)) (hK I (by simp)) ht
    · disj 9
      exact ⟨s,by simp,p,by simp,i,by simp,j,by simp,rfl,⟨A,hK _ (by simp),B,hK _ (by simp),hAB⟩,
        ⟨hK _ (by simp),ei,hi⟩,hK _ (by simp),_,hK _ (by simp),⟨D,hK _ (by simp),hD⟩,ej,hj⟩
  · obtain ⟨J,hJ⟩ := hAx p ha
    obtain ⟨K,hK⟩ := finiteBound [s,I,J]
    refine ⟨K,?_,?_⟩
    · simpa using main (axm s p) K I (by simpa using hK s (by simp)) (hK I (by simp)) ht
    · disj 10
      exact ⟨s,by simp,p,by simp,rfl,hp,J,hK _ (by simp),hJ⟩

#print axioms directProofRow_complete

#print axioms directProofRow_sound
end

end TruthLib.RigidityFullReflection
