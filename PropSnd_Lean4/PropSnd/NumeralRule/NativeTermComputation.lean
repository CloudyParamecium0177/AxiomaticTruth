import PropSnd.NumeralRule.NativeNumeralEquality
import PropSnd.NumeralRule.NamedTermEncodeArity
import PropSnd.Witness.Normalize
import PropSnd.Hilbert.Regularity
import PropSnd.NumeralRule.NamedFormulaInstantiate
import PropSnd.NumeralRule.NamedFormulaEncodeEquations
namespace PropSnd.NumeralRule.NativeTermComputation
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private def enc (t : V) : Bootstrapping.Term V ℒₒᵣ := ⟨encodeTerm t,encodeTerm_arity 0 t⟩
private theorem typed {t : V} (h : (𝗣𝗔 : ArithmeticTheory).Provable
    (qqEQ (encodeTerm t) (numeral (value t)))) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ enc t ≐ 𝕹 (value t) :=
  (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ := (enc t ≐ 𝕹 (value t)))).mpr h
theorem named_closed_computes :
    ∀ t : V, Code.ClosedTerm t → (𝗣𝗔 : ArithmeticTheory).Provable
      (qqEQ (encodeTerm t) (numeral (value t))) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply paStrong
  · unfold Code.ClosedTerm Code.value
    arith_def
  intro t ih h
  rcases termCases t with rfl | ⟨v,rfl⟩ | ⟨t,rfl⟩ | ⟨t,u,rfl⟩ | ⟨t,u,rfl⟩
  · have ee := Bootstrapping.Arithmetic.eq_refl (𝗣𝗔 : ArithmeticTheory) (𝕹 (0 : V))
    have hh := (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔)
      (σ := (𝕹 (0 : V) ≐ 𝕹 (0 : V)))).mp ee
    simpa [nativeZero_eq] using hh
  · exact (not_closed_var v h).elim
  · have he := typed (ih t (tag_lt t 2 (by decide)) ((closed_succ_iff t).mp h))
    have hs : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ enc t + 𝕹 (1 : V) ≐ 𝕹 (value t + 1) :=
      eq_trans (subst_add_eq_add (𝗣𝗔 : ArithmeticTheory) _ _ _ _ ⨀! he ⨀!
        (Bootstrapping.Arithmetic.eq_refl (𝗣𝗔 : ArithmeticTheory) (𝕹 (1 : V))))
        (numeral_add (𝗣𝗔 : ArithmeticTheory) _ _)
    have hh := (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ :=
      (enc t + 𝕹 (1 : V) ≐ 𝕹 (value t + 1)))).mp hs
    simpa [enc,nativeOne_eq] using hh
  · have hh : ⟪t,u⟫ < Code.add t u := tag_lt ⟪t,u⟫ 3 (by decide)
    have ht := typed (ih t ((le_pair_left _ _).trans_lt hh) ((closed_add_iff t u).mp h).1)
    have hu := typed (ih u ((le_pair_right _ _).trans_lt hh) ((closed_add_iff t u).mp h).2)
    have hs := eq_trans (subst_add_eq_add (𝗣𝗔 : ArithmeticTheory) _ _ _ _ ⨀! ht ⨀! hu)
      (numeral_add (𝗣𝗔 : ArithmeticTheory) (value t) (value u))
    have h' := (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ :=
      (enc t + enc u ≐ 𝕹 (value t + value u)))).mp hs
    simpa [enc] using h'
  · have hh : ⟪t,u⟫ < Code.mul t u := tag_lt ⟪t,u⟫ 4 (by decide)
    have ht := typed (ih t ((le_pair_left _ _).trans_lt hh) ((closed_mul_iff t u).mp h).1)
    have hu := typed (ih u ((le_pair_right _ _).trans_lt hh) ((closed_mul_iff t u).mp h).2)
    have hs := eq_trans (subst_mul_eq_mul (𝗣𝗔 : ArithmeticTheory) _ _ _ _ ⨀! ht ⨀! hu)
      (numeral_mul (𝗣𝗔 : ArithmeticTheory) (value t) (value u))
    have h' := (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ :=
      (enc t * enc u ≐ 𝕹 (value t * value u)))).mp hs
    simpa [enc] using h'
theorem named_closed_eq {t u : V} (ht : Code.ClosedTerm t) (hu : Code.ClosedTerm u)
    (he : value t = value u) : (𝗣𝗔 : ArithmeticTheory).Provable (qqEQ (encodeTerm t) (encodeTerm u)) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  have h₁ := typed (named_closed_computes t ht)
  have h₂ := typed (named_closed_computes u hu)
  rw [he] at h₁
  exact (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ := (enc t ≐ enc u))).mp
    (eq_trans h₁ ((Bootstrapping.Arithmetic.eq_symm (𝗣𝗔 : ArithmeticTheory) _ _) ⨀! h₂))
theorem named_closed_ne {t u : V} (ht : Code.ClosedTerm t) (hu : Code.ClosedTerm u)
    (he : value t ≠ value u) : (𝗣𝗔 : ArithmeticTheory).Provable (qqNEQ (encodeTerm t) (encodeTerm u)) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  have h₁ := typed (named_closed_computes t ht)
  have h₂ := typed (named_closed_computes u hu)
  have h₃ := Bootstrapping.Arithmetic.eq_symm (𝗣𝗔 : ArithmeticTheory) _ _ ⨀! h₁
  have h₄ := Bootstrapping.Arithmetic.eq_symm (𝗣𝗔 : ArithmeticTheory) _ _ ⨀! h₂
  exact (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ := (enc t ≉ enc u))).mp
    (subst_ne (𝗣𝗔 : ArithmeticTheory) _ _ _ _ ⨀! h₃ ⨀! h₄ ⨀! numeral_ne (𝗣𝗔 : ArithmeticTheory) he)
theorem named_atomic_true {t u : V} (ht : Code.ClosedTerm t) (hu : Code.ClosedTerm u)
    (he : value t = value u) : (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Code.eqn t u)) := by
  simpa [encodeFormula,formulaPair_eqn] using named_closed_eq ht hu he

theorem named_atomic_false {t u : V} (ht : Code.ClosedTerm t) (hu : Code.ClosedTerm u)
    (he : value t ≠ value u) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Code.neg (Code.eqn t u))) := by
  simpa [encodeFormula,encodeComplement,formulaPair_neg,formulaPair_eqn] using named_closed_ne ht hu he


set_option maxHeartbeats 2400000 in
open NativeAbstraction in
private theorem closed_term_stable (r : V) : Code.ClosedTerm r →
    termBShift ℒₒᵣ (encodeTerm r) = encodeTerm r ∧
    ∀ d y, absTerm d y (encodeTerm r) = encodeTerm r := by
  let Stable := fun t : V => termBShift ℒₒᵣ t = t ∧ ∀ d y, absTerm d y t = t
  have hFunc (k f ts : V) (hf : (ℒₒᵣ : Language).IsFunc k f)
      (hv : IsUTermVec ℒₒᵣ k ts) (hi : ∀ i < k, Stable ts.[i]) :
      Stable (^func k f ts) := by
    constructor
    · rw [termBShift_func hf hv]
      congr 1
      apply nth_ext' k (len_termBShiftVec hv) hv.lh.symm
      intro i li
      rw [nth_termBShiftVec hv li]
      exact (hi i li).1
    · intro d y
      rw [absTerm_func d y hf hv]
      congr 1
      apply nth_ext' k (absTerms_len d y hv) hv.lh.symm
      intro i li
      rw [absTerms_nth d y hv li]
      exact (hi i li).2 d y
  have h0 : Stable (nativeZero : V) := hFunc 0 _ _ LOR_func_zeroIndex (by simp) (by simp)
  have h1 : Stable (nativeOne : V) := hFunc 0 _ _ LOR_func_oneIndex (by simp) (by simp)
  have bin (a b : V) (ha : Stable a) (hb : Stable b)
      (haf : IsUTerm ℒₒᵣ a) (hbf : IsUTerm ℒₒᵣ b) :
      ∀ f, (ℒₒᵣ : Language).IsFunc 2 f → Stable (^func 2 f (?[a,b])) := by
    intro f hf
    apply hFunc 2 f _ hf (by simp [haf,hbf])
    intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simpa using ha
    · have hj : j + 1 < (1:V)+1 := by rwa [one_add_one_eq_two]
      have j0 : j=0 := by simpa using hj
      subst j
      simpa using hb
  have hAll : ∀ r : V, Code.ClosedTerm r → Stable (encodeTerm r) := by
    letI : FirstOrder.Language.DefinableFunction₁ ℒₒᵣ (encodeTerm : V → V) :=
      fromSigma
    letI : FirstOrder.Language.DefinableFunction₁ ℒₒᵣ (termBShift (V:=V) ℒₒᵣ) :=
      fromSigma
    letI : FirstOrder.Language.DefinableFunction₃ ℒₒᵣ (absTerm : V → V → V → V) :=
      fromSigma
    apply paStrong
    · unfold Stable Code.ClosedTerm
      arith_def
    intro r ih hr
    rcases termCases r with rfl | ⟨v,rfl⟩ | ⟨t,rfl⟩ | ⟨t,u,rfl⟩ | ⟨t,u,rfl⟩
    · simpa using h0
    · exact (not_closed_var v hr).elim
    · rw [encode_succ,qqAdd]
      exact bin _ _ (ih t (tag_lt t 2 (by decide)) ((closed_succ_iff t).mp hr)) h1
        (encodeTerm_arity 0 t).isUTerm (by simp [nativeOne]) _ LOR_func_addIndex
    · rw [encode_add,qqAdd]
      have htu := (closed_add_iff t u).mp hr
      have hh : ⟪t,u⟫ < Code.add t u := tag_lt ⟪t,u⟫ 3 (by decide)
      exact bin _ _ (ih t ((le_pair_left _ _).trans_lt hh) htu.1)
        (ih u ((le_pair_right _ _).trans_lt hh) htu.2)
        (encodeTerm_arity 0 t).isUTerm (encodeTerm_arity 0 u).isUTerm _ LOR_func_addIndex
    · rw [encode_mul,qqMul]
      have htu := (closed_mul_iff t u).mp hr
      have hh : ⟪t,u⟫ < Code.mul t u := tag_lt ⟪t,u⟫ 4 (by decide)
      exact bin _ _ (ih t ((le_pair_left _ _).trans_lt hh) htu.1)
        (ih u ((le_pair_right _ _).trans_lt hh) htu.2)
        (encodeTerm_arity 0 t).isUTerm (encodeTerm_arity 0 u).isUTerm _ LOR_func_mulIndex
  exact hAll r

theorem instantiate_named_closed (x t p : V) (ht : Code.ClosedTerm t) :
    substs1 ℒₒᵣ (encodeTerm t) (NativeAbstraction.abstractFree 0 x (encodeFormula p)) =
      encodeFormula (Code.replace x t p) := by
  have h := closed_term_stable t ht
  simpa only [substs1] using (instantiate_encodeFormula_signed x t p h.1 (fun y _ d => h.2 d y)).1

theorem native_named_regular_imp (x p : V) {t u : V} (ht : Code.ClosedTerm t) (hu : Code.ClosedTerm u)
    (h : value t = value u) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (neg ℒₒᵣ (encodeFormula (Code.replace x t p)) ^⋎ encodeFormula (Code.replace x u p)) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  let F : Bootstrapping.Semiformula V ℒₒᵣ 1 := ⟨NativeAbstraction.abstractFree 0 x (encodeFormula p),
    by simpa using NativeAbstraction.abstractFree_arity x (encode_signed p).1⟩
  have he : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ enc t ≐ enc u :=
    (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ := (enc t ≐ enc u))).mpr (named_closed_eq ht hu h)
  have hf := Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) F (enc t) (enc u) ⨀! he
  have hp := (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ :=
    (F.subst ![enc t] ➝ F.subst ![enc u]))).mp hf
  change (𝗣𝗔 : ArithmeticTheory).Provable
    (neg ℒₒᵣ (substs1 ℒₒᵣ (encodeTerm t) (NativeAbstraction.abstractFree 0 x (encodeFormula p))) ^⋎
      substs1 ℒₒᵣ (encodeTerm u) (NativeAbstraction.abstractFree 0 x (encodeFormula p))) at hp
  rwa [instantiate_named_closed x t p ht,instantiate_named_closed x u p hu] at hp

open PropSnd.Hilbert.Simul in
set_option maxHeartbeats 2400000 in
theorem native_named_simul_imp (xs ts us : V) :
    ∀ n, DistinctUpTo n xs →
      (∀ i < n, Code.ClosedTerm (nth ts i) ∧ Code.ClosedTerm (nth us i) ∧
        value (nth ts i) = value (nth us i)) →
      ∀ f : V, (𝗣𝗔 : ArithmeticTheory).Provable
        (neg ℒₒᵣ (encodeFormula (simulUpTo n xs ts f)) ^⋎
          encodeFormula (simulUpTo n xs us f)) := by
  let E : V → Bootstrapping.Formula V ℒₒᵣ := fun f => ⟨encodeFormula f,(encode_signed f).1⟩
  have adapt (f g : V) : (𝗣𝗔 : ArithmeticTheory).Provable
      (neg ℒₒᵣ (encodeFormula f) ^⋎ encodeFormula g) ↔
      (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ E f ➝ E g :=
    (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ := (E f ➝ E g))).symm
  letI : FirstOrder.Language.DefinableFunction₁ ℒₒᵣ (encodeFormula : V → V) := fromSigma
  letI : FirstOrder.Language.DefinableFunction₁ ℒₒᵣ (neg (V:=V) ℒₒᵣ) := fromSigma
  letI : FirstOrder.Language.DefinableFunction₁ ℒₒᵣ (Code.value : V → V) := by
    unfold Code.value
    arith_def
  letI : FirstOrder.Language.DefinableFunction₂ ℒₒᵣ (qqOr : V → V → V) := fromSigma
  letI : FirstOrder.Language.DefinablePred ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Provable (V:=V)) := fromSigma
  refine paInd ?_ ?_ ?_
  · have hD : FirstOrder.Language.DefinablePred ℒₒᵣ (fun n => DistinctUpTo n xs) := by
      unfold DistinctUpTo
      arith_def
    have hA : FirstOrder.Language.DefinablePred ℒₒᵣ
        (fun n => ∀ i < n, Code.ClosedTerm (nth ts i) ∧ Code.ClosedTerm (nth us i) ∧
          value (nth ts i) = value (nth us i)) := by
      unfold Code.ClosedTerm
      arith_def
    have hP : FirstOrder.Language.Definable ℒₒᵣ (fun z : Fin 2 → V =>
        (𝗣𝗔 : ArithmeticTheory).Provable
          (neg ℒₒᵣ (encodeFormula (simulUpTo (z 1) xs ts (z 0))) ^⋎
            encodeFormula (simulUpTo (z 1) xs us (z 0)))) := by
      have hS (c : V) : FirstOrder.Language.DefinableFunction ℒₒᵣ
          (fun z : Fin 2 → V => simulUpTo (z 1) xs c (z 0)) :=
        FirstOrder.Language.DefinableFunction₄.comp (F:=simulUpTo)
          (FirstOrder.Language.DefinableFunction.projection 1)
          (FirstOrder.Language.DefinableFunction.const xs)
          (FirstOrder.Language.DefinableFunction.const c)
          (FirstOrder.Language.DefinableFunction.projection 0)
      have hEncode (c : V) : FirstOrder.Language.DefinableFunction ℒₒᵣ
          (fun z : Fin 2 → V => encodeFormula (simulUpTo (z 1) xs c (z 0))) :=
        FirstOrder.Language.DefinableFunction₁.comp (F:=encodeFormula) (hS c)
      exact FirstOrder.Language.DefinablePred.comp (P := (𝗣𝗔 : ArithmeticTheory).Provable)
        (FirstOrder.Language.DefinableFunction₂.comp (F := qqOr)
          (FirstOrder.Language.DefinableFunction₁.comp
            (F:=Bootstrapping.neg ℒₒᵣ) (hEncode ts)) (hEncode us))
    exact FirstOrder.Language.Definable.imp hD
      (FirstOrder.Language.Definable.imp hA (FirstOrder.Language.Definable.all hP))
  · intro _ _ f
    simpa only [simulUpTo_zero] using (adapt f f).mpr C!_id
  · intro n ih hd ha f
    have hd' : DistinctUpTo n xs := fun i hi j hj => hd i (hi.trans (lt_add_one _)) j (hj.trans (lt_add_one _))
    have ha' : ∀ i < n, Code.ClosedTerm (nth ts i) ∧ Code.ClosedTerm (nth us i) ∧
        value (nth ts i) = value (nth us i) := fun i hi => ha i (hi.trans (lt_add_one _))
    have hf : ∀ i < n, nth xs i ≠ nth xs n :=
      fun i hi eq => (ne_of_lt hi) (hd i (hi.trans (lt_add_one _)) n (lt_add_one _) eq)
    obtain ⟨hT,hU,hV⟩ := ha n (lt_add_one _)
    have h₁ := native_named_regular_imp (nth xs n) (simulUpTo n xs ts f) hT hU hV
    have h₂ := ih hd' ha' (replace (nth xs n) (nth us n) f)
    rw [← replace_simul_comm hU xs ts f n hf (fun i hi => (ha' i hi).1),
      ← replace_simul_comm hU xs us f n hf (fun i hi => (ha' i hi).2.1)] at h₂
    rw [simulUpTo_succ,simulUpTo_succ]
    exact (adapt _ _).mpr (C!_trans ((adapt _ _).mp h₁) ((adapt _ _).mp h₂))

open PropSnd.Hilbert.Simul in
theorem native_named_simul_REG (f xs ts ts' : V)
    (hd : DistinctUpTo (len xs) xs)
    (ha : ∀ i < len xs, Code.ClosedTerm (nth ts i) ∧ Code.ClosedTerm (nth ts' i) ∧
      value (nth ts i) = value (nth ts' i)) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (neg ℒₒᵣ (encodeFormula (simul xs ts f)) ^⋎ encodeFormula (simul xs ts' f)) ∧
    (𝗣𝗔 : ArithmeticTheory).Provable
      (neg ℒₒᵣ (encodeFormula (simul xs ts' f)) ^⋎ encodeFormula (simul xs ts f)) :=
  ⟨native_named_simul_imp xs ts ts' (len xs) hd ha f,
    native_named_simul_imp xs ts' ts (len xs) hd
      (fun i hi => ⟨(ha i hi).2.1,(ha i hi).1,(ha i hi).2.2.symm⟩) f⟩

#print axioms native_named_simul_imp
#print axioms native_named_simul_REG

#print axioms instantiate_named_closed
#print axioms native_named_regular_imp

#print axioms named_atomic_true
#print axioms named_atomic_false

#print axioms named_closed_computes
#print axioms named_closed_eq
#print axioms named_closed_ne
end
end PropSnd.NumeralRule.NativeTermComputation
