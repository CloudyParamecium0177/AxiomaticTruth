import PropSnd.NumeralRule.NamedNativeTerminal
import PropSnd.NumeralRule.NativeClosedByInstantiation
import PropSnd.Definability.ClosedTemplateReading
import PropSnd.Hilbert.Standard
import PropSnd.NumeralRule.NativeTermComputation

namespace PropSnd.NumeralRule.NamedEncode
open LO LO.Entailment LO.Entailment.FiniteContext LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability PropSnd.Witness PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem encodedOne : (nativeOne : V) = (Bootstrapping.Arithmetic.one : V) := by
  simp [nativeOne,Bootstrapping.Arithmetic.one,qqFunc_absolute,qqFuncN_eq_qqFunc]

/-- The independent native arithmetic evaluator computes the old closed
term's value, at every internal term depth. -/
theorem encode_closed_term_value (b a : V) :
    ∀ t : V, Code.ClosedTerm t →
      CanonicalTermValue.value b a (encodeTerm t) = Code.value t := by
  haveI : 𝚺₁-Function₃ (fun t b a : V => CanonicalTermValue.value b a t) :=
    CanonicalTermValue.valueDefined.to_definable
  haveI : Language.DefinableFunction₃ ℒₒᵣ (fun t b a : V => CanonicalTermValue.value b a t) := fromSigma
  haveI : Language.DefinableFunction₁ ℒₒᵣ (encodeTerm : V → V) := fromSigma
  apply paStrong
  · have hC : Language.DefinablePred ℒₒᵣ (Code.ClosedTerm : V → Prop) := by
      unfold Code.ClosedTerm
      arith_def
    haveI : Language.DefinableFunction₁ ℒₒᵣ (Code.value : V → V) := by unfold Code.value; arith_def
    refine hC.imp ?_
    exact Language.DefinableRel.comp (P := Eq)
      (Language.DefinableFunction₃.comp (F := fun t b a : V => CanonicalTermValue.value b a t)
        (Language.DefinableFunction₁.comp (F := encodeTerm) (Language.DefinableFunction.projection 0))
        (Language.DefinableFunction.const b) (Language.DefinableFunction.const a))
      (Language.DefinableFunction₁.comp (F := Code.value) (Language.DefinableFunction.projection 0))
  intro t ih ht
  rcases Code.termCases t with rfl | ⟨i,rfl⟩ | ⟨x,rfl⟩ | ⟨x,y,rfl⟩ | ⟨x,y,rfl⟩
  · simp [nativeZero_eq]
  · exact (not_closed_var _ ht).elim
  · have hx := ih x (Code.tag_lt x 2 (by decide)) ((closed_succ_iff x).mp ht)
    rw [encode_succ,encodedOne,CanonicalTermValue.value_add _ _
      _ _ (encodeTerm_arity 0 x).isUTerm (one_semiterm (n := (0 : V))).isUTerm,hx]
    simp
  · have hxy : ⟪x,y⟫ < Code.add x y := Code.tag_lt _ 3 (by decide)
    obtain ⟨hx,hy⟩ := (closed_add_iff x y).mp ht
    rw [encode_add,CanonicalTermValue.value_add _ _ _ _
      (encodeTerm_arity 0 x).isUTerm (encodeTerm_arity 0 y).isUTerm,
      ih x ((le_pair_left _ _).trans_lt hxy) hx,
      ih y ((le_pair_right _ _).trans_lt hxy) hy]
    simp
  · have hxy : ⟪x,y⟫ < Code.mul x y := Code.tag_lt _ 4 (by decide)
    obtain ⟨hx,hy⟩ := (closed_mul_iff x y).mp ht
    rw [encode_mul,CanonicalTermValue.value_mul _ _ _ _
      (encodeTerm_arity 0 x).isUTerm (encodeTerm_arity 0 y).isUTerm,
      ih x ((le_pair_left _ _).trans_lt hxy) hx,
      ih y ((le_pair_right _ _).trans_lt hxy) hy]
    simp

def NativeClosed (p : V) : Prop :=
  IsFormula ℒₒᵣ p ∧ shift ℒₒᵣ p = p

theorem encodeFormula_nativeClosed (p : V) (hp : Code.Sent p) :
    NativeClosed (encodeFormula p) :=
  ⟨(encode_signed p).1,encodeFormula_closed_shift hp⟩

def nativeTruthPullback (S : V → Prop) (p : V) : Prop :=
  Code.Sent p ∧ S (encodeFormula p)

theorem nativeTruthPullback_neg (S : V → Prop)
    (cl : ∀ p, NativeClosed p → (S (neg ℒₒᵣ p) ↔ ¬ S p))
    (p : V) (hp : Code.Sent p) :
    nativeTruthPullback S (Code.neg p) ↔ ¬ nativeTruthPullback S p := by
  have h : encodeFormula (Code.neg p) = neg ℒₒᵣ (encodeFormula p) := by
    rw [← (encode_signed p).2.2]
    simp [encodeFormula,encodeComplement,formulaPair_neg]
  simp [nativeTruthPullback,h,sent_neg_iff,hp,cl _ (encodeFormula_nativeClosed _ hp)]

theorem nativeTruthPullback_and (S : V → Prop)
    (cl : ∀ p q, NativeClosed p → NativeClosed q →
      (S (qqAnd p q) ↔ S p ∧ S q))
    (p q : V) (hp : Code.Sent p) (hq : Code.Sent q) :
    nativeTruthPullback S (Code.and p q) ↔
      nativeTruthPullback S p ∧ nativeTruthPullback S q := by
  have h : encodeFormula (Code.and p q) = qqAnd (encodeFormula p) (encodeFormula q) := by
    simp [encodeFormula,formulaPair_and]
  simp [nativeTruthPullback,h,sent_and_iff,hp,hq,cl _ _ (encodeFormula_nativeClosed _ hp)
    (encodeFormula_nativeClosed _ hq)]

theorem nativeTruthPullback_eqn (S : V → Prop)
    (readEq : ∀ t u : V, IsSemiterm ℒₒᵣ 0 t → IsSemiterm ℒₒᵣ 0 u →
      NativeClosed (qqEQ t u) → (S (qqEQ t u) ↔
        CanonicalTermValue.value 0 0 t = CanonicalTermValue.value 0 0 u))
    (t u : V) (ht : Code.ClosedTerm t) (hu : Code.ClosedTerm u) :
    nativeTruthPullback S (Code.eqn t u) ↔ Code.value t = Code.value u := by
  have hh := PropSnd.Hilbert.Standard.sent_eqn ht hu
  have h : encodeFormula (Code.eqn t u) = qqEQ (encodeTerm t) (encodeTerm u) := by
    simp [encodeFormula,formulaPair_eqn]
  have he := encodeFormula_nativeClosed _ hh
  rw [h] at he
  simp only [nativeTruthPullback,hh,true_and,h,
    readEq _ _ (encodeTerm_arity 0 _) (encodeTerm_arity 0 _) he,
    encode_closed_term_value 0 0 t ht,encode_closed_term_value 0 0 u hu]

/-- Native universal readout in the actual successor-numeral convention,
not a claim that the canonical binary numeral has the same literal code.
This hypothesis must be derived from assignment CS if using that presentation. -/
theorem nativeTruthPullback_all (S : V → Prop)
    (readAll : ∀ m, IsSemiformula ℒₒᵣ 1 m → NativeClosed (qqAll m) →
      (S (qqAll m) ↔ ∀ a : V, S (substs1 ℒₒᵣ (successorNumeral a) m)))
    (x p : V) (hp : Code.Sent (Code.allQ x p)) :
    nativeTruthPullback S (Code.allQ x p) ↔
      ∀ a : V, nativeTruthPullback S (Code.replace x (Code.num a) p) := by
  have h : encodeFormula (Code.allQ x p) =
      qqAll (NativeAbstraction.abstractFree 0 x (encodeFormula p)) := by
    simp [encodeFormula,formulaPair_allQ]
  have hh := encodeFormula_nativeClosed _ hp
  rw [h] at hh
  have hm : IsSemiformula ℒₒᵣ 1 (NativeAbstraction.abstractFree 0 x (encodeFormula p)) :=
    by simpa using (NativeAbstraction.abstractFree_arity x (encode_signed p).1)
  simp only [nativeTruthPullback,hp,true_and,h,readAll _ hm hh,instantiate_encodeFormula,
    fun a : V => PropSnd.Hilbert.Subst.sentInstanceTerm hp (Code.num_closed a)]

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne in
/-- Genuine full internal-length simultaneous REG of the pullback follows
from native ground PA reflection and the native implication law. Plain
CS alone is not asserted to supply reflection. -/
theorem nativeTruthPullback_reg (S : V → Prop)
    (sound : ∀ p, NativeClosed p → (𝗣𝗔 : ArithmeticTheory).Provable p → S p)
    (readImp : ∀ p q : V, NativeClosed p → NativeClosed q →
      (S (qqOr (neg ℒₒᵣ p) q) ↔ (S p → S q))) :
    Simul.Reg (nativeTruthPullback S) := by
  intro p xs ts us hd _ _ ha ht hu
  have h := NativeTermComputation.native_named_simul_REG p xs ts us hd ha
  have step (f g : V) (hf : Code.Sent f) (hg : Code.Sent g)
      (hpr : (𝗣𝗔 : ArithmeticTheory).Provable (qqOr (neg ℒₒᵣ (encodeFormula f)) (encodeFormula g))) :
      S (encodeFormula f) → S (encodeFormula g) := by
    have henc : encodeFormula (Code.imp f g) =
        qqOr (neg ℒₒᵣ (encodeFormula f)) (encodeFormula g) := by
      rw [encode_imp,(encode_signed f).2.2]
    have hleg := encodeFormula_nativeClosed _ ((sent_imp_iff f g).mpr ⟨hf,hg⟩)
    rw [henc] at hleg
    exact (readImp _ _ (encodeFormula_nativeClosed _ hf) (encodeFormula_nativeClosed _ hg)).mp
      (sound _ hleg hpr)
  exact ⟨fun h₁ => ⟨hu,step _ _ ht hu h.1 h₁.2⟩,
    fun h₂ => ⟨ht,step _ _ hu ht h.2 h₂.2⟩⟩

private theorem nativeClosed_subst1 {m t : V}
    (hm : IsSemiformula ℒₒᵣ 1 m) (hf : shift ℒₒᵣ m = m)
    (ht : CanonicalClosedTerm t) : NativeClosed (substs1 ℒₒᵣ t m) := by
  have hv : IsSemitermVec ℒₒᵣ 1 0 (?[t] : V) := by simp [ht.1]
  refine ⟨IsSemiformula.substs1 ht.1 hm,?_⟩
  unfold substs1
  rw [shift_substs hm hv,hf,termShiftVec_cons₁ ht.1.isUTerm,ht.2]

private theorem nativeClosed_imp {p q : V} (hp : NativeClosed p) (hq : NativeClosed q) :
    NativeClosed (qqOr (neg ℒₒᵣ p) q) := by
  refine ⟨?_,?_⟩
  · exact (IsSemiformula.or (L:=ℒₒᵣ)).mpr ⟨hp.1.neg,hq.1⟩
  · rw [shift_or hp.1.neg.isUFormula hq.1.isUFormula,shift_neg hp.1,hp.2,hq.2]

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne in
private theorem native_numeral_instance_implications {p : V}
    (hp : IsSemiformula ℒₒᵣ 1 p) (a : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (qqOr (neg ℒₒᵣ (substs1 ℒₒᵣ (numeral a) p))
           (substs1 ℒₒᵣ (successorNumeral a) p)) ∧
    (𝗣𝗔 : ArithmeticTheory).Provable
      (qqOr (neg ℒₒᵣ (substs1 ℒₒᵣ (successorNumeral a) p))
           (substs1 ℒₒᵣ (numeral a) p)) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  let F : Bootstrapping.Semiformula V ℒₒᵣ 1 := ⟨p,by simpa using hp⟩
  let A : Bootstrapping.Term V ℒₒᵣ := 𝕹 a
  let B : Bootstrapping.Term V ℒₒᵣ := ⟨successorNumeral a,successorNumeral_closed a⟩
  have he : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ B ≐ A :=
    (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔)
      (σ := (B ≐ A))).mpr (NativeCheckedRejection.native_numeral_eq a)
  have hre := (Bootstrapping.Arithmetic.eq_symm (𝗣𝗔 : ArithmeticTheory) B A) ⨀! he
  have h₁ := Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) F A B ⨀! hre
  have h₂ := Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) F B A ⨀! he
  exact ⟨(tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔)
    (σ := (F.subst ![A] ➝ F.subst ![B]))).mp h₁,
    (tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔)
    (σ := (F.subst ![B] ➝ F.subst ![A]))).mp h₂⟩

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne in
/-- Readout for all internal one-place matrices, comparing two concrete
numeral conventions using native ground reflection, not standard syntax induction. -/
theorem nativeTruth_default_iff_successor (S : V → Prop)
    (sound : ∀ p, NativeClosed p → (𝗣𝗔 : ArithmeticTheory).Provable p → S p)
    (readImp : ∀ p q : V, NativeClosed p → NativeClosed q →
      (S (qqOr (neg ℒₒᵣ p) q) ↔ (S p → S q)))
    {m : V} (hm : IsSemiformula ℒₒᵣ 1 m) (hc : NativeClosed (qqAll m)) (a : V) :
    S (substs1 ℒₒᵣ (numeral a) m) ↔ S (substs1 ℒₒᵣ (successorNumeral a) m) := by
  have e := hc.2
  rw [shift_all hm.isUFormula,qqAll_inj] at e
  have hd := nativeClosed_subst1 hm e ⟨numeral_semiterm 0 a, numeral_shift a⟩
  have hs := nativeClosed_subst1 hm e (canonicalClosedTerm_successorNumeral a)
  have H := native_numeral_instance_implications hm a
  exact ⟨(readImp _ _ hd hs).mp (sound _ (nativeClosed_imp hd hs) H.1),
    (readImp _ _ hs hd).mp (sound _ (nativeClosed_imp hs hd) H.2)⟩

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne in
/-- An assignment presentation may use default-numeral closure. Given that
literal readout, the old successor syntax law follows for arbitrary internal
matrices and arbitrary internal inputs. -/
theorem nativeTruthPullback_all_of_assignment (S : V → Prop) (D : V → V → Prop)
    (sound : ∀ p, NativeClosed p → (𝗣𝗔 : ArithmeticTheory).Provable p → S p)
    (readImp : ∀ p q : V, NativeClosed p → NativeClosed q →
      (S (qqOr (neg ℒₒᵣ p) q) ↔ (S p → S q)))
    (readAll : ∀ m, IsSemiformula ℒₒᵣ 1 m → NativeClosed (qqAll m) →
      (S (qqAll m) ↔ ∀ a : V, D m a))
    (close : ∀ m, IsSemiformula ℒₒᵣ 1 m → NativeClosed (qqAll m) → ∀ a,
      (D m a ↔ S (substs1 ℒₒᵣ (numeral a) m)))
    (x p : V) (hp : Code.Sent (Code.allQ x p)) :
    nativeTruthPullback S (Code.allQ x p) ↔
      ∀ a : V, nativeTruthPullback S (Code.replace x (Code.num a) p) := by
  apply nativeTruthPullback_all S _ x p hp
  intro m hm hc
  exact (readAll m hm hc).trans (forall_congr' fun a =>
    (close m hm hc a).trans (nativeTruth_default_iff_successor S sound readImp hm hc a))

#print axioms nativeTruth_default_iff_successor
#print axioms nativeTruthPullback_all_of_assignment
#print axioms nativeTruthPullback_all
#print axioms nativeTruthPullback_reg
#print axioms nativeTruthPullback_eqn
#print axioms encode_closed_term_value
#print axioms encodeFormula_nativeClosed
#print axioms nativeTruthPullback_neg
#print axioms nativeTruthPullback_and
end
end PropSnd.NumeralRule.NamedEncode
