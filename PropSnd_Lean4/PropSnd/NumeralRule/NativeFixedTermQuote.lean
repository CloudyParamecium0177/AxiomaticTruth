import PropSnd.NumeralRule.NativeFixedNormalize
import PropSnd.NumeralRule.NamedTermEncodeArity
import PropSnd.NumeralRule.NativeFixedCapture

namespace PropSnd.NumeralRule.NativeFixedNormalize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Witness NamedEncode
open scoped LO.FirstOrder.Arithmetic
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable abbrev termQuote (t : FirstOrder.Semiterm ℒₒᵣ Empty n) :
    Bootstrapping.Semiterm V ℒₒᵣ n :=
  ⌜(Rew.emb (normalTerm t) : SyntacticSemiterm ℒₒᵣ n)⌝

private theorem symbolZero : (⌜(Language.ORing.Func.zero : (ℒₒᵣ).Func 0)⌝ : V) = (zeroIndex : V) := rfl
private theorem symbolOne : (⌜(Language.ORing.Func.one : (ℒₒᵣ).Func 0)⌝ : V) = (oneIndex : V) := rfl
private theorem symbolAdd : (⌜(Language.ORing.Func.add : (ℒₒᵣ).Func 2)⌝ : V) = (addIndex : V) := rfl

private theorem substConst (w f : V) (hf : (ℒₒᵣ).IsFunc 0 f) :
    termSubst ℒₒᵣ w (^func 0 f 0) = ^func 0 f 0 := by
  rw [termSubst_func (L:=ℒₒᵣ) hf (by simp : IsUTermVec ℒₒᵣ 0 (0:V)), termSubstVec_nil (L:=ℒₒᵣ)]

theorem encode_qt (a : Fin n → V) (w : Bootstrapping.SemitermVec V ℒₒᵣ n m)
    (hw : ∀ i : Fin n, (w i).val = encodeTerm (a i)) :
    ∀ t : FirstOrder.Semiterm ℒₒᵣ Empty n,
      (Bootstrapping.Semiterm.subst w (termQuote t)).val = encodeTerm (qt a t)
  | #i => by simpa [termQuote,normalTerm,qt] using hw i
  | &x => x.elim
  | .func .zero _ => by
    change (Bootstrapping.Semiterm.subst w
      (Bootstrapping.Semiterm.func .zero ![])).val = encodeTerm 0
    rw [Bootstrapping.Semiterm.substs_func (L:=ℒₒᵣ),encode_zero]
    simp [Bootstrapping.Semiterm.func,nativeZero,symbolZero]
  | .func .one _ => by
    change (Bootstrapping.Semiterm.subst w (Bootstrapping.Semiterm.func .add
      ![Bootstrapping.Semiterm.func .zero ![],Bootstrapping.Semiterm.func .one ![]])).val =
      encodeTerm (Code.succ 0)
    rw [Bootstrapping.Semiterm.substs_func (L:=ℒₒᵣ),encode_succ,encode_zero]
    simp [Bootstrapping.Semiterm.func,nativeZero,nativeOne,symbolZero,symbolOne,symbolAdd,
      qqAdd,Matrix.vecHead,Matrix.vecTail]
  | .func .add v => by
    simp only [normalTerm,termQuote,qt,Rew.func,FirstOrder.Semiterm.typed_quote_func,
      Bootstrapping.Semiterm.substs_func,encode_add]
    change qqAdd ((termQuote (v 0)).subst w).val ((termQuote (v 1)).subst w).val =
      qqAdd (encodeTerm (qt a (v 0))) (encodeTerm (qt a (v 1)))
    rw [encode_qt a w hw (v 0),encode_qt a w hw (v 1)]
  | .func .mul v => by
    simp only [normalTerm,termQuote,qt,Rew.func,FirstOrder.Semiterm.typed_quote_func,
      Bootstrapping.Semiterm.substs_func,encode_mul]
    change qqMul ((termQuote (v 0)).subst w).val ((termQuote (v 1)).subst w).val =
      qqMul (encodeTerm (qt a (v 0))) (encodeTerm (qt a (v 1)))
    rw [encode_qt a w hw (v 0),encode_qt a w hw (v 1)]

theorem encode_qt_capture (a : Fin n → V) (xs : List V)
    (w : Bootstrapping.SemitermVec V ℒₒᵣ n xs.length)
    (hw : ∀ i : Fin n, (w i).val = capTerm 0 xs (encodeTerm (a i))) :
    ∀ t : FirstOrder.Semiterm ℒₒᵣ Empty n,
      (Bootstrapping.Semiterm.subst w (termQuote t)).val = capTerm 0 xs (encodeTerm (qt a t))
  | #i => by simpa [termQuote,normalTerm,qt] using hw i
  | &x => x.elim
  | .func .zero _ => by
    change (Bootstrapping.Semiterm.subst w (Bootstrapping.Semiterm.func .zero ![])).val =
      capTerm 0 xs (encodeTerm 0)
    rw [Bootstrapping.Semiterm.substs_func (L:=ℒₒᵣ),encode_zero]
    simp [Bootstrapping.Semiterm.func,nativeZero,symbolZero,capTerm_const]
  | .func .one _ => by
    change (Bootstrapping.Semiterm.subst w (Bootstrapping.Semiterm.func .add
      ![Bootstrapping.Semiterm.func .zero ![],Bootstrapping.Semiterm.func .one ![]])).val =
      capTerm 0 xs (encodeTerm (Code.succ 0))
    rw [Bootstrapping.Semiterm.substs_func (L:=ℒₒᵣ),encode_succ,encode_zero,capTerm_add xs
      (by simp [nativeZero_eq]) (by simp [nativeOne_eq])]
    simp [Bootstrapping.Semiterm.func,nativeZero,nativeOne,symbolZero,symbolOne,symbolAdd,
      capTerm_const,qqAdd,Matrix.vecHead,Matrix.vecTail]
  | .func .add v => by
    simp only [normalTerm,termQuote,qt,Rew.func,FirstOrder.Semiterm.typed_quote_func,
      Bootstrapping.Semiterm.substs_func,encode_add]
    rw [capTerm_add xs (encodeTerm_arity _ _) (encodeTerm_arity _ _)]
    change qqAdd ((termQuote (v 0)).subst w).val ((termQuote (v 1)).subst w).val = _
    rw [encode_qt_capture a xs w hw (v 0),encode_qt_capture a xs w hw (v 1)]
  | .func .mul v => by
    simp only [normalTerm,termQuote,qt,Rew.func,FirstOrder.Semiterm.typed_quote_func,
      Bootstrapping.Semiterm.substs_func,encode_mul]
    rw [capTerm_mul xs (encodeTerm_arity _ _) (encodeTerm_arity _ _)]
    change qqMul ((termQuote (v 0)).subst w).val ((termQuote (v 1)).subst w).val = _
    rw [encode_qt_capture a xs w hw (v 0),encode_qt_capture a xs w hw (v 1)]

end PropSnd.NumeralRule.NativeFixedNormalize
