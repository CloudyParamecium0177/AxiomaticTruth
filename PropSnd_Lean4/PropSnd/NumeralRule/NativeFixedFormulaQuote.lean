import PropSnd.NumeralRule.NativeFixedTermQuote
import PropSnd.NumeralRule.NamedNativeTerminal

namespace PropSnd.NumeralRule.NativeFixedNormalize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability PropSnd.Witness NamedEncode NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1000000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def Slot (z t : V) : Prop := (∃ a, t = Code.num a) ∨ ∃ x < z, t = Code.variableTerm x

private theorem freshCons {z : V} {a : Fin n → V} (h : ∀ i, Slot z (a i)) :
    ∀ i, Slot (z+1) ((Code.variableTerm z :> a) i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact Or.inr ⟨z,lt_add_one z,rfl⟩
  | succ i =>
    rcases h i with h | ⟨x,hx,e⟩
    · exact Or.inl h
    · exact Or.inr ⟨x,hx.trans (lt_add_one z),e⟩

private theorem termFreshCapture {z t : V} (ht : Slot z t) (xs : List V) :
    capTerm 0 (z::xs) (encodeTerm t) = termBShift ℒₒᵣ (capTerm 0 xs (encodeTerm t)) := by
  rcases ht with ⟨a,rfl⟩ | ⟨x,hx,rfl⟩
  · simp [encode_numeral]
  · simpa [capTerm,absTerm_fvar,ne_of_lt hx] using (capTerm_fvar_shift (0:V) x xs)

private theorem childSlots {z : V} {a : Fin n → V} {xs : List V}
    {w : Bootstrapping.SemitermVec V ℒₒᵣ n xs.length}
    (h : ∀ i, Slot z (a i)) (hw : ∀ i, (w i).val = capTerm 0 xs (encodeTerm (a i))) :
    ∀ i, (w.q i).val = capTerm 0 (z::xs) (encodeTerm ((Code.variableTerm z :> a) i)) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [capTerm,Bootstrapping.Semiterm.bvar]
  | succ i =>
    change termBShift ℒₒᵣ (w i).val = capTerm 0 (z::xs) (encodeTerm (a i))
    rw [hw i,termFreshCapture (h i)]

private theorem encode_eqn (t u : V) :
    encodeFormula (Code.eqn t u) = qqEQ (encodeTerm t) (encodeTerm u) := by
  simp [encodeFormula,formulaPair_eqn]

private theorem encode_neq (t u : V) :
    encodeFormula (Code.neg (Code.eqn t u)) = qqNEQ (encodeTerm t) (encodeTerm u) := by
  simp [encodeFormula,formulaPair_neg,encodeComplement,formulaPair_eqn]

private theorem encode_and (p q : V) :
    encodeFormula (Code.and p q) = qqAnd (encodeFormula p) (encodeFormula q) := by
  simp [encodeFormula,formulaPair_and]

private theorem encode_or (p q : V) :
    encodeFormula (Code.or p q) = qqOr (encodeFormula p) (encodeFormula q) := by
  change encodeFormula (Code.neg (Code.and (Code.neg p) (Code.neg q))) = _
  simp [encodeFormula,formulaPair_neg,formulaPair_and,encodeComplement]

private theorem encode_all (z p : V) :
    encodeFormula (Code.allQ z p) = qqAll (abstractFree 0 z (encodeFormula p)) := by
  simp [encodeFormula,formulaPair_allQ]

private theorem encode_ex (z p : V) :
    encodeFormula (Code.exQ z p) = qqEx (abstractFree 0 z (encodeFormula p)) := by
  simp [Code.exQ,encodeFormula,formulaPair_allQ,formulaPair_neg,encodeComplement]

private theorem encode_neg (p : V) :
    encodeFormula (Code.neg p) = neg ℒₒᵣ (encodeFormula p) := by
  rw [←(encode_signed p).2.2]
  simp [encodeFormula,formulaPair_neg]

/-- A local binder must be added before the previous stack, not after
flattening the names to their numerical values. -/
private theorem cap_all (z p : V) (xs : List V) :
    capFormula 0 xs (encodeFormula (Code.allQ z p)) =
      qqAll (capFormula 0 (z::xs) (encodeFormula p)) := by
  rw [encode_all,capFormula_all xs (abstractFree_arity z (encode_signed p).1)]
  rfl

private theorem cap_ex (z p : V) (xs : List V) :
    capFormula 0 xs (encodeFormula (Code.exQ z p)) =
      qqEx (capFormula 0 (z::xs) (encodeFormula p)) := by
  rw [encode_ex,capFormula_ex xs (abstractFree_arity z (encode_signed p).1)]
  rfl

private theorem cap_neg (p : V) (xs : List V) :
    capFormula 0 xs (encodeFormula (Code.neg p)) =
      neg ℒₒᵣ (capFormula 0 xs (encodeFormula p)) := by
  rw [encode_neg,capFormula_neg xs (encode_signed p).1]

private abbrev Fquote (p : Semisentence ℒₒᵣ n) : Bootstrapping.Semiformula V ℒₒᵣ n := ⌜normalFormula p⌝

private theorem termBShift_quote (t : ClosedSemiterm ℒₒᵣ n) :
    (⌜Rew.bShift t⌝ : Bootstrapping.Semiterm V ℒₒᵣ (n+1)) =
      (⌜t⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).bShift := by
  simp [FirstOrder.Semiterm.empty_typed_quote_def,←Rew.emb_bShift_term]

private theorem cap_qt_shift {z : V} {a : Fin n → V} {xs : List V}
    (w : Bootstrapping.SemitermVec V ℒₒᵣ n xs.length)
    (h : ∀ i, Slot z (a i)) (hw : ∀ i, (w i).val = capTerm 0 xs (encodeTerm (a i)))
    (t : ClosedSemiterm ℒₒᵣ n) :
    capTerm 0 (z::xs) (encodeTerm (qt a t)) =
      (Bootstrapping.Semiterm.subst w.q (⌜Rew.bShift (normalTerm t)⌝)).val := by
  let ws : Bootstrapping.SemitermVec V ℒₒᵣ n (xs.length+1) := fun i => (w i).bShift
  have hs : ∀ i, (ws i).val = capTerm 0 (z::xs) (encodeTerm (a i)) := by
    intro i
    change termBShift ℒₒᵣ (w i).val = _
    rw [hw i,termFreshCapture (h i)]
  rw [←encode_qt_capture a (z::xs) ws hs t,termBShift_quote]
  change ((termQuote t).subst ws).val = (((termQuote t).bShift).subst w.q).val

  rw [Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ)]
  rfl


private theorem substNativeAdd (v : Bootstrapping.SemitermVec V ℒₒᵣ n m)
    (t u : Bootstrapping.Semiterm V ℒₒᵣ n) :
    ((t+u).subst v).val = qqAdd (t.subst v).val (u.subst v).val := by
  change ((Bootstrapping.Semiterm.func (L:=ℒₒᵣ) Language.ORing.Func.add ![t,u]).subst v).val = _
  rw [Bootstrapping.Semiterm.substs_func (L:=ℒₒᵣ)]
  rfl

private theorem substNativeOne (v : Bootstrapping.SemitermVec V ℒₒᵣ n m) :
    ((𝕹 (1:V) : Bootstrapping.Semiterm V ℒₒᵣ n).subst v).val = nativeOne := by
  change termSubst ℒₒᵣ v.val (numeral (1:V)) = nativeOne
  have he : numeral (1:V) = nativeOne := by simp [nativeOne_eq]
  rw [he]
  change termSubst ℒₒᵣ v.val (^func 0 (oneIndex:V) 0) = ^func 0 (oneIndex:V) 0
  rw [termSubst_func (L:=ℒₒᵣ) LOR_func_oneIndex
    (by simp : IsUTermVec ℒₒᵣ 0 (0:V)),termSubstVec_nil (L:=ℒₒᵣ)]

private theorem cap_qlt {z : V} {a : Fin n → V} {xs : List V}
    (w : Bootstrapping.SemitermVec V ℒₒᵣ n xs.length)
    (h : ∀ i, Slot z (a i)) (hw : ∀ i, (w i).val = capTerm 0 xs (encodeTerm (a i)))
    (t u : ClosedSemiterm ℒₒᵣ n) :
    capFormula 0 xs (encodeFormula (qlt z (qt a t) (qt a u))) =
      (Bootstrapping.Semiformula.subst w (⌜normalLt (normalTerm t) (normalTerm u)⌝)).val := by
  rw [qlt,cap_ex,encode_eqn,capFormula_eq _ (encodeTerm_arity _ _) (encodeTerm_arity _ _),
    encode_add,encode_succ,capTerm_add _ (by
      simp [qqAdd,nativeOne_eq,IsSemiterm.func] : IsSemiterm ℒₒᵣ 0 (qqAdd (encodeTerm (Code.variableTerm z)) nativeOne))
      (encodeTerm_arity _ _),capTerm_add _ (encodeTerm_arity _ _) (by simp [nativeOne_eq]),
    cap_qt_shift w h hw t,cap_qt_shift w h hw u]
  simp only [encode_variableTerm,capTerm,absTerm_fvar,ite_true,capTerm_bvar]
  have h₁ : capTerm ((0:V)+1) xs (absTerm 0 z nativeOne) = nativeOne := by
    change capTerm 0 (z::xs) nativeOne = nativeOne
    exact capTerm_const 0 _ _ LOR_func_oneIndex
  rw [h₁]

  let A : Bootstrapping.Semiterm V ℒₒᵣ (n+1) := ⌜Rew.bShift (normalTerm t)⌝
  let B : Bootstrapping.Semiterm V ℒₒᵣ (n+1) := ⌜Rew.bShift (normalTerm u)⌝
  let Z : Bootstrapping.Semiterm V ℒₒᵣ (n+1) := Bootstrapping.Semiterm.bvar 0
  have he : (⌜normalLt (normalTerm t) (normalTerm u)⌝ :
      Bootstrapping.Semiformula V ℒₒᵣ n) =
      (∃' ((Z + 𝕹 (1:V) + A) ≐ B)) := by
    change (⌜∃' “#0 + 1 + !!(Rew.bShift (normalTerm t)) = !!(Rew.bShift (normalTerm u))”⌝ :
      Bootstrapping.Semiformula V ℒₒᵣ n) = _
    simp only [LCWQIsoGödelQuote.ex, FirstOrder.Sentence.typed_quote_eq,
      FirstOrder.Semiterm.empty_typed_quote_add, FirstOrder.Semiterm.empty_typed_quote_numeral_eq_numeral,
      FirstOrder.Semiterm.empty_typed_quote_bvar, Nat.cast_one,A,B,Z]
  rw [he,Bootstrapping.Semiformula.substs_ex (L:=ℒₒᵣ),substs_equals]
  change _ = qqEx (qqEQ (((Z + 𝕹 (1:V) + A).subst w.q).val) (B.subst w.q).val)
  rw [substNativeAdd,substNativeAdd,substNativeOne]
  simp [A,B,Z,Bootstrapping.Semiterm.bvar]

/-- Exact equality of codes for a fixed external formula at arbitrary
internal terms. Scratch slots introduced by binder descent and internal
successor-numeral slots are tracked separately. -/
theorem encode_qf_captured (b : ℕ) :
    ∀ {n : ℕ} (p : Semisentence ℒₒᵣ n) (a : Fin n → V) (xs : List V)
    (w : Bootstrapping.SemitermVec V ℒₒᵣ n xs.length),
    (∀ i, Slot (bname b n) (a i)) →
    (∀ i, (w i).val = capTerm 0 xs (encodeTerm (a i))) →
    capFormula 0 xs (encodeFormula (qf b a p)) = ((Fquote p).subst w).val
  | _, .verum, a, xs, w, _, hw => by
    rw [qf,encode_eqn,capFormula_eq _ (encodeTerm_arity _ _) (encodeTerm_arity _ _)]
    have h0 := encode_qt_capture a xs w hw (.func .zero ![])
    change _ = capTerm 0 xs (encodeTerm 0) at h0
    rw [←h0]
    change _ = (((termQuote (.func .zero ![])) ≐ (termQuote (.func .zero ![]))).subst w).val
    rw [substs_equals]
    rfl
  | _, .falsum, a, xs, w, _, hw => by
    rw [qf,encode_neq,capFormula_neq _ (encodeTerm_arity _ _) (encodeTerm_arity _ _)]
    have h0 := encode_qt_capture a xs w hw (.func .zero ![])
    change _ = capTerm 0 xs (encodeTerm 0) at h0
    rw [←h0]
    change _ = (((termQuote (.func .zero ![])) ≉ (termQuote (.func .zero ![]))).subst w).val
    rw [substs_notEquals]
    rfl
  | _, .rel .eq v, a, xs, w, _, hw => by
    rw [qf,encode_eqn,capFormula_eq _ (encodeTerm_arity _ _) (encodeTerm_arity _ _),
      ←encode_qt_capture a xs w hw (v 0),←encode_qt_capture a xs w hw (v 1)]
    change _ = (((termQuote (v 0)) ≐ (termQuote (v 1))).subst w).val
    rw [substs_equals]
    rfl
  | _, .nrel .eq v, a, xs, w, _, hw => by
    rw [qf,encode_neq,capFormula_neq _ (encodeTerm_arity _ _) (encodeTerm_arity _ _),
      ←encode_qt_capture a xs w hw (v 0),←encode_qt_capture a xs w hw (v 1)]
    change _ = (((termQuote (v 0)) ≉ (termQuote (v 1))).subst w).val
    rw [substs_notEquals]
    rfl
  | _, .rel .lt v, _, _, w, h, hw => cap_qlt w h hw (v 0) (v 1)
  | _, .nrel .lt v, a, xs, w, h, hw => by
    rw [qf,cap_neg,cap_qlt w h hw]
    change _ = (Bootstrapping.Semiformula.subst w
      (⌜∼normalLt (normalTerm (v 0)) (normalTerm (v 1))⌝)).val
    simp
  | _, .and p q, a, xs, w, h, hw => by
    rw [qf,encode_and,capFormula_and _ (encode_signed _).1 (encode_signed _).1,
      encode_qf_captured b p a xs w h hw,encode_qf_captured b q a xs w h hw]
    change _ = ((Fquote p ⋏ Fquote q).subst w).val
    simp
  | _, .or p q, a, xs, w, h, hw => by
    rw [qf,encode_or,capFormula_or _ (encode_signed _).1 (encode_signed _).1,
      encode_qf_captured b p a xs w h hw,encode_qf_captured b q a xs w h hw]
    change _ = ((Fquote p ⋎ Fquote q).subst w).val
    simp
  | n, .all p, a, xs, w, h, hw => by
    rw [qf,cap_all]
    have hf : ∀ i, Slot (bname b (n+1)) ((Code.variableTerm (bname b n) :> a) i) := by
      simpa [bname,Nat.add_assoc,add_assoc] using freshCons h
    rw [encode_qf_captured b p _ (bname b n :: xs) w.q hf (childSlots h hw)]
    have he : (Fquote (.all p) : Bootstrapping.Semiformula V ℒₒᵣ n) = (∀' Fquote p) := by
      change (⌜normalFormula (.all p)⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) = _
      rw [normalFormula]
      change (⌜∀' normalFormula p⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) = _
      simp
    rw [he]
    simp
  | n, .ex p, a, xs, w, h, hw => by
    rw [qf,cap_ex]
    have hf : ∀ i, Slot (bname b (n+1)) ((Code.variableTerm (bname b n) :> a) i) := by
      simpa [bname,Nat.add_assoc,add_assoc] using freshCons h
    rw [encode_qf_captured b p _ (bname b n :: xs) w.q hf (childSlots h hw)]
    have he : (Fquote (.ex p) : Bootstrapping.Semiformula V ℒₒᵣ n) = (∃' Fquote p) := by
      change (⌜normalFormula (.ex p)⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) = _
      rw [normalFormula]
      change (⌜∃' normalFormula p⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) = _
      simp
    rw [he]
    simp

theorem encode_qf_successor (b : ℕ) (v : Fin n → V) (p : Semisentence ℒₒᵣ n) :
    encodeFormula (qf b (fun i => Code.num (v i)) p) =
      ((Fquote p).subst (fun i => (⟨successorNumeral (v i),successorNumeral_closed (v i)⟩ : Bootstrapping.Term V ℒₒᵣ))).val := by
  exact encode_qf_captured b p _ [] _ (fun i => Or.inl ⟨v i,rfl⟩)
    (fun i => (encode_numeral (v i)).symm)

end
end PropSnd.NumeralRule.NativeFixedNormalize
