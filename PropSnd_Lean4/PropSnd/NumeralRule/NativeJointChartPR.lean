import PropSnd.NumeralRule.NativeOpenRankMonoPR
import PropSnd.NumeralRule.NativeFixedNormalizeInstance
import PropSnd.NumeralRule.NativeJointExClosePR
import PropSnd.NumeralRule.NamedEncodeNumerals

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeFixedNormalize NativeOpenRankMono
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

namespace JointChart

def tl : ℕ → Program
 | 0 => .arg
 | n+1 => .snd (tl n)
def atP (n : ℕ) : Program := .fst (tl n)
def sndP : Program := .snd (.minus .arg .one)
def lP : Program := .fst sndP
def rP : Program := .snd sndP
def antP : Program := .call nativeNegProgram lP
def kP : Program := .call NamedEncode.encodeTermProgram (.num .arg)
def vP (j : ℕ) : Program := .plus (.pair .one (.constant j)) .one

theorem kP_exact (K : V) : kP.eval K = (SNum K).val := NamedEncode.encode_numeral K
theorem vP_exact (j : ℕ) (x : V) : (vP j).eval x = (&'(j : V) : T V).val := by
  simp [vP,qqFvar]
theorem lP_and {n : ℕ} (a b : F V n) : lP.eval (a ⋏ b).val = a.val := by
  change lP.eval (a.val ^⋏ b.val) = _
  simp [lP,sndP,qqAnd]
theorem rP_and {n : ℕ} (a b : F V n) : rP.eval (a ⋏ b).val = b.val := by
  change rP.eval (a.val ^⋏ b.val) = _
  simp [rP,sndP,qqAnd]
theorem lP_or {n : ℕ} (a b : F V n) : lP.eval (a ⋎ b).val = a.val := by
  change lP.eval (a.val ^⋎ b.val) = _
  simp [lP,sndP,qqOr]
theorem rP_or {n : ℕ} (a b : F V n) : rP.eval (a ⋎ b).val = b.val := by
  change rP.eval (a.val ^⋎ b.val) = _
  simp [rP,sndP,qqOr]
theorem rP_imp {n : ℕ} (a b : F V n) : rP.eval (a ➝ b).val = b.val := by
  change rP.eval (neg ℒₒᵣ a.val ^⋎ b.val) = _
  simp [rP,sndP,qqOr]
theorem antP_imp {n : ℕ} (a b : F V n) : antP.eval (a ➝ b).val = a.val := by
  have e : nativeNegProgram.eval (neg ℒₒᵣ a.val) = a.val := by
    change nativeNegCode _ = _
    rw [nativeNegCode_exact a.isSemiformula.neg.isUFormula,a.isSemiformula.isUFormula.neg_neg]
  change antP.eval (neg ℒₒᵣ a.val ^⋎ b.val) = _
  simp [antP,lP,sndP,qqOr,e]
theorem sndP_ex {n : ℕ} (a : F V (n+1)) : sndP.eval (∃' a : F V n).val = a.val := by
  change sndP.eval (^∃ a.val) = _
  simp [sndP,qqEx]
theorem sndP_all {n : ℕ} (a : F V (n+1)) : sndP.eval (∀' a : F V n).val = a.val := by
  change sndP.eval (^∀ a.val) = _
  simp [sndP,qqAll]
theorem instP_exact (a : F V 1) (t : T V) :
    substs1P.eval ⟪t.val,a.val⟫ = (a.subst ![t]).val :=
  substs1P_exact t.isSemiterm a.isSemiformula_one
theorem openP_exact (a : F V 1) : freeP.eval a.val = a.free.val :=
  freeP_exact a.isSemiformula_one
theorem shTerm (t : T V) : shiftTermP.eval t.val = t.shift.val :=
  shiftTermOut_exact _ t.isSemiterm.isUTerm
theorem shForm {n : ℕ} (a : F V n) : shiftFormulaP.eval a.val = a.shift.val :=
  shiftFormulaOut_exact _ a.isSemiformula.isUFormula
theorem negP {n : ℕ} (a : F V n) : nativeNegProgram.eval a.val = neg ℒₒᵣ a.val :=
  nativeNegCode_exact a.isSemiformula.isUFormula

/-- Exact extended eigencontext.  No assumption of fresh *codes*, or of
a strictly increasing set cardinality, is made. -/
def underP : Program := .ins (.call nativeNegProgram (.call freeP (.snd .arg)))
  (.call shiftSetP (.fst .arg))
def under (S : V) (a : F V 1) : V := insert (neg ℒₒᵣ a.free.val) (setShift ℒₒᵣ S)
theorem underP_exact {S : V} (hS : IsFormulaSet ℒₒᵣ S) (a : F V 1) :
    underP.eval ⟪S,a.val⟫ = under S a := by
  simp only [underP,Program.eval_ins,Program.eval_call,Program.eval_snd,Program.eval_fst,
    Program.eval_arg,pi₁_pair,pi₂_pair,openP_exact,negP,shiftSetP_exact _ hS,under]
theorem under_legal {S : V} (hS : IsFormulaSet ℒₒᵣ S) (a : F V 1) :
    IsFormulaSet ℒₒᵣ (under S a) := by simp [under,hS]
theorem under_here {S : V} (a : F V 1) : neg ℒₒᵣ a.free.val ∈ under S a := by simp [under]
theorem under_lift {S : V} (a : F V 1) (f : F V 0) (h : f.val ∈ S) :
    f.shift.val ∈ under S a := by
  have hs : shift ℒₒᵣ f.val ∈ setShift ℒₒᵣ S :=
    (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨_,h,rfl⟩
  simp [under,hs]
theorem under_neg {S : V} (a : F V 1) (f : F V 0) (h : neg ℒₒᵣ f.val ∈ S) :
    neg ℒₒᵣ f.shift.val ∈ under S a := by
  have hx := under_lift (S:=S) a (∼f) h
  simpa only [Bootstrapping.Semiformula.shift_neg] using hx

end JointChart

end
end PropSnd.NumeralRule.NativeJointTerminal

