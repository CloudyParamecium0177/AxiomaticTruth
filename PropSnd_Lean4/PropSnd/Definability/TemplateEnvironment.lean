import PropSnd.Definability.CanonicalTermValue

/-! The finite list of values in an external certificate is packed into the
same internal bound-variable environment used by term evaluation. -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- Variables introduced by inner quantifiers come first, as in qVec. -/
noncomputable def codeEnv : List M → M
  | [] => 0
  | a :: e => a ∷ codeEnv e

@[simp] theorem codeEnv_nil : codeEnv ([] : List M) = 0 := rfl
@[simp] theorem codeEnv_cons (a : M) (e : List M) :
    codeEnv (a :: e) = a ∷ codeEnv e := rfl

@[simp] theorem codeEnv_length (e : List M) :
    len (codeEnv e) = (e.length : M) := by
  induction e with
  | nil => simp
  | cons a e ih => simp [ih, Nat.cast_succ]

/-- Read a standard slot of the encoded external environment. -/
theorem codeEnv_nth (e : List M) (i : Fin e.length) :
    (codeEnv e).[(i.val : M)] = e.get i := by
  induction e with
  | nil => exact Fin.elim0 i
  | cons a e ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa [Nat.cast_succ] using ih i

end PropSnd.Definability
