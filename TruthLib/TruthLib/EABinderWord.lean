import TruthLib.EAWordIntervals

/-! Exact raw word constructor equation at a binder, obtained from the
scope-correct substitution of every row of its body. -/
namespace TruthLib.EAWordScan
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EATypedPrefix TruthLib.EAStrings

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def lowRow (s i : V) : V := endpoint s i-1

noncomputable def replacementWord (s i width : V) (token r : V → V)
    (ht : LocallyDelta0Function₁ token) (hr : LocallyDelta0Function₁ r) : V :=
  scanPrefix width (shiftedPiece (lowRow s i) (selected s i token r))
    (shiftedPiece_local _ (selected_local s i ht hr)) (i-lowRow s i+1)

/-- The original binder token, followed literally by the substituted body
with the binder name suppressed. No semantic or output-parsing law is assumed. -/
theorem replacementWord_binder {s i width : V} (hi : 0 < i) (ha : arity s i = 1)
    (htag : tag s i = 9 ∨ tag s i = 10) {token r : V → V}
    (ht : LocallyDelta0Function₁ token) (hr : LocallyDelta0Function₁ r)
    (hword : 0 < token i ∧ token i ≤ Exp.exp width) :
    replacementWord s i width token r ht hr =
      append (token i) (replacementWord s (left s i) width token
        (suppress (name s i) r) ht (suppress_local _ hr)) := by
  have he : endpoint s i = endpoint s (left s i) :=
    EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 ha hi
  have hlow : lowRow s i = lowRow s (left s i) := by simp [lowRow,he]
  have hlo : lowRow s i ≤ left s i := by
    unfold lowRow
    rw [he]
    by_cases h0 : endpoint s (left s i) = 0
    · simp [h0]
    · have hx : (endpoint s (left s i)-1)+1 ≤ left s i+1 := by
        rw [sub_add_self_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h0))]
        exact endpoint_le _ _
      exact le_of_add_le_add_right hx
  have hli : left s i + 1 = i := sub_add_self_of_le (pos_iff_one_le.mp hi)
  have hh : i-lowRow s i = left s i-lowRow s i+1 := by
    calc
      i-lowRow s i = (left s i+1)-lowRow s i := by rw [hli]
      _ = 1+(left s i-lowRow s i) := by rw [add_comm (left s i) 1,add_tsub_assoc_of_le hlo]
      _ = left s i-lowRow s i+1 := add_comm _ _
  have hJ : (i-lowRow s i)+lowRow s i = i := sub_add_self_of_le (hlo.trans (left_lt hi).le)
  have htag1 : tag s i ≠ 1 := by rcases htag with h | h <;> simp [h]
  unfold replacementWord
  rw [prefix_succ]
  simp only [shiftedPiece,hJ,selected_nonvariable htag1]
  rw [show norm (token i) (Exp.exp width) = token i from ite_eq_left hword]
  congr 1
  let f := selected s (left s i) token (suppress (name s i) r)
  have hf := selected_local s (left s i) ht (suppress_local (name s i) hr)
  calc
    _ = scanPrefix width (shiftedPiece (lowRow s i) f) (shiftedPiece_local _ hf)
        (i-lowRow s i) := by
      apply prefix_congr
      intro j _
      exact selected_binder_body hi ha htag _ _
    _ = _ := by
      rw [hh]
      exact congrArg (fun o : V => scanPrefix width (shiftedPiece o f)
        (shiftedPiece_local o hf) (left s i-o+1)) hlow

end TruthLib.EAWordScan
