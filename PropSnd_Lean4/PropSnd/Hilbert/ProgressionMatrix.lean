import PropSnd.Hilbert.ProgressionGuard
import PropSnd.Hilbert.ProgressionSequential

namespace PropSnd.Hilbert.Progression
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Witness
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private foldP from PropSnd.Hilbert.ProgressionForward
open private rowListP from PropSnd.Hilbert.ProgressionRows

def openRowP (h k d i : Program) : Program :=
  let n := .window d
  let n₂ := Program.plus n n
  .call foldP (.pair n₂ (Program.table rowListP n₂ (.pair h (.pair k (.pair d (.pair i n))))))

@[simp] theorem openRowP_eval (h k d i : Program) (x : V) :
    (openRowP h k d i).eval x =
      fold (rowList (h.eval x) (k.eval x) (d.eval x) (i.eval x) (H (d.eval x)))
      (H (d.eval x) + H (d.eval x)) := by
  simp [openRowP, fold, rowList, Program.table, Program.loop, Program.tab]

def matrixP : Program :=
  let h := Program.fst Program.par
  let k := Program.fst (.snd Program.par)
  let d := Program.fst (.snd (.snd Program.par))
  let s := Program.snd (.snd (.snd Program.par))
  let branch := Program.conj (openRowP h k d Program.k) (.entry s Program.k)
  .recN (.neg (.eqn .zero .zero)) (.condEq Program.k .zero branch (.disj Program.acc branch))

noncomputable def matrix (h k d s n : V) : V := matrixP.eval ⟪n,⟪h,⟪k,⟪d,s⟫⟫⟫⟫

@[simp] theorem matrix_zero (h k d s : V) : matrix h k d s 0 = Code.neg zeroEq := by
  simp [matrix, matrixP, zeroEq]

theorem matrix_succ (h k d s n : V) :
    matrix h k d s (n+1) =
    let branch := Code.and (fold (rowList h k d n (H d)) (H d+H d)) (nth s n)
    if n=0 then branch else Code.or (matrix h k d s n) branch := by
  unfold matrix matrixP
  rw [Program.eval_rec_succ]
  simp [Program.k, Program.par, Program.acc]

theorem matrix_inst_succ {s : V} (hs : SentSeq s) (h k d n t : V) :
    replace 0 t (matrix h k d s (n+1)) =
    let branch := Code.and (rowCode h k d n (H d) t) (nth s n)
    if n=0 then branch else Code.or (replace 0 t (matrix h k d s n)) branch := by
  rw [matrix_succ]
  split <;> simp [rowCode, sentEntry hs n 0 t]

theorem row_closed (h k d i n : V) {t : V} (ht : ClosedTerm t) :
    Sent (rowCode h k d i n t) := by
  unfold rowCode
  rw [← fold_replace _ _ _ (by simp)]
  apply fold_sent (instList_sent (rowList_rows h k d i n) ht)
  simp

theorem matrix_closed {s t : V} (hs : SentSeq s) (ht : ClosedTerm t) (h k d n : V) :
    Sent (replace 0 t (matrix h k d s n)) := by
  induction n using paInd
  · unfold matrix; arith_def
  case z => simpa [zeroEq] using sentNeg _ (sentZeroEq (V := V))
  case step n ih =>
    rw [matrix_inst_succ hs]
    split
    · exact sentAnd _ _ (row_closed _ _ _ _ _ ht) (sentEntry hs n)
    · exact sentOr _ _ ih (sentAnd _ _ (row_closed _ _ _ _ _ ht) (sentEntry hs n))

theorem fold_replace_fixed (s v r n : V)
    (h : ∀ i < len s, replace v r (nth s i) = nth s i) :
    n ≤ len s → replace v r (fold s n) = fold s n := by
  induction n using paInd
  · arith_def
  case z => simp [top, zeroEq]
  case step n ih =>
    intro hn
    have hi : n < len s := succ_le_iff_lt.mp hn
    rw [fold_succ]
    split <;> simp [h n hi, ih hi.le]

theorem openRow_only (h k d i n : V) :
    Only 0 (fold (rowList h k d i n) (n+n)) := by
  intro v r hv
  apply fold_replace_fixed
  · intro j hj
    obtain ⟨p,q,a,b,hp,hq,ha,hb,he⟩ := rowList_rows h k d i n j hj
    simp [he, hp v r hv, hq v r hv, ha v r hv, hb v r hv]
  · simp

theorem matrix_only {s : V} (hs : SentSeq s) (h k d n : V) :
    Only 0 (matrix h k d s n) := by
  intro v r hv
  induction n using paInd
  · unfold matrix; arith_def
  case z => simp [zeroEq]
  case step n ih =>
    rw [matrix_succ]
    split <;> simp [ih, openRow_only h k d n (H d) v r hv, sentEntry hs n v r]

/-- The first parameter is a coded triple h,k,d; the second is a sentence list. -/
def outerP : Program :=
  let h := Program.fst (.fst .arg)
  let k := Program.fst (.snd (.fst .arg))
  let d := Program.snd (.snd (.fst .arg))
  let s := Program.snd .arg
  let len := Program.length s
  .condEq len .zero (.neg (.eqn .zero .zero))
    (.exQ .zero (.conj (progressGuardP h k len)
      (.call matrixP (.pair len (.pair h (.pair k (.pair d s)))))))

theorem outer_eval (h k d s : V) :
    outerP.eval ⟪⟪h,⟪k,d⟫⟫,s⟫ =
      if len s = 0 then Code.neg zeroEq else
        exQ 0 (Code.and (progressGuard h k (len s)) (matrix h k d s (len s))) := by
  simp [outerP, Program.exQ, matrix, zeroEq, exQ]

theorem outer_sent {s : V} (hs : SentSeq s) (h k d : V) :
    Sent (outerP.eval ⟪⟪h,⟪k,d⟫⟫,s⟫) := by
  rw [outer_eval]
  split
  · exact sentNeg _ sentZeroEq
  · apply sent_ex
    intro v r hv
    simp [progressGuard_onlyZero h k (len s) v r hv, matrix_only hs h k d (len s) v r hv]

end PropSnd.Hilbert.Progression
