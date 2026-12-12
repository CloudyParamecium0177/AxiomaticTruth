import PropSnd.Hilbert.IteratedSelectorWrong
import PropSnd.Witness.ContextSelector

namespace PropSnd.Hilbert.IteratedSelector
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert.Progression
open PropSnd.Witness PropSnd.Witness.ContextIteration PropSnd.Witness.ContextSelector
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private foldP from PropSnd.Hilbert.ProgressionForward
open private rowListP from PropSnd.Hilbert.IteratedSelectorRows
open private collect inject from PropSnd.Hilbert.MatrixFold

def openRowP (C u d i : Program) : Program :=
  let n := Program.window d
  let n₂ := Program.plus n n
  .call foldP (.pair n₂ (Program.table rowListP n₂ (.pair C (.pair u (.pair d (.pair i n))))))

@[simp] theorem openRowP_eval (C u d i : Program) (x : V) :
    (openRowP C u d i).eval x =
      fold (rowList (C.eval x) (u.eval x) (d.eval x) (i.eval x) (H (d.eval x)))
      (H (d.eval x) + H (d.eval x)) := by
  simp [openRowP, fold, rowList, Program.table, Program.loop, Program.tab]

private def rowProg (inst : Bool) : Program :=
  let i := Program.fst .arg
  let C := Program.fst (.snd .arg)
  let u := Program.fst (.snd (.snd .arg))
  let d := Program.fst (.snd (.snd (.snd .arg)))
  let t := Program.fst (.snd (.snd (.snd (.snd .arg))))
  let s := Program.snd (.snd (.snd (.snd (.snd .arg))))
  let r := openRowP C u d i
  .conj (if inst then .replace .zero t r else r) (.entry s i)

private noncomputable def prm (C u d t s : V) : V := ⟪C,⟪u,⟪d,⟪t,s⟫⟫⟫⟫

@[simp] private theorem row_inst (C u d t s i : V) :
    MatrixFold.row (rowProg true) (prm C u d t s) i =
      Code.and (rowCode C u d i (H d) t) (nth s i) := by
  simp [MatrixFold.row, rowProg, prm, rowCode]

@[simp] private theorem row_open (C u d t s i : V) :
    MatrixFold.row (rowProg false) (prm C u d t s) i =
      Code.and (fold (rowList C u d i (H d)) (H d+H d)) (nth s i) := by
  simp [MatrixFold.row, rowProg, prm]

attribute [irreducible] rowProg

private theorem matrix_subst (C u d t s : V) (hs : SentSeq s) :
    replace 0 t (MatrixFold.matrix (rowProg false) (prm C u d 0 s) (len s)) =
      MatrixFold.matrix (rowProg true) (prm C u d t s) (len s) := by
  refine MatrixFold.matrix_replace (rowProg false) (rowProg true) (prm C u d 0 s)
    (prm C u d t s) 0 t (len s) ?_ (len s) le_rfl
  intro j _
  simp [rowCode, sentEntry hs j 0 t]

private theorem matrix_only (C u d s : V) (hC : OnlyVariable 0 C) (hu : ClosedTerm u)
    (hs : SentSeq s) : Only 0 (MatrixFold.matrix (rowProg false) (prm C u d 0 s) (len s)) := by
  intro v r hv
  refine MatrixFold.matrix_replace (rowProg false) (rowProg false) (prm C u d 0 s)
    (prm C u d 0 s) v r (len s) ?_ (len s) le_rfl
  intro i _
  simp only [row_open, sub_and, sentEntry hs i v r]
  have f : replace v r (fold (rowList C u d i (H d)) (H d+H d)) =
      fold (rowList C u d i (H d)) (H d+H d) := by
    apply fold_replace_fixed
    · intro j hj
      obtain ⟨p,q,a,b,hp,hq,ha,hb,he⟩ := rowList_rows C u d i (H d) hC hu j hj
      simp [he, hp v r hv, hq v r hv, ha v r hv, hb v r hv]
    · simp
  rw [f]

private theorem matrix_truth {T : V → Prop} (cl : AtomBool T) (ps : SndH T) {C u d s t a : V}
    (hC : OnlyVariable 0 C) (hu : ClosedTerm u) (hs : SentSeq s) (ht : ClosedTerm t)
    (ends : value (iter 0 C d u) ≠ value (iter 0 C (d+factorial d) u))
    (ha : a < len s) (sb : len s ≤ d) (good : GoodAt T (value (iter 0 C a u)))
    (hv : value t = value (iter 0 C a u)) :
    T (MatrixFold.matrix (rowProg true) (prm C u d t s) (len s)) ↔ T (nth s a) := by
  let E := anchors C u d
  let B := rowCode C u d a (H d) t
  let ctx := Code.and E B
  let R := rowProg true
  let p := prm C u d t s
  have se := anchors_closed C u d hC hu
  have sb' : Sent B := row_closed _ _ _ _ _ hC hu ht
  have sc : Sent ctx := sentAnd _ _ se sb'
  have tb : T B := diagonal_true ps hC hu good ht hv
  have tc : T ctx := (cl.and _ _ se sb').mpr ⟨anchors_true cl C u d hC hu ends, tb⟩
  have sr (i : V) : Sent (MatrixFold.row R p i) := by
    rw [show R = rowProg true from rfl, show p = prm C u d t s from rfl, row_inst]
    exact sentAnd _ _ (row_closed _ _ _ _ _ hC hu ht) (sentEntry hs i)
  have sm := MatrixFold.matrixSent R p (len s) (fun i _ => sr i) (len s) le_rfl
  have sa := sentEntry hs a
  constructor
  · intro h
    have pr := collect (Γ := (0 : V)) R p (len s) ctx (nth s a) sc sa (fun i _ => sr i)
      (fun i hi => by
        rw [show R = rowProg true from rfl, show p = prm C u d t s from rfl, row_inst]
        by_cases he : a=i
        · subst i
          exact HRules.rowGood _ _ _ sc sb' sa
        · have ss := row_closed C u d i (H d) hC hu ht
          exact HRules.rowBad _ _ _ _ (wrongRowProof C u d a i t _ hC hu
            (ha.trans_le sb) (hi.trans_le sb) he ht sa) sc ss (sentEntry hs i) sa)
      (len s) ((zero_le _).trans_lt ha) le_rfl
    exact (cl.impl (sentAnd _ _ sc sm) sa).mp (ps _ (sentImp _ _ (sentAnd _ _ sc sm) sa) pr)
      ((cl.and _ _ sc sm).mpr ⟨tc,h⟩)
  · intro ta
    have pr := inject (Γ := (0 : V)) R p (len s) a (fun i _ => sr i) (sr a) (len s) ha le_rfl
    apply (cl.impl (sr a) sm).mp (ps _ (sentImp _ _ (sr a) sm) pr)
    rw [show R = rowProg true from rfl, show p = prm C u d t s from rfl, row_inst]
    exact (cl.and _ _ sb' sa).mpr ⟨tb,ta⟩

end PropSnd.Hilbert.IteratedSelector
