import PropSnd.Hilbert.IteratedSelectorRows
import PropSnd.Hilbert.MatrixFold
import PropSnd.Hilbert.ProgressionWrong

namespace PropSnd.Hilbert.IteratedSelector
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert.Progression PropSnd.Witness.ContextIteration
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private guardedTrans from PropSnd.Hilbert.ProgressionWrong

noncomputable def anchors (C u d : V) : V :=
  Code.and (markerAt C u d d) (Code.neg (markerAt C u d (d+factorial d)))

private theorem input_closed (C u d j : V) (hC : OnlyVariable 0 C) (hu : ClosedTerm u)
    {t : V} (ht : ClosedTerm t) : Sent (inputAt C u d j t) :=
  Standard.sent_eqn (closed_iter _ _ _ hC ht _) (closed_iter _ _ _ hC hu _)

private theorem marker_closed (C u d j : V) (hC : OnlyVariable 0 C) (hu : ClosedTerm u) :
    Sent (markerAt C u d j) :=
  Standard.sent_eqn (closed_iter _ _ _ hC hu _) (closed_iter _ _ _ hC hu _)

theorem anchors_closed (C u d : V) (hC : OnlyVariable 0 C) (hu : ClosedTerm u) :
    Sent (anchors C u d) :=
  sentAnd _ _ (marker_closed _ _ _ _ hC hu) (sentNeg _ (marker_closed _ _ _ _ hC hu))

theorem anchors_true {T : V → Prop} (cl : AtomBool T) (C u d : V)
    (hC : OnlyVariable 0 C) (hu : ClosedTerm u)
    (ends : value (iter 0 C d u) ≠ value (iter 0 C (d+factorial d) u)) :
    T (anchors C u d) := by
  have hq := closed_iter _ _ _ hC hu (d+factorial d)
  have hd := closed_iter _ _ _ hC hu d
  unfold anchors markerAt
  rw [cl.and _ _ (Standard.sent_eqn hd hd) (sentNeg _ (Standard.sent_eqn hq hd)),
    cl.atom _ _ hd hd, cl.neg _ (Standard.sent_eqn hq hd), cl.atom _ _ hq hd]
  exact ⟨rfl, Ne.symm ends⟩

theorem row_forward (C u d i n j : V) (hC : OnlyVariable 0 C) (hu : ClosedTerm u) {t : V} (ht : ClosedTerm t) (hj : j < n) :
    HPr (0 : V) (imp (rowCode C u d i n t) (imp (inputAt C u d j t) (markerAt C u d (j+i)))) := by
  unfold rowCode
  rw [← fold_replace _ _ _ (by simp)]
  have hn : j < n+n := hj.trans_le le_self_add
  have pr := fold_projection (Γ := (0 : V)) (instList_sent (rowList_rows C u d i n hC hu) ht)
    (n+n) (by simp) j hn
  rw [row_inst_nth _ _ _ _ _ _ _ hn hC hu, if_pos hj] at pr
  exact pr

theorem row_backward (C u d i n j : V) (hC : OnlyVariable 0 C) (hu : ClosedTerm u) {t : V} (ht : ClosedTerm t) (hj : j < n) :
    HPr (0 : V) (imp (rowCode C u d i n t) (imp (markerAt C u d (j+i)) (inputAt C u d j t))) := by
  unfold rowCode
  rw [← fold_replace _ _ _ (by simp)]
  have hn : n+j < n+n := add_lt_add_left hj _
  have pr := fold_projection (Γ := (0 : V)) (instList_sent (rowList_rows C u d i n hC hu) ht)
    (n+n) (by simp) (n+j) hn
  rw [row_inst_nth _ _ _ _ _ _ _ hn hC hu, if_neg (not_lt.mpr le_self_add)] at pr
  simpa [add_tsub_cancel_left] using pr

theorem wrongRowProof (C u d a i t out : V) (hC : OnlyVariable 0 C) (hu : ClosedTerm u)
    (ha : a < d) (hi : i < d) (hne : a ≠ i) (ht : ClosedTerm t) (su : Sent out) :
    HPr (0 : V) (imp (Code.and (Code.and (anchors C u d) (rowCode C u d a (H d) t))
      (rowCode C u d i (H d) t)) out) := by
  let Z (j : V) := markerAt C u d j
  haveI : Language.DefinableFunction₁ ℒₒᵣ Z := by
    unfold Z markerAt eqn
    arith_def
  have sz : ∀ j : V, Sent (Z j) := fun j => marker_closed C u d j hC hu
  let B := rowCode C u d a (H d) t
  let B' := rowCode C u d i (H d) t
  have sb : Sent B := row_closed _ _ _ _ _ hC hu ht
  have sc : Sent B' := row_closed _ _ _ _ _ hC hu ht
  let E := anchors C u d
  have se : Sent E := anchors_closed C u d hC hu
  let g := Code.and E B
  let ctx := Code.and g B'
  have sg : Sent g := sentAnd _ _ se sb
  have sx : Sent ctx := sentAnd _ _ sg sc
  have hXg : HPr (0 : V) (imp ctx g) := HRules.projLeft _ _ sg sc
  have hXB : HPr (0 : V) (imp ctx B) := HRules.trans _ _ _ hXg (HRules.projRight _ _ se sb) sx sg sb
  have hXC : HPr (0 : V) (imp ctx B') := HRules.projRight _ _ sg sc
  have hXE : HPr (0 : V) (imp ctx E) := HRules.trans _ _ _ hXg (HRules.projLeft _ _ se sb) sx sg se
  have hbase : HPr (0 : V) (imp ctx (Z d)) :=
    HRules.trans _ _ _ hXE (HRules.projLeft _ _ (sz d) (sentNeg _ (sz _))) sx se (sz d)
  have edge (j : V) (hj : j < H d) :
      HPr (0 : V) (imp ctx (imp (Z (j+a)) (Z (j+i)))) ∧
      HPr (0 : V) (imp ctx (imp (Z (j+i)) (Z (j+a)))) := by
    let X := inputAt C u d j t
    have sv : Sent X := input_closed _ _ _ _ hC hu ht
    have aBack := HRules.trans _ _ _ hXB (row_backward _ _ _ _ _ _ hC hu ht hj)
      sx sb (sentImp _ _ (sz (j+a)) sv)
    have iBack := HRules.trans _ _ _ hXC (row_backward _ _ _ _ _ _ hC hu ht hj)
      sx sc (sentImp _ _ (sz (j+i)) sv)
    have aFwd := HRules.trans _ _ _ hXB (row_forward _ _ _ _ _ _ hC hu ht hj)
      sx sb (sentImp _ _ sv (sz (j+a)))
    have iFwd := HRules.trans _ _ _ hXC (row_forward _ _ _ _ _ _ hC hu ht hj)
      sx sc (sentImp _ _ sv (sz (j+i)))
    exact ⟨guardedTrans sx (sz _) sv (sz _) aBack iFwd,
      guardedTrans sx (sz _) sv (sz _) iBack aFwd⟩
  have hEnd := TableShift.factorial_guarded_hpr Z ctx sx sz ha hi hne hbase
    (fun j hj => (edge j hj).1) (fun j hj => (edge j hj).2)
  have sn := sentNeg _ (sz (d+factorial d))
  have hNeg : HPr (0 : V) (imp g (Code.neg (Z (d+factorial d)))) :=
    HRules.trans _ _ _ (HRules.projLeft _ _ se sb) (HRules.projRight _ _ (sz d) sn) sg se sn
  exact HRules.impossible _ _ _ _ hEnd hNeg sg sc (sz _) su

end PropSnd.Hilbert.IteratedSelector
