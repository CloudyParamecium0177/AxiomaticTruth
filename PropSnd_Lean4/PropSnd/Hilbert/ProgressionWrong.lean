import PropSnd.Hilbert.ProgressionMain
import PropSnd.Hilbert.TableShift

namespace PropSnd.Hilbert.Progression
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem guardedMP {g p q : V} (sg : Sent g) (sp : Sent p) (sq : Sent q)
    (hp : HPr (0 : V) (imp g p)) (hpq : HPr (0 : V) (imp g (imp p q))) :
    HPr (0 : V) (imp g q) := by
  have hqp : HPr (0 : V) (imp g (imp q p)) :=
    HRules.trans _ _ _ hp (Derived.exportation (HRules.projLeft _ _ sp sq) sp sq sp)
      sg sp (sentImp _ _ sq sp)
  exact HRules.edgeFwd _ _ _ hp
    (Derived.pair hpq hqp sg (sentImp _ _ sp sq) (sentImp _ _ sq sp)) sg sp sq

private theorem guardedTrans {g p q r : V} (sg : Sent g) (sp : Sent p) (sq : Sent q) (sr : Sent r)
    (hpq : HPr (0 : V) (imp g (imp p q))) (hqr : HPr (0 : V) (imp g (imp q r))) :
    HPr (0 : V) (imp g (imp p r)) := by
  have spq := sentImp _ _ sp sq
  have sqr := sentImp _ _ sq sr
  have spr := sentImp _ _ sp sr
  have h :=
    Derived.kRule (Γ := (0 : V)) g (Derived.transAx p q r sp sq sr)
      (sentImp _ _ spq (sentImp _ _ sqr spr)) sg
  exact guardedMP sg sqr spr hqr (guardedMP sg spq (sentImp _ _ sqr spr) hpq h)

private theorem input_closed (h k d j : V) {t : V} (ht : ClosedTerm t) :
    Sent (inputAt h k d j t) := by
  apply Standard.sent_eqn
  · intro v r; simp [ht v r]
  · exact num_closed _

private theorem marker_closed (h k d j : V) : Sent (markerAt h k d j) :=
  Standard.sent_eqn (num_closed _) (num_closed _)

theorem row_forward (h k d i n j : V) {t : V} (ht : ClosedTerm t) (hj : j < n) :
    HPr (0 : V) (imp (rowCode h k d i n t) (imp (inputAt h k d j t) (markerAt h k d (j+i)))) := by
  unfold rowCode
  rw [← fold_replace _ _ _ (by simp)]
  have hn : j < n+n := hj.trans_le le_self_add
  have pr := fold_projection (Γ := (0 : V)) (instList_sent (rowList_rows h k d i n) ht)
    (n+n) (by simp) j hn
  rw [row_inst_nth _ _ _ _ _ _ _ hn, if_pos hj] at pr
  exact pr

theorem row_backward (h k d i n j : V) {t : V} (ht : ClosedTerm t) (hj : j < n) :
    HPr (0 : V) (imp (rowCode h k d i n t) (imp (markerAt h k d (j+i)) (inputAt h k d j t))) := by
  unfold rowCode
  rw [← fold_replace _ _ _ (by simp)]
  have hn : n+j < n+n := add_lt_add_left hj _
  have pr := fold_projection (Γ := (0 : V)) (instList_sent (rowList_rows h k d i n) ht)
    (n+n) (by simp) (n+j) hn
  rw [row_inst_nth _ _ _ _ _ _ _ hn, if_neg (not_lt.mpr le_self_add)] at pr
  simpa [add_tsub_cancel_left] using pr

theorem wrongRowProof : WrongRowProof (V := V) := by
  intro h k d a i t u ha hi hne ht su
  let Z (j : V) := markerAt h k d j
  haveI : Language.DefinableFunction₁ ℒₒᵣ Z := by
    unfold Z markerAt eqn
    arith_def
  have sz : ∀ j : V, Sent (Z j) := marker_closed h k d
  let B := rowCode h k d a (H d) t
  let C := rowCode h k d i (H d) t
  have sb : Sent B := row_closed _ _ _ _ _ ht
  have sc : Sent C := row_closed _ _ _ _ _ ht
  let E := anchors h k d
  have se : Sent E := anchors_closed h k d
  let g := Code.and E B
  let ctx := Code.and g C
  have sg : Sent g := sentAnd _ _ se sb
  have sx : Sent ctx := sentAnd _ _ sg sc
  have hXg : HPr (0 : V) (imp ctx g) := HRules.projLeft _ _ sg sc
  have hXB : HPr (0 : V) (imp ctx B) := HRules.trans _ _ _ hXg (HRules.projRight _ _ se sb) sx sg sb
  have hXC : HPr (0 : V) (imp ctx C) := HRules.projRight _ _ sg sc
  have hXE : HPr (0 : V) (imp ctx E) := HRules.trans _ _ _ hXg (HRules.projLeft _ _ se sb) sx sg se
  have hbase : HPr (0 : V) (imp ctx (Z d)) :=
    HRules.trans _ _ _ hXE (HRules.projLeft _ _ (sz d) (sentNeg _ (sz _))) sx se (sz d)
  have edge (j : V) (hj : j < H d) :
      HPr (0 : V) (imp ctx (imp (Z (j+a)) (Z (j+i)))) ∧
      HPr (0 : V) (imp ctx (imp (Z (j+i)) (Z (j+a)))) := by
    let X := inputAt h k d j t
    have sv : Sent X := input_closed _ _ _ _ ht
    have aBack := HRules.trans _ _ _ hXB (row_backward _ _ _ _ _ _ ht hj)
      sx sb (sentImp _ _ (sz (j+a)) sv)
    have iBack := HRules.trans _ _ _ hXC (row_backward _ _ _ _ _ _ ht hj)
      sx sc (sentImp _ _ (sz (j+i)) sv)
    have aFwd := HRules.trans _ _ _ hXB (row_forward _ _ _ _ _ _ ht hj)
      sx sb (sentImp _ _ sv (sz (j+a)))
    have iFwd := HRules.trans _ _ _ hXC (row_forward _ _ _ _ _ _ ht hj)
      sx sc (sentImp _ _ sv (sz (j+i)))
    exact ⟨guardedTrans sx (sz _) sv (sz _) aBack iFwd,
      guardedTrans sx (sz _) sv (sz _) iBack aFwd⟩
  have hEnd := TableShift.factorial_guarded_hpr Z ctx sx sz ha hi hne hbase
    (fun j hj => (edge j hj).1) (fun j hj => (edge j hj).2)
  have sn := sentNeg _ (sz (d+factorial d))
  have hNeg : HPr (0 : V) (imp g (Code.neg (Z (d+factorial d)))) :=
    HRules.trans _ _ _ (HRules.projLeft _ _ se sb) (HRules.projRight _ _ (sz d) sn) sg se sn
  exact HRules.impossible _ _ _ _ hEnd hNeg sg sc (sz _) su

theorem propRef_of_progressionRegularity {T : V → Prop} (cl : TermClauses T) (ps : SndH T)
    (regular : ProgressionRegularity T) : PropRefH T :=
  propRef_of_progressionRegularity_of_wrong cl ps wrongRowProof regular

/-- Paper II §5.3, proposition on progression regularity. This is not the
unconditional implication from all-closed-term propositional soundness. -/
theorem propRef_iff_progressionRegularity {T : V → Prop} (cl : TermClauses T) (ps : SndH T) :
    PropRefH T ↔ ProgressionRegularity T :=
  ⟨progressionRegularity_of_propRef cl.toAtomBool, propRef_of_progressionRegularity cl ps⟩

end PropSnd.Hilbert.Progression
