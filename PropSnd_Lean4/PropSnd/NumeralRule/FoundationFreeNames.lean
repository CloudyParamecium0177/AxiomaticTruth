import PropSnd.Arithmetic.Induction
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Functions

/-! A structural free-name test independent from the shift operation.
Bound-variable occurrences contribute no free name. The calculation and
its comparison with shift apply to arbitrary internal formula codes. -/
namespace PropSnd.NumeralRule.FoundationFreeNames
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1000000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def termBlueprint : Language.TermRec.Blueprint 0 where
  bvar := .mkSigma “y z. y = 0”
  fvar := .mkSigma “y z. y = 1”
  func := .mkSigma “y k f v v'. !listMaxDef y v'”

def termConstruction : Language.TermRec.Construction V termBlueprint where
  bvar _ _ := 0
  fvar _ _ := 1
  func _ _ _ _ v' := listMax v'
  bvar_defined := .mk fun v => by simp [termBlueprint]
  fvar_defined := .mk fun v => by simp [termBlueprint]
  func_defined := .mk fun v => by simp [termBlueprint]

def termFlag (t : V) : V := termConstruction.result ℒₒᵣ ![] t
def vecFlag (k v : V) : V := listMax (termConstruction.resultVec ℒₒᵣ ![] k v)

def vecFlagGraph : 𝚺₁.Semisentence 3 :=
  .mkSigma “y k v. ∃ t, !((termBlueprint.resultVec ℒₒᵣ)) t k v ∧ !listMaxDef y t”

private instance termFlag_defined : 𝚺₁-Function₁ (termFlag : V → V)
    via termBlueprint.result ℒₒᵣ := termConstruction.result_defined

instance termFlag_definable : 𝚺₁-Function₁ (termFlag : V → V) := termFlag_defined.to_definable

private instance termFlagVec_defined :
    𝚺₁-Function₂ (fun k v : V => termConstruction.resultVec ℒₒᵣ ![] k v)
    via termBlueprint.resultVec ℒₒᵣ := termConstruction.resultVec_defined

instance vecFlag_defined : 𝚺₁-Function₂ (vecFlag : V → V → V) via vecFlagGraph := .mk fun v => by
  simp [vecFlagGraph,vecFlag,termFlagVec_defined.iff]

@[simp] theorem termFlag_bvar (z : V) : termFlag (^#z) = 0 := by simp [termFlag,termConstruction]
@[simp] theorem termFlag_fvar (z : V) : termFlag (^&z) = 1 := by simp [termFlag,termConstruction]
@[simp] theorem termFlag_func {k f v : V} (hf : (ℒₒᵣ : Language).IsFunc k f)
    (hv : IsUTermVec ℒₒᵣ k v) : termFlag (^func k f v) = vecFlag k v := by
  simp [termFlag,vecFlag,termConstruction,hf,hv]

theorem vecFlag_zero_iff {k v : V} (hv : IsUTermVec ℒₒᵣ k v) :
    vecFlag k v=0 ↔ ∀ i<k, termFlag v.[i]=0 := by
  have hl : len (termConstruction.resultVec ℒₒᵣ ![] k v)=k := termConstruction.resultVec_lh ℒₒᵣ _ hv
  have hn (i : V) (hi : i<k) : (termConstruction.resultVec ℒₒᵣ ![] k v).[i]=termFlag v.[i] :=
    termConstruction.nth_resultVec ℒₒᵣ _ hv hi
  unfold vecFlag
  rw [← nonpos_iff_eq_zero,listMaxss_le_iff,hl]
  simp_rw [← nonpos_iff_eq_zero]
  exact forall_congr' fun i => by
    constructor <;> intro h hi <;> simpa [hn i hi] using h hi

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem shift_pred_def {f g : V → V} (hf : 𝚺₁-Function₁ f) (hg : 𝚺₁-Function₁ g) :
    𝚺₁-Predicate (fun t : V => f t=0 → g t=t) := by
  have hfG : 𝚫₁.DefinableRel (Function.Graph f) :=
    HierarchySymbol.DefinableFunction.graph_delta hf
  have hd : 𝚫₁.Definable (fun v : Fin 1 → V => (0:V)=f (v 0)) :=
    HierarchySymbol.DefinableRel.comp (P := Function.Graph f) hfG (HierarchySymbol.DefinableFunction.const 0)
      (HierarchySymbol.DefinableFunction.var 0)
  have hG : 𝚺₁.DefinableRel (Function.Graph g) := hg
  have hp : 𝚷₁.Definable (fun v : Fin 1 → V => f (v 0)=0) :=
    (.of_deltaOne hd : 𝚷₁.Definable _).of_iff (fun _ => eq_comm)
  have hq : 𝚺₁.Definable (fun v : Fin 1 → V => g (v 0)=v 0) :=
    (HierarchySymbol.DefinableRel.comp (P := Function.Graph g) hG (HierarchySymbol.DefinableFunction.var (0:Fin 1))
      (HierarchySymbol.DefinableFunction.var 0)).of_iff (fun _ => eq_comm)
  exact HierarchySymbol.Definable.imp hp hq

theorem termShift_eq_of_flag_zero {t : V} (ht : IsUTerm ℒₒᵣ t) :
    termFlag t=0 → termShift ℒₒᵣ t=t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact shift_pred_def termFlag_definable (termShift.definable (L:=ℒₒᵣ))
  · intro z _; simp
  · intro z h; simp at h
  · intro k f v hf hv ih h
    have hz := (vecFlag_zero_iff hv).mp ((termFlag_func hf hv).symm ▸ h)
    rw [termShift_func hf hv]
    congr 1
    apply nth_ext' k (len_termShiftVec hv) hv.lh.symm
    intro i hi
    rw [nth_termShiftVec hv hi,ih i hi (hz i hi)]

theorem termShiftVec_eq_of_flag_zero {k v : V} (hv : IsUTermVec ℒₒᵣ k v)
    (hz : vecFlag k v=0) : termShiftVec ℒₒᵣ k v=v := by
  apply nth_ext' k (len_termShiftVec hv) hv.lh.symm
  intro i hi
  rw [nth_termShiftVec hv hi,termShift_eq_of_flag_zero (hv.nth hi) ((vecFlag_zero_iff hv).mp hz i hi)]

def formulaBlueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y d k R v. !vecFlagGraph y k v”
  nrel := .mkSigma “y d k R v. !vecFlagGraph y k v”
  verum := .mkSigma “y d. y = 0”
  falsum := .mkSigma “y d. y = 0”
  and := .mkSigma “y d p q a b. !max.dfn y a b”
  or := .mkSigma “y d p q a b. !max.dfn y a b”
  all := .mkSigma “y d p a. y = a”
  ex := .mkSigma “y d p a. y = a”
  allChanges := .mkSigma “y d. y = 0”
  exChanges := .mkSigma “y d. y = 0”

def formulaConstruction : UformulaRec1.Construction V formulaBlueprint where
  rel _ k _ v := vecFlag k v
  nrel _ k _ v := vecFlag k v
  verum _ := 0
  falsum _ := 0
  and _ _ _ a b := max a b
  or _ _ _ a b := max a b
  all _ _ a := a
  ex _ _ a := a
  allChanges _ := 0
  exChanges _ := 0
  rel_defined := .mk fun v => by simp [formulaBlueprint,vecFlag_defined.iff]
  nrel_defined := .mk fun v => by simp [formulaBlueprint,vecFlag_defined.iff]
  verum_defined := .mk fun v => by simp [formulaBlueprint]
  falsum_defined := .mk fun v => by simp [formulaBlueprint]
  and_defined := .mk fun v => by simp [formulaBlueprint]
  or_defined := .mk fun v => by simp [formulaBlueprint]
  all_defined := .mk fun v => by simp [formulaBlueprint]
  ex_defined := .mk fun v => by simp [formulaBlueprint]
  allChanges_defined := .mk fun v => by simp [formulaBlueprint]
  exChanges_defined := .mk fun v => by simp [formulaBlueprint]

def formulaFlag (p : V) : V := formulaConstruction.result ℒₒᵣ 0 p

private def formulaFlagGraph : 𝚺₁.Semisentence 2 :=
  (formulaBlueprint.result ℒₒᵣ).rew (Rew.subst ![#0,‘0’,#1])

private instance formulaFlag_defined : 𝚺₁-Function₁ (formulaFlag : V → V) via formulaFlagGraph :=
  .mk fun v => by
    simpa [formulaFlagGraph,formulaFlag,Matrix.comp_vecCons',Matrix.constant_eq_singleton] using
      (formulaConstruction (V:=V)).result_defined (L:=ℒₒᵣ) |>.defined ![v 0,0,v 1]

instance formulaFlag_definable : 𝚺₁-Function₁ (formulaFlag : V → V) := formulaFlag_defined.to_definable

theorem shift_eq_of_flag_zero {p : V} (hp : IsUFormula ℒₒᵣ p) :
    formulaFlag p=0 → shift ℒₒᵣ p=p := by
  revert hp
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · exact shift_pred_def formulaFlag_definable (shift.definable (L:=ℒₒᵣ))
  · intro k r v hr hv h
    have h' : vecFlag k v=0 := by simpa [formulaFlag,formulaConstruction,hr,hv] using h
    rw [shift_rel hr hv,termShiftVec_eq_of_flag_zero hv h']
  · intro k r v hr hv h
    have h' : vecFlag k v=0 := by simpa [formulaFlag,formulaConstruction,hr,hv] using h
    rw [shift_nrel hr hv,termShiftVec_eq_of_flag_zero hv h']
  · simp
  · simp
  · intro p q hp hq ihp ihq h
    have h' : max (formulaFlag p) (formulaFlag q)=0 := by
      simpa [formulaFlag,formulaConstruction,hp,hq] using h
    rw [shift_and hp hq,
      ihp (nonpos_iff_eq_zero.mp (h' ▸ le_max_left ..)),
      ihq (nonpos_iff_eq_zero.mp (h' ▸ le_max_right ..))]
  · intro p q hp hq ihp ihq h
    have h' : max (formulaFlag p) (formulaFlag q)=0 := by
      simpa [formulaFlag,formulaConstruction,hp,hq] using h
    rw [shift_or hp hq,
      ihp (nonpos_iff_eq_zero.mp (h' ▸ le_max_left ..)),
      ihq (nonpos_iff_eq_zero.mp (h' ▸ le_max_right ..))]
  · intro p hp ih h
    rw [shift_all hp,ih (by simpa [formulaFlag,formulaConstruction,hp] using h)]
  · intro p hp ih h
    rw [shift_ex hp,ih (by simpa [formulaFlag,formulaConstruction,hp] using h)]

/-- A genuine closed source sentence has no dangling bound index and no
free-name tags, as determined by a separate arithmetic syntax traversal. -/
def ClosedFormula (p : V) : Prop := IsFormula ℒₒᵣ p ∧ formulaFlag p=0

theorem ClosedFormula.neg_shift {p : V} (h : ClosedFormula p) :
    shift ℒₒᵣ (neg ℒₒᵣ p)=neg ℒₒᵣ p := by
  rw [shift_neg h.1,shift_eq_of_flag_zero h.1.isUFormula h.2]

end
end PropSnd.NumeralRule.FoundationFreeNames
