
import PropSnd.NumeralRule.PositiveHistoryQueryBound
import PropSnd.NumeralRule.PositiveHistoryLocalInduction
import Mathlib.Tactic.FinCases
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private eval_lift eval_tr from PropSnd.Arithmetic.Theory

def historyExistsP (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Program :=
  .exQ .one (.call (historyMatrixP base valid ext) .arg)

def historyInstanceP (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Program :=
  .replace .one (.num (.snd .arg)) (.call (historyMatrixP base valid ext) (.fst .arg))

def historyExistsGraph (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Semisentence ℒₒᵣ 5 :=
  “k b w j q. ∃ bw c x, !pairDef bw b w ∧ !pairDef c k bw ∧ !pairDef x c j ∧
    !(historyExistsP base valid ext).graph q x”

def historyInstanceGraph (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Semisentence ℒₒᵣ 6 :=
  “k b w j v q. ∃ bw c x a, !pairDef bw b w ∧ !pairDef c k bw ∧ !pairDef x c j ∧ !pairDef a x v ∧
    !(historyInstanceP base valid ext).graph q a”

theorem historyExistsGraph_read (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (k b w j q : V) :
    Semiformula.Evalbm V ![k,b,w,j,q] (historyExistsGraph base valid ext) ↔
      q = exQ 1 (historyMatrix base valid ext k b w j) := by
  have h : Semiformula.Evalbm V ![k,b,w,j,q] (historyExistsGraph base valid ext) ↔
      q = (historyExistsP base valid ext).eval ⟪⟪k,⟪b,w⟫⟫,j⟫ := by
    simp [historyExistsGraph,(Program.impl (V:=V) (historyExistsP base valid ext)).spec.iff]
  rw [h]
  simp [historyExistsP,interp_exQ,historyMatrix]

theorem historyInstanceGraph_read (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (k b w j v q : V) :
    Semiformula.Evalbm V ![k,b,w,j,v,q] (historyInstanceGraph base valid ext) ↔
      q = replace 1 (num v) (historyMatrix base valid ext k b w j) := by
  have h : Semiformula.Evalbm V ![k,b,w,j,v,q] (historyInstanceGraph base valid ext) ↔
      q = (historyInstanceP base valid ext).eval ⟪⟪⟪k,⟪b,w⟫⟫,j⟫,v⟫ := by
    simp [historyInstanceGraph,(Program.impl (V:=V) (historyInstanceP base valid ext)).spec.iff]
  rw [h]
  simp [historyInstanceP,historyMatrix]

set_option allowUnsafeReducibility true
attribute [local irreducible] historyExistsGraph historyInstanceGraph historyMatrix Program.eval
def historySuccess (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Semisentence L 4 :=
  “k b w j. ∃ q, !(lift (historyExistsGraph base valid ext)) k b w j q ∧ !tr q”

def historyWitness (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Semisentence L 5 :=
  “v k b w j. ∃ q, !(lift (historyInstanceGraph base valid ext)) k b w j v q ∧ !tr q”

theorem historySuccess_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (k b w j : V) :
    Semiformula.Eval (expanded P) ![k,b,w,j] Empty.elim (historySuccess base valid ext) ↔
      P (exQ 1 (historyMatrix base valid ext k b w j)) := by
  simp [historySuccess,eval_lift,eval_tr]
  have hv (x : V) : (fun i : Fin 5 => Semiterm.val (expanded P) ![x,k,b,w,j] Empty.elim
      (![#1,#2,#3,#4,#0] i)) = ![k,b,w,j,x] := by funext i; fin_cases i <;> rfl
  simp [hv,historyExistsGraph_read]

theorem historyWitness_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (v k b w j : V) :
    Semiformula.Eval (expanded P) ![v,k,b,w,j] Empty.elim (historyWitness base valid ext) ↔
      P (replace 1 (num v) (historyMatrix base valid ext k b w j)) := by
  simp [historyWitness,eval_lift,eval_tr]
  have hv (x : V) : (fun i : Fin 6 => Semiterm.val (expanded P) ![x,v,k,b,w,j] Empty.elim
      (![#2,#3,#4,#5,#1,#0] i)) = ![k,b,w,j,v,x] := by funext i; fin_cases i <;> rfl
  simp [hv,historyInstanceGraph_read]

attribute [local irreducible] historySuccess historyWitness
def historyChoice (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Semisentence L 6 :=
  “k b w p j v. ¬ (p < j) ∧ !(historySuccess base valid ext) k b w j ∧
    (∀ i, j < i → ¬ (p < i) → ¬ !(historySuccess base valid ext) k b w i) ∧
    !(historyWitness base valid ext) v k b w j ∧
    (∀ r, r < v → ¬ !(historyWitness base valid ext) r k b w j)”

theorem historyChoice_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (k b w p j v : V) :
    Semiformula.Eval (expanded P) ![k,b,w,p,j,v] Empty.elim (historyChoice base valid ext) ↔
      j ≤ p ∧ P (exQ 1 (historyMatrix base valid ext k b w j)) ∧
      (∀ i, j < i → i ≤ p → ¬ P (exQ 1 (historyMatrix base valid ext k b w i))) ∧
      P (replace 1 (num v) (historyMatrix base valid ext k b w j)) ∧
      (∀ r, r < v → ¬ P (replace 1 (num r) (historyMatrix base valid ext k b w j))) := by
  have h1 : (fun i : Fin 4 => Semiterm.val (expanded P) ![k,b,w,p,j,v] Empty.elim
      (![#0,#1,#2,#4] i)) = ![k,b,w,j] := by funext i; fin_cases i <;> rfl
  have h2 (x : V) : (fun i : Fin 4 => Semiterm.val (expanded P) ![x,k,b,w,p,j,v] Empty.elim
      (![#1,#2,#3,#0] i)) = ![k,b,w,x] := by funext i; fin_cases i <;> rfl
  have h3 : (fun i : Fin 5 => Semiterm.val (expanded P) ![k,b,w,p,j,v] Empty.elim
      (![#5,#0,#1,#2,#4] i)) = ![v,k,b,w,j] := by funext i; fin_cases i <;> rfl
  have h4 (x : V) : (fun i : Fin 5 => Semiterm.val (expanded P) ![x,k,b,w,p,j,v] Empty.elim
      (![#0,#1,#2,#3,#5] i)) = ![x,k,b,w,j] := by funext i; fin_cases i <;> rfl
  simp [historyChoice,h1,h2,h3,h4,historySuccess_read,historyWitness_read]

def historyWitnessMinPrefix (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Semisentence L 5 :=
  “t k b w j. (∃ v, v < t ∧ !(historyWitness base valid ext) v k b w j) →
    ∃ v, v < t ∧ !(historyWitness base valid ext) v k b w j ∧
      (∀ r, r < v → ¬ !(historyWitness base valid ext) r k b w j)”

def historySuccessMaxPrefix (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Semisentence L 4 :=
  “t k b w. (∃ j, j < t ∧ !(historySuccess base valid ext) k b w j) →
    ∃ j, j < t ∧ !(historySuccess base valid ext) k b w j ∧
      (∀ r, j < r → r < t → ¬ !(historySuccess base valid ext) k b w r)”

private theorem witnessMin_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (t k b w j : V) :
    Semiformula.Eval (expanded P) (t :> ![k,b,w,j]) Empty.elim (historyWitnessMinPrefix base valid ext) ↔
      let A := fun v => P (replace 1 (num v) (historyMatrix base valid ext k b w j))
      (∃ v < t, A v) → ∃ v < t, A v ∧ ∀ r < v, ¬A r := by
  have h1 (x : V) : (fun i : Fin 5 => Semiterm.val (expanded P) ![x,t,k,b,w,j] Empty.elim
      (![#0,#2,#3,#4,#5] i)) = ![x,k,b,w,j] := by funext i; fin_cases i <;> rfl
  have h2 (z x : V) : (fun i : Fin 5 => Semiterm.val (expanded P) ![z,x,t,k,b,w,j] Empty.elim
      (![#0,#3,#4,#5,#6] i)) = ![z,k,b,w,j] := by funext i; fin_cases i <;> rfl
  simp [historyWitnessMinPrefix,h1,h2,historyWitness_read]

private theorem successMax_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (t k b w : V) :
    Semiformula.Eval (expanded P) (t :> ![k,b,w]) Empty.elim (historySuccessMaxPrefix base valid ext) ↔
      let A := fun j => P (exQ 1 (historyMatrix base valid ext k b w j))
      (∃ j < t, A j) → ∃ j < t, A j ∧ ∀ r, j < r → r < t → ¬A r := by
  have h1 (x : V) : (fun i : Fin 4 => Semiterm.val (expanded P) ![x,t,k,b,w] Empty.elim
      (![#2,#3,#4,#0] i)) = ![k,b,w,x] := by funext i; fin_cases i <;> rfl
  have h2 (z x : V) : (fun i : Fin 4 => Semiterm.val (expanded P) ![z,x,t,k,b,w] Empty.elim
      (![#3,#4,#5,#0] i)) = ![k,b,w,z] := by funext i; fin_cases i <;> rfl
  simp [historySuccessMaxPrefix,h1,h2,historySuccess_read]

private theorem localWitnessMin {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (d k b w j : V) :
    let A := fun v => localTruthAt U d (replace 1 (num v) (historyMatrix base valid ext k b w j))
    (∃ v, A v) → ∃ v, A v ∧ ∀ r < v, ¬A r := by
  let P := localTruthAt U d
  let A := fun v => P (replace 1 (num v) (historyMatrix base valid ext k b w j))
  let φ := historyWitnessMinPrefix base valid ext
  have read (t : V) : Semiformula.Eval (expanded P) (t :> ![k,b,w,j]) Empty.elim φ ↔
      ((∃ v < t, A v) → ∃ v < t, A v ∧ ∀ r < v, ¬A r) := witnessMin_read P base valid ext t k b w j 
  have H := localTruthAt_fullInduction cl θ d φ ![k,b,w,j]
    ((read 0).mpr (by simp))
    (fun t ih => (read (t+1)).mpr (by
      intro h
      by_cases hh : ∃ v<t, A v
      · obtain ⟨v,hv,ha,hm⟩ := (read t).mp ih hh
        exact ⟨v,hv.trans (lt_add_one _),ha,hm⟩
      · obtain ⟨v,hv,ha⟩ := h
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hv) with hlt | he
        · exact False.elim (hh ⟨v,hlt,ha⟩)
        · subst v
          exact ⟨t,lt_add_one _,ha,fun r hr ar => hh ⟨r,hr,ar⟩⟩))
  change (∃ v, A v) → ∃ v, A v ∧ ∀ r < v, ¬A r
  rintro ⟨v,hv⟩
  obtain ⟨r,_,hr,hm⟩ := (read (v+1)).mp (H (v+1)) ⟨v,lt_add_one _,hv⟩
  exact ⟨r,hr,hm⟩

private theorem localSuccessMax {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (d k b w p : V) :
    let A := fun j => localTruthAt U d (exQ 1 (historyMatrix base valid ext k b w j))
    (∃ j ≤ p, A j) → ∃ j ≤ p, A j ∧ ∀ r, j < r → r ≤ p → ¬A r := by
  let P := localTruthAt U d
  let A := fun j => P (exQ 1 (historyMatrix base valid ext k b w j))
  let φ := historySuccessMaxPrefix base valid ext
  have read (t : V) : Semiformula.Eval (expanded P) (t :> ![k,b,w]) Empty.elim φ ↔
      ((∃ j < t, A j) → ∃ j < t, A j ∧ ∀ r, j < r → r < t → ¬A r) := successMax_read P base valid ext t k b w
  have H := localTruthAt_fullInduction cl θ d φ ![k,b,w]
    ((read 0).mpr (by simp))
    (fun t ih => (read (t+1)).mpr (by
      intro h
      by_cases ht : A t
      · exact ⟨t,lt_add_one _,ht,fun r hl hr => False.elim (hl.not_ge (lt_succ_iff_le.mp hr))⟩
      · have ho : ∃ j<t, A j := by
          obtain ⟨j,hj,hA⟩ := h
          rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hlt | rfl
          · exact ⟨j,hlt,hA⟩
          · exact False.elim (ht hA)
        obtain ⟨j,hj,hA,hm⟩ := (read t).mp ih ho
        refine ⟨j,hj.trans (lt_add_one _),hA,fun r hright hr => ?_⟩
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hr) with hlt | rfl
        · exact hm _ hright hlt
        · exact ht))
  change (∃ j ≤ p, A j) → ∃ j ≤ p, A j ∧ ∀ r, j < r → r ≤ p → ¬A r
  rintro ⟨j,hj,hA⟩
  obtain ⟨i,hi,ha,hm⟩ := (read (p+1)).mp (H (p+1)) ⟨j,lt_succ_iff_le.mpr hj,hA⟩
  exact ⟨i,lt_succ_iff_le.mp hi,ha,fun r hr hle => hm r hr (lt_succ_iff_le.mpr hle)⟩

/-- One local truth predicate handles both unbounded least witness
search and the bounded maximum over levels. No induction over U
is used for these searches. The nonemptiness of the success segment
is the remaining finite-choice premise. -/
theorem historyChoice_exists_iff {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s k b w p : V) (hp : p ≤ s) :
    (∃ j v, Semiformula.Eval (expanded U) ![k,b,w,p,j,v] Empty.elim
      (historyChoice base valid ext)) ↔
    (∃ j ≤ p, U (exQ 1 (historyMatrix base valid ext k b w j))) := by
  constructor
  · rintro ⟨j,v,h⟩
    have h' := (historyChoice_read U base valid ext k b w p j v).mp h
    exact ⟨j,h'.1,h'.2.1⟩
  · let d := historyQueryBound base valid ext s
    have agreeE (j : V) (hj : j ≤ p) :
        localTruthAt U d (exQ 1 (historyMatrix base valid ext k b w j)) ↔
          U (exQ 1 (historyMatrix base valid ext k b w j)) :=
      historyQuery_agreement_choice cl θ base valid ext s k b w j (hj.trans hp)
    rintro ⟨i,hi,h⟩
    obtain ⟨j,hj,hJ,hmax⟩ := localSuccessMax cl θ base valid ext d k b w p
      ⟨i,hi,(agreeE i hi).mpr h⟩
    have hJU := (agreeE j hj).mp hJ
    have hsent := sent_ex (historyMatrix_only base valid ext k b w j)
    obtain ⟨_,⟨v,rfl⟩,hv⟩ :=
      (((wclauses_num_iff U).mpr cl).truth_exQ witnessClass_num hsent).mp hJU
    have agreeI (r : V) :
        localTruthAt U d (replace 1 (num r) (historyMatrix base valid ext k b w j)) ↔
          U (replace 1 (num r) (historyMatrix base valid ext k b w j)) :=
      historyQuery_agreement_instance cl θ base valid ext s k b w j r (hj.trans hp)
    obtain ⟨a,ha,hmin⟩ := localWitnessMin cl θ base valid ext d k b w j ⟨v,(agreeI v).mpr hv⟩
    exact ⟨j,a,(historyChoice_read U base valid ext k b w p j a).mpr
      ⟨hj,hJU,fun r hr hrp hU => hmax r hr hrp ((agreeE r hrp).mpr hU),
        (agreeI a).mp ha,fun r hr hU => hmin r hr ((agreeI r).mpr hU)⟩⟩

theorem historyChoice_unique (P : V → Prop)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (k b w p j j' v v' : V)
    (h : Semiformula.Eval (expanded P) ![k,b,w,p,j,v] Empty.elim (historyChoice base valid ext))
    (h' : Semiformula.Eval (expanded P) ![k,b,w,p,j',v'] Empty.elim (historyChoice base valid ext)) :
    j = j' ∧ v = v' := by
  obtain ⟨hj,hs,hm,hv,hmin⟩ := (historyChoice_read P base valid ext k b w p j v).mp h
  obtain ⟨hj',hs',hm',hv',hmin'⟩ := (historyChoice_read P base valid ext k b w p j' v').mp h'
  have he : j=j' := le_antisymm (le_of_not_gt (fun hl => hm' j hl hj hs))
    (le_of_not_gt (fun hl => hm j' hl hj' hs'))
  subst j'
  exact ⟨rfl,le_antisymm (le_of_not_gt (fun hl => hmin v' hl hv'))
    (le_of_not_gt (fun hl => hmin' v hl hv))⟩

end PropSnd.NumeralRule.PositiveHistory
