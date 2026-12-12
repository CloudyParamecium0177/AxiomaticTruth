import PropSnd.NumeralRule.WitnessTable
import PropSnd.Reflection.InductionAxiom

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Reflection
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000

private noncomputable def prepGraphCode : V :=
  qf 4 ![variableTerm 0,variableTerm 1,variableTerm 2] adjoinDef.val

noncomputable def prependGraph (t a u : V) : V :=
  exQ 0 (exQ 1 (exQ 2 (Code.and (eqn (variableTerm 0) (variableTerm t))
    (Code.and (eqn (variableTerm 1) (variableTerm a))
      (Code.and (eqn (variableTerm 2) (variableTerm u)) prepGraphCode)))))

private theorem prepGraph_scope {x : V} (h0 : (0:V) ≠ x)
    (h1 : (1:V) ≠ x) (h2 : (2:V) ≠ x) (r : V) :
    replace x r (prepGraphCode (V:=V)) = prepGraphCode := by
  let slots : Fin 3 → V := ![variableTerm 0,variableTerm 1,variableTerm 2]
  have hs : ∀ i, replaceTerm x r (slots i) = slots i := by
    intro i
    refine Fin.cases (by simp [slots,h0]) (fun i => ?_) i
    refine Fin.cases (by simp [slots,h1]) (fun i => ?_) i
    refine Fin.cases (by simp [slots,h2]) (fun i => Fin.elim0 i) i
  change replace x r (qf 4 slots adjoinDef.val) = qf 4 slots adjoinDef.val
  rw [replace_qf _ _ _ _ _ (fun _ _ _ => hs),funext hs]

theorem prependGraph_scope {t a u x : V} (ht : t ≠ x) (ha : a ≠ x) (hu : u ≠ x) (r : V) :
    replace x r (prependGraph t a u) = prependGraph t a u := by
  by_cases h0 : (0:V) = x
  · simp [prependGraph,h0]
  by_cases h1 : (1:V) = x
  · simp [prependGraph,h0,h1]
  by_cases h2 : (2:V) = x
  · simp [prependGraph,h0,h1,h2]
  · simp [prependGraph,h0,h1,h2,ht,ha,hu,prepGraph_scope h0 h1 h2 r]

theorem prependGraph_eval {D : V → V → Prop} (cs : CSClauses D)
    {t a u : V} (ht : 2 < t) (ha : 2 < a) (hu : 2 < u) (e : V) :
    Dx D (prependGraph t a u) e ↔ lookupE e t = (lookupE e a ∷ lookupE e u) := by
  let slots : Fin 3 → V := ![variableTerm 0,variableTerm 1,variableTerm 2]
  have hF : SlotFresh 4 3 slots := by
    intro i m hm env c
    have hG (x : V) (hx : x ≤ 2) :
        tvalE (concat env ⟪(bname 4 m : V),c⟫) (variableTerm x) =
          tvalE env (variableTerm x) := by
      have hb : (4:V) ≤ bname 4 m := by exact_mod_cast (Nat.le_add_right 4 m)
      have hl : (2:V) < 4 := by exact_mod_cast (by decide : (2:ℕ)<4)
      rw [tvalE_var,tvalE_var,lookupE_concat,if_neg (ne_of_gt ((hx.trans_lt hl).trans_le hb))]
    refine Fin.cases (hG 0 (by simp)) (fun j => ?_) i
    refine Fin.cases (hG 1 (by simp)) (fun j => ?_) j
    exact Fin.cases (hG 2 le_rfl) (fun j => Fin.elim0 j) j
  have hGraph (e' : V) : Dx D (prepGraphCode (V:=V)) e' ↔
      lookupE e' 0 = (lookupE e' 1 ∷ lookupE e' 2) := by
    change Dx D (qf 4 slots adjoinDef.val) e' ↔ _
    rw [sat_qf cs 4 adjoinDef.val slots hF e',adjoin_defined.iff]
    simp [slots]
  have h01 : (0:V) < 1 := by simp
  have h12 : (1:V) < 2 := by simp
  have h02 := h01.trans h12
  simp only [prependGraph,Dx_exQ cs,Dx_and cs,Dx_eqn cs,tvalE_var,hGraph]
  simp only [lookupE_concat,if_true,h01.ne,h01.ne.symm,h12.ne,h12.ne.symm,h02.ne,h02.ne.symm,
    ht.ne,ha.ne,hu.ne,(h12.trans ht).ne,(h12.trans ha).ne,(h12.trans hu).ne,
    (h02.trans ht).ne,(h02.trans ha).ne,(h02.trans hu).ne,if_false]
  constructor
  · rintro ⟨T,A,U,rfl,rfl,rfl,h⟩
    exact h
  · intro h
    exact ⟨_,_,_,rfl,rfl,rfl,h⟩

private theorem only_ex_body {x m : V} (h : Sent (exQ x m)) : Only x m := by
  intro y r hn
  have H := h y r
  rw [sub_ex,if_neg (Ne.symm hn)] at H
  exact (PropSnd.Hilbert.exQ_inj H).2

open private subFormulaTest from PropSnd.Arithmetic.Legality in
private theorem only_variable_open {x y m : V} (h : Only x m) :
    Only y (replace x (variableTerm y) m) := by
  intro a r ha
  apply subFormulaTest _ _ _
  apply Or.inl
  by_cases he : a=x
  · subst a
    rw [compose_formula]
    simp [Ne.symm ha]
  · rw [commute_formula he (by simp) (by simp [Ne.symm ha]),h a 0 he]

noncomputable def tuplePrepend (t u y p tail : V) : V :=
  exQ u (exQ y (Code.and (prependGraph t y u)
    (Code.and tail (replace ((exNameP .arg).eval p) (variableTerm y) ((exMatrixP .arg).eval p)))))

theorem tuplePrepend_only {t u y p tail : V} (hp : Sent p) (he : (exTagP .arg).eval p = 1)
    (ht : Only u tail) :
    Only t (tuplePrepend t u y p tail) := by
  have hm : Only ((exNameP .arg).eval p) ((exMatrixP .arg).eval p) :=
    only_ex_body (exTagP_sound he ▸ hp)
  have hy := only_variable_open (y:=y) hm
  intro x r hx
  by_cases hu' : u=x
  · simp [tuplePrepend,hu']
  by_cases hy' : y=x
  · simp [tuplePrepend,hu',hy']
  · simp [tuplePrepend,hu',hy',prependGraph_scope (Ne.symm hx) hy' hu' r,
      ht x r (Ne.symm hu'),hy x r (Ne.symm hy')]

/-- The high tuple guide is linked to the required variable-0 rule
matrix by an equality *outside* the compiled suffix. The alias quantifiers
in the suffix intentionally reuse small binder names. -/
noncomputable def tupleMatrix (t f : V) : V :=
  exQ t (Code.and (eqn (variableTerm t) (variableTerm 0)) f)

theorem tupleMatrix_only {t f : V} (h : Only t f) : Only 0 (tupleMatrix t f) := by
  intro x r hx
  by_cases ht : t=x
  · simp [tupleMatrix,ht]
  · simp [tupleMatrix,ht,Ne.symm hx,h x r (Ne.symm ht)]

theorem tupleMatrix_instance {t f : V} (ht : t≠0) (h : Only t f) (w : V) :
    replace 0 (num w) (tupleMatrix t f) =
      exQ t (Code.and (eqn (variableTerm t) (num w)) f) := by
  simp [tupleMatrix,ht,h 0 (num w) (Ne.symm ht)]

end PropSnd.NumeralRule.WitnessTable
