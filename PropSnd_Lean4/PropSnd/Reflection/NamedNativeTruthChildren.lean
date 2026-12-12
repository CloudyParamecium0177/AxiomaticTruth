import PropSnd.Reflection.NamedNativeTruthShape
import PropSnd.Reflection.FoundationNNFFull

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open PropSnd.NumeralRule NamedEncode NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000

private noncomputable def boundedFresh (p x : V) : V :=
  let q := abstractFree 0 x (encodeFormula p)
  (p + formulaComplexity ℒₒᵣ q*4 + (q+len (foundationEnvPush (0:V))+1)*4)+1

private instance boundedFresh_def : Language.DefinableFunction₂ ℒₒᵣ (boundedFresh (V:=V)) := by
  unfold boundedFresh foundationEnvPush foundationEnvTemp variableTerm
  arith_def

private theorem boundedFresh_ok (p x : V) :
    let y := boundedFresh p x
    p < y ∧ formulaComplexity ℒₒᵣ (abstractFree 0 x (encodeFormula p))*4 < y*2+1 ∧
      (abstractFree 0 x (encodeFormula p)+len (foundationEnvPush (0:V))+1)*4 ≤ y*2+1 := by
  let q := abstractFree 0 x (encodeFormula p)
  let C := formulaComplexity ℒₒᵣ q * 4
  let B := (q+len (foundationEnvPush (0:V))+1)*4
  let y := (p+C+B)+1
  have hyy : y ≤ y*2+1 := by
    have h : y*1 ≤ y*2 := mul_le_mul_of_nonneg_left (by simp) (zero_le y)
    exact (by simpa using h : y ≤ y*2).trans le_self_add
  change p < y ∧ C < y*2+1 ∧ B ≤ y*2+1
  refine ⟨?_,?_,?_⟩
  · exact ((le_self_add : p ≤ p+C).trans le_self_add).trans_lt (lt_add_one _)
  · exact (((le_add_self : C ≤ p+C).trans le_self_add).trans_lt (lt_add_one _)).trans_le hyy
  · exact (le_add_self : B ≤ p+C+B).trans (le_self_add.trans hyy)

/-- Actual deterministic descent used by the future finite path tree.
Only one variable-coordinate opening is generated at a quantifier. -/
noncomputable def chartChild (p side : V) : V :=
  let d := p/4
  let t := p%4
  let q := π₂ d
  if t=0 then 0 else if t=1 then d else if t=2 then
    if side=0 then π₁ d else q
  else replace (π₁ d) (variableTerm (boundedFresh q (π₁ d))) q


instance chartChild_def : Language.DefinableFunction₂ ℒₒᵣ (chartChild (V:=V)) := by
  let P (z p s : V) :=
    (p%4=0 ∧ z=0) ∨ (p%4=1 ∧ z=p/4) ∨
    (p%4=2 ∧ s=0 ∧ z=π₁ (p/4)) ∨ (p%4=2 ∧ s≠0 ∧ z=π₂ (p/4)) ∨
    (p%4≠0 ∧ p%4≠1 ∧ p%4≠2 ∧ z=replace (π₁ (p/4))
      (variableTerm (boundedFresh (π₂ (p/4)) (π₁ (p/4)))) (π₂ (p/4)))
  have d : Language.DefinableRel₃ ℒₒᵣ P := by
    unfold P
    arith_def
  apply d.of_iff
  intro v
  change v 0 = chartChild (v 1) (v 2) ↔ P (v 0) (v 1) (v 2)
  unfold P chartChild
  by_cases h0 : v 1 % 4 = 0
  · simp [h0]
  by_cases h1 : v 1 % 4 = 1
  · simp [h1]
  by_cases h2 : v 1 % 4 = 2
  · by_cases h3 : v 2 = 0 <;> simp [h2,h3]
  · simp [h0,h1,h2]

@[simp] theorem chartChild_eq (t u i : V) : chartChild (eqn t u) i = 0 := by
  have hm : eqn t u%4 = (0:V) := by simp [eqn]
  unfold chartChild
  dsimp only
  simp only [hm,if_true]

@[simp] theorem chartChild_neg (p i : V) : chartChild (Code.neg p) i = p := by
  have he : Code.neg p /4 = p := by simpa [Code.neg] using tag_div p 1 (by decide)
  have hm : Code.neg p%4 = (1:V) := by simp [Code.neg]
  unfold chartChild
  dsimp only
  simp only [he,hm,show (1:V)≠0 by simp,if_false,if_true]

@[simp] theorem chartChild_and (p q i : V) :
    chartChild (Code.and p q) i = if i=0 then p else q := by
  have he : Code.and p q /4 = ⟪p,q⟫ := tag_div _ 2 (by decide)
  have hm : Code.and p q %4 = 2 := tag_mod _ 2 (by decide)
  unfold chartChild
  dsimp only
  simp only [he,hm,show (2:V)≠0 by simp,show (2:V)≠1 by simp,
    if_false,if_true,pi₁_pair,pi₂_pair]

@[simp] theorem chartChild_all (x p i : V) :
    chartChild (allQ x p) i = replace x (variableTerm (boundedFresh p x)) p := by
  have he : allQ x p /4 = ⟪x,p⟫ := tag_div _ 3 (by decide)
  have hm : allQ x p %4 = 3 := tag_mod _ 3 (by decide)
  have h30 : (3:V)≠0 := by exact_mod_cast (by decide : (3:ℕ)≠0)
  have h31 : (3:V)≠1 := by exact_mod_cast (by decide : (3:ℕ)≠1)
  have h32 : (3:V)≠2 := by exact_mod_cast (by decide : (3:ℕ)≠2)
  unfold chartChild
  dsimp only
  simp only [he,hm,h30,h31,h32,if_false,pi₁_pair,pi₂_pair]

theorem chartChild_count (p i : V) (h : 0 < logicCount p) :
    logicCount (chartChild p i) < logicCount p := by
  rcases formulaCases p with ⟨l,r,rfl⟩ | ⟨q,rfl⟩ | ⟨q,s,rfl⟩ | ⟨x,q,rfl⟩
  · simp at h
  · simp
  · rw [chartChild_and,logicCount_and]
    split
    · exact le_self_add.trans_lt (lt_add_one _)
    · exact le_add_self.trans_lt (lt_add_one _)
  · rw [chartChild_all,logicCount_all,logicCount_replace]
    exact lt_add_one _

def NamedNativeAt (T : V → Prop) (p : V) : Prop :=
  ∀ e f : V, (∀ i, lookupE f (i*2+1) = lookupE e i) →
    (Dx (Dof T) (foundationEnvFormula 0 (encodeFormula p)) f ↔ Dx (Dof T) p e)

theorem namedNativeAt_children {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (p : V) (step : ∀ i : V, 0 < logicCount p → NamedNativeAt T (chartChild p i)) :
    NamedNativeAt T p := by
  let cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  intro e f hf
  rcases formulaCases p with ⟨l,r,rfl⟩ | ⟨q,rfl⟩ | ⟨q,s,rfl⟩ | ⟨x,q,rfl⟩
  · exact named_native_eqn cs hf _ _
  · have H := step 0 (by simp)
    rw [chartChild_neg] at H
    rw [show encodeFormula (Code.neg q) = encodeComplement q by
         simp [encodeFormula,encodeComplement,formulaPair_neg],
      (encode_signed q).2.2,Dx_neg cs,
      foundationNNF_semantic cl ind (encode_signed q).1 f]
    exact (H e f hf).not
  · have L := step 0 (by simp)
    have R := step 1 (by simp)
    simp only [chartChild_and,if_true] at L
    rw [chartChild_and,if_neg (by simp : (1:V) ≠ 0)] at R
    rw [show encodeFormula (Code.and q s) = qqAnd (encodeFormula q) (encodeFormula s) by
         simp [encodeFormula,formulaPair_and],
      foundationEnvFormula_and _ (encode_signed q).1.isUFormula (encode_signed s).1.isUFormula,
      Dx_and cs,Dx_and cs]
    exact and_congr (L e f hf) (R e f hf)
  · have H := step 0 (by simp)
    rw [chartChild_all] at H
    obtain ⟨h0,h1,h2⟩ := boundedFresh_ok q x
    exact named_native_quant_step cl ind h0 hf h1 h2 H

end PropSnd.Reflection
