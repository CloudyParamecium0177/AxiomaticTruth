import TruthLib.EAFormulaTemplates
import TruthLib.EATypedFormulaTemplates
import TruthLib.EATypedEndpointGraph
import TruthLib.EATermValues

/-! The fixed arithmetic formula for the EA F compiler trace. Template
words and their common width are explicit arithmetic arguments here;
the graph does not quantify over formulas or use truth. -/
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace TruthLib.EAFixedFGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAFormulaTemplates EATypedPrefix EATypedFormulaTemplates EAStrings

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def totalCatGraph : ArithmeticSemisentence 3 :=
  “z x y. ∃ a, ∃ b, (x = 0 → a = 1) ∧ (x ≠ 0 → a = x) ∧
     (y = 0 → b = 1) ∧ (y ≠ 0 → b = y) ∧ !appendGraph.val z a b”

theorem totalCatGraph_spec (v : Fin 3 → V) :
    (V ⊧/v totalCatGraph) ↔ v 0 = append (v 1) (v 2) := by
  by_cases hx : v 1 = 0 <;> by_cases hy : v 2 = 0
  all_goals
    have cast0 (z : V) : append 0 z = append 1 z := by simp [append]
    have cast1 (z : V) : append z 0 = append z 1 := by simp [append]
    simp [totalCatGraph,eval_appendGraph,hx,hy,cast0,cast1,pos_iff_ne_zero]

private def unaryText : ArithmeticSemisentence 4 :=
  “z a x u. ∃ q, !znthDef q a u ∧ !totalCatGraph z q x”

private def binaryText : ArithmeticSemisentence 5 :=
  “z a x y u. ∃ p, ∃ q, ∃ r, ∃ s,
     !znthDef p a u ∧ !znthDef q a (u+1) ∧ !totalCatGraph r p x ∧
     !totalCatGraph s r q ∧ !totalCatGraph z s y”

private theorem unaryText_spec (v : Fin 4 → V) :
    (V ⊧/v unaryText) ↔ v 0 = append (znth (v 1) (v 3)) (v 2) := by
  simp [unaryText,EA.znth_defined.iff,totalCatGraph_spec]

private theorem binaryText_spec (v : Fin 5 → V) :
    (V ⊧/v binaryText) ↔ v 0 = append (append (append (znth (v 1) (v 4)) (v 2))
      (znth (v 1) (v 4+1))) (v 3) := by
  simp [binaryText,EA.znth_defined.iff,totalCatGraph_spec]

def emitGGraph : ArithmeticSemisentence 5 :=
  “z a k x y.
    (k = 1 → !unaryText z a x 2) ∧
    (k = 2 → !binaryText z a x y 3) ∧
    (k = 3 → !binaryText z a x y 5) ∧
    (k = 4 → !unaryText z a x 7) ∧
    (k = 5 → !unaryText z a x 8) ∧
    (k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5 → !znthDef z a 1)”

theorem emitGGraph_spec (p : Templates V) (v : Fin 5 → V)
    (h : ∀ k : Fin 9, znth (v 1) (k.val : V) = p.text k) :
    (V ⊧/v emitGGraph) ↔ v 0 = emitG p (v 2) (v 3) (v 4) := by
  have h1 : znth (v 1) 1 = p.text 1 := by simpa using h 1
  have h2 : znth (v 1) 2 = p.text 2 := h 2
  have h3 : znth (v 1) 3 = p.text 3 := h 3
  have h4 : znth (v 1) (3+1) = p.text 4 := by rw [show (3:V)+1=4 by norm_num]; exact h 4
  have h5 : znth (v 1) 5 = p.text 5 := h 5
  have h6 : znth (v 1) (5+1) = p.text 6 := by rw [show (5:V)+1=6 by norm_num]; exact h 6
  have h7 : znth (v 1) 7 = p.text 7 := h 7
  have h8 : znth (v 1) 8 = p.text 8 := h 8
  by_cases t1 : v 2 = 1
  · simp [emitGGraph,emitG,unaryText_spec,totalCatGraph_spec,EA.znth_defined.iff,numeral_eq_natCast,t1,h2]
  by_cases t2 : v 2 = 2
  · simp [emitGGraph,emitG,binaryText_spec,totalCatGraph_spec,EA.znth_defined.iff,numeral_eq_natCast,t2,h3,h4]
  by_cases t3 : v 2 = 3
  · simp [emitGGraph,emitG,binaryText_spec,totalCatGraph_spec,EA.znth_defined.iff,numeral_eq_natCast,t3,h5,h6]
  by_cases t4 : v 2 = 4
  · simp [emitGGraph,emitG,unaryText_spec,totalCatGraph_spec,EA.znth_defined.iff,numeral_eq_natCast,t4,h7]
  by_cases t5 : v 2 = 5
  · simp [emitGGraph,emitG,unaryText_spec,totalCatGraph_spec,EA.znth_defined.iff,numeral_eq_natCast,t5,h8]
  · simp [emitGGraph,emitG,EA.znth_defined.iff,numeral_eq_natCast,t1,t2,t3,t4,t5,h1]

private def logicalTagGraph : ArithmeticSemisentence 3 :=
  “z s i. ∃ t, !tagGraph t s i ∧
   (t = 5 → z = 0) ∧ (t = 6 → z = 1) ∧ (t = 7 → z = 2) ∧
   (t = 8 → z = 3) ∧ (t = 9 → z = 4) ∧ (t = 10 → z = 5) ∧
   (t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 8 ∧ t ≠ 9 ∧ t ≠ 10 → z = 6)”

private theorem logicalTagGraph_spec (v : Fin 3 → V) :
    (V ⊧/v logicalTagGraph) ↔ v 0 = logicalTag (v 1) (v 2) := by
  let t := tag (v 1) (v 2)
  by_cases h0 : t = 5
  · simp [logicalTagGraph,tagGraph_spec,logicalTag,←show t=tag (v 1) (v 2) from rfl,h0,numeral_eq_natCast]
  by_cases h1 : t = 6
  · simp [logicalTagGraph,tagGraph_spec,logicalTag,←show t=tag (v 1) (v 2) from rfl,h1,numeral_eq_natCast]
  by_cases h2 : t = 7
  · simp [logicalTagGraph,tagGraph_spec,logicalTag,←show t=tag (v 1) (v 2) from rfl,h2,numeral_eq_natCast]
  by_cases h3 : t = 8
  · simp [logicalTagGraph,tagGraph_spec,logicalTag,←show t=tag (v 1) (v 2) from rfl,h3,numeral_eq_natCast]
  by_cases h4 : t = 9
  · simp [logicalTagGraph,tagGraph_spec,logicalTag,←show t=tag (v 1) (v 2) from rfl,h4,numeral_eq_natCast]
  by_cases h5 : t = 10
  · simp [logicalTagGraph,tagGraph_spec,logicalTag,←show t=tag (v 1) (v 2) from rfl,h5,numeral_eq_natCast]
  · simp [logicalTagGraph,tagGraph_spec,logicalTag,←show t=tag (v 1) (v 2) from rfl,h0,h1,h2,h3,h4,h5,numeral_eq_natCast]

private def spanGraph : ArithmeticSemisentence 3 :=
  “z s i. ∃ e, !endpointGraph e s i ∧ (e = 0 → z = 0) ∧
     (e ≠ 0 → !subDef z (i+2) e)”

private theorem spanGraph_spec (v : Fin 3 → V) :
    (V ⊧/v spanGraph) ↔ v 0 = span (v 1) (v 2) := by
  by_cases h : endpoint (v 1) (v 2) = 0 <;>
   simp [spanGraph,endpointGraph_spec,sub_defined.iff,span,h,numeral_eq_natCast]

private def causalReadGraph : ArithmeticSemisentence 4 :=
  “z i j t. (j < i → !znthDef z t j) ∧ (i ≤ j → z = 0)”

private theorem causalReadGraph_spec (v : Fin 4 → V) :
    (V ⊧/v causalReadGraph) ↔ v 0 = causalRead (v 1) (v 2) (znth (v 3)) := by
  by_cases h : v 2 < v 1 <;> simp [causalReadGraph,EA.znth_defined.iff,causalRead,h,
    not_le_of_gt, le_of_not_gt]

/-- Arguments are output, fixed text table, width, source token table,
row, and table containing all earlier F words. -/
def stepGraph : ArithmeticSemisentence 6 :=
  “z a w s i t. ∃ k, ∃ l, ∃ r, ∃ x, ∃ y, ∃ m, ∃ cap, ∃ g, ∃ f, ∃ head,
     !logicalTagGraph k s i ∧ !leftGraph l s i ∧ !rightGraph r s i ∧
     !causalReadGraph x i l t ∧ !causalReadGraph y i r t ∧ !spanGraph m s i ∧
     !expDef cap (w*3*m+1) ∧ !emitGGraph g a k x y ∧ !znthDef head a 0 ∧
     !totalCatGraph f head g ∧ (f < cap → z = f) ∧ (cap ≤ f → z = 1)”

theorem stepGraph_spec (p : Templates V) (v : Fin 6 → V)
    (h : ∀ k : Fin 9, znth (v 1) (k.val : V) = p.text k) (hw : v 2 = p.width) :
    (V ⊧/v stepGraph) ↔ v 0 = causalStep p skeleton (v 3) (v 4) (znth (v 5)) := by
  let l := causalRead (v 4) (left (v 3) (v 4)) (znth (v 5))
  let r := causalRead (v 4) (right (v 3) (v 4)) (znth (v 5))
  let k := logicalTag (v 3) (v 4)
  have hg (x : V) : (V ⊧/![x,v 1,k,l,r] emitGGraph) ↔ x = emitG p k l r := by
    simpa using emitGGraph_spec p ![x,v 1,k,l,r] h
  simp only [Semiformula.Evalb] at hg
  have h0 : znth (v 1) 0 = p.text 0 := h 0
  rw [causalStep_code]
  simp [stepGraph,logicalTagGraph_spec,leftGraph_spec,rightGraph_spec,causalReadGraph_spec,
    spanGraph_spec,EA.exp_defined_deltaZero.iff,hg,EA.znth_defined.iff,totalCatGraph_spec,
    h0,hw,numeral_eq_natCast,emitF,skeleton]
  have henv (x : V) :
      Semiterm.val (p.text 0 :> append (p.text 0) x :> x :>
        Exp.exp (p.width * 3 * span (v 3) (v 4) + 1) :>
        span (v 3) (v 4) :> r :> l :> right (v 3) (v 4) :> left (v 3) (v 4) :> k :> v)
        Empty.elim ∘ (![(#2),#11,#9,#6,#5] : Fin 5 → ClosedSemiterm ℒₒᵣ 16)
        = ![x,v 1,k,l,r] := by
    funext j
    have he : ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
    rcases he j with rfl | rfl | rfl | rfl | rfl <;> rfl
  simp only [←show k=logicalTag (v 3) (v 4) from rfl,
    ←show l=causalRead (v 4) (left (v 3) (v 4)) (znth (v 5)) from rfl,
    ←show r=causalRead (v 4) (right (v 3) (v 4)) (znth (v 5)) from rfl,
    henv,hg,exists_eq_left]
  by_cases hlt : append (p.text 0) (emitG p k l r) < Exp.exp (p.width*3*span (v 3) (v 4)+1) <;>
   simp [hlt,not_le_of_gt,le_of_not_gt]


def fullFGraph : ArithmeticSemisentence 5 :=
  “z a w s i. ∃ t, !seqDef t ∧ !lhDef (i+1) t ∧ !znthDef z t i ∧
     ∀ j < i+1, ∃ q, !znthDef q t j ∧ !stepGraph q a w s j t”

private theorem canonical_table (p : Templates V) (s m : V) :
    ∃ t, EA.Seq t ∧ EA.lh t = m ∧ ∀ i < m,
      znth t i = F p skeleton s i ∧
      znth t i = causalStep p skeleton s i (znth t) := by
  let c := construction p skeleton
  let v : Fin 1 → V := fun _ => s
  let t := c.table v m
  have rows (i : V) (hi : i < m) : znth t i = F p skeleton s i :=
    c.znth_table hi
  refine ⟨t,(c.table_seq m).1,(c.table_seq m).2,fun i hi => ⟨rows i hi,?_⟩⟩
  rw [rows i hi,F_recur p skeleton s i]
  exact causalStep_eq_of_earlier (fun j hj => (rows j (hj.trans hi)).symm)

private theorem table_unique (p : Templates V) (s m t : V)
    (he : ∀ i < m, znth t i = causalStep p skeleton s i (znth t)) :
    ∀ i < m, znth t i = F p skeleton s i := by
  obtain ⟨u, _, _, hu⟩ := canonical_table p s m
  let P (n : V) := ∀ i < n, i < m → znth t i = znth u i
  have hP : LocallyDelta0Pred P := by
    let f := LocallyDelta0Function.var (V := V) (0 : Fin 2)
    let g := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    have zt := LocallyDelta0Function.znth.comp₂ (LocallyDelta0Function.const t) f
    have zu := LocallyDelta0Function.znth.comp₂ (LocallyDelta0Function.const u) f
    exact (LocallyDelta0.ball_lt_function g
      ((LocallyDelta0.lt f (LocallyDelta0Function.const m)).imp
        (LocallyDelta0.eq zt zu))).of_iff (fun _ => Iff.rfl)
  have hall : ∀ n, P n := by
    apply LocallyDelta0Pred.succ_induction hP
    · intro i hi; simp at hi
    · intro n hn i hi him
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | rfl
      · exact hn i hlt him
      · rw [he i him,(hu i him).2]
        exact causalStep_eq_of_earlier (fun j hj => hn j hj (hj.trans him))
  exact fun i hi => (hall m i hi hi).trans (hu i hi).1

/-- Fixed graph and actual bounded compiler agree at arbitrary internal index. -/
theorem fullFGraph_spec (p : Templates V) (v : Fin 5 → V)
    (h : ∀ k : Fin 9, znth (v 1) (k.val : V) = p.text k) (hw : v 2 = p.width) :
    (V ⊧/v fullFGraph) ↔ v 0 = F p skeleton (v 3) (v 4) := by
  have hstep (u t j : V) :
      (V ⊧/![u,v 1,v 2,v 3,j,t] stepGraph) ↔
        u = causalStep p skeleton (v 3) j (znth t) := by
    simpa using stepGraph_spec p ![u,v 1,v 2,v 3,j,t] h hw
  simp only [Semiformula.Evalb] at hstep
  have read : (V ⊧/v fullFGraph) ↔ ∃ t, EA.Seq t ∧ EA.lh t=v 4+1 ∧
      znth t (v 4)=v 0 ∧ ∀ j < v 4+1,
        znth t j=causalStep p skeleton (v 3) j (znth t) := by
    have henv (t j : V) :
        Semiterm.val (znth t j :> j :> t :> v) Empty.elim ∘
            (![(#0),#4,#5,#6,#1,#2] : Fin 6 → ClosedSemiterm ℒₒᵣ 8) =
          ![znth t j,v 1,v 2,v 3,j,t] := by
      funext i
      have he : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
      rcases he i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [fullFGraph,EA.seq_defined.iff,EA.lh_defined.iff,EA.znth_defined.iff,henv,hstep,eq_comm]
  rw [read]
  constructor
  · rintro ⟨t,_,_,hval,hrows⟩
    exact hval.symm.trans (table_unique p _ _ _ hrows _ (lt_add_one _))
  · intro hval
    obtain ⟨t,ht,hl,hr⟩ := canonical_table p (v 3) (v 4+1)
    exact ⟨t,ht,hl,(hr _ (lt_add_one _)).1.trans hval.symm,fun j hj => (hr j hj).2⟩

end TruthLib.EAFixedFGraph
