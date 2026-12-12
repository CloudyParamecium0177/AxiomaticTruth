import TruthLib.RigiditySubstsRawCertificate
import TruthLib.RigidityReflectionRawGraph

namespace TruthLib.RigidityCompactLiteral
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.unusedSimpArgs false

open TruthLib.RigidityFullReflection
set_option linter.unusedSectionVars false
inductive SlotPlan
  | fourth : SlotPlan
  | lit : Nat → SlotPlan
  | succ : SlotPlan → SlotPlan
  | pair : SlotPlan → SlotPlan → SlotPlan
  | numeralCode : SlotPlan → SlotPlan

def CodeTree.slotPlan : CodeTree → SlotPlan
  | .lit n => .lit n
  | .succ a => .succ a.slotPlan
  | .pair a b => .pair a.slotPlan b.slotPlan

noncomputable def SlotPlan.value {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : SlotPlan → V
  | .fourth => numeral (⌜(substsGraph ℒₒᵣ).val⌝ : V)
  | .lit n => n
  | .succ a => a.value + 1
  | .pair a b => ⟪a.value,b.value⟫
  | .numeralCode a => numeral a.value

open TruthLib.RigidityFullReflection in
noncomputable def SlotPlan.graph : SlotPlan → 𝚺ᴬ₀.Semisentence 2
  | .fourth => substsGraphNumeralCodeBounded
  | .lit n => .mkSigma “K x. x = ↑n”
  | .succ a => .mkSigma “K x. ∃ y < K, !a.graph K y ∧ x = y + 1”
  | .pair a b => .mkSigma “K x. ∃ u < K, ∃ v < K, !a.graph K u ∧ !b.graph K v ∧ !pairDef x u v”
  | .numeralCode a => .mkSigma “K x. ∃ u < K, ∃ C < K, !a.graph K u ∧ !nativeNumeralCertificate C u x”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
open TruthLib.RigidityFullReflection
set_option linter.unusedSectionVars false

theorem CodeTree.slotPlan_value (a : CodeTree) : (a.slotPlan.value : V) = a.value := by
  induction a <;> simp_all [CodeTree.slotPlan,CodeTree.value,SlotPlan.value]

theorem SlotPlan.numeral_quote (a : ArithmeticSemisentence n) :
    ((SlotPlan.numeralCode (formulaTree a).slotPlan).value : V) = ⌜(↑(⌜a⌝ : ℕ) : ClosedSemiterm ℒₒᵣ m)⌝ := by
  simp [SlotPlan.value,CodeTree.slotPlan_value,formulaTree_value,Sentence.quote_eq_encode,
    ]

private theorem eval_succ (a : SlotPlan) (K x : V) :
    (V ⊧/![K,x] (SlotPlan.succ a).graph.val) ↔ ∃ y < K, (V ⊧/![K,y] a.graph.val) ∧ x = y+1 := by
  simp [SlotPlan.graph,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
  rfl

private theorem eval_pair (a b : SlotPlan) (K x : V) :
    (V ⊧/![K,x] (SlotPlan.pair a b).graph.val) ↔
      ∃ u < K, ∃ v < K, (V ⊧/![K,u] a.graph.val) ∧ (V ⊧/![K,v] b.graph.val) ∧ x = ⟪u,v⟫ := by
  simp [SlotPlan.graph,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private theorem eval_numeral (a : SlotPlan) (K x : V) :
    (V ⊧/![K,x] (SlotPlan.numeralCode a).graph.val) ↔
      ∃ u < K, ∃ C < K, (V ⊧/![K,u] a.graph.val) ∧ (V ⊧/![C,u,x] nativeNumeralCertificate.val) := by
  simp [SlotPlan.graph,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

theorem SlotPlan.graph_sound (a : SlotPlan) (K x : V) (h : V ⊧/![K,x] a.graph.val) : x = a.value := by
  induction a generalizing x with
  | fourth =>
    have h' := (substsGraphNumeralCodeBounded_exact (m := 0) x).mp ⟨K,h⟩
    simpa only [SlotPlan.value, ← SlotPlan.numeral_quote (m := 0) (V := V) (substsGraph ℒₒᵣ).val,
      CodeTree.slotPlan_value,formulaTree_value] using h'
  | «lit» n => simpa [SlotPlan.graph,SlotPlan.value,Semiformula.Evalb,numeral_eq_natCast] using h
  | succ a ih =>
    obtain ⟨y,_,hy,e⟩ := (eval_succ a K x).mp h
    exact e.trans (congrArg (· + 1) (ih _ hy))
  | pair a b ha hb =>
    obtain ⟨u,_,v,_,hu,hv,e⟩ := (eval_pair a b K x).mp h
    exact e.trans (congrArg₂ (fun (u v : V) => ⟪u,v⟫) (ha _ hu) (hb _ hv))
  | numeralCode a ih =>
    obtain ⟨u,_,C,_,hu,hC⟩ := (eval_numeral a K x).mp h
    exact ((nativeNumeralCertificate_iff u x).mp ⟨C,hC⟩).trans (congrArg numeral (ih _ hu))

theorem SlotPlan.graph_mono (a : SlotPlan) {K K' x : V} (hK : K ≤ K')
    (h : V ⊧/![K,x] a.graph.val) : V ⊧/![K',x] a.graph.val := by
  induction a generalizing x with
  | fourth => exact substsGraphNumeralCodeBounded_mono hK h
  | «lit» n => simpa [SlotPlan.graph,Semiformula.Evalb,numeral_eq_natCast] using h
  | succ a ih =>
    obtain ⟨y,hy,hh,e⟩ := (eval_succ a K x).mp h
    exact (eval_succ a K' x).mpr ⟨y,hy.trans_le hK,ih hh,e⟩
  | pair a b ha hb =>
    obtain ⟨u,hu,v,hv,hua,hvb,e⟩ := (eval_pair a b K x).mp h
    exact (eval_pair a b K' x).mpr ⟨u,hu.trans_le hK,v,hv.trans_le hK,ha hua,hb hvb,e⟩
  | numeralCode a ih =>
    obtain ⟨u,hu,C,hC,hua,hCx⟩ := (eval_numeral a K x).mp h
    exact (eval_numeral a K' x).mpr ⟨u,hu.trans_le hK,C,hC.trans_le hK,ih hua,hCx⟩

theorem SlotPlan.graph_complete (a : SlotPlan) : ∃ K : V, V ⊧/![K,(a.value : V)] a.graph.val := by
  induction a with
  | fourth =>
    apply (substsGraphNumeralCodeBounded_exact (m := 0) _).mpr
    rw [← SlotPlan.numeral_quote (m := 0) (V := V) (substsGraph ℒₒᵣ).val]
    simp [SlotPlan.value,CodeTree.slotPlan_value,formulaTree_value]
  | «lit» n => exact ⟨0,by simp [SlotPlan.graph,SlotPlan.value,Semiformula.Evalb,numeral_eq_natCast]⟩
  | succ a ih =>
    obtain ⟨K,hK⟩ := ih
    let L := max K (a.value : V) + 1
    have h : K ≤ L := (le_max_left ..).trans (lt_add_one _).le
    refine ⟨L,(eval_succ a L _).mpr ⟨a.value,?_,a.graph_mono h hK,rfl⟩⟩
    exact (le_max_right ..).trans_lt (lt_add_one _)
  | pair a b ia ib =>
    obtain ⟨A,hA⟩ := ia
    obtain ⟨B,hB⟩ := ib
    let P := max A B
    let Q : V := max a.value b.value
    let K := max P Q + 1
    have hP : P ≤ K := (le_max_left ..).trans (lt_add_one _).le
    have hQ : Q < K := (le_max_right ..).trans_lt (lt_add_one _)
    exact ⟨K,(eval_pair a b K _).mpr ⟨a.value,(le_max_left ..).trans_lt hQ,
      b.value,(le_max_right ..).trans_lt hQ,a.graph_mono ((le_max_left ..).trans hP) hA,
      b.graph_mono ((le_max_right ..).trans hP) hB,rfl⟩⟩
  | numeralCode a ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨C,hC⟩ := nativeNumeralCertificate_complete (a.value : V)
    let P := max C (a.value : V)
    let K := max A P + 1
    have h : P < K := (le_max_right ..).trans_lt (lt_add_one _)
    exact ⟨K,(eval_numeral a K _).mpr ⟨a.value,(le_max_right ..).trans_lt h,
      C,(le_max_left ..).trans_lt h,a.graph_mono ((le_max_left ..).trans (lt_add_one _).le) hA,hC⟩⟩

#print axioms SlotPlan.graph_sound
#print axioms SlotPlan.graph_complete
#print axioms SlotPlan.numeral_quote
end
end TruthLib.RigidityCompactLiteral
