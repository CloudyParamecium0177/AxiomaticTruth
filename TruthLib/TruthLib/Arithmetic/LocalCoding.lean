import TruthLib.Arithmetic.LocalCoding.Basic
import TruthLib.Arithmetic.DefinedPredicate
import TruthLib.Arithmetic.PortableCompiler

/-! In a model of PA, an arbitrary unary predicate has codes for all bounded
initial segments iff it satisfies bounded induction in the portable grammar.
Formulas are standard trees; parameters, segment lengths and codes range over
the model. Predicate atoms query their argument directly. -/

namespace TruthLib.Arithmetic.LocalCoding
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded TruthLib.Arithmetic.DefinedPredicate TruthLib.Arithmetic.PortableCompiler

set_option maxHeartbeats 750000
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

section
variable {n k : ℕ}

theorem term_uniform_bound (t : ATPortableBounded.Term n) (B : M)
    (e : Fin n → M) (h : ∀ i, e i ≤ B) : t.val e ≤ t.val (fun _ => B) := by
  induction t with
  | var i => exact h i
  | zero | one => exact le_rfl
  | add _ _ hl hr => exact add_le_add hl hr
  | mul _ _ hl hr => exact mul_le_mul' hl hr

theorem finite_tuple_bound (e : Fin n → M) : ∃ B, ∀ i, e i ≤ B := by
  induction n with
  | zero => exact ⟨0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih (fun i => e i.succ)
    refine ⟨e 0 + b,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact le_self_add
    | succ j => exact (hb j).trans (by simp)

/-- A single bound for all predicate calls made by
a fixed bounded formula on the entire indicated parameter box. -/
theorem query_bound (p : PredFormula n) (B : M) :
    ∃ R : M, ∀ T U : M → Prop, (∀ x < R, T x ↔ U x) →
      ∀ e : Fin n → M, (∀ i, e i ≤ B) → (p.holds T e ↔ p.holds U e) := by
  induction p generalizing B with
  | eq _ _ | less _ _ => exact ⟨0,fun _ _ _ _ _ => Iff.rfl⟩
  | pred t =>
    refine ⟨t.val (fun _ => B) + 1,?_⟩
    intro T U h e he
    exact h _ ((term_uniform_bound t B e he).trans_lt (lt_add_one _))
  | neg p ih =>
    obtain ⟨r,hr⟩ := ih B
    exact ⟨r,fun T U h e he => not_congr (hr T U h e he)⟩
  | conj p q ih ih' =>
    obtain ⟨r,hr⟩ := ih B
    obtain ⟨s,hs⟩ := ih' B
    refine ⟨r+s,?_⟩
    intro T U h e he
    exact and_congr (hr T U (fun x hx => h x (hx.trans_le le_self_add)) e he)
      (hs T U (fun x hx => h x (hx.trans_le (by simp))) e he)
  | exLt t p ih =>
    obtain ⟨r,hr⟩ := ih (B + t.val (fun _ => B))
    refine ⟨r,?_⟩
    intro T U h e he
    simp only [PredFormula.holds]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    apply hr T U h
    intro i
    cases i using Fin.cases with
    | zero => exact (hx.le.trans (term_uniform_bound t _ _ he)).trans (by simp)
    | succ j => exact (he j).trans le_self_add

theorem bit_induction (s : M) : PredBoundedInduction (fun x : M => x ∈ s) := by
  let τ : FirstOrder.Semiformula ℒₒᵣ ℕ 1 :=
    (Rewriting.emb bitDef.val) ⇜ ![#0,FirstOrder.Semiterm.fvar 0]
  have hi : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) :=
    ⟨fun φ h => (models_theory_iff.mp (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)) φ (Or.inr h)⟩
  have he : (fun x : M => τ.Eval ![x] (fun _ => s)) = (fun x : M => x ∈ s) := by
    funext x
    apply propext
    simp [τ,FirstOrder.Semiformula.eval_substs,Matrix.comp_vecCons'']
  rw [←he]
  exact modern_induction_of_definition hi τ (fun _ => s)

private def rangeGuard (p : PredFormula (k+1)) : PredFormula (k+2) :=
  .neg (.conj (.less (.var 0) (.var 1)) (.neg (p.rename (liftRen Fin.succ))))

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem rangeGuard_iff (T : M → Prop) (p : PredFormula (k+1)) (x b : M)
    (e : Fin k → M) :
    (rangeGuard p).holds T (Fin.cases x (Fin.cases b e)) ↔
      (x < b → p.holds T (Fin.cases x e)) := by
  have hh : (Fin.cases x (Fin.cases b e) ∘ liftRen Fin.succ) = Fin.cases x e := by
    funext i
    cases i using Fin.cases <;> rfl
  have he : (Fin.cases x (Fin.cases b e) : Fin (k+2) → M) 1 = b := rfl
  simp [rangeGuard,PredFormula.holds,ATPortableBounded.Term.val,PredFormula.holds_rename,hh,he]

/-- Full bounded induction, not only induction on a sequence of
direct queries. The source predicate may be non-arithmetical. -/
theorem bounded_induction_of_codes {T : M → Prop} (h : LocallyCoded T) :
    PredBoundedInduction T := by
  intro k p e h0 hs x
  obtain ⟨t,ht⟩ := finite_tuple_bound e
  obtain ⟨r,hr⟩ := query_bound p (x+t)
  obtain ⟨s,hs'⟩ := h r
  let U : M → Prop := fun y => y ∈ s
  have agreement (y : M) (hy : y < x+1) :
      p.holds U (Fin.cases y e) ↔ p.holds T (Fin.cases y e) := by
    apply hr U T hs'
    intro i
    cases i using Fin.cases with
    | zero => exact (Arithmetic.lt_succ_iff_le.mp hy).trans le_self_add
    | succ j => exact (ht j).trans (by simp)
  let v : Fin (k+1) → M := Fin.cases (x+1) e
  have hz : (rangeGuard p).holds U (Fin.cases 0 v) :=
    (rangeGuard_iff U p _ _ e).mpr fun h' => (agreement _ h').mpr h0
  have hstep (y : M) (hy : (rangeGuard p).holds U (Fin.cases y v)) :
      (rangeGuard p).holds U (Fin.cases (y+1) v) := by
    apply (rangeGuard_iff U p _ _ e).mpr
    intro hy'
    have hb := (lt_add_one y).trans hy'
    exact (agreement _ hy').mpr (hs y ((agreement _ hb).mp ((rangeGuard_iff U p y _ e).mp hy hb)))
  have hx := bit_induction s _ (rangeGuard p) v hz hstep x
  exact (agreement _ (lt_add_one x)).mp ((rangeGuard_iff U p x _ e).mp hx (lt_add_one x))

end

/-- Insert a bounded arithmetic test in the bounded predicate grammar. -/
private def arithmeticTest : ATPortableBounded.Formula n → PredFormula n
  | .eq t u => .eq t u
  | .less t u => .less t u
  | .neg p => .neg (arithmeticTest p)
  | .conj p q => .conj (arithmeticTest p) (arithmeticTest q)
  | .exLt t p => .exLt t (arithmeticTest p)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem arithmeticTest_iff (T : M → Prop) (p : ATPortableBounded.Formula n)
    (e : Fin n → M) :
    (arithmeticTest p).holds T e ↔ p.holds e := by
  induction p <;> simp [arithmeticTest,PredFormula.holds,ATPortableBounded.Formula.holds, *]

private theorem codedBit (T : M → Prop) :
    ∃ q : PredFormula 2, ∀ i d : M, q.holds T ![i,d] ↔ i ∈ d := by
  obtain ⟨p,_,h⟩ := portableOf_exact (Bounding.Hierarchy.zero_iff_bounded.mp bitDef.sigma_prop)
  refine ⟨arithmeticTest p,?_⟩
  intro i d
  rw [arithmeticTest_iff,h]
  simp [FirstOrder.Semiformula.Evalb]

private def checkBit (q : PredFormula 2) : PredFormula 5 :=
  let a := q.rename ![0,1]
  let b : PredFormula 5 := .pred (.var 0)
  .conj (.neg (.conj a (.neg b))) (.neg (.conj b (.neg a)))

private def checkSegment (q : PredFormula 2) : PredFormula 3 :=
  .neg (.conj (.less (.var 0) (.var 1))
    (.neg (.exLt (.var 2) (.neg (.exLt (.var 1) (.neg (checkBit q)))))))

private theorem checkBit_iff (T : M → Prop) {q : PredFormula 2}
    (hq : ∀ i d : M, q.holds T ![i,d] ↔ i ∈ d)
    (i d : M) (e : Fin 3 → M) :
    (checkBit q).holds T (Fin.cases i (Fin.cases d e)) ↔ (i ∈ d ↔ T i) := by
  have he : Fin.cases i (Fin.cases d e) ∘ (![0,1] : Fin 2 → Fin 5) = ![i,d] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rw [show j = 0 from Subsingleton.elim _ _]; rfl
  simp only [checkBit,PredFormula.holds,PredFormula.holds_rename,he,hq,ATPortableBounded.Term.val]
  change (¬(i ∈ d ∧ ¬T i)) ∧ ¬(T i ∧ ¬i ∈ d) ↔ _
  tauto

private theorem checkSegment_iff (T : M → Prop) {q : PredFormula 2}
    (hq : ∀ i d : M, q.holds T ![i,d] ↔ i ∈ d) (x b r : M) :
    (checkSegment q).holds T (Fin.cases x ![b,r]) ↔
      (x < b → ∃ d < r, ∀ i < x, i ∈ d ↔ T i) := by
  simp only [checkSegment,PredFormula.holds,ATPortableBounded.Term.val,checkBit_iff T hq]
  change (¬(x < b ∧ ¬ ∃ d < r, ¬∃ i < x, ¬(i ∈ d ↔ T i))) ↔ _
  simp

private theorem append_code (T : M → Prop) {b x d : M} (hx : x < b)
    (hd : ∀ i < x, i ∈ d ↔ T i) :
    ∃ z < Exp.exp b, ∀ i < x+1, i ∈ z ↔ T i := by
  let P := fun i : M => (i ≠ x ∧ i ∈ d) ∨ (i = x ∧ T x)
  have hp : 𝚺ᴬ₁-Predicate P := by
    by_cases ht : T x <;> simp only [P,ht,and_true,and_false,or_false] <;> definability
  obtain ⟨z,hz,he⟩ := finset_comprehension hp b
  refine ⟨z,hz,?_⟩
  intro i hi
  have hi' := Arithmetic.lt_succ_iff_le.mp hi
  rw [he i (hi'.trans_lt hx)]
  rcases hi'.lt_or_eq with h|rfl
  · simpa [P,h.ne] using hd i h
  · simp [P]

/-- The exponential bound is an ordinary parameter of the induction
formula. Its proof does not require exponentiation as a term former. -/
theorem codes_of_bounded_induction {T : M → Prop} (h : PredBoundedInduction T) :
    LocallyCoded T := by
  intro b
  obtain ⟨q,hq⟩ := codedBit T
  let e : Fin 2 → M := ![b+1,Exp.exp b]
  have hz : (checkSegment q).holds T (Fin.cases 0 e) :=
    (checkSegment_iff T hq _ _ _).mpr fun _ => ⟨0,by simp,by simp⟩
  have hs (x : M) (hx : (checkSegment q).holds T (Fin.cases x e)) :
      (checkSegment q).holds T (Fin.cases (x+1) e) := by
    apply (checkSegment_iff T hq _ _ _).mpr
    intro hxb
    have hxb' := (lt_add_one x).trans hxb
    obtain ⟨d,_,hd⟩ := (checkSegment_iff T hq _ _ _).mp hx hxb'
    exact append_code T ((lt_add_one x).trans_le (Arithmetic.lt_succ_iff_le.mp hxb)) hd
  obtain ⟨d,_,hd⟩ := (checkSegment_iff T hq _ _ _).mp (h 2 (checkSegment q) e hz hs b) (lt_add_one b)
  exact ⟨d,hd⟩

/-- Bounded induction for an external predicate is equivalent to local coding. -/
theorem coded_iff_bounded_induction (T : M → Prop) :
    LocallyCoded T ↔ PredBoundedInduction T :=
  ⟨bounded_induction_of_codes,codes_of_bounded_induction⟩

end TruthLib.Arithmetic.LocalCoding
