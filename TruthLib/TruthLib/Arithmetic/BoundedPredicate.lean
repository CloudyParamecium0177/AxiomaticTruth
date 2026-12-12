import TruthLib.Arithmetic.PredicateLanguage
import TruthLib.Arithmetic.DefinedPredicate

/-!
# Bounded formulas in the native one-predicate expansion

The trees on both sides are **standard**. Each portable representative works
simultaneously in all structures, for every external predicate and every
assignment. The scheme uses Foundation's own universal closure of successor
induction, including all free parameters. No arithmetic axioms are needed here.
-/

namespace TruthLib.Arithmetic.BoundedPredicate

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded PredicateLanguage DefinedPredicate

variable {M : Type} [ORingStructure M] {n : ℕ}

/-- Use the actual expansion by the given predicate, not a definition of it
in the underlying arithmetic model. -/
abbrev expansion (T : M → Prop) : Tarski.Structure (Expanded 1) M :=
  expandedStructure (k := 1) (fun v => T (v 0))

/-- The existing parameterized compiler preserves boundedness whenever
the defining formula itself is bounded. -/
theorem predForm_bounded {K : Language} [K.ORing] {τ : Semiformula K ℕ 1}
    (hτ : ℬ[<, K].Closure τ) (p : PredFormula n) :
    ℬ[<, K].Closure (predForm τ p) := by
  induction p with
  | eq t u => exact .rel _ _
  | less t u => exact .rel _ _
  | pred t => exact hτ.rew (Rew.subst ![predTerm K t])
  | neg p ih => exact ih.neg
  | conj p q hp hq => exact hp.and hq
  | exLt t p ih =>
    exact Bounding.Closure.bexs (R := Semiformula.Operator.LT.lt)
      (by rfl) (Rew.positive_iff.mpr ⟨predTerm K t,rfl⟩) ih

/-- The forward translation uses the genuine unary relation symbol. -/
def toNative (p : PredFormula n) : Semiformula (Expanded 1) ℕ n :=
  predForm (Rewriting.emb (sourceAtom 1)) p

theorem toNative_bounded (p : PredFormula n) :
    ℬ[<, Expanded 1].Closure (toNative p) := by
  apply predForm_bounded
  exact .rel _ _

theorem toNative_eval (T : M → Prop) (p : PredFormula n) (b : Fin n → M) (a : ℕ → M) :
    (toNative p).Eval (s := expansion T) b a ↔ p.holds T b := by
  let _ := expansion T
  let _ : Tarski.Structure.ORing (Expanded 1) M :=
    expandedStructure_oring (k := 1) (fun v => T (v 0))
  exact predForm_holds (Rewriting.emb (sourceAtom 1)) p b a

/-- No function symbols were added. In particular this map cannot
replace a predicate query by a term or introduce a new parameter. -/
def ofTerm {k : ℕ} : ClosedSemiterm (Expanded k) n → Term n
  | .bvar i => .var i
  | .fvar x => x.elim
  | .func (.inl .zero) _ => .zero
  | .func (.inl .one) _ => .one
  | .func (.inl .add) v => .add (ofTerm (v 0)) (ofTerm (v 1))
  | .func (.inl .mul) v => .mul (ofTerm (v 0)) (ofTerm (v 1))
  | .func (.inr f) _ => nomatch f

theorem ofTerm_val {k : ℕ} (P : (Fin k → M) → Prop)
    (t : ClosedSemiterm (Expanded k) n) (b : Fin n → M) :
    (ofTerm t).val b = t.val (s := expandedStructure P) b Empty.elim := by
  induction t with
  | bvar i => rfl
  | fvar x => cases x
  | func f v ih =>
    rcases f with f | f
    · cases f with
      | zero | one => rfl
      | add => exact congrArg₂ (· + ·) (ih 0) (ih 1)
      | mul => exact congrArg₂ (· * ·) (ih 0) (ih 1)
    · exact nomatch f

private theorem of_rel {r : (Expanded 1).Rel k}
    (v : Fin k → ClosedSemiterm (Expanded 1) n) :
    ∃ p : PredFormula n, ∀ (V : Type) [ORingStructure V] (T : V → Prop) (b : Fin n → V),
      p.holds T b ↔ (Semiformula.rel r v).Eval (s := expansion T) b Empty.elim := by
  rcases r with r | r
  · cases r
    · refine ⟨.eq (ofTerm (v 0)) (ofTerm (v 1)),?_⟩
      intro V _ T b
      simp only [PredFormula.holds, ofTerm_val (k := 1) (fun w => T (w 0))]
      rfl
    · refine ⟨.less (ofTerm (v 0)) (ofTerm (v 1)),?_⟩
      intro V _ T b
      simp only [PredFormula.holds, ofTerm_val (k := 1) (fun w => T (w 0))]
      rfl
  · cases r
    refine ⟨.pred (ofTerm (v 0)),?_⟩
    intro V _ T b
    simp only [PredFormula.holds, ofTerm_val (k := 1) (fun w => T (w 0))]
    rfl

omit [ORingStructure M] in
private theorem envir_cons (x : M) (b : Fin n → M) :
    (Fin.cases x b : Fin (n+1) → M) = x :> b := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Reverse direction for the full native bounded grammar, including
both polarities of atoms, disjunction and bounded universals. -/
theorem of_closed {φ : Semisentence (Expanded 1) n}
    (hφ : ℬ[<, Expanded 1].Closure φ) :
    ∃ p : PredFormula n, ∀ (V : Type) [ORingStructure V] (T : V → Prop) (b : Fin n → V),
      p.holds T b ↔ φ.Eval (s := expansion T) b Empty.elim := by
  induction hφ with
  | verum n => exact ⟨.eq .zero .zero,by intro V _ T b; simp [PredFormula.holds]⟩
  | falsum n => exact ⟨.neg (.eq .zero .zero),by intro V _ T b; simp [PredFormula.holds]⟩
  | rel r v => exact of_rel (r := r) v
  | nrel r v =>
    obtain ⟨p,hp⟩ := of_rel (r := r) v
    exact ⟨.neg p,fun V _ T b => not_congr (hp V T b)⟩
  | and _ _ ih ih' =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ih'
    exact ⟨.conj p q,by intro V _ T b; simp [PredFormula.holds,hp,hq]⟩
  | or _ _ ih ih' =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ih'
    refine ⟨.neg (.conj (.neg p) (.neg q)),?_⟩
    intro V _ T b
    simp only [PredFormula.holds,hp,hq]
    simp
    tauto
  | @ball n R ψ t hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨s,rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨p,hp⟩ := ih
    refine ⟨.neg (.exLt (ofTerm s) (.neg p)),?_⟩
    intro V _ T b
    let _ := expansion T
    let _ : Tarski.Structure.ORing (Expanded 1) V :=
      expandedStructure_oring (k := 1) (fun v => T (v 0))
    change _ ↔ (Semiformula.ballLT s ψ).Eval b Empty.elim
    simp [PredFormula.holds,ofTerm_val (k := 1) (fun w => T (w 0)),hp,envir_cons]
  | @bexs n R ψ t hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨s,rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨p,hp⟩ := ih
    refine ⟨.exLt (ofTerm s) p,?_⟩
    intro V _ T b
    let _ := expansion T
    let _ : Tarski.Structure.ORing (Expanded 1) V :=
      expandedStructure_oring (k := 1) (fun v => T (v 0))
    change _ ↔ (Semiformula.bexsLT s ψ).Eval b Empty.elim
    simp [PredFormula.holds,ofTerm_val (k := 1) (fun w => T (w 0)),hp,envir_cons]

/-- Capture exactly the finitely many parameter slots below the free-variable
supremum, after the bound variables. The arbitrary fallback term can never
be used at an occurrence of a free variable of the input. -/
private def pack {K : Language} [K.Zero] (n m : ℕ) : Rew K ℕ n Empty (n+m) :=
  Rew.bind (fun i => #(i.castAdd m)) (fun j => if h : j < m then #(Fin.natAdd n ⟨j,h⟩) else .func Language.Zero.zero ![])

private theorem pack_eval {K : Language} [K.Zero] {V : Type} [Tarski.Structure K V]
    (φ : Semiformula K ℕ n) (b : Fin n → V) (a : ℕ → V) :
    ((pack n φ.fvSup) ▹ φ).Eval (Fin.append b (fun i : Fin φ.fvSup => a i.val)) Empty.elim ↔
      φ.Eval b a := by
  rw [Semiformula.eval_rew]
  have he : (Semiterm.val (Fin.append b (fun i : Fin φ.fvSup => a i.val)) Empty.elim ∘
      (pack (K := K) n φ.fvSup) ∘ Semiterm.bvar) = b := by
    funext i
    simp [pack,Fin.append_left]
  rw [he]
  apply Semiformula.eval_iff_of_funEqOn
  intro i hi
  have hi' := Semiformula.lt_fvSup_of_fvar? hi
  simp [pack,hi']
  exact Fin.append_right b (fun j : Fin φ.fvSup => a j.val) ⟨i,hi'⟩

/-- Every bounded Foundation formula, with *all* free parameters allowed,
has one portable representative independent of the model. -/
theorem of_native {φ : Semiformula (Expanded 1) ℕ n}
    (hφ : ℬ[<, Expanded 1].Closure φ) :
    ∃ p : PredFormula (n + φ.fvSup),
    ∀ (V : Type) [ORingStructure V] (T : V → Prop) (b : Fin n → V) (a : ℕ → V),
      p.holds T (Fin.append b (fun i : Fin φ.fvSup => a i.val)) ↔
        φ.Eval (s := expansion T) b a := by
  obtain ⟨p,hp⟩ := of_closed (hφ.rew (pack n φ.fvSup))
  refine ⟨p,?_⟩
  intro V _ T b a
  let _ := expansion T
  exact (hp V T _).trans (pack_eval φ b a)

/-- Semantic form of Foundation's actual `InductionScheme`. Unlike the
arithmetic-only eliminator, this applies in an expanded language. -/
theorem scheme_iff {K : Language} [K.ORing] [Tarski.Structure K M]
    [Tarski.Structure.ORing K M] (C : Semiformula K ℕ 1 → Prop) :
    M↓[K] ⊧* InductionScheme K C ↔
      ∀ φ, C φ → ∀ a : ℕ → M, φ.Eval ![0] a →
        (∀ x, φ.Eval ![x] a → φ.Eval ![x+1] a) → ∀ x, φ.Eval ![x] a := by
  rw [models_theory_iff]
  constructor
  · intro h φ hφ
    have h' := h _ ⟨φ,hφ,rfl⟩
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using h'
  · rintro h _ ⟨φ,hφ,rfl⟩
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using h φ hφ

/-- The designated induction slot comes first. Portable parameters become
actual free variables of a single native induction instance. -/
theorem to_induction_instance (p : PredFormula (n+1)) :
    ∃ φ : Semiformula (Expanded 1) ℕ 1, ℬ[<, Expanded 1].Closure φ ∧
      ∀ (V : Type) [ORingStructure V] (T : V → Prop) (x : V) (a : ℕ → V),
        φ.Eval (s := expansion T) ![x] a ↔ p.holds T (Fin.cases x (fun i => a i.val)) := by
  let w : Fin (n+1) → Semiterm (Expanded 1) ℕ 1 :=
    #0 :> (fun i : Fin n => Semiterm.fvar i.val)
  refine ⟨toNative p ⇜ w,(toNative_bounded p).rew (Rew.subst w),?_⟩
  intro V _ T x a
  rw [Semiformula.eval_substs, toNative_eval]
  have he : (Semiterm.val (s := expansion T) ![x] a ∘ w) =
      Fin.cases x (fun i : Fin n => a i.val) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [he]

/-- In the other direction, parameter packing gives `1 + k` slots, whereas
portable induction expects `k + 1`. Rename with both blocks explicit. -/
theorem of_induction_instance {φ : Semiformula (Expanded 1) ℕ 1}
    (hφ : ℬ[<, Expanded 1].Closure φ) :
    ∃ p : PredFormula (φ.fvSup + 1),
      ∀ (V : Type) [ORingStructure V] (T : V → Prop) (x : V) (a : ℕ → V),
        p.holds T (Fin.cases x (fun i => a i.val)) ↔ φ.Eval (s := expansion T) ![x] a := by
  obtain ⟨q,hq⟩ := of_native hφ
  let r : Fin (1 + φ.fvSup) → Fin (φ.fvSup+1) :=
    Fin.addCases (fun _ : Fin 1 => 0) (fun i : Fin φ.fvSup => i.succ)
  refine ⟨q.rename r,?_⟩
  intro V _ T x a
  let e := fun i : Fin φ.fvSup => a i.val
  have he : Fin.cases x e ∘ r = Fin.append ![x] e := by
    funext i
    cases i using Fin.addCases with
    | left j =>
      rw [Fin.append_left, show j = 0 from Subsingleton.elim _ _]
      simp only [Function.comp_apply, r, Fin.addCases_left]
      rfl
    | right j =>
      rw [Fin.append_right]
      simp only [Function.comp_apply, r, Fin.addCases_right]
      rfl
  rw [PredFormula.holds_rename, he]
  exact hq V T ![x] a

/-- Two-way transfer between the actual universally closed native scheme
and portable bounded induction on this same expansion and predicate. -/
theorem induction_iff (T : M → Prop) :
    (letI := expansion T
     M↓[Expanded 1] ⊧* InductionScheme (Expanded 1) ℬ[<, Expanded 1].Closure) ↔
      PredBoundedInduction T := by
  let _ := expansion T
  let _ : Tarski.Structure.ORing (Expanded 1) M :=
    expandedStructure_oring (k := 1) (fun v => T (v 0))
  rw [scheme_iff]
  constructor
  · intro h k p e
    obtain ⟨φ,hφ,hp⟩ := to_induction_instance p
    let a : ℕ → M := fun j => if hj : j < k then e ⟨j,hj⟩ else 0
    have ha : (fun i : Fin k => a i.val) = e := by funext i; simp [a]
    have hc (x : M) : φ.Eval ![x] a ↔ p.holds T (Fin.cases x e) := by
      rw [hp M T,ha]
    simp only [← hc]
    exact h φ hφ a
  · intro h φ hφ a
    obtain ⟨p,hp⟩ := of_induction_instance hφ
    simp only [← hp M T]
    exact h φ.fvSup p (fun i => a i.val)

/-- At level zero Foundation's prenex and broad hierarchies both give
exactly the same set of axioms, for either polarity. -/
theorem prenex_scheme_eq (Γ : Polarity) :
    InductionScheme (Expanded 1) (ℬ[<, Expanded 1].PrenexHierarchy Γ 0) =
    InductionScheme (Expanded 1) ℬ[<, Expanded 1].Closure :=
  congrArg _ (funext fun _ => propext Bounding.PrenexHierarchy.zero_iff_bounded)

theorem broad_scheme_eq (Γ : Polarity) :
    InductionScheme (Expanded 1) (ℬ[<, Expanded 1].Hierarchy Γ 0) =
    InductionScheme (Expanded 1) ℬ[<, Expanded 1].Closure :=
  congrArg _ (funext fun _ => propext Bounding.Hierarchy.zero_iff_bounded)

end TruthLib.Arithmetic.BoundedPredicate
