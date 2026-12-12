import TruthLib.Arithmetic.LocalCoding
import TruthLib.Arithmetic.BoundedPredicate

/-!
# Initial-segment coding and Foundation's bounded induction scheme

No formula, amenability, or regularity assumption is placed on the predicate.
This PA formulation of the classical coding criterion is about **standard**
bounded formulas, with arbitrary model elements as parameters and bounds.
See Enayat–Pakhomov (2019), Lemma 4.2, and Enayat (2024), §2.1.1 for the
mathematical background. No lowering of the base theory is claimed here.
-/

namespace TruthLib.Arithmetic.LocalCoding

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PredicateLanguage BoundedPredicate DefinedPredicate

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : ℕ}

/-- Native formulation. Quantification over segment lengths is internal to
the underlying model; the scheme quantifies over standard formula trees. -/
theorem coded_iff_native_induction (T : M → Prop) :
    LocallyCoded T ↔
      (letI := expansion T
       M↓[Expanded 1] ⊧* InductionScheme (Expanded 1) ℬ[<, Expanded 1].Closure) :=
  (coded_iff_bounded_induction T).trans (induction_iff T).symm

/-- Bounded normalization entails uniqueness; it does not strengthen the
hypothesis on T. Uses the actual Σ₀ family in the expanded language. -/
theorem native_induction_iff_unique_tables (T : M → Prop) :
    (letI := expansion T
     M↓[Expanded 1] ⊧* InductionScheme (Expanded 1) (ℬ[<, Expanded 1].PrenexHierarchy 𝚺 0)) ↔
    ∀ b : M, ∃! d : M, Table T b d := by
  rw [prenex_scheme_eq, ← coded_iff_native_induction]
  refine ⟨fun h => table_unique h, ?_⟩
  intro h b
  obtain ⟨d,hd,_⟩ := h b
  exact ⟨d,hd.2⟩

/-- One predicate-use bound works over the entire parameter box. Only
variables occurring in the formula must be bounded: unused free slots may
have arbitrary, even unbounded, values. Neither predicate needs induction. -/
theorem native_query_bound {φ : Semiformula (Expanded 1) ℕ n}
    (hφ : ℬ[<, Expanded 1].Closure φ) (B : M) :
    ∃ R : M, ∀ T U : M → Prop, (∀ i < R, T i ↔ U i) →
      ∀ (b : Fin n → M) (a : ℕ → M), (∀ i, b i ≤ B) →
        (∀ i, φ.FVar? i → a i ≤ B) →
        (φ.Eval (s := expansion T) b a ↔ φ.Eval (s := expansion U) b a) := by
  obtain ⟨p,hp⟩ := of_native hφ
  obtain ⟨r,hr⟩ := query_bound p B
  refine ⟨r,?_⟩
  intro T U h b a hb ha
  classical
  let v := fun i => if φ.FVar? i then a i else B
  have hv (P : M → Prop) :
      φ.Eval (s := expansion P) b a ↔ φ.Eval (s := expansion P) b v := by
    apply Semiformula.eval_iff_of_funEqOn
    intro i hi
    simp [v,hi]
  rw [hv T,hv U,← hp M T,← hp M U]
  apply hr T U h
  intro i
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left]; exact hb j
  | right j =>
    rw [Fin.append_right]
    dsimp only [v]
    split
    · exact ha _ ‹_›
    · exact le_rfl

/-- Equality of the bounded tables suffices. Values beyond the endpoint
are irrelevant and the same endpoint works for all predicates. -/
theorem native_table_locality {φ : Semiformula (Expanded 1) ℕ n}
    (hφ : ℬ[<, Expanded 1].Closure φ) (B : M) :
    ∃ R : M, ∀ (T : M → Prop) (d : M), Table T R d →
      ∀ (b : Fin n → M) (a : ℕ → M), (∀ i, b i ≤ B) →
        (∀ i, φ.FVar? i → a i ≤ B) →
        (φ.Eval (s := expansion T) b a ↔
          φ.Eval (s := expansion (fun i => i ∈ d)) b a) := by
  obtain ⟨r,hr⟩ := native_query_bound hφ B
  exact ⟨r, fun T d hd => hr T (fun i => i ∈ d) (fun i hi => (hd.2 i hi).symm)⟩

/-- Replacing the extra predicate by membership in a number gives a single
purely arithmetic bounded formula. The first unused free slot carries the
number. The formula is chosen before the structure and the assignment. -/
theorem arithmetic_bit_replacement {φ : Semiformula (Expanded 1) ℕ n}
    (hφ : ℬ[<, Expanded 1].Closure φ) :
    ∃ ψ : ArithmeticSemiformula ℕ n, ℬ[<, ℒₒᵣ].Closure ψ ∧
      ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (d : V) (b : Fin n → V) (a : ℕ → V),
        φ.Eval (s := expansion (fun i => i ∈ d)) b a ↔
          ψ.Eval b (Function.update a φ.fvSup d) := by
  obtain ⟨p,hp⟩ := of_native hφ
  let τ : Semiformula ℒₒᵣ ℕ 1 :=
    (Rewriting.emb bitDef.val) ⇜ ![#0,Semiterm.fvar φ.fvSup]
  have hτ : ℬ[<, ℒₒᵣ].Closure τ := by
    apply Bounding.Closure.rew (Rew.subst ![#0,Semiterm.fvar φ.fvSup])
    exact (Bounding.Hierarchy.zero_iff_bounded.mp bitDef.sigma_prop).rew Rew.emb
  let w : Fin (n + φ.fvSup) → Semiterm ℒₒᵣ ℕ n :=
    Fin.append Semiterm.bvar (fun j => Semiterm.fvar j.val)
  refine ⟨predForm τ p ⇜ w,(predForm_bounded hτ p).rew (Rew.subst w),?_⟩
  intro V _ _ d b a
  have hbit : (fun x : V => τ.Eval ![x] (Function.update a φ.fvSup d)) = (fun x => x ∈ d) := by
    funext x
    apply propext
    simp [τ,Semiformula.eval_substs,Matrix.comp_vecCons'']
  have hv : Semiterm.val b (Function.update a φ.fvSup d) ∘ w =
      Fin.append b (fun j : Fin φ.fvSup => a j.val) := by
    funext i
    cases i using Fin.addCases with
    | left j => simp [w,Fin.append_left]
    | right j =>
      rw [Function.comp_apply, show w (Fin.natAdd n j) = Semiterm.fvar j.val from
        Fin.append_right Semiterm.bvar (fun i => Semiterm.fvar i.val) j, Fin.append_right]
      simp [Function.update_of_ne j.isLt.ne]
  rw [Semiformula.eval_substs,hv,predForm_holds,hbit]
  exact (hp V _ b a).symm

/-- A concrete use of the two bridges: one pure arithmetic bounded formula,
and on each parameter box one canonical number, suffice for *all* instances
of the native bounded formula on that box. The bound R precedes T. -/
theorem native_arithmetic_localization {φ : Semiformula (Expanded 1) ℕ n}
    (hφ : ℬ[<, Expanded 1].Closure φ) :
    ∃ ψ : ArithmeticSemiformula ℕ n, ℬ[<, ℒₒᵣ].Closure ψ ∧
      ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (B : V), ∃ R : V, ∀ T : V → Prop,
        (letI := expansion T
         V↓[Expanded 1] ⊧* InductionScheme (Expanded 1) ℬ[<, Expanded 1].Closure) →
          ∃! d : V, Table T R d ∧
            ∀ (b : Fin n → V) (a : ℕ → V), (∀ i, b i ≤ B) →
              (∀ i, φ.FVar? i → a i ≤ B) →
              (φ.Eval (s := expansion T) b a ↔ ψ.Eval b (Function.update a φ.fvSup d)) := by
  obtain ⟨ψ,hψ,he⟩ := arithmetic_bit_replacement hφ
  refine ⟨ψ,hψ,?_⟩
  intro V _ _ B
  obtain ⟨R,hR⟩ := native_table_locality hφ B
  refine ⟨R,?_⟩
  intro T hI
  obtain ⟨d,hd,hu⟩ := table_unique ((coded_iff_native_induction T).mpr hI) R
  exact ⟨d,⟨hd,fun b a hb ha => (hR T d hd b a hb ha).trans (he V d b a)⟩,
    fun _ hx => hu _ hx.1⟩

end TruthLib.Arithmetic.LocalCoding
