import TruthLib.PAInductionTruth
import TruthLib.ModernSequentSoundness
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration

namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PAInductionTruth (TraceInduction)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem trace_of_arithmetic_function {T : M → Prop} (ind : TraceInduction T)
    (f : M → M) [𝚺ᴬ₁-Function₁ f] (n : M)
    (zero : T (f 0)) (step : ∀ i < n, T (f i) → T (f (i+1))) :
    T (f n) := by
  obtain ⟨w, hw, hv⟩ := sigmaOne_skolem_vec
    (R := fun x y : M => y = f x) (by definability) (l := n+1)
    (fun x _ => ⟨f x,rfl⟩)
  have hn : n < len w := by simp [hw]
  rw [← hv n (by simp)]
  apply ind w (lt_of_le_of_lt zero_le hn) _ _ n hn
  · rw [hv 0 (by simp)]
    exact zero
  · intro i hi ht
    have hi' : i < n := by exact (add_lt_add_iff_right (1 : M)).mp (by simpa [hw] using hi)
    rw [hv (i+1) (by simpa [hw] using hi)]
    exact step i hi' (by rwa [← hv i (lt_trans hi' (by simp))])

private theorem suffix_sentences {ps : M}
    (hp : ∀ i < len ps, (ℒₒᵣ).IsSentence ps.[i]) :
    ∀ k ≤ len ps, (ℒₒᵣ).IsSentence (qqDisj (takeLast ps k)) := by
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    intro hk
    rw [takeLast_succ_of_lt (lt_iff_succ_le.mpr hk), qqDisj_cons]
    exact Language.IsSemisentence.or_iff.mpr
      ⟨hp _ ((tsub_lt_iff_left hk).mpr (by simp)), ih (le_trans (by simp) hk)⟩

/-- Exact internal disjunction truth using just the positive coded trace induction
needed for PA induction axioms. The backward scan needs no induction for a
negated truth predicate. Both arithmetic tables are uniform in the input code. -/
theorem qqDisj_truth {T : M → Prop} (ind : TraceInduction T)
    (bot : ¬ T (^⊥ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    (ps : M) (hp : ∀ i < len ps, (ℒₒᵣ).IsSentence ps.[i]) : T (^⋁ ps) ↔ ∃ i < len ps, T ps.[i] := by
  constructor
  · intro htrue
    by_contra hn
    let f := fun i : M => qqDisj (takeLast ps (len ps - i))
    have : 𝚺ᴬ₁-Function₁ f := by dsimp [f]; definability
    have base : T (f 0) := by simpa [f] using htrue
    have finish := trace_of_arithmetic_function ind f (len ps) base (by
      intro i hi ht
      have e : len ps - i = len ps - (i+1) + 1 := by
        rw [← Arithmetic.sub_sub, sub_add_self_of_le
          (le_tsub_of_add_le_left (by simpa [add_comm] using (lt_iff_succ_le.mp hi)))]
      have hlt : len ps - (i+1) < len ps := by
        exact (tsub_lt_iff_left (lt_iff_succ_le.mp hi)).mpr (by simp)
      have step := takeLast_succ_of_lt (v := ps) hlt
      dsimp [f] at ht ⊢
      rw [e, step, qqDisj_cons, orT (hp _ ((tsub_lt_iff_left (lt_iff_succ_le.mp hlt)).mpr (by simp)))
        (suffix_sentences hp _ hlt.le)] at ht
      rcases ht with ht | ht
      · exact (hn ⟨_, (tsub_lt_iff_left (lt_iff_succ_le.mp hlt)).mpr (by simp), ht⟩).elim
      · exact ht)
    exact bot (by simpa [f] using finish)
  · rintro ⟨i,hi,hTi⟩
    let n := len ps - (i+1)
    have en : n + (i+1) = len ps := sub_add_self_of_le (lt_iff_succ_le.mp hi)
    have eidx : len ps - (n+1) = i := by
      rw [← en, show n+(i+1) = i+(n+1) by ac_rfl]
      simp
    let f := fun k : M => qqDisj (takeLast ps (n+1+k))
    have : 𝚺ᴬ₁-Function₁ f := by dsimp [f]; definability
    have hnl : n < len ps := by
      rw [← en]
      exact lt_add_of_pos_right _ (by simp)
    have base : T (f 0) := by
      dsimp [f]
      rw [add_zero, takeLast_succ_of_lt hnl, qqDisj_cons, eidx, orT (hp _ hi) (suffix_sentences hp _ hnl.le)]
      exact Or.inl hTi
    have finish := trace_of_arithmetic_function ind f i base (by
      intro j hj ht
      have hlt : n+1+j < len ps := by
        rw [← en, show n+(i+1) = n+1+i by ac_rfl]
        exact add_lt_add_right hj _
      dsimp [f] at ht ⊢
      rw [← add_assoc, takeLast_succ_of_lt hlt, qqDisj_cons,
        orT (hp _ ((tsub_lt_iff_left (lt_iff_succ_le.mp hlt)).mpr (by simp)))
          (suffix_sentences hp _ hlt.le)]
      exact Or.inr ht)
    have ee : n+1+i = len ps := by rw [← en]; ac_rfl
    simpa [f, ee] using finish

/-- Enumerate a coded sequent by scanning its numerical bound. Absent
entries are padded by falsum; present entries are closed by assignment. -/
noncomputable def assignedEntry (s f i : M) : M := by
  classical
  exact if i ∈ s then fvAssign f i else ^⊥

instance : 𝚺ᴬ₁-Function₃ (assignedEntry : M → M → M → M) := by
  apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 4 → M => (v 3 ∈ v 1 ∧ v 0 = fvAssign (v 2) (v 3)) ∨
      (v 3 ∉ v 1 ∧ v 0 = ^⊥))
  · definability
  · intro v
    by_cases h : v 3 ∈ v 1 <;> simp [assignedEntry, h]

/-- An actual arithmetic table of the closed instances for one assignment. -/
theorem assigned_sequent_vector (s f : M) :
    ∃ ps, len ps = s ∧ ∀ i < s, ps.[i] = assignedEntry s f i := by
  exact sigmaOne_skolem_vec (R := fun i y : M => y = assignedEntry s f i)
    (by definability) (fun x _ => ⟨_,rfl⟩)

/-- Sequent reading via a single code at each assignment. The input vector is
the bounded arithmetic enumeration above, not an external finite list. -/
theorem assigned_sequent_truth {T : M → Prop} (ind : TraceInduction T)
    (bot : ¬ T (^⊥ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    {s f ps : M} (hs : IsFormulaSet ℒₒᵣ s)
    (hl : len ps = s) (he : ∀ i < s, ps.[i] = assignedEntry s f i) :
    T (^⋁ ps) ↔ SeqSat (fun q e => T (fvAssign e q)) s f := by
  have hp : ∀ i < len ps, (ℒₒᵣ).IsSentence ps.[i] := by
    intro i hi
    rw [he i (hl ▸ hi)]
    by_cases h : i ∈ s
    · simpa [assignedEntry, h] using PAAssignmentClosure.fvAssign_closes f (hs i h)
    · simp [assignedEntry, h]
  rw [qqDisj_truth ind bot orT ps hp, hl]
  constructor
  · rintro ⟨i,hi,ht⟩
    rw [he i hi] at ht
    by_cases h : i ∈ s
    · exact ⟨i,h,by simpa [assignedEntry,h] using ht⟩
    · exact False.elim (bot (by simpa [assignedEntry,h] using ht))
  · rintro ⟨i,hi,ht⟩
    have hil := lt_of_mem hi
    exact ⟨i,hil,by simpa [he i hil, assignedEntry,hi] using ht⟩


/-- Syntactic assignment commutes with the entire coded disjunction, not
just with a standard finite list or up to equivalence. -/
theorem fvAssign_qqDisj_of_vectors (f : M) :
    ∀ (ps qs : M), (∀ i < len ps, IsFormula ℒₒᵣ ps.[i]) →
      len qs = len ps → (∀ i < len ps, qs.[i] = fvAssign f ps.[i]) →
      fvAssign f (^⋁ ps) = ^⋁ qs := by
  intro ps
  induction ps using adjoin_ISigma1.pi1_succ_induction
  · definability
  case nil =>
    intro qs hps hlen hq
    have eq : qs = 0 := by simpa using hlen
    simp [eq]
  case adjoin p ps ih =>
    intro qs hp hlen hq
    rcases nil_or_adjoin qs with rfl | ⟨q,qs,rfl⟩
    · simp at hlen
    · have qeq : q = fvAssign f p := by simpa using hq 0 (by simp)
      have pt : IsFormula ℒₒᵣ p := by simpa using hp 0 (by simp)
      have hps : ∀ j < len ps, IsFormula ℒₒᵣ ps.[j] :=
        fun j hj => by simpa using hp (j+1) (by simpa)
      have openDisj : IsUFormula ℒₒᵣ (^⋁ ps) := by
        exact ((qqDisj_semiformula (n := (0 : M))).mpr hps).isUFormula
      have e := ih qs hps (by simpa using hlen) (fun i hi => by
        simpa using hq (i+1) (by simpa))
      simp only [qqDisj_cons, fvAssign_or pt.isUFormula openDisj, e, qeq]


/-- A canonical arithmetical enumeration of a coded sequent padded by falsum. -/
noncomputable def openEntry (s i : M) : M := by
  classical
  exact if i ∈ s then i else ^⊥

instance : 𝚺ᴬ₁-Function₂ (openEntry : M → M → M) := by
  apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 3 → M => (v 2 ∈ v 1 ∧ v 0 = v 2) ∨
      (v 2 ∉ v 1 ∧ v 0 = ^⊥))
  · definability
  · intro v
    by_cases h : v 2 ∈ v 1 <;> simp [openEntry, h]

private theorem exists_openVector (s : M) : ∃ ps, len ps = s ∧ ∀ i < s, ps.[i] = openEntry s i :=
  sigmaOne_skolem_vec (R := fun i y : M => y = openEntry s i)
    (by definability) (fun x _ => ⟨_,rfl⟩)

noncomputable def openVector (s : M) : M := (exists_openVector s).choose

theorem openVector_spec (s : M) : len (openVector s) = s ∧ ∀ i < s, (openVector s).[i] = openEntry s i :=
  (exists_openVector s).choose_spec

instance : 𝚺ᴬ₁-Function₁ (openVector : M → M) := by
  apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 2 → M => len (v 0) = v 1 ∧ ∀ i < v 1, (v 0).[i] = openEntry (v 1) i)
  · definability
  · intro v
    constructor
    · intro eq
      change v 0 = openVector (v 1) at eq
      rw [eq]
      exact openVector_spec (v 1)
    · rintro ⟨hl,hnt⟩
      have h := openVector_spec (v 1)
      exact nth_ext' (v 1) hl h.1 (fun i hi => (hnt i hi).trans (h.2 i hi).symm)

noncomputable def openSequentCode (s : M) : M := qqDisj (openVector s)

instance : 𝚺ᴬ₁-Function₁ (openSequentCode : M → M) := by unfold openSequentCode; definability

theorem openSequentCode_isFormula {s : M} (hs : IsFormulaSet ℒₒᵣ s) :
    IsFormula ℒₒᵣ (openSequentCode s) := by
  unfold openSequentCode
  apply qqDisj_semiformula.mpr
  intro i hi
  have hi' := (openVector_spec s).1 ▸ hi
  rw [(openVector_spec s).2 i hi']
  by_cases h : i ∈ s
  · simpa [openEntry,h] using hs i h
  · simp [openEntry,h]

/-- Truth of the *same open code* after any assignment is the existential
sequent reading, uniformly for arbitrary internal sequents. -/
theorem openSequentCode_truth {T : M → Prop} (ind : TraceInduction T)
    (bot : ¬ T (^⊥ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    {s : M} (hs : IsFormulaSet ℒₒᵣ s) (f : M) :
    T (fvAssign f (openSequentCode s)) ↔ SeqSat (fun q e => T (fvAssign e q)) s f := by
  have hf : ∀ i < len (openVector s), IsFormula ℒₒᵣ (openVector s).[i] := by
    exact qqDisj_semiformula.mp (openSequentCode_isFormula hs)
  obtain ⟨ps, hl, he⟩ := assigned_sequent_vector s f
  have hlen : len ps = len (openVector s) := hl.trans (openVector_spec s).1.symm
  have hn : ∀ i < len (openVector s), ps.[i] = fvAssign f (openVector s).[i] := by
    intro i hi
    have hi' := (openVector_spec s).1 ▸ hi
    rw [he i hi', (openVector_spec s).2 i hi']
    by_cases hh : i ∈ s <;> simp [assignedEntry,openEntry,hh]
  rw [openSequentCode, fvAssign_qqDisj_of_vectors f _ _ hf hlen hn]
  exact assigned_sequent_truth ind bot orT hs hl he

end TruthLib.FirstOrderReflection
