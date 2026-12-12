import TruthLib.ModernFiniteDisjunction
import TruthLib.ModernBoundedPrefix

namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PAInductionTruth (TraceInduction)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Arithmetic comprehension of an internally finite vector; used for code
tables, never for truth values. -/
private theorem tab_spec_exists (F : M → M → M) [𝚺ᴬ₁-Function₂ F] (x l : M) :
    ∃ v, len v = l ∧ ∀ i < l, v.[i] = F x i :=
  sigmaOne_skolem_vec (R := fun i y : M => y = F x i)
    (by definability) (fun i _ => ⟨_,rfl⟩)

noncomputable def tabCode (F : M → M → M) [𝚺ᴬ₁-Function₂ F] (x l : M) : M :=
  Classical.choose (tab_spec_exists F x l)

theorem tabCode_spec (F : M → M → M) [𝚺ᴬ₁-Function₂ F] (x l : M) :
    len (tabCode F x l) = l ∧ ∀ i < l, (tabCode F x l).[i] = F x i :=
  Classical.choose_spec (tab_spec_exists F x l)

instance tabCode.definable (F : M → M → M) [𝚺ᴬ₁-Function₂ F] :
    𝚺ᴬ₁-Function₂ (tabCode F) := by
  apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 3 → M =>
      len (v 0) = v 2 ∧ ∀ i < v 2, (v 0).[i] = F (v 1) i)
  · definability
  · intro v
    have h := tabCode_spec F (v 1) (v 2)
    constructor
    · intro eq
      change v 0 = tabCode F (v 1) (v 2) at eq
      rw [eq]
      exact h
    · intro hv
      apply nth_ext' (v 2) hv.1 h.1
      intro i hi
      exact (hv.2 i hi).trans (h.2 i hi).symm

/-- The actual code for a bounded universal scan over arbitrary arithmetically
uniform sentence codes. It is constructed without querying the truth predicate. -/
noncomputable def boxCode (F : M → M → M) [𝚺ᴬ₁-Function₂ F] (x l : M) : M :=
  let G := fun x i : M => neg ℒₒᵣ (F x i)
  haveI : 𝚺ᴬ₁-Function₂ G := by dsimp [G]; definability
  neg ℒₒᵣ (qqDisj (tabCode G x l))

theorem boxCode_truth {T : M → Prop} (ind : TraceInduction T)
    (bot : ¬ T (^⊥ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (F : M → M → M) [𝚺ᴬ₁-Function₂ F] (x l : M)
    (sent : ∀ i < l, (ℒₒᵣ).IsSentence (F x i)) :
    T (boxCode F x l) ↔ ∀ i < l, T (F x i) := by
  classical
  let G := fun x i : M => neg ℒₒᵣ (F x i)
  have : 𝚺ᴬ₁-Function₂ G := by dsimp [G]; definability
  let ps := tabCode G x l
  obtain ⟨hl, hv⟩ := tabCode_spec G x l
  have hs : ∀ i < len ps, (ℒₒᵣ).IsSentence ps.[i] := by
    intro i hi
    have hi' : i < l := by simpa [ps, hl] using hi
    change (ℒₒᵣ).IsSentence (tabCode G x l).[i]
    rw [hv i hi']
    exact Language.IsSemisentence.neg_iff.mpr (sent i hi')
  have ht : ∀ k ≤ len ps, (ℒₒᵣ).IsSentence (qqDisj (takeLast ps k)) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ k ih =>
      intro hk
      rw [takeLast_succ_of_lt (lt_iff_succ_le.mpr hk), qqDisj_cons]
      exact Language.IsSemisentence.or_iff.mpr
        ⟨hs _ ((tsub_lt_iff_left hk).mpr (by simp)), ih (le_trans (by simp) hk)⟩
  have hd : (ℒₒᵣ).IsSentence (qqDisj ps) := by simpa using ht _ le_rfl
  change T (neg ℒₒᵣ (qqDisj ps)) ↔ _
  rw [negT hd, qqDisj_truth ind bot orT ps hs, show len ps = l from hl]
  simp only [not_exists, not_and]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  change (¬T (tabCode G x l).[i]) ↔ T (F x i)
  rw [hv i hi, show G x i = neg ℒₒᵣ (F x i) from rfl, negT (sent i hi), not_not]


instance boxCode.definable (F : M → M → M) [𝚺ᴬ₁-Function₂ F] :
    𝚺ᴬ₁-Function₂ (boxCode F) := by
  unfold boxCode
  definability

/-- Every entry of the arithmetical truth table is given by a closed
sentence; ill-scoped formula/assignment pairs may be padded with verum. -/
structure ArithmeticReader (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] where
  code : M → M → M
  defCode : 𝚺ᴬ₁-Function₂ code
  legal : ∀ p e, (ℒₒᵣ).IsSentence (code p e)

attribute [instance] ArithmeticReader.defCode

variable (A : ArithmeticReader M)

/-- Parameters of the inner scan are b, original matrix p, total arity m,
number of already closed slots k, and suffix e. -/
noncomputable def extensionEntry (x w : M) : M := by
  classical
  exact if BoundedAssignment x.[0] x.[2] w ∧ ExtendsBy x.[2+1] x.[2+1+1] w
    then A.code x.[1] w else ^⊤

instance : 𝚺ᴬ₁-Function₂ (extensionEntry A) := by
  apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 3 → M =>
      (BoundedAssignment (v 1).[0] (v 1).[2] (v 2) ∧ ExtendsBy (v 1).[2+1] (v 1).[2+1+1] (v 2)) ∧
         v 0 = A.code (v 1).[1] (v 2) ∨
      ¬(BoundedAssignment (v 1).[0] (v 1).[2] (v 2) ∧ ExtendsBy (v 1).[2+1] (v 1).[2+1+1] (v 2)) ∧
         v 0 = ^⊤)
  · unfold BoundedAssignment ExtendsBy
    definability
  · intro v
    by_cases h : BoundedAssignment (v 1).[0] (v 1).[2] (v 2) ∧ ExtendsBy (v 1).[2+1] (v 1).[2+1+1] (v 2) <;>
      simp [extensionEntry, h]

noncomputable def extensionPacked (x : M) : M :=
  boxCode (extensionEntry A) x (repeatVec x.[0] x.[2] + 1)

instance : 𝚺ᴬ₁-Function₁ (extensionPacked A) := by unfold extensionPacked; definability

noncomputable def extensionBox (b p m k e : M) : M :=
  extensionPacked A (?[b,p,m,k,e] : M)

theorem extensionBox_truth {T : M → Prop} (ind : TraceInduction T)
    (top : T (^⊤ : M)) (bot : ¬T (^⊥ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (b p m k e : M) :
    T (extensionBox A b p m k e) ↔
      ∀ w ≤ repeatVec b m, BoundedAssignment b m w → ExtendsBy k e w → T (A.code p w) := by
  classical
  unfold extensionBox extensionPacked
  simp only [nth_adjoin_zero, nth_adjoin_two, nth_adjoin_one]
  rw [boxCode_truth ind bot orT negT]
  · simp only [extensionEntry, nth_adjoin_zero, nth_adjoin_one, nth_adjoin_two, nth_adjoin_succ, lt_iff_succ_le,
      add_le_add_iff_right]
    apply forall_congr'
    intro w
    apply imp_congr_right
    intro _
    by_cases h : BoundedAssignment b m w ∧ ExtendsBy k e w
    · simp [h]
    · simp only [h, ite_false, top, true_iff]
      exact fun hw he => (h ⟨hw,he⟩).elim
  · intro i _
    unfold extensionEntry
    split
    · exact A.legal _ _
    · simp


end TruthLib.FirstOrderReflection
