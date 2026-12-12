import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Iteration
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Coding
import Foundation.FirstOrder.Arithmetic.Schemata

/-! # Internal arithmetic induction-axiom recognition (old Foundation track) -/
namespace PropSnd.Hilbert.PAInductionRecognizer
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗜𝚺₁]

private def t0 : SyntacticSemiterm ℒₒᵣ 0 := ‘0’
private def tnext : SyntacticSemiterm ℒₒᵣ 1 := ‘#0 + 1’

noncomputable def indBody (k : M) : M :=
  imp ℒₒᵣ (substs1 ℒₒᵣ ⌜t0⌝ k)
    (imp ℒₒᵣ (qqAll (imp ℒₒᵣ k (substs1 ℒₒᵣ ⌜tnext⌝ k))) (qqAll k))

noncomputable def indBodyGraph : 𝚺₁.Semisentence 2 := .mkSigma
  “y k. ∃ a, !(substs1Graph ℒₒᵣ) a ↑(Encodable.encode t0) k ∧
    ∃ s1, !(substs1Graph ℒₒᵣ) s1 ↑(Encodable.encode tnext) k ∧
    ∃ i1, !(impGraph ℒₒᵣ) i1 k s1 ∧
    ∃ qa1, !qqAllDef qa1 i1 ∧
    ∃ qak, !qqAllDef qak k ∧
    ∃ i2, !(impGraph ℒₒᵣ) i2 qa1 qak ∧
    !(impGraph ℒₒᵣ) y a i2”

instance indBody_defined : 𝚺₁-Function₁ (indBody : M → M) via indBodyGraph :=
  .mk fun v ↦ by simp [indBodyGraph, indBody, Semiterm.quote_eq_encode, numeral_eq_natCast]

theorem le_indBody (k : M) : k ≤ indBody k := by
  unfold indBody
  apply le_trans (b := qqAll k)
  · exact (lt_forall _).le
  · exact (lt_or_right _ _ |>.trans (lt_or_right _ _)).le

private def allsBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y p. y = p”
  succ := .mkSigma “y prev i p. !qqAllDef y prev”

private noncomputable def allsConstruction : PR.Construction M allsBlueprint where
  zero := fun a => a 0
  succ := fun _ _ p => qqAll p
  zero_defined := .mk fun _ => by simp [allsBlueprint]
  succ_defined := .mk fun _ => by simp [allsBlueprint]

noncomputable def allPrefix (b m : M) : M := allsConstruction.result ![b] m
def allPrefixGraph : 𝚺₁.Semisentence 3 := allsBlueprint.resultDef.rew (Rew.subst ![#0,#2,#1])

instance allPrefix_defined : 𝚺₁-Function₂ (allPrefix : M → M → M) via allPrefixGraph :=
  .mk fun v => by simp [allPrefix, allPrefixGraph, allsConstruction.result_defined_iff, Matrix.constant_eq_singleton]

@[simp] theorem allPrefix_zero (b : M) : allPrefix b 0 = b := by simp [allPrefix, allsConstruction]
@[simp] theorem allPrefix_succ (b m : M) : allPrefix b (m+1) = qqAll (allPrefix b m) := by
  simp [allPrefix, allsConstruction]

instance allPrefix_definable : 𝚺₁-Function₂ (allPrefix : M → M → M) :=
  allPrefix_defined.to_definable

private def fvBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 0”
  succ := .mkSigma “y v i. ∃ x, !qqFvarDef x i ∧ !concatDef y v x”

private noncomputable def fvConstruction : PR.Construction M fvBlueprint where
  zero := fun _ => 0
  succ := fun _ i v => concat v (^&i)
  zero_defined := .mk fun _ => by simp [fvBlueprint]
  succ_defined := .mk fun _ => by simp [fvBlueprint]

noncomputable def fvarVec (m : M) : M := fvConstruction.result ![] m
def fvarVecGraph : 𝚺₁.Semisentence 2 := fvBlueprint.resultDef

instance fvarVec_defined : 𝚺₁-Function₁ (fvarVec : M → M) via fvarVecGraph :=
  .mk fun v => by simp [fvarVec, fvarVecGraph, fvConstruction.result_defined_iff]; rfl

instance fvarVec_definable : 𝚺₁-Function₁ (fvarVec : M → M) :=
  fvarVec_defined.to_definable

@[simp] theorem fvarVec_zero : fvarVec (0 : M) = 0 := by simp [fvarVec, fvConstruction]
@[simp] theorem fvarVec_succ (m : M) : fvarVec (m + 1) = concat (fvarVec m) (^&m) := by
  simp [fvarVec, fvConstruction]

/-- Bounded search over the prefix length, its stripped body, and the induction
matrix. The free slots in the stripped body are indexed in the order used by
Foundation's `fixitr`. -/
def Recognizes (p : M) : Prop :=
  ∃ m ≤ p, ∃ b ≤ p, p = allPrefix b m ∧ IsUFormula ℒₒᵣ b ∧
    shift ℒₒᵣ b = b ∧ bv ℒₒᵣ b = m ∧ ∃ k ≤ subst ℒₒᵣ (fvarVec m) b,
      IsSemiformula ℒₒᵣ 1 k ∧ subst ℒₒᵣ (fvarVec m) b = indBody k

noncomputable def recognizesFormula : 𝚫₁.Semisentence 1 := .mkDelta
  (.mkSigma “p.
    ∃ m < p + 1, ∃ b < p + 1,
      !allPrefixGraph p b m ∧ !(isUFormula ℒₒᵣ).sigma b
      ∧ !(shiftGraph ℒₒᵣ) b b ∧ !(bvGraph ℒₒᵣ) m b
      ∧ ∃ fv, !fvarVecGraph fv m ∧ ∃ s, !(substsGraph ℒₒᵣ) s fv b
        ∧ ∃ k < s + 1, !(isSemiformula ℒₒᵣ).sigma 1 k ∧ !indBodyGraph s k”)
  (.mkPi “p.
    ∃ m < p + 1, ∃ b < p + 1,
      (∀ y, !allPrefixGraph y b m → y = p) ∧ !(isUFormula ℒₒᵣ).pi b
      ∧ (∀ y, !(shiftGraph ℒₒᵣ) y b → y = b)
      ∧ (∀ y, !(bvGraph ℒₒᵣ) y b → y = m)
      ∧ ∀ fv, !fvarVecGraph fv m → ∀ s, !(substsGraph ℒₒᵣ) s fv b
        → ∃ k < s + 1, !(isSemiformula ℒₒᵣ).pi 1 k ∧
          ∀ ib, !indBodyGraph ib k → s = ib”)

instance recognizes_defined :
    𝚫₁-Predicate (Recognizes : M → Prop) via recognizesFormula := .mk
  ⟨fun v ↦ by
      simp [recognizesFormula, HierarchySymbol.Semiformula.val_sigma,
        allPrefix_defined.iff, fvarVec_defined.iff, indBody_defined.iff,
        recognizesFormula, lt_succ_iff_le, eq_comm],
    fun v ↦ by
      simp [recognizesFormula, HierarchySymbol.Semiformula.val_sigma,
        allPrefix_defined.iff, fvarVec_defined.iff, indBody_defined.iff,
        Recognizes, lt_succ_iff_le, eq_comm]⟩

theorem indBody_quote (γ : SyntacticSemiformula ℒₒᵣ 1) :
    indBody (⌜γ⌝ : M) = (⌜succInd γ⌝ : M) := by
  have e : (⌜succInd γ⌝ : Bootstrapping.Semiformula M ℒₒᵣ 0) =
      ⌜γ ⇜ ![t0]⌝ ➝ ((∀' (⌜γ⌝ ➝ ⌜γ ⇜ ![tnext]⌝)) ➝ ∀' ⌜γ⌝) := by
    unfold succInd
    rw [show γ ⇜ (![#0] : Fin 1 → SyntacticSemiterm ℒₒᵣ 1) = γ by simp]
    simp [t0, tnext]
  change _ = (⌜succInd γ⌝ : Bootstrapping.Semiformula M ℒₒᵣ 0).val
  rw [e]
  simp [indBody, substs1, Matrix.constant_eq_singleton]
  rfl

private theorem allPrefix_comm (b : M) (n : ℕ) :
    allPrefix (qqAll b) (n : M) = qqAll (allPrefix b (n : M)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih]

theorem allPrefix_quote {n} (β : SyntacticSemiformula ℒₒᵣ n) :
    allPrefix (⌜β⌝ : M) (n : M) = (⌜(∀* β)⌝ : M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (∀* β) = ∀* (∀' β) from rfl]
    rw [Nat.cast_succ, allPrefix_succ, ← allPrefix_comm, ← FirstOrder.Semiformula.quote_all (L := ℒₒᵣ)]
    exact ih _

theorem standard_len_fvarVec (m : ℕ) : len (fvarVec (m : ℕ)) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fvarVec_succ, len_concat, ih]

theorem standard_nth_fvarVec (m i : ℕ) (hi : i < m) :
    (fvarVec (m : ℕ)).[i] = ^&i := by
  induction m with
  | zero => simp at hi
  | succ m ih =>
    rw [fvarVec_succ]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [concat_nth_lt _ _ (by simpa [standard_len_fvarVec] using h)]
      exact ih h
    · exact concat_nth_len' _ _ (standard_len_fvarVec i)

theorem standard_le_allPrefix (b m : ℕ) : b ≤ allPrefix b m := by
  induction m with
  | zero => simp
  | succ m ih => rw [allPrefix_succ]; exact ih.trans (lt_forall _).le

theorem standard_index_le_allPrefix (b m : ℕ) : m ≤ allPrefix b m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [allPrefix_succ]
    exact Nat.succ_le_of_lt (ih.trans_lt (lt_forall _))

theorem standard_subst_fvarVec_quote {m} (β : SyntacticSemiformula ℒₒᵣ m) :
    subst ℒₒᵣ (fvarVec (m : ℕ)) (⌜β⌝ : ℕ) =
      (⌜β ⇜ (fun i : Fin m ↦ (&i.val : SyntacticSemiterm ℒₒᵣ 0))⌝ : ℕ) := by
  let v : SemitermVec ℕ ℒₒᵣ m 0 := fun i ↦ ⌜(&i.val : SyntacticSemiterm ℒₒᵣ 0)⌝
  have hv : fvarVec (m : ℕ) = v.val := by
    apply nth_ext' m (standard_len_fvarVec m) (by simp)
    intro i hi
    rw [standard_nth_fvarVec _ _ hi]
    have ev := v.val_nth_eq (⟨i,hi⟩ : Fin m)
    simpa [v] using ev.symm
  change subst ℒₒᵣ (fvarVec (m : ℕ)) (⌜β⌝ : ℕ) =
    (⌜β ⇜ (fun i : Fin m ↦ (&i.val : SyntacticSemiterm ℒₒᵣ 0))⌝ :
      Bootstrapping.Semiformula ℕ ℒₒᵣ 0).val
  rw [FirstOrder.Semiformula.typed_quote_substs (L := ℒₒᵣ), Bootstrapping.Semiformula.val_substs (L := ℒₒᵣ), hv]
  rfl

end PropSnd.Hilbert.PAInductionRecognizer
