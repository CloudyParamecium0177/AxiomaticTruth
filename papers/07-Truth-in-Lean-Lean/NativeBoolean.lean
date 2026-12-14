import BooleanTruth
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! A concrete application on the internal arithmetic syntax of AlphaCentauri.
Negation here is the operation of taking the dual in negation normal form. -/
namespace BooleanTruth.Native
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open InductionUnion
noncomputable section
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def scheme : PR.Blueprint 1 where
  zero := .mkSigma “y d. !qqVerumDef y”
  succ := .mkSigma “y r i d.
    ∃ t n f a, !qqVerumDef t ∧ !(negGraph ℒₒᵣ) n i ∧ !(negGraph ℒₒᵣ) f t ∧
      (((!bitDef i d ∧ !(isSentence ℒₒᵣ).sigma i ∧ a = i) ∨
        (!bitDef i d ∧ ¬!(isSentence ℒₒᵣ).pi i ∧ a = f) ∨
        (¬!bitDef i d ∧ !(isSentence ℒₒᵣ).sigma i ∧ a = n) ∨
        (¬!bitDef i d ∧ ¬!(isSentence ℒₒᵣ).pi i ∧ a = t)) ∧
       !qqAndDef y r a)”

open Classical in
def row (i d : M) : M :=
  if i ∈ d then
    if (ℒₒᵣ).IsSentence i then i else neg ℒₒᵣ (^⊤)
  else
    if (ℒₒᵣ).IsSentence i then neg ℒₒᵣ i else ^⊤

def compute : PR.Construction M scheme where
  zero := fun _ => ^⊤
  succ := fun v i r => r ^⋏ row i (v 0)
  zero_defined := .mk fun v => by simp [scheme]
  succ_defined := .mk fun v => by
    classical
    by_cases h : v 2 ∈ v 3 <;> by_cases a : (ℒₒᵣ).IsSentence (v 2) <;>
      simp [scheme,row, h,a, neg.defined.iff, Language.IsSentence.defined.iff,
        Bounding.HierarchySymbol.Semiformula.val_sigma]

structure Truth (T : M → Prop) : Prop where
  typed : ∀ i, T i → (ℒₒᵣ).IsSentence i
  top : T (^⊤)
  dual : ∀ i, (ℒₒᵣ).IsSentence i → (T (neg ℒₒᵣ i) ↔ ¬ T i)
  and : ∀ i j, (ℒₒᵣ).IsSentence i → (ℒₒᵣ).IsSentence j → (T (i ^⋏ j) ↔ T i ∧ T j)

def clauses {T : M → Prop} (t : Truth T) : Clauses compute T where
  sent := (ℒₒᵣ).IsSentence
  definable := by definability
  neg := neg ℒₒᵣ
  conj := qqAnd
  unit := ^⊤
  typed := t.typed
  top := t.top
  negSent := fun _ h => Language.IsSemisentence.neg_iff.mpr h
  conjSent := fun _ _ h k => Language.IsSemisentence.and_iff.mpr ⟨h,k⟩
  negTrue := t.dual
  conjTrue := t.and
  zero _ := rfl
  positive := by intro d i r hi; simp [compute,row,hi]
  negative := by intro d i r hi; simp [compute,row,hi]

variable {B : Type} [ORingStructure B] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {D : ℕ → Type} [∀ i, ORingStructure (D i)] [∀ i, (D i)↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (j : ∀ i, D i ↪ₛ[ℒₒᵣ] B)
    (el : ∀ i, IsElementary (fun {_} _ => True) (j i))
    (inc : ∀ {m n}, m ≤ n → ∀ a, ∃ z, j n z = j m a)
    (ex : ∀ x : B, ∃ n a, j n a = x)
    (T : B → Prop) (cl : ∀ n, Truth (T ∘ j n))
    (ht : ∀ n, InductiveAt (T ∘ j n))

include el inc ex cl ht in
theorem persistence (n : ℕ) {b d : B}
    (hb : ∃ a, j n a = b) (hd : ∃ a, j n a = d)
    (h : ∀ x, (∃ a, j n a = x) → x < b → (x ∈ d ↔ T x)) :
    ∀ x < b, x ∈ d ↔ T x :=
  BooleanTruth.persistence j el inc ex compute (fun _ => compute) T
    (fun i => clauses (cl i)) ht n hb hd h

include el inc ex cl ht in
theorem induction_union : InductiveAt T :=
  BooleanTruth.induction_union j el inc ex compute (fun _ => compute) T
    (fun i => clauses (cl i)) ht

end
end BooleanTruth.Native

#check BooleanTruth.Native.induction_union
#print axioms BooleanTruth.Native.induction_union
#print axioms BooleanTruth.Native.persistence
