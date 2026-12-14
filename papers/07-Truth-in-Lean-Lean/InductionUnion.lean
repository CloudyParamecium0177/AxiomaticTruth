import SegmentCover
import TruthLib.Arithmetic.LocalCoding.Native
import TruthLib.ModelTheory.EndChains

/-!
Elementary images in a common PA model. We do not suppose that the
embeddings are elementary for a predicate added to these models.
-/
namespace InductionUnion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.Arithmetic.LocalCoding
open TruthLib.Arithmetic.PredicateLanguage
open TruthLib.Arithmetic.BoundedPredicate

variable {A B : Type} [ORingStructure A] [ORingStructure B]
  [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {f : A ↪ₛ[ℒₒᵣ] B} (h : IsElementary (fun {_} _ => True) f)

include h in
omit [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem eval {k : ℕ} (φ : ArithmeticSemisentence k) (w : Fin k → A) :
    (B ⊧/(f ∘ w) φ) ↔ (A ⊧/w φ) := by
  simpa [FirstOrder.Semiformula.Evalb] using h (φ:=Rewriting.emb φ) trivial w (fun _ => 0)

include h in
private theorem bit (x d : A) : f x ∈ f d ↔ x ∈ d := by
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using eval h bitDef.val ![x,d]

include h in
omit [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem less (x b : A) : f x < f b ↔ x < b := by
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using
    eval h (“x b. x < b” : ArithmeticSemisentence 2) ![x,b]

include h in
private theorem empty : ∀ x : B, x ∉ f 0 := by
  have t := (eval h (“d. ∀ x, ¬!bitDef x d” : ArithmeticSemisentence 1) ![0]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using t

include h in
private theorem adjoin (d a : A) :
    ∀ x : B, x ∈ f (insert a d) ↔ x = f a ∨ x ∈ f d := by
  have t := (eval h (“e a d. ∀ x, (!bitDef x e ↔ x = a ∨ !bitDef x d)” :
    ArithmeticSemisentence 3) ![insert a d,a,d]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using t

include h in
private theorem agreement (b d e : A) (hs : ∀ x < b, x ∈ d ↔ x ∈ e) :
    ∀ x < f b, x ∈ f d ↔ x ∈ f e := by
  have t := (eval h (“b d e. ∀ x < b, (!bitDef x d ↔ !bitDef x e)” :
    ArithmeticSemisentence 3) ![b,d,e]).mpr (by simpa using hs)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using t

def InductiveAt {M : Type} [ORingStructure M] (P : M → Prop) : Prop :=
  letI := expansion P
  M↓[Expanded 1] ⊧* InductionScheme (Expanded 1) ℬ[<, Expanded 1].Closure

variable {D : ℕ → Type} [∀ i, ORingStructure (D i)] [∀ i, (D i)↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (j : ∀ i, D i ↪ₛ[ℒₒᵣ] B)
    (el : ∀ i, IsElementary (fun {_} _ => True) (j i))
    (inc : ∀ {m n}, m ≤ n → ∀ a, ∃ z, j n z = j m a)
    (ex : ∀ x : B, ∃ n a, j n a = x)

noncomputable def images : SegmentCover.System B where
  R x b := x < b
  E x d := x ∈ d
  S n x := ∃ a, j n a = x
  mono := by
    rintro m n _ h ⟨a,rfl⟩
    exact inc h a
  exhaust := ex
  empty n := ⟨j n 0,⟨0,rfl⟩,empty (el n)⟩
  adjoin := by
    rintro n _ _ ⟨d,rfl⟩ ⟨a,rfl⟩
    exact ⟨_,⟨insert a d,rfl⟩,adjoin (el n) d a⟩
  reflect := by
    rintro n _ _ _ ⟨b,rfl⟩ ⟨d,rfl⟩ ⟨e,rfl⟩ he
    apply agreement (el n) b d e
    intro x hx
    exact (bit (el n) x d).symm.trans
      ((he _ ⟨x,rfl⟩ ((less (el n) x b).mpr hx)).trans (bit (el n) x e))

theorem stages (P : B → Prop) :
    (images j el inc ex).StageCoded P ↔ ∀ n, InductiveAt (P ∘ j n) := by
  constructor
  · intro hs n
    apply (coded_iff_native_induction _).mp
    intro b
    obtain ⟨_,⟨d,rfl⟩,hd⟩ := hs n (j n b) ⟨b,rfl⟩
    exact ⟨d,fun x hx => (bit (el n) x d).symm.trans
      (hd (j n x) ⟨x,rfl⟩ ((less (el n) x b).mpr hx))⟩
  · rintro H n _ ⟨b,rfl⟩
    obtain ⟨d,hd⟩ := (coded_iff_native_induction _).mpr (H n) b
    refine ⟨j n d,⟨d,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩ hx
    exact (bit (el n) x d).trans (hd x ((less (el n) x b).mp hx))

include el inc ex in
theorem preservation_iff :
    (∀ P : B → Prop, (∀ n, InductiveAt (P ∘ j n)) → InductiveAt P) ↔
    ∀ b : B, ∃ n, ∀ x < b, ∃ a, j n a = x := by
  refine Iff.trans ?_ (images j el inc ex).preservation_iff
  constructor
  · intro h P hp
    exact (coded_iff_native_induction P).mpr (h P ((stages j el inc ex P).mp hp))
  · intro h P hp
    exact (coded_iff_native_induction P).mp (h P ((stages j el inc ex P).mpr hp))

theorem stable_iff (P : B → Prop) :
    InductiveAt P ↔ (images j el inc ex).Stable P :=
  (coded_iff_native_induction P).symm.trans ((images j el inc ex).coded_iff_stable P)

end InductionUnion

#print axioms InductionUnion.preservation_iff
#print axioms InductionUnion.stable_iff

#check InductionUnion.preservation_iff
#check InductionUnion.stable_iff
