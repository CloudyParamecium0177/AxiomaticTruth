import TruthLib.RigidityArithmeticUpperTowerRegular
import TruthLib.RigidityArithmeticUpperTowerCoherence

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open TruthLib.PAAxiomPrefixes
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The local part of the tower interface. No total satisfaction or
truth elementarity is assumed in passing from one such node to the next. -/
structure Laws (c : M) (S : M → M → Prop) : Prop where
  boolean : ∀ d p q e, SigmaPullback c (len e) (boolCode d p q) →
    (S (boolCode d p q) e ↔ TruthOp d (S p e) (S q e))
  negate : ∀ p e, Ready c (len e) p → (S (neg ℒₒᵣ p) e ↔ ¬ S p e)
  exists_ : ∀ p e, SigmaPullback c (len e) (^∃ p) →
    (S (^∃ p) e ↔ ∃ x, S p (x ∷ e))
  forall_ : ∀ p e, SigmaPullback c (len e) (^∀ p) →
    (S (^∀ p) e ↔ ∀ x, S p (x ∷ e))
  bounded : ∀ p e, IsBounded p → SigmaPullback c (len e) p →
    (S p e ↔ BoundedSatisfied e p)
  coded : LocallyCoded (fun p : M => (ℒₒᵣ).IsSentence p ∧ S p 0)
  terms : ClosesTerms S

theorem Laws.reads {c : M} {S : M → M → Prop} (h : Laws c S) : Reads c S := by
  refine ⟨?_,h.negate⟩
  intro p e hp
  have ht : ClosedTerms (numeralVector e) := by
    unfold ClosedTerms
    rw [numeralVector_len]
    exact numeralVector_semiterVec e
  have h' := h.terms p _ ht (by simpa using hp.isSemiformula)
  rw [numeralVector_len,numeralVector_all_values] at h'
  exact h'

/-- A single arithmetic model and partial reader. Countability is not
needed here: it will be imposed on the simultaneous Skolem hull. -/
structure Node where
  carrier : Type
  [arith : ORingStructure carrier]
  [pa : carrier↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  cut : carrier
  sat : carrier → carrier → Prop
  laws : Laws cut sat

attribute [instance] Node.arith Node.pa

/-- An edge without a surjectivity or strict growth requirement. This
allows a finite chain to be padded by identity edges after its last step. -/
structure Edge (A B : Node) where
  map : A.carrier ⊆ₑ B.carrier
  elem : IsElementary (fun {_} _ => True) map.emb
  mono : map A.cut ≤ B.cut
  agrees : ∀ p e, Ready A.cut (len e) p → (B.sat (map p) (map e) ↔ A.sat p e)

namespace Edge
variable {A B D : Node}

noncomputable def identity (A : Node) : Edge A A where
  map := .refl _ _
  elem := fun _ _ _ => Iff.rfl
  mono := le_rfl
  agrees := fun _ _ _ => Iff.rfl

theorem ready (f : Edge A B) {p e : A.carrier} (h : Ready A.cut (len e) p) :
    Ready B.cut (len (f.map e)) (f.map p) := by
  rw [←map_len f.map f.elem]
  have go (q : A.carrier) (hq : SigmaPullback A.cut (len e) q) :
      SigmaPullback B.cut (f.map (len e)) (f.map q) := by
    have hh := (map_sigma f.map f.elem _ _ _).mpr hq
    exact ⟨hh.1,hh.2.trans f.mono⟩
  refine ⟨(map_semisentence f.map f.elem _ _).mpr h.1, go p h.2.1, ?_⟩
  rw [←map_neg f.map f.elem]
  exact go _ h.2.2

noncomputable def trans (f : Edge A B) (g : Edge B D) : Edge A D where
  map := f.map.trans g.map
  elem := by
    intro n φ h e a
    exact (g.elem (φ:=φ) h (f.map ∘ e) (f.map ∘ a)).trans (f.elem h e a)
  mono := by
    apply le_trans _ g.mono
    rcases f.mono.lt_or_eq with h|h
    · exact (g.map.emb_lt_emb.mpr h).le
    · exact le_of_eq (congrArg g.map h)
  agrees := fun p e h => (g.agrees _ _ (f.ready h)).trans (f.agrees p e h)

/-- Supply the inherited reader on the first successor. The extra
bound chosen *there* belongs to the following reader, not the first. -/
theorem trans_above (f : Edge A B) (g : Edge B D) (fresh : B.carrier)
    (large : ∀ x, f.map x < fresh) (inherit : g.map fresh = D.cut) (x : A.carrier) :
    (f.trans g).map x ≤ D.cut := by
  rw [←inherit]
  exact (g.map.emb_lt_emb.mpr (large x)).le

end Edge

end TruthLib.RigidityArithmeticUpper.Tower
