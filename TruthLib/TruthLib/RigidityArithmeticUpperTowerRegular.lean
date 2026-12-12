import TruthLib.RigidityArithmeticUpperTowerSubstitution
import TruthLib.RigidityArithmeticUpperTowerCoding

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open TruthLib.PAAxiomPrefixes

/-- Equality between the semantic assignment and the literal simultaneous
syntactic instance. The reader itself may have restricted scope. -/
def ClosesTerms {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (S : M → M → Prop) : Prop :=
  ∀ p e, ClosedTerms e → IsSemiformula ℒₒᵣ (len e) p →
    (S p (termValVec 0 (len e) e) ↔ S (subst ℒₒᵣ e p) 0)

namespace Fragments
variable {C : Stages} (F : Fragments C) (hc : ∀ i, ClosesTerms (F.S i))

include hc in
theorem sat_terms {p e : C.Limit} (he : ClosedTerms e)
    (hp : (ℒₒᵣ).IsSemisentence (len e) p)
    (hs : (ℒₒᵣ).IsSentence (subst ℒₒᵣ e p)) :
    F.Sat p (termValVec 0 (len e) e) ↔ F.TrueSentence (subst ℒₒᵣ e p) := by
  obtain ⟨i,q,u,rfl,rfl⟩ := C.represented₂ p e
  have ht := (map_closedTerms (C.stageEnd i) (C.stageEnd_elementary i) u).mp he
  have hq := (C.point_legal q u).mp hp
  have hsu : C.point i (subst ℒₒᵣ u q) = subst ℒₒᵣ (C.point i u) (C.point i q) :=
    map_subst (C.stageEnd i) (C.stageEnd_elementary i) u q
  have hval : C.point i (termValVec 0 (len u) u) =
      termValVec 0 (len (C.point i u)) (C.point i u) :=
    map_values (C.stageEnd i) (C.stageEnd_elementary i) u
  have hq' : (ℒₒᵣ).IsSemisentence (len (termValVec 0 (len u) u)) q := by
    rwa [len_termValVec ht.isUTerm]
  have hs' : (ℒₒᵣ).IsSemisentence (len (0 : C.dom i)) (subst ℒₒᵣ u q) := by
    apply (C.point_legal _ _).mp
    simpa [C.point_zero,hsu] using hs
  have hq₂ := (F.ready_next hq).1
  have hs₂ := F.at_next hs'
  rw [C.point_zero,map_subst (C.step i) (C.elem i)] at hs₂
  simp only [show C.step i 0 = 0 by simp] at hs₂
  rw [←hval,←hsu,F.at_next hq',map_values (C.step i) (C.elem i)]
  exact (hc (i+1) _ _ ((map_closedTerms (C.step i) (C.elem i) _).mpr ht)
    hq₂.isSemiformula).trans hs₂.symm

include hc in
/-- Both term lists are genuinely closed: in addition to no unbound
de Bruijn indices, their free-name shifts are fixed. -/
theorem regular {p e w : C.Limit} (he : ClosedTerms e) (hw : ClosedTerms w)
    (he' : termShiftVec ℒₒᵣ (len e) e = e) (hw' : termShiftVec ℒₒᵣ (len w) w = w)
    (hp : (ℒₒᵣ).IsSemisentence (len e) p) (hlen : len w = len e)
    (hval : ∀ i < len e, termVal 0 e.[i] = termVal 0 w.[i]) :
    F.TrueSentence (subst ℒₒᵣ e p) ↔ F.TrueSentence (subst ℒₒᵣ w p) := by
  have evalEq : termValVec 0 (len e) e = termValVec 0 (len w) w := by
    apply nth_ext' (len e) (len_termValVec he.isUTerm) ((len_termValVec hw.isUTerm).trans hlen)
    intro i hi
    rw [nth_termValVec he.isUTerm hi,nth_termValVec hw.isUTerm (hlen.symm ▸ hi)]
    exact hval i hi
  have hp' : (ℒₒᵣ).IsSemisentence (len w) p := hlen.symm ▸ hp
  rw [←F.sat_terms hc he hp (hp.subst he he'),←F.sat_terms hc hw hp' (hp'.subst hw hw'),evalEq]

include hc in
theorem sat_closed_assignment {p e : C.Limit}
    (hp : (ℒₒᵣ).IsSemisentence (len e) p) :
    F.Sat p e ↔ F.TrueSentence (closeByAssignment p e) := by
  have ht : ClosedTerms (numeralVector e) := by
    unfold ClosedTerms
    rw [numeralVector_len]
    exact numeralVector_semiterVec e
  have h := F.sat_terms hc ht (p:=p) (by simpa using hp) (closeByAssignment_closed hp)
  rw [numeralVector_len,numeralVector_all_values] at h
  exact h

include hc in
theorem truth_exists {p : C.Limit} (hp : (ℒₒᵣ).IsSemisentence 1 p) :
    F.TrueSentence (^∃ p) ↔ ∃ x, F.TrueSentence (substs1 ℒₒᵣ (numeral x) p) := by
  refine (F.sat_exists (p:=p) (e:=0) (by simpa using hp)).trans ?_
  apply exists_congr
  intro x
  rw [F.sat_closed_assignment hc (by simpa using hp),closeByAssignment_one]

include hc in
theorem truth_forall {p : C.Limit} (hp : (ℒₒᵣ).IsSemisentence 1 p) :
    F.TrueSentence (^∀ p) ↔ ∀ x, F.TrueSentence (substs1 ℒₒᵣ (numeral x) p) := by
  refine (F.sat_forall (p:=p) (e:=0) (by simpa using hp)).trans ?_
  apply forall_congr'
  intro x
  rw [F.sat_closed_assignment hc (by simpa using hp),closeByAssignment_one]

end Fragments

end TruthLib.RigidityArithmeticUpper.Tower
