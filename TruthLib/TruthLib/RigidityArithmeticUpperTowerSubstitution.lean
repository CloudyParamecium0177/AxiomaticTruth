import TruthLib.RigidityArithmeticUpperTowerTransport
import TruthLib.RigiditySatAssignmentPrefix
import TruthLib.RigiditySatClosedTermAmbientCore

/-! Transport actual syntax and simultaneous term-assignment vectors. Both polarities of the admission condition survive closing an arbitrary assignment. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 600000

open TruthLib.PAAxiomPrefixes

variable {M N : Type} [ORingStructure M] [ORingStructure N] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (E : M ⊆ₑ N) (h : IsElementary (fun {_} _ => True) E.emb)

include h in
theorem map_subst (e p : M) : E (subst ℒₒᵣ e p) = subst ℒₒᵣ (E e) (E p) := by
  have hh := (map_eval E h (substsGraph ℒₒᵣ).val ![subst ℒₒᵣ e p,e,p]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using hh

include h in
theorem map_nth (e i : M) : E e.[i] = (E e).[E i] := by
  have hh := (map_eval E h nthDef.val ![e.[i],e,i]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using hh

include h in
theorem map_numeral (x : M) : E (numeral x) = numeral (E x) := by
  have hh := (map_eval E h numeralGraph.val ![numeral x,x]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using hh

include h in
theorem map_numeralVector (e : M) : E (numeralVector e) = numeralVector (E e) := by
  apply nth_ext' (E (len e))
  · rw [←map_len E h,numeralVector_len]
  · rw [numeralVector_len,map_len E h]
  intro i hi
  obtain ⟨j,rfl⟩ := E.mem_range_of_lt hi
  have hj := E.emb_lt_emb.mp hi
  rw [←map_nth E h,numeralVector_nth hj,map_numeral E h,numeralVector_nth
    (by rwa [←map_len E h]),map_nth E h]

include h in
theorem map_close (p e : M) : E (closeByAssignment p e) = closeByAssignment (E p) (E e) := by
  rw [closeByAssignment,map_subst E h,map_numeralVector E h]
  rfl

include h in
theorem map_closedTerms (e : M) : ClosedTerms (E e) ↔ ClosedTerms e := by
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons'',ClosedTerms,map_len E h] using
    map_eval E h (isSemitermVec ℒₒᵣ).val ![len e,0,e]

include h in
theorem map_values (e : M) :
    E (termValVec 0 (len e) e) = termValVec 0 (len (E e)) (E e) := by
  have hh := (map_eval E h termValVecGraph.val ![termValVec 0 (len e) e,0,len e,e]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons'',map_len E h] using hh

theorem Ready.close {c p e : M} (hp : Ready c (len e) p) :
    Ready c 0 (closeByAssignment p e) := by
  have hn := (Language.IsSemisentence.neg_iff.mpr hp.1).isSemiformula
  refine ⟨closeByAssignment_closed hp.1,(sigmaPullback_close_iff hp.1.isSemiformula).mp hp.2.1,?_⟩
  have h' := (sigmaPullback_close_iff hn).mp hp.2.2
  unfold closeByAssignment at h' ⊢
  rwa [substs_neg hp.1.isSemiformula (numeralVector_semiterVec e)] at h'

end TruthLib.RigidityArithmeticUpper.Tower
