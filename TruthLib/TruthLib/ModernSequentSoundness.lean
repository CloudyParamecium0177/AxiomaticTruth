import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- Existential sequent semantics on Foundation's internally coded sets.
This does not assume soundness of an internal disjunction truth function. -/
def SeqSat (R : V → V → Prop) (s e : V) : Prop :=
  ∃ q ∈ s, R q e

theorem seqSat_setShift {R : V → V → Prop} {s e e' : V}
    (he : ∀ p ∈ s, R (Bootstrapping.shift L p) e' ↔ R p e) :
    SeqSat R (setShift L s) e' ↔ SeqSat R s e := by
  constructor
  · rintro ⟨q, hq, hr⟩
    obtain ⟨p, hp, rfl⟩ := mem_setShift_iff.mp hq
    exact ⟨p, hp, (he p hp).mp hr⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨_, shift_mem_setShift hp, (he p hp).mpr h⟩

/-- Semantic soundness of Foundation's actual eigenvariable sequent transition.
The hypotheses are formula-local compositional laws, not derivation soundness.
An inductive reading satisfying these laws must still be constructed from CT₀. -/
theorem seqSat_allIntro {R : V → V → Prop} (upd : V → V → V)
    {s p : V} (hp : (^∀ p : V) ∈ s)
    (shiftLaw : ∀ e a q, q ∈ s → (R (Bootstrapping.shift L q) (upd e a) ↔ R q e))
    (allLaw : ∀ e, R (^∀ p) e ↔ ∀ a, R (free L p) (upd e a))
    (prem : ∀ e, SeqSat R (insert (free L p) (setShift L s)) e) :
    ∀ e, SeqSat R s e := by
  intro e
  classical
  by_cases hs : SeqSat R s e
  · exact hs
  refine ⟨_, hp, (allLaw e).mpr ?_⟩
  intro a
  obtain ⟨q, hq, hr⟩ := prem (upd e a)
  have hCases : q = free L p ∨ q ∈ setShift L s := by simpa using hq
  rcases hCases with hq | hq
  · rwa [hq] at hr
  · exact False.elim (hs ((seqSat_setShift (L := L) (R := R) (s := s) (e := e) (e' := upd e a) (by intro p hp; exact shiftLaw e a p hp)).mp ⟨q,hq,hr⟩))

end TruthLib.FirstOrderReflection
