import TruthLib.RigidityExplicitPAStart

/-! Internal replacement of arithmetic leaf axioms in arbitrary native
proofs. The premise gives a proof in the target theory for every accepted
source axiom, not merely equality of standard theorem sets. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T U : ArithmeticTheory} [T.Δ₁] [U.Δ₁]

theorem nativeProof_replaceAxioms
    (axiomProof : ∀ p : V, p ∈ T.Δ₁Class → Provable U p) {d : V} (hd : Derivation T d) :
    Derivable U (fstIdx d) := by
  apply Derivation.induction1 𝚺 (P := fun d : V => Derivable U (fstIdx d)) ?_ hd
  · intro s hs p hp hn
    simpa using (Derivable.em (T := U) hs p hp hn)
  · intro s hs hv
    simpa using (Derivable.verum (T := U) hs hv)
  · intro s hs p q dp dq hpq hdp hdq ihp ihq
    simpa using (Derivable.and_m (T := U) hpq (hdp.1 ▸ ihp) (hdq.1 ▸ ihq))
  · intro s hs p q d hpq hdp ih
    simpa using (Derivable.or_m (T := U) hpq (hdp.1 ▸ ih))
  · intro s hs p d hp hdp ih
    simpa using (Derivable.all_m (T := U) hp (hdp.1 ▸ ih))
  · intro s hs p t d hp ht hdp ih
    simpa using (Derivable.ex_m (T := U) hp ht (hdp.1 ▸ ih))
  · intro s hs d he hd ih
    simpa using (Derivable.wk (T := U) hs he ih)
  · rintro s hs d rfl hd ih
    simpa using (Derivable.shift (T := U) ih)
  · intro s hs p i j hi hj ii ij
    simpa using (Derivable.cut (T := U) p (hi.1 ▸ ii) (hj.1 ▸ ij))
  · intro s hs p hp ht
    simpa using (Derivable.wk (T := U) hs (by
      intro q hq
      have e : q = p := by simpa using hq
      subst q
      exact hp)
      (axiomProof p ht).toDerivable)
  · definability

theorem nativeProvable_replaceAxioms
    (axiomProof : ∀ p : V, p ∈ T.Δ₁Class → Provable U p) {p : V} (hp : Provable T p) :
    Provable U p := by
  obtain ⟨d,he,h⟩ := hp
  obtain ⟨j,hj,hD⟩ := nativeProof_replaceAxioms axiomProof h
  exact ⟨j,hj.trans he,hD⟩

theorem nativeProof_replaceTypedAxioms
    (axiomProof : ∀ p : V, IsFormula ℒₒᵣ p → p ∈ T.Δ₁Class → Provable U p) {d : V} (hd : Derivation T d) :
    Derivable U (fstIdx d) := by
  apply Derivation.induction1 𝚺 (P := fun d : V => Derivable U (fstIdx d)) ?_ hd
  · intro s hs p hp hn
    simpa using (Derivable.em (T := U) hs p hp hn)
  · intro s hs hv
    simpa using (Derivable.verum (T := U) hs hv)
  · intro s hs p q dp dq hpq hdp hdq ihp ihq
    simpa using (Derivable.and_m (T := U) hpq (hdp.1 ▸ ihp) (hdq.1 ▸ ihq))
  · intro s hs p q d hpq hdp ih
    simpa using (Derivable.or_m (T := U) hpq (hdp.1 ▸ ih))
  · intro s hs p d hp hdp ih
    simpa using (Derivable.all_m (T := U) hp (hdp.1 ▸ ih))
  · intro s hs p t d hp ht hdp ih
    simpa using (Derivable.ex_m (T := U) hp ht (hdp.1 ▸ ih))
  · intro s hs d he hd ih
    simpa using (Derivable.wk (T := U) hs he ih)
  · rintro s hs d rfl hd ih
    simpa using (Derivable.shift (T := U) ih)
  · intro s hs p i j hi hj ii ij
    simpa using (Derivable.cut (T := U) p (hi.1 ▸ ii) (hj.1 ▸ ij))
  · intro s hs p hp ht
    simpa using (Derivable.wk (T := U) hs (by
      intro q hq
      have e : q = p := by simpa using hq
      subst q
      exact hp)
      (axiomProof p (hs p hp) ht).toDerivable)
  · definability

theorem nativeProvable_replaceTypedAxioms
    (axiomProof : ∀ p : V, IsFormula ℒₒᵣ p → p ∈ T.Δ₁Class → Provable U p) {p : V} (hp : Provable T p) :
    Provable U p := by
  obtain ⟨d,he,h⟩ := hp
  obtain ⟨j,hj,hD⟩ := nativeProof_replaceTypedAxioms axiomProof h
  exact ⟨j,hj.trans he,hD⟩

#print axioms nativeProvable_replaceAxioms
end
end TruthLib.RigidityFullReflection
