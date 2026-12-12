import TruthLib.EATruth.Domain
import TruthLib.EASyntax.DenseClose
/-! Numeral CT⁻ to canonical binary CS⁻ on the actual paper code.
The separated inputs here are exclusively literal closing identities,
before any truth predicate is introduced. -/
namespace TruthLib.EAPaperNumeralSatisfaction
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open EAPaperRawCT EAFixedGraphDisquotation EAFixedGraphWords
open EACanonicalDenseRead EAPaperInstanceGraphClosing EAFieldLexer
open EASatisfactionTransfer EASuccessorNumeral

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Illegal codes give false, not a default truth value of 0=0. -/
def sat (P : V → Prop) (s a : V) : Prop :=
  Legal s a (EACanonicalDenseRead.root s) ∧ P (close s a (EACanonicalDenseRead.root s))

theorem sat_read {P : V → Prop} {s a : V}
    (ha : Legal s a (EACanonicalDenseRead.root s)) :
    sat P s a ↔ P (denseClose s (inflateRaw s a)) := by
  have h := EAClosingRepresentations.canonical_eq_inflated ha
  change close s a (EACanonicalDenseRead.root s) = denseClose s (inflateRaw s a) at h
  simp [sat,ha,h]

private theorem sat_assign {P : V → Prop} {s e : V}
    (hs : FormulaWord s) : sat P s (assign s e) ↔ P (denseClose s e) := by
  simp only [sat,assign_legal hs,EASyntax.close_assign hs,true_and]

/-- The direct six clauses of numeral closure, before restricting
a dense assignment to the free slots of the formula. -/
theorem numeralCT_defines_denseCS {P : V → Prop} (ct : RawCT false P)
    (codes : NumeralCloseLaws V) : RawCS (fun p e => P (denseClose p e)) wordValue densePut := by
  constructor
  · intro p q a hp hq
    rw [codes.eq hp hq]
    exact (ct.atom _ _ (codes.term hp _) (codes.term hq _)).trans
      (by simp only [rawTarget]; rw [codes.value hp,codes.value hq])
  · intro p a hp
    rw [codes.neg hp]
    exact ct.neg _ (codes.sent hp _)
  · intro p q a hp hq
    rw [codes.meet hp hq]
    exact ct.conj _ _ (codes.sent hp _) (codes.sent hq _)
  · intro p q a hp hq
    rw [codes.join hp hq]
    exact ct.disj _ _ (codes.sent hp _) (codes.sent hq _)
  · intro x p a hp
    obtain ⟨b,hb,hex,_,hi⟩ := codes.bind hp x a
    rw [hex]
    change P ((rawTarget (V := V) false).ex x b) ↔ _
    rw [ct.ex _ _ hb]
    apply exists_congr
    intro n
    change ((false = true → EAPaperInstanceGraph.ClosedWitness n) ∧
      P (replaceName x b (numeralWord n))) ↔ _
    rw [hi]
    simp
  · intro x p a hp
    obtain ⟨b,hb,_,hall,hi⟩ := codes.bind hp x a
    rw [hall]
    change P ((rawTarget (V := V) false).all x b) ↔ _
    rw [ct.all _ _ hb]
    apply forall_congr'
    intro n
    change ((false = true → EAPaperInstanceGraph.ClosedWitness n) →
      P (replaceName x b (numeralWord n))) ↔ _
    rw [hi]
    simp

/-- Recover canonical satisfaction by one restriction identity instead
of normalizing the parent and each child separately at every clause. -/
theorem numeralCT_defines_canonicalCS {P : V → Prop} (ct : RawCT false P)
    (codes : NumeralCloseLaws V) : CanonicalCS (sat P) :=
  EATruth.canonical_of_dense (fun hp _ => sat_assign hp)
    (numeralCT_defines_denseCS ct codes)

end TruthLib.EAPaperNumeralSatisfaction
