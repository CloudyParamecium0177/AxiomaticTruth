import TruthLib.EATruth.Transfer

/-! The same arithmetical value can have different literal witnesses. This
application of disquotation is for external templates only; the transfer
to a different witness discipline changes the predicate. -/
namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open EAPaperRawCT EAPaperTruthRead EAPaperTruthDisquotation EAFixedGraphWords
open EATruth EAPaperInstanceGraph EAFixedGraphDisquotation
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem standard_names {T : V → Prop} (ct : RawCT true T) {n} (p : ArithmeticSemisentence n)
    (v : Fin n → ℕ) (f : ℕ) (hf : ∀ i, v i < f) (e : NameEnv (V := V) true) (x : V)
    (a b : EAPaperTruthRead.Name (V := V) true) (eqv : value a.1 = value b.1) :
    T (close (code p v f) (put e x a).1) ↔ T (close (code p v f) (put e x b).1) := by
  rw [fixed_disquotation ct (arithmeticClosing true) p v f hf,
      fixed_disquotation ct (arithmeticClosing true) p v f hf]
  have he : (fun i => value (name (put e x a) (v i : V)).1) =
      (fun i => value (name (put e x b) (v i : V)).1) := by
    funext i
    by_cases hh : x = (v i : V)
    · rw [← hh, read_put, read_put]; exact eqv
    · rw [keep_put _ _ _ _ hh,keep_put _ _ _ _ hh]
  rw [he]

theorem same_reduct (a b : Bool) :
    (∃ T : V → Prop, RawCT a T) ↔ ∃ U : V → Prop, RawCT b U := by
  constructor
  · rintro ⟨T,hT⟩; exact ⟨_, rebaseTruth_CT a b hT⟩
  · rintro ⟨U,hU⟩; exact ⟨_, rebaseTruth_CT b a hU⟩

#print axioms standard_names
#print axioms same_reduct
#print axioms EAFixedGraphDisquotation.code_disquotation_of_surjective
#print axioms EAPaperTruthDisquotation.fixed_disquotation
#print axioms EAPaperTransferFixedGraphs.fixedGraphs_of_disquotation
#print axioms EATruth.rebaseTruth_CT
end TruthLib.PublicExamples
