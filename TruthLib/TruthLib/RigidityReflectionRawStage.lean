import TruthLib.RigidityReflectionRawAxioms
import TruthLib.RigidityProofRawMacro
import TruthLib.RigidityReflectionUniversal

/-! One executable-in-the-computability-sense step for the actual
unrestricted Foundation/AlphaCentauri reflection progression, then the
external standard iteration. This does not assert an internal
nonstandard stage-recursion theorem or HBL for a packed checker. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def stageCore (z : ℕ × ℕ) : ℕ × ℕ := nextAxiomCodes (z, provRaw z)

theorem stageCore_computable : Computable stageCore := by
  unfold stageCore
  exact nextAxiomCodes_computable.comp (Computable.id.pair provRaw_computable)

theorem stageCore_quote (n : ℕ) : stageCore (stageCodes n) = stageCodes (n+1) := by
  have h : provRaw (stageCodes n) = Encodable.encode (stage n).standardProvability.prov := by
    rw [stageCodes, axiomCodes, provRaw_quote, Sentence.quote_eq_encode_nat]
  calc
    _ = nextAxiomCodes (stageCodes n, Encodable.encode (stage n).standardProvability.prov) :=
      congrArg (fun t => nextAxiomCodes (stageCodes n,t)) h
    _ = _ := nextAxiomCodes_quote n

noncomputable def iterateStages (n : ℕ) : ℕ × ℕ :=
  Nat.rec (stageCodes 0) (fun _ ih => stageCore ih) n

theorem iterateStages_quote (n : ℕ) : iterateStages n = stageCodes n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change stageCore (iterateStages n) = stageCodes (n+1)
    exact (congrArg stageCore ih).trans (stageCore_quote n)

theorem iterateStages_computable : Computable iterateStages := by
  have hh : Computable₂ (fun (_ : ℕ) (p : ℕ × (ℕ × ℕ)) => stageCore p.2) :=
    ((stageCore_computable.comp (Computable.snd (α := ℕ) (β := ℕ × ℕ))).comp
      (Computable.snd (α := ℕ) (β := ℕ × (ℕ × ℕ)))).to₂
  exact Computable.nat_rec Computable.id (Computable.const (stageCodes 0)) hh

theorem stageCodes_computable : Computable stageCodes :=
  iterateStages_computable.of_eq iterateStages_quote

theorem stageProvQuote_computable : Computable stageProvQuote :=
  (provRaw_computable.comp stageCodes_computable).of_eq (fun n =>
    provRaw_quote (stage n))

/-- The theorem set of the actual unrestricted external union is r.e. -/
theorem omega_theorems_re : REPred (· ∈ omega.theory) :=
  re_of_stageProvQuote_computable stageProvQuote_computable

end TruthLib.RigidityFullReflection
