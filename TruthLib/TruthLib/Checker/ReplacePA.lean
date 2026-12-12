module

public import TruthLib.Checker.Boundary
public import TruthLib.Checker.ReplaceVerify

/-!
# Computed certificate transfer between the two PA presentations

All formulas in this file use one common internal syntax in Lean 4.36.
In particular the result does not identify all codes in a second toolchain.
Each seed below is one fixed natural number, the code of a standard proof.
Those large numbers are specified by proofs, not evaluated as decimal
integers; the executable three-input program also works for any supplied
seed passing the indicated check.
-/

@[expose] public section
namespace TruthLib.Checker.Legacy
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
noncomputable section

/-- Labels of the two non-shared arithmetic leaves. -/
def oldLabel : ℕ := ⌜unboundedGap⌝
def newLabel : ℕ := ⌜PeanoMinus.Axiom.addEqOfLt⌝

theorem modern_gap_derivable : 𝗣𝗔 ⊢ unboundedGap :=
  Entailment.WeakerThan.pbl modern_proves_unbounded

theorem legacy_gap_derivable : pa ⊢ PeanoMinus.Axiom.addEqOfLt :=
  have : minus ⪯ pa := Entailment.WeakerThan.ofSubset fun _ h ↦ Or.inl h
  Entailment.WeakerThan.pbl minus_proves_bounded

def toModernSeed : ℕ := ⌜(Classical.choice modern_gap_derivable : 𝗣𝗔.Proof unboundedGap)⌝
def toLegacySeed : ℕ :=
  ⌜(Classical.choice legacy_gap_derivable : pa.Proof PeanoMinus.Axiom.addEqOfLt)⌝

theorem toModernSeed_checked : Proof 𝗣𝗔 toModernSeed oldLabel :=
  proof_of_quote_proof (Classical.choice modern_gap_derivable)

theorem toLegacySeed_checked : Proof pa toLegacySeed newLabel :=
  proof_of_quote_proof (Classical.choice legacy_gap_derivable)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def toModern (d : V) := Replace.run (oldLabel : V) (toModernSeed : V) d
def toLegacy (d : V) := Replace.run (newLabel : V) (toLegacySeed : V) d

theorem toModern_primrec : Primrec (toModern : ℕ → ℕ) :=
  Replace.run_primrec _ _

theorem toLegacy_primrec : Primrec (toLegacy : ℕ → ℕ) :=
  Replace.run_primrec _ _

theorem toModern_eq (d : ℕ) :
    (Replace.translate oldLabel toModernSeed d : V) = toModern (d : V) :=
  Replace.cast_translate _ _ _

theorem toLegacy_eq (d : ℕ) :
    (Replace.translate newLabel toLegacySeed d : V) = toLegacy (d : V) :=
  Replace.cast_translate _ _ _

private theorem left_leaf (p : V) (hp : p ≠ (oldLabel : V)) :
    p ∈ pa.Δ₁Class → p ∈ 𝗣𝗔.Δ₁Class :=
  old_off_gap p (by simpa only [oldLabel,Sentence.coe_quote_eq_quote] using hp)

private theorem right_leaf (p : V) (hp : p ≠ (newLabel : V)) :
    p ∈ 𝗣𝗔.Δ₁Class → p ∈ pa.Δ₁Class :=
  new_off_gap p (by simpa only [newLabel,Sentence.coe_quote_eq_quote] using hp)

theorem toModern_derivation {d k : V} (hd : Finite.Derivation pa k d) :
    fstIdx (toModern d) = fstIdx d ∧ Finite.Derivation 𝗣𝗔 k (toModern d) :=
  Replace.derivation (Replace.seed toModernSeed_checked k)
    (fun p hp ↦ Or.imp_left (left_leaf p hp)) hd

theorem toLegacy_derivation {d k : V} (hd : Finite.Derivation 𝗣𝗔 k d) :
    fstIdx (toLegacy d) = fstIdx d ∧ Finite.Derivation pa k (toLegacy d) :=
  Replace.derivation (Replace.seed toLegacySeed_checked k)
    (fun p hp ↦ Or.imp_left (right_leaf p hp)) hd

theorem toModern_finite {d k p : V} (hd : Finite.Proof pa k d p) :
    Finite.Proof 𝗣𝗔 k (toModern d) p :=
  let r := toModern_derivation hd.2
  ⟨r.1.trans hd.1,r.2⟩

theorem toLegacy_finite {d k p : V} (hd : Finite.Proof 𝗣𝗔 k d p) :
    Finite.Proof pa k (toLegacy d) p :=
  let r := toLegacy_derivation hd.2
  ⟨r.1.trans hd.1,r.2⟩

theorem toModern_proof {d p : V} (hd : Proof pa d p) :
    Proof 𝗣𝗔 (toModern d) p :=
  (Finite.proof_empty _ _ _).mp <| toModern_finite ((Finite.proof_empty _ _ _).mpr hd)

theorem toLegacy_proof {d p : V} (hd : Proof 𝗣𝗔 d p) :
    Proof pa (toLegacy d) p :=
  (Finite.proof_empty _ _ _).mp <| toLegacy_finite ((Finite.proof_empty _ _ _).mpr hd)

/-- The general simulation of the previous round is not used. -/
theorem replay_same_list (k s : V) :
    Finite.Derivable pa k s ↔ Finite.Derivable 𝗣𝗔 k s := by
  constructor
  · rintro ⟨d,rfl,hd⟩
    exact ⟨toModern d,toModern_derivation hd⟩
  · rintro ⟨d,rfl,hd⟩
    exact ⟨toLegacy d,toLegacy_derivation hd⟩

theorem isigma1_toModern :
    𝗜𝚺₁ ⊢ Replace.verified pa 𝗣𝗔 oldLabel toModernSeed :=
  Replace.verify toModernSeed_checked fun _ _ _ ↦ left_leaf

theorem isigma1_toLegacy :
    𝗜𝚺₁ ⊢ Replace.verified 𝗣𝗔 pa newLabel toLegacySeed :=
  Replace.verify toLegacySeed_checked fun _ _ _ ↦ right_leaf

theorem PA_toModern : 𝗣𝗔 ⊢ Replace.verified pa 𝗣𝗔 oldLabel toModernSeed :=
  Entailment.WeakerThan.pbl isigma1_toModern

theorem PA_toLegacy : 𝗣𝗔 ⊢ Replace.verified 𝗣𝗔 pa newLabel toLegacySeed :=
  Entailment.WeakerThan.pbl isigma1_toLegacy

/-- The exact one-node counterexample of `Boundary` is repaired by a
specific weakening. Its old number cannot be the output. -/
theorem gap_repaired (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    let p : V := ⌜unboundedGap⌝
    let d := axm {p} p
    toModern d = wkRule {p} (toModernSeed : V) ∧
      Proof 𝗣𝗔 (toModern d) p ∧ toModern d ≠ d := by
  obtain ⟨yes,no⟩ := same_number_fails V
  have h := toModern_proof yes
  dsimp only
  refine ⟨?_,h,fun e ↦ no (e ▸ h)⟩
  rw [toModern,oldLabel,Sentence.coe_quote_eq_quote,Replace.run_hit]

end
end TruthLib.Checker.Legacy
