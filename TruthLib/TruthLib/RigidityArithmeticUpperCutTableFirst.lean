import TruthLib.RigidityArithmeticUpperCutTableZero
import TruthLib.RigidityArithmeticUpperCutTableStages
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
set_option maxHeartbeats 700000
open TruthLib.RigidityFullReflection

variable (T : ArithmeticTheory) [T.Δ₁]
variable (ax : ∀ p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class (V := M), p ∈ T.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hT : ∀ p ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence p)
variable (hA : ∀ q : M, oracle.Evalb ![q] → (ℒₒᵣ).IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))
local notation "H" => RelativeHenkinSet T ι hι ind oracle

include ax hT hA h0 in
theorem first_PA_accepted {p : M} (hp : IsFormula ℒₒᵣ p)
    (h : Provable (𝗣𝗔 : ArithmeticTheory) p) : H p := by
  exact relativeHenkinSet_of_internal_proof T ι hι ind oracle hT hA h0
    (p := (⟨p,hp⟩ : Formula M ℒₒᵣ)) (tprovable_iff_provable.mpr
      (Derivable.of_ss (fun {_} h' => ax _ h') h.toDerivable).toProvable)

include ax hT hA h0 in
theorem first_arithmetic_accepted {p : M} (hp : (ℒₒᵣ).IsSentence p) (hh : H p) :
    H (cutTableTranslate 0 p) := by
  have hq := cutInterpretationTable_translate_typed 0 (old_formula hp.1).1
  have he := first_PA_accepted T ax ι hι ind oracle hT hA h0
    (IsSemiformula.iff.mpr ⟨hp.1,hq⟩) (cutTable_old_PA 0 hp.1)
  let P : Formula M ℒₒᵣ := ⟨p,hp.1⟩
  let Q : Formula M ℒₒᵣ := ⟨cutTableTranslate 0 p,hq⟩
  have hx : H ((P 🡒 Q) ⋏ (Q 🡒 P)).val := he
  have hm := (relativeHenkinSet_and_iff T ι hι ind oracle hT hA h0).mp hx
  exact relativeHenkinSet_modus_ponens T ι hι ind oracle hT hA h0 hh hm.1

include ax hT hA h0 in
theorem first_cutbase_accepted {p : M} (hp : p ∈ (cutBase T).Δ₁Class) :
    H (cutTableTranslate 0 p) := by
  change p ∈ (cutLift T ∪ 𝗘𝗤 L).Δ₁Class at hp
  rcases Theory.Δ₁Class.mem_union.mp hp with h|h
  · have hb := ((cutLift_mem_iff T).mp h).1
    have hs := hT p hb
    apply first_arithmetic_accepted T ax ι hι ind oracle hT hA h0 hs
    apply relativeHenkinSet_of_derivable T ι hι ind oracle hT hA h0 (s:=(∅ : M)) hs.1 (by simp)
    exact relativeDerivable_of_native T (Derivable.by_axm (by simp [hs.1]) p (by simp) hb)
  · exact first_PA_accepted T ax ι hι ind oracle hT hA h0
      (cutInterpretationTable_translate_typed 0 (cutBase_sentential T hp).1) (cutTable_EQ_PA h)

include ι hι ind ax hT hA h0 in
theorem first_cutbase_consistent :
    RelativeConsistent (cutBase T) (fun p : M => oracle.Evalb ![p]) := by
  let lt : Semisentence K 2 := FirstOrder.Semiformula.lMap ι “x y. x < y”
  let bit : Semisentence K 2 := FirstOrder.Semiformula.lMap ι “x y. x ∈ y”
  have hc : LocallyCoded (fun p : M => oracle.Evalb ![p]) := by
    apply locallyCoded_of_inductionScheme oracle lt bit (fun _ => Iff.rfl) ?_ ?_ ind
    · intro i j
      simp [lt,eval_lift ι hι,FirstOrder.Semiformula.Evalb]
    · intro i j
      simp [bit,eval_lift ι hι,FirstOrder.Semiformula.Evalb]
  apply (relativeConsistent_iff_finite (cutBase T) hc).mpr
  intro f hf
  rintro ⟨d,he,hD⟩
  obtain ⟨g,hg,hgD⟩ := cutProof_finite_rebase (cutBase T) hD
  have hax : ∀ p ∈ g, L.IsSentence p ∧ H (cutTableTranslate 0 p) := by
    intro p hp
    rcases hg p hp with h|h
    · exact ⟨cutBase_sentential T h,first_cutbase_accepted T ax ι hι ind oracle hT hA h0 h⟩
    · have ha := hA p (hf p h)
      exact ⟨old_sentence ha,first_arithmetic_accepted T ax ι hι ind oracle hT hA h0 ha
        (relativeHenkinSet_oracle_axiom T ι hι ind oracle hT hA h0 (hf p h))⟩
  have hs := cutProof_discharge (fun p hp => (hax p hp).1) hgD
  rw [he] at hs
  have hh : Derivable (∅ : Theory L) (insert (^⊥ : M) (negatives (L := L) g)) :=
    hs.ofSetEq (fun x => by simp)
  have h := cutProof_translate 0 hh
  rw [translateSet_insert,translate_falsum] at h
  have htrue : H (^⊤ : M) :=
    relativeHenkinSet_of_derivable T ι hι ind oracle hT hA h0 (by simp)
      (s := (∅ : M)) (by simp)
      (relativeDerivable_of_native T (Derivable.verum (by simp) (by simp)))
  apply (relativeHenkinSet_neg_iff T ι hι ind oracle hT hA h0
    (p := (^⊥ : M)) (by simp)).mp (by simpa using htrue)
  apply relativeHenkinSet_of_derivable T ι hι ind oracle hT hA h0 (by simp) _
    (relativeDerivable_of_native T (Derivable.of_ss (fun {_} h' => ax _ h') h))
  intro z hz
  obtain ⟨r,hr,rfl⟩ := mem_translateSet_iff.mp hz
  obtain ⟨p,hp,rfl⟩ := mem_negatives.mp hr
  have hx := hax p hp
  rw [translate_neg (cutInterpretationTable_typed (0:M)) hx.1.1,
    IsUFormula.neg_neg (cutInterpretationTable_translate_typed 0 hx.1.1).isUFormula]
  exact hx.2

end TruthLib.RigidityArithmeticUpper.CutLanguage
