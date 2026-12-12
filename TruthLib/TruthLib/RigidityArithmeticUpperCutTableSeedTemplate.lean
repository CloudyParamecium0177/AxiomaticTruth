import TruthLib.RigidityArithmeticUpperCutTableExtension

/-! Standard reader templates used for the initial expansion.  At a
fixed external k the formula really has the designated internal code,
also on models that are not standard.  Uniform reflection, rather than
an assumption of correctness for nonstandard bounded formulas, makes
the associated relative theory consistent. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 900000
set_option maxRecDepth 1600
set_option linter.style.haveILetI false

noncomputable def seedStandard (k : ℕ) : ArithmeticSemisentence 1 :=
  Classical.choose (Language.IsSemisentence.sound (satUnary_closed k))

theorem seedStandard_quote (k : ℕ) :
    (⌜seedStandard k⌝ : Bootstrapping.Semiformula M ℒₒᵣ 1) = satUnary (k : M) := by
  have hq : (⌜seedStandard k⌝ : ℕ) = (satUnary k).val :=
    Classical.choose_spec (Language.IsSemisentence.sound (satUnary_closed k))
  have h := Arithmetic.sigmaOne_upward_absolute M satUnaryGraph ![(satUnary k).val,k]
    ((satUnaryGraph_iff _ _).mpr rfl)
  have he : ((satUnary k).val : M) = (satUnary (k : M)).val := by
    apply (satUnaryGraph_iff _ _).mp
    simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using h
  rw [← hq,Sentence.quote_eq_encode] at he
  apply Bootstrapping.Semiformula.ext
  change (⌜seedStandard k⌝ : M) = _
  simpa [Sentence.quote_eq_encode] using he

def seedAccepted (k : ℕ) (p : M) : Prop :=
  (ℒₒᵣ).IsSentence p ∧ SigmaPullback (k:M) 0 p ∧ M ⊧/![p] (seedStandard k)

noncomputable def seedPredicate (k : ℕ) : ArithmeticSemisentence 1 :=
  (Arithmetic.Bootstrapping.isSentence ℒₒᵣ).sigma.val ⋏
    (sigmaPullbackGraph.val/[↑k,‘0’,#0] ⋏ seedStandard k)

theorem seedPredicate_iff (k : ℕ) (p : M) :
    (seedPredicate k).Evalb ![p] ↔ seedAccepted k p := by
  simp [seedPredicate,seedAccepted,FirstOrder.Semiformula.Evalb,
    Arithmetic.numeral_eq_natCast,Matrix.comp_vecCons'',sigmaPullbackGraph_iff]

theorem seed_compact_reflects (hΩ : M↓[ℒₒᵣ] ⊧* omega) (n : ℕ) :
    M↓[ℒₒᵣ] ⊧* (𝗥𝗙𝗡[(fun {_} _ => True)] (compactStage n)) := by
  refine models_theory_iff.mpr ?_
  intro φ hφ
  apply models_of_provable hΩ
  apply (compactOmega_equiv φ).mp
  apply Entailment.by_axm
  refine Set.mem_iUnion.mpr ⟨n+1,?_⟩
  rw [compactStage_succ]
  exact Or.inr hφ

theorem seed_locallyCoded (k : ℕ) : LocallyCoded (seedAccepted (M := M) k) :=
  locallyCoded_of_inductionScheme (seedPredicate k)
    (“x y. x < y” : ArithmeticSemisentence 2)
    (“x y. x ∈ y” : ArithmeticSemisentence 2)
    (seedPredicate_iff k) (fun _ _ => by simp) (fun _ _ => by simp)
    (Semantics.ModelsSet.union_iff.mp (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) |>.2)

theorem seed_template_proof (n k : ℕ) {p : M} (hp : (ℒₒᵣ).IsSentence p)
    (hr : SigmaPullback (k : M) 0 p) :
    (compactStage n).internalize M ⊢
      (⟨p,hp.isSemiformula⟩ : Formula M ℒₒᵣ) 🡘 inst (seedStandard k) p := by
  simp only [inst,seedStandard_quote,Matrix.constant_eq_singleton]
  exact tprovable_satUnary_all_sentences (compactStage n) (compactStage_includes_PA n) hp hr.2

theorem seed_consistent (hΩ : M↓[ℒₒᵣ] ⊧* omega) (n k : ℕ) :
    RelativeConsistent (compactStage n) (seedAccepted (M := M) k) := by
  letI : 𝗜𝚺₁ ⪯ compactStage n := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance
    (WeakerThan.ofSubset (compactStage_containsPA n))
  apply relative_consistent_of_reflected (G:=seedStandard k)
    (seed_compact_reflects hΩ n) (seed_locallyCoded k) (fun _ h => h.1)
  intro p h
  exact ⟨p,h.2.2,tprovable_iff_provable.mp (seed_template_proof n k h.1 h.2.1)⟩

end TruthLib.RigidityArithmeticUpper.CutLanguage
