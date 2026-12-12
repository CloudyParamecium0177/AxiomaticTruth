import TruthLib.RigidityArithmeticUpperCutTableSeedSupport
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 180000
set_option maxRecDepth 1600
set_option linter.style.haveILetI false
open Filter
local notation "𝒰" => hyperfilter ℕ
attribute [local instance] seedRawStr seedRawEq seedOps
attribute [local instance] seed_pa

theorem seed_mk_nat (l : ℕ) :
    seedMk (fun _ : ℕ => (l:M)) = (l : SeedExt M) := by
  have h := seed_los_arith (“x. x = ↑l” : ArithmeticSemisentence 1) ![fun _ : ℕ => (l:M)]
  simpa [FirstOrder.Semiformula.Evalb,Arithmetic.numeral_eq_natCast] using h

theorem seed_substNumerals {n : ℕ} (φ : ArithmeticSemisentence n) (v : Fin n → ℕ → M) :
    seedMk (fun k => substNumerals (⌜φ⌝ : M) (fun i => v i k)) =
      substNumerals (⌜φ⌝ : SeedExt M) (seedMk ∘ v) := by
  let y := fun k => substNumerals (⌜φ⌝ : M) (fun i => v i k)
  let a := fun _ : ℕ => (⌜φ⌝ : M)
  have h := seed_los_arith (ssnums (k:=n)).val (y :> a :> v)
  have ha : seedMk a = (⌜φ⌝ : SeedExt M) := by
    simp only [a, Sentence.quote_eq_encode, seed_mk_nat]
  have htrue : ∀ᶠ k in 𝒰, M ⊧/(fun i => (y :> a :> v) i k) (ssnums (k:=n)).val := by
    apply Eventually.of_forall
    intro k
    have hk : (fun i => (y :> a :> v) i k) = y k :> a k :> (fun i => v i k) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl
    rw [hk]
    simp [FirstOrder.Semiformula.Evalb,y,a]
  have e := h.mpr htrue
  simp only [Matrix.comp_vecCons'',ha] at e
  simpa [FirstOrder.Semiformula.Evalb,y,Function.comp_def] using e

theorem seed_pullback (v : ℕ → M)
    (h : SigmaPullback (seedMk (fun k : ℕ => (k:M))) 0 (seedMk v)) :
    ∀ᶠ (k : ℕ) in 𝒰, SigmaPullback (k:M) 0 (v k) := by
  let φ : ArithmeticSemisentence 2 := “x y. !sigmaPullbackGraph x 0 y”
  have hs := seed_los_arith φ ![fun k : ℕ => (k:M),v]
  have he := hs.mp (by simpa [φ,FirstOrder.Semiformula.Evalb,sigmaPullbackGraph_iff] using h)
  simpa [φ,FirstOrder.Semiformula.Evalb,sigmaPullbackGraph_iff] using he

/-- Every arithmetic diagram instance, with all parameters in the
product.  The simultaneous bound is the class of k ↦ k, not an
externally postulated nonstandard rank. -/
theorem seed_product_diagram (hΩ : M↓[ℒₒᵣ] ⊧* omega) :
    letI := fixedSatStructure (seedQ (M:=M))
    ArithmeticDiagramAccepted (M:=SeedExt M) seedAtom := by
  letI := fixedSatStructure (seedQ (M:=M))
  intro n φ a ha
  obtain ⟨v,rfl⟩ : ∃ v : Fin n → ℕ → M, seedMk ∘ v = a := by
    choose v hv using fun i => seed_surjective (a i)
    exact ⟨v,funext hv⟩
  rw [seedAtom_iff,← substNumerals_eq_subst,← seed_substNumerals,seed_los_Q]
  have hs : SigmaPullback (seedMk (fun k : ℕ => (k:M))) 0
      (seedMk (fun k => substNumerals (⌜φ⌝ : M) (fun i => v i k))) := by
    rw [seed_substNumerals,substNumerals_eq_subst]
    let w : SemitermVec (SeedExt M) ℒₒᵣ n 0 :=
      fun i => (𝕹 ((seedMk ∘ v) i) : Term (SeedExt M) ℒₒᵣ)
    have hw : IsSemitermVec ℒₒᵣ (n:SeedExt M) 0 w.val := by simpa using w.isSemitermVec
    exact oldDiagram_std_scope seed_big φ hw
  exact ((seed_pullback _ hs).and ((seed_los_arith φ v).mp ha)).mono
    fun k h => seed_accepts_diagram hΩ k φ _ h.2 h.1

end TruthLib.RigidityArithmeticUpper.CutLanguage
