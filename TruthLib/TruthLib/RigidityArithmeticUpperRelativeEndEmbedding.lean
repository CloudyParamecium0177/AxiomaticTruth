import TruthLib.RigidityArithmeticUpperRelativeCutTruth
import TruthLib.RigidityArithmeticUpperRelativeCutDisj
import AlphaCentauri.Model.Basic
/-! The actual proper elementary arithmetic end embedding into the
relative Cut Henkin model under the literal diagram hypotheses. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (U : Theory L) [U.Δ₁] [𝗘𝗤 L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
local notation "Hₕ" => RelativeHenkinSet U ι hι ind oracle
local notation "Nₕ" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Domₕ" => RelativeDomain U ι hι ind oracle
local notation "valₕ" => relativeTermValue U ι hι ind oracle hU hA h0

local notation "Nₐ" => Tarski.Structure.lMap inclusion Nₕ
local notation "pₕ" => relativeCutPoint U ι hι ind oracle hU hA h0

@[instance_reducible] noncomputable def relativeCutORing : ORingStructure Domₕ where
  zero := (Nₐ).func Language.Zero.zero ![]
  one := (Nₐ).func Language.One.one ![]
  add a b := (Nₐ).func Language.Add.add ![a,b]
  mul a b := (Nₐ).func Language.Mul.mul ![a,b]
  lt a b := (Nₐ).rel Language.LT.lt ![a,b]

theorem relativeCutORing_structure :
    letI := relativeCutORing U ι hι ind oracle hU hA h0
    (inferInstance : Tarski.Structure ℒₒᵣ Domₕ) = Nₐ := by
  let := relativeCutORing U ι hι ind oracle hU hA h0
  ext k f v
  · cases f with
    | zero => rw [Matrix.empty_eq v]; rfl
    | one => rw [Matrix.empty_eq v]; rfl
    | add => rw [Matrix.fun_eq_vec_two v]; rfl
    | mul => rw [Matrix.fun_eq_vec_two v]; rfl
  · cases f with
    | eq =>
      rw [Matrix.fun_eq_vec_two v]
      exact (@Tarski.Structure.Eq.eq L Domₕ Nₕ _ (relativeModelStructure_eq U ι hι ind oracle hU hA h0)
        (v 0) (v 1)).symm
    | lt => rw [Matrix.fun_eq_vec_two v]; rfl

include ax in
private theorem elementary_for_orings (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
    {n : ℕ} (φ : ArithmeticSemisentence n) (a : Fin n → M) :
    letI := relativeCutORing U ι hι ind oracle hU hA h0
    (Domₕ ⊧/(pₕ ∘ a) φ) ↔ (M ⊧/a φ) := by
  let := relativeCutORing U ι hι ind oracle hU hA h0
  change Semiformula.Evalb (s := inferInstance) (pₕ ∘ a) φ ↔ (M ⊧/a φ)
  rw [relativeCutORing_structure U ι hι ind oracle hU hA h0]
  exact relative_cut_elementary_semantics U ax ι hι ind oracle hU hA h0 hDiag φ a

include ax in
/-- The structural embedding has precisely the numeral-point function. -/
noncomputable def relativeCutEmbedding (hDiag : ArithmeticDiagramAccepted (M := M) oracle) :
    letI := relativeCutORing U ι hι ind oracle hU hA h0
    M ↪ₛ[ℒₒᵣ] Domₕ := by
  letI := relativeCutORing U ι hι ind oracle hU hA h0
  have el {n : ℕ} (φ : ArithmeticSemisentence n) (a : Fin n → M) :
      (Domₕ ⊧/(pₕ ∘ a) φ) ↔ (M ⊧/a φ) :=
    elementary_for_orings U ax ι hι ind oracle hU hA h0 hDiag φ a
  refine {toFun := pₕ, toFun_inj := ?_, func' := ?_, rel' := ?_, rel_inv' := ?_}
  · intro k f v
    let F : ArithmeticSemisentence (k+1) :=
      (Semiformula.Operator.Eq.eq (L := ℒₒᵣ)).operator ![(#0 : ClosedSemiterm ℒₒᵣ (k+1)),
        FirstOrder.Semiterm.func f (fun i => #i.succ)]
    let a : Fin (k+1) → M := Tarski.Structure.func f v :> v
    have hv : M ⊧/a F := by simp [F,a,FirstOrder.Semiterm.val_func,Function.comp_def]
    have ht := (el F a).mpr hv
    simpa [F,a,FirstOrder.Semiterm.val_func,Function.comp_def] using ht
  · intro k r v h
    have hr := (el (Semiformula.rel r Semiterm.bvar) v).mpr (by
      simpa [Semiformula.eval_rel,Function.comp_def] using h)
    simpa [Semiformula.eval_rel,Function.comp_def] using hr
  · intro a b h
    have hh := el (“x y. x = y” : ArithmeticSemisentence 2) (![a,b] : Fin 2 → M)
    exact hh.mp (by simpa [Function.comp_def] using h)
  · intro k r v h
    have hr := (el (Semiformula.rel r Semiterm.bvar) v).mp (by
      simpa [Semiformula.eval_rel,Function.comp_def] using h)
    simpa [Semiformula.eval_rel,Function.comp_def] using hr

include ax in
theorem relativeCutEmbedding_elementary (hDiag : ArithmeticDiagramAccepted (M := M) oracle) :
    letI := relativeCutORing U ι hι ind oracle hU hA h0
    IsElementary (fun {_} _ => True) (relativeCutEmbedding U ax ι hι ind oracle hU hA h0 hDiag) := by
  let := relativeCutORing U ι hι ind oracle hU hA h0
  apply IsElementary.of_rew
  intro n k φ _ w a
  exact elementary_for_orings U ax ι hι ind oracle hU hA h0 hDiag (w ▹ φ) a

variable (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
variable (scope : M → Prop) (S : M → M → Prop)
variable (GR : ∀ p : M, (ℒₒᵣ).IsSentence p → scope p →
      RelativeProvable (𝗣𝗔 : ArithmeticTheory) (oldDiagram (L := ℒₒᵣ) scope S) p → S p 0)
variable (oldAccepted : ∀ p, oldDiagram (L := ℒₒᵣ) scope S p → oracle.Evalb ![p])
variable (scopePred : ∀ b : M, scope (oldCutPredecessors b).val)

include ax in
noncomputable def relativeCutEndEmbedding :
    letI := relativeCutORing U ι hι ind oracle hU hA h0
    M ⊆ₑ Domₕ := by
  letI := relativeCutORing U ι hι ind oracle hU hA h0
  apply EndExtension.ofInitial (relativeCutEmbedding U ax ι hι ind oracle hU hA h0 hDiag)
  intro b r hr
  obtain ⟨a,_,ha⟩ := relative_cut_point_initial_of_GR U ι hι ind oracle hU hA h0 scope S
    GR oldAccepted b r (scopePred b) hr
  exact ⟨a,ha⟩

include ax in
theorem relativeCutEndEmbedding_elementary :
    letI := relativeCutORing U ι hι ind oracle hU hA h0
    IsElementary (fun {_} _ => True)
      (relativeCutEndEmbedding U ax ι hι ind oracle hU hA h0 hDiag scope S
        GR oldAccepted scopePred).emb := by
  exact relativeCutEmbedding_elementary U ax ι hι ind oracle hU hA h0 hDiag

include ax in
theorem relativeCutEndEmbedding_proper (hAbove : ∀ a : M, oracle.Evalb ![aboveOld a]) :
    letI := relativeCutORing U ι hι ind oracle hU hA h0
    ¬ Function.Surjective
      (relativeCutEndEmbedding U ax ι hι ind oracle hU hA h0 hDiag scope S
        GR oldAccepted scopePred) := by
  let := relativeCutORing U ι hι ind oracle hU hA h0
  intro h
  obtain ⟨a,ha⟩ := h (valₕ cutName)
  change pₕ a = valₕ cutName at ha
  have hgt : @Tarski.Structure.rel L Domₕ Nₕ 2 cutOrder ![pₕ a,valₕ cutName] :=
    relative_cutoff_above U ι hι ind oracle hU hA h0 hAbove a
  rw [← ha] at hgt
  have he := relative_cut_elementary_semantics U ax ι hι ind oracle hU hA h0 hDiag
    (“x. x < x” : ArithmeticSemisentence 1) (![a] : Fin 1 → M)
  have ht : Semiformula.Evalb (s := Nₐ) (pₕ ∘ (![a] : Fin 1 → M))
      (“x. x < x” : ArithmeticSemisentence 1) := by
    change @Tarski.Structure.rel L Domₕ Nₕ 2 cutOrder ![pₕ a,pₕ a]
    exact hgt
  exact Arithmetic.lt_irrefl a (by simpa using he.mp ht)

end TruthLib.RigidityArithmeticUpper.CutLanguage
