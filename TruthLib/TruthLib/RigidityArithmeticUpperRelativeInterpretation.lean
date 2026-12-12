import TruthLib.RigidityArithmeticUpperRelativeInvariance

/-! The source-definable relative coded readout agrees with the
ordinary semantics of the actual interpreted quotient on each
externally given formula and correctly coded representative assignment. -/
namespace TruthLib.RigidityArithmeticUpper.RelativeHenkin
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable] [L.Eq]
variable (T : Theory L) [T.Δ₁] [𝗘𝗤 L ⪯ T]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hT : ∀ q ∈ T.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))

local notation "Hₕ" => RelativeHenkinSet T ι hι ind oracle
local notation "Domₕ" => RelativeDomain T ι hι ind oracle
local notation "Nₕ" => relativeModelStructure T ι hι ind oracle hT hA h0
local notation "Satₕ" => RelativeHenkinSatisfies T ι hι ind oracle
local notation "evalTermₕ" => relativeValuation T ι hι ind oracle hT hA h0

include hT hA h0 in
theorem relative_quoted_term_readout {n : ℕ} (t : ClosedSemiterm L n) (s : M)
    (a : Fin n → Domₕ) (ha : ∀ i : Fin n, (dec s).[(((i : ℕ) : M))] = (a i).val)
    (ht : IsSemiterm L (n : M) (⌜t⌝ : M) := by simp [Semiterm.empty_quote_eq]) :
    evalTermₕ ht s = FirstOrder.Semiterm.val (s := Nₕ) a Empty.elim t := by
  induction t with
  | bvar i =>
    have hi : ((i : ℕ) : M) < (n : M) := by exact_mod_cast i.isLt
    have hcode : (⌜(#i : ClosedSemiterm L n)⌝ : M) = ^#((i : ℕ) : M) := by simp
    have ht' : IsSemiterm L (n : M) (^#((i : ℕ) : M)) := IsSemiterm.bvar.mpr hi
    have he : evalTermₕ ht s = evalTermₕ ht' s := by
      apply congrArg (relativeTermValue T ι hι ind oracle hT hA h0)
      apply Bootstrapping.Semiterm.ext
      exact congrArg (termSubst L (henkinFvarVec (n : M) s)) hcode
    rw [he,relative_valuation_bvar T ι hι ind oracle hT hA h0 hi s ht',ha i,
      relativeTermValue_fvar,FirstOrder.Semiterm.val_bvar]
  | fvar x => exact x.elim
  | func f v ih =>
    rename_i k
    have hsub (j : Fin k) : IsSemiterm L (n : M) (⌜v j⌝ : M) := by simp [Semiterm.empty_quote_eq]
    have hcode : (⌜(FirstOrder.Semiterm.func f v : ClosedSemiterm L n)⌝ : M) =
        ^func (k : M) ⌜f⌝ (matrixToVec fun j => (⌜v j⌝ : M)) := by
      simp [Semiterm.empty_quote_eq]
      rfl
    have ht' : IsSemiterm L (n : M) (^func (k : M) ⌜f⌝ (matrixToVec fun j => (⌜v j⌝ : M))) :=
      IsSemiterm.func.mpr ⟨by simp,isSemitermVec_matrixToVec hsub⟩
    have he : evalTermₕ ht s = evalTermₕ ht' s := by
      apply congrArg (relativeTermValue T ι hι ind oracle hT hA h0)
      apply Bootstrapping.Semiterm.ext
      exact congrArg (termSubst L (henkinFvarVec (n : M) s)) hcode
    rw [he,relative_valuation_func T ι hι ind oracle hT hA h0 f hsub s ht',
      FirstOrder.Semiterm.val_func]
    exact congrArg (@Tarski.Structure.func L Domₕ Nₕ k f) (funext fun j => ih j (hsub j))

include hT hA h0 in
theorem relative_quoted_formula_readout (std : L.SymbolsStandard M) {n : ℕ}
    (φ : Semisentence L n) (s : M) (a : Fin n → Domₕ)
    (ha : ∀ i : Fin n, (dec s).[(((i : ℕ) : M))] = (a i).val) :
    Semiformula.Evalb (s := Nₕ) a φ ↔ Satₕ (⌜φ⌝ : M) (n : M) s := by
  induction φ using Semiformula.rec' generalizing s with
  | hverum =>
    simp [Sentence.quote_verum,RelativeHenkinSatisfies]
    have hp : T.internalize M ⊢ (⊤ : Formula M L) := by simp
    exact relativeHenkinSet_of_internal_proof T ι hι ind oracle hT hA h0 hp
  | hfalsum =>
    simp [Sentence.quote_falsum,RelativeHenkinSatisfies]
    have hp : T.internalize M ⊢ (⊤ : Formula M L) := by simp
    have hv := relativeHenkinSet_of_internal_proof T ι hι ind oracle hT hA h0 hp
    exact (relativeHenkinSet_neg_iff T ι hι ind oracle hT hA h0
      (show IsFormula L (^⊥ : M) from by simp)).mp (by simpa using hv)
  | hrel R v =>
    rename_i j k
    have ht (i : Fin k) : IsSemiterm L (j : M) (⌜v i⌝ : M) := by simp [Semiterm.empty_quote_eq]
    have hv i := relative_quoted_term_readout T ι hι ind oracle hT hA h0 (v i) s a ha (ht i)
    have hq := congrArg (fun p : Bootstrapping.Semiformula M L j => p.val)
      (quote_rel_sentence (V := M) R v)
    rw [Semiformula.eval_rel,
      show (⌜(FirstOrder.Semiformula.rel R v : Semisentence L j)⌝ : M) =
        ^rel (k : M) ⌜R⌝ (matrixToVec fun i => (⌜v i⌝ : M)) from hq]
    exact ((relative_satisfies_atomic T ι hι ind oracle hT hA h0 R ht s).trans
      (by simp only [funext hv, Function.comp_def])).symm
  | hnrel R v =>
    rename_i j k
    have ht (i : Fin k) : IsSemiterm L (j : M) (⌜v i⌝ : M) := by simp [Semiterm.empty_quote_eq]
    have hv i := relative_quoted_term_readout T ι hι ind oracle hT hA h0 (v i) s a ha (ht i)
    have hq := congrArg (fun p : Bootstrapping.Semiformula M L j => p.val)
      (quote_rel_sentence (V := M) R v)
    have hR : IsSemiformula L (j : M)
        (⌜(FirstOrder.Semiformula.rel R v : Semisentence L j)⌝ : M) := by simp
    have hn : (⌜(FirstOrder.Semiformula.nrel R v : Semisentence L j)⌝ : M) =
        neg L (⌜(FirstOrder.Semiformula.rel R v : Semisentence L j)⌝ : M) := by
      exact congrArg (fun p : Bootstrapping.Semiformula M L j => p.val)
        ((quote_nrel_sentence (V := M) R v).trans
          ((Bootstrapping.Semiformula.neg_rel R _).symm.trans
            (congrArg (fun x : Bootstrapping.Semiformula M L j => ∼x)
              (quote_rel_sentence (V := M) R v).symm)))
    rw [Semiformula.eval_nrel,hn,relativeHenkinSatisfies_neg_iff T ι hι ind oracle hT hA h0 hR,
      show (⌜(FirstOrder.Semiformula.rel R v : Semisentence L j)⌝ : M) =
        ^rel (k : M) ⌜R⌝ (matrixToVec fun i => (⌜v i⌝ : M)) from hq]
    exact not_congr (((relative_satisfies_atomic T ι hι ind oracle hT hA h0 R ht s).trans
      (by simp only [funext hv, Function.comp_def])).symm)
  | hand φ ψ ihφ ihψ =>
    rw [Sentence.quote_and,relativeHenkinSatisfies_and_iff T ι hι ind oracle hT hA h0
      (by simp) (by simp),LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq]
    exact and_congr (ihφ s a ha) (ihψ s a ha)
  | hor φ ψ ihφ ihψ =>
    rw [Sentence.quote_or,relativeHenkinSatisfies_or_iff T ι hι ind oracle hT hA h0
      (by simp) (by simp),LogicalConnective.HomClass.map_or,LogicalConnective.Prop.or_eq]
    exact or_congr (ihφ s a ha) (ihψ s a ha)
  | hall φ ih =>
    rename_i j
    have hp : IsSemiformula L ((j : M) + 1) (⌜φ⌝ : M) := by
      simpa only [Nat.cast_succ] using (Sentence.quote_isSemiformula (V := M) φ)
    rw [Sentence.quote_all,relative_satisfies_all_on_domain T ι hι ind oracle hT hA h0 std hp,
      Semiformula.eval_all]
    apply forall_congr'
    intro y
    exact ih (ppair y.val s) (y :> a) (by intro i; cases i using Fin.cases <;> simp [ha])
  | hexs φ ih =>
    rename_i j
    have hp : IsSemiformula L ((j : M) + 1) (⌜φ⌝ : M) := by
      simpa only [Nat.cast_succ] using (Sentence.quote_isSemiformula (V := M) φ)
    rw [Sentence.quote_ex,relative_satisfies_exists_on_domain T ι hι ind oracle hT hA h0 std hp,
      Semiformula.eval_ex]
    apply exists_congr
    intro y
    exact ih (ppair y.val s) (y :> a) (by intro i; cases i using Fin.cases <;> simp [ha])

end TruthLib.RigidityArithmeticUpper.RelativeHenkin
