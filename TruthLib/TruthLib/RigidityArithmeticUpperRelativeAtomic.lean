import TruthLib.RigidityArithmeticUpperRelativeModel

/-! Atomic readout for the interpreted relative term structure at
arbitrary source-internal arity and with coded source assignments. -/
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
local notation "Satₕ" => RelativeHenkinSatisfies T ι hι ind oracle
local notation "Domₕ" => RelativeDomain T ι hι ind oracle
local notation "valₕ" => relativeTermValue T ι hι ind oracle hT hA h0
local notation "Nₕ" => relativeModelStructure T ι hι ind oracle hT hA h0

include hT hA h0 in
omit [L.Eq] [𝗘𝗤 L ⪯ T] in
theorem relativeHenkinSet_conj_iff {k : ℕ} (v : Fin k → Formula M L) :
    Hₕ (Matrix.conj v).val ↔ ∀ i, Hₕ (v i).val := by
  induction k with
  | zero =>
    have hp : T.internalize M ⊢ (⊤ : Formula M L) := by simp
    simpa using relativeHenkinSet_of_internal_proof T ι hι ind oracle hT hA h0 hp
  | succ k ih =>
    rw [Matrix.conj,relativeHenkinSet_and_iff T ι hι ind oracle hT hA h0,ih,Fin.forall_fin_succ]
    exact Iff.rfl

include hT hA h0 in
theorem relative_equal_func {k : ℕ} (f : L.Func k) {s u : SemitermVec M L k 0}
    (h : ∀ i, Hₕ (Semiformula.equal (s i) (u i)).val) :
    Hₕ (Semiformula.equal (Semiterm.func f s) (Semiterm.func f u)).val :=
  relativeHenkinSet_of_internal_imp T ι hι ind oracle hT hA h0
    (tprovable_equal_func_imp T f s u)
    ((relativeHenkinSet_conj_iff T ι hι ind oracle hT hA h0 _).mpr h)

include hT hA h0 in
private theorem relative_rel_imp {k : ℕ} (R : L.Rel k) {s u : SemitermVec M L k 0}
    (h : ∀ i, Hₕ (Semiformula.equal (s i) (u i)).val)
    (hs : Hₕ (Semiformula.rel R s).val) : Hₕ (Semiformula.rel R u).val :=
  relativeHenkinSet_modus_ponens T ι hι ind oracle hT hA h0 hs <|
    relativeHenkinSet_of_internal_imp T ι hι ind oracle hT hA h0
      (tprovable_rel_congr_imp T R s u)
      ((relativeHenkinSet_conj_iff T ι hι ind oracle hT hA h0 _).mpr h)

include hT hA h0 in
theorem relative_rel_iff {k : ℕ} (R : L.Rel k) {s u : SemitermVec M L k 0}
    (h : ∀ i, Hₕ (Semiformula.equal (s i) (u i)).val) :
    Hₕ (Semiformula.rel R s).val ↔ Hₕ (Semiformula.rel R u).val :=
  ⟨relative_rel_imp T ι hι ind oracle hT hA h0 R h,
    relative_rel_imp T ι hι ind oracle hT hA h0 R
      (fun i => relative_equal_symm T ι hι ind oracle hT hA h0 (h i))⟩

omit [L.Eq] [Tarski.Structure.ORing K M] [K.ORing] [𝗘𝗤 L ⪯ T] in
noncomputable def termInstance {n t : M} (ht : IsSemiterm L n t) (s : M) : Term M L :=
  ⟨termSubst L (henkinFvarVec n s) t,
    (isSemitermVec_henkinFvarVec L n s).termSubst ht⟩

noncomputable def relativeValuation {n t : M} (ht : IsSemiterm L n t) (s : M) : Domₕ :=
  valₕ (termInstance ht s)

local notation "evalTermₕ" => relativeValuation T ι hι ind oracle hT hA h0

omit [L.Eq] [Tarski.Structure.ORing K M] [K.ORing] [𝗘𝗤 L ⪯ T] in
private theorem termSubstVec_instance {n : M} {k : ℕ} {v : Fin k → M}
    (ht : ∀ j, IsSemiterm L n (v j)) (s : M) :
    termSubstVec L (k : M) (henkinFvarVec n s) (matrixToVec v) =
      SemitermVec.val (fun j => termInstance (ht j) s) := by
  have hv := (isSemitermVec_matrixToVec ht).isUTerm
  apply nth_ext' (k : M) (by simp [hv]) (by simp)
  intro i hi
  obtain ⟨j,rfl⟩ := eq_nat_of_lt_nat hi
  have hj : j < k := by exact_mod_cast hi
  rw [nth_termSubstVec hv hi]
  have he := SemitermVec.val_nth_eq (fun j => termInstance (ht j) s) ⟨j,hj⟩
  beta_reduce at he
  rw [he,matrixToVec_nth v ⟨j,hj⟩]
  rfl

include hT hA h0 in
theorem relative_valuation_bvar {n i : M} (hi : i < n) (s : M)
    (ht : IsSemiterm L n (^#i) := IsSemiterm.bvar.mpr hi) :
    evalTermₕ ht s = valₕ (Semiterm.fvar (dec s).[i]) := by
  apply congrArg (relativeTermValue T ι hι ind oracle hT hA h0)
  apply Bootstrapping.Semiterm.ext
  change termSubst L (henkinFvarVec n s) (^#i) = ^&((dec s).[i])
  rw [termSubst_bvar,nth_henkinFvarVec n s i hi]

include hT hA h0 in
theorem relative_valuation_fvar (n x s : M)
    (ht : IsSemiterm L n (^&x) := IsSemiterm.fvar n x) :
    evalTermₕ ht s = valₕ (Semiterm.fvar x) := by
  apply congrArg (relativeTermValue T ι hι ind oracle hT hA h0)
  apply Bootstrapping.Semiterm.ext
  simp [termInstance]

include hT hA h0 in
theorem relative_valuation_func {k : ℕ} (f : L.Func k) {n : M} {v : Fin k → M}
    (ht : ∀ j, IsSemiterm L n (v j)) (s : M)
    (htf : IsSemiterm L n (^func (k : M) ⌜f⌝ (matrixToVec v)) :=
      IsSemiterm.func.mpr ⟨by simp,isSemitermVec_matrixToVec ht⟩) :
    evalTermₕ htf s = @Tarski.Structure.func L Domₕ Nₕ k f (fun j => evalTermₕ (ht j) s) := by
  change valₕ (termInstance htf s) =
    valₕ (Semiterm.func f (fun j => Semiterm.fvar (evalTermₕ (ht j) s).val) : Term M L)
  have he : termInstance htf s = Semiterm.func f (fun j => termInstance (ht j) s) := by
    apply Bootstrapping.Semiterm.ext
    change termSubst L _ _ = _
    rw [Semiterm.func_val,termSubst_func (by simp) (isSemitermVec_matrixToVec ht).isUTerm,
      termSubstVec_instance ht s]
  rw [he,relativeTermValue_eq_iff]
  exact relative_equal_func T ι hι ind oracle hT hA h0 f
    (fun j => relativeTermValue_spec T ι hι ind oracle hT hA h0 (termInstance (ht j) s))

include hT hA h0 in
theorem relative_satisfies_atomic {k : ℕ} (R : L.Rel k) {n : M} {v : Fin k → M}
    (ht : ∀ j, IsSemiterm L n (v j)) (s : M) :
    Satₕ (^rel (k : M) ⌜R⌝ (matrixToVec v)) n s ↔
      @Tarski.Structure.rel L Domₕ Nₕ k R (fun j => evalTermₕ (ht j) s) := by
  have hv := (isSemitermVec_matrixToVec ht).isUTerm
  rw [RelativeHenkinSatisfies,substs_rel (by simp) hv,termSubstVec_instance ht s,
    ← Semiformula.rel_val]
  exact relative_rel_iff T ι hι ind oracle hT hA h0 R
    (fun j => relativeTermValue_spec T ι hι ind oracle hT hA h0 (termInstance (ht j) s))

end TruthLib.RigidityArithmeticUpper.RelativeHenkin
