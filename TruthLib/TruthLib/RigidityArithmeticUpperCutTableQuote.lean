import TruthLib.RigidityArithmeticUpperCutTableFunctions
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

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
local notation "Hh" => RelativeHenkinSet U ι hι ind oracle
local notation "Dh" => RelativeDomain U ι hι ind oracle

open SatBlock
local notation "Sh" => RelativeHenkinSatisfies U ι hι ind oracle

local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "vv" => cutInterpTermValue U ax ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle
set_option linter.style.haveILetI false
local notation "NN" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Rv" => relativeTermValue U ι hι ind oracle hU hA h0
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "tr" => cutTableTranslate
local notation "J" => fun c => cutFirstInterpretation (Tarski.Structure.lMap inclusion NN) (point c) (Lc c)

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


variable (c : M)

noncomputable def mixedValuation {n t : M} (ht : IsSemiterm L n t) (s : M) : Dh :=
  vv c (termInstance ht s)

local notation "ev" => mixedValuation U ax ι hι ind oracle hU hA h0 c

include ax hU hA h0 in
theorem mixed_valuation_bvar {n i : M} (hi : i < n) (s : M)
    (ht : IsSemiterm L n (^#i) := IsSemiterm.bvar.mpr hi) :
    ev ht s = (vv c) (Semiterm.fvar (dec s).[i]) := by
  apply congrArg (vv c)
  apply Bootstrapping.Semiterm.ext
  change termSubst L (henkinFvarVec n s) (^#i) = ^&((dec s).[i])
  rw [termSubst_bvar,nth_henkinFvarVec n s i hi]


include ax hU hA h0 in
theorem mixed_valuation_func {k : ℕ} (f : L.Func k) {n : M} {v : Fin k → M}
    (ht : ∀ j, IsSemiterm L n (v j)) (s : M)
    (htf : IsSemiterm L n (^func (k : M) ⌜f⌝ (matrixToVec v)) :=
      IsSemiterm.func.mpr ⟨by simp,isSemitermVec_matrixToVec ht⟩) :
    ev htf s = @Tarski.Structure.func L Dh ((J) c) k f (fun j => ev (ht j) s) := by
  have he : termInstance htf s = Bootstrapping.Semiterm.func f (fun j => termInstance (ht j) s) := by
    apply Bootstrapping.Semiterm.ext
    change termSubst L _ _ = _
    rw [Semiterm.func_val,termSubst_func (by simp) (isSemitermVec_matrixToVec ht).isUTerm,
      termSubstVec_instance ht s]
  unfold mixedValuation
  rw [he]
  exact cutTable_value_func U ax ι hι ind oracle hU hA h0 c f _

include ax hU hA h0 in
theorem mixed_atom {k : ℕ} (R : L.Rel k) {n : M} {v : Fin k → M}
    (ht : ∀ j, IsSemiterm L n (v j)) (s : M) :
    Sh (tr c (^rel (k : M) ⌜R⌝ (matrixToVec v))) n s ↔
      @Tarski.Structure.rel L Dh ((J) c) k R (fun j => ev (ht j) s) := by
  rcases R with R|R
  · cases R with
    | eq =>
      refine (cutTable_mixed_atom U ax ι hι ind oracle hU hA h0 c n s (show L.Rel 2 from .inl .eq) ht).trans ?_
      rw [Matrix.fun_eq_vec_two (fun j => ev (ht j) s)]
      exact (@Tarski.Structure.Eq.eq L Dh NN _
        (relativeModelStructure_eq U ι hι ind oracle hU hA h0) (ev (ht 0) s) (ev (ht 1) s)).symm
    | lt =>
      refine (cutTable_mixed_atom U ax ι hι ind oracle hU hA h0 c n s (show L.Rel 2 from .inl .lt) ht).trans ?_
      rw [Matrix.fun_eq_vec_two (fun j => ev (ht j) s)]
      rfl
  · cases R
    exact cutTable_mixed_atom U ax ι hι ind oracle hU hA h0 c n s _ ht

include ax hU hA h0 in
theorem mixed_quoted_term {n : ℕ} (t : ClosedSemiterm L n) (s : M)
    (a : Fin n → Dh) (ha : ∀ i : Fin n, (dec s).[(((i : ℕ) : M))] = (a i).val)
    (ht : IsSemiterm L (n : M) (⌜t⌝ : M) := by simp [Semiterm.empty_quote_eq]) :
    ev ht s = FirstOrder.Semiterm.val (s := ((J) c)) a Empty.elim t := by
  induction t with
  | bvar i =>
    have hi : ((i : ℕ) : M) < (n : M) := by exact_mod_cast i.isLt
    have hcode : (⌜(#i : ClosedSemiterm L n)⌝ : M) = ^#((i : ℕ) : M) := by simp
    have ht' : IsSemiterm L (n : M) (^#((i : ℕ) : M)) := IsSemiterm.bvar.mpr hi
    have he : ev ht s = ev ht' s := by
      apply congrArg (vv c)
      apply Bootstrapping.Semiterm.ext
      exact congrArg (termSubst L (henkinFvarVec (n : M) s)) hcode
    rw [he,mixed_valuation_bvar U ax ι hι ind oracle hU hA h0 c hi s ht',ha i,
      cutTable_fvar U ax ι hι ind oracle hU hA h0 c,FirstOrder.Semiterm.val_bvar]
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
    have he : ev ht s = ev ht' s := by
      apply congrArg (vv c)
      apply Bootstrapping.Semiterm.ext
      exact congrArg (termSubst L (henkinFvarVec (n : M) s)) hcode
    rw [he,mixed_valuation_func U ax ι hι ind oracle hU hA h0 c f hsub s ht',
      FirstOrder.Semiterm.val_func]
    exact congrArg (@Tarski.Structure.func L Dh ((J) c) k f) (funext fun j => ih j (hsub j))


include ax hU hA h0 in
theorem mixed_quoted_formula {n : ℕ}
    (φ : Semisentence L n) (s : M) (a : Fin n → Dh)
    (ha : ∀ i : Fin n, (dec s).[(((i : ℕ) : M))] = (a i).val) :
    Semiformula.Evalb (s := ((J) c)) a φ ↔ Sh (tr c (⌜φ⌝ : M)) (n : M) s := by
  induction φ using Semiformula.rec' generalizing s with
  | hverum =>
    rw [Sentence.quote_verum]
    exact ⟨fun _ => cutTable_readout_verum U ι hι ind oracle hU hA h0 c _ _,fun _ => by simp⟩
  | hfalsum =>
    rw [Sentence.quote_falsum]
    exact ⟨fun h => by simp at h,fun h => False.elim
      (cutTable_readout_falsum U ι hι ind oracle hU hA h0 c _ _ h)⟩
  | hrel R v =>
    rename_i j k
    have ht (i : Fin k) : IsSemiterm L (j : M) (⌜v i⌝ : M) := by simp [Semiterm.empty_quote_eq]
    have hv i := mixed_quoted_term U ax ι hι ind oracle hU hA h0 c (v i) s a ha (ht i)
    have hq := congrArg (fun p : Bootstrapping.Semiformula M L j => p.val)
      (quote_rel_sentence (V := M) R v)
    rw [Semiformula.eval_rel,
      show (⌜(FirstOrder.Semiformula.rel R v : Semisentence L j)⌝ : M) =
        ^rel (k : M) ⌜R⌝ (matrixToVec fun i => (⌜v i⌝ : M)) from hq]
    exact ((mixed_atom U ax ι hι ind oracle hU hA h0 c R ht s).trans
      (by simp only [funext hv, Function.comp_def])).symm
  | hnrel R v =>
    rename_i j k
    have ht (i : Fin k) : IsSemiterm L (j : M) (⌜v i⌝ : M) := by simp [Semiterm.empty_quote_eq]
    have hv i := mixed_quoted_term U ax ι hι ind oracle hU hA h0 c (v i) s a ha (ht i)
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
    rw [Semiformula.eval_nrel,hn,cutTable_readout_neg U ι hι ind oracle hU hA h0 c _ _ _ hR,
      show (⌜(FirstOrder.Semiformula.rel R v : Semisentence L j)⌝ : M) =
        ^rel (k : M) ⌜R⌝ (matrixToVec fun i => (⌜v i⌝ : M)) from hq]
    exact not_congr (((mixed_atom U ax ι hι ind oracle hU hA h0 c R ht s).trans
      (by simp only [funext hv, Function.comp_def])).symm)
  | hand φ ψ ihφ ihψ =>
    rw [Sentence.quote_and,cutTable_readout_and U ι hι ind oracle hU hA h0 c _ _ _ _
      (by simp) (by simp),LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq]
    exact and_congr (ihφ s a ha) (ihψ s a ha)
  | hor φ ψ ihφ ihψ =>
    rw [Sentence.quote_or,cutTable_readout_or U ι hι ind oracle hU hA h0 c _ _ _ _
      (by simp) (by simp),LogicalConnective.HomClass.map_or,LogicalConnective.Prop.or_eq]
    exact or_congr (ihφ s a ha) (ihψ s a ha)
  | hall φ ih =>
    rename_i j
    have hp : IsSemiformula L ((j : M) + 1) (⌜φ⌝ : M) := by
      simpa only [Nat.cast_succ] using (Sentence.quote_isSemiformula (V := M) φ)
    rw [Sentence.quote_all,cutTable_readout_all U ι hι ind oracle hU hA h0 c _ _ _ hp,
      Semiformula.eval_all]
    apply forall_congr'
    intro y
    exact ih (ppair y.val s) (y :> a) (by intro i; cases i using Fin.cases <;> simp [ha])
  | hexs φ ih =>
    rename_i j
    have hp : IsSemiformula L ((j : M) + 1) (⌜φ⌝ : M) := by
      simpa only [Nat.cast_succ] using (Sentence.quote_isSemiformula (V := M) φ)
    rw [Sentence.quote_ex,cutTable_readout_exs U ι hι ind oracle hU hA h0 c _ _ _ hp,
      Semiformula.eval_ex]
    apply exists_congr
    intro y
    exact ih (ppair y.val s) (y :> a) (by intro i; cases i using Fin.cases <;> simp [ha])



include ax hU hA h0 in
theorem mixed_quoted_sentence (φ : Sentence L) :
    Hh (tr c (⌜φ⌝ : M)) ↔ @FirstOrder.Semiformula.Evalb L Dh 0 ((J) c) ![] φ := by
  have h := mixed_quoted_formula U ax ι hι ind oracle hU hA h0 c φ 0 ![] (fun i => Fin.elim0 i)
  have ht : IsFormula L (tr c (⌜φ⌝ : M)) :=
    old_semiformula (cutInterpretationTable_translate_typed c (by simp : IsFormula L (⌜φ⌝ : M)))
  rw [Nat.cast_zero,relativeHenkinSatisfies_zero_iff U ι hι ind oracle ht] at h
  exact h.symm

end TruthLib.RigidityArithmeticUpper.CutLanguage

