import TruthLib.RigidityArithmeticUpperSatInductionReindex
import AlphaCentauri.Reflection.Definability.UniformReflectionCode

/-! Effective readout of a genuine accepted native RFN axiom for
a possibly nonstandard source formula of unary arity. The antecedent
checks an actual proof in target PA, at the literal target numeral
instance of the represented source formula code. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false
set_option maxHeartbeats 450000
set_option maxRecDepth 1400

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def rfnGuardOneTemplate : ArithmeticSemisentence 3 :=
  “p s x. !(ssnums (k := 1)).val s p x”

noncomputable def rfnGuardOne (q : M) : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
  (⌜rfnGuardOneTemplate⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst
    (Fin.cases (𝕹 q) (fun i => Bootstrapping.Semiterm.bvar i))

noncomputable def rfnProvOne (T : ArithmeticTheory) [T.Δ₁] : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
  (⌜(provable T).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 1).subst
    (fun _ => Bootstrapping.Semiterm.bvar 0)

noncomputable def rfnBodyOne (P : Bootstrapping.Semiformula M ℒₒᵣ 1) :
    Bootstrapping.Semiformula M ℒₒᵣ 2 :=
  P.subst (fun _ => Bootstrapping.Semiterm.bvar 1)

private theorem bvarVec_one_eq (k : M) : bvarVec k (1:M) = ?[^#k] := by
  rw [show (1:M) = (1:ℕ) by simp,bvarVec_eq_matrixToVec]
  simp [matrixToVec_succ,Matrix.vecHead,Matrix.vecTail]

theorem rfnGuardOne_val (q : M) :
    (rfnGuardOne q).val =
      subst ℒₒᵣ (^#0 ∷ numeral q ∷ bvarVec 1 (1:M)) (ssnumsCode 1) := by
  have e : (⌜rfnGuardOneTemplate⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3) =
      (⌜(ssnums (k := 1)).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst
        ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0,Bootstrapping.Semiterm.bvar 2] := by
    rw [rfnGuardOneTemplate,typed_quote_rew_subst]
    rfl
  rw [rfnGuardOne,e,Bootstrapping.Semiformula.substs_substs]
  let w : Bootstrapping.SemitermVec M ℒₒᵣ 3 2 :=
    Fin.cases (𝕹 q) (fun i : Fin 2 => Bootstrapping.Semiterm.bvar i)
  let z : Bootstrapping.SemitermVec M ℒₒᵣ 3 3 :=
    ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0,Bootstrapping.Semiterm.bvar 2]
  let z' : Bootstrapping.SemitermVec M ℒₒᵣ 3 2 :=
    ![Bootstrapping.Semiterm.bvar 0,𝕹 q,Bootstrapping.Semiterm.bvar 1]
  have H : (fun i : Fin 3 => (z i).subst w) = z' := by
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [w,z,z',Matrix.cons_val_zero,Matrix.cons_val_succ,Bootstrapping.Semiterm.substs_bvar]
      rw [show (1:Fin 3) = (0:Fin 2).succ by decide,Fin.cases_succ]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp only [w,z,z',Matrix.cons_val_zero,Matrix.cons_val_succ,
          Bootstrapping.Semiterm.substs_bvar,Fin.cases_zero]
      | succ k =>
        have hk : k=0 := Subsingleton.elim _ _
        subst k
        simp only [w,z,z',Matrix.cons_val_zero,Matrix.cons_val_succ,
          Bootstrapping.Semiterm.substs_bvar]
        rfl
  change ((⌜(ssnums (k := 1)).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst
    (fun i => (z i).subst w)).val = _
  rw [H,bvarVec_one_eq,show (1:M) = (1:ℕ) by simp,ssnumsCode_quote]
  simp only [z',Bootstrapping.Semiformula.val_substs,Bootstrapping.SemitermVec.val_cons,
    Bootstrapping.SemitermVec.val_nil,Bootstrapping.Semiterm.bvar_val,Bootstrapping.Arithmetic.val_numeral,
    Fin.val_zero,Fin.val_one, Nat.cast_zero,Nat.cast_one,Sentence.quote_eq]

theorem rfnProvOne_val (T : ArithmeticTheory) [T.Δ₁] :
    (rfnProvOne (M := M) T).val = subst ℒₒᵣ ?[^#0] ⌜T.standardProvability.prov⌝ := by
  simp [rfnProvOne,Sentence.quote_eq,Matrix.constant_eq_singleton,Matrix.vecHead,Matrix.vecTail,
    Bootstrapping.Semiterm.bvar]

theorem rfnBodyOne_val (P : Bootstrapping.Semiformula M ℒₒᵣ 1) :
    (rfnBodyOne P).val = subst ℒₒᵣ (bvarVec 1 (1:M)) P.val := by
  simp [rfnBodyOne,Matrix.constant_eq_singleton,Matrix.vecHead,Matrix.vecTail,
    Bootstrapping.Semiterm.bvar,bvarVec_one_eq]

theorem rfn_one_native_code (T : ArithmeticTheory) [T.Δ₁] (P : Bootstrapping.Semiformula M ℒₒᵣ 1) :
    uniformReflectionCode T 1 P.val =
      ^∀ (^∀ (imp ℒₒᵣ (rfnGuardOne P.val).val (imp ℒₒᵣ (rfnProvOne T).val (rfnBodyOne P).val))) := by
  rw [rfnGuardOne_val,rfnProvOne_val,rfnBodyOne_val,uniformReflectionCode]
  let B := imp ℒₒᵣ (subst ℒₒᵣ (^#0 ∷ numeral P.val ∷ bvarVec 1 (1:M)) (ssnumsCode 1))
    (imp ℒₒᵣ (subst ℒₒᵣ ?[^#0] ⌜T.standardProvability.prov⌝) (subst ℒₒᵣ (bvarVec 1 (1:M)) P.val))
  change qqAlls (^∀ B) (1:M) = ^∀ (^∀ B)
  conv_lhs => arg 2; rw [←zero_add (1:M)]
  simp only [qqAlls_succ',qqAlls_zero]

private theorem native_packNames_one (a : M) : packNames 1 ![a] = ppair a 0 := by
  simp [packNames]

private theorem native_packNames_two (a b : M) : packNames 2 ![a,b] = ppair a (ppair b 0) := by
  simp [packNames,Matrix.vecTail,Function.comp_def]

variable (U : Theory CutLanguage.L) [U.Δ₁] [𝗘𝗤 CutLanguage.L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
variable (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "H" => RelativeHenkinSet U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0

include ax hDiag in
theorem rfnGuardOne_readout (q : M) (y x : D) :
    letI := Ar
    letI := Pm
    S (rfnGuardOne q).val 2 (ppair y.val (ppair x.val 0)) ↔
      y = substNumerals (point q) ![x] := by
  letI := Ar
  letI := Pm
  let w : Fin 2 → D := ![y,x]
  let z : Fin 3 → D := ![point q,y,x]
  have hw : (fun i : Fin 2 => (w i).val) = ![y.val,x.val] := by
    apply funext; simp [Fin.forall_fin_succ,w]
  have hz : Fin.cases (point q).val (fun i : Fin 2 => (w (id i)).val) =
      (fun i : Fin 3 => (z i).val) := by
    apply funext; simp [Fin.forall_fin_succ,w,z]
  have h := relative_numeral_reindex U ax ι hι ind oracle hU hA h0
    (⌜rfnGuardOneTemplate⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3) q id w
  rw [hz,hw] at h
  have h' : S (rfnGuardOne q).val 2 (ppair y.val (ppair x.val 0)) ↔
      S (⌜rfnGuardOneTemplate⌝ : M) 3 (packNames 3 (fun i => (z i).val)) := by
    simpa only [Nat.cast_ofNat,show ((2+1:ℕ):M)=3 by norm_num,rfnGuardOne,id,Sentence.quote_eq,
      native_packNames_two] using h
  refine h'.trans ((relative_packed_old_quote U ι hι ind oracle hU hA h0 rfnGuardOneTemplate z).trans ?_)
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  have e : (fun _ : Fin 1 => x) = ![x] := by funext i; exact (Subsingleton.elim i 0) ▸ rfl
  simp [z,rfnGuardOneTemplate,Matrix.comp_vecCons'',e]

include ax hDiag in
theorem rfnProvOne_readout (T : ArithmeticTheory) [T.Δ₁] (y x : D) :
    letI := Ar
    letI := Pm
    S (rfnProvOne T).val 2 (ppair y.val (ppair x.val 0)) ↔ Provable T y := by
  letI := Ar
  letI := Pm
  have h := relative_bound_reindex U ι hι ind oracle (⌜(provable T).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (fun _ => (0:Fin 2)) ![y.val,x.val]
  have he : (![y.val,x.val] : Fin 2 → M) ∘ (fun _ : Fin 1 => (0:Fin 2)) = ![y.val] := by
    funext i; have e : i=0 := Subsingleton.elim _ _; subst i; rfl
  rw [he] at h
  have hall : ![y.val] = (fun i => (![y] i : D).val) := by
    funext i
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [hall] at h
  have h' : S (rfnProvOne T).val 2 (ppair y.val (ppair x.val 0)) ↔
    S (⌜(provable T).val⌝ : M) 1 (packNames 1 (fun i => (![y] i : D).val)) := by
    simpa only [Sentence.quote_eq,Nat.cast_ofNat,Nat.cast_one,rfnProvOne,native_packNames_two] using h
  have hh := relative_packed_old_quote U ι hι ind oracle hU hA h0 (provable T).val ![y]
  rw [Nat.cast_one] at hh
  refine h'.trans (hh.trans ?_)
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  simp [Semiformula.Evalb]

omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem rfnBodyOne_readout (P : Bootstrapping.Semiformula M ℒₒᵣ 1) (y x : D) :
    S (rfnBodyOne P).val 2 (ppair y.val (ppair x.val 0)) ↔ S P.val 1 (ppair x.val 0) := by
  have h := relative_bound_reindex U ι hι ind oracle P (fun _ => (1:Fin 2)) ![y.val,x.val]
  have he : (![y.val,x.val] : Fin 2 → M) ∘ (fun _ : Fin 1 => (1:Fin 2)) = ![x.val] := by
    funext i; have e : i=0 := Subsingleton.elim _ _; subst i; rfl
  rw [he] at h
  simpa only [rfnBodyOne,Nat.cast_ofNat,Nat.cast_one,native_packNames_two,native_packNames_one] using h

include ax hDiag in
theorem relative_nativeRFN_one (T : ArithmeticTheory) [T.Δ₁] (P : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (hRFN : uniformReflectionCode T 1 P.val ∈ U.Δ₁Class) (x : D) :
    letI := Ar
    letI := Pm
    Provable T (substNumerals (point P.val) ![x]) → S P.val 1 (ppair x.val 0) := by
  letI := Ar
  letI := Pm
  intro hPr
  let B := imp ℒₒᵣ (rfnGuardOne P.val).val (imp ℒₒᵣ (rfnProvOne T).val (rfnBodyOne P).val)
  have hg : IsSemiformula ℒₒᵣ (2:M) (rfnGuardOne P.val).val := by
    exact_mod_cast (rfnGuardOne P.val).isSemiformula
  have hp : IsSemiformula ℒₒᵣ (2:M) (rfnProvOne (M := M) T).val := by
    exact_mod_cast (rfnProvOne (M := M) T).isSemiformula
  have hb : IsSemiformula ℒₒᵣ (2:M) (rfnBodyOne P).val := by exact_mod_cast (rfnBodyOne P).isSemiformula
  have hi : IsSemiformula ℒₒᵣ (2:M) (imp ℒₒᵣ (rfnProvOne T).val (rfnBodyOne P).val) :=
    IsSemiformula.imp.mpr ⟨hp,hb⟩
  have hB : IsSemiformula CutLanguage.L ((0:M)+1+1) B := by
    rw [show (0:M)+1+1=2 by norm_num]
    exact old_semiformula (IsSemiformula.imp.mpr ⟨hg,hi⟩)
  have hQ : IsSemiformula CutLanguage.L ((0:M)+1) (^∀ B) := IsSemiformula.all.mpr hB
  have hNN : IsFormula CutLanguage.L (^∀ (^∀ B)) := IsSemiformula.all.mpr hQ
  have hProof : U.internalize M ⊢ (⟨^∀ (^∀ B),hNN⟩ : Formula M CutLanguage.L) := by
    have hmem : (^∀ (^∀ B) : M) ∈ U.Δ₁Class := by
      change (^∀ (^∀ (imp ℒₒᵣ (rfnGuardOne P.val).val
        (imp ℒₒᵣ (rfnProvOne T).val (rfnBodyOne P).val)))) ∈ U.Δ₁Class
      rw [←rfn_one_native_code T P]
      exact hRFN
    exact ⟨TProof.byAxm hmem⟩
  have hH := relativeHenkinSet_of_internal_proof U ι hι ind oracle hU hA h0 hProof
  have hS : S (^∀ (^∀ B)) 0 0 := by
    exact (relativeHenkinSatisfies_zero_iff U ι hι ind oracle hNN 0).mpr hH
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hQ] at hS
  specialize hS x
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hB] at hS
  specialize hS (substNumerals (point P.val) ![x])
  have he : (0:M)+1+1 = 2 := by norm_num
  rw [he] at hS
  change S (imp ℒₒᵣ (rfnGuardOne P.val).val (imp ℒₒᵣ (rfnProvOne T).val (rfnBodyOne P).val))
    2 (ppair (substNumerals (point P.val) ![x]).val (ppair x.val 0)) at hS
  rw [relative_sat_old_imp U ι hι ind oracle hU hA h0 hg hi,
    relative_sat_old_imp U ι hι ind oracle hU hA h0 hp hb,
    rfnGuardOne_readout U ax ι hι ind oracle hU hA h0 hDiag,
    rfnProvOne_readout U ax ι hι ind oracle hU hA h0 hDiag,
    rfnBodyOne_readout U ι hι ind oracle] at hS
  exact hS rfl hPr

end TruthLib.RigidityArithmeticUpper.SatBlock
