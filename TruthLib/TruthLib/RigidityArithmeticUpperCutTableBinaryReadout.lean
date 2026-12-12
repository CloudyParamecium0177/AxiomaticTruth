import TruthLib.RigidityArithmeticUpperCutTableBinary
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
local notation "Lc" => literalCutSat U ι hι ind oracle
set_option linter.style.haveILetI false
local notation "NN" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Rv" => relativeTermValue U ι hι ind oracle hU hA h0
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
set_option maxHeartbeats 1200000
set_option maxRecDepth 1600
variable (hd : ArithmeticDiagramAccepted (M := M) oracle)
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hd

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem native_packNames_two (a b : M) : packNames 2 ![a,b] = ppair a (ppair b 0) := by
  simp [packNames,Matrix.vecTail]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem native_packNames_three (a b c : M) :
    packNames 3 ![a,b,c] = ppair a (ppair b (ppair c 0)) := by
  simp [packNames,Matrix.vecTail,Function.comp_def]

include ax hd in
theorem rfnGuardTwo_readout (q : M) (y x t : Dh) :
    letI := Ar
    letI := Pm
    Sh (rfnGuardTwo q).val 3 (ppair y.val (ppair x.val (ppair t.val 0))) ↔
      y = substNumerals (point q) ![x,t] := by
  letI := Ar
  letI := Pm
  let w : Fin 3 → Dh := ![y,x,t]
  let z : Fin 4 → Dh := ![point q,y,x,t]
  have hw : (fun i : Fin 3 => (w i).val) = ![y.val,x.val,t.val] := by
    apply funext; simp [Fin.forall_fin_succ,w]
  have hz : Fin.cases (point q).val (fun i : Fin 3 => (w (id i)).val) =
      (fun i : Fin 4 => (z i).val) := by
    apply funext; simp [Fin.forall_fin_succ,w,z]
  have h := relative_numeral_reindex U ax ι hι ind oracle hU hA h0
    (⌜rfnGuardTwoTemplate⌝ : Bootstrapping.Semiformula M ℒₒᵣ 4) q id w
  rw [hz,hw] at h
  have h' : Sh (rfnGuardTwo q).val 3 (ppair y.val (ppair x.val (ppair t.val 0))) ↔
      Sh (⌜rfnGuardTwoTemplate⌝ : M) 4 (packNames 4 (fun i => (z i).val)) := by
    simpa only [Nat.cast_ofNat,show ((3+1:ℕ):M)=4 by norm_num,rfnGuardTwo,id,Sentence.quote_eq,
      native_packNames_three] using h
  refine h'.trans ((relative_packed_old_quote U ι hι ind oracle hU hA h0 rfnGuardTwoTemplate z).trans ?_)
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  simp [z,rfnGuardTwoTemplate,Matrix.comp_vecCons'']

include ax hd in
theorem rfnProvTwo_readout (T : ArithmeticTheory) [T.Δ₁] (y x t : Dh) :
    letI := Ar
    letI := Pm
    Sh (rfnProvTwo T).val 3 (ppair y.val (ppair x.val (ppair t.val 0))) ↔ Provable T y := by
  letI := Ar
  letI := Pm
  have h := relative_bound_reindex U ι hι ind oracle (⌜(provable T).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (fun _ => (0:Fin 3)) ![y.val,x.val,t.val]
  have he : (![y.val,x.val,t.val] : Fin 3 → M) ∘ (fun _ : Fin 1 => (0:Fin 3)) = ![y.val] := by
    funext i; have e : i=0 := Subsingleton.elim _ _; subst i; rfl
  rw [he] at h
  have hall : ![y.val] = (fun i => (![y] i : Dh).val) := by
    funext i
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [hall] at h
  have h' : Sh (rfnProvTwo T).val 3 (ppair y.val (ppair x.val (ppair t.val 0))) ↔
    Sh (⌜(provable T).val⌝ : M) 1 (packNames 1 (fun i => (![y] i : Dh).val)) := by
    simpa only [Sentence.quote_eq,Nat.cast_ofNat,Nat.cast_one,rfnProvTwo,native_packNames_three] using h
  have hh := relative_packed_old_quote U ι hι ind oracle hU hA h0 (provable T).val ![y]
  rw [Nat.cast_one] at hh
  refine h'.trans (hh.trans ?_)
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  simp [Semiformula.Evalb]

omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem rfnBodyTwo_readout (P : Bootstrapping.Semiformula M ℒₒᵣ 2) (y x t : Dh) :
    Sh (rfnBodyTwo P).val 3 (ppair y.val (ppair x.val (ppair t.val 0))) ↔ Sh P.val 2 (ppair x.val (ppair t.val 0)) := by
  have h := relative_bound_reindex U ι hι ind oracle P (Fin.succ : Fin 2 → Fin 3) ![y.val,x.val,t.val]
  have he : (![y.val,x.val,t.val] : Fin 3 → M) ∘ (Fin.succ : Fin 2 → Fin 3) = ![x.val,t.val] := by
    apply funext; simp
  rw [he] at h
  have he' : packNames (2+1) ![y.val,x.val,t.val] = ppair y.val (ppair x.val (ppair t.val 0)) :=
    native_packNames_three _ _ _
  rw [he'] at h
  simpa only [rfnBodyTwo,Nat.cast_ofNat,show ((2+1:ℕ):M) = 3 by norm_num,native_packNames_two] using h

include ax hd in
theorem relative_nativeRFN_two (T : ArithmeticTheory) [T.Δ₁] (P : Bootstrapping.Semiformula M ℒₒᵣ 2)
    (hRFN : uniformReflectionCode T 2 P.val ∈ U.Δ₁Class) (x t : Dh) :
    letI := Ar
    letI := Pm
    Provable T (substNumerals (point P.val) ![x,t]) → Sh P.val 2 (ppair x.val (ppair t.val 0)) := by
  letI := Ar
  letI := Pm
  intro hPr
  let B := imp ℒₒᵣ (rfnGuardTwo P.val).val (imp ℒₒᵣ (rfnProvTwo T).val (rfnBodyTwo P).val)
  have hg : IsSemiformula ℒₒᵣ (3:M) (rfnGuardTwo P.val).val := by
    exact_mod_cast (rfnGuardTwo P.val).isSemiformula
  have hp : IsSemiformula ℒₒᵣ (3:M) (rfnProvTwo (M := M) T).val := by
    exact_mod_cast (rfnProvTwo (M := M) T).isSemiformula
  have hb : IsSemiformula ℒₒᵣ (3:M) (rfnBodyTwo P).val := by exact_mod_cast (rfnBodyTwo P).isSemiformula
  have hi : IsSemiformula ℒₒᵣ (3:M) (imp ℒₒᵣ (rfnProvTwo T).val (rfnBodyTwo P).val) :=
    IsSemiformula.imp.mpr ⟨hp,hb⟩
  have hB : IsSemiformula CutLanguage.L ((0:M)+1+1+1) B := by
    rw [show (0:M)+1+1+1=3 by norm_num]
    exact old_semiformula (IsSemiformula.imp.mpr ⟨hg,hi⟩)
  have hQQ : IsSemiformula CutLanguage.L ((0:M)+1+1) (^∀ B) := IsSemiformula.all.mpr hB
  have hQ : IsSemiformula CutLanguage.L ((0:M)+1) (^∀ (^∀ B)) := IsSemiformula.all.mpr hQQ
  have hNN : IsFormula CutLanguage.L (^∀ (^∀ (^∀ B))) := IsSemiformula.all.mpr hQ
  have hProof : U.internalize M ⊢ (⟨^∀ (^∀ (^∀ B)),hNN⟩ : Formula M CutLanguage.L) := by
    have hmem : (^∀ (^∀ (^∀ B)) : M) ∈ U.Δ₁Class := by
      change (^∀ (^∀ (^∀ (imp ℒₒᵣ (rfnGuardTwo P.val).val
        (imp ℒₒᵣ (rfnProvTwo T).val (rfnBodyTwo P).val))))) ∈ U.Δ₁Class
      rw [←rfn_two_native_code T P]
      exact hRFN
    exact ⟨TProof.byAxm hmem⟩
  have hH := relativeHenkinSet_of_internal_proof U ι hι ind oracle hU hA h0 hProof
  have hS : Sh (^∀ (^∀ (^∀ B))) 0 0 := by
    exact (relativeHenkinSatisfies_zero_iff U ι hι ind oracle hNN 0).mpr hH
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hQ] at hS
  specialize hS t
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hQQ] at hS
  specialize hS x
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hB] at hS
  specialize hS (substNumerals (point P.val) ![x,t])
  have he : (0:M)+1+1+1 = 3 := by norm_num
  rw [he] at hS
  change Sh (imp ℒₒᵣ (rfnGuardTwo P.val).val (imp ℒₒᵣ (rfnProvTwo T).val (rfnBodyTwo P).val))
    3 (ppair (substNumerals (point P.val) ![x,t]).val (ppair x.val (ppair t.val 0))) at hS
  rw [relative_sat_old_imp U ι hι ind oracle hU hA h0 hg hi,
    relative_sat_old_imp U ι hι ind oracle hU hA h0 hp hb,
    rfnGuardTwo_readout U ax ι hι ind oracle hU hA h0 hd,
    rfnProvTwo_readout U ax ι hι ind oracle hU hA h0 hd,
    rfnBodyTwo_readout U ι hι ind oracle] at hS
  exact hS rfl hPr

end TruthLib.RigidityArithmeticUpper.CutLanguage
