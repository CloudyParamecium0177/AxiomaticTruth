import TruthLib.RigidityArithmeticUpperSatNegInductionCode

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def tableGuard : ArithmeticSemisentence 3 := “i s n. i < n”
noncomputable def tableBit : ArithmeticSemisentence 3 := “i s n. i ∈ s”


noncomputable def tablePred (P : Bootstrapping.Semiformula M ℒₒᵣ 1) :
    Bootstrapping.Semiformula M ℒₒᵣ 3 :=
  P.subst (fun j => Bootstrapping.Semiterm.bvar ((fun _ : Fin 1 => (0 : Fin 3)) j))

noncomputable def tableBody (P : Bootstrapping.Semiformula M ℒₒᵣ 1) : M :=
  Bootstrapping.iff ℒₒᵣ (⌜tableBit⌝ : M) ((⌜tableGuard⌝ : M) ^⋏ (tablePred P).val)
noncomputable def tableFullBody (P : Bootstrapping.Semiformula M ℒₒᵣ 1) : M :=
  ^∀ (tableBody P)
noncomputable def tableCode (P : Bootstrapping.Semiformula M ℒₒᵣ 1) : M :=
  ^∃ (tableFullBody P)

theorem tablePred_closed (P : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (hp : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    (ℒₒᵣ).IsSemisentence (3:M) (tablePred P).val := by
  simpa only [Nat.cast_ofNat,tablePred] using
    reindex_no_free_names P (by simpa only [Nat.cast_one] using hp) (fun _ : Fin 1 => (0 : Fin 3))

theorem tableBody_closed (P : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (hp : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    (ℒₒᵣ).IsSemisentence (3:M) (tableBody P) := by
  have hg := Language.IsSemisentence.quote (V:=M) tableGuard
  have hb := Language.IsSemisentence.quote (V:=M) tableBit
  have h := tablePred_closed P hp
  have ha := Language.IsSemisentence.and_iff.mpr ⟨hg,h⟩
  exact Language.IsSemisentence.and_iff.mpr
    ⟨Language.IsSemisentence.imp_iff.mpr ⟨hb,ha⟩,Language.IsSemisentence.imp_iff.mpr ⟨ha,hb⟩⟩

theorem tableFullBody_closed (P : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (hp : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    (ℒₒᵣ).IsSemisentence (2:M) (tableFullBody P) := by
  apply Language.IsSemisentence.all_iff.mpr
  simpa only [show (2:M)+1=3 by norm_num] using tableBody_closed P hp

theorem tableCode_closed (P : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (hp : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    (ℒₒᵣ).IsSemisentence (1:M) (tableCode P) := by
  apply Language.IsSemisentence.exs_iff.mpr
  simpa only [show (1:M)+1=2 by norm_num] using tableFullBody_closed P hp

private theorem table_extend {P : M → Prop} {j s : M}
    (h : ∀ i : M, i ∈ s ↔ i < j ∧ P i) :
    ∃ d : M, ∀ i : M, i ∈ d ↔ i < j+1 ∧ P i := by
  have hs (i : M) : i < j+1 ↔ i < j ∨ i = j :=
    Arithmetic.lt_succ_iff_le.trans le_iff_lt_or_eq
  by_cases hp : P j
  · refine ⟨insert j s, fun i => ?_⟩
    by_cases he : i = j
    · subst i
      simp [hs,hp]
    · simp [he,h,hs]
  · refine ⟨s, fun i => ?_⟩
    rw [h, hs i]
    by_cases he : i = j
    · subst i
      simp [hp]
    · simp [he]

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
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle


include ax hU hA h0 hDiag in
theorem tableBody_readout (P : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (hp : (ℒₒᵣ).IsSemisentence (1:M) P.val) (i s n : D) :
    letI := Ar
    letI := Pm
    S (tableBody P) 3 (packNames 3 ![i.val,s.val,n.val]) ↔
      (i ∈ s ↔ @LT.lt D (Ar).toLT i n ∧ S P.val 1 (ppair i.val 0)) := by
  letI := Ar
  letI := Pm
  have hg : IsSemiformula ℒₒᵣ (3:M) (⌜tableGuard⌝ : M) := by
    simpa only [Nat.cast_ofNat] using (Language.IsSemisentence.quote (V:=M) tableGuard).isSemiformula
  have hb : IsSemiformula ℒₒᵣ (3:M) (⌜tableBit⌝ : M) := by
    simpa only [Nat.cast_ofNat] using (Language.IsSemisentence.quote (V:=M) tableBit).isSemiformula
  have ht := (tablePred_closed P hp).isSemiformula
  have ha : IsSemiformula ℒₒᵣ (3:M) ((⌜tableGuard⌝ : M) ^⋏ (tablePred P).val) := by
    exact IsSemiformula.and.mpr ⟨hg,ht⟩
  rw [tableBody,relative_sat_old_iff U ι hι ind oracle hU hA h0 hb ha,
    relativeHenkinSatisfies_and_iff U ι hι ind oracle hU hA h0 (old_semiformula hg) (old_semiformula ht)]
  have eq : (fun j => (![i,s,n] j).val) = ![i.val,s.val,n.val] := by
    apply funext; simp [Fin.forall_fin_succ]
  have hgR := relative_packed_old_quote U ι hι ind oracle hU hA h0 tableGuard ![i,s,n]
  have hbR := relative_packed_old_quote U ι hι ind oracle hU hA h0 tableBit ![i,s,n]
  simp only [eq,Nat.cast_ofNat] at hgR hbR
  rw [hgR,hbR]
  have hh := relative_bound_reindex U ι hι ind oracle P (fun _ : Fin 1 => (0 : Fin 3))
    ![i.val,s.val,n.val]
  have hre : (![i.val,s.val,n.val] : Fin 3 → M) ∘ (fun _ : Fin 1 => (0 : Fin 3)) =
      ![i.val] := by apply funext; simp
  rw [hre] at hh
  rw [show S (tablePred P).val 3 (packNames 3 ![i.val,s.val,n.val]) ↔ S P.val 1 (ppair i.val 0) by
    simpa only [tablePred,Nat.cast_ofNat,Nat.cast_one,packNames,Matrix.cons_val_zero] using hh]
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  simp [tableGuard,tableBit,Semiformula.Evalb,Matrix.comp_vecCons'']
  rfl

include ax hU hA h0 hDiag in
theorem tableCode_readout (P : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (hp : (ℒₒᵣ).IsSemisentence (1:M) P.val) (n : D) :
    letI := Ar
    letI := Pm
    S (tableCode P) 1 (ppair n.val 0) ↔
      ∃ s : D, ∀ i : D, i ∈ s ↔ @LT.lt D (Ar).toLT i n ∧ S P.val 1 (ppair i.val 0) := by
  letI := Ar
  letI := Pm
  have h2 : IsSemiformula CutLanguage.L ((1:M)+1) (tableFullBody P) := by
    rw [show (1:M)+1=2 by norm_num]
    exact old_semiformula (tableFullBody_closed P hp).isSemiformula
  rw [tableCode,relative_satisfies_exists_on_domain U ι hι ind oracle hU hA h0 symbolsStandard h2]
  apply exists_congr
  intro s
  have h3 : IsSemiformula CutLanguage.L ((2:M)+1) (tableBody P) := by
    rw [show (2:M)+1=3 by norm_num]
    exact old_semiformula (tableBody_closed P hp).isSemiformula
  rw [show (1:M)+1=2 by norm_num,tableFullBody,
    relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard h3]
  simp only [show (2:M)+1=3 by norm_num]
  exact forall_congr' fun i => by
    simpa [packNames,Matrix.vecTail] using tableBody_readout U ax ι hι ind oracle hU hA h0 hDiag P hp i s n

include ax hU hA h0 hDiag in
theorem relative_coded_unary_truth (P : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (hp : (ℒₒᵣ).IsSemisentence (1:M) P.val) (n : D) :
    letI := Ar
    letI := Pm
    ∃ s : D, ∀ i : D, i ∈ s ↔ @LT.lt D (Ar).toLT i n ∧ S P.val 1 (ppair i.val 0) := by
  letI := Ar
  letI := Pm
  apply (tableCode_readout U ax ι hι ind oracle hU hA h0 hDiag P hp n).mp
  apply relative_target_induction U ax ι hι ind oracle hU hA h0 (tableCode_closed P hp)
  · apply (tableCode_readout U ax ι hι ind oracle hU hA h0 hDiag P hp (0:D)).mpr
    exact ⟨0,by simp⟩
  · intro j hj
    obtain ⟨s,hread⟩ := (tableCode_readout U ax ι hι ind oracle hU hA h0 hDiag P hp j).mp hj
    apply (tableCode_readout U ax ι hι ind oracle hU hA h0 hDiag P hp (j+1)).mpr
    exact table_extend hread

#print axioms tableCode_closed
#print axioms tableCode_readout
#print axioms relative_coded_unary_truth
end TruthLib.RigidityArithmeticUpper.SatBlock
