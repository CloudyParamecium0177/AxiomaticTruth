import TruthLib.RigidityArithmeticUpperCutTableGuard
import TruthLib.RigidityArithmeticUpperCutTableBinaryReadout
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
variable (hd : ArithmeticDiagramAccepted (M := M) oracle)
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hd
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600

include ax hU hA h0 hd in
theorem guardedSat_point (a : M) :
    letI := Ar
    letI := Pm
    point (guardedSat (satUnary a)).val = (guardedSat (satUnary (point a))).val := by
  letI := Ar
  letI := Pm
  let P := satUnary a
  let Q := satUnary (point a)
  have e : point P.val = Q.val := satUnary_point U ax ι hι ind oracle hU hA h0 hd a
  have eg := supportGuardNeg_point U ax ι hι ind oracle hU hA h0 hd P Q e
  have h := (guardedSatGraph_iff P (guardedSat P).val).mpr rfl
  have hx := (relative_cut_elementary_semantics U ax ι hι ind oracle hU hA h0 hd guardedSatGraph.val
    ![(guardedSat P).val,(supportGuardNeg P).val,P.val]).mpr h
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at hx
  have he : point ∘ ![(guardedSat P).val,(supportGuardNeg P).val,P.val] =
      ![point (guardedSat P).val,(supportGuardNeg Q).val,Q.val] := by
    apply funext
    simp [Fin.forall_fin_succ,eg,e]
  rw [he] at hx
  exact (guardedSatGraph_iff Q _).mp hx

include ax hU hA h0 hd in
theorem guardedSat_readout (a : M) (f p : Dh) :
    letI := Ar
    letI := Pm
    Sh (guardedSat (satUnary a)).val 2 (ppair f.val (ppair p.val 0)) ↔
      ((∀ i : Dh, i ∈ f → Lc a i 0) → Lc a p 0) := by
  letI := Ar
  letI := Pm
  let P := satUnary a
  let G := supportGuardOpen P
  let B := G.subst (m:=2) (fun _ => Bootstrapping.Semiterm.bvar 0)
  let C := P.subst (m:=2) (fun _ => Bootstrapping.Semiterm.bvar 1)
  have hB : IsSemiformula ℒₒᵣ (2:M) B.val := by exact_mod_cast B.isSemiformula
  have hC : IsSemiformula ℒₒᵣ (2:M) C.val := by exact_mod_cast C.isSemiformula
  have hb := relative_bound_reindex U ι hι ind oracle G (fun _ => (0:Fin 2)) ![f.val,p.val]
  have hc := relative_bound_reindex U ι hι ind oracle P (fun _ => (1:Fin 2)) ![f.val,p.val]
  have he : (![f.val,p.val] : Fin 2 → M) ∘ (fun _ : Fin 1 => (0:Fin 2)) = ![f.val] := by
    funext i; have e : i=0 := Subsingleton.elim _ _; subst i; rfl
  have he' : (![f.val,p.val] : Fin 2 → M) ∘ (fun _ : Fin 1 => (1:Fin 2)) = ![p.val] := by
    funext i; have e : i=0 := Subsingleton.elim _ _; subst i; rfl
  rw [he,Nat.cast_one,Nat.cast_ofNat] at hb
  rw [he',Nat.cast_one,Nat.cast_ofNat] at hc
  change Sh B.val 2 (ppair f.val (ppair p.val 0)) ↔ Sh G.val 1 (ppair f.val 0) at hb
  change Sh C.val 2 (ppair f.val (ppair p.val 0)) ↔ Sh P.val 1 (ppair p.val 0) at hc
  change Sh (imp ℒₒᵣ B.val C.val) 2 (ppair f.val (ppair p.val 0)) ↔ _
  rw [relative_sat_old_imp U ι hι ind oracle hU hA h0 hB hC,hb,hc]
  rw [supportGuardOpen_readout U ax ι hι ind oracle hU hA h0 hd P (satUnary_closed a) f]
  simp only [P,satUnary_readout U ax ι hι ind oracle hU hA h0 hd a]

end TruthLib.RigidityArithmeticUpper.CutLanguage
