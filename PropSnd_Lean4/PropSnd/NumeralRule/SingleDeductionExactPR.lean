import PropSnd.NumeralRule.SinglePremisePR
import PropSnd.NumeralRule.NativeNegPR
import PropSnd.NumeralRule.FinitePremiseClosed

/-! Executable transformations for both directions of level-zero deduction.
This verifies each output proof code, not an internally generated
proof of the universal equivalence about the provability predicates. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def triple (x y z : Program) : Program := .pair x (.pair y z)
private def tripleNode (i : Nat) (s p : Program) : Program := .plus (triple s (.constant i) p) .one
private def fiveNode (i : Nat) (s p q d : Program) : Program :=
  .plus (.pair s (.pair (.constant i) (triple p q d))) .one
private def sixNode (i : Nat) (s p q d e : Program) : Program :=
  .plus (.pair s (.pair (.constant i) (.pair p (triple q d e)))) .one

/-- Triple input ⟪old proof, premise, goal⟫; there is no supplied syntax oracle. -/
def exactDeductionProgram : Program :=
  let d := .fst .arg
  let v := .fst (.snd .arg)
  let w := .snd (.snd .arg)
  .call singleDeductionProgram (.pair d (triple (.call nativeNegProgram v) v w))

def exactDeductionCode (v w d : V) : V := exactDeductionProgram.eval ⟪d,v,w⟫

theorem exactDeductionProgram_primrec : Primrec (Native.run exactDeductionProgram) :=
  Native.run_primrec _

theorem exactDeductionCode_ok {K v w d : V} (hk : Seq K)
    (hv : IsFormula ℒₒᵣ v) (hfix : shift ℒₒᵣ (neg ℒₒᵣ v) = neg ℒₒᵣ v)
    (hw : IsFormula ℒₒᵣ w) (hd : Proof (K ⁀' v) d w) :
    Proof K (exactDeductionCode v w d) (neg ℒₒᵣ v ^⋎ w) := by
  have hex : exactDeductionCode v w d = singleDeductionCode (nativeNegCode v) v w d := by
    simp [exactDeductionCode,exactDeductionProgram,singleDeductionCode,nativeNegCode,triple]
  rw [hex,nativeNegCode_exact hv.isUFormula]
  exact singleDeductionCode_ok hk rfl (by simp [hv]) hw hfix hd

private theorem listed_append {K v p : V} (hk : Seq K) (hp : Listed K p) :
    Listed (K ⁀' v) p := by
  obtain ⟨_,i,hi,e⟩ := hp
  have hm : ⟪i,p⟫ ∈ K := by rw [e]; exact hk.znth hi
  exact ⟨hk.seqCons v,i,(hk.seqCons v).lt_lh_of_mem (Seq.subset_seqCons K v hm),
    ((hk.seqCons v).znth_eq_of_mem (Seq.subset_seqCons K v hm)).symm⟩

private theorem appended_axiom {K v : V} (hk : Seq K) (hv : IsFormula ℒₒᵣ v) :
    Proof (K ⁀' v) (axm {v} v) v := by
  refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simp [hv],?_⟩⟩
  refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,_,rfl,by simp,.inr ?_⟩))))))))
  have hm : ⟪lh K,v⟫ ∈ K ⁀' v := Seq.mem_seqCons K v
  exact ⟨hk.seqCons v,lh K,(hk.seqCons v).lt_lh_of_mem hm,((hk.seqCons v).znth_eq_of_mem hm).symm⟩

/-- Literal reverse deduction via native modus ponens and the appended
axiom. This is a PR program on the same triple input convention. -/
def reverseDeductionProgram : Program :=
  let d := .fst .arg
  let v := .fst (.snd .arg)
  let w := .snd (.snd .arg)
  let nv := .call nativeNegProgram v
  let nw := .call nativeNegProgram w
  let c := .plus (triple (.constant 5) nv w) .one
  let nc := .plus (triple (.constant 4) v nw) .one
  let S := .ins w .zero
  let R := .ins nc S
  let h := tripleNode 9 (.ins v .zero) v
  fiveNode 8 S c (tripleNode 6 (.ins c S) d)
    (sixNode 2 R v nw (tripleNode 6 (.ins v R) h) (tripleNode 0 (.ins nw R) w))

def reverseDeductionCode (v w d : V) : V := reverseDeductionProgram.eval ⟪d,v,w⟫

theorem reverseDeductionProgram_primrec : Primrec (Native.run reverseDeductionProgram) :=
  Native.run_primrec _

theorem reverseDeductionCode_ok {K v w d : V} (hk : Seq K)
    (hv : IsFormula ℒₒᵣ v) (hw : IsFormula ℒₒᵣ w) (hd : Proof K d (neg ℒₒᵣ v ^⋎ w)) :
    Proof (K ⁀' v) (reverseDeductionCode v w d) w := by
  have hnv : IsFormula ℒₒᵣ (neg ℒₒᵣ v) := by simp [hv]
  have eq : neg ℒₒᵣ (neg ℒₒᵣ v ^⋎ w) = v ^⋏ neg ℒₒᵣ w := by
    rw [neg_or hnv.isUFormula hw.isUFormula,hv.isUFormula.neg_neg]
  have r : reverseDeductionCode v w d = mpProofCode v w d (axm {v} v) := by
    have ev : nativeNegProgram.eval v = neg ℒₒᵣ v := nativeNegCode_exact hv.isUFormula
    have ew : nativeNegProgram.eval w = neg ℒₒᵣ w := nativeNegCode_exact hw.isUFormula
    have eq' : neg ℒₒᵣ (⟪(5:V),neg ℒₒᵣ v,w⟫+1) = ⟪(4:V),v,neg ℒₒᵣ w⟫+1 := eq
    simp [reverseDeductionCode,reverseDeductionProgram,mpProofCode,triple,tripleNode,fiveNode,sixNode,
      eq',ev,ew,qqOr,cutRule,andIntro,axL,wkRule,axm,singleton_eq_insert,emptyset_def]
  rw [r]
  exact mpProofCode_ok hv hw ⟨hd.1,derivation_extend (fun _ => listed_append hk) hd.2⟩ (appended_axiom hk hv)

end
end PropSnd.NumeralRule.FinitePAProof
