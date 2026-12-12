import PropSnd.NumeralRule.SingleDeductionExactPR

/-! Literal universal elimination on the chosen Foundation checker. The
caller supplies the instance code as a numeric input; correctness checks
that it is the native substitution of t into the matrix. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def triple (x y z : Program) : Program := .pair x (.pair y z)
private def node3 (i : Nat) (s p : Program) : Program := .plus (triple s (.constant i) p) .one
private def node5 (i : Nat) (s p q d : Program) : Program :=
  .plus (.pair s (.pair (.constant i) (triple p q d))) .one
private def quant (i : Nat) (m : Program) : Program := .plus (.pair (.constant i) m) .one

/-- Packed inputs ⟪previous proof, native matrix, term code, instance code⟫. -/
def universalElimProgram : Program :=
  let d := .fst .arg
  let m := .fst (.snd .arg)
  let t := .fst (.snd (.snd .arg))
  let b := .snd (.snd (.snd .arg))
  let n := .call nativeNegProgram m
  let nb := .call nativeNegProgram b
  let A := quant 6 m
  let N := quant 7 n
  let S := .ins b .zero
  let R := .ins N S
  let h1 := node3 6 (.ins A S) d
  let h2 := node5 5 R n t (node3 0 (.ins nb R) b)
  node5 8 S A h1 h2

def universalElimCode (m t b d : V) : V := universalElimProgram.eval ⟪d,m,t,b⟫

theorem universalElimProgram_primrec : Primrec (Native.run universalElimProgram) :=
  Native.run_primrec _

theorem universalElimCode_ok {K m t b d : V} (hm : IsSemiformula ℒₒᵣ 1 m)
    (ht : IsTerm ℒₒᵣ t) (hb : b = substs1 ℒₒᵣ t m) (hd : Proof K d (^∀ m)) :
    Proof K (universalElimCode m t b d) b := by
  have hbf : IsFormula ℒₒᵣ b := by rw [hb]; exact IsSemiformula.substs1 ht hm
  let A : V := ^∀ m
  let n := neg ℒₒᵣ m
  let N : V := ^∃ n
  let S : V := {b}
  let R : V := insert N S
  have hA : IsFormula ℒₒᵣ A := by simpa [A] using hm
  have hN : IsFormula ℒₒᵣ N := by simp [N,n,hm]
  have nA : neg ℒₒᵣ A = N := neg_all hm.isUFormula
  have hne : substs1 ℒₒᵣ t n = neg ℒₒᵣ b := by
    rw [hb]
    exact substs_neg hm (by simp [ht] : IsSemitermVec ℒₒᵣ (1:V) 0 (?[t]))
  have hA_mem : A ∈ insert A S := by simp
  have hN_mem : N ∈ R := by simp [R]
  have wi : fstIdx d ⊆ insert A S := by
    intro p hp
    have eq : p=A := by simpa [hd.1,A] using hp
    simp [eq]
  have eqc : universalElimCode m t b d =
      cutRule S A (wkRule (insert A S) d)
        (exIntro R n t (axL (insert (neg ℒₒᵣ b) R) b)) := by
    have em : nativeNegProgram.eval m = neg ℒₒᵣ m := nativeNegCode_exact hm.isUFormula
    have eb : nativeNegProgram.eval b = neg ℒₒᵣ b := nativeNegCode_exact hbf.isUFormula
    simp [universalElimCode,universalElimProgram,triple,node3,node5,quant,em,eb,
      A,n,N,S,R,cutRule,wkRule,exIntro,axL,qqAll,qqEx,singleton_eq_insert,emptyset_def]
  have h1 : Derivation K (wkRule (insert A S) d) :=
    (derivation_cases _ _).mpr ⟨by simp [S,hA,hbf], .inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨_,_,rfl,wi,hd.2⟩))))))⟩
  have h0 : Derivation K (axL (insert (neg ℒₒᵣ b) R) b) :=
    (derivation_cases _ _).mpr ⟨by simp [R,S,hN,hbf], .inl ⟨_,_,rfl,by simp [R,S],by simp⟩⟩
  have h2 : Derivation K (exIntro R n t (axL (insert (neg ℒₒᵣ b) R) b)) :=
    (derivation_cases _ _).mpr ⟨by simp [R,S,hN,hbf], .inr (.inr (.inr (.inr (.inr (.inl
      ⟨_,_,_,_,rfl,hN_mem,ht,by simp [hne],h0⟩)))))⟩
  rw [eqc]
  refine ⟨by simp [S],(derivation_cases _ _).mpr ⟨by simp [S,hbf],?_⟩⟩
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    ⟨_,_,_,_,rfl,⟨by simp,h1⟩,⟨by simp [R,nA],h2⟩⟩))))))))

end
end PropSnd.NumeralRule.FinitePAProof
