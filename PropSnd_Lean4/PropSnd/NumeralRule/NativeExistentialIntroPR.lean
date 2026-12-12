import PropSnd.NumeralRule.NativeOpenFormulaProgram
import PropSnd.NumeralRule.NativeModusPonensPR

/-! Literal primitive-recursive existential introduction over the same
native PA checker. The emitted code computes the exact closed instance. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeOpen
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def node (tag : Nat) (s a : Program) : Program :=
  .plus (.pair s (.pair (.constant tag) a)) .one

/-- Input: ⟪matrix, literal closed witness term, proof of the instance⟫. -/
def existentialIntroProgram : Program :=
  let m := Program.fst .arg
  let t := Program.fst (.snd .arg)
  let d := Program.snd (.snd .arg)
  let f := .plus (.pair (.constant 7) m) .one
  let s := .ins f .zero
  let p := .call substs1P (.pair t m)
  let pre := node 6 (.ins p s) d
  node 5 s (.pair m (.pair t pre))

theorem existentialIntroProgram_primrec : Primrec (Native.run existentialIntroProgram) :=
  Native.run_primrec _

theorem existentialIntroProgram_exact {m t : V} (hm : IsSemiformula ℒₒᵣ 1 m)
    (ht : IsTerm ℒₒᵣ t) (d : V) :
    existentialIntroProgram.eval ⟪m,t,d⟫ =
      exIntro ({^∃ m} : V) m t (wkRule (insert (substs1 ℒₒᵣ t m) {^∃ m}) d) := by
  have h := substs1P_exact ht hm
  simp [existentialIntroProgram,node,h,qqEx,wkRule,exIntro,singleton_eq_insert,emptyset_def]

theorem existentialIntroProgram_checked {K m t d : V}
    (hm : IsSemiformula ℒₒᵣ 1 m) (ht : IsTerm ℒₒᵣ t)
    (hd : Proof K d (substs1 ℒₒᵣ t m)) :
    Proof K (existentialIntroProgram.eval ⟪m,t,d⟫) (^∃ m) := by
  let F : V := ^∃ m
  let p := substs1 ℒₒᵣ t m
  let s : V := {F}
  let D := wkRule (insert p s) d
  have hF : IsFormula ℒₒᵣ F := by simpa [F] using hm
  have hp : IsFormula ℒₒᵣ p := IsSemiformula.substs1 ht hm
  have hS : IsFormulaSet ℒₒᵣ s := by simp [s,hF]
  have hInc : fstIdx d ⊆ insert p s := by
    rw [hd.1]
    intro x hx
    have hx' : x = p := by simpa only [p,mem_singleton_iff] using hx
    subst x
    simp
  have hD : Derivation K D := (derivation_cases _ _).mpr
    ⟨by simp [D,hS,hp],.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨_,_,rfl,hInc,hd.2⟩))))))⟩
  rw [existentialIntroProgram_exact hm ht]
  change Proof K (exIntro s m t D) F
  refine ⟨by simp [s],(derivation_cases _ _).mpr
    ⟨by simp [hS],.inr (.inr (.inr (.inr (.inr (.inl
      ⟨s,m,t,D,rfl,by simp [s,F],ht,by simp [D,p],hD⟩)))))⟩⟩

#print axioms existentialIntroProgram_primrec
#print axioms existentialIntroProgram_checked
end
end PropSnd.NumeralRule.FinitePAProof
