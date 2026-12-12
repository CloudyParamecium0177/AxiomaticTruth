import PropSnd.NumeralRule.NativeCloseThreeLiteralPR
import PropSnd.NumeralRule.NativeSealRankAndFivePR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FC (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

private def ant (p : Program) : Program := .call nativeNegProgram (.fst (.snd (.minus p .one)))
private def consq (p : Program) : Program := .snd (.snd (.minus p .one))
private theorem ant_ok {x : V} (p : Program) (a b : FC V 0) (hp : p.eval x = (a ➝ b).val) :
    (ant p).eval x = a.val := by
  have e : nativeNegProgram.eval (neg ℒₒᵣ a.val) = a.val := by
    change nativeNegCode (neg ℒₒᵣ a.val) = a.val
    rw [nativeNegCode_exact a.isSemiformula_zero.neg.isUFormula,a.isSemiformula_zero.isUFormula.neg_neg]
  change p.eval x = neg ℒₒᵣ a.val ^⋎ b.val at hp
  simp [ant,hp,qqOr,e]
private theorem consq_ok {x : V} (p : Program) (a b : FC V 0) (hp : p.eval x = (a ➝ b).val) :
    (consq p).eval x = b.val := by
  change p.eval x = neg ℒₒᵣ a.val ^⋎ b.val at hp
  simp [consq,hp,qqOr]

/-- From the exact triply bound rank target, recover all five antecedents
and the conclusion, and apply the verified discharge/generalization constructors.
There is no separately supplied formula chart. Input: target and sequent proof. -/
def rankOuterClosureP : Program :=
  let src := .fst .arg
  let body := Program.call openThreeLiteralP src
  let q1 := consq body
  let q2 := consq q1
  let q3 := consq q2
  let q4 := consq q3
  let dl := Program.call sealRankAndFiveP (.pair (ant body) (.pair (ant q1)
    (.pair (ant q2) (.pair (ant q3) (.pair (ant q4) (.pair (consq q4) (.snd .arg)))))))
  .call closeThreeLiteralP (.pair src dl)

theorem rankOuterClosureP_primrec : Primrec (Native.run rankOuterClosureP) := Native.run_primrec _

attribute [local irreducible] sealRankAndFiveP closeThreeLiteralP openThreeLiteralP ant consq in
theorem rankOuterClosureP_checked (M : FC V 3) (hM : M.shift = M) (J P Q A B C : FC V 0) (d : V)
    (h : M.subst ![&'0,&'1,&'2] = (J ➝ P ➝ Q ➝ A ➝ B ➝ C))
    (hd : PA.DerivationOf d (insert C.val (insert (neg ℒₒᵣ B.val) (insert (neg ℒₒᵣ A.val)
      (insert (neg ℒₒᵣ Q.val) (insert (neg ℒₒᵣ P.val) ({neg ℒₒᵣ J.val}:V))))))) :
    let T := (∀' ∀' ∀' M : FC V 0).val
    Proof 0 (rankOuterClosureP.eval ⟪T,d⟫) T := by
  intro T
  let x : V := ⟪T,d⟫
  let f := Program.call openThreeLiteralP (.fst .arg)
  let f1 := consq f
  let f2 := consq f1
  let f3 := consq f2
  let f4 := consq f3
  have h0 : f.eval x = (J ➝ P ➝ Q ➝ A ➝ B ➝ C).val := by
    simp only [f,x,T,Program.eval_call,Program.eval_fst,Program.eval_arg,pi₁_pair,openThreeLiteralP_exact M hM,h]
  have h1 := consq_ok f J _ h0
  have h2 := consq_ok f1 P _ h1
  have h3 := consq_ok f2 Q _ h2
  have h4 := consq_ok f3 A _ h3
  have h5 := consq_ok f4 B C h4
  let a := sealRankAndFiveP.eval ⟪J.val,P.val,Q.val,A.val,B.val,C.val,d⟫
  have ha₀ := sealRankAndFiveP_checked J.isSemiformula_zero P.isSemiformula_zero Q.isSemiformula_zero
    A.isSemiformula_zero B.isSemiformula_zero C.isSemiformula_zero hd
  have ha : Proof 0 a (M.subst ![&'0,&'1,&'2] : FC V 0).val := by rw [h,proof_empty]; exact ha₀
  have hz := closeThreeLiteralP_checked M hM a ha
  change Proof 0 (rankOuterClosureP.eval x) T
  have e : rankOuterClosureP.eval x = closeThreeLiteralP.eval ⟪T,a⟫ := by
    change (Program.call closeThreeLiteralP (.pair (.fst .arg)
      (.call sealRankAndFiveP (.pair (ant f) (.pair (ant f1)
      (.pair (ant f2) (.pair (ant f3) (.pair (ant f4) (.pair (consq f4) (.snd .arg)))))))))).eval x = _
    simp only [Program.eval_call,Program.eval_pair,ant_ok f J _ h0,ant_ok f1 P _ h1,ant_ok f2 Q _ h2,
      ant_ok f3 A _ h3,ant_ok f4 B C h4,h5,Program.eval_snd,Program.eval_fst,Program.eval_arg,x,
      pi₁_pair,pi₂_pair,a]
  rw [e]
  exact hz

private def leftNeg (p : Program) : Program := .fst (.snd (.minus p .one))
private theorem leftNeg_ok {x : V} (p : Program) (a b : FC V 0) (hp : p.eval x = (a ➝ b).val) :
    (leftNeg p).eval x = neg ℒₒᵣ a.val := by
  change p.eval x = neg ℒₒᵣ a.val ^⋎ b.val at hp
  simp [leftNeg,hp,qqOr]

/-- Derive the precise six-member case sequent purely from the triply
bound target. Negations are already present in implication normal form. -/
def rankOuterSequentP : Program :=
  let f := Program.call openThreeLiteralP .arg
  let q1 := consq f
  let q2 := consq q1
  let q3 := consq q2
  let q4 := consq q3
  .ins (consq q4) (.ins (leftNeg q4) (.ins (leftNeg q3) (.ins (leftNeg q2)
    (.ins (leftNeg q1) (.ins (leftNeg f) .zero)))))

attribute [local irreducible] openThreeLiteralP leftNeg consq in
theorem rankOuterSequentP_exact (M : FC V 3) (hM : M.shift = M) (J P Q A B C : FC V 0)
    (h : M.subst ![&'0,&'1,&'2] = (J ➝ P ➝ Q ➝ A ➝ B ➝ C)) :
    rankOuterSequentP.eval (∀' ∀' ∀' M : FC V 0).val =
      insert C.val (insert (neg ℒₒᵣ B.val) (insert (neg ℒₒᵣ A.val)
        (insert (neg ℒₒᵣ Q.val) (insert (neg ℒₒᵣ P.val) ({neg ℒₒᵣ J.val}:V))))) := by
  let x := (∀' ∀' ∀' M : FC V 0).val
  let f := Program.call openThreeLiteralP .arg
  let f1 := consq f
  let f2 := consq f1
  let f3 := consq f2
  let f4 := consq f3
  have h0 : f.eval x = (J ➝ P ➝ Q ➝ A ➝ B ➝ C).val := by
    simp only [f,x,Program.eval_call,Program.eval_arg,openThreeLiteralP_exact M hM,h]
  have h1 := consq_ok f J _ h0
  have h2 := consq_ok f1 P _ h1
  have h3 := consq_ok f2 Q _ h2
  have h4 := consq_ok f3 A _ h3
  have h5 := consq_ok f4 B C h4
  change (Program.ins (consq f4) (.ins (leftNeg f4) (.ins (leftNeg f3) (.ins (leftNeg f2)
    (.ins (leftNeg f1) (.ins (leftNeg f) .zero)))))).eval x = _
  simp only [Program.eval_ins,Program.eval_zero,leftNeg_ok f J _ h0,
    leftNeg_ok f1 P _ h1,leftNeg_ok f2 Q _ h2,leftNeg_ok f3 A _ h3,leftNeg_ok f4 B C h4,h5,
    singleton_eq_insert,emptyset_def]

end
end PropSnd.NumeralRule.NativeJointTerminal
