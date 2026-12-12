import Foundation.FirstOrder.Bootstrapping.Syntax.Term.Typed
import PropSnd.Arithmetic.PrimitiveRecursive
import PropSnd.NumeralRule.PureBoundedProgram

/-! A single numerical certificate for a standard Σ₁ formula. The program
uses no unbounded search. At a bounded universal quantifier the supplied
certificate is an internal vector of certificates, not a meta-level list. -/
namespace PropSnd.NumeralRule.NativeSigmaWitness

open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open scoped LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def termP : Semiterm ℒₒᵣ Empty n → Program
  | #i => .entry .arg (.constant i.val)
  | &x => x.elim
  | .func .zero _ => .zero
  | .func .one _ => .one
  | .func .add v => .plus (termP (v 0)) (termP (v 1))
  | .func .mul v => .times (termP (v 0)) (termP (v 1))

theorem termP_eval (e : Fin n → V) :
    ∀ t : Semiterm ℒₒᵣ Empty n, (termP t).eval (matrixToVec e) =
      Semiterm.val (standardModel V) e Empty.elim t
  | #i => by simp [termP]
  | &x => x.elim
  | .func .zero _ => rfl
  | .func .one _ => rfl
  | .func .add v => by
    exact congrArg₂ (· + ·) (termP_eval e (v 0)) (termP_eval e (v 1))
  | .func .mul v => by
    exact congrArg₂ (· * ·) (termP_eval e (v 0)) (termP_eval e (v 1))

def push (x a : Program) : Program := .plus (.pair x a) .one

def both (p q : Program) : Program :=
  .testAnd (.call p (.pair (.fst (.fst .arg)) (.snd .arg)))
    (.call q (.pair (.snd (.fst .arg)) (.snd .arg)))

def eitherP (p q : Program) : Program := reject (.testAnd (reject p) (reject q))

def someP (p : Program) : Program :=
  .call p (.pair (.snd (.fst .arg)) (push (.fst (.fst .arg)) (.snd .arg)))

def everyP (t p : Program) : Program :=
  .allBelow
    (.call p (.pair (.entry (.fst (.snd .arg)) (.fst .arg))
      (push (.fst .arg) (.snd (.snd .arg)))))
    (.call t (push .zero (.snd .arg))) .arg

theorem both_exact (p q : Program) (e : V) :
    (∃ b : V, (both p q).eval ⟪b,e⟫ = 1) ↔
      (∃ u : V, p.eval ⟪u,e⟫ = 1) ∧ (∃ v : V, q.eval ⟪v,e⟫ = 1) := by
  simp [both]
  constructor
  · rintro ⟨b,hp,hq⟩
    exact ⟨⟨π₁ b,hp⟩,⟨π₂ b,hq⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    exact ⟨⟪u,v⟫,by simpa using And.intro hu hv⟩

theorem eitherP_exact (p q : Program) (e : V) :
    (∃ b : V, (eitherP p q).eval ⟪b,e⟫ = 1) ↔
      (∃ u : V, p.eval ⟪u,e⟫ = 1) ∨ (∃ v : V, q.eval ⟪v,e⟫ = 1) := by
  simp only [eitherP,reject_pass,Program.andPass,ne_eq,not_and_or,not_not,exists_or]

theorem someP_exact (p : Program) (e : V) :
    (∃ b : V, (someP p).eval ⟪b,e⟫ = 1) ↔
      ∃ x u : V, p.eval ⟪u,adjoin x e⟫ = 1 := by
  simp [someP,push,← adjoin_def]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨π₁ b,π₂ b,hb⟩
  · rintro ⟨x,u,hu⟩
    exact ⟨⟪x,u⟫,by simpa using hu⟩

theorem everyP_exact (t p : Program) (e : V) :
    (∃ b : V, (everyP t p).eval ⟪b,e⟫ = 1) ↔
      ∀ i < t.eval (adjoin 0 e), ∃ u : V, p.eval ⟪u,adjoin i e⟫ = 1 := by
  simp [everyP,push,← adjoin_def]
  constructor
  · rintro ⟨b,hb⟩ i hi
    exact ⟨nth b i,hb i hi⟩
  · intro h
    haveI : 𝚺₁-Function₁ (p.eval : V → V) := (Program.impl p).spec.to_definable
    obtain ⟨b,_,hb⟩ := sigmaOne_skolem_vec
      (R := fun i u : V => p.eval ⟪u,adjoin i e⟫ = 1) (by definability) h
    exact ⟨b,hb⟩

/-- Only the canonical bounded universal case occurs in Σ₁ syntax. -/
def checker : {n : ℕ} → Semisentence ℒₒᵣ n → Program
  | _, .verum => .one
  | _, .falsum => .zero
  | _, .rel .eq v => .call (.testEq (termP (v 0)) (termP (v 1))) (.snd .arg)
  | _, .nrel .eq v => reject (.call (.testEq (termP (v 0)) (termP (v 1))) (.snd .arg))
  | _, .rel .lt v => .call (.testLt (termP (v 0)) (termP (v 1))) (.snd .arg)
  | _, .nrel .lt v => reject (.call (.testLt (termP (v 0)) (termP (v 1))) (.snd .arg))
  | _, .and p q => both (checker p) (checker q)
  | _, .or p q => eitherP (checker p) (checker q)
  | _, .ex p => someP (checker p)
  | _, .all (.or (.nrel .lt v) p) => everyP (termP (v 1)) (checker p)
  | _, .all _ => .zero

theorem checker_exact {n : ℕ} {φ : Semisentence ℒₒᵣ n} (hp : Hierarchy 𝚺 1 φ)
    (e : Fin n → V) :
    (∃ b : V, (checker φ).eval ⟪b,matrixToVec e⟫ = 1) ↔ Semiformula.Evalbm V e φ := by
  revert e
  apply sigma₁_induction' hp
  case hVerum => intro n e; change (∃ b : V, Program.one.eval ⟪b,matrixToVec e⟫ = 1) ↔ _; simp
  case hFalsum => intro n e; change (∃ b : V, Program.zero.eval ⟪b,matrixToVec e⟫ = 1) ↔ _; simp
  case hEQ => intro n s t e; simp [checker,termP_eval]
  case hNEQ => intro n s t e; simp [checker,termP_eval]
  case hLT => intro n s t e; simp [checker,termP_eval]
  case hNLT => intro n s t e; simp [checker,termP_eval]
  case hAnd =>
    intro n p q _ _ ihp ihq e
    change (∃ b : V, (both (checker p) (checker q)).eval ⟪b,matrixToVec e⟫ = 1) ↔ _
    rw [both_exact,ihp,ihq]
    simp
  case hOr =>
    intro n p q _ _ ihp ihq e
    change (∃ b : V, (eitherP (checker p) (checker q)).eval ⟪b,matrixToVec e⟫ = 1) ↔ _
    rw [eitherP_exact,ihp,ihq]
    simp
  case hBall =>
    intro n t p _ ih e
    change (∃ b : V, (everyP (termP (Rew.bShift t)) (checker p)).eval ⟪b,matrixToVec e⟫ = 1) ↔ _
    rw [everyP_exact]
    have he (x : V) : adjoin x (matrixToVec e) = matrixToVec (x :> e) := rfl
    simp only [he,termP_eval,ih,Semiformula.eval_ball,Semiformula.eval_operator_two,
      Semiterm.val_bvar,Matrix.cons_val_zero,Semiterm.val_bShift,Structure.LT.lt]
  case hEx =>
    intro n p _ ih e
    change (∃ b : V, (someP (checker p)).eval ⟪b,matrixToVec e⟫ = 1) ↔ _
    rw [someP_exact]
    have he (x : V) : adjoin x (matrixToVec e) = matrixToVec (x :> e) := rfl
    simp only [he,ih,Semiformula.eval_ex]

def test (φ : 𝚺₁.Semisentence 1) (n : ℕ) : Program :=
  .call (checker φ.val) (.pair .arg (push (.constant n) .zero))

theorem test_primrec (φ : 𝚺₁.Semisentence 1) (n : ℕ) :
    Primrec (Native.run (test φ n)) := Native.run_primrec _

theorem test_exact (φ : 𝚺₁.Semisentence 1) (n : ℕ) :
    (∃ b : V, (test φ n).eval b = 1) ↔ V ⊧/![(n : V)] φ.val := by
  simpa [test,push,adjoin_def] using checker_exact φ.sigma_prop ![(n : V)]

theorem test_pa (φ : 𝚺₁.Semisentence 1) (n : ℕ) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ (“(∃ b, !(test φ n).graph.val 1 b) ↔ !φ.val ↑n” : Sentence ℒₒᵣ) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simpa [models_iff,(Program.impl _).spec.iff,eq_comm,numeral_eq_natCast,Matrix.constant_eq_singleton] using test_exact (V := M) φ n

end PropSnd.NumeralRule.NativeSigmaWitness
