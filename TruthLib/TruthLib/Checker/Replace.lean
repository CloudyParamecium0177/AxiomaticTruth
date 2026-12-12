module

public import TruthLib.Checker.FiniteEmpty

/-!
# Single-leaf substitution on actual internal proof trees

The recursion processes *every number*, not just codes of valid proofs.
At stage d the sequence records all answers at indices less than d.
Invalid inputs also have deterministic outputs: out-of-range reads return
zero and unrecognised tags are left alone. No test for provability, no
oracle for the base theory, and no search through the extra axioms occur.
-/

@[expose] public section
namespace TruthLib.Checker.Replace
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
noncomputable section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open Classical in
def pick (i k x y : V) : V := if i = k then x else y

def pickDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “r i k x y. (i = k ∧ r = x) ∨ (i ≠ k ∧ r = y)”

instance pick_defined : 𝚺ᴬ₁-Function₄ (pick : V → V → V → V → V) via pickDef :=
  .mk fun v ↦ by
    by_cases h : v 1 = v 2 <;> simp [pickDef, pick, h]

/-- Fields holding formulas, terms and sequents stay fixed. Only
the children are read through `f`. An axiom for `g` is replaced by
one weakening of the supplied proof `q`. -/
def step (g q d : V) (f : V → V) : V :=
  let s := fstIdx d
  let i := π₁ (sndIdx d)
  let a := π₂ (sndIdx d)
  let p := π₁ a
  let b := π₂ a
  let t := π₁ b
  let c := π₂ b
  pick i 2 (andIntro s p t (f (π₁ c)) (f (π₂ c))) <|
  pick i 3 (orIntro s p t (f c)) <|
  pick i 4 (allIntro s p (f b)) <|
  pick i 5 (exsIntro s p t (f c)) <|
  pick i 6 (wkRule s (f a)) <|
  pick i 7 (shiftRule s (f a)) <|
  pick i 8 (cutRule s p (f (π₁ b)) (f (π₂ b))) <|
  pick i 9 (pick a g (wkRule s q) d) d

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def stepGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y g q d r.
    ∃ s, !fstIdxDef s d ∧ ∃ a0, !sndIdxDef a0 d ∧
    ∃ i, !pi₁Def i a0 ∧ ∃ a, !pi₂Def a a0 ∧
    ∃ p, !pi₁Def p a ∧ ∃ b, !pi₂Def b a ∧
    ∃ t, !pi₁Def t b ∧ ∃ c, !pi₂Def c b ∧
    ∃ l, !pi₁Def l c ∧ ∃ m, !pi₂Def m c ∧
    ∃ fa, !znthDef fa r a ∧ ∃ fb, !znthDef fb r b ∧
    ∃ fc, !znthDef fc r c ∧ ∃ ft, !znthDef ft r t ∧
    ∃ fl, !znthDef fl r l ∧ ∃ fm, !znthDef fm r m ∧
    ∃ y2, !andIntroGraph y2 s p t fl fm ∧
    ∃ y3, !orIntroGraph y3 s p t fc ∧
    ∃ y4, !allIntroGraph y4 s p fb ∧
    ∃ y5, !exsIntroGraph y5 s p t fc ∧
    ∃ y6, !wkRuleGraph y6 s fa ∧
    ∃ y7, !shiftRuleGraph y7 s fa ∧
    ∃ y8, !cutRuleGraph y8 s p ft fc ∧
    ∃ w, !wkRuleGraph w s q ∧ ∃ y9, !pickDef y9 a g w d ∧
    ∃ r9, !pickDef r9 i 9 y9 d ∧ ∃ r8, !pickDef r8 i 8 y8 r9 ∧
    ∃ r7, !pickDef r7 i 7 y7 r8 ∧ ∃ r6, !pickDef r6 i 6 y6 r7 ∧
    ∃ r5, !pickDef r5 i 5 y5 r6 ∧ ∃ r4, !pickDef r4 i 4 y4 r5 ∧
    ∃ r3, !pickDef r3 i 3 y3 r4 ∧ !pickDef y i 2 y2 r3”

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
instance step_defined :
    𝚺ᴬ₁-Function₄ (fun g q d r : V ↦ step g q d (znth r)) via stepGraph :=
  .mk fun v ↦ by simp [stepGraph, step, numeral_eq_natCast]

def program : PR.Blueprint 2 where
  zero := .mkSigma “y g q. y = 0”
  succ := .mkSigma “y r d g q. ∃ z, !stepGraph z g q d r ∧ !seqConsDef y r z”

def computation : PR.Construction V program where
  zero := fun _ ↦ ∅
  succ := fun v d r ↦ r ⁀' step (v 0) (v 1) d (znth r)
  zero_defined := .mk fun v ↦ by simp [program, emptyset_def]
  succ_defined := .mk fun v ↦ by simp [program]

def table (g q n : V) : V := computation.result ![g,q] n

@[simp] theorem table_zero (g q : V) : table g q 0 = ∅ := by
  rw [table, PR.Construction.result_zero]; rfl

@[simp] theorem table_succ (g q n : V) :
    table g q (n + 1) = table g q n ⁀' step g q n (znth (table g q n)) := by
  rw [table, PR.Construction.result_succ]; rfl

def tableGraph : 𝚺ᴬ₁.Semisentence 4 :=
  program.resultDef.rew (Rew.subst ![#0,#3,#1,#2])

instance table_defined : 𝚺ᴬ₁-Function₃ (table : V → V → V → V) via tableGraph :=
  .mk fun v ↦ by simp [tableGraph, computation.result_defined_iff, table]

instance table_definable : 𝚺ᴬ₁-Function₃ (table : V → V → V → V) :=
  table_defined.to_definable

def run (g q d : V) : V := step g q d (znth (table g q d))

def graph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y g q d. ∃ r, !tableGraph r g q d ∧ !stepGraph y g q d r”

instance run_defined : 𝚺ᴬ₁-Function₃ (run : V → V → V → V) via graph :=
  .mk fun v ↦ by simp [graph, run]

instance run_definable : 𝚺ᴬ₁-Function₃ (run : V → V → V → V) :=
  run_defined.to_definable

theorem table_spec (g q n : V) :
    Seq (table g q n) ∧ lh (table g q n) = n ∧
      ∀ i < n, ⟪i, run g q i⟫ ∈ table g q n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    obtain ⟨hs, hl, ha⟩ := ih
    rw [table_succ]
    refine ⟨hs.seqCons _, by simp [hs,hl], ?_⟩
    intro i hi
    rcases le_iff_lt_succ.mpr hi with rfl | hi
    · exact mem_seqCons_iff.mpr (.inl ⟨hl.symm,rfl⟩)
    · exact mem_seqCons_iff.mpr (.inr (ha i hi))

theorem table_read (g q d i : V) (hi : i < d) :
    znth (table g q d) i = run g q i :=
  (table_spec g q d).1.znth_eq_of_mem ((table_spec g q d).2.2 i hi)

end
end TruthLib.Checker.Replace
