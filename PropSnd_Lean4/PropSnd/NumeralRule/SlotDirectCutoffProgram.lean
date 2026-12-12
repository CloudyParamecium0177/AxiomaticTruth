import PropSnd.NumeralRule.PureBoundedProgram

/-! Executable outer two levels of the selected Slot cutoff. Packed input is
exactly ⟪d,⟪S,B⟫⟫. Each proof row is called on ⟪K,⟪i,S⟫⟫; its bound B is
unchanged. No search for a different proof or witness is introduced. -/
namespace PropSnd.NumeralRule.SlotDirectCutoff
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def member (i s : Program) : Program := .testEq (.ins i s) s

private theorem member_correct (i s : Program) (x : V) :
    (member i s).eval x = 1 ↔ i.eval x ∈ s.eval x := by
  simp only [member,Program.eqPass,Program.eval_ins]
  constructor
  · intro he
    rw [← he]
    exact mem_insert _ _
  · exact insert_eq_self_of_mem

private def sOf (p : Program) : Program := .fst (.snd p)
private def bOf (p : Program) : Program := .snd (.snd p)
private def front (d : Program) : Program := .fst (.minus d .one)

/-- On ⟪i,x⟫, the nonmember case is vacuous; otherwise scan K<B. -/
private def rowAt (row : Program) : Program :=
  let i : Program := .fst .arg
  let x : Program := .snd .arg
  let runK : Program := .call row (.pair (.fst .arg) (.pair (.fst (.snd .arg)) (sOf (.snd (.snd .arg)))))
  .condEq (member i (sOf x)) .one
    (reject (.allBelow (reject runK) (bOf x) .arg)) .one

def test (row : Program) : Program :=
  let d : Program := .fst .arg
  .testAnd (member d (sOf .arg)) (.testAnd (.testLt (front d) (bOf .arg))
    (.testAnd (.testEq (front d) (.ins (.constant 13) .zero))
      (.allBelow (rowAt row) (sOf .arg) .arg)))

private theorem rowAt_correct (row : Program) (d S B i : V) :
    (rowAt row).eval ⟪i,⟪d,⟪S,B⟫⟫⟫ = 1 ↔
      (i ∈ S → ∃ K < B, row.eval ⟪K,⟪i,S⟫⟫ = 1) := by
  classical
  by_cases h : i ∈ S <;> simp [rowAt,sOf,bOf,member_correct,h]

/-- Exact same bottom, internal set S, row bounds B and individual row
witnesses as the modern concrete proof matrix. -/
theorem test_packed (row : Program) (d S B : V) :
    (test row).eval ⟪d,⟪S,B⟫⟫ = 1 ↔
      d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
        ∀ i ∈ S, ∃ K < B, row.eval ⟪K,⟪i,S⟫⟫ = 1 := by
  have hsingleton : (insert (13 : V) (0 : V) : V) = ({(13 : V)} : V) := by
    apply mem_ext
    intro i
    simp [← emptyset_def]
  simp only [test,Program.andPass,Program.eqPass,Program.ltPass,Program.allPass,member_correct,
    front,sOf,bOf,Program.eval_ins,Program.eval_minus,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_one,Program.eval_zero,Program.eval_constant,pi₁_pair,pi₂_pair,
    rowAt_correct,fstIdx,Nat.cast_ofNat,hsingleton]
  constructor
  · rintro ⟨hd,hf,he,h⟩
    exact ⟨hd,hf,he,fun i hi => h i (lt_of_mem hi) hi⟩
  · rintro ⟨hd,hf,he,h⟩
    exact ⟨hd,hf,he,fun i _ hi => h i hi⟩

/-- The very same packed input, with no change of witness numbering. -/
def rowsHold (row : Program) (x : V) : Prop :=
  let d := π₁ x
  let S := π₁ (π₂ x)
  let B := π₂ (π₂ x)
  d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
    ∀ i ∈ S, ∃ K < B, row.eval ⟪K,⟪i,S⟫⟫ = 1

theorem test_exact (row : Program) (x : V) : (test row).eval x = 1 ↔ rowsHold row x := by
  have e : ⟪π₁ x,⟪π₁ (π₂ x),π₂ (π₂ x)⟫⟫ = x := by rw [pair_unpair,pair_unpair]
  rw [← e]
  simpa only [rowsHold,pi₁_pair,pi₂_pair] using test_packed row (π₁ x) (π₁ (π₂ x)) (π₂ (π₂ x))

theorem test_least (row : Program) (n j : V) :
    (BoundedCutoff.inclusive (test row)).eval n = j+1 ↔
      j ≤ n ∧ rowsHold row j ∧ ∀ i < j, ¬ rowsHold row i := by
  simp only [BoundedCutoff.inclusive_least,ne_eq,test_exact]

theorem test_native (row : Program) (x : ℕ) :
    Native.run (test row) x = 1 ↔ (test row).eval x = 1 := by rw [Native.run_correct]

#print axioms test_packed
#print axioms test_exact
#print axioms test_least
#print axioms test_native
end PropSnd.NumeralRule.SlotDirectCutoff
