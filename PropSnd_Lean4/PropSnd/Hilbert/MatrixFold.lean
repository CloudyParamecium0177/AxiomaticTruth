import PropSnd.Hilbert.TableShift

/-! Internal disjunction fold for arbitrary arithmetic row programs. The row
shape and the proof codes for its branches are not part of the syntax of the fold. -/
namespace PropSnd.Hilbert.MatrixFold
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open ProofCode Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {Γ : V}

def matrixCore (R : Program) : Program :=
  let r := Program.call R (.pair Program.k Program.par)
  .recN (.neg (.eqn .zero .zero)) (.condEq Program.k .zero r (.disj Program.acc r))

noncomputable def row (R : Program) (p j : V) : V := R.eval ⟪j,p⟫
noncomputable def matrix (R : Program) (p n : V) : V := (matrixCore R).eval ⟪n,p⟫

instance rowDef (R : Program) (p : V) : Language.DefinableFunction₁ ℒₒᵣ (row R p) := by
  unfold row; definability

instance matrixDef (R : Program) (p : V) : Language.DefinableFunction₁ ℒₒᵣ (matrix R p) := by
  unfold matrix; definability

@[simp] theorem matrix_zero (R : Program) (p : V) :
    matrix R p 0 = Code.neg zeroEq := by simp [matrix, matrixCore, zeroEq]

theorem matrix_succ (R : Program) (p n : V) :
    matrix R p (n+1) = if n=0 then row R p n else Code.or (matrix R p n) (row R p n) := by
  simp [matrix, matrixCore, row, Program.k, Program.par, Program.acc]

theorem matrixSent (R : Program) (p b : V)
    (hs : ∀ j < b, Sent (row R p j)) (n : V) (hn : n ≤ b) : Sent (matrix R p n) := by
  induction n using paInd
  · arith_def
  case z => rw [matrix_zero]; exact sentNeg _ sentZeroEq
  case step n ih =>
    have h := hs n (succ_le_iff_lt.mp hn)
    rw [matrix_succ]
    split
    · exact h
    · have h' := ih (le_of_lt (succ_le_iff_lt.mp hn))
      sentence_code

/-- Literal substitution commutes with constructing the whole internal row
disjunction, once it is checked at the level of a single row. -/
theorem matrix_replace (R R' : Program) (p p' x t b : V)
    (hrow : ∀ j < b, replace x t (row R p j) = row R' p' j) (n : V) (hn : n ≤ b) :
    replace x t (matrix R p n) = matrix R' p' n := by
  induction n using paInd
  · arith_def
  case z => simp [Code.sub_neg, zeroEq]
  case step n ih =>
    have h := succ_le_iff_lt.mp hn
    rw [matrix_succ, matrix_succ]
    by_cases h0 : n = 0
    · simpa only [if_pos h0] using hrow n h
    · simp only [if_neg h0, Sequent.Connectives.or, conn, Code.sub_neg, Code.sub_and, hrow n h, ih h.le]

private theorem collect (R : Program) (p b e c : V)
    (se : Sent e) (sc : Sent c) (hs : ∀ j < b, Sent (row R p j))
    (branches : ∀ j < b, HPr Γ (imp (Code.and e (row R p j)) c))
    (n : V) (hn : 0 < n) (hb : n ≤ b) :
    HPr Γ (imp (Code.and e (matrix R p n)) c) := by
  induction n using paInd
  · unfold HPr; arith_def
  case z => simp at hn
  case step n ih =>
    have lt := succ_le_iff_lt.mp hb
    rw [matrix_succ]
    split
    · exact branches n lt
    · rename_i hn0
      obtain ⟨a, ha⟩ := ih (pos_iff_ne_zero.mpr hn0) lt.le
      obtain ⟨q, hq⟩ := branches n lt
      exact ⟨_, orCases_ok e c _ _ ha hq se sc (matrixSent R p b hs n lt.le) (hs n lt)⟩

private theorem inject (R : Program) (p b a : V)
    (hs : ∀ j < b, Sent (row R p j)) (sa : Sent (row R p a))
    (n : V) (ha : a < n) (hb : n ≤ b) :
    HPr Γ (imp (row R p a) (matrix R p n)) := by
  induction n using paInd
  · unfold HPr; arith_def
  case z => simp at ha
  case step n ih =>
    have lt := succ_le_iff_lt.mp hb
    have sf := matrixSent R p b hs n lt.le
    have sr := hs n lt
    rw [matrix_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ha) with h | rfl
    · rw [if_neg (ne_of_gt ((zero_le _).trans_lt h))]
      obtain ⟨q, hq⟩ := ih h lt.le
      exact ⟨_, trans_ok _ _ _ hq (injLeft_ok _ _ sf sr) sa sf (by sentence_code)⟩
    · by_cases h : a = 0
      · rw [if_pos h]; exact ⟨_, identity_ok _ sa⟩
      · rw [if_neg h]; exact ⟨_, injRight_ok _ _ sf sr⟩

/-- If every row implies the selected entry under the anchors, and the
selected entry implies its own row, then the complete internal matrix is
equivalent to the selected entry under those anchors. No internal choice of
a proof of each separate row is required; the induction uses only PA. -/
theorem instance_certificate (R : Program) (p b a e c : V)
    (ha : a < b) (se : Sent e) (sc : Sent c)
    (hs : ∀ j < b, Sent (row R p j))
    (branches : ∀ j < b, HPr Γ (imp (Code.and e (row R p j)) c))
    (selected : HPr Γ (imp c (row R p a))) :
    HPr Γ (imp e (iffCode (matrix R p b) c)) := by
  obtain ⟨p₀, hp₀⟩ := collect R p b e c se sc hs branches b ((zero_le _).trans_lt ha) le_rfl
  obtain ⟨p₁, hp₁⟩ := inject R p b a hs (hs a ha) b ha le_rfl
  obtain ⟨p₂, hp₂⟩ := selected
  have sm := matrixSent R p b hs b le_rfl
  exact ⟨_, finish_ok _ _ _ hp₀ (trans_ok _ _ _ hp₂ hp₁ sc (hs a ha) sm) se sm sc⟩

end PropSnd.Hilbert.MatrixFold
