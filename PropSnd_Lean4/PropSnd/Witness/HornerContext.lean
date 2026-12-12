import PropSnd.Witness.FixedFormula
import PropSnd.Witness.ContextIteration

namespace PropSnd.Witness.ContextIteration
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Literal syntax of a Horner zero-digit append, without simplifying + 0. -/
noncomputable def hornerContext (x k : V) : V :=
  Code.add (Code.mul (variableTerm x) (num k)) 0

theorem hornerContext_only (x k : V) : OnlyVariable x (hornerContext x k) := by
  intro y r hy
  have hxy : x ≠ y := Ne.symm hy
  simp [hornerContext, Code.sub_add, Code.sub_mul, hxy]

@[simp] theorem apply_hornerContext_value (x k t : V) :
    value (replaceTerm x t (hornerContext x k)) = value t * k := by
  simp [hornerContext, Code.sub_add, Code.sub_mul]

noncomputable def hornerZeroValue (x k n : V) : V :=
  value (iter x (hornerContext x k) n (num 1))

private instance hornerValue_def (x k : V) :
    Language.DefinableFunction₁ ℒₒᵣ (hornerZeroValue x k : V → V) := by
  unfold hornerZeroValue
  arith_def

@[simp] theorem hornerZeroValue_zero (x k : V) : hornerZeroValue x k 0 = 1 := by
  simp [hornerZeroValue]

@[simp] theorem hornerZeroValue_succ (x k n : V) :
    hornerZeroValue x k (n+1) = hornerZeroValue x k n * k := by
  simp [hornerZeroValue]

private theorem hornerZeroValue_pos (x k : V) (hk : 1 < k) (n : V) :
    0 < hornerZeroValue x k n := by
  induction n using paInd
  · definability
  case z => simp
  case step n ih => simpa using mul_pos ih ((zero_lt_one (α := V)).trans hk)

theorem hornerZeroValue_strictMono (x k : V) (hk : 1 < k) :
    StrictMono (hornerZeroValue x k) := by
  intro m n
  induction n using paInd
  · definability
  case z => intro h; exact ((zero_le m).not_gt h).elim
  case step n ih =>
    intro h
    have hn : hornerZeroValue x k n < hornerZeroValue x k (n+1) := by
      simpa using mul_lt_mul_of_pos_left hk (hornerZeroValue_pos x k hk n)
    rcases (le_iff_eq_or_lt.mp (lt_succ_iff_le.mp h)) with rfl | h'
    · exact hn
    · exact (ih h').trans hn

/-- For any positive index gap (in particular b!), the endpoint truth
comparison is strict. This claim does not posit a designated numeral syntax. -/
theorem horner_endpoint_distinct (x k b gap : V) (hk : 1 < k) (hg : 0 < gap) :
    value (iter x (hornerContext x k) b (num 1)) ≠
      value (iter x (hornerContext x k) (b+gap) (num 1)) :=
  ne_of_lt (hornerZeroValue_strictMono x k hk (lt_add_of_pos_right _ hg))

/-- At the values of Horner zero chains there is only the chosen spelling.
At all other values every closed term is permitted. -/
def hornerSparseW (x k t : V) : Prop :=
  (∃ n, t = iter x (hornerContext x k) n (num 1)) ∨
    (Code.ClosedTerm t ∧ ∀ n, value t ≠ hornerZeroValue x k n)

theorem hornerSparse_witnessClass (x k : V) :
    PropSnd.Witness.WitnessClass (hornerSparseW x k) := by
  constructor
  · intro t ht
    rcases ht with ⟨n, rfl⟩ | ⟨ht, _⟩
    · exact closed_iter x _ _ (hornerContext_only x k) (num_closed _) n
    · exact ht
  · intro d
    classical
    by_cases h : ∃ n, hornerZeroValue x k n = d
    · obtain ⟨n, hn⟩ := h
      exact ⟨_, Or.inl ⟨n, rfl⟩, hn⟩
    · refine ⟨num d, Or.inr ⟨num_closed _, ?_⟩, val_num d⟩
      intro n hn
      exact h ⟨n, hn.symm.trans (val_num d)⟩

theorem hornerSparse_unique (x k i t : V) (hk : 1 < k)
    (ht : hornerSparseW x k t) (hv : value t = hornerZeroValue x k i) :
    t = iter x (hornerContext x k) i (num 1) := by
  rcases ht with ⟨n, rfl⟩ | ⟨_, h⟩
  · have he : n = i := (hornerZeroValue_strictMono x k hk).injective hv
    rw [he]
  · exact (h i hv).elim

end PropSnd.Witness.ContextIteration
