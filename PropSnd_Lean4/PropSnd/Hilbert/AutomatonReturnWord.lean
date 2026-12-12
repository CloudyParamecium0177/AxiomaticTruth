import Mathlib.Computability.DFA
import Mathlib.Data.Set.Finite.List

/-! Paper II §5: external finite automata and the existence of a return word.
This is separate from the internal-code conclusions of AutomatonNumerals. -/
namespace PropSnd.Hilbert.AutomatonReturnWord

variable {α σ : Type*}

/-- With a finite alphabet there are only finitely many words of bounded length. -/
theorem finite_boundedWords [Finite α] (n : ℕ) :
    {x : List α | x.length ≤ n}.Finite :=
  List.finite_length_le α n

/-- A long enough accepted word in a prefix-closed language has an accepted
prefix (w) and a nonempty return (v) at its reached state. The split is the
upstream path-splitting theorem, not a fresh pigeonhole proof. -/
theorem of_long_prefix_closed [Fintype σ] (M : DFA α σ)
    (prefixClosed : ∀ w z : List α, w ++ z ∈ M.accepts → w ∈ M.accepts)
    {x : List α} (hx : x ∈ M.accepts) (long : Fintype.card σ ≤ x.length) :
    ∃ w v : List α, w ∈ M.accepts ∧ v ≠ [] ∧ M.evalFrom (M.eval w) v = M.eval w := by
  obtain ⟨q, w, v, z, hs, _, hn, hw, hv, _⟩ :=
    M.evalFrom_split (s := M.start) long (show M.evalFrom M.start x = M.eval x from rfl)
  have ha : w ∈ M.accepts := prefixClosed w (v ++ z)
    (by simpa only [← List.append_assoc, ← hs] using hx)
  refine ⟨w, v, ha, hn, ?_⟩
  change M.evalFrom (M.evalFrom M.start w) v = M.evalFrom M.start w
  simpa only [hw] using hv

theorem of_infinite_prefix_closed [Finite α] [Fintype σ] (M : DFA α σ)
    (prefixClosed : ∀ w z : List α, w ++ z ∈ M.accepts → w ∈ M.accepts)
    (infinite : (M.accepts : Set (List α)).Infinite) :
    ∃ w v : List α, w ∈ M.accepts ∧ v ≠ [] ∧ M.evalFrom (M.eval w) v = M.eval w := by
  by_contra absent
  apply infinite
  apply (finite_boundedWords (α := α) (Fintype.card σ)).subset
  intro x hx
  change x.length ≤ Fintype.card σ
  by_contra notSmall
  exact absent (of_long_prefix_closed M prefixClosed hx
    (Nat.le_of_lt (Nat.lt_of_not_ge notSmall)))

/-- After choosing a return, the usual standard finite repetitions are
accepted. The companion PA-model module separately proves its internal orbit. -/
theorem accepts_repeat (M : DFA α σ) {w v : List α} (hw : w ∈ M.accepts)
    (loop : M.evalFrom (M.eval w) v = M.eval w) (i : ℕ) :
    w ++ (List.replicate i v).flatten ∈ M.accepts := by
  have h := M.evalFrom_of_pow (y := (List.replicate i v).flatten) loop
    (Language.join_mem_kstar fun _ hx => Set.mem_singleton_iff.mpr (List.mem_replicate.mp hx).2)
  rw [M.mem_accepts, DFA.eval, M.evalFrom_of_append]
  exact h.symm ▸ M.mem_accepts.mp hw

end PropSnd.Hilbert.AutomatonReturnWord
