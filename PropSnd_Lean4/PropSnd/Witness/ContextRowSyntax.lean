import PropSnd.Witness.ContextSelector

namespace PropSnd.Witness.ContextSelector
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open Code ContextIteration
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def iterateP (C n u : Program) : Program :=
  .call iterateCore (.pair n (.pair u (.pair .zero C)))

@[simp] theorem eval_iterateP (C n u : Program) (p : V) :
    (iterateP C n u).eval p = iter 0 (C.eval p) (n.eval p) (u.eval p) := rfl

/-- The guard of row i for the literal term t:
  fold_{j<n} (E^j(t)=E^b(u) ↔ E^(j+i)(u)=E^b(u)).
  The parameter tuple is packed in order (C,u,t,b,i). -/
def contextGuardCore : Program :=
  let C := Program.fst Program.par
  let u := Program.fst (.snd Program.par)
  let t := Program.fst (.snd (.snd Program.par))
  let b := Program.fst (.snd (.snd (.snd Program.par)))
  let i := Program.snd (.snd (.snd (.snd Program.par)))
  let K := iterateP C b u
  let edge := Program.iffCode (.eqn (iterateP C Program.k t) K)
    (.eqn (iterateP C (.plus Program.k i) u) K)
  .recN (.imp (.eqn .zero .zero) (.eqn .zero .zero))
    (.condEq Program.k .zero edge (.conj Program.acc edge))

noncomputable def contextGuard (C u t b i n : V) : V :=
  contextGuardCore.eval ⟪n,⟪C,⟪u,⟪t,⟪b,i⟫⟫⟫⟫⟫

def contextGuardP (C u t b i n : Program) : Program :=
  .call contextGuardCore (.pair n (.pair C (.pair u (.pair t (.pair b i)))))

@[simp] theorem eval_contextGuardP (C u t b i n : Program) (v : V) :
    (contextGuardP C u t b i n).eval v =
      contextGuard (C.eval v) (u.eval v) (t.eval v) (b.eval v) (i.eval v) (n.eval v) := rfl

noncomputable def contextEdge (C u t b i j : V) : V :=
  iffCode (eqn (iter 0 C j t) (iter 0 C b u)) (eqn (iter 0 C (j+i) u) (iter 0 C b u))

@[simp] theorem guard_zero (C u t b i : V) : contextGuard C u t b i 0 = top := by
  simp [contextGuard, contextGuardCore, top, zeroEq]

theorem guard_succ (C u t b i n : V) :
    contextGuard C u t b i (n+1) =
      if n=0 then contextEdge C u t b i n
      else Code.and (contextGuard C u t b i n) (contextEdge C u t b i n) := by
  simp [contextGuard, contextGuardCore, contextEdge, Program.k, Program.par, Program.acc]

private theorem replace_edge (C u t b i j : V) (hc : OnlyVariable 0 C) (hu : Code.ClosedTerm u) :
    replace 0 t (contextEdge C u (variableTerm 0) b i j) = contextEdge C u t b i j := by
  have hb : Code.ClosedTerm (iter 0 C b u) := closed_iter _ _ _ hc hu _
  have hi : Code.ClosedTerm (iter 0 C (j+i) u) := closed_iter _ _ _ hc hu _
  simp only [contextEdge, Sequent.Connectives.iff, Sequent.Connectives.imp, conn,
    Code.sub_and, Code.sub_neg, Code.sub_eqn, replace_iter_variable, hb 0 t, hi 0 t]

theorem replace_guard (C u t b i n : V) (hc : OnlyVariable 0 C) (hu : Code.ClosedTerm u) :
    replace 0 t (contextGuard C u (variableTerm 0) b i n) = contextGuard C u t b i n := by
  induction n using paInd
  · unfold contextGuard; arith_def
  case z => simp [top, Sequent.Connectives.imp, conn, zeroEq]
  case step n ih =>
    rw [guard_succ, guard_succ]
    by_cases hn : n=0
    · simpa only [if_pos hn] using replace_edge C u t b i n hc hu
    · simp only [if_neg hn, Code.sub_and, ih, replace_edge C u t b i n hc hu]

/-- Actual row program for the paper's literal context selector.
Input is `(i,(C,(u,(t,s))))`, where s is the sentence list. -/
def contextRowProgram : Program :=
  let i := Program.fst .arg
  let C := Program.fst (.snd .arg)
  let u := Program.fst (.snd (.snd .arg))
  let t := Program.fst (.snd (.snd (.snd .arg)))
  let s := Program.snd (.snd (.snd (.snd .arg)))
  let b := Program.length s
  .conj (contextGuardP C u t b i (.window b)) (.entry s i)

noncomputable def rowParameters (C u t s : V) : V := ⟪C,⟪u,⟪t,s⟫⟫⟫

@[simp] theorem contextRow_evaluation (C u t s i : V) :
    MatrixFold.row contextRowProgram (rowParameters C u t s) i =
      Code.and (contextGuard C u t (len s) i (H (len s))) (nth s i) := by
  simp [MatrixFold.row, contextRowProgram, rowParameters]

/-- Substitution in every row, hence the entire matrix, is literal; no
extensionality of truth is needed here. -/
theorem replace_context_matrix (C u s t n : V) (hc : OnlyVariable 0 C)
    (hu : Code.ClosedTerm u) (hs : SentSeq s) :
    replace 0 t (MatrixFold.matrix contextRowProgram (rowParameters C u (variableTerm 0) s) n) =
      MatrixFold.matrix contextRowProgram (rowParameters C u t s) n := by
  apply MatrixFold.matrix_replace (b := n) _ _ _ _ _ _ ?_ _ le_rfl
  intro i _
  simp only [contextRow_evaluation, Code.sub_and, replace_guard C u t (len s) i _ hc hu,
    sentEntry hs i 0 t]

private theorem four_inj {a b : V} : a * 4 = b * 4 ↔ a = b :=
  mul_left_inj' (by exact_mod_cast (by decide : (4 : Nat) ≠ 0))

/-- Composition of one-variable term contexts preserves the variable restraint. -/
theorem only_apply (C : V) : ∀ x u : V,
    OnlyVariable x C → OnlyVariable x u → OnlyVariable x (replaceTerm x u C) := by
  apply paStrong (P := fun C : V => ∀ x u : V,
    OnlyVariable x C → OnlyVariable x u → OnlyVariable x (replaceTerm x u C))
  · unfold OnlyVariable
    arith_def
  intro t ih x a hc ha
  rcases termCases t with rfl | ⟨v,rfl⟩ | ⟨u,rfl⟩ | ⟨u,v,rfl⟩ | ⟨u,v,rfl⟩
  · intro y r hy; simp
  · have h : v = x := by
      by_contra hn
      have h' := hc v 0 hn
      rw [sub_variableTerm] at h'
      simp at h'
      have ht : (0 : V) < variableTerm v := (zero_le v).trans_lt (by simpa [variableTerm] using tag_lt v 1 (by decide))
      exact (ne_of_lt ht) h' 
    rw [h]; simpa using ha
  · have hc' : OnlyVariable x u := by
      intro y r hy
      have h := hc y r hy
      rw [sub_succ] at h
      simpa only [succ, add_left_inj, four_inj] using h
    have h := ih u (tag_lt u 2 (by decide)) x a hc' ha
    intro y r hy; simp [h y r hy]
  · have hh : OnlyVariable x u ∧ OnlyVariable x v := by
      have h y r hy := hc y r hy
      simp only [Code.sub_add] at h
      simp only [Code.add, add_left_inj, four_inj, pair_ext_iff] at h
      exact ⟨fun _ _ d => (h _ _ d).1, fun _ _ d => (h _ _ d).2⟩
    have lt := tag_lt ⟪u,v⟫ 3 (by decide)
    have hu := ih u ((le_pair_left _ _).trans_lt lt) x a hh.1 ha
    have hv := ih v ((le_pair_right _ _).trans_lt lt) x a hh.2 ha
    intro y r hy; simp [Code.sub_add, hu y r hy, hv y r hy]
  · have hh : OnlyVariable x u ∧ OnlyVariable x v := by
      have h y r hy := hc y r hy
      simp only [Code.sub_mul] at h
      simp only [Code.mul, add_left_inj, four_inj, pair_ext_iff] at h
      exact ⟨fun _ _ d => (h _ _ d).1, fun _ _ d => (h _ _ d).2⟩
    have lt := tag_lt ⟪u,v⟫ 4 (by decide)
    have hu := ih u ((le_pair_left _ _).trans_lt lt) x a hh.1 ha
    have hv := ih v ((le_pair_right _ _).trans_lt lt) x a hh.2 ha
    intro y r hy; simp [Code.sub_mul, hu y r hy, hv y r hy]

theorem only_iter (x C u : V) (hc : OnlyVariable x C) (hu : OnlyVariable x u) (n : V) :
    OnlyVariable x (iter x C n u) := by
  induction n using paInd
  · unfold OnlyVariable; arith_def
  case z => simpa
  case step n ih => simpa only [iter_succ] using only_apply C x _ hc ih

theorem context_open_only (C : V) (hc : OnlyVariable 0 C) (n : V) :
    OnlyVariable 0 (iter 0 C n (variableTerm 0)) :=
  only_iter 0 C (variableTerm 0) hc (fun x r hx => by simp [Ne.symm hx]) n

private theorem edge_only (C u b i j : V) (hc : OnlyVariable 0 C) (hu : Code.ClosedTerm u) :
    Only 0 (contextEdge C u (variableTerm 0) b i j) := by
  have hb : Code.ClosedTerm (iter 0 C b u) := closed_iter _ _ _ hc hu _
  have hi : Code.ClosedTerm (iter 0 C (j+i) u) := closed_iter _ _ _ hc hu _
  intro x r hx
  simp only [contextEdge, Sequent.Connectives.iff, Sequent.Connectives.imp, conn,
    Code.sub_and, Code.sub_neg, Code.sub_eqn, context_open_only C hc j x r hx, hb x r, hi x r]

theorem guard_only (C u b i n : V) (hc : OnlyVariable 0 C) (hu : Code.ClosedTerm u) :
    Only 0 (contextGuard C u (variableTerm 0) b i n) := by
  induction n using paInd
  · unfold Only contextGuard; arith_def
  case z => intro x r _; simp [top, Sequent.Connectives.imp, conn, zeroEq]
  case step n ih =>
    rw [guard_succ]
    split
    · exact edge_only C u b i n hc hu
    · intro x r hx; simp only [Code.sub_and, ih x r hx, edge_only C u b i n hc hu x r hx]

theorem open_matrix_only (C u s n : V) (hc : OnlyVariable 0 C)
    (hu : Code.ClosedTerm u) (hs : SentSeq s) :
    Only 0 (MatrixFold.matrix contextRowProgram (rowParameters C u (variableTerm 0) s) n) := by
  induction n using paInd
  · unfold Only MatrixFold.matrix; arith_def
  case z => intro x r _; simp [zeroEq]
  case step n ih =>
    intro x r hx
    rw [MatrixFold.matrix_succ]
    have hr : replace x r (MatrixFold.row contextRowProgram (rowParameters C u (variableTerm 0) s) n) =
      MatrixFold.row contextRowProgram (rowParameters C u (variableTerm 0) s) n := by
      simp [guard_only C u (len s) n (H (len s)) hc hu x r hx, sentEntry hs n x r]
    by_cases hn : n=0
    · simpa only [if_pos hn] using hr
    · simp only [if_neg hn, Sequent.Connectives.or, conn, Code.sub_neg, Code.sub_and, ih x r hx, hr]

end PropSnd.Witness.ContextSelector
