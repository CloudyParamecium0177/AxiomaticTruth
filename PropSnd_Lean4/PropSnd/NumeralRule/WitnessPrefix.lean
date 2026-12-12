import PropSnd.NumeralRule.CountableWitness
import PropSnd.Witness.FixedFormula

namespace PropSnd.NumeralRule.CountableWitness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Reflection PropSnd.Witness
open Code

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def truthSeed : Program := .eqn .zero .zero
def prefixP (row n p : Program) : Program :=
  .loop n p truthSeed (.conj Program.acc (.call row (.pair Program.par Program.k)))

noncomputable def andPrefix (row : Program) (n p : V) : V :=
  (prefixP row (.fst .arg) (.snd .arg)).eval ⟪n,p⟫

@[simp] theorem prefix_zero (row : Program) (p : V) : andPrefix row 0 p = zeroEq := by
  simp [andPrefix, prefixP, truthSeed, Program.loop, Program.eqn, Program.tag, zeroEq, Code.eqn]

theorem prefix_succ (row : Program) (n p : V) :
    andPrefix row (n+1) p = Code.and (andPrefix row n p) (row.eval ⟪p,n⟫) := by
  simp [andPrefix, prefixP, Program.loop, Program.acc, Program.par, Program.k, Program.conj, Program.tag,
    Code.and]

instance (row : Program) :
    Language.DefinableFunction₂ ℒₒᵣ (andPrefix row : V → V → V) := by
  unfold andPrefix
  arith_def

theorem prefix_only (row : Program) (x p : V) (h : ∀ i, Only x (row.eval ⟪p,i⟫)) :
    ∀ n, Only x (andPrefix row n p) := by
  apply paInd
  · unfold Only
    arith_def
  · intro z r hz
    simp [zeroEq]
  · intro n ih z r hz
    rw [prefix_succ, sub_and, ih z r hz, h n z r hz]


def instanceP (row : Program) : Program :=
  .replace (.fst (.fst .arg)) (.num (.fst (.snd (.fst .arg))))
    (.call row (.pair (.snd (.snd (.fst .arg))) (.snd .arg)))

theorem instanceP_eval (row : Program) (x y p i : V) :
    (instanceP row).eval ⟪⟪x,⟪y,p⟫⟫,i⟫ = replace x (num y) (row.eval ⟪p,i⟫) := by
  simp [instanceP]

theorem prefix_instance (row : Program) (x y p : V) :
    ∀ n, replace x (num y) (andPrefix row n p) = andPrefix (instanceP row) n ⟪x,⟪y,p⟫⟫ := by
  apply paInd
  · arith_def
  · simp [zeroEq]
  · intro n ih
    rw [prefix_succ, prefix_succ, sub_and, ih, instanceP_eval]

theorem prefix_sent (row : Program) (p : V) (h : ∀ i, Sent (row.eval ⟪p,i⟫)) :
    ∀ n, Sent (andPrefix row n p) := by
  apply paInd
  · arith_def
  · intro x r
    simp [zeroEq]
  · intro n ih
    rw [prefix_succ]
    exact sentAnd _ _ ih (h n)

private def guardP (row : Program) : Program :=
  let p := Program.fst .arg
  let j := Program.fst (.snd .arg)
  let i := Program.snd (.snd .arg)
  .condEq (.minus i j) .zero truthSeed
    (.imp (prefixP row i p) (.call row (.pair p j)))

private theorem prefixP_eval (row n p : Program) (u : V) :
    (prefixP row n p).eval u = andPrefix row (n.eval u) (p.eval u) := by
  simp [andPrefix, prefixP, Program.loop]

private theorem guardP_eval (row : Program) (p j i : V) :
    (guardP row).eval ⟪p,⟪j,i⟫⟫ =
      if i ≤ j then zeroEq else Code.imp (andPrefix row i p) (row.eval ⟪p,j⟫) := by
  simp [guardP, prefixP_eval, truthSeed, Program.eqn, Program.imp, Program.neg,
    Program.conj, Program.tag, zeroEq, Code.imp, Code.eqn, PropSnd.Sequent.Connectives.imp, Code.conn, Code.neg, Code.and]

theorem truth_prefix {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (row : Program) (p n : V) (legal : ∀ i, Sent (row.eval ⟪p,i⟫)) :
    T (andPrefix row n p) ↔ ∀ j < n, T (row.eval ⟪p,j⟫) := by
  have top : T (zeroEq : V) := by simpa [zeroEq] using cl.atomTrue
  have step (i : V) : T (andPrefix row (i+1) p) ↔
      T (andPrefix row i p) ∧ T (row.eval ⟪p,i⟫) := by
    rw [prefix_succ, cl.and _ _ (prefix_sent row p legal i) (legal i)]
  constructor
  · intro h j hj
    let f : V → V := fun i => if i ≤ j then zeroEq
      else Code.imp (andPrefix row i p) (row.eval ⟪p,j⟫)
    letI : Language.DefinableFunction₁ ℒₒᵣ f := by
      have hi : Language.DefinableFunction₁ ℒₒᵣ
          (fun i : V => (guardP row).eval ⟪p,⟪j,i⟫⟫) := by arith_def
      rwa [show (fun i : V => (guardP row).eval ⟪p,⟪j,i⟫⟫) = f from
        funext (guardP_eval row p j)] at hi
    have ftruth {i : V} (hi : j < i) :
        T (f i) ↔ (T (andPrefix row i p) → T (row.eval ⟪p,j⟫)) := by
      rw [show f i = _ from if_neg (not_le_of_gt hi)]
      exact cl.toAtomBool.impl (prefix_sent row p legal i) (legal j)
    have all := definable_truth_trace ind f (n+1) (by
      intro i _ ih
      by_cases hle : i ≤ j
      · simpa [f, hle] using top
      · have hi : j < i := lt_of_not_ge hle
        have hnz : i ≠ 0 := fun e => by simp [e] at hi
        obtain ⟨k,rfl⟩ := (zero_or_succ i).resolve_left hnz
        apply (ftruth hi).mpr
        intro ht
        have hland := (step k).mp ht
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hk | rfl
        · exact (ftruth hk).mp (ih k (lt_add_one _)) hland.1
        · exact hland.2)
    exact (ftruth hj).mp (all n (lt_add_one _)) h
  · intro h
    let f : V → V := fun i => andPrefix row i p
    letI : Language.DefinableFunction₁ ℒₒᵣ f := by
      unfold f
      arith_def
    have all := definable_truth_trace ind f (n+1) (by
      intro i hi ih
      by_cases h0 : i = 0
      · simpa [f, h0] using top
      · obtain ⟨k,rfl⟩ := (zero_or_succ i).resolve_left h0
        exact (step k).mpr ⟨ih k (lt_add_one _), h k (by simpa using hi)⟩)
    exact all n (lt_add_one _)

private def searchP (row : Program) : Program :=
  .exQ (.fst .arg) (prefixP row (.snd (.snd .arg)) (.fst (.snd .arg)))

noncomputable def searchCode (row : Program) (x p n : V) : V :=
  (searchP row).eval ⟪x,⟪p,n⟫⟫

private theorem searchCode_eq (row : Program) (x p n : V) :
    searchCode row x p n = exQ x (andPrefix row n p) := by
  simp [searchCode, searchP, prefixP_eval, Program.exQ, Program.neg, Program.allQ,
    Program.tag, Code.exQ, Code.allQ, Code.neg]

instance (row : Program) (x p : V) :
    Language.DefinableFunction₁ ℒₒᵣ (searchCode row x p) := by
  unfold searchCode
  arith_def

theorem truth_searchCode {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (row : Program) (x p n : V) (only : ∀ i, Only x (row.eval ⟪p,i⟫)) :
    T (searchCode row x p n) ↔ ∃ v, ∀ i < n, T (replace x (num v) (row.eval ⟪p,i⟫)) := by
  rw [searchCode_eq]
  rw [((wclauses_num_iff T).mpr cl).truth_exQ witnessClass_num (sent_ex (prefix_only row x p only n))]
  constructor
  · rintro ⟨_,⟨v,rfl⟩,hv⟩
    rw [prefix_instance] at hv
    have legal (i : V) : Sent ((instanceP row).eval ⟪⟪x,⟪v,p⟫⟫,i⟫) := by
      rw [instanceP_eval]
      exact sentInstance (sent_all (only i)) v
    have h := (truth_prefix cl ind _ _ _ legal).mp hv
    exact ⟨v,fun i hi => by simpa only [instanceP_eval] using h i hi⟩
  · rintro ⟨v,hv⟩
    refine ⟨num v,⟨v,rfl⟩,?_⟩
    rw [prefix_instance]
    have legal (i : V) : Sent ((instanceP row).eval ⟪⟪x,⟪v,p⟫⟫,i⟫) := by
      rw [instanceP_eval]
      exact sentInstance (sent_all (only i)) v
    exact (truth_prefix cl ind _ _ _ legal).mpr (fun i hi => by simpa only [instanceP_eval] using hv i hi)

/-- Full coded finite-conjunction/overspill argument in the original
numeral-witness language. The only remaining local inputs for applying it
to Θ are the actual open arithmetic compiler and standard finite
satisfiability from the choice lemma. -/
theorem realizeOpenProgramRows {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (row : Program) (x p b : V) (hb : Nonstandard b)
    (only : ∀ i, Only x (row.eval ⟪p,i⟫))
    (finite : ∀ n : ℕ, ∃ v, ∀ i < (n : V), T (replace x (num v) (row.eval ⟪p,i⟫))) :
    ∃ v, ∀ i : ℕ, T (replace x (num v) (row.eval ⟪p,(i:V)⟫)) := by
  obtain ⟨j, _, hj, ht⟩ := codeOverspill ind (searchCode row x p) b hb
    (fun n => (truth_searchCode cl ind row x p (n:V) only).mpr (finite n))
  obtain ⟨v,hv⟩ := (truth_searchCode cl ind row x p j only).mp ht
  exact ⟨v, fun i => hv (i:V) (hj i)⟩

end PropSnd.NumeralRule.CountableWitness
