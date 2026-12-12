import PropSnd.Arithmetic.Value
import PropSnd.Arithmetic.Legality
import PropSnd.Arithmetic.Induction

/-! Internal iterates of arbitrary coded term contexts, including repeated
occurrences of the distinguished variable. -/
namespace PropSnd.Witness.ContextIteration
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem replaceTerm_fusion (t : V) : ∀ x r s : V,
    replaceTerm x r (replaceTerm x s t) = replaceTerm x (replaceTerm x r s) t := by
  apply paStrong (P := fun t : V => ∀ x r s : V,
    replaceTerm x r (replaceTerm x s t) = replaceTerm x (replaceTerm x r s) t)
  · arith_def
  intro t ih x r s
  rcases termCases t with rfl | ⟨v,rfl⟩ | ⟨u,rfl⟩ | ⟨u,v,rfl⟩ | ⟨u,v,rfl⟩
  · simp
  · by_cases h : v = x <;> simp [h]
  · simp [ih u (tag_lt u 2 (by decide)) x r s]
  · have lt := tag_lt ⟪u,v⟫ 3 (by decide)
    simp [Code.sub_add, ih u ((le_pair_left _ _).trans_lt lt) x r s,
      ih v ((le_pair_right _ _).trans_lt lt) x r s]
  · have lt := tag_lt ⟪u,v⟫ 4 (by decide)
    simp [Code.sub_mul, ih u ((le_pair_left _ _).trans_lt lt) x r s,
      ih v ((le_pair_right _ _).trans_lt lt) x r s]

/-- Input is packed as the iteration count, seed, distinguished variable and
term code. The recursor is total on every PA model. -/
def iterateCore : Program :=
  .recN (.fst .arg)
    (Program.replaceTerm (.fst (.snd Program.par)) Program.acc (.snd (.snd Program.par)))

noncomputable def iter (x C n u : V) : V := iterateCore.eval ⟪n,⟪u,⟪x,C⟫⟫⟫

instance iter_def : Language.DefinableFunction₄ ℒₒᵣ (iter (V := V)) := by
  unfold iter
  definability

@[simp] theorem iter_zero (x C u : V) : iter x C 0 u = u := by
  simp [iter, iterateCore]

@[simp] theorem iter_succ (x C n u : V) :
    iter x C (n+1) u = replaceTerm x (iter x C n u) C := by
  simp [iter, iterateCore, Program.par, Program.acc]

/-- Literal code equality at arbitrary internal iteration counts. -/
theorem iter_iter (x C n a u : V) :
    iter x C n (iter x C a u) = iter x C (n+a) u := by
  induction n using paInd
  · definability
  case z => simp
  case step n ih => simpa [show n + 1 + a = n + a + 1 by ac_rfl] using (congrArg (fun t => replaceTerm x t C) ih)

/-- A translated context row specialized by literal substitution is the same
code as the row obtained by executing the context on the supplied term. -/
theorem replace_iter_variable (x C n u : V) :
    replaceTerm x u (iter x C n (variableTerm x)) = iter x C n u := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => simp [replaceTerm_fusion, ih]

theorem replace_iter_row (x C n a u : V) :
    replaceTerm x (iter x C a u) (iter x C n (variableTerm x)) =
      iter x C (n+a) u :=
  (replace_iter_variable x C n _).trans (iter_iter x C n a u)

/-- No variable other than x occurs in the coded term. -/
def OnlyVariable (x C : V) : Prop :=
  ∀ y r, y ≠ x → replaceTerm y r C = C

private theorem four_inj {a b : V} : a * 4 = b * 4 ↔ a = b :=
  mul_left_inj' (by exact_mod_cast (by decide : (4 : Nat) ≠ 0))

/-- Substituting a closed seed into a one-variable context produces a
closed term, uniformly in the internal context code. -/
theorem closed_apply (C : V) : ∀ x u : V,
    OnlyVariable x C → Code.ClosedTerm u → Code.ClosedTerm (replaceTerm x u C) := by
  apply paStrong (P := fun C : V => ∀ x u : V,
    OnlyVariable x C → Code.ClosedTerm u → Code.ClosedTerm (replaceTerm x u C))
  · unfold OnlyVariable Code.ClosedTerm
    arith_def
  intro t ih x a hc ha
  rcases termCases t with rfl | ⟨v,rfl⟩ | ⟨u,rfl⟩ | ⟨u,v,rfl⟩ | ⟨u,v,rfl⟩
  · intro y r; simp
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
    intro y r; simp [h y r]
  · have hh : OnlyVariable x u ∧ OnlyVariable x v := by
      have h y r hy := hc y r hy
      simp only [Code.sub_add] at h
      simp only [Code.add, add_left_inj, four_inj, pair_ext_iff] at h
      exact ⟨fun _ _ d => (h _ _ d).1, fun _ _ d => (h _ _ d).2⟩
    have lt := tag_lt ⟪u,v⟫ 3 (by decide)
    have hu := ih u ((le_pair_left _ _).trans_lt lt) x a hh.1 ha
    have hv := ih v ((le_pair_right _ _).trans_lt lt) x a hh.2 ha
    intro y r; simp [Code.sub_add, hu y r, hv y r]
  · have hh : OnlyVariable x u ∧ OnlyVariable x v := by
      have h y r hy := hc y r hy
      simp only [Code.sub_mul] at h
      simp only [Code.mul, add_left_inj, four_inj, pair_ext_iff] at h
      exact ⟨fun _ _ d => (h _ _ d).1, fun _ _ d => (h _ _ d).2⟩
    have lt := tag_lt ⟪u,v⟫ 4 (by decide)
    have hu := ih u ((le_pair_left _ _).trans_lt lt) x a hh.1 ha
    have hv := ih v ((le_pair_right _ _).trans_lt lt) x a hh.2 ha
    intro y r; simp [Code.sub_mul, hu y r, hv y r]

theorem closed_iter (x C u : V) (hc : OnlyVariable x C) (hu : Code.ClosedTerm u) (n : V) :
    Code.ClosedTerm (iter x C n u) := by
  induction n using paInd
  · unfold Code.ClosedTerm; arith_def
  case z => simpa
  case step n ih => simpa only [iter_succ] using closed_apply C x _ hc ih

end PropSnd.Witness.ContextIteration
