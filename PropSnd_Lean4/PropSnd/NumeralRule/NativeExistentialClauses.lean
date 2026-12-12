import PropSnd.NumeralRule.NativeExistentialDual
import PropSnd.Witness.Interpretation

/-! The existential and universal truth clauses are interchanged on
the same arithmetic structure. Nothing here reasons by induction on
truth of a nonstandard parse tree. -/
namespace PropSnd.NumeralRule.NativeExistential
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

structure ExistsClauses (T : V → Prop) : Prop extends AtomBool T where
  existsQ : ∀ v p : V, Sent (existsCode v p) →
    (T (existsCode v p) ↔ ∃ a, T (replace v (num a) p))

noncomputable def pull (T : V → Prop) (s : V) : Prop := T (dual s)

theorem pull_twice (T : V → Prop) : pull (pull T) = T := by
  funext s
  unfold pull
  rw [dual_twice]

theorem pull_atomBool (cl : AtomBool T) : AtomBool (pull T) where
  atom s t hs ht := by unfold pull; rw [dual_eqn]; exact cl.atom _ _ hs ht
  neg p hp := by
    unfold pull
    have hf := (dual_sent _).mpr hp
    have hh := toggle_sent hf
    rw [dual_neg]
    split
    · rw [cl.neg _ (sentNeg _ hh),cl.neg _ hh,toggle_truth cl.neg hf]
      simp
    · exact toggle_truth cl.neg hf
  and p q hp hq := by
    unfold pull
    rw [dual_conj]
    exact cl.and _ _ ((dual_sent _).mpr hp) ((dual_sent _).mpr hq)

theorem binder_sent {v p : V} (hp : Sent (allQ v p)) :
    Sent (allQ v (toggle (dual p))) := by
  have h := (dual_sent _).mpr hp
  rw [dual_quant] at h
  exact (sent_neg_iff _).mp h

theorem binder_instance (cl : AtomBool T) {v p : V} (hp : Sent (allQ v p)) (a : V) :
    T (replace v (num a) (toggle (dual p))) ↔ ¬T (dual (replace v (num a) p)) := by
  rw [←toggle_replace,←dual_replace]
  exact toggle_truth cl.neg ((dual_sent _).mpr (sentInstance hp a))

theorem universal_to_existential (cl : Clauses T) : ExistsClauses (pull T) where
  toAtomBool := pull_atomBool cl.toAtomBool
  existsQ v p hp := by
    change T (dual (allQ v p)) ↔ ∃ a, T (dual (replace v (num a) p))
    have ht := binder_sent (v:=v) (p:=p) hp
    rw [dual_quant,cl.neg _ ht,cl.allQ _ _ ht]
    simp only [binder_instance cl.toAtomBool (v:=v) (p:=p) hp,Classical.not_forall,Classical.not_not]

theorem existential_to_universal (cl : ExistsClauses T) : Clauses (pull T) where
  toAtomBool := pull_atomBool cl.toAtomBool
  allQ v p hp := by
    change T (dual (allQ v p)) ↔ ∀ a, T (dual (replace v (num a) p))
    have ht := binder_sent hp
    rw [dual_quant,cl.neg _ ht]
    change (¬T (existsCode v (toggle (dual p)))) ↔ _
    rw [cl.existsQ _ _ ht]
    simp only [binder_instance cl.toAtomBool hp,not_exists,Classical.not_not]

theorem pull_typing (ht : Typing T) : Typing (pull T) :=
  fun s h => (dual_sent s).mp (ht _ h)

theorem pull_reg (rg : Simul.Reg T) : Simul.Reg (pull T) := by
  intro p xs ts us hd l r terms ht hu
  have ht' := (dual_sent _).mpr ht
  have hu' := (dual_sent _).mpr hu
  unfold pull
  rw [dual_simul] at ht' hu'
  rw [dual_simul,dual_simul]
  exact rg _ _ _ _ hd l r terms ht' hu'

/-- Transfer for the full induction scheme in the *raw* truth symbol. -/
theorem pull_induction (hi : IDelta0 T) : IDelta0 (pull T) :=
  idelta0_transfer dual (fun _ => Iff.rfl) hi

end PropSnd.NumeralRule.NativeExistential
