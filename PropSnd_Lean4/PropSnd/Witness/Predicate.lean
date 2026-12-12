import PropSnd.Witness.OneNode
import PropSnd.Witness.Transfer

/-!
# Round 5 (N5, application): the new predicate inherits bounded induction

Paper 2, proof of Proposition `witness-classes`: "Let `h(e)` be the code of
`F_{k(e)}(ē)` on sentence codes and a fixed false sentence code otherwise. Then `h` is
PA-provably total and `T'(e) ↔ T(h(e))` on the entire domain"; paper 3 §3 (the
unregularized definition has the form `Sent(e) ∧ T(h(e))`).

* `hT ω e` is `F_{sk e}(ē)` on sentence codes and `¬(0=0)` elsewhere. The sentence test is
  inside `h`: the induction transfer never treats `Sent` as a bounded formula.
* `hTProg ω` is a `Program` with `(hTProg ω).eval = hT ω` (`eval_hTProg`); its graph is a
  fixed parameter-free `𝚺₁` formula, used at the object level (N6).
* `Tnew_iff_hT`: `T'(e) ↔ T(h(e))` for every `e`, illegal codes included; on a
  non-sentence both sides are false (the atomic and negation clauses give
  `¬T(¬(0=0))`).
* `Tnew_idelta0`: `IΔ₀(T) → IΔ₀(T')`, by the general transfer `idelta0_transfer`.
* `transfer_model`: the model-level content of paper 3 Theorem 1 (unregularized: first
  and third assertions) and of the step "every model of `CT_{0,W}` admits a `V`-truth
  predicate with bounded induction" of paper 2 Proposition 5.2.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Tree
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The fixed false sentence `¬(0 = 0)`. -/
noncomputable def falseSent : V := Code.neg (eqn 0 0)

open Classical in
/-- `h(e)`: the code of `F_{sk e}(ē)` on sentence codes, `¬(0=0)` elsewhere. -/
noncomputable def hT (ω : Semisentence ℒₒᵣ 1) (e : V) : V :=
  if Sent e then replace 0 (num e) (gen ω (sk e)) else falseSent

/-- `h` as a program (wrapped: its body contains the quoted graph formulas of `gen`). -/
irreducible_def hTProg (ω : Semisentence ℒₒᵣ 1) : Program :=
  Program.condEq (Program.call Program.sentenceTest Program.arg) Program.one
    (Program.replace Program.zero (Program.num Program.arg)
      (Program.call (genProg ω) (Program.call skProg Program.arg)))
    (Program.neg (Program.eqn Program.zero Program.zero))

theorem eval_hTProg (ω : Semisentence ℒₒᵣ 1) (e : V) : (hTProg ω).eval e = hT ω e := by
  rw [hTProg_def]
  simp only [Program.eval_condEq, Program.eval_call, Program.eval_arg, Program.eval_one,
    interp_replace, interp_num, Program.eval_zero, interp_neg, interp_eqn]
  change (if Program.sentenceTest.eval e = 1 then replace 0 (num e) (gen ω (sk e)) else Code.neg (eqn 0 0)) = _
  unfold hT falseSent
  by_cases h : Sent e
  · rw [if_pos ((Program.sentencePass e).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((Program.sentencePass e).mp h')), if_neg h]

instance hTDef (ω : Semisentence ℒₒᵣ 1) : Language.DefinableFunction₁ ℒₒᵣ (hT (V := V) ω) := by
  have e : hT (V := V) ω = (hTProg ω).eval := funext fun x => (eval_hTProg ω x).symm
  rw [e]; exact progDef _

private theorem closed_zero : Code.ClosedTerm (0 : V) := fun x r => Code.sub_zero x r

private theorem sent_eqn00 : Sent (eqn 0 0 : V) := by
  intro x r; simp [closed_zero x r]

section
variable {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T) (ω : Semisentence ℒₒᵣ 1)
include cl

theorem not_truth_falseSent : ¬ T (falseSent : V) := by
  unfold falseSent
  rw [cl.neg _ sent_eqn00, cl.atom _ _ closed_zero closed_zero]
  simp

/-- `T'(e) ↔ T(h(e))` on the whole domain. -/
theorem Tnew_iff_hT (e : V) : Tnew T ω e ↔ T (hT ω e) := by
  unfold Tnew Vl hT
  by_cases h : Sent e
  · rw [if_pos h]; exact ⟨fun H => H.2, fun H => ⟨h, H⟩⟩
  · rw [if_neg h]; exact ⟨fun H => (h H.1).elim, fun H => (not_truth_falseSent cl H).elim⟩

/-- **Bounded induction transfers to the new predicate.** -/
theorem Tnew_idelta0 (ind : IDelta0 T) : IDelta0 (Tnew T ω) :=
  idelta0_transfer (hT ω) (Tnew_iff_hT cl ω) ind

include wc in
/-- **Model-level transfer.** For any predicate `T` with the clauses `CT⁻_W` of a witness
class `W`, and any fixed formula `ω` defining a class of closed terms, the predicate
`T'(e) = Sent(e) ∧ V_{sk e}(e)` satisfies the clauses `CT⁻_V` for `V = Wof ω`, typing, and
`IΔ₀(T) → IΔ₀(T')`. Typing of `T` and coverage of the target class are not used. -/
theorem transfer_model (hV : ∀ n : V, Wof ω n → Code.ClosedTerm n) :
    WClauses (Wof ω) (Tnew T ω) ∧ Typing (Tnew T ω) ∧ (IDelta0 T → IDelta0 (Tnew T ω)) :=
  ⟨Tnew_wclauses wc cl ω hV, Tnew_typing ω, Tnew_idelta0 cl ω⟩

end

end PropSnd.Witness
