import PropSnd.Five.Convert
import PropSnd.Witness.Regular

/-!
# Round 7 (R7-c, truth): compositional truth across the two presentations (model level)

Everything is in an arbitrary model `V` of PA, for an arbitrary predicate on `V`, every
internal code and internal lists of any internal length.

**Five-symbol clauses** (paper 3, §1). `WClauses5 W T`: `T(s = t) ↔ s° = t°` for closed terms,
`T(¬φ) ↔ ¬T(φ)`, `T(φ ∧ ψ) ↔ T(φ) ∧ T(ψ)`, `T(φ ∨ ψ) ↔ T(φ) ∨ T(ψ)` for sentences, and for
every quantified sentence `Qv θ` (vacuous binders included)
`T(∃v θ) ↔ ∃t (W(t) ∧ T(θ[t/v]))`, `T(∀v θ) ↔ ∀t (W(t) → T(θ[t/v]))`. `Typing5 T`:
`T(e) → Sent₅(e)`. `Reg5 T`: full simultaneous REG on five-symbol codes (the round-4 form;
`RegFV5` is the paper's wording, `reg5_iff_regFV5`).

**Direction 1 (five-symbol source → three-symbol predicate).** For `T` with `WClauses5 W T`,
`predEmbed T f = Sent(f) ∧ T(ι f)` satisfies the three-symbol clauses `WClauses W`
(`predEmbed_wclauses`) and typing; `Reg5 T → Reg (predEmbed T)`;
`IΔ₀(T) → IΔ₀(predEmbed T)`. Each three-symbol clause is one five-symbol clause at the same
node, by `ι(¬p) = ¬₅ ι p`, `ι(p ∧ q) = ι p ∧₅ ι q`, `ι(∀v p) = ∀₅v ι p` and
`ι(θ[t/v]) = (ι θ)[t/v]`.

**Direction 2 (three-symbol predicate → five-symbol predicate).** For `P` with `WClauses W P`,
`predExpand P e = Sent₅(e) ∧ P(τ e)` satisfies `WClauses5 W` (`predExpand_wclauses5`) and
`Typing5`; `Reg P → Reg5 (predExpand P)`; `IΔ₀(P) → IΔ₀(predExpand P)`. At `∨` and `∃` the
clause is obtained by opening a fixed number of three-symbol clauses of `P` at the nodes of
`τ(φ ∨ ψ) = ¬(¬τφ ∧ ¬τψ)` and `τ(∃v θ) = ¬∀v ¬τθ`; the instances are
`τ(θ[t/v]) = (τθ)[t/v]`.

**What is not claimed.** The truth value of a five-symbol sentence `φ ∨ ψ` under an original
five-symbol predicate is never identified with that of `¬(¬φ ∧ ¬ψ)`: the new predicates are
defined through `ι` and `τ`, and each of their clauses is checked from clauses of the given
predicate at one node. The two directions are interpretations in each direction; no claim
is made that the round trip returns the original predicate (the expansion `τ` is not
injective, and `predEmbed (predExpand P) = P` only because `τ ∘ ι = id`, while
`predExpand (predEmbed T)` evaluates `T` at `ι(τ e)`, not at `e`).

**IΔ₀** is transferred along the PA-provably total arithmetic graphs of the functions
`e ↦ (Sent e ? ι e : ¬₅(0 = 0))` and `e ↦ (Sent(τ e) ? τ e : ¬(0 = 0))` by round 5's
`idelta0_transfer_graph`; the sentence test is inside the function, never used as a bounded
formula. No induction involving a truth predicate is used anywhere else.
-/

namespace PropSnd.Five
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### The five-symbol clauses -/

/-- The clauses of five-symbol `CT⁻_W` without typing. -/
structure WClauses5 (W T : V → Prop) : Prop where
  atom : ∀ l r : V, ClosedTerm l → ClosedTerm r → (T (eqn5 l r) ↔ value l = value r)
  neg : ∀ f, Sent5 f → (T (neg5 f) ↔ ¬ T f)
  and : ∀ f g, Sent5 f → Sent5 g → (T (and5 f g) ↔ T f ∧ T g)
  or : ∀ f g, Sent5 f → Sent5 g → (T (or5 f g) ↔ T f ∨ T g)
  exQ : ∀ v f, Sent5 (exQ5 v f) → (T (exQ5 v f) ↔ ∃ t, W t ∧ T (replace5 v t f))
  allQ : ∀ v f, Sent5 (allQ5 v f) → (T (allQ5 v f) ↔ ∀ t, W t → T (replace5 v t f))

/-- Typing `T(e) → Sent₅(e)`. -/
def Typing5 (T : V → Prop) : Prop := ∀ e, T e → Sent5 e

/-- Full simultaneous REG on five-symbol codes (internal lists of any internal length). -/
def Reg5 (T : V → Prop) : Prop :=
  ∀ f xs ts ts' : V, DistinctUpTo (len xs) xs → len ts = len xs → len ts' = len xs →
    (∀ i < len xs, ClosedTerm (nth ts i) ∧ ClosedTerm (nth ts' i) ∧ value (nth ts i) = value (nth ts' i)) →
    Sent5 (simul5 xs ts f) → Sent5 (simul5 xs ts' f) → (T (simul5 xs ts f) ↔ T (simul5 xs ts' f))

/-- REG in the wording of paper 3 (the list contains all free variables of `θ`). -/
def RegFV5 (T : V → Prop) : Prop :=
  ∀ f xs ts ts' : V, DistinctUpTo (len xs) xs → len ts = len xs → len ts' = len xs →
    (∀ v, FreeIn5 v f → ∃ i < len xs, nth xs i = v) →
    (∀ i < len xs, ClosedTerm (nth ts i) ∧ ClosedTerm (nth ts' i) ∧ value (nth ts i) = value (nth ts' i)) →
    (T (simul5 xs ts f) ↔ T (simul5 xs ts' f))

theorem reg5_iff_regFV5 (T : V → Prop) : Reg5 T ↔ RegFV5 T := by
  constructor
  · intro h f xs ts ts' hd l1 l2 hfv hc
    have c1 : ClosedUpTo (len xs) ts := fun i hi => (hc i hi).1
    have c2 : ClosedUpTo (len xs) ts' := fun i hi => (hc i hi).2.1
    exact h f xs ts ts' hd l1 l2 hc ((sent5_simul_iff c1 f).mpr hfv) ((sent5_simul_iff c2 f).mpr hfv)
  · intro h f xs ts ts' hd l1 l2 hc s1 _
    have c1 : ClosedUpTo (len xs) ts := fun i hi => (hc i hi).1
    exact h f xs ts ts' hd l1 l2 ((sent5_simul_iff c1 f).mp s1) hc

/-! ### Small facts -/

theorem sent_eqn_closed {l r : V} (hl : ClosedTerm l) (hr : ClosedTerm r) : Sent (eqn l r) := by
  intro x r'; rw [sub_eqn, hl x r', hr x r']

theorem sent5_eqn_closed {l r : V} (hl : ClosedTerm l) (hr : ClosedTerm r) : Sent5 (eqn5 l r) := by
  rw [← sent_expand, expand_eqn5]; exact sent_eqn_closed hl hr

private theorem closed0 : ClosedTerm (0 : V) := fun x r => sub_zero x r

/-- The fixed false five-symbol sentence `¬(0 = 0)`. -/
noncomputable def falseSent5 : V := neg5 (eqn5 0 0)

theorem not_truth_falseSent5 {W T : V → Prop} (cl : WClauses5 W T) : ¬ T (falseSent5 : V) := by
  unfold falseSent5
  rw [cl.neg _ (sent5_eqn_closed closed0 closed0), cl.atom _ _ closed0 closed0]
  simp

theorem graph_eval (p : Program) (y e : V) : Semiformula.Evalbm V ![y, e] p.graph.val ↔ y = p.eval e := by
  simp [(Program.impl (V := V) p).spec.iff, Program.eval]

/-! ### Direction 1: from a five-symbol source to a three-symbol predicate -/

/-- `T₃(f) = Sent(f) ∧ T(ι f)`. -/
def predEmbed (T : V → Prop) (f : V) : Prop := Sent f ∧ T (embed f)

theorem predEmbed_typing (T : V → Prop) : Typing (predEmbed T) := fun _ h => h.1

section embed
variable {W T : V → Prop} (hW : ∀ t, W t → ClosedTerm t) (cl : WClauses5 W T)
include cl

theorem predEmbed_atom (l r : V) (hl : ClosedTerm l) (hr : ClosedTerm r) :
    predEmbed T (eqn l r) ↔ value l = value r := by
  unfold predEmbed; rw [embed_eqn, cl.atom l r hl hr]
  exact ⟨fun h => h.2, fun h => ⟨sent_eqn_closed hl hr, h⟩⟩

theorem predEmbed_neg (f : V) (hf : Sent f) : predEmbed T (Code.neg f) ↔ ¬ predEmbed T f := by
  unfold predEmbed; rw [embed_neg, cl.neg _ ((sent5_embed f).mpr hf)]
  exact ⟨fun h h' => h.2 h'.2, fun h => ⟨sentNeg f hf, fun h' => h ⟨hf, h'⟩⟩⟩

theorem predEmbed_and (f g : V) (hf : Sent f) (hg : Sent g) :
    predEmbed T (Code.and f g) ↔ predEmbed T f ∧ predEmbed T g := by
  unfold predEmbed; rw [embed_and, cl.and _ _ ((sent5_embed f).mpr hf) ((sent5_embed g).mpr hg)]
  exact ⟨fun h => ⟨⟨hf, h.2.1⟩, ⟨hg, h.2.2⟩⟩, fun h => ⟨sentAnd f g hf hg, h.1.2, h.2.2⟩⟩

include hW in
theorem predEmbed_allQ (v f : V) (h : Sent (allQ v f)) :
    predEmbed T (allQ v f) ↔ ∀ t, W t → predEmbed T (replace v t f) := by
  have h5 : Sent5 (allQ5 v (embed f)) := by rw [← embed_allQ, sent5_embed]; exact h
  unfold predEmbed; rw [embed_allQ, cl.allQ _ _ h5]
  constructor
  · rintro ⟨-, H⟩ t ht
    exact ⟨Subst.sentInstanceTerm h (hW t ht), by rw [embed_replace]; exact H t ht⟩
  · intro H
    exact ⟨h, fun t ht => by rw [← embed_replace]; exact (H t ht).2⟩

include hW in
/-- **Direction 1, clauses.** A five-symbol `CT⁻_W` predicate defines, through `ι`, a
predicate with the three-symbol clauses `CT⁻_W`. -/
theorem predEmbed_wclauses : WClauses W (predEmbed T) :=
  { atom := predEmbed_atom cl
    neg := predEmbed_neg cl
    and := predEmbed_and cl
    allQ := predEmbed_allQ hW cl }

end embed

/-- **Direction 1, REG.** -/
theorem predEmbed_reg {T : V → Prop} (reg : Reg5 T) : Reg (predEmbed T) := by
  intro f xs ts ts' hd l1 l2 hc s1 s2
  have s1' : Sent5 (simul5 xs ts (embed f)) := by rw [← embed_simul, sent5_embed]; exact s1
  have s2' : Sent5 (simul5 xs ts' (embed f)) := by rw [← embed_simul, sent5_embed]; exact s2
  unfold predEmbed
  rw [embed_simul, embed_simul]
  exact ⟨fun h => ⟨s2, (reg _ xs ts ts' hd l1 l2 hc s1' s2').mp h.2⟩,
    fun h => ⟨s1, (reg _ xs ts ts' hd l1 l2 hc s1' s2').mpr h.2⟩⟩

/-- `h_ι(e) = ι e` on sentences, `¬₅(0 = 0)` elsewhere. -/
def hEmbedProg : Program :=
  Program.condEq (Program.call Program.sentenceTest Program.arg) Program.one
    (Program.call embedProg Program.arg) (neg5P (eqn5P Program.zero Program.zero))

open Classical in
theorem eval_hEmbedProg (e : V) : hEmbedProg.eval e = if Sent e then embed e else falseSent5 := by
  simp only [hEmbedProg, Program.eval_condEq, Program.eval_call, Program.eval_arg, Program.eval_one,
    eval_neg5P, eval_eqn5P, Program.eval_zero]
  by_cases h : Sent e
  · rw [if_pos ((Program.sentencePass e).mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h ((Program.sentencePass e).mp h')), if_neg h]; rfl

/-- **Direction 1, bounded induction.** -/
theorem predEmbed_idelta0 {W T : V → Prop} (cl : WClauses5 W T) (ind : IDelta0 T) : IDelta0 (predEmbed T) := by
  refine idelta0_transfer_graph (provablyFunctional_program hEmbedProg) (fun e => ?_) ind
  simp only [graph_eval, exists_eq_left, eval_hEmbedProg]
  unfold predEmbed
  by_cases h : Sent e
  · rw [if_pos h]; exact ⟨fun H => H.2, fun H => ⟨h, H⟩⟩
  · rw [if_neg h]; exact ⟨fun H => (h H.1).elim, fun H => (not_truth_falseSent5 cl H).elim⟩

/-! ### Direction 2: from a three-symbol predicate to a five-symbol predicate -/

/-- `P₅(e) = Sent₅(e) ∧ P(τ e)`. -/
def predExpand (P : V → Prop) (e : V) : Prop := Sent5 e ∧ P (expand e)

theorem predExpand_typing5 (P : V → Prop) : Typing5 (predExpand P) := fun _ h => h.1

private theorem s3 {f : V} (hf : Sent5 f) : Sent (expand f) := (sent_expand f).mpr hf

section expand
variable {W P : V → Prop} (hW : ∀ t, W t → ClosedTerm t) (cl : WClauses W P)
include cl

theorem predExpand_atom (l r : V) (hl : ClosedTerm l) (hr : ClosedTerm r) :
    predExpand P (eqn5 l r) ↔ value l = value r := by
  unfold predExpand; rw [expand_eqn5, cl.atom l r hl hr]
  exact ⟨fun h => h.2, fun h => ⟨sent5_eqn_closed hl hr, h⟩⟩

theorem predExpand_neg (f : V) (hf : Sent5 f) : predExpand P (neg5 f) ↔ ¬ predExpand P f := by
  have hn : Sent5 (neg5 f) := by rw [← sent_expand, expand_neg5]; exact sentNeg _ (s3 hf)
  unfold predExpand; rw [expand_neg5, cl.neg _ (s3 hf)]
  exact ⟨fun h h' => h.2 h'.2, fun h => ⟨hn, fun h' => h ⟨hf, h'⟩⟩⟩

theorem predExpand_and (f g : V) (hf : Sent5 f) (hg : Sent5 g) :
    predExpand P (and5 f g) ↔ predExpand P f ∧ predExpand P g := by
  have hn : Sent5 (and5 f g) := by rw [← sent_expand, expand_and5]; exact sentAnd _ _ (s3 hf) (s3 hg)
  unfold predExpand; rw [expand_and5, cl.and _ _ (s3 hf) (s3 hg)]
  exact ⟨fun h => ⟨⟨hf, h.2.1⟩, ⟨hg, h.2.2⟩⟩, fun h => ⟨hn, h.1.2, h.2.2⟩⟩

/-- The `∨` clause: three clauses of `P` at the nodes of `¬(¬τφ ∧ ¬τψ)`. -/
theorem predExpand_or (f g : V) (hf : Sent5 f) (hg : Sent5 g) :
    predExpand P (or5 f g) ↔ predExpand P f ∨ predExpand P g := by
  have nf := sentNeg _ (s3 hf)
  have ng := sentNeg _ (s3 hg)
  have hn : Sent5 (or5 f g) := by
    rw [← sent_expand, expand_or5]; exact sentNeg _ (sentAnd _ _ nf ng)
  unfold predExpand
  rw [expand_or5, cl.neg _ (sentAnd _ _ nf ng), cl.and _ _ nf ng, cl.neg _ (s3 hf), cl.neg _ (s3 hg)]
  constructor
  · rintro ⟨-, h⟩
    by_cases h1 : P (expand f)
    · exact Or.inl ⟨hf, h1⟩
    · by_cases h2 : P (expand g)
      · exact Or.inr ⟨hg, h2⟩
      · exact (h ⟨h1, h2⟩).elim
  · rintro (h | h)
    · exact ⟨hn, fun h' => h'.1 h.2⟩
    · exact ⟨hn, fun h' => h'.2 h.2⟩

include hW in
theorem predExpand_allQ (v f : V) (h : Sent5 (allQ5 v f)) :
    predExpand P (allQ5 v f) ↔ ∀ t, W t → predExpand P (replace5 v t f) := by
  have h3 : Sent (allQ v (expand f)) := by rw [← expand_allQ5]; exact s3 h
  unfold predExpand; rw [expand_allQ5, cl.allQ _ _ h3]
  constructor
  · rintro ⟨-, H⟩ t ht
    exact ⟨sent5_instance_allQ h (hW t ht), by rw [expand_replace]; exact H t ht⟩
  · intro H
    exact ⟨h, fun t ht => by rw [← expand_replace]; exact (H t ht).2⟩

include hW in
/-- The `∃` clause: the clauses of `P` at the nodes of `¬∀v ¬τθ` and at the instances. -/
theorem predExpand_exQ (v f : V) (h : Sent5 (exQ5 v f)) :
    predExpand P (exQ5 v f) ↔ ∃ t, W t ∧ predExpand P (replace5 v t f) := by
  have h3 : Sent (Code.neg (allQ v (Code.neg (expand f)))) := by rw [← expand_exQ5]; exact s3 h
  have h3' := sent_of_sent_neg h3
  unfold predExpand; rw [expand_exQ5, cl.neg _ h3', cl.allQ _ _ h3']
  have inst : ∀ t, W t → (P (replace v t (Code.neg (expand f))) ↔ ¬ P (expand (replace5 v t f))) := by
    intro t ht
    rw [Code.sub_neg, cl.neg _ (by rw [← expand_replace]; exact s3 (sent5_instance_exQ h (hW t ht))),
      expand_replace]
  constructor
  · rintro ⟨-, H⟩
    by_contra hc
    exact H fun t ht => (inst t ht).mpr fun hp => hc ⟨t, ht, sent5_instance_exQ h (hW t ht), hp⟩
  · rintro ⟨t, ht, -, hp⟩
    exact ⟨h, fun H => (inst t ht).mp (H t ht) hp⟩

include hW in
/-- **Direction 2, clauses.** A three-symbol `CT⁻_W` predicate defines, through `τ`, a
predicate with the five-symbol clauses `CT⁻_W`. -/
theorem predExpand_wclauses5 : WClauses5 W (predExpand P) :=
  { atom := predExpand_atom cl
    neg := predExpand_neg cl
    and := predExpand_and cl
    or := predExpand_or cl
    exQ := predExpand_exQ hW cl
    allQ := predExpand_allQ hW cl }

end expand

/-- **Direction 2, REG.** -/
theorem predExpand_reg5 {P : V → Prop} (reg : Reg P) : Reg5 (predExpand P) := by
  intro f xs ts ts' hd l1 l2 hc s1 s2
  have s1' : Sent (simul xs ts (expand f)) := by rw [← expand_simul5, sent_expand]; exact s1
  have s2' : Sent (simul xs ts' (expand f)) := by rw [← expand_simul5, sent_expand]; exact s2
  unfold predExpand
  rw [expand_simul5, expand_simul5]
  exact ⟨fun h => ⟨s2, (reg _ xs ts ts' hd l1 l2 hc s1' s2').mp h.2⟩,
    fun h => ⟨s1, (reg _ xs ts ts' hd l1 l2 hc s1' s2').mpr h.2⟩⟩

/-- `h_τ(e) = τ e` when `τ e` is a sentence, `¬(0 = 0)` elsewhere. -/
def hExpandProg : Program :=
  Program.condEq (Program.call Program.sentenceTest (Program.call expandProg Program.arg)) Program.one
    (Program.call expandProg Program.arg) (Program.neg (Program.eqn Program.zero Program.zero))

open Classical in
theorem eval_hExpandProg (e : V) : hExpandProg.eval e = if Sent5 e then expand e else falseSent := by
  simp only [hExpandProg, Program.eval_condEq, Program.eval_call, Program.eval_arg, Program.eval_one,
    interp_neg, interp_eqn, Program.eval_zero]
  change (if Program.sentenceTest.eval (expand e) = 1 then expand e else Code.neg (eqn 0 0)) = _
  by_cases h : Sent5 e
  · rw [if_pos ((Program.sentencePass _).mpr ((sent_expand e).mpr h)), if_pos h]
  · rw [if_neg (fun h' => h ((sent_expand e).mp ((Program.sentencePass _).mp h'))), if_neg h]; rfl

/-- **Direction 2, bounded induction.** -/
theorem predExpand_idelta0 {W P : V → Prop} (cl : WClauses W P) (ind : IDelta0 P) : IDelta0 (predExpand P) := by
  refine idelta0_transfer_graph (provablyFunctional_program hExpandProg) (fun e => ?_) ind
  simp only [graph_eval, exists_eq_left, eval_hExpandProg]
  unfold predExpand
  by_cases h : Sent5 e
  · rw [if_pos h]; exact ⟨fun H => H.2, fun H => ⟨h, H⟩⟩
  · rw [if_neg h]; exact ⟨fun H => (h H.1).elim, fun H => (not_truth_falseSent cl H).elim⟩

/-! ### The two directions together -/

/-- **Direction 1.** For any five-symbol `CT⁻_W` predicate `T` of a class `W` of closed terms,
`predEmbed T` has the three-symbol clauses and typing, inherits REG and bounded induction. -/
theorem embed_model {W T : V → Prop} (hW : ∀ t, W t → ClosedTerm t) (cl : WClauses5 W T) :
    WClauses W (predEmbed T) ∧ Typing (predEmbed T) ∧ (Reg5 T → Reg (predEmbed T)) ∧
      (IDelta0 T → IDelta0 (predEmbed T)) :=
  ⟨predEmbed_wclauses hW cl, predEmbed_typing T, predEmbed_reg, predEmbed_idelta0 cl⟩

/-- **Direction 2.** For any three-symbol `CT⁻_W` predicate `P` of a class `W` of closed terms,
`predExpand P` has the five-symbol clauses and typing, inherits REG and bounded induction. -/
theorem expand_model {W P : V → Prop} (hW : ∀ t, W t → ClosedTerm t) (cl : WClauses W P) :
    WClauses5 W (predExpand P) ∧ Typing5 (predExpand P) ∧ (Reg P → Reg5 (predExpand P)) ∧
      (IDelta0 P → IDelta0 (predExpand P)) :=
  ⟨predExpand_wclauses5 hW cl, predExpand_typing5 P, predExpand_reg5, predExpand_idelta0 cl⟩

end PropSnd.Five
