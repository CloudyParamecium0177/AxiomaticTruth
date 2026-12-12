import PropSnd.Witness.GeneratorJ
import PropSnd.Witness.Normalize
import PropSnd.Witness.Predicate

/-!
# Round 6 (N7): the regular target `P*_B` at the model level

Paper 3, "A regular target": "Replace `J_B` in the construction by the graph giving the
`N`-image of each instance, and use the resulting `V*` to define
`P*_B(e) = Sent(e) ∧ V*_{sk(e)}(N(e))`. … Normalization preserves values of closed terms,
so the atomic clause holds. When the input is `N(Qv θ)`, the new graph returns precisely
the normalized instances of `Qv θ`, by the preceding identity. Hence the same one-node
proof gives both quantifier clauses. Simultaneous substitutions by equal-valued terms now
give literally identical arguments to `V*`, establishing `REG(P*_B)`."

In an arbitrary model `V` of PA, for an arbitrary predicate `T` with the clauses `CT⁻_W` of
a witness class `W` (no REG, no induction, no typing assumed of `T`), and a target class
given by a fixed formula `ω`:

* `jStarDef ω`: `J*_ω(e,n,z) ⟺ ∃v p (e = ∀v p ∧ ω(n) ∧ z = N(p[n/v]))`, a fixed
  parameter-free formula (`eval_jStarDef`); its last conjunct is the graph of the program
  `N ∘ subst`.
* `Pstar T ω e = Sent(e) ∧ V*_{sk e}(N e)` with `V* = VlJ T (jStarDef ω)` (generator with
  instance graph `J*`, `Witness.GeneratorJ`).

**Results.**
* `Pstar_typing`, `Pstar_atom` (values of closed terms are preserved by `N`),
  `Pstar_neg`, `Pstar_and`, `Pstar_allQ` (`N(∀v θ) = ∀v N(θ)`, the new graph returns
  `N((Nθ)[t/v]) = N(θ[t/v])`, and `sk(θ[t/v]) = sk θ`), `Pstar_wclauses`: `P*` satisfies
  `CT⁻_V`, vacuous binders included.
* `Pstar_reg`: full simultaneous REG in the round-4 form `Simul.Reg` (internal lists of any
  internal length); `RegFV` is the paper's wording ("an internally coded list of distinct
  variables contains all free variables of `θ`"), `reg_iff_regFV` shows the two forms are
  the same principle (decision D4, round-5 `sent_simul_iff`), and `Pstar_regFV`.
  Literally: equal-valued closed tuples give the same code `N(θ[s⃗/x⃗]) = N(θ[t⃗/x⃗])`
  (`nf_simul_congr`), the same tree, and the same sentencehood. Distinctness of the
  variables is not used.
* `hStar`, `hStarProg`, `Pstar_iff_hStar`: `P*(e) ↔ T(h*(e))` on the whole domain with
  `h*(e) = F*_{sk e}(num (N e))` on sentences and `¬(0=0)` elsewhere; `Pstar_idelta0`:
  `IΔ₀(T) → IΔ₀(P*)` by the round-5 transfer `idelta0_transfer` (β-table route).
* `transfer_model_reg`: the four facts together.

**No induction involving `T`.** The clauses and REG are verified one node at a time from the
source clauses (through `GeneratorJ`), and by arithmetic identities of codes (`Normalize`);
the only induction with `T` is the hypothesis `IΔ₀(T)` of `Pstar_idelta0`, used through
the β-table transfer.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Hilbert.Tree
open Code

open private sent_eqn' from PropSnd.Witness.OneNode

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### The normalized instance graph -/

/-- `⟪v, ⟪n, p⟫⟫ ↦ N(p[n/v])`. -/
def nfSubProg : Program := Program.call nfProg subProg

/-- `J*_ω(e,n,z)`: `e = ∀v p`, `ω(n)` and `z = N(p[n/v])`. -/
def jStarDef (ω : Semisentence ℒₒᵣ 1) : Semisentence ℒₒᵣ 3 :=
  “e n z. ∃ v p u, !pairDef u v p ∧ e = u * 4 + 3 ∧ !ω n ∧ !(ternaryApp nfSubProg) z v n p”

@[simp] theorem eval_jStarDef (ω : Semisentence ℒₒᵣ 1) (e n z : V) :
    Semiformula.Evalbm V ![e, n, z] (jStarDef ω) ↔
      ∃ v p, e = Code.allQ v p ∧ Wof ω n ∧ z = nf (replace v n p) := by
  simp [jStarDef, Code.allQ, nfSubProg, subProg, nf, Wof]
  constructor
  · rintro ⟨v, p, h1, h2, h3⟩
    exact ⟨v, p, h1, by simpa [Matrix.constant_eq_singleton] using h2, by rw [h3]⟩
  · rintro ⟨v, p, h1, h2, h3⟩
    exact ⟨v, p, h1, by simpa [Matrix.constant_eq_singleton] using h2, by rw [h3]⟩

/-! ### The regular target -/

/-- `P*_B(e) = Sent(e) ∧ V*_{sk(e)}(N(e))`. -/
def Pstar (T : V → Prop) (ω : Semisentence ℒₒᵣ 1) (e : V) : Prop :=
  Sent e ∧ VlJ T (jStarDef ω) (sk e) (nf e)

private theorem pstar_def (T : V → Prop) (ω : Semisentence ℒₒᵣ 1) (e : V) :
    Pstar T ω e ↔ Sent e ∧ VlJ T (jStarDef ω) (sk e) (nf e) := Iff.rfl

theorem Pstar_typing (T : V → Prop) (ω : Semisentence ℒₒᵣ 1) : Typing (Pstar T ω) := fun _ h => h.1

section verification
variable {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T) (ω : Semisentence ℒₒᵣ 1)
include wc cl

/-- The atomic clause: `N` preserves values of closed terms. -/
theorem Pstar_atom (l r : V) (hl : Code.ClosedTerm l) (hr : Code.ClosedTerm r) :
    Pstar T ω (eqn l r) ↔ value l = value r := by
  rw [pstar_def, sk_eqn, nf_eqn, vl_leafJ wc cl]
  constructor
  · rintro ⟨_, l', r', e, -, -, hv⟩
    obtain ⟨rfl, rfl⟩ := eqn_inj e
    rwa [value_nt, value_nt] at hv
  · intro hv
    exact ⟨sent_eqn' hl hr, nt l, nt r, rfl, (closed_nt_iff l).mpr hl, (closed_nt_iff r).mpr hr,
      by rw [value_nt, value_nt]; exact hv⟩

theorem Pstar_neg (f : V) (hf : Sent f) : Pstar T ω (Code.neg f) ↔ ¬ Pstar T ω f := by
  rw [pstar_def, pstar_def, sk_neg, nf_neg, vl_tNegJ wc cl]
  constructor
  · rintro ⟨_, h⟩ ⟨_, h'⟩; exact h ⟨nf f, rfl, h'⟩
  · intro h
    refine ⟨sentNeg f hf, ?_⟩
    rintro ⟨z, e, hz⟩
    rw [← neg_inj e] at hz
    exact h ⟨hf, hz⟩

theorem Pstar_and (f g : V) (hf : Sent f) (hg : Sent g) :
    Pstar T ω (Code.and f g) ↔ Pstar T ω f ∧ Pstar T ω g := by
  rw [pstar_def, pstar_def, pstar_def, sk_and, nf_and, vl_tAndJ wc cl]
  constructor
  · rintro ⟨_, ⟨z, ⟨q, e⟩, hz⟩, ⟨z', ⟨p, e'⟩, hz'⟩⟩
    rw [← (and_inj e).1] at hz
    rw [← (and_inj e').2] at hz'
    exact ⟨⟨hf, hz⟩, ⟨hg, hz'⟩⟩
  · rintro ⟨⟨_, h⟩, ⟨_, h'⟩⟩
    exact ⟨sentAnd f g hf hg, ⟨nf f, ⟨nf g, rfl⟩, h⟩, ⟨nf g, ⟨nf f, rfl⟩, h'⟩⟩

/-- The `∀` clause for the target class: `P*(∀v θ) ↔ ∀t ∈ V P*(θ[t/v])`, for every sentence
`∀v θ`, vacuous binders included. At the node `N(∀v θ) = ∀v N(θ)` the graph `J*` returns
`N(N(θ)[t/v]) = N(θ[t/v])`. Only closedness of the target class is used. -/
theorem Pstar_allQ (hV : ∀ n : V, Wof ω n → Code.ClosedTerm n) (v f : V) (h : Sent (Code.allQ v f)) :
    Pstar T ω (Code.allQ v f) ↔ ∀ t, Wof ω t → Pstar T ω (replace v t f) := by
  rw [pstar_def, sk_allQ, nf_allQ, vl_tAllJ wc cl]
  simp only [eval_jStarDef]
  constructor
  · rintro ⟨_, H⟩ t ht
    refine ⟨Subst.sentInstanceTerm h (hV t ht), ?_⟩
    rw [sk_replace, ← nf_replace_nf]
    exact H t _ ⟨v, nf f, rfl, ht, rfl⟩
  · intro H
    refine ⟨h, ?_⟩
    rintro n z ⟨v', p', e, hn, rfl⟩
    obtain ⟨rfl, rfl⟩ := allQ_inj e
    have := (H n hn).2
    rwa [sk_replace, ← nf_replace_nf] at this

/-- **`P*_B` satisfies `CT⁻_V`** (the clauses; typing is `Pstar_typing`). -/
theorem Pstar_wclauses (hV : ∀ n : V, Wof ω n → Code.ClosedTerm n) : WClauses (Wof ω) (Pstar T ω) :=
  { atom := Pstar_atom wc cl ω
    neg := Pstar_neg wc cl ω
    and := Pstar_and wc cl ω
    allQ := Pstar_allQ wc cl ω hV }

end verification

/-! ### Regularity -/

/-- `REG(P)` in the wording of paper 3: if an internally coded list of distinct variables
contains all free variables of `θ`, and two equally long tuples of closed terms have
pairwise equal values, then simultaneous substitution of either tuple for that list gives
the same `P`-value. -/
def RegFV (P : V → Prop) : Prop :=
  ∀ f xs ts ts' : V, DistinctUpTo (len xs) xs → len ts = len xs → len ts' = len xs →
    (∀ v, FreeIn v f → ∃ i < len xs, nth xs i = v) →
    (∀ i < len xs, Code.ClosedTerm (nth ts i) ∧ Code.ClosedTerm (nth ts' i) ∧
      value (nth ts i) = value (nth ts' i)) →
    (P (simul xs ts f) ↔ P (simul xs ts' f))

/-- The round-4 form `Simul.Reg` (sentencehood of both results as hypotheses) and the paper's
form (the list covers the free variables) are the same principle (decision D4). -/
theorem reg_iff_regFV (P : V → Prop) : Reg P ↔ RegFV P := by
  constructor
  · intro h f xs ts ts' hd l1 l2 hfv hc
    have c1 : ClosedUpTo (len xs) ts := fun i hi => (hc i hi).1
    have c2 : ClosedUpTo (len xs) ts' := fun i hi => (hc i hi).2.1
    exact h f xs ts ts' hd l1 l2 hc ((sent_simul_iff c1 f).mpr hfv) ((sent_simul_iff c2 f).mpr hfv)
  · intro h f xs ts ts' hd l1 l2 hc s1 _
    have c1 : ClosedUpTo (len xs) ts := fun i hi => (hc i hi).1
    exact h f xs ts ts' hd l1 l2 ((sent_simul_iff c1 f).mp s1) hc

/-- Equal-valued closed tuples give literally the same argument of `V*`, the same tree and
the same sentencehood; hence the same `P*`-value. No hypothesis on `T`. -/
theorem Pstar_simul_congr (T : V → Prop) (ω : Semisentence ℒₒᵣ 1) {xs ts ts' : V}
    (hc : ∀ i < len xs, Code.ClosedTerm (nth ts i) ∧ Code.ClosedTerm (nth ts' i) ∧
      value (nth ts i) = value (nth ts' i)) (f : V) :
    Pstar T ω (simul xs ts f) ↔ Pstar T ω (simul xs ts' f) := by
  have c1 : ClosedUpTo (len xs) ts := fun i hi => (hc i hi).1
  have c2 : ClosedUpTo (len xs) ts' := fun i hi => (hc i hi).2.1
  rw [pstar_def, pstar_def, sk_simul, sk_simul, nf_simul_congr_list hc f, sent_simul_iff c1,
    sent_simul_iff c2]

/-- **`REG(P*_B)`**, full simultaneous form (round-4 `Simul.Reg`). -/
theorem Pstar_reg (T : V → Prop) (ω : Semisentence ℒₒᵣ 1) : Reg (Pstar T ω) :=
  fun f _ _ _ _ _ _ hc _ _ => Pstar_simul_congr T ω hc f

/-- **`REG(P*_B)`** in the paper's wording. -/
theorem Pstar_regFV (T : V → Prop) (ω : Semisentence ℒₒᵣ 1) : RegFV (Pstar T ω) :=
  (reg_iff_regFV _).mp (Pstar_reg T ω)

/-! ### Bounded induction -/

open Classical in
/-- `h*(e)`: the code of `F*_{sk e}(num (N e))` on sentence codes, `¬(0=0)` elsewhere. -/
noncomputable def hStar (ω : Semisentence ℒₒᵣ 1) (e : V) : V :=
  if Sent e then replace 0 (num (nf e)) (genJ (jStarDef ω) (sk e)) else falseSent

/-- `h*` as a program (wrapped: its body contains the quoted graph formulas). -/
irreducible_def hStarProg (ω : Semisentence ℒₒᵣ 1) : Program :=
  Program.condEq (Program.call Program.sentenceTest Program.arg) Program.one
    (Program.replace Program.zero (Program.num (Program.call nfProg Program.arg))
      (Program.call (genProgJ (jStarDef ω)) (Program.call skProg Program.arg)))
    (Program.neg (Program.eqn Program.zero Program.zero))

theorem eval_hStarProg (ω : Semisentence ℒₒᵣ 1) (e : V) : (hStarProg ω).eval e = hStar ω e := by
  rw [hStarProg_def]
  simp only [Program.eval_condEq, Program.eval_call, Program.eval_arg, Program.eval_one,
    interp_replace, interp_num, Program.eval_zero, interp_neg, interp_eqn]
  change (if Program.sentenceTest.eval e = 1 then replace 0 (num (nf e)) (genJ (jStarDef ω) (sk e))
    else Code.neg (eqn 0 0)) = _
  unfold hStar falseSent
  by_cases h : Sent e
  · rw [if_pos ((Program.sentencePass e).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((Program.sentencePass e).mp h')), if_neg h]

instance hStarDef (ω : Semisentence ℒₒᵣ 1) : Language.DefinableFunction₁ ℒₒᵣ (hStar (V := V) ω) := by
  have e : hStar (V := V) ω = (hStarProg ω).eval := funext fun x => (eval_hStarProg ω x).symm
  rw [e]; exact progDef _

section
variable {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T) (ω : Semisentence ℒₒᵣ 1)
include cl

/-- `P*(e) ↔ T(h*(e))` on the whole domain. -/
theorem Pstar_iff_hStar (e : V) : Pstar T ω e ↔ T (hStar ω e) := by
  unfold Pstar VlJ hStar
  by_cases h : Sent e
  · rw [if_pos h]; exact ⟨fun H => H.2, fun H => ⟨h, H⟩⟩
  · rw [if_neg h]; exact ⟨fun H => (h H.1).elim, fun H => (not_truth_falseSent cl H).elim⟩

/-- **Bounded induction transfers to the regular target.** -/
theorem Pstar_idelta0 (ind : IDelta0 T) : IDelta0 (Pstar T ω) :=
  idelta0_transfer (hStar ω) (Pstar_iff_hStar cl ω) ind

include wc in
/-- **Model-level transfer, regular target.** For any predicate `T` with the clauses `CT⁻_W` of
a witness class `W` and any fixed formula `ω` defining a class of closed terms,
`P*_B(e) = Sent(e) ∧ V*_{sk e}(N e)` satisfies the clauses `CT⁻_V` for `V = Wof ω`, typing,
full simultaneous REG, and `IΔ₀(T) → IΔ₀(P*_B)`. -/
theorem transfer_model_reg (hV : ∀ n : V, Wof ω n → Code.ClosedTerm n) :
    WClauses (Wof ω) (Pstar T ω) ∧ Typing (Pstar T ω) ∧ Reg (Pstar T ω) ∧
      (IDelta0 T → IDelta0 (Pstar T ω)) :=
  ⟨Pstar_wclauses wc cl ω hV, Pstar_typing T ω, Pstar_reg T ω, Pstar_idelta0 cl ω⟩

end

end PropSnd.Witness
