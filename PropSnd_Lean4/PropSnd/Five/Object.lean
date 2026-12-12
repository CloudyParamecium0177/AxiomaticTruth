import PropSnd.Five.Clauses
import PropSnd.Witness.RegularInterp
import PropSnd.Witness.SatInterp

/-!
# Round 7 (R7-e): five-symbol `CT⁻_W` at the object level; Theorem 1 and Corollary 3

The theories of paper 3 in its own presentation `=, ¬, ∧, ∨, ∀, ∃` (five-symbol codes of
`Five.Code`), over PA, in the project's language `L` (`ℒₒᵣ` and one unary symbol `T`).

* `w5ClauseSentence ω`: the six clauses, `∨` and `∃` included, with `Sent₅` guards; vacuous
  quantification included; the quantifier clauses range over the witness class defined by
  the fixed formula `ω`. `typing5`: `T(e) → Sent₅(e)`. `reg5Sentence`: full simultaneous REG
  on five-symbol codes (internal lists of any internal length).
* `CTminusW5 ω = PAL + clauses + typing5`, `CT0W5 ω = CTminusW5 ω + IΔ₀(T)` (the round-2
  scheme `inductionRaw`; the induction scheme is about object formulas and does not depend
  on the coding), `CTminusW5R`, `CT0W5R` with REG; `models_*`: their models over a model of
  PA are the predicates with `WClauses5`, `Typing5`, `IDelta0`, `Reg5`.

**Presentation interchange (object level).** `EmbT(f) ≡ Sent(f) ∧ ∃y (y = ι f ∧ T(y))` and
`ExpT(e) ≡ Sent₅(e) ∧ ∃y (y = τ e ∧ T(y))` are parameter-free `L`-formulas.
* `embed_interp`: every theorem of `CT⁻_W` (resp. `+ IΔ₀`, `+ REG`, both) becomes, with `T`
  replaced by `EmbT`, a theorem of the five-symbol theory of the same kind.
* `expand_interp`: every theorem of five-symbol `CT⁻_W` (and the same variants) becomes,
  with `T` replaced by `ExpT`, a theorem of the three-symbol theory.
These are two interpretations that fix arithmetic (`substT_lift`); no claim is made that
the composite is the identity on truth predicates (it is not, in general: `τ` is not
injective). Consequence: the two presentations have the same arithmetic theorems
(`CT0W5r_iff_CT0Wr`).

**Paper 3, Theorem 1 (five-symbol).** `P5B ω = (ExpT[P_B/T])[EmbT/T]` and
`P5Bstar ω = (ExpT[P*_B/T])[EmbT/T]`, parameter-free `L`-formulas. In a model of five-symbol
`CT⁻_A` they define `predExpand (Tnew (predEmbed T) B)` and `predExpand (Pstar (predEmbed T) B)`
(`predOf_P5B`, `predOf_P5Bstar`). `theorem1_five`: for `A, B ∈ {num, term}`, every theorem of
five-symbol `CT⁻_B` (resp. `CT⁻_B + REG`) gives, through `P5B` (resp. `P5Bstar`), a theorem
of five-symbol `CT⁻_A`, which has no REG; every theorem of `CT_{0,B}` (resp. `+ REG`) gives a
theorem of `CT_{0,A}`, in particular every instance of `IΔ₀` for the defined predicates.

**Corollary 3, first sentence (five-symbol).** `corollary_five`: for `A, B ∈ {num, term}`
and `rA, rB ∈ {false, true}`, five-symbol `CT_{0,A}[+REG if rA]` and `CT_{0,B}[+REG if rB]`
prove the same arithmetic sentences.

**Proof route.** Completeness over `PAL` (`proveInPA`) and the translation lemma
`models_substT`; in a model, the model-level results of R7-c (`embed_model`,
`expand_model`) composed with round 5's `transfer_model` and round 6's
`transfer_model_reg`. No connective equivalence is used to assign truth values to internal
codes; each clause is verified from the clauses of the given predicate (R7-c).
-/

namespace PropSnd.Five
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Hilbert.Simul PropSnd.Witness
open Code

open private models_single from PropSnd.Witness.Interpretation

/-! ### Arithmetic formulas for the five-symbol codes -/

/-- `⟪x, ⟪r, f⟫⟫ ↦ f[r/x]` on five-symbol codes. -/
def sub5Prog : Program := replace5P (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))

/-- `Sent₅(f)`: no substitution changes `f`. -/
def sent5F : Semisentence ℒₒᵣ 1 := “f. ∀ x r, !(ternaryApp sub5Prog) f x r f”
/-- `f = (t = u)₅`. -/
def eqn5G : Semisentence ℒₒᵣ 3 := binaryApp (eqn5P (.fst .arg) (.snd .arg))
/-- `f = ¬₅ p`. -/
def neg5G : Semisentence ℒₒᵣ 2 := unaryApp (neg5P .arg)
/-- `f = p ∧₅ q`. -/
def and5G : Semisentence ℒₒᵣ 3 := binaryApp (and5P (.fst .arg) (.snd .arg))
/-- `f = p ∨₅ q`. -/
def or5G : Semisentence ℒₒᵣ 3 := binaryApp (or5P (.fst .arg) (.snd .arg))
/-- `f = ∀₅v p`. -/
def allQ5G : Semisentence ℒₒᵣ 3 := binaryApp (allQ5P (.fst .arg) (.snd .arg))
/-- `f = ∃₅v p`. -/
def exQ5G : Semisentence ℒₒᵣ 3 := binaryApp (exQ5P (.fst .arg) (.snd .arg))
/-- `g = f[ts/xs]`, five-symbol simultaneous substitution. -/
def simul5Graph : Semisentence ℒₒᵣ 4 :=
  “g xs ts f. ∃ n, !lenDef n xs ∧ ∃ w, !pairDef w ts f ∧ !(ternaryApp simul5Prog) g n xs w”

section evals
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem eval_sent5F (v : Fin 1 → V) : Semiformula.Evalbm V v sent5F ↔ Sent5 (v 0) := by
  simp [sent5F, Sent5, sub5Prog, eq_comm]

@[simp] theorem eval_valueF' (v : Fin 2 → V) : Semiformula.Evalbm V v valueF ↔ v 0 = value (v 1) := by
  rw [Matrix.fun_eq_vec_two (v := v), eval_valueF]; simp

@[simp] theorem eval_eqn5G (v : Fin 3 → V) : Semiformula.Evalbm V v eqn5G ↔ v 0 = eqn5 (v 1) (v 2) := by
  simp [eqn5G]
@[simp] theorem eval_neg5G (v : Fin 2 → V) : Semiformula.Evalbm V v neg5G ↔ v 0 = neg5 (v 1) := by
  simp [neg5G]
@[simp] theorem eval_and5G (v : Fin 3 → V) : Semiformula.Evalbm V v and5G ↔ v 0 = and5 (v 1) (v 2) := by
  simp [and5G]
@[simp] theorem eval_or5G (v : Fin 3 → V) : Semiformula.Evalbm V v or5G ↔ v 0 = or5 (v 1) (v 2) := by
  simp [or5G]
@[simp] theorem eval_allQ5G (v : Fin 3 → V) : Semiformula.Evalbm V v allQ5G ↔ v 0 = allQ5 (v 1) (v 2) := by
  simp [allQ5G]
@[simp] theorem eval_exQ5G (v : Fin 3 → V) : Semiformula.Evalbm V v exQ5G ↔ v 0 = exQ5 (v 1) (v 2) := by
  simp [exQ5G]
@[simp] theorem eval_simul5Graph (v : Fin 4 → V) :
    Semiformula.Evalbm V v simul5Graph ↔ v 0 = simul5 (v 1) (v 2) (v 3) := by
  simp [simul5Graph, simul5, simulUpTo5]

end evals

/-! ### The five-symbol theories -/

def atom5Clause : Sentence L :=
  “∀ t u f x y, !(lift closedTermF) t → !(lift closedTermF) u → !(lift eqn5G) f t u →
    !(lift valueF) x t → !(lift valueF) y u → (!tr f ↔ x = y)”
def neg5Clause : Sentence L :=
  “∀ p f, !(lift sent5F) p → !(lift neg5G) f p → (!tr f ↔ ¬!tr p)”
def and5Clause : Sentence L :=
  “∀ p q f, !(lift sent5F) p → !(lift sent5F) q → !(lift and5G) f p q → (!tr f ↔ (!tr p ∧ !tr q))”
def or5Clause : Sentence L :=
  “∀ p q f, !(lift sent5F) p → !(lift sent5F) q → !(lift or5G) f p q → (!tr f ↔ (!tr p ∨ !tr q))”
/-- `Sent₅(∀v θ) → (T(∀v θ) ↔ ∀t (ω(t) → T(θ[t/v])))`, vacuous `v` included. -/
def all5Clause (ω : Semisentence ℒₒᵣ 1) : Sentence L :=
  “∀ v p f, !(lift allQ5G) f v p → !(lift sent5F) f →
    (!tr f ↔ ∀ t g, !(lift ω) t → !(lift (ternaryApp sub5Prog)) g v t p → !tr g)”
/-- `Sent₅(∃v θ) → (T(∃v θ) ↔ ∃t (ω(t) ∧ T(θ[t/v])))`, vacuous `v` included. -/
def ex5Clause (ω : Semisentence ℒₒᵣ 1) : Sentence L :=
  “∀ v p f, !(lift exQ5G) f v p → !(lift sent5F) f →
    (!tr f ↔ ∃ t g, !(lift ω) t ∧ !(lift (ternaryApp sub5Prog)) g v t p ∧ !tr g)”

/-- The clauses of five-symbol `CT⁻_W` without typing. -/
def w5ClauseSentence (ω : Semisentence ℒₒᵣ 1) : Sentence L :=
  atom5Clause ⋏ (neg5Clause ⋏ (and5Clause ⋏ (or5Clause ⋏ (all5Clause ω ⋏ ex5Clause ω))))

/-- `T(e) → Sent₅(e)`. -/
def typing5 : Sentence L := “∀ e, !tr e → !(lift sent5F) e”

/-- Full simultaneous REG on five-symbol codes. -/
def reg5Sentence : Sentence L :=
  “∀ f xs ts ts' g g', !(lift distinctDef) xs → !(lift sameLenDef) ts xs →
    !(lift sameLenDef) ts' xs → !(lift closedListDef) ts → !(lift closedListDef) ts' →
    !(lift valPairDef) ts ts' → !(lift simul5Graph) g xs ts f → !(lift simul5Graph) g' xs ts' f →
    !(lift sent5F) g → !(lift sent5F) g' → (!tr g ↔ !tr g')”

/-- Five-symbol `CT⁻_W`. -/
def CTminusW5 (ω : Semisentence ℒₒᵣ 1) : Theory L := PAL + {w5ClauseSentence ω} + {typing5}
/-- Five-symbol `CT_{0,W}`. -/
def CT0W5 (ω : Semisentence ℒₒᵣ 1) : Theory L := CTminusW5 ω + inductionRaw
/-- Five-symbol `CT⁻_W + REG`. -/
def CTminusW5R (ω : Semisentence ℒₒᵣ 1) : Theory L := CTminusW5 ω + {reg5Sentence}
/-- Five-symbol `CT_{0,W} + REG`. -/
def CT0W5R (ω : Semisentence ℒₒᵣ 1) : Theory L := CT0W5 ω + {reg5Sentence}
/-- Five-symbol `CT_{0,W}`, with REG added when `r = true`. -/
def CT0W5r (ω : Semisentence ℒₒᵣ 1) (r : Bool) : Theory L := if r then CT0W5R ω else CT0W5 ω

theorem PAL_sub_CTminusW5 (ω : Semisentence ℒₒᵣ 1) : PAL ⊆ CTminusW5 ω :=
  Set.subset_union_left.trans Set.subset_union_left
theorem PAL_sub_CT0W5 (ω : Semisentence ℒₒᵣ 1) : PAL ⊆ CT0W5 ω :=
  (PAL_sub_CTminusW5 ω).trans Set.subset_union_left
theorem PAL_sub_CTminusW5R (ω : Semisentence ℒₒᵣ 1) : PAL ⊆ CTminusW5R ω :=
  (PAL_sub_CTminusW5 ω).trans Set.subset_union_left
theorem PAL_sub_CT0W5R (ω : Semisentence ℒₒᵣ 1) : PAL ⊆ CT0W5R ω :=
  (PAL_sub_CT0W5 ω).trans Set.subset_union_left

/-! ### Their models -/

section models
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

theorem models_w5ClauseSentence (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧ w5ClauseSentence ω ↔ WClauses5 (Wof ω) T := by
  letI expV := expanded T
  change (V ⊧ₘ atom5Clause ∧ V ⊧ₘ neg5Clause ∧ V ⊧ₘ and5Clause ∧ V ⊧ₘ or5Clause ∧
    V ⊧ₘ all5Clause ω ∧ V ⊧ₘ ex5Clause ω) ↔ _
  simp [models_iff, expV, atom5Clause, neg5Clause, and5Clause, or5Clause, all5Clause, ex5Clause, sub5Prog,
    Matrix.const_fin1_eq]
  constructor
  · rintro ⟨a, n, c, d, q, e⟩
    exact ⟨fun l r hl hr => a l r _ _ _ hl hr rfl rfl rfl, n, fun f g hf hg => c f g _ hf hg rfl,
      fun f g hf hg => d f g _ hf hg rfl, e, q⟩
  · intro cl
    refine ⟨fun l r f x y hl hr hf hx hy => ?_, cl.neg, fun f g h hf hg e => ?_, fun f g h hf hg e => ?_,
      cl.allQ, cl.exQ⟩
    · subst hf hx hy; exact cl.atom l r hl hr
    · subst e; exact cl.and f g hf hg
    · subst e; exact cl.or f g hf hg

theorem models_typing5 : (expanded T).toStruc ⊧ typing5 ↔ Typing5 T := by
  letI expV := expanded T
  change V ⊧ₘ _ ↔ _
  simp [models_iff, typing5, Typing5]

theorem models_reg5Sentence : (expanded T).toStruc ⊧ reg5Sentence ↔ Reg5 T := by
  letI expV := expanded T
  change V ⊧ₘ reg5Sentence ↔ _
  simp [models_iff, expV, reg5Sentence, Reg5]
  constructor
  · intro h f xs ts ts' hd l1 l2 hc s1 s2
    exact h f xs ts ts' _ _ hd l1 l2 (fun i hi => (hc i (l1 ▸ hi)).1)
      (fun i hi => (hc i (l2 ▸ hi)).2.1) (fun i hi => (hc i (l1 ▸ hi)).2.2) rfl rfl s1 s2
  · intro h f xs ts ts' g g' hd l1 l2 c1 c2 hv e1 e2 s1 s2
    subst e1 e2
    exact h f xs ts ts' hd l1 l2
      (fun i hi => ⟨c1 i (l1 ▸ hi), c2 i (l2 ▸ hi), hv i (l1 ▸ hi)⟩) s1 s2

theorem models_CTminusW5 (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧* CTminusW5 ω ↔ WClauses5 (Wof ω) T ∧ Typing5 T := by
  letI expV := expanded T
  change V ⊧ₘ* CTminusW5 ω ↔ _
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ModelsTheory.add_iff.mp h
    obtain ⟨_, h3⟩ := ModelsTheory.add_iff.mp h1
    exact ⟨(models_w5ClauseSentence ω).mp (modelsTheory_iff.mp h3 (Set.mem_singleton _)),
      models_typing5.mp (modelsTheory_iff.mp h2 (Set.mem_singleton _))⟩
  · rintro ⟨cl, typ⟩
    refine ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr ⟨models_PAL_expanded T, ?_⟩, ?_⟩
    · exact models_single (M := V) ((models_w5ClauseSentence ω).mpr cl)
    · exact models_single (M := V) (models_typing5.mpr typ)

theorem models_CT0W5 (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧* CT0W5 ω ↔ (WClauses5 (Wof ω) T ∧ Typing5 T) ∧ IDelta0 T := by
  rw [← models_CTminusW5, ← models_inductionRaw_iff]
  letI expV := expanded T
  exact ModelsTheory.add_iff

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem models_add_single {Th : Theory L} {σ : Sentence L} :
    (expanded T).toStruc ⊧* (Th + {σ}) ↔ (expanded T).toStruc ⊧* Th ∧ (expanded T).toStruc ⊧ σ := by
  letI expV := expanded T
  change V ⊧ₘ* (Th + {σ}) ↔ V ⊧ₘ* Th ∧ V ⊧ₘ σ
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ModelsTheory.add_iff.mp h
    exact ⟨h1, modelsTheory_iff.mp h2 (Set.mem_singleton _)⟩
  · rintro ⟨h1, h2⟩
    exact ModelsTheory.add_iff.mpr ⟨h1, models_single (M := V) h2⟩

theorem models_CTminusW5R (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧* CTminusW5R ω ↔ (WClauses5 (Wof ω) T ∧ Typing5 T) ∧ Reg5 T := by
  rw [← models_CTminusW5, ← models_reg5Sentence]; exact models_add_single

theorem models_CT0W5R (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧* CT0W5R ω ↔ ((WClauses5 (Wof ω) T ∧ Typing5 T) ∧ IDelta0 T) ∧ Reg5 T := by
  rw [← models_CT0W5, ← models_reg5Sentence]; exact models_add_single

end models

/-! ### Interpretations from model transfers -/

/-- `predOf X (Q[P/T]) = predOf (predOf X P) Q`. -/
theorem predOf_substT {V : Type*} [ORingStructure V] (X : V → Prop) (P Q : Semisentence L 1) (x : V) :
    predOf X (substT P Q) x ↔ predOf (predOf X P) Q x :=
  eval_substT X P Q ![x]

/-- If the predicate defined by `P` in every model of `Th` gives a model of `Th'`, then
`Th' ⊢ φ` implies `Th ⊢ φ[P/T]`. -/
theorem interp_of_models {Th Th' : Theory L} (sub : PAL ⊆ Th) (P : Semisentence L 1)
    (h : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      (expanded T).toStruc ⊧* Th → (expanded (predOf T P)).toStruc ⊧* Th')
    (φ : Sentence L) (hφ : Th' ⊢ φ) : Th ⊢ substT P φ := by
  apply proveInPA sub
  intro W _ _ T hm
  rw [models_substT]
  letI := expanded (predOf T P)
  exact models_of_provable (M := W) (h W T hm) hφ

/-! ### Presentation interchange -/

/-- `EmbT(f) ≡ Sent(f) ∧ ∃y (y = ι f ∧ T(y))`. Parameter-free. -/
def EmbT : Semisentence L 1 := “f. !(lift sentenceDef) f ∧ ∃ y, !(lift embedProg.graph.val) y f ∧ !tr y”
/-- `ExpT(e) ≡ Sent₅(e) ∧ ∃y (y = τ e ∧ T(y))`. Parameter-free. -/
def ExpT : Semisentence L 1 := “e. !(lift sent5F) e ∧ ∃ y, !(lift expandProg.graph.val) y e ∧ !tr y”

section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem predOf_EmbT (X : V → Prop) : predOf X EmbT = predEmbed X := by
  funext f
  simp [predOf, EmbT, predEmbed, (Program.impl (V := V) embedProg).spec.iff]
  intro _
  exact Iff.rfl

theorem predOf_ExpT (X : V → Prop) : predOf X ExpT = predExpand X := by
  funext e
  simp [predOf, ExpT, predExpand, (Program.impl (V := V) expandProg).spec.iff]
  intro _
  exact Iff.rfl

end

section interchange
variable {ω : Semisentence ℒₒᵣ 1} (hω : 𝗣𝗔 ⊢ closedAx ω)
include hω

/-- **Three-symbol to five-symbol.** Every theorem of `CT⁻_W` (`¬, ∧, ∀`), with `T` replaced
by `EmbT`, is a theorem of five-symbol `CT⁻_W`. -/
theorem embed_interp (φ : Sentence L) (h : CTminusW ω ⊢ φ) : CTminusW5 ω ⊢ substT EmbT φ :=
  interp_of_models (PAL_sub_CTminusW5 ω) EmbT (fun W _ _ T hm => by
    obtain ⟨cl, -⟩ := (models_CTminusW5 ω).mp hm
    rw [predOf_EmbT, models_CTminusW]
    exact ⟨predEmbed_wclauses (closed_of_ax hω) cl, predEmbed_typing T⟩) φ h

/-- The same with `IΔ₀(T)` on both sides. -/
theorem embed_interp0 (φ : Sentence L) (h : CT0W ω ⊢ φ) : CT0W5 ω ⊢ substT EmbT φ :=
  interp_of_models (PAL_sub_CT0W5 ω) EmbT (fun W _ _ T hm => by
    obtain ⟨⟨cl, -⟩, ind⟩ := (models_CT0W5 ω).mp hm
    obtain ⟨cl', typ', -, hind⟩ := embed_model (closed_of_ax hω) cl
    rw [predOf_EmbT, models_CT0W]; exact ⟨⟨cl', typ'⟩, hind ind⟩) φ h

/-- The same with REG on both sides. -/
theorem embed_interpR (φ : Sentence L) (h : CTminusWR ω ⊢ φ) : CTminusW5R ω ⊢ substT EmbT φ :=
  interp_of_models (PAL_sub_CTminusW5R ω) EmbT (fun W _ _ T hm => by
    obtain ⟨⟨cl, -⟩, reg⟩ := (models_CTminusW5R ω).mp hm
    rw [predOf_EmbT, models_CTminusWR]
    exact ⟨⟨predEmbed_wclauses (closed_of_ax hω) cl, predEmbed_typing T⟩, predEmbed_reg reg⟩) φ h

/-- The same with `IΔ₀(T)` and REG on both sides. -/
theorem embed_interp0R (φ : Sentence L) (h : CT0WR ω ⊢ φ) : CT0W5R ω ⊢ substT EmbT φ :=
  interp_of_models (PAL_sub_CT0W5R ω) EmbT (fun W _ _ T hm => by
    obtain ⟨⟨⟨cl, -⟩, ind⟩, reg⟩ := (models_CT0W5R ω).mp hm
    obtain ⟨cl', typ', hreg, hind⟩ := embed_model (closed_of_ax hω) cl
    rw [predOf_EmbT, models_CT0WR]; exact ⟨⟨⟨cl', typ'⟩, hind ind⟩, hreg reg⟩) φ h

/-- **Five-symbol to three-symbol.** Every theorem of five-symbol `CT⁻_W`, with `T` replaced
by `ExpT`, is a theorem of `CT⁻_W` (`¬, ∧, ∀`). -/
theorem expand_interp (φ : Sentence L) (h : CTminusW5 ω ⊢ φ) : CTminusW ω ⊢ substT ExpT φ :=
  interp_of_models (PAL_sub_CTminusW ω) ExpT (fun W _ _ T hm => by
    obtain ⟨cl, -⟩ := (models_CTminusW ω).mp hm
    rw [predOf_ExpT, models_CTminusW5]
    exact ⟨predExpand_wclauses5 (closed_of_ax hω) cl, predExpand_typing5 T⟩) φ h

theorem expand_interp0 (φ : Sentence L) (h : CT0W5 ω ⊢ φ) : CT0W ω ⊢ substT ExpT φ :=
  interp_of_models (PAL_sub_CT0W ω) ExpT (fun W _ _ T hm => by
    obtain ⟨⟨cl, -⟩, ind⟩ := (models_CT0W ω).mp hm
    obtain ⟨cl', typ', -, hind⟩ := expand_model (closed_of_ax hω) cl
    rw [predOf_ExpT, models_CT0W5]; exact ⟨⟨cl', typ'⟩, hind ind⟩) φ h

theorem expand_interpR (φ : Sentence L) (h : CTminusW5R ω ⊢ φ) : CTminusWR ω ⊢ substT ExpT φ :=
  interp_of_models (PAL_sub_CTminusWR ω) ExpT (fun W _ _ T hm => by
    obtain ⟨⟨cl, -⟩, reg⟩ := (models_CTminusWR ω).mp hm
    rw [predOf_ExpT, models_CTminusW5R]
    exact ⟨⟨predExpand_wclauses5 (closed_of_ax hω) cl, predExpand_typing5 T⟩, predExpand_reg5 reg⟩) φ h

theorem expand_interp0R (φ : Sentence L) (h : CT0W5R ω ⊢ φ) : CT0WR ω ⊢ substT ExpT φ :=
  interp_of_models (PAL_sub_CT0WR ω) ExpT (fun W _ _ T hm => by
    obtain ⟨⟨⟨cl, -⟩, ind⟩, reg⟩ := (models_CT0WR ω).mp hm
    obtain ⟨cl', typ', hreg, hind⟩ := expand_model (closed_of_ax hω) cl
    rw [predOf_ExpT, models_CT0W5R]; exact ⟨⟨⟨cl', typ'⟩, hind ind⟩, hreg reg⟩) φ h

/-- The two presentations prove the same arithmetic sentences, with or without REG. -/
theorem CT0W5r_iff_CT0Wr (r : Bool) (σ : Sentence ℒₒᵣ) : CT0W5r ω r ⊢ lift σ ↔ CT0Wr ω r ⊢ lift σ := by
  cases r
  · constructor
    · intro h; have := expand_interp0 hω _ h; rwa [substT_lift] at this
    · intro h; have := embed_interp0 hω _ h; rwa [substT_lift] at this
  · constructor
    · intro h; have := expand_interp0R hω _ h; rwa [substT_lift] at this
    · intro h; have := embed_interp0R hω _ h; rwa [substT_lift] at this

end interchange

/-! ### Paper 3, Theorem 1 (five-symbol) -/

/-- `P5B ω ≡ (ExpT[P_B/T])[EmbT/T]`: `Sent₅(e) ∧ P_B(τ e)` with `P_B` read on the
three-symbol predicate `EmbT`. Parameter-free. -/
def P5B (ω : Semisentence ℒₒᵣ 1) : Semisentence L 1 := substT EmbT (substT (PB ω) ExpT)
/-- `P5Bstar ω ≡ (ExpT[P*_B/T])[EmbT/T]`, the regular definition. Parameter-free. -/
def P5Bstar (ω : Semisentence ℒₒᵣ 1) : Semisentence L 1 := substT EmbT (substT (PBstar ω) ExpT)

section theorem1
variable {ωA ωB : Semisentence ℒₒᵣ 1}

theorem predOf_P5B {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}
    (cl : WClauses (Wof ωA) (predEmbed T)) : predOf T (P5B ωB) = predExpand (Tnew (predEmbed T) ωB) := by
  funext e
  rw [P5B, predOf_substT, predOf_EmbT, predOf_substT, predOf_PB_eq (ωA := ωA) cl, predOf_ExpT]

theorem predOf_P5Bstar {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}
    (cl : WClauses (Wof ωA) (predEmbed T)) : predOf T (P5Bstar ωB) = predExpand (Pstar (predEmbed T) ωB) := by
  funext e
  rw [P5Bstar, predOf_substT, predOf_EmbT, predOf_substT, predOf_PBstar_eq (ωA := ωA) cl, predOf_ExpT]

variable (hA : WitnessClassAx ωA) (hB : 𝗣𝗔 ⊢ closedAx ωB)
include hA hB

/-- **Theorem 1, first assertion (five-symbol, unregularized).** -/
theorem transfer5_interpretation (φ : Sentence L) (h : CTminusW5 ωB ⊢ φ) :
    CTminusW5 ωA ⊢ substT (P5B ωB) φ :=
  interp_of_models (PAL_sub_CTminusW5 ωA) (P5B ωB) (fun W _ _ T hm => by
    obtain ⟨cl, -⟩ := (models_CTminusW5 ωA).mp hm
    have cl3 := predEmbed_wclauses (closed_of_ax hA.1) cl
    have cl' := Tnew_wclauses (witnessClass_of_ax hA) cl3 ωB (closed_of_ax hB)
    rw [predOf_P5B cl3, models_CTminusW5]
    exact ⟨predExpand_wclauses5 (closed_of_ax hB) cl', predExpand_typing5 _⟩) φ h

/-- **Theorem 1, third assertion (five-symbol, unregularized):** bounded induction is
inherited; with `IΔ₀` on both sides. -/
theorem transfer5_interpretation0 (φ : Sentence L) (h : CT0W5 ωB ⊢ φ) :
    CT0W5 ωA ⊢ substT (P5B ωB) φ :=
  interp_of_models (PAL_sub_CT0W5 ωA) (P5B ωB) (fun W _ _ T hm => by
    obtain ⟨⟨cl, -⟩, ind⟩ := (models_CT0W5 ωA).mp hm
    have cl3 := predEmbed_wclauses (closed_of_ax hA.1) cl
    obtain ⟨cl', -, hind⟩ := transfer_model (witnessClass_of_ax hA) cl3 ωB (closed_of_ax hB)
    obtain ⟨cl5, typ5, -, hind5⟩ := expand_model (closed_of_ax hB) cl'
    rw [predOf_P5B cl3, models_CT0W5]
    exact ⟨⟨cl5, typ5⟩, hind5 (hind (predEmbed_idelta0 cl ind))⟩) φ h

/-- **Theorem 1, second assertion (five-symbol, regular):** the target satisfies REG; the
source theory has no REG. -/
theorem transfer5_interpretation_reg (φ : Sentence L) (h : CTminusW5R ωB ⊢ φ) :
    CTminusW5 ωA ⊢ substT (P5Bstar ωB) φ :=
  interp_of_models (PAL_sub_CTminusW5 ωA) (P5Bstar ωB) (fun W _ _ T hm => by
    obtain ⟨cl, -⟩ := (models_CTminusW5 ωA).mp hm
    have cl3 := predEmbed_wclauses (closed_of_ax hA.1) cl
    have cl' := Pstar_wclauses (witnessClass_of_ax hA) cl3 ωB (closed_of_ax hB)
    rw [predOf_P5Bstar cl3, models_CTminusW5R]
    exact ⟨⟨predExpand_wclauses5 (closed_of_ax hB) cl', predExpand_typing5 _⟩,
      predExpand_reg5 (Pstar_reg _ ωB)⟩) φ h

/-- The regular definition with bounded induction on both sides. -/
theorem transfer5_interpretation0_reg (φ : Sentence L) (h : CT0W5R ωB ⊢ φ) :
    CT0W5 ωA ⊢ substT (P5Bstar ωB) φ :=
  interp_of_models (PAL_sub_CT0W5 ωA) (P5Bstar ωB) (fun W _ _ T hm => by
    obtain ⟨⟨cl, -⟩, ind⟩ := (models_CT0W5 ωA).mp hm
    have cl3 := predEmbed_wclauses (closed_of_ax hA.1) cl
    obtain ⟨cl', -, reg, hind⟩ := transfer_model_reg (witnessClass_of_ax hA) cl3 ωB (closed_of_ax hB)
    obtain ⟨cl5, typ5, hreg, hind5⟩ := expand_model (closed_of_ax hB) cl'
    rw [predOf_P5Bstar cl3, models_CT0W5R]
    exact ⟨⟨⟨cl5, typ5⟩, hind5 (hind (predEmbed_idelta0 cl ind))⟩, hreg reg⟩) φ h

end theorem1

/-- **Paper 3, Theorem 1, five-symbol presentation, for `A, B ∈ {num, term}`.**
1. Unregularized `P5B`: every theorem of five-symbol `CT⁻_B` becomes a theorem of
   five-symbol `CT⁻_A`.
2. Regular `P5Bstar`: every theorem of five-symbol `CT⁻_B + REG` becomes a theorem of
   five-symbol `CT⁻_A` (no REG in the source).
3. Bounded induction: every theorem of five-symbol `CT_{0,B}` (resp. `+ REG`) becomes,
   through `P5B` (resp. `P5Bstar`), a theorem of five-symbol `CT_{0,A}`; in particular every
   instance of `IΔ₀` for the defined predicates. -/
theorem theorem1_five {ωA ωB : Semisentence ℒₒᵣ 1} (hA : ωA ∈ numTerm) (hB : ωB ∈ numTerm) :
    (∀ φ : Sentence L, CTminusW5 ωB ⊢ φ → CTminusW5 ωA ⊢ substT (P5B ωB) φ) ∧
    (∀ φ : Sentence L, CTminusW5R ωB ⊢ φ → CTminusW5 ωA ⊢ substT (P5Bstar ωB) φ) ∧
    (∀ φ : Sentence L, CT0W5 ωB ⊢ φ → CT0W5 ωA ⊢ substT (P5B ωB) φ) ∧
    (∀ φ : Sentence L, CT0W5R ωB ⊢ φ → CT0W5 ωA ⊢ substT (P5Bstar ωB) φ) :=
  ⟨transfer5_interpretation (witnessClassAx_of_numTerm hA) (witnessClassAx_of_numTerm hB).1,
    transfer5_interpretation_reg (witnessClassAx_of_numTerm hA) (witnessClassAx_of_numTerm hB).1,
    transfer5_interpretation0 (witnessClassAx_of_numTerm hA) (witnessClassAx_of_numTerm hB).1,
    transfer5_interpretation0_reg (witnessClassAx_of_numTerm hA) (witnessClassAx_of_numTerm hB).1⟩

/-- The axioms, REG and the induction instances, as in round 6's `theorem1_numTerm`. -/
theorem theorem1_five_axioms {ωA ωB : Semisentence ℒₒᵣ 1} (hA : ωA ∈ numTerm) (hB : ωB ∈ numTerm) :
    (∀ φ ∈ CTminusW5 ωB, CTminusW5 ωA ⊢ substT (P5B ωB) φ) ∧
    (∀ φ ∈ CTminusW5R ωB, CTminusW5 ωA ⊢ substT (P5Bstar ωB) φ) ∧
    (∀ φ ∈ inductionRaw, CT0W5 ωA ⊢ substT (P5B ωB) φ) ∧
    (∀ φ ∈ inductionRaw, CT0W5 ωA ⊢ substT (P5Bstar ωB) φ) := by
  obtain ⟨h1, h2, h3, h4⟩ := theorem1_five hA hB
  refine ⟨fun φ hφ => h1 φ (Entailment.by_axm _ hφ), fun φ hφ => h2 φ (Entailment.by_axm _ hφ),
    fun φ hφ => h3 φ (Entailment.by_axm _ (Set.mem_union_right _ hφ)),
    fun φ hφ => h4 φ (Entailment.by_axm _ (Set.mem_union_left _ (Set.mem_union_right _ hφ)))⟩

/-- **Paper 3, Corollary 3, first sentence, five-symbol presentation.** For
`A, B ∈ {num, term}` and `rA, rB ∈ {false, true}`, five-symbol `CT_{0,A}[+REG if rA]` and
`CT_{0,B}[+REG if rB]` prove the same arithmetic sentences. -/
theorem corollary_five {ωA ωB : Semisentence ℒₒᵣ 1} (hA : ωA ∈ numTerm) (hB : ωB ∈ numTerm)
    (rA rB : Bool) (σ : Sentence ℒₒᵣ) : CT0W5r ωA rA ⊢ lift σ ↔ CT0W5r ωB rB ⊢ lift σ := by
  rw [CT0W5r_iff_CT0Wr (witnessClassAx_of_numTerm hA).1, CT0W5r_iff_CT0Wr (witnessClassAx_of_numTerm hB).1]
  exact corollary_reg hA hB rA rB σ

end PropSnd.Five
