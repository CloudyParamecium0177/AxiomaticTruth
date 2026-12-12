import PropSnd.Five.Binary
import PropSnd.Five.Object
import PropSnd.Five.Sat

/-!
# Round 7 (R7-e, satisfaction): paper 3, Theorem 4, PA part, with a binary `D`

**The theories.** Both are written in the language `L2` of `Five.Binary` (`ℒₒᵣ` with one
binary relation symbol `D`), over `PAL2` (equality and PA; no axiom on `D`, induction only
for arithmetic formulas; no REG, no induction involving `D`).
* `CS5minus2`: `CS⁻` in the five-symbol presentation of paper 3. `cs5Legal`: `D(φ, α) →
  Legal₅(φ, α)` (`α` a value list of the length of the canonical five-symbol free-variable
  list `fvl5 φ`); `cs5Atom`, `cs5Neg`, `cs5And`, `cs5Or`, `cs5All`, `cs5Ex`: the clauses of the
  paper for every legal pair, internal formulas and assignments of any internal length
  included, vacuous binders included. `models_CS5minus2`: its models over a model of PA are
  exactly the binary predicates with `CSClauses5 D` (R7-c).
* `CSminus2` (`Five.Binary`): the same for the presentation `¬, ∧, ∀`.

**Results.**
* `sat5_forward`: for every witness class `A` (in particular `A ∈ {num, term}`) and every
  theorem `φ` of `CS5minus2`, five-symbol `CT⁻_A ⊢ φ[D5form/D]`, where
  `D5form(φ, α) ≡ D_form(⟨τ φ, α⟩)` with round 6's `D_form` read on the predicate `EmbT`
  (`D5form = D5base[EmbT/T]`). A parameter-free `L`-formula with two free variables.
* `sat5_backward`: for every fixed `ω` that PA proves to define closed terms and every
  theorem `φ` of five-symbol `CT⁻_B`, `CS5minus2 ⊢ φ[P5form/T]`, where
  `P5form(e) ≡ Sent₅(e) ∧ P_form(τ e)`, round 6's `P_form` with `T(z)` read as
  `D(ι π₁ z, π₂ z)` (`P5form = (ExpT[P_form/T])[SEmbD/T]`). A parameter-free `L2`-formula
  with one free variable.
* `theorem4_five`: both assertions for `B ∈ {num, term}`. Arithmetic is fixed by both
  translations (`substD_lift2`, `substS_lift`): the definitions preserve the arithmetic
  domain and operations.
* The same with the presentation `¬, ∧, ∀` and the binary language: `sat2_forward`,
  `sat2_backward`, `theorem4_three_binary`.
* Change of presentation for satisfaction: `SatEmbF(φ, α) ≡ D(ι φ, α)` and
  `SatExpF(φ, α) ≡ D(τ φ, α)` (parameter-free `L2`-formulas); `sat_embed_interp`:
  `CSminus2 ⊢ φ ⇒ CS5minus2 ⊢ φ[SatEmbF/D]`; `sat_expand_interp`:
  `CS5minus2 ⊢ φ ⇒ CSminus2 ⊢ φ[SatExpF/D]`. Two interpretations, not claimed to be
  mutually inverse.
* Non-vacuity: `models_CS5minus2_std`, `consistent_CS5minus2`, `consistent_CSminus2`.

**Proof route.** Completeness over `PAL` and `PAL2` (`proveInPA`, `proveInPA2`) with the
translation lemmas `models_substD`, `models_substS`, `models_substT`. In a model of five-symbol
`CT⁻_A`, `D5form` defines `satExpand (Dof (Tnew (predEmbed T) num))`: R7-c direction 1 for
`T`, round 5's one-node verification, round 6's `Dof_clauses`, R7-c's `satExpand_clauses5`.
In a model of `CS5minus2`, `P5form` defines `predExpand (Psat (satEmbed D) B)`: R7-c's
`satEmbed_clauses`, round 6's `Psat_wclauses`, R7-c direction 2.
-/

namespace PropSnd.Five
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Hilbert.Simul PropSnd.Witness
open Code

/-! ### Programs on five-symbol pairs `⟪φ, α⟫` -/

section programs
open Program

/-- `fvl5 φ`. -/
def fvl5P : Program := call fvl5Prog (pair arg arg)
/-- `⟪φ, α⟫ ↦ zipEnv (fvl5 φ) α`. -/
def env5P : Program :=
  call (recN zero (snoc acc zipStep))
    (pair (length (call fvl5P (fst arg))) (pair (call fvl5P (fst arg)) (snd arg)))
/-- `⟪env, ψ⟫ ↦ restr env (fvl5 ψ)`. -/
def restrFvl5P : Program :=
  call (recN zero (snoc acc restrStep))
    (pair (length (call fvl5P (snd arg))) (pair (fst arg) (call fvl5P (snd arg))))
/-- `⟪φ, α⟫ ↦ 1` iff `Legal₅ φ α`. -/
def legal5P : Program := condEq (length (snd arg)) (length (call fvl5P (fst arg))) one zero
/-- `⟪⟪φ, α⟫, t⟫ ↦` the value of `t` under the environment of `⟪φ, α⟫`. -/
def tv5P : Program := call tvalProg (pair (call env5P (fst arg)) (snd arg))
/-- `⟪⟪φ, α⟫, ψ⟫ ↦ (env φ α) ↾ FV(ψ)`. -/
def res5P : Program := call restrFvl5P (pair (call env5P (fst arg)) (snd arg))
/-- `⟪⟪φ, α⟫, ⟪ψ, w⟫⟫ ↦ (env φ α ∪ {w}) ↾ FV(ψ)`. -/
def resAll5P : Program :=
  call restrFvl5P (pair (snoc (call env5P (fst arg)) (snd (snd arg))) (fst (snd arg)))

end programs

section evals
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem eval_fvl5P (f : V) : fvl5P.eval f = fvl5 f := by simp [fvl5P, fvl5, fvlUpTo5]

@[simp] theorem eval_env5P (f α : V) : env5P.eval ⟪f, α⟫ = zipEnv (fvl5 f) α := by
  simp [env5P, zipEnv, Program.tab]

@[simp] theorem eval_restrFvl5P (env g : V) : restrFvl5P.eval ⟪env, g⟫ = Witness.restr env (fvl5 g) := by
  simp [restrFvl5P, Witness.restr, Program.tab]

theorem legal5P_iff (f α : V) : legal5P.eval ⟪f, α⟫ = 1 ↔ Legal5 f α := by
  simp [legal5P, Legal5]

@[simp] theorem eval_tv5P (f α t : V) : tv5P.eval ⟪⟪f, α⟫, t⟫ = tvalE (zipEnv (fvl5 f) α) t := by
  simp [tv5P, tvalE]

@[simp] theorem eval_res5P (f α g : V) :
    res5P.eval ⟪⟪f, α⟫, g⟫ = Witness.restr (zipEnv (fvl5 f) α) (fvl5 g) := by
  simp [res5P]

@[simp] theorem eval_resAll5P (f α g w : V) :
    resAll5P.eval ⟪⟪f, α⟫, ⟪g, w⟫⟫ = Witness.restr (concat (zipEnv (fvl5 f) α) w) (fvl5 g) := by
  simp [resAll5P]

end evals

/-! ### Arithmetic parts of the five-symbol clauses -/

/-- `Legal₅(φ, α)`. -/
def legal5F : Semisentence ℒₒᵣ 2 := “f al. ∃ p, !pairDef p f al ∧ !(unaryApp legal5P) 1 p”
/-- `val_α(a) = val_α(b)` under the environment of `(φ, α)`. -/
def atomVal5F : Semisentence ℒₒᵣ 4 :=
  “f al a b. ∃ p x, !pairDef p f al ∧ !(binaryApp tv5P) x p a ∧ !(binaryApp tv5P) x p b”
/-- `β = (env φ α) ↾ FV(ψ)`. -/
def res5F : Semisentence ℒₒᵣ 4 := “be f al g. ∃ p, !pairDef p f al ∧ !(binaryApp res5P) be p g”
/-- `β = (env φ α ∪ {(v, a)}) ↾ FV(ψ)`. -/
def resAll5F : Semisentence ℒₒᵣ 6 :=
  “be f al g v a. ∃ p w, !pairDef p f al ∧ !pairDef w v a ∧ !(ternaryApp resAll5P) be p g w”

section evals
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem eval_legal5F (v : Fin 2 → V) : Semiformula.Evalbm V v legal5F ↔ Legal5 (v 0) (v 1) := by
  simp [legal5F, eq_comm (a := (1 : V)), legal5P_iff]

@[simp] theorem eval_atomVal5F (v : Fin 4 → V) :
    Semiformula.Evalbm V v atomVal5F ↔
      tvalE (zipEnv (fvl5 (v 0)) (v 1)) (v 2) = tvalE (zipEnv (fvl5 (v 0)) (v 1)) (v 3) := by
  simp [atomVal5F]

@[simp] theorem eval_res5F (v : Fin 4 → V) :
    Semiformula.Evalbm V v res5F ↔ v 0 = Witness.restr (zipEnv (fvl5 (v 1)) (v 2)) (fvl5 (v 3)) := by
  simp [res5F]

@[simp] theorem eval_resAll5F (v : Fin 6 → V) :
    Semiformula.Evalbm V v resAll5F ↔
      v 0 = Witness.restr (concat (zipEnv (fvl5 (v 1)) (v 2)) ⟪v 4, v 5⟫) (fvl5 (v 3)) := by
  simp [resAll5F]

end evals

/-! ### Five-symbol `CS⁻` in `L2` -/

/-- `D(φ, α)` only at legal pairs. -/
def cs5Legal : Sentence L2 := “∀ f al, !dr f al → !(lift2 legal5F) f al”
/-- Equations. -/
def cs5Atom : Sentence L2 :=
  “∀ a b al f, !(lift2 eqn5G) f a b → !(lift2 legal5F) f al → (!dr f al ↔ !(lift2 atomVal5F) f al a b)”
/-- Negation: keep the assignment. -/
def cs5Neg : Sentence L2 :=
  “∀ g al f, !(lift2 neg5G) f g → !(lift2 legal5F) f al → (!dr f al ↔ ¬!dr g al)”
/-- Conjunction: restrict the assignment to the free variables of each conjunct. -/
def cs5And : Sentence L2 :=
  “∀ g h al f, !(lift2 and5G) f g h → !(lift2 legal5F) f al →
    (!dr f al ↔ ((∀ be, !(lift2 res5F) be f al g → !dr g be) ∧ (∀ ga, !(lift2 res5F) ga f al h → !dr h ga)))”
/-- Disjunction: restrict the assignment to the free variables of each disjunct. -/
def cs5Or : Sentence L2 :=
  “∀ g h al f, !(lift2 or5G) f g h → !(lift2 legal5F) f al →
    (!dr f al ↔ ((∀ be, !(lift2 res5F) be f al g → !dr g be) ∨ (∀ ga, !(lift2 res5F) ga f al h → !dr h ga)))”
/-- `∀`: every value `a` for `v`, the extended assignment restricted to `FV(θ)`. -/
def cs5All : Sentence L2 :=
  “∀ v g al f, !(lift2 allQ5G) f v g → !(lift2 legal5F) f al →
    (!dr f al ↔ ∀ a be, !(lift2 resAll5F) be f al g v a → !dr g be)”
/-- `∃`: some value `a` for `v`, the extended assignment restricted to `FV(θ)`. -/
def cs5Ex : Sentence L2 :=
  “∀ v g al f, !(lift2 exQ5G) f v g → !(lift2 legal5F) f al →
    (!dr f al ↔ ∃ a be, !(lift2 resAll5F) be f al g v a ∧ !dr g be)”

/-- The clauses of five-symbol `CS⁻`. -/
def cs5Sentence : Sentence L2 := cs5Legal ⋏ (cs5Atom ⋏ (cs5Neg ⋏ (cs5And ⋏ (cs5Or ⋏ (cs5All ⋏ cs5Ex)))))

/-- Five-symbol `CS⁻` with the binary symbol `D`, over `PAL2`. -/
def CS5minus2 : Theory L2 := PAL2 + {cs5Sentence}

theorem PAL2_sub_CS5minus2 : PAL2 ⊆ CS5minus2 := Set.subset_union_left

section models
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {D : V → V → Prop}

theorem models_cs5Sentence : (expanded2 D).toStruc ⊧ cs5Sentence ↔ CSClauses5 D := by
  letI expV := expanded2 D
  change (V ⊧ₘ cs5Legal ∧ V ⊧ₘ cs5Atom ∧ V ⊧ₘ cs5Neg ∧ V ⊧ₘ cs5And ∧ V ⊧ₘ cs5Or ∧ V ⊧ₘ cs5All ∧
    V ⊧ₘ cs5Ex) ↔ _
  simp [models_iff, expV, cs5Legal, cs5Atom, cs5Neg, cs5And, cs5Or, cs5All, cs5Ex]
  constructor
  · rintro ⟨l, a, n, c, d, q, e⟩
    exact ⟨l, a, n, c, d, q, e⟩
  · intro cs
    exact ⟨cs.legal, cs.atom, cs.neg, cs.and, cs.or, cs.allQ, cs.exQ⟩

end models

theorem models_CS5minus2 {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {D : V → V → Prop} :
    (expanded2 D).toStruc ⊧* CS5minus2 ↔ CSClauses5 D := by
  letI expV := expanded2 D
  change V ⊧ₘ* CS5minus2 ↔ _
  constructor
  · intro h
    obtain ⟨-, h2⟩ := ModelsTheory.add_iff.mp h
    exact models_cs5Sentence.mp (modelsTheory_iff.mp h2 (Set.mem_singleton _))
  · intro cs
    refine ModelsTheory.add_iff.mpr ⟨models_PAL2_expanded D, modelsTheory_iff.mpr fun hτ => ?_⟩
    rw [Set.mem_singleton_iff.mp hτ]
    exact models_cs5Sentence.mpr cs

/-! ### Interpretations from model transfers, across the two languages -/

theorem relOf_substT {V : Type*} [ORingStructure V] (X : V → Prop) (P : Semisentence L 1) (R : Semisentence L 2)
    (x y : V) : relOf X (substT P R) x y ↔ relOf (predOf X P) R x y :=
  eval_substT X P R ![x, y]

theorem predOf2_substS {V : Type*} [ORingStructure V] (D : V → V → Prop) (Q : Semisentence L2 1)
    (R : Semisentence L 1) (x : V) : predOf2 D (substS Q R) x ↔ predOf (predOf2 D Q) R x :=
  eval_substS D Q R ![x]

/-- If the relation defined by `P` in every model of the `L`-theory `Th` gives a model of the
`L2`-theory `Th'`, then `Th' ⊢ φ` implies `Th ⊢ φ[P/D]`. -/
theorem interpD_of_models {Th : Theory L} {Th' : Theory L2} (sub : PAL ⊆ Th) (P : Semisentence L 2)
    (h : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      (expanded T).toStruc ⊧* Th → (expanded2 (relOf T P)).toStruc ⊧* Th')
    (φ : Sentence L2) (hφ : Th' ⊢ φ) : Th ⊢ substD P φ := by
  apply proveInPA sub
  intro W _ _ T hm
  rw [models_substD]
  letI := expanded2 (relOf T P)
  exact models_of_provable (M := W) (h W T hm) hφ

/-- If the predicate defined by `Q` in every model of the `L2`-theory `Th` gives a model of the
`L`-theory `Th'`, then `Th' ⊢ φ` implies `Th ⊢ φ[Q/T]`. -/
theorem interpS_of_models {Th : Theory L2} {Th' : Theory L} (sub : PAL2 ⊆ Th) (Q : Semisentence L2 1)
    (h : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (D : W → W → Prop),
      (expanded2 D).toStruc ⊧* Th → (expanded (predOf2 D Q)).toStruc ⊧* Th')
    (φ : Sentence L) (hφ : Th' ⊢ φ) : Th ⊢ substS Q φ := by
  apply proveInPA2 sub
  intro W _ _ D hm
  rw [models_substS]
  letI := expanded (predOf2 D Q)
  exact models_of_provable (M := W) (h W D hm) hφ

/-! ### Change of presentation for satisfaction (object level) -/

/-- `SatEmbF(φ, α) ≡ ∃g (g = ι φ ∧ D(g, α))`: the three-symbol satisfaction predicate defined
from a five-symbol one. Parameter-free `L2`-formula. -/
def SatEmbF : Semisentence L2 2 := “f al. ∃ g, !(lift2 embedProg.graph.val) g f ∧ !dr g al”
/-- `SatExpF(φ, α) ≡ ∃g (g = τ φ ∧ D(g, α))`: the five-symbol satisfaction predicate defined
from a three-symbol one. Parameter-free `L2`-formula. -/
def SatExpF : Semisentence L2 2 := “e al. ∃ g, !(lift2 expandProg.graph.val) g e ∧ !dr g al”

section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem relOf2_SatEmbF (D : V → V → Prop) : relOf2 D SatEmbF = satEmbed D := by
  funext f α
  simp [relOf2, SatEmbF, (Program.impl (V := V) embedProg).spec.iff]
  rfl

theorem relOf2_SatExpF (D : V → V → Prop) : relOf2 D SatExpF = satExpand D := by
  funext e α
  simp [relOf2, SatExpF, (Program.impl (V := V) expandProg).spec.iff]
  rfl

end

/-- If the relation defined by `P` in every model of the `L2`-theory `Th` gives a model of
`Th'`, then `Th' ⊢ φ` implies `Th ⊢ φ[P/D]`. -/
theorem interpDD_of_models {Th Th' : Theory L2} (sub : PAL2 ⊆ Th) (P : Semisentence L2 2)
    (h : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (D : W → W → Prop),
      (expanded2 D).toStruc ⊧* Th → (expanded2 (relOf2 D P)).toStruc ⊧* Th')
    (φ : Sentence L2) (hφ : Th' ⊢ φ) : Th ⊢ substDD P φ := by
  apply proveInPA2 sub
  intro W _ _ D hm
  rw [models_substDD]
  letI := expanded2 (relOf2 D P)
  exact models_of_provable (M := W) (h W D hm) hφ

/-- **Satisfaction, five-symbol to three-symbol.** Every theorem of `CS⁻` (`¬, ∧, ∀`, binary
`D`), with `D` replaced by `SatEmbF`, is a theorem of five-symbol `CS⁻`. -/
theorem sat_embed_interp (φ : Sentence L2) (h : CSminus2 ⊢ φ) : CS5minus2 ⊢ substDD SatEmbF φ :=
  interpDD_of_models PAL2_sub_CS5minus2 SatEmbF (fun W _ _ D hm => by
    rw [relOf2_SatEmbF, models_CSminus2]
    exact satEmbed_clauses (models_CS5minus2.mp hm)) φ h

/-- **Satisfaction, three-symbol to five-symbol.** Every theorem of five-symbol `CS⁻`, with
`D` replaced by `SatExpF`, is a theorem of `CS⁻` (`¬, ∧, ∀`). -/
theorem sat_expand_interp (φ : Sentence L2) (h : CS5minus2 ⊢ φ) : CSminus2 ⊢ substDD SatExpF φ :=
  interpDD_of_models PAL2_sub_CSminus2 SatExpF (fun W _ _ D hm => by
    rw [relOf2_SatExpF, models_CS5minus2]
    exact satExpand_clauses5 (models_CSminus2.mp hm)) φ h

/-! ### Forward: compositional truth defines satisfaction -/

/-- `D3form(φ, α) ≡ D_form(⟨φ, α⟩)`: round 6's definition with a binary output. -/
def D3form : Semisentence L 2 := “f al. ∃ p, !(lift pairF) p f al ∧ !Dform p”
/-- `D5base(φ, α) ≡ D_form(⟨τ φ, α⟩)`. -/
def D5base : Semisentence L 2 :=
  “f al. ∃ g p, !(lift expandProg.graph.val) g f ∧ !(lift pairF) p g al ∧ !Dform p”
/-- `D5form = D5base[EmbT/T]`: the three-symbol predicate is read through `ι` from the
five-symbol `T`. Parameter-free, two free variables. -/
def D5form : Semisentence L 2 := substT EmbT D5base

section forward
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem relOf_D3form (X : V → Prop) (f α : V) :
    relOf X D3form f α ↔ Legal f α ∧ predOf X (PB ωnum) (close f α) := by
  rw [← predOf_Dform]
  simp [relOf, D3form, predOf]
  rw [Matrix.fun_eq_vec_one (v := fun _ : Fin 1 => ⟪f, α⟫)]

theorem relOf_D5base (X : V → Prop) (f α : V) :
    relOf X D5base f α ↔ Legal (expand f) α ∧ predOf X (PB ωnum) (close (expand f) α) := by
  rw [← predOf_Dform]
  have e : (Program.impl (V := V) expandProg).run f = expand f := rfl
  simp [relOf, D5base, predOf, (Program.impl (V := V) expandProg).spec.iff, e]
  rw [Matrix.fun_eq_vec_one (v := fun _ : Fin 1 => ⟪expand f, α⟫)]

/-- In a model of three-symbol `CT⁻_A`, `D3form` defines round 6's `Dof (Tnew T num)`. -/
theorem relOf_D3form_eq {ωA : Semisentence ℒₒᵣ 1} {T : V → Prop} (cl : WClauses (Wof ωA) T) :
    relOf T D3form = Dof (Tnew T ωnum) := by
  funext f α
  rw [relOf_D3form, predOf_PB_eq (ωA := ωA) cl]
  rfl

/-- In a model of five-symbol `CT⁻_A`, `D5form` defines `satExpand (Dof (Tnew (predEmbed T) num))`. -/
theorem relOf_D5form_eq {ωA : Semisentence ℒₒᵣ 1} {T : V → Prop} (cl : WClauses (Wof ωA) (predEmbed T)) :
    relOf T D5form = satExpand (Dof (Tnew (predEmbed T) ωnum)) := by
  funext f α
  rw [D5form, relOf_substT, predOf_EmbT, relOf_D5base, predOf_PB_eq (ωA := ωA) cl]
  rfl

end forward

private theorem cs_num {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {ωA : Semisentence ℒₒᵣ 1}
    (hA : WitnessClassAx ωA) {T : V → Prop} (cl : WClauses (Wof ωA) T) : CSClauses (Dof (Tnew T ωnum)) := by
  have cl' := Tnew_wclauses (witnessClass_of_ax hA) cl ωnum (closed_of_ax witnessClassAx_num.1)
  have eW : Wof (V := V) ωnum = Wnum := funext fun t => propext (wof_num t)
  rw [eW] at cl'
  exact Dof_clauses cl'

/-- **Paper 3, Theorem 4, first assertion (PA, five-symbol, binary `D`).** For a witness
class `A` (in particular `A ∈ {num, term}`), every theorem `φ` of five-symbol `CS⁻` gives
five-symbol `CT⁻_A ⊢ φ[D5form/D]`: five-symbol `CT⁻_A` defines a full five-symbol
`CS⁻`-predicate. -/
theorem sat5_forward {ωA : Semisentence ℒₒᵣ 1} (hA : WitnessClassAx ωA) (φ : Sentence L2)
    (h : CS5minus2 ⊢ φ) : CTminusW5 ωA ⊢ substD D5form φ :=
  interpD_of_models (PAL_sub_CTminusW5 ωA) D5form (fun W _ _ T hm => by
    obtain ⟨cl, -⟩ := (models_CTminusW5 ωA).mp hm
    have cl3 := predEmbed_wclauses (closed_of_ax hA.1) cl
    rw [relOf_D5form_eq cl3, models_CS5minus2]
    exact satExpand_clauses5 (cs_num hA cl3)) φ h

/-- **Theorem 4, first assertion (PA, `¬, ∧, ∀`, binary `D`).** -/
theorem sat2_forward {ωA : Semisentence ℒₒᵣ 1} (hA : WitnessClassAx ωA) (φ : Sentence L2)
    (h : CSminus2 ⊢ φ) : CTminusW ωA ⊢ substD D3form φ :=
  interpD_of_models (PAL_sub_CTminusW ωA) D3form (fun W _ _ T hm => by
    obtain ⟨cl, -⟩ := (models_CTminusW ωA).mp hm
    rw [relOf_D3form_eq cl, models_CSminus2]
    exact cs_num hA cl) φ h

/-! ### Backward: satisfaction defines compositional truth -/

/-- `SEmbD(z) ≡ D(ι π₁ z, π₂ z)`: the unary pair-reading of a three-symbol satisfaction
predicate obtained from the five-symbol `D` through `ι`. -/
def SEmbD : Semisentence L2 1 :=
  “z. ∃ x y g, !(lift2 unpairF) x y z ∧ !(lift2 embedProg.graph.val) g x ∧ !dr g y”

/-- `P3form2 ω = P_form ω[SofD/T]`: round 6's `P_form` with `T(z)` read as `D(π₁ z, π₂ z)`. -/
def P3form2 (ω : Semisentence ℒₒᵣ 1) : Semisentence L2 1 := substS SofD (Pform ω)

/-- `P5form ω = (ExpT[P_form ω/T])[SEmbD/T]`: `Sent₅(e) ∧ P_form(τ e)` with `T(z)` read as
`D(ι π₁ z, π₂ z)`. Parameter-free, one free variable. -/
def P5form (ω : Semisentence ℒₒᵣ 1) : Semisentence L2 1 := substS SEmbD (substT (Pform ω) ExpT)

section backward
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem predOf2_SEmbD (D : V → V → Prop) (z : V) : predOf2 D SEmbD z ↔ D (embed (π₁ z)) (π₂ z) := by
  simp [predOf2, SEmbD, (Program.impl (V := V) embedProg).spec.iff]
  rfl

theorem predOf2_P3form2 (D : V → V → Prop) (ω : Semisentence ℒₒᵣ 1) :
    predOf2 D (P3form2 ω) = Psat D ω := by
  funext e
  rw [P3form2, predOf2_substS, predOf_Pform]
  have : (fun f α => predOf2 D SofD ⟪f, α⟫) = D := by
    funext f α; rw [predOf2_SofD, pi₁_pair, pi₂_pair]
  rw [this]

theorem predOf2_P5form (D : V → V → Prop) (ω : Semisentence ℒₒᵣ 1) :
    predOf2 D (P5form ω) = predExpand (Psat (satEmbed D) ω) := by
  funext e
  rw [P5form, predOf2_substS, predOf_substT, predOf_ExpT]
  have : predOf (predOf2 D SEmbD) (Pform ω) = Psat (satEmbed D) ω := by
    funext x
    rw [predOf_Pform]
    have : (fun f α => predOf2 D SEmbD ⟪f, α⟫) = satEmbed D := by
      funext f α; rw [predOf2_SEmbD, pi₁_pair, pi₂_pair]; rfl
    rw [this]
  rw [this]

end backward

/-- **Paper 3, Theorem 4, second assertion (PA, five-symbol, binary `D`).** For every fixed
`ω` that PA proves to define closed terms (in particular `B ∈ {num, term}`), every theorem
`φ` of five-symbol `CT⁻_B` gives `CS5minus2 ⊢ φ[P5form/T]`: five-symbol `CS⁻` defines a
five-symbol `CT⁻_B`-predicate. -/
theorem sat5_backward {ωB : Semisentence ℒₒᵣ 1} (hB : 𝗣𝗔 ⊢ closedAx ωB) (φ : Sentence L)
    (h : CTminusW5 ωB ⊢ φ) : CS5minus2 ⊢ substS (P5form ωB) φ :=
  interpS_of_models PAL2_sub_CS5minus2 (P5form ωB) (fun W _ _ D hm => by
    have cs3 := satEmbed_clauses (models_CS5minus2.mp hm)
    rw [predOf2_P5form, models_CTminusW5]
    exact ⟨predExpand_wclauses5 (closed_of_ax hB) (Psat_wclauses cs3 ωB (closed_of_ax hB)),
      predExpand_typing5 _⟩) φ h

/-- **Theorem 4, second assertion (PA, `¬, ∧, ∀`, binary `D`).** -/
theorem sat2_backward {ωB : Semisentence ℒₒᵣ 1} (hB : 𝗣𝗔 ⊢ closedAx ωB) (φ : Sentence L)
    (h : CTminusW ωB ⊢ φ) : CSminus2 ⊢ substS (P3form2 ωB) φ :=
  interpS_of_models PAL2_sub_CSminus2 (P3form2 ωB) (fun W _ _ D hm => by
    have cs := models_CSminus2.mp hm
    rw [predOf2_P3form2, models_CTminusW]
    exact ⟨Psat_wclauses cs ωB (closed_of_ax hB), Psat_typing ωB⟩) φ h

/-! ### The theorem for `B ∈ {num, term}` -/

/-- **Paper 3, Theorem 4, PA part, five-symbol presentation, binary satisfaction symbol.**
For `B ∈ {num, term}`: five-symbol `CT⁻_B` proves every theorem of five-symbol `CS⁻` (language
`L2`) with `D` defined by `D5form`, and five-symbol `CS⁻` proves every theorem of five-symbol
`CT⁻_B` with `T` defined by `P5form B`. Both definitions are parameter-free; the translations
fix every arithmetic formula (`substD_lift2`, `substS_lift`), so the arithmetic domain and
operations are preserved. -/
theorem theorem4_five {ωB : Semisentence ℒₒᵣ 1} (hB : ωB ∈ numTerm) :
    (∀ φ : Sentence L2, CS5minus2 ⊢ φ → CTminusW5 ωB ⊢ substD D5form φ) ∧
    (∀ φ : Sentence L, CTminusW5 ωB ⊢ φ → CS5minus2 ⊢ substS (P5form ωB) φ) ∧
    (∀ σ : Sentence ℒₒᵣ, substD D5form (lift2 σ) = lift σ) ∧
    (∀ σ : Sentence ℒₒᵣ, substS (P5form ωB) (lift σ) = lift2 σ) :=
  ⟨sat5_forward (witnessClassAx_of_numTerm hB), sat5_backward (witnessClassAx_of_numTerm hB).1,
    substD_lift2 D5form, substS_lift (P5form ωB)⟩

/-- The same in the presentation `¬, ∧, ∀`, with the binary satisfaction symbol. -/
theorem theorem4_three_binary {ωB : Semisentence ℒₒᵣ 1} (hB : ωB ∈ numTerm) :
    (∀ φ : Sentence L2, CSminus2 ⊢ φ → CTminusW ωB ⊢ substD D3form φ) ∧
    (∀ φ : Sentence L, CTminusW ωB ⊢ φ → CSminus2 ⊢ substS (P3form2 ωB) φ) ∧
    (∀ σ : Sentence ℒₒᵣ, substD D3form (lift2 σ) = lift σ) ∧
    (∀ σ : Sentence ℒₒᵣ, substS (P3form2 ωB) (lift σ) = lift2 σ) :=
  ⟨sat2_forward (witnessClassAx_of_numTerm hB), sat2_backward (witnessClassAx_of_numTerm hB).1,
    substD_lift2 D3form, substS_lift (P3form2 ωB)⟩

/-! ### Non-vacuity -/

/-- A standard model of five-symbol `CS⁻`: the round-6 standard satisfaction predicate read
through `τ`. -/
theorem models_CS5minus2_std : (expanded2 (satExpand (Dof Standard.StdT))).toStruc ⊧* CS5minus2 := by
  rw [models_CS5minus2]
  exact satExpand_clauses5 (Dof_clauses ((wclauses_num_iff _).mpr Standard.stdT_clauses))

theorem consistent_CS5minus2 : Entailment.Consistent CS5minus2 :=
  consistent_of_satidfiable ⟨_, models_CS5minus2_std⟩

/-- A standard model of the binary `CS⁻` in the presentation `¬, ∧, ∀`. -/
theorem models_CSminus2_std : (expanded2 (Dof Standard.StdT)).toStruc ⊧* CSminus2 := by
  rw [models_CSminus2]
  exact Dof_clauses ((wclauses_num_iff _).mpr Standard.stdT_clauses)

theorem consistent_CSminus2 : Entailment.Consistent CSminus2 :=
  consistent_of_satidfiable ⟨_, models_CSminus2_std⟩

end PropSnd.Five
