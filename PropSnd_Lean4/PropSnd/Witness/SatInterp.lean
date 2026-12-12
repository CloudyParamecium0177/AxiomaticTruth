import PropSnd.Witness.Satisfaction
import PropSnd.Witness.RegularInterp
import PropSnd.Hilbert.Standard

/-!
# Round 6 (N8, object level): paper 3, Theorem `sat`, PA part

**The theory `CS⁻`.** The satisfaction predicate `D(φ, α)` of the paper is binary. The
object language of the project, `L`, has one unary relation symbol `T`; `CS⁻` is written in
`L` with `T` read on pairs: `D(φ, α)` is `T(⟪φ, α⟫)`. Since the pairing `⟪·,·⟫` of PA is a
bijection (`pair_unpair`, `pi₁_pair`, `pi₂_pair`), `D(x, y) :≡ T(⟪x, y⟫)` and
`T(p) :≡ D(π₁ p, π₂ p)` are mutually inverse parameter-free definitions over PA, so this is
a definitional variant of the paper's `CS⁻` with a binary symbol; arithmetic is untouched.

* `csLegal`: `T(⟪φ, α⟫) → Legal(φ, α)` (every number is a formula code in the project's
  coding, so "`φ` is a formula" is no restriction; `Legal(φ, α)` says that `α` is a value
  list of the length of the increasing free-variable list `fvl φ`, i.e. a canonical
  assignment with domain exactly `FV(φ)`).
* `csAtom`, `csNeg`, `csAnd`, `csAll`: the clauses of the paper for `=`, `¬`, `∧`, `∀` for
  every legal pair, internal formulas and assignments included, vacuous binders included.
  `CSminus = PAL + {csSentence}`, `models_CSminus`: its models over a model `V` of PA are
  exactly the predicates `S` with `CSClauses (fun φ α => S ⟪φ, α⟫)`.

**Results.**
* `sat_forward`: for every witness class `A` (PA-provably closed terms naming every number;
  in particular `A ∈ {num, term}`, `sat_forward_numTerm`) and every theorem `φ` of `CS⁻`,
  `CT⁻_A ⊢ φ[D_form/T]`. `D_form(p) ≡ Legal(π₁p, π₂p) ∧ ∃y (y = c(π₁p, π₂p) ∧ P_num(y))`,
  with `P_num` the round-5 formula `PB ωnum` (Theorem 1 without truth induction). Paper:
  "`CT⁻_B` defines a full `CS⁻`-predicate".
* `sat_backward`: for every fixed `ω` that PA proves to define closed terms (in particular
  `B ∈ {num, term}`, `sat_backward_numTerm`) and every theorem `φ` of `CT⁻_B`,
  `CS⁻ ⊢ φ[P_form/T]`, `P_form(e) ≡ Sent(e) ∧ ∃y (y = ⟪F_{sk e}, [e]⟫ ∧ T(y))`, i.e.
  `Sent(e) ∧ D(F_{sk e}(x), [x ↦ e])`. Paper: "`CS⁻` defines a `CT⁻_B`-predicate".
* `theorem_sat_PA`: both assertions for `B ∈ {num, term}`.
* Both formulas are parameter-free; the translation `substT` changes only the atoms `T(t)`
  (`substT_lift`: arithmetic sentences are their own translations), so the arithmetic domain
  and operations are preserved.
* Non-vacuity: `models_CSminus_std`, `consistent_CSminus` (the forward definition applied to
  the round-2 standard truth predicate on `ℕ`).

**Proof route.** As in round 5: completeness over `PAL` (`proveInPA`); in a model, the
predicate defined by `D_form` is `Dof (P_num)` (`Witness.Satisfaction.Dof_clauses`; the clauses
of `P_num` come from round 5's one-node verification `Tnew_wclauses` alone), and the
predicate defined by `P_form` is `Psat D ω` (`Psat_wclauses`, `Psat_typing`). No REG is
assumed, no induction involving `T` or `D` is used, and there is no truth induction in
either theory.

Not covered: the EA part of the theorem (node N9) and the five-symbol presentation.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Hilbert.Simul PropSnd.Hilbert.Tree
open Code

open private eqGraph conjGraph allGraph from PropSnd.Arithmetic.Theory
open private models_single from PropSnd.Witness.Interpretation

/-! ### Programs on pairs `⟪φ, α⟫` -/

section programs
open Program

/-- `fvl φ`. -/
def fvlP : Program := call fvlProg (pair arg arg)
/-- `⟪φ, α⟫ ↦ zipEnv (fvl φ) α`, the environment of a legal pair. -/
def envP : Program :=
  call (recN zero (snoc acc zipStep))
    (pair (length (call fvlP (fst arg))) (pair (call fvlP (fst arg)) (snd arg)))
/-- `⟪env, ψ⟫ ↦ restr env (fvl ψ)`. -/
def restrFvlP : Program :=
  call (recN zero (snoc acc restrStep))
    (pair (length (call fvlP (snd arg))) (pair (fst arg) (call fvlP (snd arg))))
/-- `α ↦ numList α`. -/
def numListP : Program := call (recN zero (snoc acc numStep)) (pair (length arg) arg)
/-- `⟪φ, α⟫ ↦ c(φ, α)`. -/
def closeP : Program :=
  call simulProg (pair (length (call fvlP (fst arg)))
    (pair (call fvlP (fst arg)) (pair (call numListP (snd arg)) (fst arg))))
/-- `⟪φ, α⟫ ↦ 1` iff `Legal φ α`. -/
def legalP : Program := condEq (length (snd arg)) (length (call fvlP (fst arg))) one zero
/-- `⟪⟪φ, α⟫, t⟫ ↦` the value of `t` under the environment of `⟪φ, α⟫`. -/
def tvP : Program := call tvalProg (pair (call envP (fst arg)) (snd arg))
/-- `⟪⟪φ, α⟫, ψ⟫ ↦ ⟪ψ, α'⟫`, `α'` the restriction of the environment to `FV(ψ)`. -/
def childP : Program := pair (snd arg) (call restrFvlP (pair (call envP (fst arg)) (snd arg)))
/-- `⟪⟪φ, α⟫, ⟪ψ, w⟫⟫ ↦ ⟪ψ, α'⟫`, `α'` the restriction of the environment extended by the
pair `w = ⟪v, a⟫` to `FV(ψ)`. -/
def childAllP : Program :=
  pair (fst (snd arg))
    (call restrFvlP (pair (snoc (call envP (fst arg)) (snd (snd arg))) (fst (snd arg))))
/-- `e ↦ ⟪F_{sk e}, [e]⟫` for the generator of the target class `ω`. -/
def hlP (ω : Semisentence ℒₒᵣ 1) : Program := pair (call (genProg ω) (call skProg arg)) (snoc zero arg)

end programs

/-- The graph of a program as a binary formula `z = p(a)`. -/
def unaryApp (p : Program) : Semisentence ℒₒᵣ 2 := “z a. !p.graph z a”

section evals
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem eval_unaryApp (p : Program) (v : Fin 2 → V) :
    Semiformula.Evalbm V v (unaryApp p) ↔ v 0 = p.eval (v 1) := by
  simp [unaryApp, (Program.impl (V := V) p).spec.iff]

@[simp] theorem eval_fvlP (f : V) : fvlP.eval f = fvl f := by simp [fvlP, fvl, fvlUpTo]

@[simp] theorem eval_envP (f α : V) : envP.eval ⟪f, α⟫ = zipEnv (fvl f) α := by
  simp [envP, zipEnv, Program.tab]

@[simp] theorem eval_restrFvlP (env g : V) : restrFvlP.eval ⟪env, g⟫ = restr env (fvl g) := by
  simp [restrFvlP, restr, Program.tab]

@[simp] theorem eval_numListP (α : V) : numListP.eval α = numList α := by
  simp [numListP, numList, Program.tab]

@[simp] theorem eval_closeP (f α : V) : closeP.eval ⟪f, α⟫ = close f α := by
  simp [closeP, close, simul, simulUpTo]

theorem legalP_iff (p : V) : legalP.eval p = 1 ↔ Legal (π₁ p) (π₂ p) := by
  simp [legalP, Legal]

@[simp] theorem eval_tvP (f α t : V) : tvP.eval ⟪⟪f, α⟫, t⟫ = tvalE (zipEnv (fvl f) α) t := by
  simp [tvP, tvalE]

@[simp] theorem eval_childP (f α g : V) :
    childP.eval ⟪⟪f, α⟫, g⟫ = ⟪g, restr (zipEnv (fvl f) α) (fvl g)⟫ := by
  simp [childP]

@[simp] theorem eval_childAllP (f α g w : V) :
    childAllP.eval ⟪⟪f, α⟫, ⟪g, w⟫⟫ = ⟪g, restr (concat (zipEnv (fvl f) α) w) (fvl g)⟫ := by
  simp [childAllP]

@[simp] theorem eval_hlP (ω : Semisentence ℒₒᵣ 1) (e : V) :
    (hlP ω).eval e = ⟪genJ (jDef ω) (sk e), concat 0 e⟫ := by
  simp only [hlP, Program.eval_pair, Program.eval_call, Program.eval_arg, Program.eval_snoc,
    Program.eval_zero]
  rw [← gen_eq_genJ]; rfl

end evals

/-! ### The arithmetic parts of the clauses -/

/-- `Legal(π₁ p, π₂ p)`. -/
def legalF : Semisentence ℒₒᵣ 1 := “p. !(unaryApp legalP) 1 p”
/-- `p = ⟪a = b, α⟫` and the pair is legal. -/
def atomHypF : Semisentence ℒₒᵣ 4 := “p a b al. ∃ f, !eqGraph f a b ∧ !pairDef p f al ∧ !legalF p”
/-- The values of `a` and `b` under the environment of `p` are equal. -/
def atomValF : Semisentence ℒₒᵣ 3 := “p a b. ∃ x, !(binaryApp tvP) x p a ∧ !(binaryApp tvP) x p b”
/-- `p = ⟪¬g, α⟫` legal and `q = ⟪g, α⟫`. -/
def negHypF : Semisentence ℒₒᵣ 4 :=
  “p q g al. ∃ f, !(unaryApp (Program.neg .arg)) f g ∧ !pairDef p f al ∧ !legalF p ∧ !pairDef q g al”
/-- `p = ⟪g ∧ h, α⟫` legal and `q`, `r` the children with restricted assignments. -/
def andHypF : Semisentence ℒₒᵣ 6 :=
  “p q r g h al. ∃ f, !conjGraph f g h ∧ !pairDef p f al ∧ !legalF p ∧
    !(binaryApp childP) q p g ∧ !(binaryApp childP) r p h”
/-- `p = ⟪∀v g, α⟫` legal. -/
def allHypF : Semisentence ℒₒᵣ 4 := “p v g al. ∃ f, !allGraph f v g ∧ !pairDef p f al ∧ !legalF p”
/-- `q = ⟪g, (env(p) ∪ {(v, a)}) ↾ FV(g)⟫`. -/
def allChildF : Semisentence ℒₒᵣ 5 :=
  “q p g v a. ∃ w, !pairDef w v a ∧ !(ternaryApp childAllP) q p g w”

section evals
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem eval_legalF (v : Fin 1 → V) :
    Semiformula.Evalbm V v legalF ↔ Legal (π₁ (v 0)) (π₂ (v 0)) := by
  simp [legalF, eq_comm (a := (1 : V)), legalP_iff]

@[simp] theorem eval_atomHypF (v : Fin 4 → V) :
    Semiformula.Evalbm V v atomHypF ↔ v 0 = ⟪eqn (v 1) (v 2), v 3⟫ ∧ Legal (eqn (v 1) (v 2)) (v 3) := by
  simp [atomHypF, eqGraph]
  intro h; rw [h, pi₁_pair, pi₂_pair]

@[simp] theorem eval_negHypF (v : Fin 4 → V) :
    Semiformula.Evalbm V v negHypF ↔
      v 0 = ⟪Code.neg (v 2), v 3⟫ ∧ Legal (Code.neg (v 2)) (v 3) ∧ v 1 = ⟪v 2, v 3⟫ := by
  simp [negHypF]
  intro h; simp [h]

@[simp] theorem eval_andHypF (v : Fin 6 → V) :
    Semiformula.Evalbm V v andHypF ↔
      v 0 = ⟪Code.and (v 3) (v 4), v 5⟫ ∧ Legal (Code.and (v 3) (v 4)) (v 5) ∧
      v 1 = ⟪v 3, restr (zipEnv (fvl (Code.and (v 3) (v 4))) (v 5)) (fvl (v 3))⟫ ∧
      v 2 = ⟪v 4, restr (zipEnv (fvl (Code.and (v 3) (v 4))) (v 5)) (fvl (v 4))⟫ := by
  simp [andHypF, conjGraph]
  intro h; rw [h]; simp

@[simp] theorem eval_allHypF (v : Fin 4 → V) :
    Semiformula.Evalbm V v allHypF ↔ v 0 = ⟪allQ (v 1) (v 2), v 3⟫ ∧ Legal (allQ (v 1) (v 2)) (v 3) := by
  simp [allHypF, allGraph]
  intro h; rw [h, pi₁_pair, pi₂_pair]

end evals

/-! ### The theory `CS⁻` -/

/-- `D(φ, α)` only at legal pairs. -/
def csLegal : Sentence L := “∀ p, !tr p → !(lift legalF) p”
/-- Equations: compare the values under the assignment. -/
def csAtom : Sentence L := “∀ p a b al, !(lift atomHypF) p a b al → (!tr p ↔ !(lift atomValF) p a b)”
/-- Negation: keep the assignment. -/
def csNeg : Sentence L := “∀ p q g al, !(lift negHypF) p q g al → (!tr p ↔ ¬!tr q)”
/-- Conjunction: restrict the assignment to the free variables of each conjunct. -/
def csAnd : Sentence L :=
  “∀ p q r g h al, !(lift andHypF) p q r g h al → (!tr p ↔ (!tr q ∧ !tr r))”
/-- Universal quantifier: every value `a` for `v`, the extended assignment restricted to
`FV(θ)`; vacuous binders included. -/
def csAll : Sentence L :=
  “∀ p v g al, !(lift allHypF) p v g al → (!tr p ↔ ∀ a q, !(lift allChildF) q p g v a → !tr q)”

/-- The clauses of `CS⁻`. -/
def csSentence : Sentence L := csLegal ⋏ (csAtom ⋏ (csNeg ⋏ (csAnd ⋏ csAll)))

/-- `CS⁻` over `PAL` (equality and PA; induction only for arithmetic formulas). -/
def CSminus : Theory L := PAL + {csSentence}

theorem PAL_sub_CSminus : PAL ⊆ CSminus := Set.subset_union_left

section models
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {S : V → Prop}

theorem models_csLegal : (expanded S).toStruc ⊧ csLegal ↔ ∀ f α, S ⟪f, α⟫ → Legal f α := by
  letI expV := expanded S
  change V ⊧ₘ csLegal ↔ _
  simp [models_iff, expV, csLegal]
  constructor
  · intro h f α hs; simpa using h _ hs
  · intro h p hp; rw [← pair_unpair p] at hp; exact h _ _ hp

theorem models_csAtom : (expanded S).toStruc ⊧ csAtom ↔ ∀ a b α, Legal (eqn a b) α →
    (S ⟪eqn a b, α⟫ ↔ tvalE (zipEnv (fvl (eqn a b)) α) a = tvalE (zipEnv (fvl (eqn a b)) α) b) := by
  letI expV := expanded S
  change V ⊧ₘ csAtom ↔ _
  simp [models_iff, expV, csAtom, atomValF]
  constructor
  · intro H a b α hl; simpa using H _ a b α rfl hl
  · rintro H _ a b α rfl hl; simpa using H a b α hl

theorem models_csNeg : (expanded S).toStruc ⊧ csNeg ↔ ∀ g α, Legal (Code.neg g) α →
    (S ⟪Code.neg g, α⟫ ↔ ¬ S ⟪g, α⟫) := by
  letI expV := expanded S
  change V ⊧ₘ csNeg ↔ _
  simp [models_iff, expV, csNeg]
  constructor
  · intro H g α hl; exact H _ _ g α rfl hl rfl
  · rintro H _ _ g α rfl hl rfl; exact H g α hl

theorem models_csAnd : (expanded S).toStruc ⊧ csAnd ↔ ∀ g h α, Legal (Code.and g h) α →
    (S ⟪Code.and g h, α⟫ ↔ S ⟪g, restr (zipEnv (fvl (Code.and g h)) α) (fvl g)⟫ ∧
      S ⟪h, restr (zipEnv (fvl (Code.and g h)) α) (fvl h)⟫) := by
  letI expV := expanded S
  change V ⊧ₘ csAnd ↔ _
  simp [models_iff, expV, csAnd]
  constructor
  · intro H g h α hl; exact H _ _ _ g h α rfl hl rfl rfl
  · rintro H _ _ _ g h α rfl hl rfl rfl; exact H g h α hl

theorem models_csAll : (expanded S).toStruc ⊧ csAll ↔ ∀ v g α, Legal (allQ v g) α →
    (S ⟪allQ v g, α⟫ ↔ ∀ a, S ⟪g, restr (concat (zipEnv (fvl (allQ v g)) α) ⟪v, a⟫) (fvl g)⟫) := by
  letI expV := expanded S
  change V ⊧ₘ csAll ↔ _
  simp [models_iff, expV, csAll, allChildF]
  constructor
  · intro H v g α hl; simpa using H _ v g α rfl hl
  · rintro H _ v g α rfl hl; simpa using H v g α hl

/-- **The models of `CS⁻`** over a model of PA: exactly the predicates `S` for which
`D(φ, α) = S⟪φ, α⟫` satisfies the clauses `CS⁻`. -/
theorem models_csSentence : (expanded S).toStruc ⊧ csSentence ↔ CSClauses (fun f α => S ⟪f, α⟫) := by
  change ((expanded S).toStruc ⊧ csLegal ∧ (expanded S).toStruc ⊧ csAtom ∧ (expanded S).toStruc ⊧ csNeg ∧
    (expanded S).toStruc ⊧ csAnd ∧ (expanded S).toStruc ⊧ csAll) ↔ _
  rw [models_csLegal, models_csAtom, models_csNeg, models_csAnd, models_csAll]
  exact ⟨fun ⟨l, a, n, c, q⟩ => ⟨l, a, n, c, q⟩, fun cs => ⟨cs.legal, cs.atom, cs.neg, cs.and, cs.allQ⟩⟩

end models

theorem models_CSminus {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {S : V → Prop} :
    (expanded S).toStruc ⊧* CSminus ↔ CSClauses (fun f α => S ⟪f, α⟫) := by
  letI expV := expanded S
  change V ⊧ₘ* CSminus ↔ _
  constructor
  · intro h
    obtain ⟨-, h2⟩ := ModelsTheory.add_iff.mp h
    exact models_csSentence.mp (modelsTheory_iff.mp h2 (Set.mem_singleton _))
  · intro cs
    exact ModelsTheory.add_iff.mpr ⟨models_PAL_expanded S, models_single (M := V) (models_csSentence.mpr cs)⟩

/-! ### From compositional truth to satisfaction -/

/-- `D_form(p) ≡ Legal(π₁p, π₂p) ∧ ∃y (y = c(π₁p, π₂p) ∧ P_num(y))`. Parameter-free. -/
def Dform : Semisentence L 1 := “p. !(lift legalF) p ∧ ∃ y, !(lift (unaryApp closeP)) y p ∧ !(PB ωnum) y”

theorem predOf_Dform {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (X : V → Prop) (f α : V) :
    predOf X Dform ⟪f, α⟫ ↔ Legal f α ∧ predOf X (PB ωnum) (close f α) := by
  simp [predOf, Dform]
  intro _
  rw [Matrix.fun_eq_vec_one (v := fun _ : Fin 1 => close f α)]

/-- **Paper 3, Theorem `sat`, first assertion (PA, `¬,∧,∀`).** For a witness class `A` (in
particular `A ∈ {num, term}`), every theorem `φ` of `CS⁻` gives `CT⁻_A ⊢ φ[D_form/T]`:
`CT⁻_A` defines a full `CS⁻`-predicate. -/
theorem sat_forward {ωA : Semisentence ℒₒᵣ 1} (hA : WitnessClassAx ωA) (φ : Sentence L)
    (h : CSminus ⊢ φ) : CTminusW ωA ⊢ substT Dform φ := by
  apply proveInPA (PAL_sub_CTminusW ωA)
  intro W _ _ T hm
  obtain ⟨cl, _⟩ := (models_CTminusW ωA).mp hm
  have cl' := Tnew_wclauses (witnessClass_of_ax hA) cl ωnum (closed_of_ax witnessClassAx_num.1)
  have eW : Wof (V := W) ωnum = Wnum := funext fun t => propext (wof_num t)
  rw [eW] at cl'
  have e : (fun f α => predOf T Dform ⟪f, α⟫) = Dof (Tnew T ωnum) := by
    funext f α
    rw [predOf_Dform, predOf_PB_eq (ωA := ωA) cl]
    rfl
  rw [models_substT]
  have hm' : (expanded (predOf T Dform)).toStruc ⊧* CSminus := by
    rw [models_CSminus, e]; exact Dof_clauses cl'
  letI := expanded (predOf T Dform)
  exact models_of_provable (M := W) hm' h

theorem sat_forward_axioms {ωA : Semisentence ℒₒᵣ 1} (hA : WitnessClassAx ωA) :
    ∀ φ ∈ CSminus, CTminusW ωA ⊢ substT Dform φ :=
  fun φ hφ => sat_forward hA φ (Entailment.by_axm _ hφ)

/-! ### From satisfaction to compositional truth -/

/-- `P_form(e) ≡ Sent(e) ∧ ∃y (y = ⟪F_{sk e}, [e]⟫ ∧ T(y))`, i.e. `Sent(e) ∧ D(F_{sk e}(x), [x ↦ e])`,
with the generator of the target class `ω`. Parameter-free. -/
def Pform (ω : Semisentence ℒₒᵣ 1) : Semisentence L 1 :=
  “e. !(lift sentenceDef) e ∧ ∃ y, !(lift (unaryApp (hlP ω))) y e ∧ !tr y”

theorem predOf_Pform {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (S : V → Prop) (ω : Semisentence ℒₒᵣ 1) (e : V) :
    predOf S (Pform ω) e ↔ Psat (fun f α => S ⟪f, α⟫) ω e := by
  simp [predOf, Pform, Psat, Hl]

/-- **Paper 3, Theorem `sat`, second assertion (PA, `¬,∧,∀`).** For every fixed `ω` that PA
proves to define closed terms (in particular `B ∈ {num, term}`), every theorem `φ` of `CT⁻_B`
gives `CS⁻ ⊢ φ[P_form/T]`: `CS⁻` defines a `CT⁻_B`-predicate. -/
theorem sat_backward {ωB : Semisentence ℒₒᵣ 1} (hB : 𝗣𝗔 ⊢ closedAx ωB) (φ : Sentence L)
    (h : CTminusW ωB ⊢ φ) : CSminus ⊢ substT (Pform ωB) φ := by
  apply proveInPA PAL_sub_CSminus
  intro W _ _ S hm
  have cs := models_CSminus.mp hm
  have e : predOf S (Pform ωB) = Psat (fun f α => S ⟪f, α⟫) ωB :=
    funext fun x => propext (predOf_Pform S ωB x)
  rw [models_substT, e]
  have hm' : (expanded (Psat (fun f α => S ⟪f, α⟫) ωB)).toStruc ⊧* CTminusW ωB :=
    (models_CTminusW ωB).mpr ⟨Psat_wclauses cs ωB (closed_of_ax hB), Psat_typing ωB⟩
  letI := expanded (Psat (fun f α => S ⟪f, α⟫) ωB)
  exact models_of_provable (M := W) hm' h

theorem sat_backward_axioms {ωB : Semisentence ℒₒᵣ 1} (hB : 𝗣𝗔 ⊢ closedAx ωB) :
    ∀ φ ∈ CTminusW ωB, CSminus ⊢ substT (Pform ωB) φ :=
  fun φ hφ => sat_backward hB φ (Entailment.by_axm _ hφ)

/-! ### The theorem for `B ∈ {num, term}` -/

/-- **Paper 3, Theorem `sat`, PA part, both assertions**, for `B ∈ {num, term}`, in the
`¬,∧,∀` presentation: `CT⁻_B` proves every theorem of `CS⁻` with `D` defined by `D_form`, and
`CS⁻` proves every theorem of `CT⁻_B` with `T` defined by `P_form B`. Both formulas are
parameter-free and the translations fix every arithmetic atom. -/
theorem theorem_sat_PA {ωB : Semisentence ℒₒᵣ 1} (hB : ωB ∈ numTerm) :
    (∀ φ : Sentence L, CSminus ⊢ φ → CTminusW ωB ⊢ substT Dform φ) ∧
    (∀ φ : Sentence L, CTminusW ωB ⊢ φ → CSminus ⊢ substT (Pform ωB) φ) :=
  ⟨sat_forward (witnessClassAx_of_numTerm hB), sat_backward (witnessClassAx_of_numTerm hB).1⟩

/-- The translations fix arithmetic: `σ[P/T] = σ` for every arithmetic sentence `σ`, so the
definitions above preserve the arithmetic domain and operations. -/
theorem substT_lift (P : Semisentence L 1) : ∀ {n : ℕ} (σ : Semisentence ℒₒᵣ n), substT P (lift σ) = lift σ := by
  intro n σ
  induction σ with
  | verum => rfl
  | falsum => rfl
  | rel r v => rfl
  | nrel r v => rfl
  | and φ ψ ih ih' => exact congrArg₂ Semiformula.and ih ih'
  | or φ ψ ih ih' => exact congrArg₂ Semiformula.or ih ih'
  | all φ ih => exact congrArg Semiformula.all ih
  | ex φ ih => exact congrArg Semiformula.ex ih

/-! ### Non-vacuity: a standard model of `CS⁻` -/

/-- The standard satisfaction predicate obtained from the round-2 standard truth predicate
`StdT` on `ℕ` by the forward definition: `CS⁻` has a model, hence is consistent. -/
theorem models_CSminus_std :
    (expanded (fun p : ℕ => Dof Standard.StdT (π₁ p) (π₂ p))).toStruc ⊧* CSminus := by
  rw [models_CSminus]
  simp only [pi₁_pair, pi₂_pair]
  exact Dof_clauses ((wclauses_num_iff _).mpr Standard.stdT_clauses)

theorem consistent_CSminus : Entailment.Consistent CSminus :=
  consistent_of_satidfiable ⟨_, models_CSminus_std⟩

end PropSnd.Witness
