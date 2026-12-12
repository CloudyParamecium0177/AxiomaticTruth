import PropSnd.Five.Code

/-!
# Round 7 (R7-b): the two conversions between three- and five-symbol codes

Two total functions on codes, each one course-of-values recursion (`Program.byCode`), hence
a total function with a fixed parameter-free arithmetic graph, and PA proves the graph is
the graph of a total function (`provablyFunctional_embed`, `provablyFunctional_expand`, from
round 5's `provablyFunctional_program`).

* **Embedding** `ι = embed` (three-symbol code ↦ five-symbol code): the constructors are sent
  to the constructors with the same symbol: `ι(t = u) = (t = u)₅`, `ι(¬p) = ¬₅ ι p`,
  `ι(p ∧ q) = ι p ∧₅ ι q`, `ι(∀v p) = ∀₅v ι p` (`embed_eqn`, `embed_neg`, `embed_and`,
  `embed_allQ`).
* **Expansion** `τ = expand` (five-symbol code ↦ three-symbol code): `∨` and `∃` are
  expanded by the fixed abbreviations of the project: `τ(p ∨ q) = ¬(¬τp ∧ ¬τq)`,
  `τ(∃v p) = ¬∀v ¬τp`; the other constructors are copied (`expand_eqn5`, `expand_neg5`,
  `expand_and5`, `expand_allQ5`, `expand_or5`, `expand_exQ5`). Terms, variable names and
  the variable bound at each quantifier are kept.

**Identities** (PA inductions on codes or list positions, every internal code):
* `expand_embed`: `τ(ι f) = f`; hence `ι` is injective (`embed_inj`). `τ` is not
  injective (`τ(p ∨ q) = τ(¬(¬p ∧ ¬q))`), and no inverse is claimed for it.
* Substitution: `embed_replace`: `ι(f[r/x]) = (ι f)[r/x]`, `expand_replace`:
  `τ(e[r/x]) = (τ e)[r/x]`, for every term `r` (not only closed ones); simultaneous
  substitution along internal lists of any length: `embed_simul`, `expand_simul5`.
* Reflection: `expand_reflect`: if `(τ e)[r/x] = τ e` then `e[r/x] = e`. Hence the free
  variables, sentencehood and the canonical free-variable list are preserved and reflected:
  `freeIn5_embed`, `freeIn_expand`, `sent5_embed`, `sent_expand`, `fvl5_expand`
  (`fvl₅ e = fvl(τ e)`), `fvl5_embed` (`fvl₅(ι f) = fvl f`); and `fvl₅` lists exactly the
  free variables in increasing order (`fvl5_mem`, `fvl5_strict`, `fvl5_distinct`).
* Assignments: legality (`legal5_iff_expand`, `legal5_embed`) and closing
  (`expand_close5`: `τ(c₅(e, α)) = c(τ e, α)`, `embed_close`: `ι(c(f, α)) = c₅(ι f, α)`);
  restriction and extension of environments act on lists of values and are the same
  operations in both presentations.
-/

namespace PropSnd.Five
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open Code

open private fvlUpTo_stable from PropSnd.Witness.Assignment
open private lt_negF lt_andL lt_andR lt_allQF from PropSnd.Witness.Normalize

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Programs -/

section programs
open Program

/-- `ι`: from the tag modulo `4` to the tag modulo `6`, same symbol. -/
def embedStep : Program :=
  let d := quot k (constant 4)
  let m := modulo k (constant 4)
  condEq m zero (eqn5P (fst d) (snd d)) <|
    condEq m one (neg5P (entry acc d)) <|
    condEq m (constant 2) (and5P (entry acc (fst d)) (entry acc (snd d))) <|
    allQ5P (fst d) (entry acc (snd d))

def embedProg : Program := byCode embedStep arg zero

/-- `τ`: from the tag modulo `6` to the tag modulo `4`; `∨`, `∃` by their abbreviations. -/
def expandStep : Program :=
  let d := quot k (constant 6)
  let m := modulo k (constant 6)
  condEq m zero (Program.eqn (fst d) (snd d)) <|
    condEq m one (Program.neg (entry acc d)) <|
    condEq m (constant 2) (Program.conj (entry acc (fst d)) (entry acc (snd d))) <|
    condEq m (constant 3) (Program.allQ (fst d) (entry acc (snd d))) <|
    condEq m (constant 4) (Program.disj (entry acc (fst d)) (entry acc (snd d))) <|
    Program.exQ (fst d) (entry acc (snd d))

def expandProg : Program := byCode expandStep arg zero

end programs

/-- **The embedding `ι`** of three-symbol codes into five-symbol codes. -/
noncomputable def embed (f : V) : V := embedProg.eval f
/-- **The expansion `τ`** of five-symbol codes into three-symbol codes. -/
noncomputable def expand (e : V) : V := expandProg.eval e

instance embedDef : Language.DefinableFunction₁ ℒₒᵣ (embed (V := V)) := by unfold embed; exact progDef _
instance expandDef : Language.DefinableFunction₁ ℒₒᵣ (expand (V := V)) := by unfold expand; exact progDef _

/-- PA proves that the graph of `ι` is the graph of a total function. -/
theorem provablyFunctional_embed : ProvablyFunctional embedProg.graph.val := provablyFunctional_program _
/-- PA proves that the graph of `τ` is the graph of a total function. -/
theorem provablyFunctional_expand : ProvablyFunctional expandProg.graph.val := provablyFunctional_program _

/-! ### Clauses -/

private theorem m10 : (1 : V) ≠ 0 := by exact_mod_cast (by decide : (1:ℕ) ≠ 0)
private theorem m20 : (2 : V) ≠ 0 := by exact_mod_cast (by decide : (2:ℕ) ≠ 0)
private theorem m21 : (2 : V) ≠ 1 := by exact_mod_cast (by decide : (2:ℕ) ≠ 1)
private theorem m30 : (3 : V) ≠ 0 := by exact_mod_cast (by decide : (3:ℕ) ≠ 0)
private theorem m31 : (3 : V) ≠ 1 := by exact_mod_cast (by decide : (3:ℕ) ≠ 1)
private theorem m32 : (3 : V) ≠ 2 := by exact_mod_cast (by decide : (3:ℕ) ≠ 2)
private theorem m40 : (4 : V) ≠ 0 := by exact_mod_cast (by decide : (4:ℕ) ≠ 0)
private theorem m41 : (4 : V) ≠ 1 := by exact_mod_cast (by decide : (4:ℕ) ≠ 1)
private theorem m42 : (4 : V) ≠ 2 := by exact_mod_cast (by decide : (4:ℕ) ≠ 2)
private theorem m43 : (4 : V) ≠ 3 := by exact_mod_cast (by decide : (4:ℕ) ≠ 3)
private theorem m50 : (5 : V) ≠ 0 := by exact_mod_cast (by decide : (5:ℕ) ≠ 0)
private theorem m51 : (5 : V) ≠ 1 := by exact_mod_cast (by decide : (5:ℕ) ≠ 1)
private theorem m52 : (5 : V) ≠ 2 := by exact_mod_cast (by decide : (5:ℕ) ≠ 2)
private theorem m53 : (5 : V) ≠ 3 := by exact_mod_cast (by decide : (5:ℕ) ≠ 3)
private theorem m54 : (5 : V) ≠ 4 := by exact_mod_cast (by decide : (5:ℕ) ≠ 4)

private theorem unfoldEmbed (f : V) : embed f = embedStep.eval ⟪f, ⟪Program.tab embedStep f 0, 0⟫⟫ := by
  simp [embed, embedProg, Program.eval_below]

private theorem prevEmbed (f a : V) (h : a < f) : nth (Program.tab embedStep f 0) a = embed a := by
  rw [Program.tab_entry _ _ _ _ h, unfoldEmbed]

private theorem embedStep_eval (f hist : V) :
    embedStep.eval ⟪f, ⟪hist, 0⟫⟫ =
      if f % 4 = 0 then eqn5 (π₁ (f / 4)) (π₂ (f / 4))
      else if f % 4 = 1 then neg5 (nth hist (f / 4))
      else if f % 4 = 2 then and5 (nth hist (π₁ (f / 4))) (nth hist (π₂ (f / 4)))
      else allQ5 (π₁ (f / 4)) (nth hist (π₂ (f / 4))) := by
  simp [embedStep, Program.k, Program.acc]

@[simp] theorem embed_eqn (t u : V) : embed (eqn t u) = eqn5 t u := by
  have d : (eqn t u) / 4 = ⟪t, u⟫ := by simp [eqn]
  have m : (eqn t u) % 4 = 0 := by simp [eqn]
  rw [unfoldEmbed, embedStep_eval, if_pos m, d, pi₁_pair, pi₂_pair]

@[simp] theorem embed_neg (p : V) : embed (Code.neg p) = neg5 (embed p) := by
  have d : (Code.neg p) / 4 = p := by simpa [Code.neg] using tag_div p 1 (by decide)
  have m : (Code.neg p) % 4 = 1 := by simp [Code.neg]
  rw [unfoldEmbed, embedStep_eval, m, if_neg m10, if_pos rfl, d, prevEmbed _ _ (lt_negF p)]

@[simp] theorem embed_and (p q : V) : embed (Code.and p q) = and5 (embed p) (embed q) := by
  have d : (Code.and p q) / 4 = ⟪p, q⟫ := by simpa [Code.and] using tag_div ⟪p, q⟫ 2 (by decide)
  have m : (Code.and p q) % 4 = 2 := by simpa [Code.and] using tag_mod ⟪p, q⟫ 2 (by decide)
  rw [unfoldEmbed, embedStep_eval, m, if_neg m20, if_neg m21, if_pos rfl, d, pi₁_pair, pi₂_pair,
    prevEmbed _ _ (lt_andL p q), prevEmbed _ _ (lt_andR p q)]

@[simp] theorem embed_allQ (v p : V) : embed (allQ v p) = allQ5 v (embed p) := by
  have d : (allQ v p) / 4 = ⟪v, p⟫ := by simpa [allQ] using tag_div ⟪v, p⟫ 3 (by decide)
  have m : (allQ v p) % 4 = 3 := by simpa [allQ] using tag_mod ⟪v, p⟫ 3 (by decide)
  rw [unfoldEmbed, embedStep_eval, m, if_neg m30, if_neg m31, if_neg m32, d, pi₁_pair, pi₂_pair,
    prevEmbed _ _ (lt_allQF v p)]

private theorem unfoldExpand (e : V) : expand e = expandStep.eval ⟪e, ⟪Program.tab expandStep e 0, 0⟫⟫ := by
  simp [expand, expandProg, Program.eval_below]

private theorem prevExpand (e a : V) (h : a < e) : nth (Program.tab expandStep e 0) a = expand a := by
  rw [Program.tab_entry _ _ _ _ h, unfoldExpand]

private theorem expandStep_eval (e hist : V) :
    expandStep.eval ⟪e, ⟪hist, 0⟫⟫ =
      if e % 6 = 0 then eqn (π₁ (e / 6)) (π₂ (e / 6))
      else if e % 6 = 1 then Code.neg (nth hist (e / 6))
      else if e % 6 = 2 then Code.and (nth hist (π₁ (e / 6))) (nth hist (π₂ (e / 6)))
      else if e % 6 = 3 then allQ (π₁ (e / 6)) (nth hist (π₂ (e / 6)))
      else if e % 6 = 4 then
        Code.neg (Code.and (Code.neg (nth hist (π₁ (e / 6)))) (Code.neg (nth hist (π₂ (e / 6)))))
      else Code.neg (allQ (π₁ (e / 6)) (Code.neg (nth hist (π₂ (e / 6))))) := by
  simp [expandStep, Program.k, Program.acc, Program.disj, Program.exQ]

@[simp] theorem expand_eqn5 (t u : V) : expand (eqn5 t u) = eqn t u := by
  rw [unfoldExpand, expandStep_eval, eqn5_mod, if_pos rfl, eqn5_div, pi₁_pair, pi₂_pair]

@[simp] theorem expand_neg5 (p : V) : expand (neg5 p) = Code.neg (expand p) := by
  rw [unfoldExpand, expandStep_eval, neg5_mod, if_neg m10, if_pos rfl, neg5_div, prevExpand _ _ (lt_neg5 p)]

@[simp] theorem expand_and5 (p q : V) : expand (and5 p q) = Code.and (expand p) (expand q) := by
  rw [unfoldExpand, expandStep_eval, and5_mod, if_neg m20, if_neg m21, if_pos rfl, and5_div, pi₁_pair,
    pi₂_pair, prevExpand _ _ (lt_and5L p q), prevExpand _ _ (lt_and5R p q)]

@[simp] theorem expand_allQ5 (v p : V) : expand (allQ5 v p) = allQ v (expand p) := by
  rw [unfoldExpand, expandStep_eval, allQ5_mod, if_neg m30, if_neg m31, if_neg m32, if_pos rfl, allQ5_div,
    pi₁_pair, pi₂_pair, prevExpand _ _ (lt_allQ5 v p)]

/-- `τ(p ∨ q) = ¬(¬τp ∧ ¬τq)`. -/
@[simp] theorem expand_or5 (p q : V) :
    expand (or5 p q) = Code.neg (Code.and (Code.neg (expand p)) (Code.neg (expand q))) := by
  rw [unfoldExpand, expandStep_eval, or5_mod, if_neg m40, if_neg m41, if_neg m42, if_neg m43, if_pos rfl,
    or5_div, pi₁_pair, pi₂_pair, prevExpand _ _ (lt_or5L p q), prevExpand _ _ (lt_or5R p q)]

/-- `τ(∃v p) = ¬∀v ¬τp`. -/
@[simp] theorem expand_exQ5 (v p : V) : expand (exQ5 v p) = Code.neg (allQ v (Code.neg (expand p))) := by
  rw [unfoldExpand, expandStep_eval, exQ5_mod, if_neg m50, if_neg m51, if_neg m52, if_neg m53, if_neg m54,
    exQ5_div, pi₁_pair, pi₂_pair, prevExpand _ _ (lt_exQ5 v p)]

/-- The expansions are the project's abbreviations `Code.or`, `Code.exQ`. -/
theorem expand_or5_eq (p q : V) : expand (or5 p q) = Code.or (expand p) (expand q) := by
  rw [expand_or5]; rfl
theorem expand_exQ5_eq (v p : V) : expand (exQ5 v p) = Code.exQ v (expand p) := by
  rw [expand_exQ5]; rfl

/-! ### `τ ∘ ι = id` -/

theorem expand_embed : ∀ f : V, expand (embed f) = f := by
  apply paStrong (P := fun f : V => expand (embed f) = f)
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨v, p, rfl⟩
  · rw [embed_eqn, expand_eqn5]
  · rw [embed_neg, expand_neg5, ih p (lt_negF p)]
  · rw [embed_and, expand_and5, ih p (lt_andL p q), ih q (lt_andR p q)]
  · rw [embed_allQ, expand_allQ5, ih p (lt_allQF v p)]

theorem embed_inj {f g : V} (h : embed f = embed g) : f = g := by
  rw [← expand_embed f, h, expand_embed]

/-! ### Substitution -/

/-- `ι(f[r/x]) = (ι f)[r/x]`. -/
theorem embed_replace (x r : V) : ∀ f : V, embed (replace x r f) = replace5 x r (embed f) := by
  apply paStrong (P := fun f : V => embed (replace x r f) = replace5 x r (embed f))
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨v, p, rfl⟩
  · rw [sub_eqn, embed_eqn, embed_eqn, sub5_eqn]
  · rw [Code.sub_neg, embed_neg, embed_neg, sub5_neg, ih p (lt_negF p)]
  · rw [sub_and, embed_and, embed_and, sub5_and, ih p (lt_andL p q), ih q (lt_andR p q)]
  · rw [sub_allQ, embed_allQ, sub5_allQ]
    split_ifs
    · rw [embed_allQ]
    · rw [embed_allQ, ih p (lt_allQF v p)]

/-- `τ(e[r/x]) = (τ e)[r/x]`. -/
theorem expand_replace (x r : V) : ∀ e : V, expand (replace5 x r e) = replace x r (expand e) := by
  apply paStrong (P := fun e : V => expand (replace5 x r e) = replace x r (expand e))
  · arith_def
  intro e ih
  rcases formulaCases5 e with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨v, p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨v, p, rfl⟩
  · rw [sub5_eqn, expand_eqn5, expand_eqn5, sub_eqn]
  · rw [sub5_neg, expand_neg5, expand_neg5, Code.sub_neg, ih p (lt_neg5 p)]
  · rw [sub5_and, expand_and5, expand_and5, sub_and, ih p (lt_and5L p q), ih q (lt_and5R p q)]
  · rw [sub5_allQ, expand_allQ5, sub_allQ]
    split_ifs
    · rw [expand_allQ5]
    · rw [expand_allQ5, ih p (lt_allQ5 v p)]
  · rw [sub5_or, expand_or5, expand_or5, Code.sub_neg, sub_and, Code.sub_neg, Code.sub_neg, ih p (lt_or5L p q),
      ih q (lt_or5R p q)]
  · rw [sub5_exQ, expand_exQ5, Code.sub_neg, sub_allQ]
    split_ifs
    · rw [expand_exQ5]
    · rw [expand_exQ5, Code.sub_neg, ih p (lt_exQ5 v p)]

/-- **Reflection**: if the expansion is unchanged by a substitution, so is the formula. -/
theorem expand_reflect (x r : V) : ∀ e : V, replace x r (expand e) = expand e → replace5 x r e = e := by
  apply paStrong (P := fun e : V => replace x r (expand e) = expand e → replace5 x r e = e)
  · arith_def
  intro e ih h
  rcases formulaCases5 e with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨v, p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨v, p, rfl⟩
  · rw [expand_eqn5, sub_eqn] at h
    obtain ⟨h1, h2⟩ := eqn_inj h
    rw [sub5_eqn, h1, h2]
  · rw [expand_neg5, Code.sub_neg] at h
    rw [sub5_neg, ih p (lt_neg5 p) (neg_inj h)]
  · rw [expand_and5, sub_and] at h
    obtain ⟨h1, h2⟩ := and_inj h
    rw [sub5_and, ih p (lt_and5L p q) h1, ih q (lt_and5R p q) h2]
  · rw [sub5_allQ]
    split_ifs with hv
    · rfl
    · rw [expand_allQ5, sub_allQ, if_neg hv] at h
      rw [ih p (lt_allQ5 v p) (allQ_inj h).2]
  · rw [expand_or5, Code.sub_neg, sub_and, Code.sub_neg, Code.sub_neg] at h
    obtain ⟨h1, h2⟩ := and_inj (neg_inj h)
    rw [sub5_or, ih p (lt_or5L p q) (neg_inj h1), ih q (lt_or5R p q) (neg_inj h2)]
  · rw [sub5_exQ]
    split_ifs with hv
    · rfl
    · rw [expand_exQ5, Code.sub_neg, sub_allQ, if_neg hv, Code.sub_neg] at h
      rw [ih p (lt_exQ5 v p) (neg_inj (allQ_inj (neg_inj h)).2)]

theorem replace_expand_iff (x r e : V) : replace x r (expand e) = expand e ↔ replace5 x r e = e :=
  ⟨expand_reflect x r e, fun h => by rw [← expand_replace, h]⟩

theorem replace5_embed_iff (x r f : V) : replace5 x r (embed f) = embed f ↔ replace x r f = f := by
  rw [← embed_replace]
  exact ⟨embed_inj, fun h => by rw [h]⟩

/-! ### Free variables and sentences -/

theorem freeIn_expand (v e : V) : FreeIn v (expand e) ↔ FreeIn5 v e :=
  exists_congr fun r => not_congr (replace_expand_iff v r e)

theorem freeIn5_embed (v f : V) : FreeIn5 v (embed f) ↔ FreeIn v f :=
  exists_congr fun r => not_congr (replace5_embed_iff v r f)

theorem sent_expand (e : V) : Sent (expand e) ↔ Sent5 e :=
  forall₂_congr fun x r => replace_expand_iff x r e

theorem sent5_embed (f : V) : Sent5 (embed f) ↔ Sent f :=
  forall₂_congr fun x r => replace5_embed_iff x r f

/-- Instances of a quantified five-symbol sentence by closed terms are sentences. -/
theorem sent5_instance_allQ {v f t : V} (h : Sent5 (allQ5 v f)) (ht : ClosedTerm t) :
    Sent5 (replace5 v t f) := by
  rw [← sent_expand, expand_replace]
  rw [← sent_expand, expand_allQ5] at h
  exact Subst.sentInstanceTerm h ht

theorem sent_of_sent_neg {f : V} (h : Sent (Code.neg f)) : Sent f :=
  fun x r => neg_inj (by rw [← Code.sub_neg]; exact h x r)

theorem sent5_instance_exQ {v f t : V} (h : Sent5 (exQ5 v f)) (ht : ClosedTerm t) :
    Sent5 (replace5 v t f) := by
  rw [← sent_expand, expand_replace]
  rw [← sent_expand, expand_exQ5] at h
  have := Subst.sentInstanceTerm (sent_of_sent_neg h) ht
  rw [Code.sub_neg] at this
  exact sent_of_sent_neg this

/-! ### Simultaneous substitution -/

theorem embed_simulUpTo (xs ts f : V) : ∀ n : V, embed (simulUpTo n xs ts f) = simulUpTo5 n xs ts (embed f) := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [simulUpTo_succ, simulUpTo5_succ, embed_replace, ih]

theorem expand_simulUpTo5 (xs ts e : V) :
    ∀ n : V, expand (simulUpTo5 n xs ts e) = simulUpTo n xs ts (expand e) := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [simulUpTo_succ, simulUpTo5_succ, expand_replace, ih]

/-- `ι(f[ts/xs]) = (ι f)[ts/xs]`, internal lists of any length. -/
theorem embed_simul (xs ts f : V) : embed (simul xs ts f) = simul5 xs ts (embed f) :=
  embed_simulUpTo xs ts f _

/-- `τ(e[ts/xs]) = (τ e)[ts/xs]`, internal lists of any length. -/
theorem expand_simul5 (xs ts e : V) : expand (simul5 xs ts e) = simul xs ts (expand e) :=
  expand_simulUpTo5 xs ts e _

/-- Sentencehood of a simultaneous substitution instance (paper's REG wording). -/
theorem sent5_simul_iff {xs ts : V} (hc : ClosedUpTo (len xs) ts) (f : V) :
    Sent5 (simul5 xs ts f) ↔ ∀ v, FreeIn5 v f → ∃ i < len xs, nth xs i = v := by
  rw [← sent_expand, expand_simul5, sent_simul_iff hc]
  simp only [freeIn_expand]

/-! ### The canonical free-variable list -/

theorem fvlUpTo5_expand (e : V) : ∀ n : V, fvlUpTo5 n e = fvlUpTo n (expand e) := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [fvlUpTo5_succ, fvlUpTo_succ, ih]; simp only [replace_expand_iff]

private theorem fvlUpTo_eq_fvl {n g : V} (h : ∀ v, FreeIn v g → v < n) : fvlUpTo n g = fvl g := by
  have stab : ∀ m : V, fvlUpTo (n + m) g = fvlUpTo n g := by
    intro m
    induction m using paInd
    · arith_def
    case z => simp
    case step m ih =>
      rw [← add_assoc, fvlUpTo_succ_not (fun hf => absurd (h _ hf) (by simp)), ih]
  rw [← stab g, add_comm, fvlUpTo_stable]

/-- **`fvl₅ e = fvl(τ e)`**: the expansion keeps the canonical free-variable list. -/
theorem fvl5_expand (e : V) : fvl5 e = fvl (expand e) := by
  unfold fvl5
  rw [fvlUpTo5_expand, fvlUpTo_eq_fvl (fun v hv => freeIn5_lt ((freeIn_expand v e).mp hv))]

/-- **`fvl₅(ι f) = fvl f`**: the embedding keeps the canonical free-variable list. -/
theorem fvl5_embed (f : V) : fvl5 (embed f) = fvl f := by
  rw [fvl5_expand, expand_embed]

/-- `fvl₅ φ` lists exactly the free variables of `φ` … -/
theorem fvl5_mem (f v : V) : (∃ i < len (fvl5 f), nth (fvl5 f) i = v) ↔ FreeIn5 v f := by
  rw [fvl5_expand, fvl_mem, freeIn_expand]

/-- … in strictly increasing order. -/
theorem fvl5_strict (f : V) : ∀ i < len (fvl5 f), ∀ j < len (fvl5 f), i < j → nth (fvl5 f) i < nth (fvl5 f) j := by
  rw [fvl5_expand]; exact fvl_strict _

theorem fvl5_distinct (f : V) : DistinctUpTo (len (fvl5 f)) (fvl5 f) := by
  rw [fvl5_expand]; exact fvl_distinct _

/-! ### Assignments: legality and closing -/

theorem legal5_iff_expand (e α : V) : Legal5 e α ↔ Legal (expand e) α := by
  rw [Legal5, Legal, fvl5_expand]

theorem legal5_embed (f α : V) : Legal5 (embed f) α ↔ Legal f α := by
  rw [Legal5, Legal, fvl5_embed]

/-- `τ(c₅(e, α)) = c(τ e, α)`. -/
theorem expand_close5 (e α : V) : expand (close5 e α) = close (expand e) α := by
  rw [close5, expand_simul5, fvl5_expand, close]

/-- `ι(c(f, α)) = c₅(ι f, α)`. -/
theorem embed_close (f α : V) : embed (close f α) = close5 (embed f) α := by
  rw [close, embed_simul, close5, fvl5_embed]

theorem sent5_close5 {f α : V} (h : Legal5 f α) : Sent5 (close5 f α) := by
  rw [← sent_expand, expand_close5]
  exact sent_close ((legal5_iff_expand f α).mp h)

/-! ### The other composite is not the identity

`τ ∘ ι = id` (`expand_embed`), but `ι ∘ τ` is not the identity: it rewrites `∨` and `∃` into
`¬, ∧, ∀`. So `ι` and `τ` are not mutually inverse on codes, and the predicate transfers built
from them (`Five.Clauses`) are two interpretations, not a definitional equivalence. -/

theorem embed_expand_or5_ne (p q : V) : embed (expand (or5 p q)) ≠ or5 p q := by
  intro h
  rw [expand_or5, embed_neg] at h
  have h6 := congrArg (· % 6) h
  simp only [neg5_mod, or5_mod] at h6
  simp at h6

theorem embed_expand_exQ5_ne (v p : V) : embed (expand (exQ5 v p)) ≠ exQ5 v p := by
  intro h
  rw [expand_exQ5, embed_neg] at h
  have h6 := congrArg (· % 6) h
  simp only [neg5_mod, exQ5_mod] at h6
  simp at h6

end PropSnd.Five
