import PropSnd.Hilbert.SimulSubst
import PropSnd.Hilbert.Standard3

/-!
# Round 4: full simultaneous REG and `REG_{∧=}`

This file is new in round 4. Theorem 4.1 (round 3, `Object.theorem_4_1`) assumes no
regularity principle, and nothing here changes its theories. This file formalizes
separate results that take full simultaneous REG as an *explicit* premise.

**Full simultaneous REG** (`Reg T`, object sentence `regSentence`): for every matrix
code `f`, every internal list `xs` of pairwise distinct variables and all internal
lists `ts, ts'` of closed terms of the same length with `val(ts_i) = val(ts'_i)` for
all `i`, if `f[ts/xs]` and `f[ts'/xs]` are sentences then
`T(f[ts/xs]) ↔ T(f[ts'/xs])`. The lists may have nonstandard length; the
substitution is the internal simultaneous substitution of `Hilbert/SimulSubst.lean`.

* `REq_of_Reg`: full simultaneous REG implies `REG_{∧=}` (display (poly-Req)), by one
  REG instance on the matrix `H_m` and the code identity `H_m(s⃗,r) = L(s⃗,r)`.
* `CTtermREG = CT⁻_term + Snd + REG` proves `REG_{∧=}`, hence every theorem of
  `CT⁻_term + Snd + REG_{∧=}` and, by Theorem 4.1, every theorem of `CT_{0,term}`
  (`CT0term_le_CTtermREG`); the same for the nonvacuous clauses
  (`CT0termNV_le_CTtermREGNV`). This is not the paper's direct argument of the
  paragraph "Full regularity" (the matrix `K_σ`); it goes through `REG_{∧=}`.
* The expanded standard model satisfies REG (`stdT_reg`), so both theories are
  consistent.
-/

namespace PropSnd.Hilbert.Simul
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code Poly

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Full simultaneous REG for `T`, at the model level. -/
def Reg (T : V → Prop) : Prop :=
  ∀ f xs ts ts' : V, DistinctUpTo (len xs) xs → len ts = len xs → len ts' = len xs →
    (∀ i < len xs, Code.ClosedTerm (nth ts i) ∧ Code.ClosedTerm (nth ts' i) ∧
      value (nth ts i) = value (nth ts' i)) →
    Sent (simul xs ts f) → Sent (simul xs ts' f) →
    (T (simul xs ts f) ↔ T (simul xs ts' f))

/-- Full simultaneous REG implies `REG_{∧=}`, for every predicate. -/
theorem REq_of_Reg {T : V → Prop} (reg : Reg T) : REq T := by
  intro s s' r r' hm hl hs hs' hr hr' hv hrv
  have hm' : 0 < len s' := hl ▸ hm
  have hs'' : ∀ i < len s', Code.ClosedTerm (nth s' i) := fun i hi => hs' i (hl ▸ hi)
  have e1 := simul_H hm hs hr
  have e2 := simul_H hm' hs'' hr'
  rw [hl] at e2
  rw [← e1, ← e2]
  have hts : ∀ (u c : V), len u = len s → ∀ i < len s + 1,
      nth (concat u c) i = if i < len s then nth u i else c := by
    intro u c hu i hi
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
    · rw [if_pos l, concat_nth_lt _ _ (hu ▸ l)]
    · rw [if_neg (_root_.lt_irrefl _), concat_nth_len' _ _ hu]
  refine reg _ _ _ _ (fun i hi j hj e => ?_) ?_ ?_ (fun i hi => ?_) ?_ ?_
  · rw [len_idList] at hi hj
    rwa [nth_idList hi, nth_idList hj] at e
  · simp
  · simp [hl]
  · rw [len_idList] at hi
    rw [hts s r rfl i hi, hts s' r' hl i hi]
    split
    · exact ⟨hs i ‹_›, hs' i ‹_›, hv i ‹_›⟩
    · exact ⟨hr, hr', hrv⟩
  · rw [e1]; exact sent_Lc hs hr
  · rw [e2]; exact sent_Lc hs'' hr'

/-! ### Commutation with a fresh closed substitution -/

/-- A closed substitution for a variable outside the list commutes with the
simultaneous substitution of closed terms. -/
theorem replace_simul_comm {x c : V} (hc : Code.ClosedTerm c) (xs ts f n : V) :
    (∀ i < n, nth xs i ≠ x) → (∀ i < n, Code.ClosedTerm (nth ts i)) →
      replace x c (simulUpTo n xs ts f) = simulUpTo n xs ts (replace x c f) := by
  induction n using paInd
  · unfold simulUpTo Code.ClosedTerm; arith_def
  case z => simp
  case step n ih =>
    intro hx hts
    rw [simulUpTo_succ, simulUpTo_succ, ← ih (fun i hi => hx i (lt_trans hi (by simp)))
      (fun i hi => hts i (lt_trans hi (by simp))),
      Subst.replace_comm (Ne.symm (hx n (by simp))) hc (hts n (by simp))]

end PropSnd.Hilbert.Simul

/-! ### The standard model satisfies REG -/

namespace PropSnd.Hilbert.Standard3
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open PropSnd.Hilbert.Standard PropSnd.Hilbert.Simul
open Code

/-- In `ℕ`, simultaneous substitutions of pairwise equal-valued closed terms for
distinct variables have the same truth value at every fuel. The induction is on the
(standard) length of the list, in the metatheory, as appropriate for the concrete
model `ℕ`. -/
theorem holds_simul_congr (xs ts ts' : ℕ) :
    ∀ n : ℕ, DistinctUpTo n xs → (∀ i < n, Code.ClosedTerm (nth ts i) ∧ Code.ClosedTerm (nth ts' i) ∧
      value (nth ts i) = value (nth ts' i)) →
      ∀ k f, Holds k (simulUpTo n xs ts f) ↔ Holds k (simulUpTo n xs ts' f) := by
  intro n
  induction n with
  | zero => intro _ _ k f; simp
  | succ n ih =>
    intro hd hc k f
    have hd' : DistinctUpTo n xs := fun a ha b hb => hd a (by omega) b (by omega)
    have hc' : ∀ i < n, Code.ClosedTerm (nth ts i) ∧ Code.ClosedTerm (nth ts' i) ∧
        value (nth ts i) = value (nth ts' i) := fun i hi => hc i (by omega)
    have fresh : ∀ i < n, nth xs i ≠ nth xs n := fun i hi e => by
      have := hd i (by omega) n (by omega) e; omega
    obtain ⟨c1, c2, cv⟩ := hc n (by omega)
    rw [simulUpTo_succ, simulUpTo_succ, holds_replace_congr c1 c2 cv k _ (nth xs n),
      replace_simul_comm c2 xs ts f n fresh (fun i hi => (hc' i hi).1),
      replace_simul_comm c2 xs ts' f n fresh (fun i hi => (hc' i hi).2.1)]
    exact ih hd' hc' k _

theorem depth_simul {k f : ℕ} (hk : Depth k f) (xs ts : ℕ) :
    ∀ n : ℕ, Depth k (simulUpTo n xs ts f) := by
  intro n
  induction n with
  | zero => simpa using hk
  | succ n ih => rw [simulUpTo_succ]; exact depth_replace _ _ ih

/-- The expanded standard model satisfies full simultaneous REG. -/
theorem stdT_reg : Reg StdT := by
  intro f xs ts ts' hd _ _ hc s1 s2
  obtain ⟨k, hk⟩ := depth_exists f
  simp only [simul] at s1 s2 ⊢
  rw [stdT_iff (depth_simul hk xs ts _), stdT_iff (depth_simul hk xs ts' _),
    holds_simul_congr xs ts ts' (len xs) hd hc]
  simp [s1, s2]

end PropSnd.Hilbert.Standard3

/-! ### The object-level REG sentence and the theories with REG -/

namespace PropSnd.Hilbert.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open Code Poly Simul

/-- `xs` lists pairwise distinct entries. -/
def distinctDef : Semisentence ℒₒᵣ 1 :=
  “xs. ∀ n, !lenDef n xs → ∀ i < n, ∀ j < n, ∀ a, !nthDef a xs i → ∀ b, !nthDef b xs j →
    a = b → i = j”

/-- The graph `g = f[ts/xs]` of the internal simultaneous substitution. -/
def simulGraph : Semisentence ℒₒᵣ 4 :=
  “g xs ts f. ∃ n, !lenDef n xs ∧ ∃ w, !pairDef w ts f ∧ !(ternaryApp simulProg) g n xs w”

/-- Full simultaneous REG. -/
def regSentence : Sentence L :=
  “∀ f xs ts ts' g g', !(lift distinctDef) xs → !(lift sameLenDef) ts xs →
    !(lift sameLenDef) ts' xs → !(lift closedListDef) ts → !(lift closedListDef) ts' →
    !(lift valPairDef) ts ts' → !(lift simulGraph) g xs ts f → !(lift simulGraph) g' xs ts' f →
    !(lift sentenceDef) g → !(lift sentenceDef) g' → (!tr g ↔ !tr g')”

/-- `CT⁻_term + Snd + REG`. -/
def CTtermREG : Theory L := CTtermMinus + {sndH} + {regSentence}
/-- The same with nonvacuous quantifier clauses. -/
def CTtermREGNV : Theory L := CTtermMinusNV + {sndH} + {regSentence}

section models
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

@[simp] theorem eval_distinctDef (v : Fin 1 → V) :
    Semiformula.Evalbm V v distinctDef ↔ DistinctUpTo (len (v 0)) (v 0) := by
  simp [distinctDef, DistinctUpTo]

@[simp] theorem eval_simulGraph (v : Fin 4 → V) :
    Semiformula.Evalbm V v simulGraph ↔ v 0 = simul (v 1) (v 2) (v 3) := by
  simp [simulGraph, simul, simulUpTo]

theorem models_regSentence : (expanded T).toStruc ⊧ regSentence ↔ Reg T := by
  letI expV := expanded T
  change V ⊧ₘ regSentence ↔ _
  simp [models_iff, expV, regSentence, Reg]
  constructor
  · intro h f xs ts ts' hd l1 l2 hc s1 s2
    exact h f xs ts ts' _ _ hd l1 l2 (fun i hi => (hc i (l1 ▸ hi)).1)
      (fun i hi => (hc i (l2 ▸ hi)).2.1) (fun i hi => (hc i (l1 ▸ hi)).2.2) rfl rfl s1 s2
  · intro h f xs ts ts' g g' hd l1 l2 c1 c2 hv e1 e2 s1 s2
    subst e1 e2
    exact h f xs ts ts' hd l1 l2
      (fun i hi => ⟨c1 i (l1 ▸ hi), c2 i (l2 ▸ hi), hv i (l1 ▸ hi)⟩) s1 s2

end models

theorem CTtermMinus_sub_REG : CTtermMinus ⊆ CTtermREG :=
  Set.subset_union_left.trans Set.subset_union_left
theorem CTtermMinusNV_sub_REGNV : CTtermMinusNV ⊆ CTtermREGNV :=
  Set.subset_union_left.trans Set.subset_union_left

/-- `CT⁻_term + Snd + REG ⊢ REG_{∧=}`. -/
theorem CTtermREG_proves_req : CTtermREG ⊢ reqSentence :=
  proveInTerm CTtermMinus_sub_REG _ fun _ _ _ _ _ _ hm => models_reqSentence.mpr <|
    REq_of_Reg (models_regSentence.mp (hm.models_set (Or.inr (Set.mem_singleton _))))

theorem CTtermREGNV_proves_req : CTtermREGNV ⊢ reqSentence :=
  proveInTermNV CTtermMinusNV_sub_REGNV _ fun _ _ _ _ _ _ hm => models_reqSentence.mpr <|
    REq_of_Reg (models_regSentence.mp (hm.models_set (Or.inr (Set.mem_singleton _))))

theorem CTtermR_le_CTtermREG : CTtermR ⪯ CTtermREG := by
  apply weakerThan_of_axioms
  rintro σ ((hσ | hσ) | hσ)
  · exact Entailment.by_axm _ (Or.inl (Or.inl hσ))
  · exact Entailment.by_axm _ (Or.inl (Or.inr hσ))
  · rw [Set.mem_singleton_iff.mp hσ]; exact CTtermREG_proves_req

theorem CTtermRNV_le_CTtermREGNV : CTtermRNV ⪯ CTtermREGNV := by
  apply weakerThan_of_axioms
  rintro σ ((hσ | hσ) | hσ)
  · exact Entailment.by_axm _ (Or.inl (Or.inl hσ))
  · exact Entailment.by_axm _ (Or.inl (Or.inr hσ))
  · rw [Set.mem_singleton_iff.mp hσ]; exact CTtermREGNV_proves_req

/-- Every theorem of `CT_{0,term}` is a theorem of `CT⁻_term + Snd + REG`
(the sufficiency direction of the paragraph "Full regularity"). -/
theorem CT0term_le_CTtermREG : CT0term ⪯ CTtermREG :=
  Entailment.WeakerThan.trans CTtermR_equiv_CT0term.symm.le CTtermR_le_CTtermREG

/-- The same with nonvacuous quantifier clauses in both theories. -/
theorem CT0termNV_le_CTtermREGNV : CT0termNV ⪯ CTtermREGNV :=
  Entailment.WeakerThan.trans CTtermRNV_equiv_CT0termNV.symm.le CTtermRNV_le_CTtermREGNV

end PropSnd.Hilbert.Object

/-! ### Consistency of the theories with REG -/

namespace PropSnd.Hilbert.Standard3
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open PropSnd.Hilbert.Standard PropSnd.Hilbert.Object PropSnd.Hilbert.Simul

theorem models_regAx : (expanded StdT).toStruc ⊧ regSentence := models_regSentence.mpr stdT_reg

private theorem models_one {σ : Sentence L} (h : (expanded StdT).toStruc ⊧ σ) :
    (expanded StdT).toStruc ⊧* ({σ} : Theory L) := by
  letI := expanded StdT
  change ℕ ⊧ₘ* ({σ} : Theory L)
  exact modelsTheory_iff.mpr fun hτ => by rw [Set.mem_singleton_iff.mp hτ]; exact h

theorem models_CTtermREG : (expanded StdT).toStruc ⊧* CTtermREG := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CTtermREG
  exact ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr
    ⟨models_CTtermMinus, models_one models_sndHAx⟩, models_one models_regAx⟩

theorem models_CTtermREGNV : (expanded StdT).toStruc ⊧* CTtermREGNV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CTtermREGNV
  exact ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr
    ⟨models_CTtermMinusNV, models_one models_sndHAx⟩, models_one models_regAx⟩

theorem consistent_CTtermREG : Entailment.Consistent CTtermREG :=
  consistent_of_satidfiable ⟨_, models_CTtermREG⟩
theorem consistent_CTtermREGNV : Entailment.Consistent CTtermREGNV :=
  consistent_of_satidfiable ⟨_, models_CTtermREGNV⟩

end PropSnd.Hilbert.Standard3
