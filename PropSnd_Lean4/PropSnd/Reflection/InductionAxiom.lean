import PropSnd.Witness.Interpretation
import PropSnd.Witness.SimulBinder

/-! Numeral CT₀ validates the (closed, single induction variable) internal PA
induction axioms. The arithmetic matrix itself may be nonstandard. -/
namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private lt_succT lt_addL lt_addR lt_mulL lt_mulR lt_negF lt_andL lt_andR lt_allQF
  from PropSnd.Hilbert.ClosedSubst

/-- Composition at the same named variable, with the project's literal substitution.
Only the instance with inner term S(v) is needed below. -/
theorem compose_term (v r t : V) : ∀ u : V,
    replaceTerm v r (replaceTerm v t u) = replaceTerm v (replaceTerm v r t) u := by
  apply paStrong
  · arith_def
  intro u ih
  rcases termCases u with rfl | ⟨y,rfl⟩ | ⟨u,rfl⟩ | ⟨u,w,rfl⟩ | ⟨u,w,rfl⟩
  · simp
  · by_cases h : y = v <;> simp [h]
  · simp [ih u (lt_succT u)]
  · simp [ih u (lt_addL u w), ih w (lt_addR u w)]
  · simp [ih u (lt_mulL u w), ih w (lt_mulR u w)]

theorem compose_formula (v r t : V) : ∀ f : V,
    replace v r (replace v t f) = replace v (replaceTerm v r t) f := by
  apply paStrong
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨a,b,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨y,p,rfl⟩
  · simp [compose_term]
  · simp [ih p (lt_negF p)]
  · simp [ih p (lt_andL p q), ih q (lt_andR p q)]
  · by_cases h : y = v <;> simp [h, ih p (lt_allQF y p)]

/-- The PA induction formula (f(0) ∧ ∀v(f(v) → f(Sv))) → ∀v f(v). -/
noncomputable def indCode (v f : V) :=
  Code.imp (Code.and (replace v 0 f)
    (allQ v (Code.imp f (replace v (succ (variableTerm v)) f)))) (allQ v f)

/-- `u[t/v][s/x] = u[s/x][t/v]` when the two replacements leave each other fixed (terms). -/
theorem commute_term {x v s t : V} (hxv : x ≠ v) (hs : replaceTerm v t s = s) (ht : replaceTerm x s t = t) :
    ∀ u, replaceTerm x s (replaceTerm v t u) = replaceTerm v t (replaceTerm x s u) := by
  apply paStrong
  · arith_def
  intro u ih
  rcases termCases u with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp
  · by_cases e1 : y = v
    · subst e1; simp [Ne.symm hxv, ht]
    · by_cases e2 : y = x
      · subst e2; simp [hxv, hs]
      · simp [e1, e2]
  · simp [ih u (lt_succT u)]
  · simp [ih u (lt_addL u w), ih w (lt_addR u w)]
  · simp [ih u (lt_mulL u w), ih w (lt_mulR u w)]

/-- `θ[t/v][s/x] = θ[s/x][t/v]` when the two replacements leave each other fixed. -/
theorem commute_formula {x v s t : V} (hxv : x ≠ v) (hs : replaceTerm v t s = s) (ht : replaceTerm x s t = t) :
    ∀ p, replace x s (replace v t p) = replace v t (replace x s p) := by
  apply paStrong
  · arith_def
  intro p ih
  rcases formulaCases p with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · simp [commute_term hxv hs ht]
  · simp [ih p (lt_negF p)]
  · simp [ih p (lt_andL p q), ih q (lt_andR p q)]
  · by_cases e1 : y = v
    · subst e1; simp [Ne.symm hxv]
    · by_cases e2 : y = x
      · subst e2; simp [hxv]
      · simp [e1, e2, ih p (lt_allQF y p)]

/-- A legal one-variable matrix gives a closed induction axiom. -/
theorem indCode_legal {v f : V} (h : Sent (allQ v f)) : Sent (indCode v f) := by
  have only : Only v f := by
    intro x r hne
    have eq := h x r
    rw [sub_allQ, if_neg (Ne.symm hne)] at eq
    exact (allQ_inj eq).2
  have stepOnly : Only v (Code.imp f (replace v (succ (variableTerm v)) f)) := by
    intro x r hne
    rw [sub_imp, only x r hne]
    congr 1
    by_contra hn
    apply ((freeIn_iff_zero _ _).mp ⟨r, hn⟩)
    rw [commute_formula hne (sub_zero _ _) (by simp [Ne.symm hne]), only x 0 hne]
  exact sentImp _ _ (sentAnd _ _ (Subst.sentInstanceTerm h (fun _ _ => sub_zero _ _))
    (sent_all stepOnly)) h

/-- Internal substitution is a pure arithmetic function with v and f as parameters.
Induction on its truth values follows by definable pullback of bounded induction. -/
theorem instance_induction {T : V → Prop} (ind : IDelta0 T) (v f : V)
    (z : T (replace v (num 0) f))
    (s : ∀ x, T (replace v (num x) f) → T (replace v (num (x+1)) f)) :
    ∀ x, T (replace v (num x) f) := by
  let h (x : V) := replace v (num x) f
  haveI : Language.DefinableFunction₁ ℒₒᵣ h := by unfold h; arith_def
  have hi : IDelta0 (fun x => T (h x)) := idelta0_transfer h (fun _ => Iff.rfl) ind
  let atom : BFormula 1 := .truth (.var 0)
  have read (x : V) : atom.holdsRaw (fun y => T (h y)) (adjoin x (packV ![])) ↔ T (h x) := by
    simp [atom, BFormula.holdsRaw, BTerm.val, BTerm.compile, Program.constant]
  exact fun x => (read x).mp <| hi 0 atom ![] ((read 0).mpr z)
    (fun i ih => (read _).mpr (s i ((read _).mp ih))) x

theorem truth_indCode {T : V → Prop} (cl : Clauses T) (ind : IDelta0 T) {v f : V}
    (legal : Sent (indCode v f)) : T (indCode v f) := by
  obtain ⟨hleft, hright⟩ := (sent_imp_iff _ _).mp legal
  obtain ⟨hz, hstep⟩ := (sent_and_iff _ _).mp hleft
  apply (cl.impl hleft hright).mpr
  intro h
  obtain ⟨base, step⟩ := (cl.and _ _ hz hstep).mp h
  apply (cl.allQ _ _ hright).mpr
  apply instance_induction ind v f
  · simpa [num, shift] using base
  · intro x
    have th := (cl.allQ _ _ hstep).mp step x
    have leg := sentInstance hstep x
    rw [sub_imp, compose_formula] at th leg
    obtain ⟨l,r⟩ := (sent_imp_iff _ _).mp leg
    simpa [num] using (cl.impl l r).mp th

def indProgram : Program :=
  let v := Program.fst .arg
  let f := Program.snd .arg
  .imp (.conj (.replace v .zero f) (.allQ v (.imp f (.replace v (.succTerm (.varTerm v)) f)))) (.allQ v f)

private def binderProgram := Program.allQ (.fst .arg) (.snd .arg)

def legalInduction : Sentence ℒₒᵣ :=
  “∀ v f c e, !(binaryApp binderProgram) c v f → !sentenceDef c →
     !(binaryApp indProgram) e v f → !sentenceDef e”

theorem PA_proves_legalInduction : 𝗣𝗔 ⊢ legalInduction := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simp [legalInduction, models_iff, binderProgram, indProgram, Program.allQ, Program.tag]
  rintro v f _ _ rfl h rfl
  exact indCode_legal (v := v) (f := f) h

def indTruth : Sentence L :=
  “∀ v f e, !(lift (binaryApp indProgram)) e v f → !(lift sentenceDef) e → !tr e”

theorem CT0_proves_indTruth : CT0 ⊢ indTruth := by
  apply proveIn Cbase_sub_CT0
  intro M _ _ T cl hm
  letI expV := expanded T
  have ind := (models_inductionRaw_iff (T := T)).mp (ModelsTheory.of_ss hm (fun _ h => Or.inr h))
  change M ⊧ₘ indTruth
  simp [indTruth, models_iff, expV]
  intro v f
  simpa [indProgram, indCode, Program.allQ, Program.tag, Code.allQ] using
    truth_indCode cl ind (v := v) (f := f)

end PropSnd.Reflection
