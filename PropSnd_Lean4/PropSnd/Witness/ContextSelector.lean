import PropSnd.Witness.Generator
import PropSnd.Witness.ContextIteration
import PropSnd.Hilbert.MatrixFold

/-! The selected-value guard of Paper II §5.1. The internal list of values is
supplied by its closed numeral; the guard tests values but witnesses are still
literal term codes. -/
namespace PropSnd.Witness.ContextSelector
set_option maxHeartbeats 60000
set_option maxRecDepth 300
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open Code ContextIteration
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | n+3 => omega

def memberFormula : Semisentence ℒₒᵣ 3 :=
  “x e b. ∃ i < b, !nthDef x e i”

private theorem memberFormula_eval (x e b : V) :
    Semiformula.Evalbm V ![x,e,b] memberFormula ↔ ∃ i < b, x = nth e i := by
  simp [memberFormula]

def memberGuardP (t e b : Program) : Program :=
  qfP 1 ![t, .num e, .num b] memberFormula

noncomputable def memberGuard (t e b : V) : V :=
  qf 1 ![t,num e,num b] memberFormula

@[simp] theorem eval_memberGuardP (t e b : Program) (v : V) :
    (memberGuardP t e b).eval v = memberGuard (t.eval v) (e.eval v) (b.eval v) := by
  rw [memberGuardP, eval_qfP, memberGuard]
  congr 1
  funext i
  rcases three i with rfl | rfl | rfl <;> simp

theorem memberGuard_subst (t e b : V) :
    replace 0 t (memberGuard (variableTerm 0) e b) = memberGuard t e b := by
  unfold memberGuard
  rw [replace_qf_slot 1 (fun j => ?_)]
  · congr 1
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := three i
    rcases hi with rfl | rfl | rfl <;> simp
  · have hj : 0 < (bname 1 j : V) := by exact_mod_cast (show 0 < 1+j by omega)
    exact ne_of_lt hj

theorem memberGuard_closed {t : V} (ht : Code.ClosedTerm t) (e b : V) :
    Sent (memberGuard t e b) := by
  apply sent_qf
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := three i
  rcases hi with rfl | rfl | rfl
  · exact ht
  · exact num_closed _
  · exact num_closed _

theorem memberGuard_truth {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T)
    {t : V} (ht : Code.ClosedTerm t) (e b : V) :
    T (memberGuard t e b) ↔ ∃ i < b, value t = nth e i := by
  unfold memberGuard
  have h : ∀ i, Code.ClosedTerm (![t,num e,num b] i) := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := three i
    rcases hi with rfl | rfl | rfl
    · exact ht
    · exact num_closed _
    · exact num_closed _
  have he : (fun i => value (![t,num e,num b] i)) = ![value t,e,b] := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := three i
    rcases hi with rfl | rfl | rfl <;> simp
  rw [truth_qf wc cl 1 _ _ h, he, memberFormula_eval]

theorem memberGuard_only (e b : V) : Only 0 (memberGuard (variableTerm 0) e b) := by
  intro x r hx
  unfold memberGuard
  rw [replace_qf 1 x r _ memberFormula (fun _ _ _ i => ?_)]
  · congr 1
    funext i
    rcases three i with rfl | rfl | rfl <;> simp [Ne.symm hx]
  · rcases three i with rfl | rfl | rfl <;> simp [Ne.symm hx]

/-- The arithmetic guard is value-based, but literal uniqueness in W makes
its admissible witnesses precisely the chosen closed context iterates. -/
theorem selected_witness_iff {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T)
    (C u e b t : V) (ht : W t)
    (hv : ∀ i < b, value (iter 0 C i u) = nth e i)
    (unq : ∀ i < b, ∀ w, W w → value w = nth e i → w = iter 0 C i u) :
    T (memberGuard t e b) ↔ ∃ i < b, t = iter 0 C i u := by
  rw [memberGuard_truth wc cl (wc.closed t ht)]
  constructor
  · rintro ⟨i, hi, htV⟩
    exact ⟨i, hi, unq i hi t ht htV⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, hv i hi⟩

/-- Sound opening of the generalized existential selector. The input matrix
obligation is at literal designated-name instances only, not at arbitrary
same-valued closed terms. -/
theorem existential_selects {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T)
    (C u e b m : V) (hm : Only 0 m) (P : V → Prop)
    (admitted : ∀ i < b, W (iter 0 C i u))
    (hv : ∀ i < b, value (iter 0 C i u) = nth e i)
    (unq : ∀ i < b, ∀ w, W w → value w = nth e i → w = iter 0 C i u)
    (hMatrix : ∀ i < b, T (replace 0 (iter 0 C i u) m) ↔ P i) :
    T (Code.exQ 0 (Code.and (memberGuard (variableTerm 0) e b) m)) ↔ ∃ i < b, P i := by
  have legal : Sent (Code.exQ 0 (Code.and (memberGuard (variableTerm 0) e b) m)) :=
    sent_ex (fun x r hx => by simp [memberGuard_only e b x r hx, hm x r hx])
  rw [cl.truth_exQ wc legal]
  have hm' (t : V) (ht : W t) : Sent (replace 0 t m) :=
    Subst.sentInstanceTerm (sent_all hm) (wc.closed t ht)
  constructor
  · rintro ⟨t, ht, hw⟩
    rw [Code.sub_and, memberGuard_subst, cl.and _ _ (memberGuard_closed (wc.closed t ht) e b) (hm' t ht)] at hw
    obtain ⟨i, hi, rfl⟩ := (selected_witness_iff wc cl C u e b t ht hv unq).mp hw.1
    exact ⟨i, hi, (hMatrix i hi).mp hw.2⟩
  · rintro ⟨i, hi, hP⟩
    let t := iter 0 C i u
    have ht : W t := admitted i hi
    refine ⟨t, ht, ?_⟩
    rw [Code.sub_and, memberGuard_subst, cl.and _ _ (memberGuard_closed (wc.closed t ht) e b) (hm' t ht)]
    exact ⟨(selected_witness_iff wc cl C u e b t ht hv unq).mpr ⟨i, hi, rfl⟩, (hMatrix i hi).mpr hP⟩
/-- The term-context endpoints used to certify off-diagonal rows. -/
noncomputable def contextAnchors (C u b : V) : V :=
  let a := iter 0 C b u
  let q := iter 0 C (b+factorial b) u
  Code.and (eqn a a) (Code.neg (eqn q a))

private theorem anchors_correct {T : V → Prop} (cl : AtomBool T)
    (C u b : V) (hc : OnlyVariable 0 C) (hu : Code.ClosedTerm u)
    (ends : value (iter 0 C b u) ≠ value (iter 0 C (b+factorial b) u)) :
    Sent (contextAnchors C u b) ∧ T (contextAnchors C u b) := by
  let a := iter 0 C b u
  let q := iter 0 C (b+factorial b) u
  have ha : Code.ClosedTerm a := closed_iter _ _ _ hc hu _
  have hq : Code.ClosedTerm q := closed_iter _ _ _ hc hu _
  have saa : Sent (eqn a a) := by intro x r; simp [ha x r]
  have sqa : Sent (eqn q a) := by intro x r; simp [ha x r, hq x r]
  refine ⟨sentAnd _ _ saa (sentNeg _ sqa), ?_⟩
  change T (Code.and (eqn a a) (Code.neg (eqn q a)))
  rw [cl.and _ _ saa (sentNeg _ sqa), cl.atom _ _ ha ha, cl.neg _ sqa, cl.atom _ _ hq ha]
  exact ⟨rfl, Ne.symm ends⟩

/-- Given the local proof obligations for the rows, the guarded literal
context selector has the exact outer-disjunction law on the original truth
predicate. Every matrix proof is taken from the internal Hilbert calculus;
all actual W-terms are considered when opening the existential. -/
theorem instance_outer {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T) (snd : SndH T)
    (R R' : Program) (p C u e s : V) (prm : V → V)
    (hc : OnlyVariable 0 C) (hu : Code.ClosedTerm u)
    (ends : value (iter 0 C (len s) u) ≠ value (iter 0 C (len s+factorial (len s)) u))
    (hs : SentSeq s) (hm : Only 0 (MatrixFold.matrix R p (len s)))
    (admitted : ∀ i < len s, W (iter 0 C i u))
    (hv : ∀ i < len s, value (iter 0 C i u) = nth e i)
    (unq : ∀ i < len s, ∀ w, W w → value w = nth e i → w = iter 0 C i u)
    (subRow : ∀ a < len s, ∀ j < len s,
      replace 0 (iter 0 C a u) (MatrixFold.row R p j) = MatrixFold.row R' (prm a) j)
    (rows : ∀ a < len s, ∀ j < len s, Sent (MatrixFold.row R' (prm a) j))
    (branches : ∀ a < len s, ∀ j < len s,
      HPr (0 : V) (imp (Code.and (contextAnchors C u (len s)) (MatrixFold.row R' (prm a) j)) (nth s a)))
    (diag : ∀ a < len s, HPr (0 : V) (imp (nth s a) (MatrixFold.row R' (prm a) a))) :
    T (Code.exQ 0 (Code.and (memberGuard (variableTerm 0) e (len s)) (MatrixFold.matrix R p (len s)))) ↔
      ∃ i < len s, T (nth s i) := by
  apply existential_selects wc cl C u e (len s) _ hm _ admitted hv unq
  intro a ha
  rw [MatrixFold.matrix_replace R R' p (prm a) 0 _ _ (subRow a ha) _ le_rfl]
  obtain ⟨se, he⟩ := anchors_correct cl.toAtomBool C u (len s) hc hu ends
  have sc : Sent (nth s a) := sentEntry hs a
  have sm := MatrixFold.matrixSent R' (prm a) (len s) (rows a ha) (len s) le_rfl
  have h := MatrixFold.instance_certificate R' (prm a) (len s) a _ _ ha se sc
    (rows a ha) (branches a ha) (diag a ha)
  exact (cl.toAtomBool.bicond sm sc).mp ((cl.toAtomBool.impl se (sentIff _ _ sm sc)).mp
    (snd _ (sentImp _ _ se (sentIff _ _ sm sc)) h) he)
end PropSnd.Witness.ContextSelector
