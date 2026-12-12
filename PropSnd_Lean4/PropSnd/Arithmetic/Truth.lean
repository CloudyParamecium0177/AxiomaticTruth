import PropSnd.Arithmetic.Annotated
import PropSnd.Arithmetic.Value
import PropSnd.Realization

namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- No axiom on illegal truth arguments, no REG and no induction in the
expanded language. All argument and witness codes belong to the PA model. -/
structure TruthLaws (T : V → Prop) : Prop where
  atom : ∀ l r : V, Code.ClosedTerm l → Code.ClosedTerm r → (T (eqn l r) ↔ value l = value r)
  neg : ∀ f, Sent f → (T (Code.neg f) ↔ ¬ T f)
  and : ∀ f g, Sent f → Sent g → (T (Code.and f g) ↔ T f ∧ T g)
  allQ : ∀ v f, Sent (allQ v f) → (T (allQ v f) ↔ ∀ a, T (replace v (num a) f))
  propSnd : ∀ f, Sent f → (∃ w, AnnotatedProof w f) → T f

namespace TruthLaws
variable {T : V → Prop} (ct : TruthLaws T)
include ct

theorem impl {p q : V} (hp : Sent p) (hq : Sent q) : T (imp p q) ↔ (T p → T q) := by
  change T (Code.neg (Code.and p (Code.neg q))) ↔ _
  rw [ct.neg _ (sentAnd _ _ hp (sentNeg _ hq)), ct.and _ _ hp (sentNeg _ hq), ct.neg _ hq]
  tauto

theorem bicond {p q : V} (hp : Sent p) (hq : Sent q) : T (iffCode p q) ↔ (T p ↔ T q) := by
  rw [show iffCode p q = Code.and (imp p q) (imp q p) from rfl, ct.and _ _ (sentImp _ _ hp hq)
    (sentImp _ _ hq hp), ct.impl hp hq, ct.impl hq hp]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩

noncomputable def propositional : PropSnd.Realization.PropositionalTruth (Subtype (Sent (V := V))) where
  holds p := T p.val
  conj p q := ⟨Code.and p.val q.val,sentAnd _ _ p.property q.property⟩
  impl p q := ⟨imp p.val q.val,sentImp _ _ p.property q.property⟩
  bicond p q := ⟨iffCode p.val q.val,sentIff _ _ p.property q.property⟩
  holds_conj p q := ct.and _ _ p.property q.property
  holds_impl p q := ct.impl p.property q.property
  holds_bicond p q := ct.bicond p.property q.property

theorem anchors (b : V) : T (E b) := by
  apply (ct.and _ _ (sentZ _ _) (sentNeg _ (sentZ _ _))).mpr
  constructor
  · exact (ct.atom _ _ (num_closed _) (num_closed _)).mpr rfl
  · apply (ct.neg _ (sentZ _ _)).mpr
    intro h
    have e := (ct.atom _ _ (num_closed _) (num_closed _)).mp h
    simp only [val_num] at e
    exact (ne_of_gt (lt_add_of_pos_right b (factorial_pos b))) e

end TruthLaws

def Only (v f : V) := ∀ x r, x ≠ v → replace x r f = f

theorem only_neg {v f : V} (h : Only v f) : Only v (Code.neg f) := by
  intro x r hx; simp [h x r hx]
theorem sent_all {v f : V} (h : Only v f) : Sent (allQ v f) := by
  intro x r; by_cases e : v=x
  · simp [e]
  · simp [e, h x r (Ne.symm e)]
theorem sent_ex {v f : V} (h : Only v f) : Sent (exQ v f) := sentNeg _ (sent_all (only_neg h))

theorem TruthLaws.existential {T : V → Prop} (ct : TruthLaws T) {v f : V}
    (h : Only v f) (instClosed : ∀ a, Sent (replace v (num a) f)) :
    T (exQ v f) ↔ ∃ a, T (replace v (num a) f) := by
  unfold exQ
  rw [ct.neg _ (sent_all (only_neg h)), ct.allQ _ _ (sent_all (only_neg h))]
  simp only [Code.sub_neg, ct.neg _ (instClosed _), Classical.not_forall, Classical.not_not]

noncomputable def boundEq (t b : V) :=
  eqn (Code.add t (Code.succ (variableTerm 1))) (num b)
noncomputable def bound (t b : V) := exQ 1 (boundEq t b)
noncomputable def body (s : V) :=
  Code.and (bound (variableTerm 0) (len s)) (Mx s (variableTerm 0) (len s))

noncomputable def D (s : V) := (Program.selector .arg).eval s

@[simp] theorem interp_var (v : Program) (x : V) :
    (Program.varTerm v).eval x = variableTerm (v.eval x) := by simp [Program.varTerm,Program.tag,variableTerm]

theorem D_eq (s : V) : D s = if len s = 0 then Code.neg zeroEq else exQ 0 (body s) := by
  simp [D,Program.selector,Program.bound,Program.exQ,Program.allQ,Program.matrix,Program.addTerm,
    Program.succTerm,Program.tag,exQ,body,bound,boundEq,Code.add,Code.succ,Code.allQ,zeroEq,
    Program.neg,Program.conj,Code.neg,Code.and]

@[simp] theorem sub_ex (x r v f : V) :
    replace x r (exQ v f) = if v=x then exQ v f else exQ v (replace x r f) := by
  by_cases h : v=x <;> simp [exQ,h]

theorem sub_bound0 (a b : V) :
    replace 0 (num a) (bound (variableTerm 0) b) = bound (num a) b := by simp [bound,boundEq]
theorem bound_only (a b : V) : Only 1 (boundEq (num a) b) := by
  intro x r hx; simp [boundEq,hx.symm]
theorem bound_closed (a b : V) : Sent (bound (num a) b) := sent_ex (bound_only a b)
theorem sub_boundEq (a b j : V) :
    replace 1 (num j) (boundEq (num a) b) = eqn (Code.add (num a) (Code.succ (num j))) (num b) := by
  simp [boundEq]

theorem add_num_closed (a j : V) : Code.ClosedTerm (Code.add (num a) (Code.succ (num j))) := by
  intro x r; simp

theorem bound_correct {T : V → Prop} (ct : TruthLaws T) (a b : V) :
    T (bound (num a) b) ↔ a<b := by
  rw [bound, ct.existential (bound_only a b) (by intro j x r; rw [sub_boundEq]; simp)]
  simp only [sub_boundEq, ct.atom _ _ (add_num_closed _ _) (num_closed _), val_add,val_succ,val_num]
  constructor
  · rintro ⟨j, rfl⟩; simp
  · intro h
    obtain ⟨j,e⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr h)
    exact ⟨j, by simpa [add_assoc, add_comm j] using e.symm⟩

theorem body_only (s : V) (hs : SentSeq s) : Only 0 (body s) := by
  intro x r h
  by_cases e : (1:V)=x <;> simp [body,bound,boundEq,hs,h.symm,e]
theorem sub_body (s a : V) (hs : SentSeq s) :
    replace 0 (num a) (body s) = Code.and (bound (num a) (len s)) (Mx s (num a) (len s)) := by
  simp [body,hs,sub_bound0]
theorem sentD (s : V) (hs : SentSeq s) : Sent (D s) := by
  rw [D_eq]; split
  · exact sentNeg _ sentZeroEq
  · exact sent_ex (body_only s hs)

/-- Realization with its certificate argument discharged by the PA theorem's
model proof. All remaining hypotheses are primitive compositional clauses,
PropSnd, and the arithmetic sentence-sequence test. -/
theorem exactDisjunction {T : V → Prop} (ct : TruthLaws T) (s : V) (hs : SentSeq s) :
    T (D s) ↔ ∃ i < len s, T (nth s i) := by
  rw [D_eq]
  by_cases empty : len s=0
  · rw [if_pos empty]
    have t : T (zeroEq : V) := (ct.atom _ _ (by intro x r; simp) (by intro x r; simp)).mpr rfl
    simp [empty,ct.neg _ sentZeroEq,t]
  rw [if_neg empty]
  let C := ct.propositional
  apply PropSnd.Realization.exact_of_instance_proofs C (fun f => Pr f.val)
    (fun f h => ct.propSnd _ f.property (h.elim (fun _ hp => modelTranslate hp))) (fun i => i < len s)
    (fun i => ⟨bound (num i) (len s), bound_closed _ _⟩)
    (fun i => ⟨Mx s (num i) (len s),sentMx hs _ _⟩)
    (fun i => ⟨nth s i,sentEntry hs _⟩) ⟨E (len s),sentE _⟩
    ⟨exQ 0 (body s),sent_ex (body_only s hs)⟩ (ct.anchors _) (fun i => bound_correct ct i _)
  · have instClosed (a : V) : Sent (replace 0 (num a) (body s)) := by
      rw [sub_body _ _ hs]; exact sentAnd _ _ (bound_closed _ _) (sentMx hs _ _)
    simpa only [sub_body _ _ hs] using ct.existential (body_only s hs) instClosed
  · intro i hi
    simpa only [theta_eq _ _ hs] using modelCertificate s i hs hi

end PropSnd.Arithmetic
