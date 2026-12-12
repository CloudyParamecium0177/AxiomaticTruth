import PropSnd.Hilbert.Certificate
import PropSnd.Arithmetic.Restriction

/-!
# Round 2 (G1): compositional clauses and the outer disjunction for Hilbert Snd

`Clauses T` contains exactly the first four fields of the original `TruthLaws T`:
the value clause for closed equations and the Boolean clauses on sentences
(`AtomBool T`), and the numeral quantifier clause, vacuous quantification
included. It has no soundness field. `SndH` is Snd for the Hilbert calculus of `PropSnd.Hilbert.Calculus`, and
`PropRefH` is its version with an internal list of true sentence premises.

`exactDisjunctionH` is Proposition 2.2 (`eq:outer`) and display (2) of the core
proof, for the Hilbert calculus. Its proof is the original proof of
`exactDisjunction`. The only change is that soundness is now applied to the Hilbert
certificate `modelCertificateH`.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The value clause for closed equations and the Boolean clauses on sentence
codes, at the model level: an arbitrary predicate `T` on a model of PA. -/
structure AtomBool (T : V → Prop) : Prop where
  atom : ∀ l r : V, Code.ClosedTerm l → Code.ClosedTerm r → (T (eqn l r) ↔ value l = value r)
  neg : ∀ f, Sent f → (T (Code.neg f) ↔ ¬ T f)
  and : ∀ f g, Sent f → Sent g → (T (Code.and f g) ↔ T f ∧ T g)

/-- The clauses of `CT⁻_un` without typing (the theory `C` of the paper), at the
model level: `AtomBool` and the numeral clause for `∀` (vacuous quantification
included). -/
structure Clauses (T : V → Prop) : Prop extends AtomBool T where
  allQ : ∀ v f, Sent (allQ v f) → (T (allQ v f) ↔ ∀ a, T (replace v (num a) f))

theorem _root_.PropSnd.Arithmetic.TruthLaws.clauses {T : V → Prop} (ct : TruthLaws T) :
    Clauses T := ⟨⟨ct.atom, ct.neg, ct.and⟩, ct.allQ⟩

/-- Snd for the Hilbert calculus: every sentence with an internal proof from no
premises is true. -/
def SndH (T : V → Prop) : Prop := ∀ f, Sent f → HPr (0 : V) f → T f

/-- PropRef for the Hilbert calculus: for every internal list of true sentences,
every sentence provable from it is true. -/
def PropRefH (T : V → Prop) : Prop :=
  ∀ Γ f : V, SentSeq Γ → (∀ j < len Γ, T (nth Γ j)) → Sent f → HPr Γ f → T f

theorem PropRefH.sndH {T : V → Prop} (h : PropRefH T) : SndH T :=
  fun f sf pr => h 0 f (by intro i hi; simp at hi) (by intro i hi; simp at hi) sf pr

/-- The truth law (od) of the outer disjunction `D` of the project. -/
def OuterDisj (T : V → Prop) : Prop :=
  ∀ s, SentSeq s → (T (D s) ↔ ∃ i < len s, T (nth s i))

namespace AtomBool
variable {T : V → Prop} (cl : AtomBool T)
include cl

theorem impl {p q : V} (hp : Sent p) (hq : Sent q) : T (imp p q) ↔ (T p → T q) := by
  change T (Code.neg (Code.and p (Code.neg q))) ↔ _
  rw [cl.neg _ (sentAnd _ _ hp (sentNeg _ hq)), cl.and _ _ hp (sentNeg _ hq), cl.neg _ hq]
  tauto

theorem bicond {p q : V} (hp : Sent p) (hq : Sent q) : T (iffCode p q) ↔ (T p ↔ T q) := by
  rw [show iffCode p q = Code.and (imp p q) (imp q p) from rfl, cl.and _ _ (sentImp _ _ hp hq)
    (sentImp _ _ hq hp), cl.impl hp hq, cl.impl hq hp]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩

theorem disj {p q : V} (hp : Sent p) (hq : Sent q) :
    T (Code.or p q) ↔ T p ∨ T q := by
  change T (Code.neg (Code.and (Code.neg p) (Code.neg q))) ↔ _
  rw [cl.neg _ (sentAnd _ _ (sentNeg _ hp) (sentNeg _ hq)),cl.and _ _ (sentNeg _ hp) (sentNeg _ hq),
    cl.neg _ hp,cl.neg _ hq]
  tauto

noncomputable def propositional : PropSnd.Realization.PropositionalTruth (Subtype (Sent (V := V))) where
  holds p := T p.val
  conj p q := ⟨Code.and p.val q.val,sentAnd _ _ p.property q.property⟩
  impl p q := ⟨imp p.val q.val,sentImp _ _ p.property q.property⟩
  bicond p q := ⟨iffCode p.val q.val,sentIff _ _ p.property q.property⟩
  holds_conj p q := cl.and _ _ p.property q.property
  holds_impl p q := cl.impl p.property q.property
  holds_bicond p q := cl.bicond p.property q.property

theorem atomTrue : T (zeroEq : V) :=
  (cl.atom _ _ (by intro x r; simp) (by intro x r; simp)).mpr rfl

theorem anchors (b : V) : T (E b) := by
  apply (cl.and _ _ (sentZ _ _) (sentNeg _ (sentZ _ _))).mpr
  constructor
  · exact (cl.atom _ _ (num_closed _) (num_closed _)).mpr rfl
  · apply (cl.neg _ (sentZ _ _)).mpr
    intro h
    have e := (cl.atom _ _ (num_closed _) (num_closed _)).mp h
    simp only [val_num] at e
    exact (ne_of_gt (lt_add_of_pos_right b (factorial_pos b))) e

end AtomBool

namespace Clauses
variable {T : V → Prop} (cl : Clauses T)
include cl

theorem existential {v f : V}
    (h : Only v f) (instClosed : ∀ a, Sent (replace v (num a) f)) :
    T (exQ v f) ↔ ∃ a, T (replace v (num a) f) := by
  unfold exQ
  rw [cl.neg _ (sent_all (only_neg h)), cl.allQ _ _ (sent_all (only_neg h))]
  simp only [Code.sub_neg, cl.neg _ (instClosed _), Classical.not_forall, Classical.not_not]

theorem bound_correct (a b : V) : T (bound (num a) b) ↔ a<b := by
  rw [bound, cl.existential (bound_only a b) (by intro j x r; rw [sub_boundEq]; simp)]
  simp only [sub_boundEq, cl.atom _ _ (add_num_closed _ _) (num_closed _), val_add,val_succ,val_num]
  constructor
  · rintro ⟨j, rfl⟩; simp
  · intro h
    obtain ⟨j,e⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr h)
    exact ⟨j, by simpa [add_assoc, add_comm j] using e.symm⟩

end Clauses

/-- Proposition 2.2 (core proof, display (2)) for the Hilbert calculus: the
clauses and Hilbert Snd give the exact truth condition of the outer disjunction,
for every internal sentence list (of any, possibly nonstandard, length). -/
theorem exactDisjunctionH {T : V → Prop} (cl : Clauses T) (snd : SndH T) : OuterDisj T := by
  intro s hs
  rw [D_eq]
  by_cases empty : len s=0
  · rw [if_pos empty]
    simp [empty,cl.neg _ sentZeroEq,cl.atomTrue]
  rw [if_neg empty]
  let C := cl.propositional
  apply PropSnd.Realization.exact_of_instance_proofs C (fun f => HPr (0 : V) f.val)
    (fun f h => snd _ f.property h) (fun i => i < len s)
    (fun i => ⟨bound (num i) (len s), bound_closed _ _⟩)
    (fun i => ⟨Mx s (num i) (len s),sentMx hs _ _⟩)
    (fun i => ⟨nth s i,sentEntry hs _⟩) ⟨E (len s),sentE _⟩
    ⟨exQ 0 (body s),sent_ex (body_only s hs)⟩ (cl.anchors _) (fun i => cl.bound_correct i _)
  · have instClosed (a : V) : Sent (replace 0 (num a) (body s)) := by
      rw [sub_body _ _ hs]; exact sentAnd _ _ (bound_closed _ _) (sentMx hs _ _)
    simpa only [sub_body _ _ hs] using cl.existential (body_only s hs) instClosed
  · intro i hi
    simpa only [theta_eq _ _ hs] using modelCertificateH (Γ := (0 : V)) s i hs hi

end PropSnd.Hilbert
