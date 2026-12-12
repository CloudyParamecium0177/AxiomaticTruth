import PropSnd.Arithmetic.Annotated
import PropSnd.Arithmetic.Checks

/-! A bounded checker for annotated textbook LK, and the PA-provably
terminating algorithm that searches for its least accepted certificate. -/
namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Program
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

namespace Checker

private def consHead (s : Program) := fst (minus s one)
private def consTail (s : Program) := snd (minus s one)

private def parents (p i t refs : Program) : List Program → Program
  | [] => testEq refs zero
  | f :: fs =>
    let j := consHead refs
    condEq refs zero zero (testAnd (testLt j i)
      (testAnd (testEq (entry p j) (call f t)) (parents p i t (consTail refs) fs)))

private theorem parentsPass (p i t refs : Program) (fs : List Program) (v : V) :
    (parents p i t refs fs).eval v=1 ↔ Parents (p.eval v) (i.eval v) (t.eval v) fs (refs.eval v) := by
  induction fs generalizing refs with
  | nil => simp [parents,Parents]
  | cons f fs ih =>
    rcases nil_or_adjoin (refs.eval v) with e|⟨j,rs,e⟩
    · simp [parents,Parents,e]
    · simp only [parents,eval_condEq,eval_zero,e,adjoin_ne_zero,if_false,andPass,ltPass,eqPass,eval_entry,eval_call,ih]
      simp [Parents,consHead,consTail,e,adjoin_def]

private def matchRules (p i k t refs : Program) : List Rule → Program
  | [] => zero
  | r :: rs => condEq k zero
      (testAnd (testEq (entry p i) (call r.conclusion t)) (parents p i t refs r.premises))
      (matchRules p i (minus k one) t refs rs)

private theorem matchPass (p i k t refs : Program) (rs : List Rule) (v : V) :
    (matchRules p i k t refs rs).eval v=1 ↔ Matches (p.eval v) (i.eval v) (t.eval v) (refs.eval v) rs (k.eval v) := by
  induction rs generalizing k with
  | nil => simp [matchRules,Matches]
  | cons r rs ih =>
    rcases zero_or_succ (k.eval v) with e|⟨j,e⟩
    · simp [matchRules,Matches,e,parentsPass]
    · simp [matchRules,Matches,e,ih]

private def line (p i a : Program) :=
  matchRules p i (fst a) (fst (snd a)) (snd (snd a)) lkRules

private theorem linePass (p i a : Program) (v : V) :
    (line p i a).eval v=1 ↔ Annotation (p.eval v) (i.eval v) (a.eval v) := by
  simp only [line,matchPass,eval_fst,eval_snd,Annotation]
  constructor
  · intro h; exact ⟨_,_,_,by simp,h⟩
  · rintro ⟨k,t,refs,e,h⟩; simpa [e] using h

private def bit (x s : Program) := testEq (ins x s) s

private theorem bitPass (x s : Program) (v : V) : (bit x s).eval v=1 ↔ x.eval v ∈ s.eval v := by
  simp only [bit,eqPass,eval_ins]
  exact ⟨fun h => h ▸ mem_insert _ _,insert_eq_self_of_mem⟩

private def checkSide (s : Program) :=
  allBelow (condEq (bit (fst arg) (snd arg)) one (call sentenceTest (fst arg)) one) s s

private theorem sidePass (s : Program) (v : V) :
    (checkSide s).eval v=1 ↔ ∀ x ∈ s.eval v, Code.Sent x := by
  have atBit (x a : V) : (condEq (bit (fst arg) (snd arg)) one (call sentenceTest (fst arg)) one).eval
      ⟪x,a⟫=1 ↔ (x ∈ a → Code.Sent x) := by
    have be : (bit (fst arg) (snd arg)).eval ⟪x,a⟫=1 ↔ x ∈ a := by simp [bitPass]
    by_cases hx : x∈a <;> simp [be,hx]
  simp only [checkSide,allPass,atBit]
  exact ⟨fun h x hx => h x (lt_of_mem hx) hx,fun h x _ hx => h x hx⟩

private def healthy (q : Program) := testAnd (checkSide (fst q)) (checkSide (snd q))

private theorem healthyPass (q : Program) (v : V) :
    (healthy q).eval v=1 ↔ Healthy Code.Sent (q.eval v) := by
  simp only [healthy,andPass,sidePass,eval_fst,eval_snd,Healthy]
  constructor
  · rintro ⟨hl,hr⟩ x (hx|hx)
    · exact hl x hx
    · exact hr x hx
  · intro h; exact ⟨fun x hx => h x (Or.inl hx),fun x hx => h x (Or.inr hx)⟩

private def rows : Program :=
  let i := fst arg
  let p := fst (snd arg)
  let a := snd (snd arg)
  testAnd (healthy (entry p i)) (line p i (entry a i))

private theorem rowsPass (i p a : V) :
    rows.eval ⟪i,⟪p,a⟫⟫=1 ↔ Healthy Code.Sent (nth p i) ∧ Annotation p i (nth a i) := by
  simp [rows,healthyPass,linePass]

private def endTest (p q : Program) :=
  condEq (length p) zero zero (testEq (entry p (minus (length p) one)) q)

private theorem endPass (p q : Program) (v : V) : (endTest p q).eval v=1 ↔ Ends (p.eval v) (q.eval v) := by
  rcases zero_or_succ (len (p.eval v)) with e|⟨j,e⟩ <;> simp [endTest,Ends,e]

/-- Input is ⟪w,f⟫, where w is a pair of a sequent vector and its annotations. -/
def verify : Program :=
  let w := fst arg
  let f := snd arg
  let p := fst w
  testAnd (testEq (length p) (length (snd w)))
    (testAnd (allBelow rows (length p) w) (endTest p (pair zero (ins f zero))))

theorem accepts (w f : V) : verify.eval ⟪w,f⟫=1 ↔ AnnotatedProof w f := by
  let p := π₁ w
  let a := π₂ w
  have eq : w=⟪p,a⟫ := by simp [p,a]
  rw [eq]
  simp [verify,rowsPass,endPass,AnnotatedProof]

end Checker

/-- The graph of unbounded minimization of a primitive recursive test,
after computing the formula. The harmless default on invalid inputs is 0. -/
def leastProofDef : Semisentence ℒₒᵣ 2 :=
  “w f. !(binaryApp Checker.verify) 1 w f ∧ ∀ u < w, ¬!(binaryApp Checker.verify) 1 u f”

def generatorDef : Semisentence ℒₒᵣ 3 :=
  “w s a. ∃ n, !lenDef n s ∧
    ((¬(!sentenceSeqDef s ∧ a<n) ∧ w=0) ∨
     ((!sentenceSeqDef s ∧ a<n) ∧ ∃ f, !(binaryApp thetaProg) f s a ∧ !leastProofDef w f))”

def generatorSentence : Sentence ℒₒᵣ :=
  “∀ s a, ∃ w, !generatorDef w s a ∧ (∀ u, !generatorDef u s a → u=w) ∧
    (!sentenceSeqDef s → ∀ n, !lenDef n s → a<n →
      ∃ f, !(binaryApp thetaProg) f s a ∧ !annotatedProofDef w f)”

private theorem leastOfDef {P : V → Prop} (hP : Language.DefinablePred ℒₒᵣ P)
    (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j<i, ¬P j := by
  letI := hP
  by_contra! nh
  have all : ∀ i, ¬P i := paStrong (by arith_def) (fun i ih hi => by
    obtain ⟨j,lt,hj⟩ := nh i hi
    exact ih j lt hj)
  exact h.elim (fun i hi => all i hi)

@[simp] theorem eval_leastProof (v : Fin 2 → V) :
    Semiformula.Evalbm V v leastProofDef ↔
      AnnotatedProof (v 0) (v 1) ∧ ∀ u<v 0, ¬AnnotatedProof u (v 1) := by
  simp [leastProofDef,eq_comm (a := (1:V)),Checker.accepts]

private def Least (w f : V) := AnnotatedProof w f ∧ ∀ u<w, ¬AnnotatedProof u f

@[simp] private theorem eval_generator (v : Fin 3 → V) :
    Semiformula.Evalbm V v generatorDef ↔
      (¬(SentSeq (v 1) ∧ v 2 < len (v 1)) ∧ v 0 = 0) ∨
      ((SentSeq (v 1) ∧ v 2 < len (v 1)) ∧ Least (v 0) (Code.Θ (v 1) (v 2))) := by
  simp [generatorDef,Least,Code.Θ]
  tauto
  
theorem generator_valid (w s a : V) (hs : SentSeq s) (ha : a<len s) :
    Semiformula.Evalbm V ![w,s,a] generatorDef ↔
      AnnotatedProof w (Code.Θ s a) ∧ ∀ j<w, ¬AnnotatedProof j (Code.Θ s a) := by
  simp [hs,ha,Least]

theorem generator_invalid (w s a : V) (h : ¬(SentSeq s ∧ a<len s)) :
    Semiformula.Evalbm V ![w,s,a] generatorDef ↔ w=0 := by
  rw [eval_generator]
  change (¬(SentSeq s ∧ a<len s) ∧ w=0 ∨ (SentSeq s ∧ a<len s) ∧ _) ↔ _
  simp [h]

private theorem leastUnique {w u f : V} (a : Least w f) (b : Least u f) : u=w := by
  rcases lt_trichotomy u w with lt|eq|gt
  · exact (a.2 u lt b.1).elim
  · exact eq
  · exact (b.2 w gt a.1).elim

theorem paGenerator : 𝗣𝗔 ⊢ generatorSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simp [generatorSentence,models_iff]
  intro s a
  by_cases good : SentSeq s ∧ a<len s
  · obtain ⟨p,hp⟩ := modelCertificate s a good.1 good.2
    obtain ⟨w,hw⟩ := modelTranslate hp
    have ar : Language.DefinablePred ℒₒᵣ (fun u : M => Checker.verify.eval ⟪u,Code.Θ s a⟫=1) := by
      generalize Code.Θ s a = f; arith_def
    obtain ⟨u,hu,hmin⟩ := leastOfDef ar ⟨w,(Checker.accepts ..).mpr hw⟩
    have hu' : Least u (Code.Θ s a) := ⟨(Checker.accepts ..).mp hu,fun j lt hj => hmin j lt ((Checker.accepts ..).mpr hj)⟩
    simp [good.1,good.2,not_le_of_gt good.2]
    exact ⟨u,hu',fun j hj => leastUnique hu' hj,hu'.1⟩
  · by_cases hs : SentSeq s
    · have ha : ¬ a<len s := fun h => good ⟨hs,h⟩
      simp [hs,ha,le_of_not_gt ha]
    · simp [hs]

end PropSnd.Arithmetic
