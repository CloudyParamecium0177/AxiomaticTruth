import PropSnd.Arithmetic.Certificate

/-! A conventional annotated presentation of propositional LK. The proof
contains one sequent vector and a parallel vector of annotations. Each
annotation specifies a rule by its numeric opcode, its instance, and a
vector of earlier line numbers in premise order. -/
namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

private def parentsDef : List Program → Semisentence ℒₒᵣ 4
  | [] => “p i t refs. refs = 0”
  | f :: fs => “p i t refs. ∃ j rest, !adjoinDef refs j rest ∧ j < i ∧
      (∃ q, !nthDef q p j ∧ !f.graph q t) ∧ !(parentsDef fs) p i t rest”

private def matchDef : List Rule → Semisentence ℒₒᵣ 5
  | [] => ⊥
  | r :: rs => “p i k t refs.
      (k = 0 ∧ (∃ q, !nthDef q p i ∧ !r.conclusion.graph q t) ∧ !(parentsDef r.premises) p i t refs) ∨
      ∃ j, k = j+1 ∧ !(matchDef rs) p i j t refs”

def annotationDef : Semisentence ℒₒᵣ 3 :=
  “p i a. ∃ k u t refs, !pairDef a k u ∧ !pairDef u t refs ∧ !(matchDef lkRules) p i k t refs”

/-- An ordinary annotated LK derivation of the sequent ∅ ⇒ {f}. -/
def annotatedProofDef : Semisentence ℒₒᵣ 2 :=
  “w f. ∃ p a n, !pairDef w p a ∧ !lenDef n p ∧ !lenDef n a ∧
    (∀ i < n, ∀ q c, !nthDef q p i → !nthDef c a i → !healthyDef q ∧ !annotationDef p i c) ∧
    ∃ r q, !insertDef r f 0 ∧ !pairDef q 0 r ∧ !endsDef p q”

def translationSentence : Sentence ℒₒᵣ :=
  “∀ p f, !proofDef p f → ∃ w, !annotatedProofDef w f”

def annotatedCertificateSentence : Sentence ℒₒᵣ :=
  “∀ s a, !sentenceSeqDef s → ∀ n, !lenDef n s → a < n →
    ∃ f w, !(binaryApp thetaProg) f s a ∧ !annotatedProofDef w f”

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def Parents (p i t : V) : List Program → V → Prop
  | [], refs => refs = 0
  | f :: fs, refs => ∃ j rest, refs = adjoin j rest ∧ j < i ∧
      nth p j = f.eval t ∧ Parents p i t fs rest

def Matches (p i t refs : V) : List Rule → V → Prop
  | [], _ => False
  | r :: rs, k => (k = 0 ∧ nth p i = r.conclusion.eval t ∧ Parents p i t r.premises refs) ∨
      ∃ j, k = j+1 ∧ Matches p i t refs rs j

def Annotation (p i a : V) : Prop :=
  ∃ k t refs, a = ⟪k,⟪t,refs⟫⟫ ∧ Matches p i t refs lkRules k

def AnnotatedProof (w f : V) : Prop :=
  ∃ p a, w = ⟪p,a⟫ ∧ len p = len a ∧
    (∀ i < len p, Healthy Code.Sent (nth p i) ∧ Annotation p i (nth a i)) ∧
    Ends p ⟪(0:V), insert f (0:V)⟫

private theorem eval_parents (fs : List Program) (v : Fin 4 → V) :
    Semiformula.Evalbm V v (parentsDef fs) ↔ Parents (v 0) (v 1) (v 2) fs (v 3) := by
  induction fs generalizing v with
  | nil => simp [parentsDef,Parents]
  | cons f fs ih => simp [parentsDef,Parents,(Program.impl (V := V) f).spec.iff,ih]

private theorem eval_matches (rs : List Rule) (v : Fin 5 → V) :
    Semiformula.Evalbm V v (matchDef rs) ↔ Matches (v 0) (v 1) (v 3) (v 4) rs (v 2) := by
  induction rs generalizing v with
  | nil => simp [matchDef,Matches]
  | cons r rs ih => simp [matchDef,Matches,(Program.impl (V := V) r.conclusion).spec.iff,eval_parents,ih]

@[simp] theorem eval_annotation (v : Fin 3 → V) :
    Semiformula.Evalbm V v annotationDef ↔ Annotation (v 0) (v 1) (v 2) := by
  simp [annotationDef,Annotation,eval_matches]
  constructor
  · rintro ⟨k,u,e,t,refs,rfl,h⟩
    exact ⟨k,t,refs,e,h⟩
  · rintro ⟨k,t,refs,e,h⟩
    exact ⟨k,_,e,t,refs,rfl,h⟩

instance : Language.DefinableRel₃ ℒₒᵣ (Annotation (V := V)) :=
  (show DefinedRel₃ Annotation annotationDef from ⟨eval_annotation⟩).to_definable

@[simp] theorem eval_annotatedProof (v : Fin 2 → V) :
    Semiformula.Evalbm V v annotatedProofDef ↔ AnnotatedProof (v 0) (v 1) := by
  simp [annotatedProofDef,AnnotatedProof]

private theorem getParents (p i t : V) (fs : List Program)
    (h : ∀ f ∈ fs, Before p i (f.eval t)) : ∃ refs, Parents p i t fs refs := by
  induction fs with
  | nil => exact ⟨0,rfl⟩
  | cons f fs ih =>
    obtain ⟨j,hj,eq⟩ := h f (by simp)
    obtain ⟨rest,hr⟩ := ih (fun g hg => h g (by simp [hg]))
    exact ⟨adjoin j rest,j,rest,rfl,hj,eq,hr⟩

private theorem getOpcode (p i t refs : V) (r : Rule) (rs : List Rule)
    (hr : r ∈ rs) (eq : nth p i = r.conclusion.eval t) (hp : Parents p i t r.premises refs) :
    ∃ k, Matches p i t refs rs k := by
  induction rs with
  | nil => simp at hr
  | cons s rs ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · exact ⟨0, Or.inl ⟨rfl,eq,hp⟩⟩
    · obtain ⟨k,hk⟩ := ih h
      exact ⟨k+1, Or.inr ⟨k,rfl,hk⟩⟩

private theorem getAnnotation (p i : V) (h : Step (Before p i) (nth p i)) : ∃ a, Annotation p i a := by
  obtain ⟨r,hr,t,eq,prems⟩ := h
  obtain ⟨refs,hp⟩ := getParents p i t r.premises prems
  obtain ⟨k,hk⟩ := getOpcode p i t refs r lkRules hr eq hp
  exact ⟨⟪k,⟪t,refs⟫⟫,k,t,refs,rfl,hk⟩

theorem modelTranslate {p f : V} (h : ProofProp p f) : ∃ w, AnnotatedProof w f := by
  have build (n : V) (hn : n ≤ len p) : ∃ a, len a=n ∧ ∀ i < n, Annotation p i (nth a i) := by
    induction n using paInd
    · arith_def
    case z => exact ⟨0,by simp,by simp⟩
    case step n ih =>
      have lt := succ_le_iff_lt.mp hn
      obtain ⟨a,ha,prev⟩ := ih lt.le
      obtain ⟨c,hc⟩ := getAnnotation p n (h.1 n lt).2
      refine ⟨concat a c,by simp [ha],?_⟩
      intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
      · rw [concat_nth_lt _ _ (ha ▸ lt)]; exact prev i lt
      · rw [concat_nth_len' _ _ ha]; exact hc
  obtain ⟨a,ha,ann⟩ := build (len p) le_rfl
  exact ⟨⟪p,a⟫,p,a,rfl,ha.symm,fun i hi => ⟨(h.1 i hi).1,ann i hi⟩,h.2⟩

theorem paTranslate : 𝗣𝗔 ⊢ translationSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simp [translationSentence,models_iff]
  intro p f hp
  exact modelTranslate hp

theorem paAnnotatedCertificate : 𝗣𝗔 ⊢ annotatedCertificateSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simp [annotatedCertificateSentence,models_iff]
  intro s a hs ha
  obtain ⟨p,hp⟩ := modelCertificate s a hs ha
  exact modelTranslate hp

end PropSnd.Arithmetic
