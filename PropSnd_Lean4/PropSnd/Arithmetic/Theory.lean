import PropSnd.Arithmetic.Bounded
import PropSnd.Arithmetic.Search

/-! The expanded first-order theory, with ordinary logical equality. Only PA
has an induction scheme in the axioms. Code graphs are lifted from the
pure arithmetic language. -/
namespace PropSnd.Arithmetic.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Code

inductive TruthSym : Nat → Type where
  | truth : TruthSym 1

def L : Language := ⟨Language.ORing.Func,fun k => Language.ORing.Rel k ⊕ TruthSym k⟩
instance : L.ORing where
  eq := Sum.inl Language.ORing.Rel.eq
  lt := Sum.inl Language.ORing.Rel.lt
  zero := Language.ORing.Func.zero
  one := Language.ORing.Func.one
  add := Language.ORing.Func.add
  mul := Language.ORing.Func.mul

def incl : ℒₒᵣ →ᵥ L := ⟨id,Sum.inl⟩
def lift (φ : Semisentence ℒₒᵣ k) : Semisentence L k := φ.lMap incl
def tr : Semisentence L 1 := .rel (.inr .truth) ![#0]

private def closedTermDef : Semisentence ℒₒᵣ 1 :=
  let p := Program.replaceTerm (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))
  “f. ∀ x r, !(ternaryApp p) f x r f”
private def eqGraph := binaryApp (.eqn (.fst .arg) (.snd .arg))
private def conjGraph := binaryApp (.conj (.fst .arg) (.snd .arg))
private def allGraph := binaryApp (.allQ (.fst .arg) (.snd .arg))
private def instGraph := ternaryApp <| Program.replace (.fst .arg) (.num (.fst (.snd .arg))) (.snd (.snd .arg))
private def valGraph := (Program.byCode valueStep .arg .zero).graph.val

def atomClause : Sentence L :=
  “∀ t u f x y, !(lift closedTermDef) t → !(lift closedTermDef) u → !(lift eqGraph) f t u →
    !(lift valGraph) x t → !(lift valGraph) y u → (!tr f ↔ x=y)”
def negClause : Sentence L :=
  “∀ p f, !(lift sentenceDef) p → !(lift (Program.neg .arg).graph.val) f p → (!tr f ↔ ¬!tr p)”
def conjClause : Sentence L :=
  “∀ p q f, !(lift sentenceDef) p → !(lift sentenceDef) q → !(lift conjGraph) f p q → (!tr f ↔ (!tr p ∧ !tr q))”
def quantClause : Sentence L :=
  “∀ v p f, !(lift allGraph) f v p → !(lift sentenceDef) f →
    (!tr f ↔ ∀ a g, !(lift instGraph) g v a p → !tr g)”
def propSndClause : Sentence L :=
  “∀ f, !(lift sentenceDef) f → (∃ w, !(lift annotatedProofDef) w f) → !tr f”

/-- EQ is the logical congruence theory for first-order logic *with equality*.
All nonlogical axioms on T are displayed in the last conjunct. -/
def U : Theory L := 𝗘𝗤 + ((𝗣𝗔 : Theory ℒₒᵣ).lMap incl) +
  {atomClause ⋏ (negClause ⋏ (conjClause ⋏ (quantClause ⋏ propSndClause)))}

private def entryIn : Semisentence ℒₒᵣ 3 := “g s i. ∃ n, !lenDef n s ∧ i<n ∧ !nthDef g s i”

def outerSentence : Sentence L :=
  “∀ s, !(lift sentenceSeqDef) s → ∀ f, !(lift (Program.selector .arg).graph.val) f s →
    (!tr f ↔ ∃ i g, !(lift entryIn) g s i ∧ !tr g)”

def expanded {V : Type*} [ORingStructure V] (T : V → Prop) : Structure L V where
  func := (standardModel V).func
  rel := fun _ r v => match r with
    | .inl r => (standardModel V).rel r v
    | .inr .truth => T (v 0)

variable {V : Type*} [ORingStructure V]

@[simp] private theorem eval_lift (T : V → Prop) (v : Fin k → V) (φ : Semisentence ℒₒᵣ k) :
    Semiformula.Eval (expanded T) v Empty.elim (lift φ) ↔ Semiformula.Evalbm V v φ :=
  Semiformula.eval_lMap (Φ := incl) (s₂ := expanded T)

@[simp] private theorem eval_tr (T : V → Prop) (v : Fin 1 → V) :
    Semiformula.Eval (expanded T) v Empty.elim tr ↔ T (v 0) := Iff.rfl

private instance (T : V → Prop) : @Structure.Eq L V (expanded T) _ :=
  letI := expanded T
  ⟨fun _ _ => Iff.rfl⟩

variable [V ⊧ₘ* 𝗣𝗔]

@[simp] private theorem eval_closedTerm (v : Fin 1 → V) :
    Semiformula.Evalbm V v closedTermDef ↔ Code.ClosedTerm (v 0) := by
  simp [closedTermDef,Code.ClosedTerm,eq_comm]

@[simp] private theorem eval_entryIn (v : Fin 3 → V) :
    Semiformula.Evalbm V v entryIn ↔ v 2 < len (v 1) ∧ v 0=nth (v 1) (v 2) := by simp [entryIn]

private theorem extractLaws (T : V → Prop)
    (h : (expanded T).toStruc ⊧ (atomClause ⋏ (negClause ⋏ (conjClause ⋏ (quantClause ⋏ propSndClause))))) :
    TruthLaws T := by
  letI expV := expanded T
  change (V ⊧ₘ atomClause) ∧ (V ⊧ₘ negClause) ∧ (V ⊧ₘ conjClause) ∧ (V ⊧ₘ quantClause) ∧ (V ⊧ₘ propSndClause) at h
  obtain ⟨atC,neC,anC,quC,prC⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [models_iff,expV,atomClause,eqGraph,valGraph,(Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff] at atC
    intro l r hl hr
    exact atC l r _ _ _ hl hr rfl rfl rfl
  · simpa [models_iff,expV,negClause,(Program.impl (V := V) (Program.neg .arg)).spec.iff] using neC
  · simp [models_iff,expV,conjClause,conjGraph] at anC
    intro p q hp hq; exact anC p q _ hp hq rfl
  · simpa [models_iff,expV,quantClause,allGraph,instGraph,Program.allQ,Program.tag,Code.allQ] using quC
  · simpa [models_iff,expV,propSndClause] using prC

private theorem satisfiesOuter (T : V → Prop) (ct : TruthLaws T) : (expanded T).toStruc ⊧ outerSentence := by
  letI expV := expanded T
  change V ⊧ₘ _
  simp [models_iff,outerSentence,(Program.impl (V := V) (Program.selector .arg)).spec.iff]
  intro s hs
  simpa [D] using exactDisjunction ct s hs

/-- In a normal model, all the arithmetic symbols have the induced
ordered-ring interpretation and the one additional relation is unary. -/
private theorem presentation {W : Type*} [ORingStructure W] [m : Structure L W] [Structure.ORing L W] :
    ∃ T : W → Prop, m = expanded T := by
  let T : W → Prop := fun x => m.rel (Sum.inr TruthSym.truth) ![x]
  refine ⟨T,Structure.ext ?_ ?_⟩
  · apply funext₃; intro k f v
    match k,f with
    | _, Language.ORing.Func.zero =>
      rw [Matrix.empty_eq v]; exact Structure.zero_eq_of_lang (L := L) (M := W)
    | _, Language.ORing.Func.one =>
      rw [Matrix.empty_eq v]; exact Structure.one_eq_of_lang (L := L) (M := W)
    | _, Language.ORing.Func.add => exact Structure.add_eq_of_lang (L := L) (v := v)
    | _, Language.ORing.Func.mul => exact Structure.mul_eq_of_lang (L := L) (v := v)
  · apply funext₃; intro k r v
    match k,r with
    | _, .inl Language.ORing.Rel.eq => exact propext (Structure.eq_lang (L := L) (v := v))
    | _, .inl Language.ORing.Rel.lt => exact propext (Structure.lt_lang (L := L) (v := v))
    | _, .inr TruthSym.truth => change m.rel _ v = m.rel _ ![v 0]; exact congrArg _ Matrix.fun_eq_vec_one

theorem proveInU (σ : Sentence L)
    (result : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      TruthLaws T → (expanded T).toStruc ⊧ σ) : U ⊢ σ := by
  haveI : 𝗘𝗤 ⪯ U := Entailment.WeakerThan.ofSubset (by intro x hx; exact Or.inl (Or.inl hx))
  apply complete
  apply consequence_iff_consequence.{_,0}.mp
  apply consequence_iff_eq.mpr
  intro M ne m eq hU
  let W := Structure.Model L M
  have mw : W ⊧ₘ* U := Structure.ElementaryEquiv.modelsTheory.mp hU
  apply (Structure.ElementaryEquiv.models (M₁ := M) (M₂ := W)).mpr
  obtain ⟨T,e⟩ := presentation (W := W)
  change (inferInstance : Structure L W).toStruc ⊧ σ
  change ((inferInstance : Structure L W).toStruc ⊧* U) at mw
  rw [e] at mw ⊢
  letI expW := expanded T
  change W ⊧ₘ* U at mw
  obtain ⟨⟨_,pa⟩,laws⟩ := ModelsTheory.add_iff.mp mw |>.imp_left ModelsTheory.add_iff.mp
  haveI : W ⊧ₘ* 𝗣𝗔 := Theory.modelsTheory_onTheory₁.mp pa
  exact result W T (extractLaws T (modelsTheory_iff.mp laws (Set.mem_singleton _)))

theorem provableOuter : U ⊢ outerSentence :=
  proveInU _ (fun _ _ _ T ct => satisfiesOuter T ct)

end PropSnd.Arithmetic.Object
