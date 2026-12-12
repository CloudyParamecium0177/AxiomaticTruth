import PropSnd.Arithmetic.Search

/-! An independent arithmetical truth-table presentation of propositional
validity. Equality and quantified sentences are propositional atoms. -/
namespace PropSnd.Arithmetic.TruthTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Program
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def step : Program :=
  let d := quot k (constant 4)
  let m := modulo k (constant 4)
  condEq m one (condEq (entry acc d) one zero one)
    (condEq m (constant 2) (testAnd (entry acc (fst d)) (entry acc (snd d))) (testEq (ins k par) par))

def evalProg := byCode step (snd arg) (fst arg)
def Sat (v f : V) := evalProg.eval ⟪v,f⟫=1

private theorem unfoldSat (v f : V) : Sat v f ↔ step.eval ⟪f,⟪tab step f v,v⟫⟫=1 := by
  simp [Sat,evalProg,eval_below]

private theorem earlier (v f a : V) (h : a<f) : nth (tab step f v) a=1 ↔ Sat v a := by
  rw [tab_entry _ _ _ _ h,unfoldSat]

private theorem evalStep (f hist v : V) :
    step.eval ⟪f,⟪hist,v⟫⟫=1 ↔
      (if f%4=1 then ¬ nth hist (f/4)=1 else if f%4=2 then
        nth hist (π₁ (f/4))=1 ∧ nth hist (π₂ (f/4))=1 else f∈v) := by
  by_cases h : f%4=1
  · by_cases e : nth hist (f/4)=1 <;> simp [step,k,acc,par,h,e]
  · by_cases g : f%4=2
    · simp [step,k,acc,par,g]
    · simp [step,k,acc,par,h,g]
      exact ⟨fun e => e ▸ mem_insert _ _,insert_eq_self_of_mem⟩

@[simp] theorem satNeg (v p : V) : Sat v (Code.neg p) ↔ ¬Sat v p := by
  have d : (Code.neg p)/4=p := by simpa [Code.neg] using Code.tag_div p 1 (by decide)
  have m : (Code.neg p)%4=1 := by simp [Code.neg]
  have l : p<Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
  rw [unfoldSat,evalStep]
  simp [d,m,earlier _ _ _ l]

@[simp] theorem satAnd (v p q : V) : Sat v (Code.and p q) ↔ Sat v p ∧ Sat v q := by
  have d : (Code.and p q)/4=⟪p,q⟫ := by simpa [Code.and] using Code.tag_div ⟪p,q⟫ 2 (by decide)
  have m : (Code.and p q)%4=2 := by simpa [Code.and] using Code.tag_mod ⟪p,q⟫ 2 (by decide)
  have l := Code.tag_lt ⟪p,q⟫ 2 (by decide)
  have lp : p < Code.and p q := (le_pair_left _ _).trans_lt l
  have lq : q < Code.and p q := (le_pair_right _ _).trans_lt l
  rw [unfoldSat,evalStep]
  simp [m,d,earlier _ _ _ lp,earlier _ _ _ lq]

private theorem atom (v f : V) (h₁ : f%4≠1) (h₂ : f%4≠2) : Sat v f ↔ f∈v := by
  rw [unfoldSat,evalStep]; simp [h₁,h₂]

theorem satEq (v t u : V) : Sat v (Code.eqn t u) ↔ Code.eqn t u∈v := by
  have m : (Code.eqn t u)%4=0 := by simp [Code.eqn]
  apply atom <;> simp [m]

theorem satAll (v x p : V) : Sat v (Code.allQ x p) ↔ Code.allQ x p∈v := by
  have m : (Code.allQ x p)%4=3 := by simpa [Code.allQ] using Code.tag_mod ⟪x,p⟫ 3 (by decide)
  apply atom <;> rw [m] <;> exact_mod_cast (by decide)

private def Holds (v l : V) := ∀ f ∈ l, Sat v f
private def Fails (v r : V) := ∀ f ∈ r, ¬Sat v f
private def Entails (v q : V) := ¬(Holds v (π₁ q) ∧ Fails v (π₂ q))

private theorem insertAll (P : V → Prop) (a l : V) :
    (∀ f ∈ insert a l, P f) ↔ P a ∧ ∀ f ∈ l, P f := by
  constructor
  · intro h; exact ⟨h a (by simp),fun f hf => h f (by simp [hf])⟩
  · rintro ⟨ha,h⟩ f hf
    rcases mem_bitInsert_iff.mp hf with rfl|hf
    · exact ha
    · exact h f hf

@[simp] private theorem holds_ins (v f s : V) : Holds v (insert f s) ↔ Sat v f ∧ Holds v s := insertAll .. 
@[simp] private theorem fails_ins (v f s : V) : Fails v (insert f s) ↔ ¬Sat v f ∧ Fails v s := insertAll ..
@[simp] private theorem holds_nil (v : V) : Holds v 0 := by simp [Holds,←emptyset_def]
@[simp] private theorem fails_nil (v : V) : Fails v 0 := by simp [Fails,←emptyset_def]

private theorem stepSound (v q : V) (h : Step (Entails v) q) : Entails v q := by
  obtain ⟨r,mem,t,rfl,hyps⟩ := h
  simp only [lkRules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Entails] at hyps ⊢ <;> tauto

theorem sound {p f : V} (hp : ProofProp p f) (v : V) : Sat v f := by
  have ok (i : V) : i<len p → Entails v (nth p i) := by
    apply paStrong (P := fun i => i<len p → Entails v (nth p i))
    · unfold Entails Holds Fails Sat; arith_def
    intro j ih lt
    obtain ⟨r,mem,t,eq,h⟩ := (hp.1 j lt).2
    apply stepSound
    refine ⟨r,mem,t,eq,?_⟩
    intro g hg
    obtain ⟨i,hi,e⟩ := h g hg
    exact e ▸ ih i hi (hi.trans lt)
  obtain ⟨i,l,e⟩ := hp.2
  have h := ok i (by simp [l])
  simpa [e,Entails] using h

def tautDef : Semisentence ℒₒᵣ 1 := “f. ∀ v, !(binaryApp evalProg) 1 v f”
@[simp] theorem eval_tautDef (e : Fin 1 → V) : Semiformula.Evalbm V e tautDef ↔ ∀ v : V, Sat v (e 0) := by
  simp [tautDef,Sat,eq_comm (a := (1:V))]

def tautologyTranslationSentence : Sentence ℒₒᵣ := “∀ p f, !proofDef p f → !tautDef f”

/-- Every proof accepted by the internal construction concludes a tautology
for *all internal assignments*. This translation does not use CT or PropSnd. -/
theorem paTautologyTranslation : 𝗣𝗔 ⊢ tautologyTranslationSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simp [tautologyTranslationSentence,models_iff]
  intro p f hp v
  exact sound hp v

end PropSnd.Arithmetic.TruthTable
