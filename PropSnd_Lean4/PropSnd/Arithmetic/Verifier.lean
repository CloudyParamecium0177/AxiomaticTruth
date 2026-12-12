import PropSnd.Arithmetic.LK
import PropSnd.Arithmetic.Code

namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

def binaryApp (p : Program) : Semisentence ℒₒᵣ 3 :=
  “z a b. ∃ t, !pairDef t a b ∧ !p.graph z t”
def ternaryApp (p : Program) : Semisentence ℒₒᵣ 4 :=
  “z a b c. ∃ u t, !pairDef u b c ∧ !pairDef t a u ∧ !p.graph z t”

def subProg := Program.replace (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))

def sentenceDef : Semisentence ℒₒᵣ 1 := “f. ∀ x r, !(ternaryApp subProg) f x r f”
def sentenceSeqDef : Semisentence ℒₒᵣ 1 :=
  “s. ∀ n, !lenDef n s → ∀ i < n, ∀ f, !nthDef f s i → !sentenceDef f”
def beforeDef : Semisentence ℒₒᵣ 3 := “q p i. ∃ j < i, !nthDef q p j”

private def premDef (f : Program) : Semisentence ℒₒᵣ 3 :=
  “w p i. ∃ q, !f.graph q w ∧ !beforeDef q p i”
private def premsDef : List Program → Semisentence ℒₒᵣ 3
  | [] => ⊤
  | f :: fs => premDef f ⋏ premsDef fs
private def ruleDef (r : Rule) : Semisentence ℒₒᵣ 3 :=
  “q p i. ∃ w, !r.conclusion.graph q w ∧ !(premsDef r.premises) w p i”
private def stepDef : List Rule → Semisentence ℒₒᵣ 3
  | [] => ⊥
  | r :: rs => ruleDef r ⋎ stepDef rs

def healthyDef : Semisentence ℒₒᵣ 1 :=
  “q. ∀ l r, !pairDef q l r → ∀ x, (x ∈ l ∨ x ∈ r) → !sentenceDef x”
def validDef : Semisentence ℒₒᵣ 1 :=
  “p. ∀ n, !lenDef n p → ∀ i < n, ∀ q, !nthDef q p i →
          (!healthyDef q ∧ !(stepDef lkRules) q p i)”
def endsDef : Semisentence ℒₒᵣ 2 :=
  “p q. ∃ i, !lenDef (i+1) p ∧ !nthDef q p i”

/-- No antecedent. The succedent contains exactly the sentence f. -/
def proofDef : Semisentence ℒₒᵣ 2 :=
  “p f. !validDef p ∧ ∃ r q, !insertDef r f 0 ∧ !pairDef q 0 r ∧ !endsDef p q”

def thetaProg := Program.theta (.fst .arg) (.snd .arg)
def certificateSentence : Sentence ℒₒᵣ :=
  “∀ s a, !sentenceSeqDef s → ∀ n, !lenDef n s → a < n →
    ∃ f p, !(binaryApp thetaProg) f s a ∧ !proofDef p f”

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem eval_binaryApp (p : Program) (v : Fin 3 → V) :
    Semiformula.Evalbm V v (binaryApp p) ↔ v 0 = p.eval ⟪v 1,v 2⟫ := by
  simp [binaryApp, (Program.impl (V := V) p).spec.iff]

@[simp] theorem eval_ternaryApp (p : Program) (v : Fin 4 → V) :
    Semiformula.Evalbm V v (ternaryApp p) ↔ v 0 = p.eval ⟪v 1,⟪v 2,v 3⟫⟫ := by
  simp [ternaryApp, (Program.impl (V := V) p).spec.iff]

@[simp] theorem eval_sentence (v : Fin 1 → V) :
    Semiformula.Evalbm V v sentenceDef ↔ Code.Sent (v 0) := by
  simp [sentenceDef, Code.Sent, Code.replace, subProg, eq_comm]

def SentSeq (s : V) := ∀ i < len s, Code.Sent (nth s i)

@[simp] theorem eval_sentenceSeq (v : Fin 1 → V) :
    Semiformula.Evalbm V v sentenceSeqDef ↔ SentSeq (v 0) := by simp [sentenceSeqDef, SentSeq]

@[simp] theorem eval_before (v : Fin 3 → V) :
    Semiformula.Evalbm V v beforeDef ↔ Before (v 1) (v 2) (v 0) := by
  simp [beforeDef, Before, eq_comm]

private theorem eval_prems (fs : List Program) (v : Fin 3 → V) :
    Semiformula.Evalbm V v (premsDef fs) ↔
      ∀ f ∈ fs, Before (v 1) (v 2) (f.eval (v 0)) := by
  induction fs with
  | nil => simp [premsDef]
  | cons f fs ih => simp [premsDef, premDef, (Program.impl (V := V) f).spec.iff, ih]

private theorem eval_steps (rs : List Rule) (v : Fin 3 → V) :
    Semiformula.Evalbm V v (stepDef rs) ↔ ∃ r ∈ rs, ∃ w : V,
      v 0 = r.conclusion.eval w ∧ ∀ f ∈ r.premises, Before (v 1) (v 2) (f.eval w) := by
  induction rs with
  | nil => simp [stepDef]
  | cons r rs ih => simp [stepDef, ruleDef, (Program.impl (V := V) r.conclusion).spec.iff, eval_prems, ih]

@[simp] theorem eval_healthy (v : Fin 1 → V) :
    Semiformula.Evalbm V v healthyDef ↔ Healthy Code.Sent (v 0) := by
  simp [healthyDef, Healthy]
  constructor
  · intro h; exact h _ _ (by simp)
  · intro h a b e; simpa [e] using h

@[simp] theorem eval_valid (v : Fin 1 → V) :
    Semiformula.Evalbm V v validDef ↔ Valid Code.Sent (v 0) := by
  simp [validDef, Valid, Step, eval_steps]

@[simp] theorem eval_ends (v : Fin 2 → V) :
    Semiformula.Evalbm V v endsDef ↔ Ends (v 0) (v 1) := by simp [endsDef, Ends, eq_comm]

def ProofProp (p f : V) := Valid Code.Sent p ∧ Ends p ⟪(0:V), insert f (0:V)⟫
def Pr (f : V) := ∃ p, ProofProp p f

@[simp] theorem eval_proof (v : Fin 2 → V) :
    Semiformula.Evalbm V v proofDef ↔ ProofProp (v 0) (v 1) := by simp [proofDef, ProofProp]

instance : Language.DefinablePred ℒₒᵣ (Pr (V := V)) :=
  (show DefinedPred (Pr (V := V)) (“f. ∃ p, !proofDef p f” : Semisentence ℒₒᵣ 1) from
    ⟨by intro v; simp [Pr]⟩).to_definable

end PropSnd.Arithmetic
