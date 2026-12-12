import PropSnd.Arithmetic.Theory

namespace PropSnd.Arithmetic.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

def term : BTerm k → Semiterm L Empty k
  | .var i => #i
  | .zero => ‘0’
  | .succ t => ‘!!(term t) + 1’
  | .add t u => ‘!!(term t) + !!(term u)’
  | .mul t u => ‘!!(term t) * !!(term u)’

/-- Expand Tₛ(t) as Sent(t) ∧ T(t) in the raw language with T. -/
def formula : BFormula k → Semisentence L k
  | .eqt t u => .rel Language.Eq.eq ![term t,term u]
  | .less t u => .rel Language.LT.lt ![term t,term u]
  | .truth t => (Rew.subst ![term t]) ▹ (lift sentenceDef ⋏ tr)
  | .neg p => ∼formula p
  | .conj p q => formula p ⋏ formula q
  | .exLt t p => (formula p).bexLT (term t)

/-- Universal closure of φ(0) → ∀x(φ(x) → φ(x+1)) → ∀x φ(x).
All other free variable positions are parameters. -/
def inductionSentence (p : BFormula (k+1)) : Sentence L :=
  let f := formula p
  let init : Semisentence L k := (Rew.subst ((‘0’ : Semiterm L Empty k) :> fun i => #i)) ▹ f
  let next : Semisentence L (k+1) := (Rew.subst ((‘!!(#0) + 1’ : Semiterm L Empty (k+1)) :> fun i : Fin k => #i.succ)) ▹ f
  ∀* (init ➝ (∀' (f ➝ next)) ➝ ∀' f)

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private instance (T : V → Prop) : @Structure.ORing L _ V _ (expanded T) :=
  letI := expanded T
  { zero := rfl, one := rfl, add := fun _ _ => rfl, mul := fun _ _ => rfl,
    eq := fun _ _ => Iff.rfl, lt := fun _ _ => Iff.rfl }

private noncomputable def pack : {n : Nat} → (Fin n → V) → V
  | 0, _ => 0
  | _+1, e => adjoin (e 0) (pack (fun i => e i.succ))

@[simp] private theorem pack_cons (x : V) (e : Fin k → V) : pack (x :> e) = adjoin x (pack e) := rfl

@[simp] private theorem pack_get (e : Fin k → V) (i : Fin k) : nth (pack e) (i.val : V)=e i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [pack]
    | succ i => simp [pack,Nat.cast_succ,ih]

@[simp] private theorem termEval (T : V → Prop) (t : BTerm k) (e : Fin k → V) :
    (term t).val (expanded T) e Empty.elim = t.val (pack e) := by
  letI expV := expanded T
  induction t <;> simp [term,BTerm.val,BTerm.compile, *]

@[simp] private theorem formulaEval (T : V → Prop) (p : BFormula k) (e : Fin k → V) :
    Semiformula.Eval (expanded T) e Empty.elim (formula p) ↔ p.holds T (pack e) := by
  letI expV := expanded T
  induction p with
  | eqt t u => simp [formula,BFormula.holds]
  | less t u => simp [formula,BFormula.holds]
  | truth t => simp [formula,BFormula.holds,Ts]
  | neg p ih => simp [formula,BFormula.holds,ih]
  | conj p q ip iq => simp [formula,BFormula.holds,ip,iq]
  | exLt t p ih => simp [formula,BFormula.holds,ih]

private theorem satisfiesInduction (p : BFormula (k+1)) (T : V → Prop) (ct : TruthLaws T) :
    (expanded T).toStruc ⊧ inductionSentence p := by
  letI expV := expanded T
  change V ⊧ₘ _
  simp only [models_iff,inductionSentence,Semiformula.eval_univClosure,LogicalConnective.HomClass.map_imply,
    Semiformula.eval_all,Semiformula.eval_rew]
  intro e initial step x
  apply (formulaEval T p (x :> e)).mpr
  rw [pack_cons]
  apply boundedInduction ct p (pack e) _ _ x
  · apply (formulaEval T p (0 :> e)).mp
    convert initial using 2
    funext i; cases i using Fin.cases <;> simp
  · intro y hy
    have h := step y ((formulaEval T p (y :> e)).mpr (by simpa using hy))
    apply (formulaEval T p ((y+1) :> e)).mp
    convert h using 2
    funext i; cases i using Fin.cases <;> simp

theorem provableBoundedInduction (p : BFormula (k+1)) : U ⊢ inductionSentence p :=
  proveInU _ (fun _ _ _ T ct => satisfiesInduction p T ct)

end PropSnd.Arithmetic.Object
