import TruthLib.RigidityArithmeticUpperSatFixedOracleParameters

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

inductive FixedSatNoFunc : ℕ → Type
inductive FixedSatRel : ℕ → Type
  | sat : FixedSatRel 2

def FixedSatLanguage : Language := (ℒₒᵣ).add ⟨FixedSatNoFunc,FixedSatRel⟩

variable {X : Type*} [Tarski.Structure ℒₒᵣ X]

@[instance_reducible] def fixedSatStructure (Q : X → X → Prop) : Tarski.Structure FixedSatLanguage X where
  func _ f v := match f with
    | .inl g => Tarski.Structure.func g v
    | .inr h => nomatch h
  rel _ r v := match r with
    | .inl s => Tarski.Structure.rel s v
    | .inr .sat => Q (v 0) (v 1)

def fixedSatTerm {n : ℕ} : ClosedSemiterm FixedSatLanguage n → ClosedSemiterm ℒₒᵣ n
  | .bvar i => .bvar i
  | .fvar i => i.elim
  | .func (.inl f) v => .func f (fun i => fixedSatTerm (v i))
  | .func (.inr f) _ => nomatch f

variable (Q : X → X → Prop)
theorem fixedSatTerm_eval {n : ℕ} (t : ClosedSemiterm FixedSatLanguage n) (v : Fin n → X) :
    FirstOrder.Semiterm.val (s := fixedSatStructure Q) v Empty.elim t =
    (fixedSatTerm t).val v Empty.elim := by
  induction t with
  | bvar => rfl
  | fvar a => exact a.elim
  | func f w ih =>
    rcases f with f | f
    · change Tarski.Structure.func f (fun i =>
        FirstOrder.Semiterm.val (s:=fixedSatStructure Q) v Empty.elim (w i)) =
        Tarski.Structure.func f (fun i => (fixedSatTerm (w i)).val v Empty.elim)
      exact congrArg (Tarski.Structure.func f) (funext ih)
    · exact nomatch f

noncomputable def FixedSatSyntax.ofFormula : {n : ℕ} → Semisentence FixedSatLanguage n → FixedSatSyntax n
  | _, .rel (.inl r) v => .arithmetic (.rel r (fun i => fixedSatTerm (v i)))
  | _, .nrel (.inl r) v => .arithmetic (.nrel r (fun i => fixedSatTerm (v i)))
  | _, .rel (.inr .sat) v => .sat (fixedSatTerm (v 0)) (fixedSatTerm (v 1))
  | _, .nrel (.inr .sat) v => .neg (.sat (fixedSatTerm (v 0)) (fixedSatTerm (v 1)))
  | _, .verum => .arithmetic ⊤
  | _, .falsum => .arithmetic ⊥
  | _, .and φ ψ => .and (.ofFormula φ) (.ofFormula ψ)
  | _, .or φ ψ => .or (.ofFormula φ) (.ofFormula ψ)
  | _, .all φ => .all (.ofFormula φ)
  | _, .exs φ => .exs (.ofFormula φ)

theorem FixedSatSyntax.ofFormula_eval {n : ℕ} (φ : Semisentence FixedSatLanguage n) (v : Fin n → X) :
    (FixedSatSyntax.ofFormula φ).eval Q v ↔
      FirstOrder.Semiformula.Eval (s := fixedSatStructure Q) v Empty.elim φ := by
  induction φ using FirstOrder.Semiformula.rec' with
  | hverum => simp [FixedSatSyntax.ofFormula,FixedSatSyntax.eval]
  | hfalsum => simp [FixedSatSyntax.ofFormula,FixedSatSyntax.eval]
  | hrel r t =>
    rcases r with r | r
    · change Tarski.Structure.rel r (fun i => (fixedSatTerm (t i)).val v Empty.elim) ↔
        Tarski.Structure.rel r (fun i => FirstOrder.Semiterm.val (s:=fixedSatStructure Q) v Empty.elim (t i))
      rw [show (fun i => FirstOrder.Semiterm.val (s:=fixedSatStructure Q) v Empty.elim (t i)) =
        (fun i => (fixedSatTerm (t i)).val v Empty.elim) from funext (fun i => fixedSatTerm_eval Q (t i) v)]
    · cases r
      change Q ((fixedSatTerm (t 0)).val v Empty.elim) ((fixedSatTerm (t 1)).val v Empty.elim) ↔
        Q (FirstOrder.Semiterm.val (s:=fixedSatStructure Q) v Empty.elim (t 0))
          (FirstOrder.Semiterm.val (s:=fixedSatStructure Q) v Empty.elim (t 1))
      rw [fixedSatTerm_eval Q, fixedSatTerm_eval Q]
  | hnrel r t =>
    rcases r with r | r
    · change ¬ Tarski.Structure.rel r (fun i => (fixedSatTerm (t i)).val v Empty.elim) ↔
        ¬ Tarski.Structure.rel r (fun i => FirstOrder.Semiterm.val (s:=fixedSatStructure Q) v Empty.elim (t i))
      rw [show (fun i => FirstOrder.Semiterm.val (s:=fixedSatStructure Q) v Empty.elim (t i)) =
        (fun i => (fixedSatTerm (t i)).val v Empty.elim) from funext (fun i => fixedSatTerm_eval Q (t i) v)]
    · cases r
      change ¬ Q ((fixedSatTerm (t 0)).val v Empty.elim) ((fixedSatTerm (t 1)).val v Empty.elim) ↔
        ¬ Q (FirstOrder.Semiterm.val (s:=fixedSatStructure Q) v Empty.elim (t 0))
          (FirstOrder.Semiterm.val (s:=fixedSatStructure Q) v Empty.elim (t 1))
      rw [fixedSatTerm_eval Q, fixedSatTerm_eval Q]
  | hand φ ψ ihφ ihψ => simpa [FixedSatSyntax.ofFormula,FixedSatSyntax.eval] using and_congr (ihφ v) (ihψ v)
  | hor φ ψ ihφ ihψ => simpa [FixedSatSyntax.ofFormula,FixedSatSyntax.eval] using or_congr (ihφ v) (ihψ v)
  | hall φ ih => simpa [FixedSatSyntax.ofFormula,FixedSatSyntax.eval,FirstOrder.Semiformula.eval_all]
      using forall_congr' (fun x => ih (x :> v))
  | hexs φ ih => simpa [FixedSatSyntax.ofFormula,FixedSatSyntax.eval,FirstOrder.Semiformula.eval_ex]
      using exists_congr (fun x => ih (x :> v))

/-- Capture the finitely many possibly free variables as genuine
parameters, reserving the first slot for the induction variable. -/
def fixedSatBindParameters (m : ℕ) : Rew FixedSatLanguage ℕ 1 Empty (m+1) :=
  Rew.bind (fun _ => #0) (fun i => if h : i < m then #(Fin.succ ⟨i,h⟩) else #0)

theorem fixedSatBindParameters_eval (φ : Semiformula FixedSatLanguage ℕ 1)
    (x : X) (v : ℕ → X) :
    FirstOrder.Semiformula.Eval (s := fixedSatStructure Q)
      (x :> fun i : Fin φ.fvSup => v i.val) Empty.elim ((fixedSatBindParameters φ.fvSup) ▹ φ) ↔
    FirstOrder.Semiformula.Eval (s := fixedSatStructure Q) ![x] v φ := by
  have h := FirstOrder.Semiformula.eval_rew (s := fixedSatStructure Q)
    (b₂:=x :> fun i : Fin φ.fvSup => v i.val) (f₂:=Empty.elim) (fixedSatBindParameters φ.fvSup) φ
  have hb : (FirstOrder.Semiterm.val (s := fixedSatStructure Q)
    (x :> fun i : Fin φ.fvSup => v i.val) Empty.elim ∘ fixedSatBindParameters φ.fvSup ∘
    FirstOrder.Semiterm.bvar) = ![x] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [fixedSatBindParameters,Function.comp_def]
  rw [h,hb]
  apply FirstOrder.Semiformula.eval_iff_of_funEqOn
  intro i hi
  have hi' := FirstOrder.Semiformula.lt_fvSup_of_fvar? hi
  simp [fixedSatBindParameters,Function.comp_def,hi']

#print axioms fixedSatTerm_eval
#print axioms FixedSatSyntax.ofFormula_eval
#print axioms fixedSatBindParameters_eval
end TruthLib.RigidityArithmeticUpper.SatBlock
