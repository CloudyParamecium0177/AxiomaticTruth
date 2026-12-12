import PropSnd.Definability.TemplateAgreement

namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

private theorem semantics_congr {A : List M → M → M → M → Prop}
    {e c P Q} (h : CodeSemantics A e c P) (eqv : P ↔ Q) :
    CodeSemantics A e c Q := propext eqv ▸ h

private noncomputable def subCode {n} (w : M) (φ : Semisentence ℒₒᵣ n) : M :=
  subst ℒₒᵣ w (⌜(Rewriting.emb φ : SyntacticSemiformula ℒₒᵣ n)⌝ : M)

/-- Separate the standard formula induction from the purely arithmetic
atomic compatibility interface. Environments are indexed by the template's
arity and the current quantifier scope. -/
theorem templateSemantics_of_atoms
    (A : List M → M → M → M → Prop)
    (I : ∀ n, M → List M → (Fin n → M) → Prop)
    (lift : ∀ {n} {w : M} {e : List M} {u : Fin n → M}, I n w e u →
      ∀ a, I (n+1) (qVec ℒₒᵣ w) (a :: e) (a :> u))
    (atoms : ∀ {n k} (R : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ Empty n)
      {w e u}, I n w e u → (
      A e (k : M) (⌜R⌝ : M)
        (termSubstVec ℒₒᵣ (k : M) w
          (SemitermVec.val fun i ↦ (⌜((Rew.emb : Rew ℒₒᵣ Empty n ℕ n) (v i) : SyntacticSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm M ℒₒᵣ n))) ↔
      Semiformula.Evalbm M u (.rel R v)))
    {n} (φ : Semisentence ℒₒᵣ n) :
    ∀ {w e u}, I n w e u → 
      CodeSemantics A e (subCode w φ) (Semiformula.Evalbm M u φ) := by
  induction φ using Semiformula.rec' with
  | hrel R v =>
    intro w e u h
    simp only [subCode, Rewriting.emb, Semiformula.rew_rel, Semiformula.quote_rel]
    rw [substs_rel (L := ℒₒᵣ) (by simpa using (codeIn_rel_quote (L := ℒₒᵣ) (V := M) R)) (SemitermVec.isSemitermVec (L := ℒₒᵣ) _).isUTerm]
    exact semantics_congr (.rel ..) (atoms R v h)
  | hnrel R v =>
    intro w e u h
    simp only [subCode, Rewriting.emb, Semiformula.rew_nrel, Semiformula.quote_nrel]
    rw [substs_nrel (L := ℒₒᵣ) (by simpa using (codeIn_rel_quote (L := ℒₒᵣ) (V := M) R)) (SemitermVec.isSemitermVec (L := ℒₒᵣ) _).isUTerm]
    exact semantics_congr (.nrel ..) (by simpa [Semiformula.Evalbm, Semiformula.Evalb] using not_congr (atoms R v h))
  | hverum => intro w e u h; simpa [subCode, Rewriting.emb, Semiformula.Evalbm, Semiformula.Evalb] using CodeSemantics.verum (A := A) e
  | hfalsum => intro w e u h; simpa [subCode, Rewriting.emb, Semiformula.Evalbm, Semiformula.Evalb] using CodeSemantics.falsum (A := A) e
  | hand p q ihp ihq =>
    intro w e u h
    simpa [subCode, Rewriting.emb, Semiformula.Evalbm, Semiformula.Evalb, substs_and (Semiformula.quote_isSemiformula (V := M) (L := ℒₒᵣ) _).isUFormula (Semiformula.quote_isSemiformula (V := M) (L := ℒₒᵣ) _).isUFormula] using
      CodeSemantics.and _ _ _ _ _ (ihp h) (ihq h)
  | hor p q ihp ihq =>
    intro w e u h
    simpa [subCode, Rewriting.emb, Semiformula.Evalbm, Semiformula.Evalb, substs_or (Semiformula.quote_isSemiformula (V := M) (L := ℒₒᵣ) _).isUFormula (Semiformula.quote_isSemiformula (V := M) (L := ℒₒᵣ) _).isUFormula] using
      CodeSemantics.or _ _ _ _ _ (ihp h) (ihq h)
  | hall p ih =>
    intro w e u h
    simpa [subCode, Rewriting.emb, Semiformula.Evalbm, Semiformula.Evalb, substs_all (Semiformula.quote_isSemiformula (V := M) (L := ℒₒᵣ) _).isUFormula] using
      CodeSemantics.all _ _ _ (fun a => ih (lift h a))
  | hex p ih =>
    intro w e u h
    simpa [subCode, Rewriting.emb, Semiformula.Evalbm, Semiformula.Evalb, substs_ex (Semiformula.quote_isSemiformula (V := M) (L := ℒₒᵣ) _).isUFormula] using
      CodeSemantics.ex _ _ _ (fun a => ih (lift h a))

end PropSnd.Definability
