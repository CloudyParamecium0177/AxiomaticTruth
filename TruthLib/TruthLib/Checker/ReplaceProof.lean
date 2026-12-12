module

public import TruthLib.Checker.Replace

/-!
# Correctness of single-leaf substitution

The proof uses the *internal* induction principle of the finite-extension
checker. The additional lists may differ; the only requirement is that
non-replaced leaves can be copied. The target proof for the selected
leaf may itself use its own, possibly nonstandard, list.
-/
@[expose] public section

namespace TruthLib.Checker.Replace
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (g q : V)

@[simp] theorem run_axL (s p : V) : run g q (axL s p) = axL s p := by
  simp [run, step, pick, sndIdx, axL]

@[simp] theorem run_verum (s : V) : run g q (verumIntro s) = verumIntro s := by
  simp [run, step, pick, sndIdx, verumIntro]

@[simp] theorem run_and (s p t a b : V) :
    run g q (andIntro s p t a b) = andIntro s p t (run g q a) (run g q b) := by
  let d := andIntro s p t a b
  have ha := table_read g q d a (by simp [d])
  have hb := table_read g q d b (by simp [d])
  rw [run]
  simp only [d, andIntro] at ha hb ⊢
  simp [ -table_succ, step, pick, fstIdx, sndIdx, ha, hb, andIntro]

@[simp] theorem run_or (s p t a : V) :
    run g q (orIntro s p t a) = orIntro s p t (run g q a) := by
  have ha := table_read g q (orIntro s p t a) a (by simp)
  rw [run]
  simp only [orIntro] at ha ⊢
  simp [ -table_succ, step, pick, fstIdx, sndIdx, ha, orIntro]

@[simp] theorem run_all (s p a : V) :
    run g q (allIntro s p a) = allIntro s p (run g q a) := by
  have ha := table_read g q (allIntro s p a) a (by simp)
  rw [run]
  simp only [allIntro] at ha ⊢
  simp [ -table_succ, step, pick, fstIdx, sndIdx, ha, allIntro]

@[simp] theorem run_exs (s p t a : V) :
    run g q (exsIntro s p t a) = exsIntro s p t (run g q a) := by
  have ha := table_read g q (exsIntro s p t a) a (by simp)
  rw [run]
  simp only [exsIntro] at ha ⊢
  simp [ -table_succ, step, pick, fstIdx, sndIdx, ha, exsIntro]

@[simp] theorem run_wk (s a : V) :
    run g q (wkRule s a) = wkRule s (run g q a) := by
  have ha := table_read g q (wkRule s a) a (by simp)
  rw [run]
  simp only [wkRule] at ha ⊢
  simp [ -table_succ, step, pick, fstIdx, sndIdx, ha, wkRule]

@[simp] theorem run_shift (s a : V) :
    run g q (shiftRule s a) = shiftRule s (run g q a) := by
  have ha := table_read g q (shiftRule s a) a (by simp)
  rw [run]
  simp only [shiftRule] at ha ⊢
  simp [ -table_succ, step, pick, fstIdx, sndIdx, ha, shiftRule]

@[simp] theorem run_cut (s p a b : V) :
    run g q (cutRule s p a b) = cutRule s p (run g q a) (run g q b) := by
  have ha := table_read g q (cutRule s p a b) a (by simp)
  have hb := table_read g q (cutRule s p a b) b (by simp)
  rw [run]
  simp only [cutRule] at ha hb ⊢
  simp [ -table_succ, step, pick, fstIdx, sndIdx, ha, hb, cutRule]

@[simp] theorem run_hit (s : V) : run g q (axm s g) = wkRule s q := by
  simp [run,step,pick,fstIdx,sndIdx,axm]

theorem run_miss (s p : V) (hp : p ≠ g) : run g q (axm s p) = axm s p := by
  simp [run,step,pick,sndIdx,axm,hp]

variable {g q} {T U : ArithmeticTheory} [T.Δ₁] [U.Δ₁] {k l : V}

private theorem replay {C : Set V}
    (hq : Finite.Proof U l q g)
    (h : ∀ p : V, p ≠ g → (p ∈ T.Δ₁Class ∨ Finite.Listed k p) →
      p ∈ U.Δ₁Class ∨ Finite.Listed l p)
    (ih : ∀ d ∈ C, fstIdx (run g q d) = fstIdx d ∧ Finite.Derivation U l (run g q d))
    {d : V} (hd : Finite.Phi T k C d) :
    fstIdx (run g q d) = fstIdx d ∧ Finite.Derivation U l (run g q d) := by
  obtain ⟨hs, H⟩ := hd
  rw [Finite.derivation_cases]
  rcases H with (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hv⟩ |
    ⟨s,p,t,a,b,rfl,hpq,⟨ea,ha⟩,⟨eb,hb⟩⟩ |
    ⟨s,p,t,a,rfl,hpq,ea,ha⟩ | ⟨s,p,a,rfl,hall,ea,ha⟩ |
    ⟨s,p,t,a,rfl,he,ht,ea,ha⟩ | ⟨s,a,rfl,es,ha⟩ | ⟨s,a,rfl,es,ha⟩ |
    ⟨s,p,a,b,rfl,⟨ea,ha⟩,⟨eb,hb⟩⟩ | ⟨s,p,rfl,hp,hp'⟩)
  · rw [run_axL]
    exact ⟨rfl,hs,.inl ⟨s,p,rfl,hp,hn⟩⟩
  · rw [run_verum]
    exact ⟨rfl,hs,.inr (.inl ⟨s,rfl,hv⟩)⟩
  · rw [run_and]
    obtain ⟨e,u⟩ := ih a ha
    obtain ⟨e',v⟩ := ih b hb
    refine ⟨by simp, by simpa using hs,?_⟩
    iterate 2 right
    exact .inl ⟨s,p,t,_,_,rfl,hpq,⟨e.trans ea,u⟩,⟨e'.trans eb,v⟩⟩
  · rw [run_or]
    obtain ⟨e,u⟩ := ih a ha
    refine ⟨by simp, by simpa using hs,?_⟩
    iterate 3 right
    exact .inl ⟨s,p,t,_,rfl,hpq,e.trans ea,u⟩
  · rw [run_all]
    obtain ⟨e,u⟩ := ih a ha
    refine ⟨by simp, by simpa using hs,?_⟩
    iterate 4 right
    exact .inl ⟨s,p,_,rfl,hall,e.trans ea,u⟩
  · rw [run_exs]
    obtain ⟨e,u⟩ := ih a ha
    refine ⟨by simp, by simpa using hs,?_⟩
    iterate 5 right
    exact .inl ⟨s,p,t,_,rfl,he,ht,e.trans ea,u⟩
  · rw [run_wk]
    obtain ⟨e,u⟩ := ih a ha
    refine ⟨by simp, by simpa using hs,?_⟩
    iterate 6 right
    exact .inl ⟨s,_,rfl,e.symm ▸ es,u⟩
  · rw [run_shift]
    obtain ⟨e,u⟩ := ih a ha
    refine ⟨by simp, by simpa using hs,?_⟩
    iterate 7 right
    exact .inl ⟨s,_,rfl,e.symm ▸ es,u⟩
  · rw [run_cut]
    obtain ⟨e,u⟩ := ih a ha
    obtain ⟨e',v⟩ := ih b hb
    refine ⟨by simp, by simpa using hs,?_⟩
    iterate 8 right
    exact .inl ⟨s,p,_,_,rfl,⟨e.trans ea,u⟩,⟨e'.trans eb,v⟩⟩
  · by_cases hg : p = g
    · subst p
      rw [run_hit]
      refine ⟨by simp,by simpa using hs,?_⟩
      iterate 6 right
      refine .inl ⟨s,q,rfl,?_,hq.2⟩
      rw [hq.1]
      intro x hx
      rwa [mem_singleton_iff.mp hx]
    · rw [run_miss _ _ _ _ hg]
      refine ⟨rfl,hs,?_⟩
      iterate 9 right
      exact ⟨s,p,rfl,hp,h p hg hp'⟩

/-- No bound on the height of the input proof, on the size of an induction
instance, or on the number of extra axioms. This is the computed output,
not an existential witness at the same sequent. -/
theorem derivation
    (hq : Finite.Proof U l q g)
    (h : ∀ p : V, p ≠ g → (p ∈ T.Δ₁Class ∨ Finite.Listed k p) →
      p ∈ U.Δ₁Class ∨ Finite.Listed l p)
    {d : V} (hd : Finite.Derivation T k d) :
    fstIdx (run g q d) = fstIdx d ∧ Finite.Derivation U l (run g q d) := by
  have hx : 𝚺ᴬ₁-Predicate (fun x : V ↦ Finite.Derivation U l x) :=
    ⟨(Finite.blueprint U).fixpointDef.rew (Rew.embSubsts ![#0,&l]),
      by intro v; simp [Finite.Derivation,(Finite.construction U).eval_fixpointDef,
        Matrix.constant_eq_singleton]⟩
  refine (Finite.construction T).induction (v := ![k]) (Γ := 𝚺)
    (P := fun b ↦ fstIdx (run g q b) = fstIdx b ∧ Finite.Derivation U l (run g q b))
    ?_ ?_ d hd
  · apply Bounding.HierarchySymbol.Definable.and (by definability)
    exact Bounding.HierarchySymbol.DefinablePred.comp hx (by definability)
  · intro C ih x hx'
    exact replay hq h (fun y hy ↦ (ih y hy).2) hx'

theorem proof
    (hq : Finite.Proof U l q g)
    (h : ∀ p : V, p ≠ g → (p ∈ T.Δ₁Class ∨ Finite.Listed k p) →
      p ∈ U.Δ₁Class ∨ Finite.Listed l p)
    {d p : V} (hd : Finite.Proof T k d p) :
    Finite.Proof U l (run g q d) p :=
  let hr := derivation hq h hd.2
  ⟨hr.1.trans hd.1,hr.2⟩

end TruthLib.Checker.Replace
