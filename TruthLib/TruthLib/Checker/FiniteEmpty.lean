module

public import TruthLib.Checker.Finite

/-!
# Proof-number preservation for an empty extension

We compare the actual least fixed points, not just a finite list of
derivations. Sigma-one induction in Foundation suffices, even for a
nonstandard derivation number. This comparison keeps the base checker fixed.
-/
@[expose] public section
namespace TruthLib.Checker.Finite
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma fixed_mono
    {m n : ℕ} {a : Fixpoint.Blueprint m} {b : Fixpoint.Blueprint n}
    (c : Fixpoint.Construction V a) (e : Fixpoint.Construction V b)
    [c.StrongFinite] [e.StrongFinite] (v : Fin m → V) (w : Fin n → V)
    (h : ∀ C x, c.Φ v C x → e.Φ w C x) :
    ∀ d, c.Fixpoint v d → e.Fixpoint w d := by
  have hw : 𝚺ᴬ₁-Predicate e.Fixpoint w :=
    ⟨b.fixpointDef.rew (Rew.embSubsts (#0 :> fun i ↦ &(w i))),
      by intro f; simp [e.eval_fixpointDef]⟩
  refine c.induction (Γ := 𝚺) (v := v) (P := e.Fixpoint w) hw ?_
  intro C ih x hx
  exact e.case.mpr (e.monotone (fun y hy ↦ (ih y hy).2) (h C x hx))

@[simp] theorem not_listed_empty (p : V) : ¬ Listed 0 p := by
  rintro ⟨_, i, hi, _⟩
  have h0 : lh (0 : V) = 0 := by simpa only [← emptyset_def] using (lh_empty (V := V))
  rw [h0] at hi
  exact not_lt_of_ge zero_le hi

variable (T : ArithmeticTheory) [T.Δ₁]

theorem phi_empty (C : Set V) (d : V) :
    Phi T 0 C d ↔ Bootstrapping.Derivation.Phi T C d := by
  simp [Phi, Bootstrapping.Derivation.Phi]

theorem derivation_empty (d : V) :
    Derivation T 0 d ↔ Bootstrapping.Derivation T d :=
  ⟨fixed_mono (V := V) (construction T) (Bootstrapping.Derivation.construction T)
      ![(0:V)] ![] (fun C x ↦ (phi_empty T C x).mp) d,
   fixed_mono (V := V) (Bootstrapping.Derivation.construction T) (construction T)
      ![] ![(0:V)] (fun C x ↦ (phi_empty T C x).mpr) d⟩

theorem proof_empty (d w : V) :
    Proof T 0 d w ↔ Bootstrapping.Proof T d w :=
  Iff.and Iff.rfl (derivation_empty T d)

theorem provable_empty (w : V) :
    Provable T 0 w ↔ Bootstrapping.Provable T w :=
  exists_congr fun d ↦ proof_empty T d w

variable {T} {U : ArithmeticTheory} [U.Δ₁] {k l : V}

/-- Unlike a simulation of leaves by derivations, actual leaf inclusion
allows the same proof number to be retained. -/
theorem derivation_mono
    (h : ∀ p : V, (p ∈ T.Δ₁Class ∨ Listed k p) → p ∈ U.Δ₁Class ∨ Listed l p) :
    ∀ d, Derivation T k d → Derivation U l d := by
  apply fixed_mono (V := V) (construction T) (construction U) ![k] ![l]
  intro C x
  change Phi T k C x → Phi U l C x
  rintro ⟨hs,H⟩
  refine ⟨hs,?_⟩
  revert H
  iterate 9 apply Or.imp_right
  rintro ⟨s,p,e,hp,ha⟩
  exact ⟨s,p,e,hp,h p ha⟩

theorem derivation_of_base {d : V} (hd : Bootstrapping.Derivation T d) :
    Derivation T k d :=
  derivation_mono (T := T) (k := 0) (fun p h ↦ .inl (h.resolve_right (not_listed_empty p)))
    d ((derivation_empty T d).mpr hd)

end TruthLib.Checker.Finite
