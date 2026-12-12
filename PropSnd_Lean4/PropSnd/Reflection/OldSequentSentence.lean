import PropSnd.Reflection.OldNamedDisjunction
import PropSnd.Reflection.GlobalNamedFixedChart
import PropSnd.Reflection.OldProofTrace

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code HierarchySymbol
set_option maxHeartbeats 700000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private noncomputable def rowCode (N : V → V) (s i : V) : V := by
  classical
  exact if i ∈ s then N i else Code.neg zeroEq

private instance (N : V → V) [𝚺₁-Function₁ N] : 𝚺₁-Function₂ (rowCode N) := by
  apply LO.FirstOrder.Arithmetic.HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 3 → V =>
      (v 2 ∈ v 1 ∧ v 0 = N (v 2)) ∨ (v 2 ∉ v 1 ∧ v 0 = Code.neg zeroEq))
  · unfold zeroEq Code.neg Code.eqn
    definability
  · intro v
    by_cases h : v 2 ∈ v 1 <;> simp [rowCode,h]

private theorem tab_spec_exists (N : V → V) [𝚺₁-Function₁ N] (s : V) :
    ∃ v, len v = s ∧ ∀ i < s, nth v i = rowCode N s i :=
  sigmaOne_skolem_vec (R := fun i y : V => y = rowCode N s i)
    (by
      letI : 𝚺₁-Function₂ (rowCode N) := inferInstance
      have h : 𝚺₁-Function₁ (rowCode N s) :=
        DefinableFunction₂.comp (F := rowCode N) (DefinableFunction.const s) (DefinableFunction.var 0)
      exact Definable.retraction h (![1,0] : Fin 2 → Fin 2)) (fun i _ => ⟨_,rfl⟩)

private noncomputable def namedRows (N : V → V) [𝚺₁-Function₁ N] (s : V) : V :=
  Classical.choose (tab_spec_exists N s)

private theorem namedRows_spec (N : V → V) [𝚺₁-Function₁ N] (s : V) :
    len (namedRows N s) = s ∧ ∀ i < s, nth (namedRows N s) i = rowCode N s i :=
  Classical.choose_spec (tab_spec_exists N s)

private instance (N : V → V) [𝚺₁-Function₁ N] : 𝚺₁-Function₁ (namedRows N) := by
  apply LO.FirstOrder.Arithmetic.HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 2 → V =>
      len (v 0) = v 1 ∧ ∀ i < v 1, nth (v 0) i = rowCode N (v 1) i)
  · have h : 𝚺₁-Function₂ (rowCode N) := inferInstance
    definability
  · intro v
    have h := namedRows_spec N (v 1)
    constructor
    · intro eq
      change v 0 = namedRows N (v 1) at eq
      rw [eq]
      exact h
    · intro hv
      apply nth_ext' (v 1) hv.1 h.1
      intro i hi
      exact (hv.2 i hi).trans (h.2 i hi).symm

/-- Exact proof checker bitset, with nonmembers read as false. Enumeration
length is bounded by the bitset code itself, not by an external finite list. -/
noncomputable def namedSetMatrix (N : V → V) [𝚺₁-Function₁ N] (s : V) : V :=
  namedFold (namedRows N s) s

instance (N : V → V) [𝚺₁-Function₁ N] : 𝚺₁-Function₁ (namedSetMatrix N) := by
  unfold namedSetMatrix namedFold
  haveI : 𝚺₁-Function₁ (namedFoldP.eval : V → V) := (Program.impl (V := V) namedFoldP).spec.to_definable
  exact DefinableFunction₁.comp (F := (namedFoldP.eval : V → V))
    (DefinableFunction₂.comp (F := pair) (DefinableFunction.var 0)
      (inferInstanceAs (𝚺₁-Function₁ (namedRows N))))

private theorem namedSetMatrix_scope (N : V → V) [𝚺₁-Function₁ N] (g s : V)
    (h : ∀ p ∈ s, ∀ x r, g ≤ x → replace x r (N p) = N p) :
    ∀ x r, g ≤ x → replace x r (namedSetMatrix N s) = namedSetMatrix N s := by
  have hs := namedRows_spec N s
  apply namedFold_scope (namedRows N s) g _ s hs.1.ge
  intro i hi x r hx
  rw [hs.1] at hi
  rw [hs.2 i hi]
  unfold rowCode
  split
  · rename_i hm
    exact h i hm x r hx
  · simp [zeroEq]

private theorem namedSetMatrix_truth {T : V → Prop}
    (cl : Clauses T) (od : OuterDisj T) (ind : ThetaInduction T)
    (N : V → V) [𝚺₁-Function₁ N] (s e : V) :
    Dx (Dof T) (namedSetMatrix N s) e ↔ SeqSat (fun p e => Dx (Dof T) (N p) e) s e := by
  let cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  unfold namedSetMatrix SeqSat
  rw [namedFold_truth cl od ind]
  constructor
  · rintro ⟨i,hi,h⟩
    rw [(namedRows_spec N s).2 i hi] at h
    unfold rowCode at h
    split at h
    · exact ⟨i,by assumption,h⟩
    · simp [Code.zeroEq, Dx_neg cs, Dx_eqn cs] at h
  · rintro ⟨i,hi,h⟩
    refine ⟨i,lt_of_mem hi,?_⟩
    rw [(namedRows_spec N s).2 i (lt_of_mem hi)]
    simpa [rowCode,hi] using h

private def denseEnvRow : Program := .call lookupP (.pair Program.par Program.k)

private theorem exists_dense_env (g e : V) :
    ∃ w, len w = g ∧ ∀ i < g, lookupE (namedEnv g w) i = lookupE e i := by
  refine ⟨Program.tab denseEnvRow g e, by simp,?_⟩
  intro i hi
  rw [namedEnv_lookup_lt hi, Program.tab_entry _ _ _ _ hi]
  simp [denseEnvRow, lookupP, lookupE, lookupUpTo, Program.par, Program.k]

/-- Compiler from a genuine Foundation proof-checker sequent code to one
named truth sentence. Scope of the formula decoder is deliberately explicit. -/
noncomputable def namedSetSentence (N g : V → V) [𝚺₁-Function₁ N] (s : V) : V :=
  oldBoundClosure (g s) (namedSetMatrix N s)

instance (N g : V → V) [𝚺₁-Function₁ N] [𝚺₁-Function₁ g] :
    𝚺₁-Function₁ (namedSetSentence N g) := by
  unfold namedSetSentence oldBoundClosure namedOpenPrefix
  haveI : 𝚺₁-Function₁ (namedOpenP.eval : V → V) := (Program.impl (V := V) namedOpenP).spec.to_definable
  have hg : 𝚺₁-Function₁ g := inferInstance
  have hm : 𝚺₁-Function₁ (namedSetMatrix N) := inferInstance
  have hp : 𝚺₁-Function₁ (fun s => pair (g s) (namedSetMatrix N s)) :=
    DefinableFunction₂.comp (F := pair) hg hm
  have hpp : 𝚺₁-Function₁ (fun s => pair (g s) (pair (g s) (namedSetMatrix N s))) :=
    DefinableFunction₂.comp (F := pair) hg hp
  have hn : 𝚺₁-Function₁ (fun s => namedOpenP.eval (pair (g s) (pair (g s) (namedSetMatrix N s)))) :=
    DefinableFunction₁.comp (F := (namedOpenP.eval : V → V)) hpp
  have hq : 𝚺₁-Function₂ (Code.allQ : V → V → V) := by unfold Code.allQ; definability
  exact DefinableFunction₂.comp (F := Code.allQ) hg hn

theorem namedSetSentence_sent (N g : V → V) [𝚺₁-Function₁ N] (s : V)
    (h : ∀ p ∈ s, ∀ x r, g s ≤ x → replace x r (N p) = N p) :
    Sent (namedSetSentence N g s) :=
  oldBoundClosure_sent _ _ (namedSetMatrix_scope N _ _ h)

theorem namedSetSentence_truth {T : V → Prop}
    (cl : Clauses T) (ind : ThetaInduction T)
    (N g : V → V) [𝚺₁-Function₁ N] (s : V)
    (h : ∀ p ∈ s, ∀ x r, g s ≤ x → replace x r (N p) = N p) :
    T (namedSetSentence N g s) ↔ ∀ e, SeqSat (fun p e => Dx (Dof T) (N p) e) s e := by
  have hscope := namedSetMatrix_scope N (g s) s h
  have od := exactDisjunctionH cl (propRefH_of_induction cl ind).sndH
  unfold namedSetSentence
  rw [oldBoundClosure_valuations cl ind _ _ hscope]
  constructor
  · intro hs e
    obtain ⟨w,hw,hd⟩ := exists_dense_env (g s) e
    apply (namedSetMatrix_truth cl od ind N s e).mp
    apply (Dx_congr _ (fun i hi => hd i (lt_of_not_ge (fun he => by
      obtain ⟨r,hr⟩ := hi
      exact hr (hscope i r he))))).mp
    exact hs w hw
  · intro hs w _
    exact (namedSetMatrix_truth cl od ind N s _).mpr (hs _)

end PropSnd.Reflection.OldKernel
