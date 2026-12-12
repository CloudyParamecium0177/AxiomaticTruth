import AlphaCentauri.ToFoundation.FirstOrder.Model.EndExtension

/-!
# End extensions along an elementary chain

For any first-order language and any family of bounding operators, all
steps are end extensions iff every stage is an initial segment of the
union. No arithmetical theory or cardinality bound on the stages is
required. The union, embeddings and notion of initiality are upstream's.
-/
namespace TruthLib.ModelTheory.EndChains
open FFL FFL.FirstOrder Tarski.Structure
universe u
variable {L : Language} {ℬ : Bounding L}
variable {M N : Type u} [Tarski.Structure L M] [Tarski.Structure L N]

/-- Full elementarity transports the bounding operator even if the
operator itself has quantifiers. The parameter assignment is external. -/
theorem operator_iff {ι : M ↪ₛ[L] N} (el : IsElementary (fun {_} _ => True) ι)
    (R : Semiformula.Operator L 2) (x y : M) : R.val ![x,y] ↔ R.val ![ι x,ι y] := by
  simpa [Semiformula.Operator.val, Matrix.comp_vecCons''] using
    (el (φ:=Rewriting.emb R.sentence) trivial ![x,y] (fun _ => x)).symm

variable (C : ElementaryChain.{u} L) {m n : ℕ}

/-- Initiality along arbitrary finite transitions. -/
theorem map_initial (steps : ∀ i, ℬ.IsInitial (C.step i).emb) (h : m ≤ n) :
    ℬ.IsInitial (C.map h).emb where
  operator_iff _ := operator_iff (C.map h).isElementary _
  initial := by
    intro R hR x y hy
    induction n, h using Nat.le_induction with
    | base => exact ⟨y,C.map_self y⟩
    | succ n h ih =>
      rw [C.map_succ h] at hy
      obtain ⟨z,rfl⟩ := (steps n).initial hR (C.map h x) y hy
      obtain ⟨w,hw⟩ := ih z (((steps n).operator_iff hR _ _).mpr hy)
      exact ⟨w,by rw [C.map_succ h,hw]⟩

/-- Nothing below an old bound is added at the direct limit. -/
theorem of_initial (steps : ∀ i, ℬ.IsInitial (C.step i).emb) (n : ℕ) :
    ℬ.IsInitial (C.of n) where
  operator_iff _ := operator_iff (C.isElementary_of n) _
  initial := by
    intro R hR x y hy
    obtain ⟨k,h,z,rfl⟩ := C.exists_eq_of_le n y
    rw [←C.of_map h x] at hy
    have hz := (operator_iff (C.isElementary_of k) R z (C.map h x)).mpr hy
    obtain ⟨w,hw⟩ := (map_initial C steps h).initial hR x z hz
    exact ⟨w,by rw [←hw,C.of_map]⟩

/-- The converse only needs initiality of the domain stage in the union. -/
theorem map_initial_of_initial (hn : ℬ.IsInitial (C.of m)) (h : m ≤ n) :
    ℬ.IsInitial (C.map h).emb where
  operator_iff _ := operator_iff (C.map h).isElementary _
  initial := by
    intro R hR x y hy
    have h₁ := (operator_iff (C.isElementary_of n) R y (C.map h x)).mp hy
    rw [C.of_map] at h₁
    obtain ⟨z,hz⟩ := hn.initial hR x (C.of n y) h₁
    exact ⟨z,EmbeddingClass.map_inj (C.of n) ((C.of_map h z).trans hz)⟩

theorem initial_iff :
    (∀ i, ℬ.IsInitial (C.step i).emb) ↔ (∀ i, ℬ.IsInitial (C.of i)) := by
  refine ⟨of_initial C,fun h i => ?_⟩
  refine ⟨fun {_} _ => operator_iff (C.step i).isElementary _,?_⟩
  intro R hR x y hy
  have eq (u : C i) : C.map i.le_succ u = C.step i u := by
    simpa only [C.map_self] using C.map_succ (le_refl i) u
  rw [←eq x] at hy
  obtain ⟨z,hz⟩ := (map_initial_of_initial C (h i) i.le_succ).initial hR x y hy
  exact ⟨z,(eq z).symm.trans hz⟩

end TruthLib.ModelTheory.EndChains
