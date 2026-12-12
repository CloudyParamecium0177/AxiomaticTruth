module

public import TruthLib.Checker.LegacyPA
public import TruthLib.Checker.FiniteEmpty

/-!
# Internal provability with the same arbitrary internal list of extra axioms

The argument for changing the base is the internal analogue of replacing
axiom leaves. In contrast to a Lean list of standard axioms, the extra
list here need not be standard or bounded by a standard number.
No uniform proof-producing algorithm is claimed by the existential transfer.
-/
@[expose] public section
namespace TruthLib.Checker.Finite
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (T : ArithmeticTheory) [T.Δ₁]

/-- The end-sequent is retained as a number, not re-encoded. -/
def Derivable (k s : V) : Prop := ∃ d, fstIdx d = s ∧ Derivation T k d

private noncomputable def derivableFormula : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “k s. ∃ d, !fstIdxDef s d ∧ !(blueprint T).fixpointDef d k”

instance derivable_definable : 𝚺ᴬ₁-Relation[V] Derivable T := by
  have hx : 𝚺ᴬ₁-Relation[V] Derivable T via derivableFormula T := .mk fun v ↦ by
    simp [derivableFormula,Derivable,Derivation,(construction T).eval_fixpointDef,eq_comm,
      Matrix.constant_eq_singleton]
  exact hx.to_definable


variable {T} {U : ArithmeticTheory} [U.Δ₁]

private theorem replace_step {k : V}
    (h : ∀ p ∈ T.Δ₁Class (V := V), IsFormula ℒₒᵣ p → Bootstrapping.Provable U p)
    {C : Set V} (ih : ∀ d ∈ C, Derivable U k (fstIdx d)) {d : V} (hd : Phi T k C d) :
    Derivable U k (fstIdx d) := by
  obtain ⟨hs, H⟩ := hd
  rcases H with (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hv⟩ |
    ⟨s,p,q,dp,dq,rfl,hpq,⟨ep,hp⟩,⟨eq,hq⟩⟩ |
    ⟨s,p,q,dpq,rfl,hpq,ep,hp⟩ | ⟨s,p,dp,rfl,ha,ep,hp⟩ |
    ⟨s,p,t,dp,rfl,he,ht,ep,hp⟩ | ⟨s,b,rfl,es,hb⟩ | ⟨s,b,rfl,es,hb⟩ |
    ⟨s,p,d₁,d₂,rfl,⟨e₁,h₁⟩,⟨e₂,h₂⟩⟩ | ⟨s,p,rfl,hp,ha⟩)
  · exact ⟨axL s p,rfl,(derivation_cases U k _).mpr ⟨hs,.inl ⟨s,p,rfl,hp,hn⟩⟩⟩
  · exact ⟨verumIntro s,rfl,(derivation_cases U k _).mpr ⟨hs,.inr (.inl ⟨s,rfl,hv⟩)⟩⟩
  · obtain ⟨a,ea,ha⟩ := ih dp hp
    obtain ⟨b,eb,hb⟩ := ih dq hq
    simp only [fstIdx_andIntro] at hs ⊢
    refine ⟨andIntro s p q a b,by simp,(derivation_cases U k _).mpr ⟨by simpa using hs,?_⟩⟩
    exact .inr (.inr (.inl ⟨s,p,q,a,b,rfl,hpq,⟨ea.trans ep,ha⟩,⟨eb.trans eq,hb⟩⟩))
  · obtain ⟨a,ea,ha⟩ := ih dpq hp
    simp only [fstIdx_orIntro] at hs ⊢
    refine ⟨orIntro s p q a,by simp,(derivation_cases U k _).mpr ⟨by simpa using hs,?_⟩⟩
    exact .inr (.inr (.inr (.inl ⟨s,p,q,a,rfl,hpq,ea.trans ep,ha⟩)))
  · obtain ⟨a,ea,ha'⟩ := ih dp hp
    simp only [fstIdx_allIntro] at hs ⊢
    refine ⟨allIntro s p a,by simp,(derivation_cases U k _).mpr ⟨by simpa using hs,?_⟩⟩
    iterate 4 right
    exact .inl ⟨s,p,a,rfl,ha,ea.trans ep,ha'⟩
  · obtain ⟨a,ea,ha⟩ := ih dp hp
    simp only [fstIdx_exsIntro] at hs ⊢
    refine ⟨exsIntro s p t a,by simp,(derivation_cases U k _).mpr ⟨by simpa using hs,?_⟩⟩
    iterate 5 right
    exact .inl ⟨s,p,t,a,rfl,he,ht,ea.trans ep,ha⟩
  · obtain ⟨a,ea,ha⟩ := ih b hb
    simp only [fstIdx_wkRule] at hs ⊢
    refine ⟨wkRule s a,by simp,(derivation_cases U k _).mpr ⟨by simpa using hs,?_⟩⟩
    iterate 6 right
    exact .inl ⟨s,a,rfl,ea.symm ▸ es,ha⟩
  · obtain ⟨a,ea,ha⟩ := ih b hb
    simp only [fstIdx_shiftRule] at hs ⊢
    refine ⟨shiftRule s a,by simp,(derivation_cases U k _).mpr ⟨by simpa using hs,?_⟩⟩
    iterate 7 right
    exact .inl ⟨s,a,rfl,ea.symm ▸ es,ha⟩
  · obtain ⟨a,ea,ha⟩ := ih d₁ h₁
    obtain ⟨b,eb,hb⟩ := ih d₂ h₂
    simp only [fstIdx_cutRule] at hs ⊢
    refine ⟨cutRule s p a b,by simp,(derivation_cases U k _).mpr ⟨by simpa using hs,?_⟩⟩
    iterate 8 right
    exact .inl ⟨s,p,a,b,rfl,⟨ea.trans e₁,ha⟩,⟨eb.trans e₂,hb⟩⟩
  · rcases ha with hbase | hlist
    · simp only [fstIdx_axm] at hs ⊢
      obtain ⟨b,eb,hb⟩ := Bootstrapping.Derivable.wk hs
        (by intro x hx; rwa [mem_singleton_iff.mp hx]) (h p hbase (hs p hp))
      exact ⟨b,eb,derivation_of_base hb⟩
    · refine ⟨axm s p,rfl,(derivation_cases U k _).mpr ⟨hs,?_⟩⟩
      iterate 9 right
      exact ⟨s,p,rfl,hp,.inr hlist⟩

/-- Base axioms are replayed by derivations; the added hypotheses are
copied literally. The induction predicate is Σ₁, allowing arbitrary internal
proof heights. -/
theorem of_base_simulation
    (h : ∀ p ∈ T.Δ₁Class (V := V), IsFormula ℒₒᵣ p → Bootstrapping.Provable U p)
    {k s : V} (hd : Derivable T k s) : Derivable U k s := by
  obtain ⟨d,rfl,hder⟩ := hd
  refine (construction T).induction (v := ![k]) (Γ := 𝚺)
    (P := fun b ↦ Derivable U k (fstIdx b)) (by definability) ?_ d hder
  intro C ih x hx
  exact replace_step h (fun y hy ↦ (ih y hy).2) hx

theorem same_list_derivable_iff (k s : V) :
    Derivable Legacy.pa k s ↔ Derivable 𝗣𝗔 k s :=
  ⟨of_base_simulation Legacy.old_leaf, of_base_simulation Legacy.new_leaf⟩

theorem same_list_provable_iff (k p : V) :
    Provable Legacy.pa k p ↔ Provable 𝗣𝗔 k p :=
  same_list_derivable_iff k {p}

theorem isigma1_proves_same_list_iff :
    𝗜𝚺₁ ⊢ ∀¹* (provabilityFormula Legacy.pa 🡘 provabilityFormula 𝗣𝗔) := by
  apply provable_iff_of_models_iff.{0}
  intro W _ _ e
  exact (provabilityFormula_exact Legacy.pa e).trans
    ((same_list_provable_iff (e 0) (e 1)).trans (provabilityFormula_exact 𝗣𝗔 e).symm)

end TruthLib.Checker.Finite
