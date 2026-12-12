import AlphaCentauri.Model.Basic
import Foundation.FirstOrder.Tarski.Ultraproduct

namespace TruthLib.NonprimeExtension
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Filter
universe u

variable (K : Type) [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private noncomputable def 𝒰 : Ultrafilter (ℕ) := hyperfilter _
private abbrev Raw := Tarski.Structure.Uprod (fun _ : ℕ => K) (𝒰 : Ultrafilter (ℕ))

private instance rawModel : (Raw K)↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ := ⟨by
  intro σ hs
  apply models_Uprod.mpr
  have h : K↓[ℒₒᵣ] ⊧ σ := Semantics.modelsSet_iff.mp (inferInstance : K↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ) hs
  have hs : {i : ℕ | K↓[ℒₒᵣ] ⊧ σ} = Set.univ := Set.eq_univ_of_forall (fun _ => h)
  rw [hs]
  exact Filter.univ_mem⟩

private abbrev Ext := Tarski.Structure.Eq.QuotEq ℒₒᵣ (Raw K)

@[instance_reducible] private noncomputable def ops : ORingStructure (Ext K) where
  zero := Tarski.Structure.func (L := ℒₒᵣ) Language.Zero.zero ![]
  one := Tarski.Structure.func (L := ℒₒᵣ) Language.One.one ![]
  add a b := Tarski.Structure.func (L := ℒₒᵣ) Language.Add.add ![a,b]
  mul a b := Tarski.Structure.func (L := ℒₒᵣ) Language.Mul.mul ![a,b]
  lt a b := Tarski.Structure.rel (L := ℒₒᵣ) Language.LT.lt ![a,b]

private theorem canonicalStruc :
    @inferInstance (Tarski.Structure ℒₒᵣ (Ext K)) (by letI := ops K; infer_instance) = (inferInstance : Tarski.Structure ℒₒᵣ (Ext K)) := by
  apply Tarski.Structure.ext
  · funext k f v
    cases f <;> rfl
  · funext k r v
    cases r with
    | eq =>
      change ((v 0 = v 1) : Prop) = Tarski.Structure.rel (L := ℒₒᵣ) Language.Eq.eq v
      rw [Matrix.fun_eq_vec_two (v := v)]
      exact propext (Tarski.Structure.Eq.QuotEq.rel_eq (v 0) (v 1)).symm
    | lt => rfl

private noncomputable def diagonal (x : K) : Ext K :=
  Quotient.mk _ (⟨fun _ => x⟩ : Raw K)

private theorem diagonal_eval {n ξ} (φ : Semiformula ℒₒᵣ ξ n) (v : Fin n → K) (f : ξ → K) :
    φ.Eval (diagonal K ∘ v) (diagonal K ∘ f) ↔ φ.Eval v f := by
  change φ.Eval (M := Ext K) (fun i => Quotient.mk _ (⟨fun _ => v i⟩ : Raw K))
    (fun i => Quotient.mk _ (⟨fun _ => f i⟩ : Raw K)) ↔ _
  rw [Tarski.Structure.Eq.QuotEq.eval_mk, Semiformula.eval_Uprod]
  by_cases h : φ.Eval v f <;> simp [h]
  exact Filter.univ_mem (f := (𝒰 : Ultrafilter ℕ).toFilter)

private theorem diagonal_rel {k} (r : (ℒₒᵣ).Rel k) (v : Fin k → K) :
    Tarski.Structure.rel (M := Ext K) r (diagonal K ∘ v) ↔ Tarski.Structure.rel r v := by
  change Tarski.Structure.rel (M := Ext K) r
    (fun i => Quotient.mk _ (⟨fun _ => v i⟩ : Raw K)) ↔ _
  rw [Tarski.Structure.Eq.QuotEq.rel_mk]
  change {i : ℕ | Tarski.Structure.rel r v} ∈ (𝒰 : Ultrafilter ℕ) ↔ _
  by_cases h : Tarski.Structure.rel r v <;> simp [h]
  exact Filter.univ_mem (f := (𝒰 : Ultrafilter ℕ).toFilter)

private noncomputable def diagonalEmb : K ≼ₑ[ℒₒᵣ] Ext K where
  emb := {
    toFun := diagonal K
    toFun_inj := by
      intro a b h
      have h' := Tarski.Structure.Eq.of_eq_of.mp h
      change {i : ℕ | a = b} ∈ (𝒰 : Ultrafilter ℕ) at h'
      by_contra hn
      simp [hn] at h'
    func' := by
      intro k g v
      exact (Tarski.Structure.Eq.QuotEq.funk_mk g (fun i => (⟨fun _ => v i⟩ : Raw K))).symm
    rel' := fun r v => (diagonal_rel K r v).mpr
    rel_inv' := fun r v => (diagonal_rel K r v).mp
  }
  isElementary := fun {_} {φ} _ v f => diagonal_eval K φ v f

private def embFun {L : Language} {M N : Type} [Tarski.Structure L M]
    (s : Tarski.Structure L N) (e : @ElementarySubstructure L M N _ s) (x : M) : N :=
  let _ := s
  e.emb x

private theorem transport_emb {L : Language} {M N : Type} [Tarski.Structure L M]
    {s t : Tarski.Structure L N} (eqn : s = t) (e : @ElementarySubstructure L M N _ s)
    (x : M) :
    embFun t (Eq.mp (congrArg (fun z => @ElementarySubstructure L M N _ z) eqn) e) x =
      embFun s e x := by
  subst t
  rfl

/-- Elementary extension with a new element below b. The ultrapower
realizes the elementary-diagram type: each finite set of exclusions misses
infinitely many standard numerals below b. -/
theorem exists_elementary_newBelow (b : K) (hb : ∀ n : ℕ, (n : K) < b) :
    ∃ (N : Type) (o : ORingStructure N),
      let _ := o
      ∃ (e : K ≼ₑ[ℒₒᵣ] N), N↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧
        ∃ a : N, a < e b ∧ ∀ x : K, e x ≠ a := by
  let a : Raw K := ⟨fun i => (i : K)⟩
  refine ⟨Ext K, ops K, ?_⟩
  let _ := ops K
  let e : K ≼ₑ[ℒₒᵣ] Ext K := Eq.mp
    (congrArg (fun z => @ElementarySubstructure ℒₒᵣ K (Ext K) _ z) (canonicalStruc K).symm) (diagonalEmb K)
  have he (x : K) : e.emb x = diagonal K x :=
    transport_emb (canonicalStruc K).symm (diagonalEmb K) x
  refine ⟨e, ?_, Quotient.mk _ a, ?_, ?_⟩
  · exact ⟨fun σ h => (IsElementary.models_iff e.isElementary σ).mpr (Semantics.ModelsSet.models _ h)⟩
  · rw [he]
    change @Tarski.Structure.rel ℒₒᵣ (Ext K) Tarski.Structure.Eq.QuotEq.struc 2 Language.LT.lt
      (fun i : Fin 2 => Quotient.mk _ (![a,⟨fun _ => b⟩] i : Raw K))
    rw [Tarski.Structure.Eq.QuotEq.rel_mk]
    change {i : ℕ | (i : K) < b} ∈ (𝒰 : Ultrafilter _)
    have hset : {i : ℕ | (i : K) < b} = Set.univ := Set.eq_univ_of_forall (fun i => hb i)
    rw [hset]; exact Filter.univ_mem
  · intro x heq
    rw [he] at heq
    have h := Tarski.Structure.Eq.of_eq_of.mp heq
    change {i : ℕ | x = (i : K)} ∈ (𝒰 : Ultrafilter _ ) at h
    have hfin : {i : ℕ | x = (i : K)}.Finite := by
      apply Set.Subsingleton.finite
      intro i hi j hj

      exact Nat.cast_injective (R := K) (hi.symm.trans hj)
    exact (Ultrafilter.compl_mem_iff_notMem.mp (hyperfilter_le_cofinite hfin.compl_mem_cofinite)) h
end TruthLib.NonprimeExtension
