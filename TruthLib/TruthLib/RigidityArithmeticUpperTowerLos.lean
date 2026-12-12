import TruthLib.RigidityArithmeticUpperTowerSample

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

namespace Compact
open Filter
local notation "𝒰" => hyperfilter ℕ
variable {P : Panel} {i n : ℕ}

noncomputable def coords (e : Fin n → Domain P i) (k : ℕ) : Fin n → ((P k).node i).carrier :=
  fun j => sample (e j) k

@[simp] theorem coords_cons (x : Domain P i) (e : Fin n → Domain P i) (k : ℕ) :
    coords (x :> e) k = sample x k :> coords e k := by
  funext j
  cases j using Fin.cases <;> rfl

theorem sample_term (t : ClosedSemiterm ℒₒᵣ n) (e : Fin n → Domain P i) :
    ∀ᶠ k in 𝒰, sample (t.valb e) k = t.valb (coords e k) := by
  induction t with
  | bvar => exact Eventually.of_forall fun _ => rfl
  | fvar a => exact a.elim
  | func f w ih =>
    cases f with
    | zero => exact sample_zero P i
    | one => exact sample_one P i
    | add =>
      exact ((sample_add ((w 0).valb e) ((w 1).valb e)).and ((ih 0).and (ih 1))).mono
        fun _ h => h.1.trans (congrArg₂ (· + ·) h.2.1 h.2.2)
    | mul =>
      exact ((sample_mul ((w 0).valb e) ((w 1).valb e)).and ((ih 0).and (ih 1))).mono
        fun _ h => h.1.trans (congrArg₂ (· * ·) h.2.1 h.2.2)

theorem sample_atomic {m : ℕ} (r : (ℒₒᵣ).Rel m) (v : Fin m → ClosedSemiterm ℒₒᵣ n)
    (e : Fin n → Domain P i) :
    ((Domain P i) ⊧/e (FirstOrder.Semiformula.rel r v)) ↔
      ∀ᶠ k in 𝒰, ((P k).node i).carrier ⊧/(coords e k) (FirstOrder.Semiformula.rel r v) := by
  cases r with
  | eq =>
    refine (sample_eq ((v 0).valb e) ((v 1).valb e)).trans (event_iff ?_)
    exact ((sample_term (v 0) e).and (sample_term (v 1) e)).mono fun _ h =>
      show _ ↔ (v 0).valb _ = (v 1).valb _ by rw [h.1,h.2]
  | lt =>
    refine (sample_lt ((v 0).valb e) ((v 1).valb e)).trans (event_iff ?_)
    exact ((sample_term (v 0) e).and (sample_term (v 1) e)).mono fun _ h =>
      show _ ↔ (v 0).valb _ < (v 1).valb _ by rw [h.1,h.2]

theorem sample_choice (φ : ArithmeticSemisentence (n+1)) (e : Fin n → Domain P i) :
    ∀ᶠ k in 𝒰, (∃ x, ((P k).node i).carrier ⊧/(x :> coords e k) φ) →
       ((P k).node i).carrier ⊧/(sample (applyOp (.pick n φ) e) k :> coords e k) φ := by
  apply (sample_op (.pick n φ) e).mono
  intro k hk h
  rw [hk]
  exact Classical.epsilon_spec (p:=fun x => ((P k).node i).carrier ⊧/(x :> coords e k) φ) h

theorem sample_exists (φ : ArithmeticSemisentence (n+1)) (e : Fin n → Domain P i) :
    (∃ x, ∀ᶠ k in 𝒰, ((P k).node i).carrier ⊧/(coords (x :> e) k) φ) ↔
      ∀ᶠ k in 𝒰, ∃ x, ((P k).node i).carrier ⊧/(x :> coords e k) φ := by
  simp only [coords_cons]
  exact ⟨fun ⟨x,h⟩ => h.mono fun k hk => ⟨sample x k,hk⟩,
    fun h => ⟨applyOp (.pick n φ) e, h.mp (sample_choice φ e)⟩⟩

theorem sample_forall (φ : ArithmeticSemisentence (n+1)) (e : Fin n → Domain P i) :
    (∀ x, ∀ᶠ k in 𝒰, ((P k).node i).carrier ⊧/(coords (x :> e) k) φ) ↔
      ∀ᶠ k in 𝒰, ∀ x, ((P k).node i).carrier ⊧/(x :> coords e k) φ := by
  simpa only [FirstOrder.Semiformula.Evalb,LogicalConnective.HomClass.map_neg,LogicalConnective.Prop.neg_eq,
    Ultrafilter.eventually_not,not_exists,not_not,←not_forall] using
      not_congr (sample_exists (∼φ) e)

/-- Arithmetic Łoś on the small quotient. For an existential formula,
one row selected by the hull witnesses all the relevant coordinates. -/
theorem los (φ : ArithmeticSemisentence n) (e : Fin n → Domain P i) :
    ((Domain P i) ⊧/e φ) ↔ ∀ᶠ k in 𝒰, ((P k).node i).carrier ⊧/(coords e k) φ := by
  induction φ using FirstOrder.Semiformula.rec' with
  | hverum => exact iff_of_true trivial (Eventually.of_forall fun _ => trivial)
  | hfalsum => exact iff_of_false id (fun h => h.exists.elim fun _ hf => hf)
  | hrel r v => exact sample_atomic r v e
  | hnrel r v => exact (not_congr (sample_atomic r v e)).trans Ultrafilter.eventually_not.symm
  | hand φ ψ ih ih' => exact (and_congr (ih e) (ih' e)).trans eventually_and.symm
  | hor φ ψ ih ih' => exact (or_congr (ih e) (ih' e)).trans Ultrafilter.eventually_or.symm
  | hall φ ih => exact (forall_congr' (fun x => ih (x :> e))).trans (sample_forall φ e)
  | hexs φ ih => exact (exists_congr (fun x => ih (x :> e))).trans (sample_exists φ e)

theorem los_sentence (P : Panel) (i : ℕ) (φ : ArithmeticSentence) :
    (Domain P i)↓[ℒₒᵣ] ⊧ φ ↔ ∀ᶠ k in 𝒰, ((P k).node i).carrier↓[ℒₒᵣ] ⊧ φ := by
  simpa only [models_iff,Matrix.empty_eq] using los φ (![] : Fin 0 → Domain P i)

instance domain_pa : (Domain P i)↓[ℒₒᵣ] ⊧* 𝗣𝗔 :=
  ⟨fun φ h => (los_sentence P i φ).mpr (Eventually.of_forall fun k =>
    (models_theory_iff.mp ((P k).node i).pa) φ h)⟩

end Compact

end TruthLib.RigidityArithmeticUpper.Tower
