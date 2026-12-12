import PropSnd.NumeralRule.NativeGroundMarker
import PropSnd.Witness.Functional

/-! Arithmetic and truth facts used by all single-test retractions.
No Gödel sentence, selected checker or marked model is assumed. -/
namespace PropSnd.NumeralRule.NativeExpanded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PositiveHistory PropSnd.Witness Code
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open private eq_nat_of_le from PropSnd.NumeralRule.PositiveHistoryVectorParity in
theorem changed_nonstandard {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (ρ : Program) (fixes : ∀ n : ℕ, ρ.eval (n:V) = (n:V)) (U : V → Prop)
    (e : V) (yes : U e) (no : ¬ U (ρ.eval e)) : ∀ n : ℕ, (n:V) < e := by
  intro n
  apply lt_of_not_ge
  intro h
  obtain ⟨k,he⟩ := eq_nat_of_le n e h
  apply no
  rw [he,fixes,←he]
  exact yes

def untypedCT0 : Theory L := Cbase + inductionRaw
def untypedTheory : Theory L := untypedCT0 + {regSentence}

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {U T : V → Prop}

theorem untyped_model :
    (expanded U).toStruc ⊧* untypedCT0 ↔ Clauses U ∧ IDelta0 U := by
  letI := expanded U
  change V ⊧ₘ* untypedCT0 ↔ _
  constructor
  · intro h
    obtain ⟨hc,hi⟩ := ModelsTheory.add_iff.mp h
    exact ⟨extractClauses _ (hc.models_set (Or.inr (Set.mem_singleton _))),
      models_inductionRaw_iff.mp hi⟩
  · rintro ⟨cl,ind⟩
    refine ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr ⟨models_PAL_expanded U,?_⟩,
      models_inductionRaw_iff.mpr ind⟩
    apply modelsTheory_iff.mpr
    intro σ hσ
    rw [Set.mem_singleton_iff.mp hσ]
    exact Standard.satisfies_clauseSentence cl

theorem untyped_reg_model :
    (expanded U).toStruc ⊧* untypedTheory ↔
      (expanded U).toStruc ⊧* untypedCT0 ∧ Simul.Reg U := by
  constructor
  · intro h
    exact ⟨⟨fun _ hσ => h.models_set (Or.inl hσ)⟩,
      models_regSentence.mp (h.models_set (Or.inr (Set.mem_singleton _)))⟩
  · rintro ⟨ct,rg⟩
    constructor
    intro σ h
    rcases h with h | h
    · exact ct.models_set h
    · rw [Set.mem_singleton_iff.mp h]
      exact models_regSentence.mpr rg

theorem clauses_agree (cl : Clauses U)
    (agree : ∀ f, Sent f → (T f ↔ U f)) : Clauses T where
  atom l r hl hr := (agree _ (fun x w => by rw [sub_eqn,hl x w,hr x w])).trans (cl.atom l r hl hr)
  neg f hf := (agree _ (sentNeg _ hf)).trans ((cl.neg _ hf).trans (agree _ hf).not.symm)
  and f g hf hg := (agree _ (sentAnd _ _ hf hg)).trans
    ((cl.and _ _ hf hg).trans (and_congr (agree _ hf).symm (agree _ hg).symm))
  allQ v p hp := (agree _ hp).trans
    ((cl.allQ _ _ hp).trans (forall_congr' fun a => (agree _ (sentInstance hp a)).symm))

theorem reg_agree (rg : Simul.Reg U)
    (agree : ∀ f, Sent f → (T f ↔ U f)) : Simul.Reg T := by
  intro f xs ts us d l r terms ht hu
  exact (agree _ ht).trans ((rg _ _ _ _ d l r terms ht hu).trans (agree _ hu).symm)

def trimProgram : Program := .condEq .sentenceTest .one .arg (.neg (.eqn .zero .zero))

theorem trim_eval (cl : Clauses U) (f : V) : Ts U f ↔ U (trimProgram.eval f) := by
  by_cases h : Sent f
  · simp [Ts,h,trimProgram,(Program.sentencePass f).mpr h]
  · have n : ¬ U (Code.neg (zeroEq : V)) := fun u => (cl.neg _ sentZeroEq).mp u cl.atomTrue
    simpa [Ts,h,trimProgram,mt (Program.sentencePass f).mp h,zeroEq] using n

theorem trim_model (h : (expanded U).toStruc ⊧* untypedCT0) :
    (expanded (Ts U)).toStruc ⊧* CT0 := by
  obtain ⟨cl,ind⟩ := untyped_model.mp h
  have ct := clauses_agree (T:=Ts U) cl (fun _ hs => ⟨And.right,fun u => ⟨hs,u⟩⟩)
  have it : IDelta0 (Ts U) := idelta0_transfer trimProgram.eval (trim_eval cl) ind
  letI := expanded (Ts U)
  exact ModelsTheory.add_iff.mpr ⟨models_CTminus_old.mpr ⟨ct,fun _ h => h.1⟩,
    models_inductionRaw_iff.mpr it⟩

theorem untyped_reg (h : (expanded U).toStruc ⊧* untypedCT0) : Simul.Reg U :=
  reg_agree (NativeRankSource.raw_reg (trim_model h)) fun _ hs =>
    ⟨fun u => ⟨hs,u⟩,And.right⟩

theorem untyped_of_typed (h : (expanded U).toStruc ⊧* CT0) :
    (expanded U).toStruc ⊧* untypedTheory := by
  refine untyped_reg_model.mpr ⟨?_,NativeRankSource.raw_reg h⟩
  constructor
  rintro σ (hc | hi)
  · exact h.models_set (Cbase_sub_CT0 hc)
  · exact h.models_set (Or.inr hi)

/-- The actual precomposition, not its restriction to sentences. -/
theorem untyped_preserves_test (test : Program) (h : (expanded U).toStruc ⊧* untypedCT0) :
    (expanded fun s => U ((rhoActual test descentMajorant).eval s)).toStruc ⊧* untypedCT0 := by
  have hct : (expanded fun s => Ts U ((rhoActual test descentMajorant).eval s)).toStruc ⊧* CT0 :=
    (NativeRankSource.raw_preserves (trim_model h) test).1
  have cl := extractClauses _ (hct.models_set (Cbase_sub_CT0 (Or.inr (Set.mem_singleton _))))
  apply untyped_model.mpr
  refine ⟨clauses_agree cl ?_,idelta0_transfer (rhoActual test descentMajorant).eval (fun _ => Iff.rfl) (untyped_model.mp h).2⟩
  intro f hf
  exact ⟨fun u => ⟨rhoActual_sent test descentMajorant hf,u⟩,And.right⟩

def Presentation (E : Theory L) : Prop :=
  E = rigidityTheory ∨ E = untypedTheory ∨ E = CT0 ∨ E = untypedCT0

theorem Presentation.sub {E : Theory L} (e : Presentation E) : Cbase ⊆ E := by
  rcases e with rfl | rfl | rfl | rfl
  · exact Cbase_sub_CT0.trans Set.subset_union_left
  · exact Set.subset_union_left.trans Set.subset_union_left
  · exact Cbase_sub_CT0
  · exact Set.subset_union_left

theorem Presentation.of_typed {E : Theory L} (e : Presentation E)
    {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0) : (expanded U).toStruc ⊧* E := by
  rcases e with rfl | rfl | rfl | rfl
  · exact (models_rigidityTheory U).mpr ⟨ct,NativeRankSource.raw_reg ct⟩
  · exact untyped_of_typed ct
  · exact ct
  · exact (untyped_reg_model.mp (untyped_of_typed ct)).1

def fixesOffSentence (P : Program) : Sentence ℒₒᵣ :=
  “∀ s y, ¬!sentenceDef s → !P.graph y s → y = s”

end
end PropSnd.NumeralRule.NativeExpanded
