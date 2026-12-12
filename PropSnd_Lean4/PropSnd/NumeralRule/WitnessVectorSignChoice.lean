import PropSnd.NumeralRule.WitnessVectorJointLogic
import PropSnd.NumeralRule.WitnessSignScan

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance witnessSignChoiceDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1200000

open private SeqProof seqEM seqOr seqAnd from PropSnd.NumeralRule.NativeQuantifierTranspose

private theorem native_branch (K u w : V) (hu : IsFormula ℒₒᵣ u) (hw : IsFormula ℒₒᵣ w) :
    FinitePAProof.Provable K
      (neg ℒₒᵣ ((neg ℒₒᵣ u ^⋎ w) ^⋏ (u ^⋎ w)) ^⋎ w) := by
  let nu := neg ℒₒᵣ u
  let nw := neg ℒₒᵣ w
  let A := u ^⋏ nw
  let B := nu ^⋏ nw
  let N := A ^⋎ B
  let Z := N ^⋎ w
  let S : V := {Z}
  let R := insert N (insert w S)
  let D := insert A (insert B R)
  let D₁ := insert u D
  have hnu : IsFormula ℒₒᵣ nu := hu.neg
  have hnw : IsFormula ℒₒᵣ nw := hw.neg
  have hA : IsFormula ℒₒᵣ A := by simp [A,hu,hnw]
  have hB : IsFormula ℒₒᵣ B := by simp [B,hnu,hnw]
  have hN : IsFormula ℒₒᵣ N := by simp [N,hA,hB]
  have hZ : IsFormula ℒₒᵣ Z := by simp [Z,hN,hw]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hZ]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,hN,hw,hS]
  have hD : IsFormulaSet ℒₒᵣ D := by simp [D,hA,hB,hR]
  have hD₁ : IsFormulaSet ℒₒᵣ D₁ := by simp [D₁,hu,hD]
  have hL := seqEM (K:=K) (p:=u) (s:=insert nu D₁)
    (by simp [hnu,hD₁]) (by simp [D₁]) (by simp [nu])
  have hR' := seqEM (K:=K) (p:=w) (s:=insert nw D₁)
    (by simp [hnw,hD₁]) (by simp [D₁,D,R]) (by simp [nw])
  have hD₁p := seqAnd (K:=K) hD₁ (show nu ^⋏ nw ∈ D₁ by simp [D₁,D,B]) hL hR'
  have hD₂p := seqEM (K:=K) (p:=w) (s:=insert nw D)
    (by simp [hnw,hD]) (by simp [D,R]) (by simp [nw])
  have hDp := seqAnd (K:=K) hD (show u ^⋏ nw ∈ D by simp [D,A]) hD₁p hD₂p
  have hRp := seqOr (K:=K) hR (show A ^⋎ B ∈ R by simp [R,N]) hDp
  have hSp := seqOr (K:=K) hS (show N ^⋎ w ∈ S by simp [Z,S]) hRp
  have hEq : neg ℒₒᵣ ((nu ^⋎ w) ^⋏ (u ^⋎ w)) = N := by
    have hu₁ : IsUFormula ℒₒᵣ (nu ^⋎ w) := by simp [hnu.isUFormula,hw.isUFormula]
    have hu₂ : IsUFormula ℒₒᵣ (u ^⋎ w) := by simp [hu.isUFormula,hw.isUFormula]
    rw [neg_and hu₁ hu₂,neg_or hnu.isUFormula hw.isUFormula,
      neg_or hu.isUFormula hw.isUFormula,show neg ℒₒᵣ nu = u from hu.isUFormula.neg_neg]
  rw [← show nu = neg ℒₒᵣ u from rfl,hEq]
  exact ⟨_,hSp⟩

theorem vector_base_branch (k u w : V) :
    VBase k (imp (Code.and (imp u w) (imp (Code.neg u) w)) w) := by
  rw [vector_base_iff,encode_oldImp]
  have encAnd (p q : V) : encodeFormula (Code.and p q) = qqAnd (encodeFormula p) (encodeFormula q) := by
    simp [encodeFormula,formulaPair_and]
  have encNeg : encodeFormula (Code.neg u) = neg ℒₒᵣ (encodeFormula u) := by
    simpa [encodeFormula,encodeComplement,formulaPair_neg] using (encode_signed u).2.2
  rw [encAnd,encode_oldImp,encode_oldImp,encNeg,(encode_signed u).1.isUFormula.neg_neg]
  exact native_branch _ _ _ (encode_signed u).1 (encode_signed w).1

theorem vector_level_postcompose (n : ℕ) {k p q : V} (hq : Sent q)
    (h : VBase k (imp p q)) :
    Level VBase n k p → Level VBase n k q := by
  induction n with
  | zero => exact fun H => ⟨hq,vector_base_mp h H.2⟩
  | succ n ih =>
    rintro (H | ⟨_,m,hm,hI,hB⟩)
    · exact Or.inl (ih H)
    · exact Or.inr ⟨hq,m,hm,hI,vector_base_postcompose hm hB h⟩

private theorem successor_witness {n : ℕ} {k p : V} (h : Level VBase (n+1) k p) :
    ∃ m, Sent (allQ 0 m) ∧ (∀ a, Level VBase n k (replace 0 (num a) m)) ∧
      VBase k (imp (allQ 0 m) p) := by
  rcases h with H | ⟨_,m,hm,hI,hB⟩
  · have hp := vector_level_sent n k p H
    exact ⟨p,sent_all (fun x r _ => hp x r),fun a => by rwa [hp],
      vector_base_vacuous_terminal hp _⟩
  · exact ⟨m,hm,hI,hB⟩

open private all_matrix_only from PropSnd.NumeralRule.WitnessVectorDeduction in
theorem vector_level_and (t : ℕ) {k p q : V} :
    Level VBase t k p → Level VBase t k q → Level VBase t k (Code.and p q) := by
  induction t generalizing k p q with
  | zero => exact fun H J => ⟨sentAnd _ _ H.1 J.1,vector_base_and H.2 J.2⟩
  | succ t ih =>
    intro hP hQ
    obtain ⟨m,hm,hIm,hBm⟩ := successor_witness hP
    obtain ⟨n,hn,hIn,hBn⟩ := successor_witness hQ
    have hC : Sent (allQ 0 (Code.and m n)) := by
      apply sent_all
      intro x r hx
      rw [sub_and,all_matrix_only hm x r hx,all_matrix_only hn x r hx]
    exact Or.inr ⟨sentAnd _ _ (vector_level_sent _ _ _ hP) (vector_level_sent _ _ _ hQ),
      Code.and m n,hC,fun t => by rw [sub_and]; exact ih (hIm t) (hIn t),
      vector_base_terminal_join hC hBm hBn⟩

theorem vector_level_choice (n : ℕ) {k u w : V} (h : ¬Level VBase n k w)
    (hu : Sent u) (hw : Sent w) :
    (¬ Level VBase n (concat k u) w) ∨ (¬ Level VBase n (concat k (Code.neg u)) w) := by
  by_cases h₁ : Level VBase n (concat k u) w
  · right
    intro h₂
    exact h (vector_level_postcompose n hw (vector_base_branch k u w)
      (vector_level_and n ((vector_level_deduction n hu hw).mp h₁)
        ((vector_level_deduction n (sentNeg _ hu) hw).mp h₂)))
  · exact Or.inl h₁


theorem vectorLevel_def (n : ℕ) : Language.DefinableRel ℒₒᵣ (Level (VBase (V:=V)) n) := by
  refine ⟨Rewriting.emb (stage vectorNamedProvability n),?_⟩
  intro v
  have he : (![v 0,v 1] : Fin 2 → V) = v := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun j => Fin.elim0 j) j
  rw [Semiformula.Evalm,Semiformula.eval_emb]
  change Semiformula.Evalbm V v (stage vectorNamedProvability n) ↔ Level VBase n (v 0) (v 1)
  simpa only [he] using (eval_stage vectorNamedProvability n (v 0) (v 1))

/-- The concrete signing phase retains the chosen standard-level
consistency, through all internal sentence codes below the model bound.
No existential witnesses are selected here. -/
theorem vectorSignScan (n : ℕ) (k b w out : V) (h : ¬ Level VBase n k out)
    (hOut : Sent out) :
    ∃ z < Exp.exp b, (∀ i < b, ¬Sent i → i∉z) ∧
      ¬ Level VBase n (π₁ (WitnessTable.scanSteps k ⟪z,w⟫ b)) out := by
  let C (k : V) : Prop := ¬ Level VBase n k out
  haveI : Language.DefinableRel ℒₒᵣ (Level (VBase (V:=V)) n) := vectorLevel_def n
  haveI : Language.DefinablePred ℒₒᵣ C := by
    unfold C
    arith_def
  exact WitnessTable.signScan C (fun _ _ H hU => vector_level_choice n H hU hOut) k w h b

end
end PropSnd.NumeralRule.WitnessVectorBase
