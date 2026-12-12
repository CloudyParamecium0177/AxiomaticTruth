import TruthLib.RigidityArithmeticUpperPrefixMergeInduction
import TruthLib.RigidityArithmeticUpperPrefixMergeSemantics
import TruthLib.RigidityArithmeticUpperPrefixMergeAssignment
import TruthLib.RigidityArithmeticUpperPrefixCutTransport

/-! The actual enriched Cut-language model reads the same literal
arithmetic merged words. The arithmetical matrix substitutions agree
with the larger syntax by proved native code transport. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.CutReadout
set_option maxHeartbeats 500000
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper TruthLib.RigidityArithmeticUpper.RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (T : Theory CutLanguage.L) [T.Δ₁]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)

include ind in
private theorem expanded_induction_param {P : M → Prop}
    (hex : ∃ F : Semiformula K M 1, ∀ x, F.Eval ![x] id ↔ P x)
    (h0 : P 0) (hs : ∀ x, P x → P (x+1)) (x : M) : P x := by
  let : Inhabited M := ⟨0⟩
  obtain ⟨F,hF⟩ := hex
  let G : Semiformula K ℕ 1 := (Rew.rewriteMap F.idxOfFVar) ▹ F
  have hg : (succInd G).univCl ∈ InductionScheme K (fun _ => True) := ⟨G,trivial,rfl⟩
  have hg' := models_theory_iff.mp ind _ hg
  have hg'' : ∀ f : ℕ → M, G.Eval ![0] f →
      (∀ y, G.Eval ![y] f → G.Eval ![y+1] f) → ∀ y, G.Eval ![y] f := by
    simpa [models_iff,Semiformula.eval_univCl,succInd,Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using hg'
  have hE (y : M) : G.Eval ![y] F.enumerateFVar ↔ P y := by
    simpa [G,Semiformula.eval_rewriteMap] using hF y
  exact (hE x).mp (hg'' F.enumerateFVar ((hE 0).mpr h0)
    (fun y hy => (hE (y+1)).mpr (hs y ((hE y).mp hy))) x)

private def admissible (v w n t s l r : M) : Prop :=
  t ≤ len v+len w ∧ Agree v w n (len v+len w-t) s l r

private theorem admissible_def (v w n : M) :
    𝚫ᴬ₁.Definable (k := 4) (fun x : Fin 4 → M => admissible v w n (x 3) (x 2) (x 1) (x 0)) := by
  unfold admissible Agree
  dsimp only
  definability

include hι in
omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [K.ORing] [Tarski.Structure.ORing K M] in
private theorem lift_params {a : ℕ} (F : ArithmeticSemiformula M a) (v : Fin a → M) :
    (Semiformula.lMap ι F).Eval v id ↔ F.Eval v id :=
  (Semiformula.eval_lMap (Φ := ι) (φ := F) (b := v) (f := id)).trans (by rw [hι])

local notation "Sat" => RelativeHenkinSatisfies T ι hι ind oracle

def StageSat (d : Bool) (v w p q body n k : M) : Prop :=
  let i := left (stage v w k)
  let j := right (stage v w k)
  ∀ s l r, Agree v w n k s l r →
    (Sat (remaining (tags (schedule v w)) body k) (n+k) s ↔
      connective d (Sat (remaining v p i) (n+i) l) (Sat (remaining w q j) (n+j) r))


include hι ind in
private theorem coded_sat_formula (f g : M → M)
    (hd : 𝚺ᴬ₁.Definable (k := 3) (fun x : Fin 3 → M => x 0 = f (x 2) ∧ x 1 = g (x 2))) :
    ∃ F : Semiformula K M 2, ∀ t s, F.Eval ![t,s] id ↔ Sat (f t) (g t) s := by
  obtain ⟨C,hC⟩ := hd
  let SatF : Semiformula K M 3 := (Rew.rewriteMap Empty.elim) ▹ relativeHenkinSatisfiesFormula T ι oracle
  let B := Semiformula.lMap ι C.val
  let F : Semiformula K M 2 := ∃¹ ∃¹ ((B/[#0,#1,#2]) ⋏ (SatF/[#0,#1,#3]))
  refine ⟨F,fun t s => ?_⟩
  have hB (c a : M) : B.Eval ![c,a,t] id ↔ c = f t ∧ a = g t :=
    (lift_params ι hι C.val _).trans (hC _)
  have hS (c a : M) : SatF.Eval ![c,a,s] id ↔ Sat c a s := by
    simpa [SatF,Semiformula.eval_rewriteMap,Semiformula.Evalb] using
      eval_relativeHenkinSatisfiesFormula T ι hι ind oracle c a s
  simp [F,Semiformula.eval_substs,hB,hS]

include hι ind in
theorem stageSat_inductionFormula (d : Bool) (v w p q body n : M) :
    ∃ F : Semiformula K M 1, ∀ t,
      F.Eval ![t] id ↔ (t ≤ len v+len w →
        StageSat T ι hι ind oracle d v w p q body n (len v+len w-t)) := by
  obtain ⟨H,hH⟩ := admissible_def v w n
  let tot := len v+len w
  let ld (t : M) := left (stage v w (tot-t))
  let rd (t : M) := right (stage v w (tot-t))
  obtain ⟨U,hU⟩ := coded_sat_formula T ι hι ind oracle
    (fun t => remaining (tags (schedule v w)) body (tot-t))
    (fun t => n+(tot-t)) (by dsimp [tot]; definability)
  obtain ⟨V,hV⟩ := coded_sat_formula T ι hι ind oracle
    (fun t => remaining v p (ld t)) (fun t => n+ld t)
    (by dsimp [ld,tot]; definability)
  obtain ⟨W,hW⟩ := coded_sat_formula T ι hι ind oracle
    (fun t => remaining w q (rd t)) (fun t => n+rd t)
    (by dsimp [rd,tot]; definability)
  let A := Semiformula.lMap ι H.val
  let G : Semiformula K M 4 := if d then (V/[#3,#1]) ⋏ (W/[#3,#0]) else (V/[#3,#1]) ⋎ (W/[#3,#0])
  let F : Semiformula K M 1 := ∀¹ ∀¹ ∀¹ (A 🡒 ((U/[#3,#2]) 🡘 G))
  refine ⟨F,fun t => ?_⟩
  have hA (ss ll rr : M) : A.Eval ![rr,ll,ss,t] id ↔ admissible v w n t ss ll rr :=
    (lift_params ι hι H.val _).trans (hH.2 _)
  have hEval : F.Eval ![t] id ↔
      ∀ ss ll rr, admissible v w n t ss ll rr →
        (Sat (remaining (tags (schedule v w)) body (tot-t)) (n+(tot-t)) ss ↔
          connective d (Sat (remaining v p (ld t)) (n+ld t) ll)
            (Sat (remaining w q (rd t)) (n+rd t) rr)) := by
    cases d <;> simp [F,G,Semiformula.eval_substs,hA,hU,hV,hW,connective]
  refine hEval.trans ⟨?_,?_⟩
  · intro h ht ss ll rr ha
    exact h ss ll rr ⟨ht,ha⟩
  · intro h ss ll rr ha
    exact h ha.1 ss ll rr ha.2

variable (hT : ∀ q ∈ T.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))

include hT hA h0 in
theorem remaining_sat_step {v p n i s : M} (hi : i < len v)
    (hp : IsSemiformula ℒₒᵣ (n+len v) p) :
    Sat (remaining v p i) (n+i) s ↔
      quant v.[i] (fun u => Sat (remaining v p (i+1)) (n+(i+1)) (ppair u s)) := by
  have hn : n+(i+1) = (n+i)+1 := by ac_rfl
  have hh := CutLanguage.old_semiformula (remaining_wellFormed (lt_iff_succ_le.mp hi) hp)
  rw [hn] at hh ⊢
  rw [remaining_step hi]
  by_cases h : v.[i] = 0
  · simpa only [h,ite_true,quant] using
      relativeHenkinSatisfies_exs_iff T ι hι ind oracle hT hA h0 hh s
  · simpa only [h,ite_false,quant] using
      relativeHenkinSatisfies_all_iff T ι hι ind oracle hT hA h0 hh s

include hT hA h0 in
theorem stageSat_back (d : Bool) {v w p q body n k : M}
    (hk : k < len v+len w)
    (hp : IsSemiformula ℒₒᵣ (n+len v) p) (hq : IsSemiformula ℒₒᵣ (n+len w) q)
    (hBody : IsSemiformula ℒₒᵣ (n+(len v+len w)) body)
    (hnext : StageSat T ι hι ind oracle d v w p q body n (k+1)) :
    StageSat T ι hι ind oracle d v w p q body n k := by
  unfold StageSat at hnext ⊢
  dsimp only at hnext ⊢
  intro s l r ha
  have hk' : k < len (tags (schedule v w)) := by simpa only [tags_len,schedule_len]
  rw [remaining_sat_step T ι hι ind oracle hT hA h0 hk'
    (by simpa only [tags_len,schedule_len] using hBody)]
  rw [tags_nth (by simpa [schedule_len] using hk)]
  rcases stage_next v w k hk with ⟨hi,hi',hj',he⟩ | ⟨hj,hi',hj',he⟩
  · rw [he,tag_entry,remaining_sat_step T ι hι ind oracle hT hA h0 hi hp,
      ←quant_left]
    apply quant_congr
    intro u
    have hstep := hnext (ppair u s) (ppair u l) r (agree_left_step hk hi' hj' he ha u)
    simpa only [hi',hj'] using hstep
  · rw [he,tag_entry,remaining_sat_step T ι hι ind oracle hT hA h0 hj hq,
      ←quant_right]
    apply quant_congr
    intro u
    have hstep := hnext (ppair u s) l (ppair u r) (agree_right_step hk hi' hj' he ha u)
    simpa only [hi',hj'] using hstep

include hT hA h0 in
private theorem stageSat_final (d : Bool) {v w n p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    StageSat T ι hι ind oracle d v w p q (mergeBody d v w n p q) n (len v+len w) := by
  have hi := stage_final_indices v w
  have ht := (tags_len (schedule v w)).trans (schedule_len v w)
  have hL := hp.subst (leftMatrix_slots v w n)
  have hR := hq.subst (rightMatrix_slots v w n)
  change IsSemiformula ℒₒᵣ (len v+len w+n) (leftBody v w n p) at hL
  change IsSemiformula ℒₒᵣ (len v+len w+n) (rightBody v w n q) at hR
  unfold StageSat
  dsimp only
  rw [hi.1,hi.2,←ht,remaining_final,ht,remaining_final,remaining_final]
  intro s l r ha
  have eL : Sat (leftBody v w n p) (len v+len w+n) s ↔ Sat p (len v+n) l := by
    unfold RelativeHenkinSatisfies
    rw [CutLanguage.old_subst hL (isSemitermVec_henkinFvarVec _ _ _),
      CutLanguage.old_subst hp (isSemitermVec_henkinFvarVec _ _ _),leftBody_inst hp ha]
  have eR : Sat (rightBody v w n q) (len v+len w+n) s ↔ Sat q (len w+n) r := by
    unfold RelativeHenkinSatisfies
    rw [CutLanguage.old_subst hR (isSemitermVec_henkinFvarVec _ _ _),
      CutLanguage.old_subst hq (isSemitermVec_henkinFvarVec _ _ _),rightBody_inst hq ha]
  rw [show n+(len v+len w)=len v+len w+n by ac_rfl,add_comm n (len v),add_comm n (len w)]
  cases d
  · dsimp [mergeBody,connective]
    rw [relativeHenkinSatisfies_or_iff T ι hι ind oracle hT hA h0
      (CutLanguage.old_semiformula hL) (CutLanguage.old_semiformula hR),eL,eR]
  · dsimp [mergeBody,connective]
    rw [relativeHenkinSatisfies_and_iff T ι hι ind oracle hT hA h0
      (CutLanguage.old_semiformula hL) (CutLanguage.old_semiformula hR),eL,eR]

include hT hA h0 in
/-- Both prenex connectives are correct in the actual relative interpreted
model, for arbitrary internally coded canonical prefixes and assignments.
No external bound on the number of binders is used. -/
theorem merged_satisfaction (d : Bool) {v w p q n s : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    Sat (wrap (tags (schedule v w)) (mergeBody d v w n p q)) n s ↔
      connective d (Sat (wrap v p) n s) (Sat (wrap w q) n s) := by
  let b := mergeBody d v w n p q
  let tot := len v+len w
  have hL := hp.subst (leftMatrix_slots v w n)
  have hR := hq.subst (rightMatrix_slots v w n)
  have hBody : IsSemiformula ℒₒᵣ (n+tot) b := by
    rw [show n+tot=len v+len w+n by dsimp [tot]; ac_rfl]
    cases d <;> simp only [b,mergeBody,Bool.false_eq_true,ite_false,ite_true]
    · exact IsSemiformula.or.mpr ⟨hL,hR⟩
    · exact IsSemiformula.and.mpr ⟨hL,hR⟩
  let P : M → Prop := fun t => t ≤ tot → StageSat T ι hι ind oracle d v w p q b n (tot-t)
  have hbase : P 0 := by
    intro _
    simpa only [tsub_zero] using stageSat_final T ι hι ind oracle hT hA h0 d hp hq
  have hstep (t : M) (ih : P t) : P (t+1) := by
    intro ht
    have hlt := lt_iff_succ_le.mpr ht
    have e : tot-(t+1)+1 = tot-t := by
      simpa using (Arithmetic.sub_succ_add_succ hlt (0:M))
    have hback : tot-(t+1) < tot := by
      exact lt_of_lt_of_le (lt_add_one _) (e ▸ Arithmetic.sub_le_self tot t)
    apply stageSat_back T ι hι ind oracle hT hA h0 d hback
      (by simpa [add_comm n (len v)] using hp) (by simpa [add_comm n (len w)] using hq) hBody
    rw [e]
    exact ih hlt.le
  have hG : P tot := expanded_induction_param ind
    (stageSat_inductionFormula T ι hι ind oracle d v w p q b n) hbase hstep tot
  have hAtZero : StageSat T ι hι ind oracle d v w p q b n 0 := by
    simpa only [tsub_self] using hG (le_refl _)
  simpa [StageSat,b] using hAtZero s s s (agree_zero v w n s)

include hT hA h0 in
theorem mergedOr_satisfaction {v w p q n s : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    Sat (mergedOr v w n p q) n s ↔ Sat (wrap v p) n s ∨ Sat (wrap w q) n s :=
  merged_satisfaction T ι hι ind oracle hT hA h0 false hp hq

include hT hA h0 in
theorem mergedAnd_satisfaction {v w p q n s : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    Sat (mergedAnd v w n p q) n s ↔ Sat (wrap v p) n s ∧ Sat (wrap w q) n s :=
  merged_satisfaction T ι hι ind oracle hT hA h0 true hp hq

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.CutReadout
