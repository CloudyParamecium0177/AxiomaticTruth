import AlphaCentauri.Bootstrapping.HenkinSatisfaction
import TruthLib.RigidityArithmeticUpperWitnessSupport

/-! Quantifier and negation readout for the consistent relative Henkin
class, before constructing the interpreted term quotient. -/
namespace TruthLib.RigidityArithmeticUpper.RelativeHenkin
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (T : Theory L) [T.Δ₁]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)

local notation "Cₕ" => relativeHenkinContext T ι hι ind oracle
local notation "Aₕ" => (fun p : M => oracle.Evalb ![p])

def RelativeHenkinSet (p : M) : Prop :=
  IsFormula L p ∧ RelativeDerivable T Aₕ (decisionBranch L false p (Cₕ p))

local notation "Hₕ" => RelativeHenkinSet T ι hι ind oracle

private noncomputable def readoutBranchFormula (L : Language) [L.Encodable] [L.LORDefinable] :
    ArithmeticSemisentence 3 :=
  “y p c. ∃ h, !(henkinFormulaGraph L) h p (p+c) ∧
    ∃ nh, !(negGraph L) nh h ∧ ∃ f, !(formulaOfCodeGraph L) f p ∧
    ∃ s, !insertDef s f c ∧ !insertDef y nh s”

private theorem eval_readoutBranchFormula (y p c : M) :
    (M ⊧/![y,p,c] (readoutBranchFormula L)) ↔ y = decisionBranch L false p c := by
  simp [readoutBranchFormula,decisionBranch,witnessNeg]

/-- First-order definability in the source expansion of the maximal
relative predicate. This is not a pure arithmetic truth predicate. -/
noncomputable def relativeHenkinSetFormula : Semisentence K 1 :=
  let ty := Semiformula.lMap ι
    (“p. !(isSemiformula L).sigma 0 p” : ArithmeticSemisentence 1)
  let br := Semiformula.lMap ι (readoutBranchFormula L)
  ty ⋏ (∃¹ ∃¹ ((relativeContextFormula T ι oracle)/[#1,#2] ⋏ br/[#0,#2,#1] ⋏
    (relativeDerivableFormula T ι oracle)/[#0]))

include hι ind in
theorem eval_relativeHenkinSetFormula (p : M) :
    (relativeHenkinSetFormula T ι oracle).Evalb ![p] ↔ Hₕ p := by
  simp [relativeHenkinSetFormula,RelativeHenkinSet,Semiformula.eval_ex,Semiformula.eval_substs,
    eval_lift ι hι,eval_relativeDerivableFormula T ι hι,eval_relativeContextFormula T ι hι ind oracle,
    eval_readoutBranchFormula]

theorem relative_context_mono {n m p : M} (h : n ≤ m) (hp : p ∈ Cₕ n) :
    p ∈ Cₕ m := by
  obtain ⟨y,hy⟩ := exists_relativeHenkinSeq T ι hι ind oracle m
  obtain ⟨z,hz⟩ := exists_relativeHenkinSeq T ι hι ind oracle n
  have hn : p ∈ znth y n := by
    rwa [relativeHenkinContext_eq T ι hι ind oracle hz,
      relativeHenkinSeq_coherent T hz hy le_rfl h] at hp
  obtain ⟨k,hk⟩ := exists_add_of_le h
  have H (i : M) : n+i ≤ m → p ∈ znth y (n+i) := by
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => intro _; simpa using hn
    case succ i ih =>
      intro hi
      have hil : n+i < m := succ_le_iff_lt.mp (by simpa [←add_assoc] using hi)
      rw [←add_assoc,hy.2.2.2 (n+i) hil]
      simp [relativeHenkinStep,decisionBranch,ih hil.le]
  rw [relativeHenkinContext_eq T ι hι ind oracle hy,hk]
  exact H k (hk ▸ le_rfl)

private theorem accepted_negative_in_context {p : M} (hp : Hₕ p) :
    neg L p ∈ Cₕ (p+1) := by
  classical
  have he : relativeHenkinStep T Aₕ p (Cₕ p) = decisionBranch L true p (Cₕ p) := by
    simp only [relativeHenkinStep,decide_eq_true_eq.mpr hp.2]
  rw [relativeHenkinContext_succ,he]
  simp [decisionBranch,hp.1]

private theorem rejected_in_context {p : M} (hP : IsFormula L p) (hp : ¬ Hₕ p) :
    p ∈ Cₕ (p+1) := by
  have hn : ¬ RelativeDerivable T Aₕ (decisionBranch L false p (Cₕ p)) :=
    fun h => hp ⟨hP,h⟩
  have he : relativeHenkinStep T Aₕ p (Cₕ p) = decisionBranch L false p (Cₕ p) := by
    simp [relativeHenkinStep,hn]
  rw [relativeHenkinContext_succ,he]
  simp [decisionBranch,hP]

variable (hT : ∀ q ∈ T.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))

include hT hA h0 in
private theorem accept_of_context {s p : M} (hp : IsFormula L p)
    (hs : ∃ m : M, ∀ q ∈ s, q ∈ Cₕ m) (hd : RelativeDerivable T Aₕ (insert p s)) :
    Hₕ p := by
  by_contra h
  obtain ⟨m,hm⟩ := hs
  let j := max m (p+1)
  have hJ := relative_context_consistent T ι hι ind oracle hT hA h0 j
  apply hJ.2 (relative_wk T hJ.1 ?_ hd)
  intro q hq
  rcases mem_bitInsert_iff.mp hq with rfl | hq
  · exact relative_context_mono T ι hι ind oracle (le_max_right _ _)
      (rejected_in_context T ι hι ind oracle hp h)
  · exact relative_context_mono T ι hι ind oracle (le_max_left _ _) (hm q hq)

include hT hA h0 in
theorem relativeHenkinSet_of_derivable {s p : M} (hp : IsFormula L p)
    (hs : ∀ q ∈ s, Hₕ (neg L q)) (hd : RelativeDerivable T Aₕ (insert p s)) :
    Hₕ p := by
  apply accept_of_context T ι hι ind oracle hT hA h0 hp ?_ hd
  let j := negatives (L := L) s
  refine ⟨j,?_⟩
  intro q hq
  have hqF : IsFormula L q := IsSemiformula.neg_iff.mp (hs q hq).1
  have hbound : neg L q < j := lt_of_mem (mem_negatives.mpr ⟨q,hq,rfl⟩)
  have hhere := accepted_negative_in_context T ι hι ind oracle (hs q hq)
  rw [IsUFormula.neg_neg hqF.isUFormula] at hhere
  exact relative_context_mono T ι hι ind oracle (succ_le_iff_lt.mpr hbound) hhere

include hT hA h0 in
theorem relativeHenkinSet_neg_iff {p : M} (hp : IsFormula L p) : Hₕ (neg L p) ↔ ¬ Hₕ p := by
  constructor
  · intro hn hx
    obtain hJ := relative_context_consistent T ι hι ind oracle hT hA h0
      (max (p+1) (neg L p+1))
    have hp' := accepted_negative_in_context T ι hι ind oracle hn
    rw [IsUFormula.neg_neg hp.isUFormula] at hp'
    have hneg := accepted_negative_in_context T ι hι ind oracle hx
    apply hJ.2
    exact relativeDerivable_of_native T (Derivable.em hJ.1 p
      (relative_context_mono T ι hι ind oracle (le_max_right _ _) hp')
      (relative_context_mono T ι hι ind oracle (le_max_left _ _) hneg))
  · intro hn
    exact accept_of_context T ι hι ind oracle hT hA h0 (s := ({p} : M)) hp.neg
      ⟨p+1,by simpa using rejected_in_context T ι hι ind oracle hp hn⟩
      (relativeDerivable_of_native T (Derivable.em (by simp [hp]) p (by simp) (by simp)))

include hT hA h0 in
theorem relativeHenkinSet_witness (p : M) : Hₕ (henkinFormula L p (p + Cₕ p)) := by
  let w := henkinFormula L p (p + Cₕ p)
  have hw : IsFormula L w := isFormula_henkinFormula _ _
  apply accept_of_context T ι hι ind oracle hT hA h0 (s := ({neg L w} : M)) hw
  · refine ⟨p+1,?_⟩
    have he : neg L w ∈ Cₕ (p+1) := by
      rw [relativeHenkinContext_succ]
      simp [relativeHenkinStep,decisionBranch,witnessNeg,w]
    simpa using he
  · exact relativeDerivable_of_native T (Derivable.em (by simp [hw]) w (by simp) (by simp))

include hT hA h0 in
theorem relativeHenkinSet_modus_ponens {p q : M} (hp : Hₕ p) (hd : Hₕ (imp L p q)) :
    Hₕ q := by
  have hF : IsFormula L p ∧ IsFormula L q := by simpa using hd.1
  have e : neg L (imp L p q) = p ^⋏ neg L q := by
    rw [imp,neg_or hF.1.isUFormula.neg hF.2.isUFormula,IsUFormula.neg_neg hF.1.isUFormula]
  apply relativeHenkinSet_of_derivable T ι hι ind oracle hT hA h0
    (s := insert (neg L p) {neg L (imp L p q)}) hF.2
  · intro a ha
    obtain rfl | rfl : a = neg L p ∨ a = neg L (imp L p q) := by simpa using ha
    · simpa [IsUFormula.neg_neg hF.1.isUFormula] using hp
    · simpa [IsUFormula.neg_neg hd.1.isUFormula] using hd
  · apply relativeDerivable_of_native T
    exact Derivable.ofSetEq (s' := insert (p ^⋏ neg L q) (insert q (insert (neg L p) (∅ : M))))
      (fun x => by simp [e]; tauto)
      (.and (.em (by simp [hF.1,hF.2]) p (by simp) (by simp))
        (.em (by simp [hF.1,hF.2]) q (by simp) (by simp)))

include hT hA h0 in
theorem relativeHenkinSet_exs_iff {p : M} (hp : IsSemiformula L 1 p) :
    Hₕ (^∃ p) ↔ ∃ t : M, IsTerm L t ∧ Hₕ (substs1 L t p) := by
  constructor
  · intro h
    have hw := relativeHenkinSet_witness T ι hι ind oracle hT hA h0 (^∃ p)
    rw [henkinFormula_exs hp] at hw
    exact ⟨_,by simp,relativeHenkinSet_modus_ponens T ι hι ind oracle hT hA h0 h hw⟩
  · rintro ⟨t,ht,hh⟩
    let B := substs1 L t p
    have hB : IsFormula L B := IsSemiformula.substs1 ht hp
    apply relativeHenkinSet_of_derivable T ι hι ind oracle hT hA h0 (s := ({neg L B} : M))
      (by simpa using hp)
    · intro s hs
      obtain rfl := mem_singleton_iff.mp hs
      simpa [IsUFormula.neg_neg hB.isUFormula] using hh
    · apply relativeDerivable_of_native T
      exact Derivable.exs hp ht (Derivable.em (by simp [B,hB]) B (by simp [B]) (by simp [B]))

include hT hA h0 in
theorem relativeHenkinSet_of_internal_proof {p : Formula M L} (hp : T.internalize M ⊢ p) :
    Hₕ p.val := by
  apply relativeHenkinSet_of_derivable T ι hι ind oracle hT hA h0
    (s := (∅ : M)) (Semiformula.isSemiformula_zero p) (by simp)
  exact relativeDerivable_of_native T
    ((internal_provable_iff_internal_derivable).mp (tprovable_iff_provable.mp hp))

include hT hA h0 in
theorem relativeHenkinSet_of_internal_imp {p q : Formula M L} (hp : T.internalize M ⊢ p 🡒 q)
    (h : Hₕ p.val) : Hₕ q.val :=
  relativeHenkinSet_modus_ponens T ι hι ind oracle hT hA h0 h
    (relativeHenkinSet_of_internal_proof T ι hι ind oracle hT hA h0 hp)

include hT hA h0 in
theorem relativeHenkinSet_and_iff {p q : Formula M L} :
    Hₕ (p ⋏ q).val ↔ Hₕ p.val ∧ Hₕ q.val := by
  constructor
  · intro h
    exact ⟨relativeHenkinSet_of_internal_imp T ι hι ind oracle hT hA h0 Entailment.and₁ h,
      relativeHenkinSet_of_internal_imp T ι hι ind oracle hT hA h0 Entailment.and₂ h⟩
  · rintro ⟨hP,hQ⟩
    exact relativeHenkinSet_modus_ponens T ι hι ind oracle hT hA h0 hQ
      (relativeHenkinSet_of_internal_imp T ι hι ind oracle hT hA h0 Entailment.and₃ hP)

include hT hA h0 in
theorem relativeHenkinSet_or_iff {p q : Formula M L} :
    Hₕ (p ⋎ q).val ↔ Hₕ p.val ∨ Hₕ q.val := by
  have hn (p : Formula M L) : Hₕ (∼p).val ↔ ¬ Hₕ p.val :=
    relativeHenkinSet_neg_iff T ι hι ind oracle hT hA h0 (Semiformula.isSemiformula_zero p)
  have he : p ⋎ q = ∼(∼p ⋏ ∼q) := by simp
  simp only [he,hn,relativeHenkinSet_and_iff T ι hι ind oracle hT hA h0]
  tauto

include hT hA h0 in
theorem relativeHenkinSet_all_iff {p : M} (hp : IsSemiformula L 1 p) :
    Hₕ (^∀ p) ↔ ∀ t : M, IsTerm L t → Hₕ (substs1 L t p) := by
  have hnf : IsFormula L (^∀ p) := by simpa using hp
  have he : neg L (^∀ p) = ^∃ (neg L p) := neg_all hp.isUFormula
  rw [←not_iff_not,←relativeHenkinSet_neg_iff T ι hι ind oracle hT hA h0 hnf,he,
    relativeHenkinSet_exs_iff T ι hι ind oracle hT hA h0 hp.neg,not_forall]
  refine exists_congr fun t => ?_
  rw [not_imp]
  apply and_congr_right
  intro ht
  rw [substs1, substs_neg hp (show IsSemitermVec L 1 0 ?[t] from by simp [ht])]
  exact relativeHenkinSet_neg_iff T ι hι ind oracle hT hA h0 (IsSemiformula.substs1 ht hp)

include hT hA h0 in
theorem relativeHenkinSet_exs_fvar_iff {p : M} (hp : IsSemiformula L 1 p) :
    Hₕ (^∃ p) ↔ ∃ u : M, Hₕ (substs1 L ^&u p) := by
  constructor
  · intro h
    have hw := relativeHenkinSet_witness T ι hι ind oracle hT hA h0 (^∃ p)
    rw [henkinFormula_exs hp] at hw
    exact ⟨_,relativeHenkinSet_modus_ponens T ι hι ind oracle hT hA h0 h hw⟩
  · rintro ⟨u,h⟩
    exact (relativeHenkinSet_exs_iff T ι hι ind oracle hT hA h0 hp).mpr ⟨_,by simp,h⟩

include hT hA h0 in
theorem relativeHenkinSet_all_fvar_iff {p : M} (hp : IsSemiformula L 1 p) :
    Hₕ (^∀ p) ↔ ∀ u : M, Hₕ (substs1 L ^&u p) := by
  have hnf : IsFormula L (^∀ p) := by simpa using hp
  have he : neg L (^∀ p) = ^∃ (neg L p) := neg_all hp.isUFormula
  rw [←not_iff_not,←relativeHenkinSet_neg_iff T ι hι ind oracle hT hA h0 hnf,he,
    relativeHenkinSet_exs_fvar_iff T ι hι ind oracle hT hA h0 hp.neg,not_forall]
  refine exists_congr fun u => ?_
  rw [substs1,substs_neg hp (show IsSemitermVec L 1 0 ?[^&u] from by simp)]
  exact relativeHenkinSet_neg_iff T ι hι ind oracle hT hA h0 (IsSemiformula.substs1 (by simp) hp)

include hT hA h0 in
theorem relativeHenkinSet_oracle_axiom {p : M} (hp : oracle.Evalb ![p]) : Hₕ p := by
  have ht : IsFormula L p := (hA p hp).1
  apply relativeHenkinSet_of_derivable T ι hι ind oracle hT hA h0 (s := (∅ : M)) ht
  · simp
  · exact relativeDerivable_extra T (p := p) (by simp [ht]) (by simp) hp

/-- Native partial valuation readout, with no external bound on arity.
This is readout along source-coded free names; the representative
quotient and its atomic/equality validation are separate. -/
def RelativeHenkinSatisfies (p n s : M) : Prop :=
  Hₕ (subst L (henkinFvarVec n s) p)

local notation "Satₕ" => RelativeHenkinSatisfies T ι hι ind oracle

private noncomputable def substReadoutGraph : ArithmeticSemisentence 4 :=
  “c p n s. ∃ w, !henkinFvarVecGraph w n s ∧ !(substsGraph L) c w p”

private theorem eval_substReadoutGraph (c p n s : M) :
    (M ⊧/![c,p,n,s] (substReadoutGraph (L := L))) ↔
      c = subst L (henkinFvarVec n s) p := by
  simp [substReadoutGraph]

noncomputable def relativeHenkinSatisfiesFormula : Semisentence K 3 :=
  ∃¹ ((Semiformula.lMap ι (substReadoutGraph (L := L)))/[#0,#1,#2,#3] ⋏
    (relativeHenkinSetFormula T ι oracle)/[#0])

include hι ind in
theorem eval_relativeHenkinSatisfiesFormula (p n s : M) :
    (relativeHenkinSatisfiesFormula T ι oracle).Evalb ![p,n,s] ↔ Satₕ p n s := by
  simp [relativeHenkinSatisfiesFormula,Semiformula.eval_ex,Semiformula.eval_substs,
    eval_lift ι hι,eval_substReadoutGraph,eval_relativeHenkinSetFormula T ι hι ind oracle,
    RelativeHenkinSatisfies]

theorem relativeHenkinSatisfies_zero_iff {p : M} (hp : IsFormula L p) (s : M) :
    Satₕ p 0 s ↔ Hₕ p := by
  rw [RelativeHenkinSatisfies,henkinFvarVec_zero,
    subst_eq_self hp (by simp) (fun i hi => absurd hi (by simp))]

include hT hA h0 in
theorem relativeHenkinSatisfies_neg_iff {n p : M} (hp : IsSemiformula L n p) (s : M) :
    Satₕ (neg L p) n s ↔ ¬ Satₕ p n s := by
  unfold RelativeHenkinSatisfies
  rw [substs_neg hp (isSemitermVec_henkinFvarVec L n s)]
  exact relativeHenkinSet_neg_iff T ι hι ind oracle hT hA h0
    (hp.subst (isSemitermVec_henkinFvarVec L n s))

include hT hA h0 in
theorem relativeHenkinSatisfies_and_iff {n p q : M} (hp : IsSemiformula L n p)
    (hq : IsSemiformula L n q) (s : M) :
    Satₕ (p ^⋏ q) n s ↔ Satₕ p n s ∧ Satₕ q n s := by
  have hw := isSemitermVec_henkinFvarVec L n s
  let P : Formula M L := ⟨_,hp.subst hw⟩
  let Q : Formula M L := ⟨_,hq.subst hw⟩
  simpa [RelativeHenkinSatisfies,P,Q,hp.isUFormula,hq.isUFormula] using
    (relativeHenkinSet_and_iff T ι hι ind oracle hT hA h0 (p := P) (q := Q))

include hT hA h0 in
theorem relativeHenkinSatisfies_or_iff {n p q : M} (hp : IsSemiformula L n p)
    (hq : IsSemiformula L n q) (s : M) :
    Satₕ (p ^⋎ q) n s ↔ Satₕ p n s ∨ Satₕ q n s := by
  have hw := isSemitermVec_henkinFvarVec L n s
  let P : Formula M L := ⟨_,hp.subst hw⟩
  let Q : Formula M L := ⟨_,hq.subst hw⟩
  simpa [RelativeHenkinSatisfies,P,Q,hp.isUFormula,hq.isUFormula] using
    (relativeHenkinSet_or_iff T ι hι ind oracle hT hA h0 (p := P) (q := Q))

private theorem relativeHenkinSatisfies_ppair_iff {n p : M} (hp : IsSemiformula L (n+1) p)
    (s u : M) :
    Satₕ p (n+1) (ppair u s) ↔
      Hₕ (substs1 L ^&u (subst L (qVec L (henkinFvarVec n s)) p)) := by
  rw [RelativeHenkinSatisfies,henkinFvarVec_ppair,
    substs1_subst_qVec (isSemitermVec_henkinFvarVec L n s) hp (by simp)]

include hT hA h0 in
theorem relativeHenkinSatisfies_exs_iff {n p : M} (hp : IsSemiformula L (n+1) p) (s : M) :
    Satₕ (^∃ p) n s ↔ ∃ u : M, Satₕ p (n+1) (ppair u s) := by
  let w := henkinFvarVec n s
  have hw := isSemitermVec_henkinFvarVec L n s
  have hQ : IsSemiformula L 1 (subst L (qVec L w) p) := by simpa [w] using hp.subst hw.qVec
  have eq : Satₕ (^∃ p) n s ↔ Hₕ (^∃ (subst L (qVec L w) p)) := by
    simp [RelativeHenkinSatisfies,w,hp.isUFormula]
  rw [eq,relativeHenkinSet_exs_fvar_iff T ι hι ind oracle hT hA h0 hQ]
  exact exists_congr fun u => (relativeHenkinSatisfies_ppair_iff T ι hι ind oracle hp s u).symm

include hT hA h0 in
theorem relativeHenkinSatisfies_all_iff {n p : M} (hp : IsSemiformula L (n+1) p) (s : M) :
    Satₕ (^∀ p) n s ↔ ∀ u : M, Satₕ p (n+1) (ppair u s) := by
  let w := henkinFvarVec n s
  have hw := isSemitermVec_henkinFvarVec L n s
  have hQ : IsSemiformula L 1 (subst L (qVec L w) p) := by simpa [w] using hp.subst hw.qVec
  have eq : Satₕ (^∀ p) n s ↔ Hₕ (^∀ (subst L (qVec L w) p)) := by
    simp [RelativeHenkinSatisfies,w,hp.isUFormula]
  rw [eq,relativeHenkinSet_all_fvar_iff T ι hι ind oracle hT hA h0 hQ]
  exact forall_congr' fun u => (relativeHenkinSatisfies_ppair_iff T ι hι ind oracle hp s u).symm

end TruthLib.RigidityArithmeticUpper.RelativeHenkin
