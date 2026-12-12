import TruthLib.EAPaperRawBinary
import TruthLib.EAPaperRawWordGuards

namespace TruthLib.EAPaperRawConstructorCuts
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperLeafChildGraph TruthLib.EAFieldLexer TruthLib.EAStrings
open TruthLib.EAPaperRawCT TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EATypedPrefix TruthLib.EAWordConstructors TruthLib.EACanonicalDenseRead
open TruthLib.EAPaperInstanceGraphClosing
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EASatisfactionTransfer TruthLib.EAPaperInstanceGraph
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem closedWitness_termWord {s : V} (h : ClosedWitness s) : TermWord s := by
  obtain ⟨i,hL,hS,hE,hF⟩ := h
  have hn : 0 < EA.lh (rawTokens s) := hL ▸ zero_le.trans_lt (lt_add_one i)
  have hc := complete_of_nonempty hn
  have he : EA.lh (rawTokens s)-1=i := by rw [← hL,add_tsub_cancel_right]
  refine ⟨_,hc,hn,?_,?_⟩ <;> rw [← rawTokens_of_complete hc,he]
  · exact hE
  · exact hS

theorem closedWitness_noMask {s : V} (h : ClosedWitness s) (x : V) : ¬ x ∈ rawMask s := by
  obtain ⟨i,hL,_,_,hF⟩ := h
  have he : EACanonicalDenseRead.root s=i := by
    unfold EACanonicalDenseRead.root
    rw [←hL,add_tsub_cancel_right]
  intro hx
  exact hF ⟨x,he ▸ (maskOf_iff ..).mp hx⟩

set_option maxHeartbeats 1000000 in
theorem GuardedCT.atomic_raw {closed : Bool} {T : V → Prop} (h : GuardedCT closed T)
    {p q : V} (hp : ClosedWitness p) (hq : ClosedWitness q) :
    T (eql p q) ↔ EAPaperRawCT.value p = EAPaperRawCT.value q := by
  have hpw := closedWitness_termWord hp
  have hqw := closedWitness_termWord hq
  have hh := headFixed (5:V) 2 (by exact_mod_cast (by decide : (5:ℕ)≤10))
    (by rw [exp_four]; exact_mod_cast (by decide : (5:ℕ)<16)) (by norm_num [nameTag]) (by norm_num)
  have hn (x : V) : ¬HasFree (eql p q) x := by
    rintro ⟨n,hn,hx⟩
    have hx' := (rawMask_iff hn).mpr hx
    rcases (rawMask_fork hh hpw hqw (by norm_num) (by norm_num) (by norm_num) x).mp hx' with hx'|hx'
    · exact closedWitness_noMask hp x hx'
    · exact closedWitness_noMask hq x hx'
  have hs := formulaWord_closedRoot (legal_eql hpw hqw) hn
  obtain ⟨m,hm⟩ := hpw
  obtain ⟨n,hn'⟩ := hqw
  have hg := binary_geometry hm hn' hh (by norm_num : (1:V)≠0)
  dsimp only at hg
  have hi : EAPaperRawCT.root (eql p q)=m+n := by
    unfold EAPaperRawCT.root
    rw [show eql p q=fork 5 p q from rfl,← hg.1,add_comm,add_tsub_cancel_right]
  rw [hi] at hs
  rw [h.atom _ _ hs hg.2.1]
  change (V ⊧/![eql p q] closedEqualityGraph) ↔ _
  rw [closedEqualityGraph_spec]
  have heq := hg.2.2.2.2.2 0 rfl
  constructor
  · rintro ⟨i,hiL,hiS,hiE,hiF,_,he⟩
    have hj : i=m+n := (EAPaperRawCT.root_eq ⟨hiL,hiS,hiE,hiF⟩).symm.trans hi
    subst i
    exact heq.1.symm.trans (he.trans heq.2)
  · intro he
    exact ⟨m+n,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hg.2.1,heq.1.trans (he.trans heq.2.symm)⟩

end TruthLib.EAPaperRawConstructorCuts
