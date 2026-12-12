import TruthLib.EAClosingWordCuts
import TruthLib.EAClosingAssignment
import TruthLib.EALexicalSlice

/-! A word made by scanning unchanged token rows is exactly the
corresponding literal raw bit interval, not merely a packet which gives
the same typed parser output. -/
namespace TruthLib.EAClosingTokenAssembly
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EAFieldLexer EAPaperLeafChildGraph EALiteralSubstitution EAClosingWordCuts EAWordScan
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def edge (s n k : V) : V := boundary s n (n-k)

private theorem edge_local (s n : V) : LocallyDelta0Function₁ (edge s n) := by
  let j := LocallyDelta0Function.sub.comp₂ (.const n) (LocallyDelta0Function.var (V:=V) (0:Fin 1))
  exact LocallyDelta0Function.ite (LocallyDelta0.eq j (.const 0)) (.const 0)
    (LocallyDelta0Function.pi₁.comp₁ (LocallyDelta0Function.znth.comp₂
      (.const (lexTable s (log s) n)) (LocallyDelta0Function.sub.comp₂ j (.const 1))))

theorem edge_antitone {s n : V} (hs : RawComplete s n) : Antitone (edge s n) := by
  intro i j h
  exact boundary_mono hs (tsub_le_tsub_left h n) tsub_le_self

theorem edge_le {s n : V} (hs : RawComplete s n) (k : V) : edge s n k ≤ log s :=
  boundary_le_width hs tsub_le_self

theorem edge_zero {s n : V} (hs : RawComplete s n) : edge s n 0 = log s := by
  unfold edge; rw [tsub_zero]
  rcases hs.2.2 with ⟨rfl,h⟩ | ⟨h,eq⟩
  · rw [boundary_zero,h]
  · unfold boundary
    rw [ite_eq_right h.ne',lexTable_entry (pred_lt_self_of_pos h),eq]

theorem edge_end (s n : V) : edge s n n = 0 := by simp [edge,boundary_zero]

private theorem begin_eq_boundary {s n j : V} (h : j < n) :
    beginToken s (log s) j = boundary s n j := by
  unfold beginToken boundary
  by_cases hz : j=0
  · simp [hz]
  · rw [ite_eq_right hz,ite_eq_right hz,lexTable_entry (tsub_le_self.trans_lt h)]
    rfl

theorem token_eq_cut {s n i : V} (hi : i<n) :
    tokenWord s (log s) n i =
    cutWord s (log s) (edge s n (i+1)) (edge s n i-edge s n (i+1)) := by
  let j := n-1-i
  have hJ : j = n-(i+1) := by unfold j; rw [tsub_tsub,add_comm]
  have hJ' : j<n := hJ ▸ (show n-(i+1) < n from
    tsub_lt_self (zero_le.trans_lt hi) (zero_le.trans_lt (lt_add_one i)))
  have he : j+1 = n-i := by
    have hn : (i+1)+j=n := hJ ▸ add_tsub_self_of_le (lt_iff_succ_le.mp hi)
    calc
      _ = ((i+1)+j)-i := by rw [add_assoc,add_comm i (1+j),add_tsub_cancel_right,add_comm]
      _ = n-i := congrArg (fun v => v-i) hn
  have H : edge s n i = cursor s (log s) j := by
    unfold edge; rw [←he,boundary_succ hJ']; rfl
  have H' : edge s n (i+1) = beginToken s (log s) j := by
    unfold edge; rw [← hJ,begin_eq_boundary hJ']
  rw [H,H']; rfl

private theorem cut_local (s m : V) {a w : V → V} (ha : LocallyDelta0Function₁ a)
    (hw : LocallyDelta0Function₁ w) : LocallyDelta0Function₁ (fun i => cutWord s m (a i) (w i)) := by
  have hf := frontField_local.comp (f := ![fun _ => s,fun _ => m,_,_])
    (Fin.forall_fin_succ.mpr ⟨LocallyDelta0Function.const s,Fin.forall_fin_succ.mpr
      ⟨LocallyDelta0Function.const m,Fin.forall_fin_succ.mpr ⟨ha,Fin.forall_fin_succ.mpr ⟨hw,finZeroElim⟩⟩⟩⟩)
  exact LocallyDelta0Function.add.comp₂ (LocallyDelta0Function.exp.comp₁ hw) hf

/-- All internal intervals, not only intervals of standard length. -/
theorem literal_assembly {s n width : V} (hs : RawComplete s n) (hw : log s+1 ≤ width)
    (d k : V) (hdk : d+k ≤ n) :
    scanPrefix width (shiftedPiece d (tokenWord s (log s) n)) (shiftedPiece_local d (tokenWord_local ..)) k =
    cutWord s (log s) (edge s n (d+k)) (edge s n d-edge s n (d+k)) := by
  let z := shiftedPiece d (tokenWord s (log s) n)
  let hz := shiftedPiece_local d (tokenWord_local s (log s) n)
  let left := scanPrefix width z hz
  let a (i : V) := edge s n (d+i)
  let f := LocallyDelta0Function.var (V:=V) (0:Fin 1)
  let di := LocallyDelta0Function.add.comp₂ (.const d) f
  let al := (edge_local s n).comp₁ di
  have hp : LocallyDelta0Pred (fun k : V => d+k ≤ n →
    left k = cutWord s (log s) (a k) (edge s n d-a k)) :=
    (LocallyDelta0.le di (.const n)).imp (LocallyDelta0.eq (prefix_local width z hz)
      (cut_local s (log s) (a:=a) (w:=fun k => edge s n d-a k) al (LocallyDelta0Function.sub.comp₂ (.const (edge s n d)) al)))
  have allk : ∀ k : V, d+k ≤ n → left k = cutWord s (log s) (a k) (edge s n d-a k) := by
    apply LocallyDelta0Pred.succ_induction hp
    · intro _
      simp [left,prefix_zero,a,cut_empty]
    · intro k ih hnext
      have hlt : d+k < n := (lt_add_one (d+k)).trans_le (by simpa only [add_assoc] using hnext)
      have hlt' : k+d<n := by simpa only [add_comm] using hlt
      obtain ⟨wpos,wbd⟩ := tokenWord_bound hs.2 hlt'
      have hwbound : 0 < z k ∧ z k ≤ Exp.exp width := ⟨wpos,wbd.trans (EA.exp_monotone_le.mpr hw)⟩
      have hone : a (k+1) ≤ a k := edge_antitone hs (add_le_add_right (le_self_add : k ≤ k+1) d)
      have htwo : a k ≤ edge s n d := edge_antitone hs le_self_add
      have hsum : (a k-a (k+1))+(edge s n d-a k)=edge s n d-a (k+1) := by
        rw [add_comm,tsub_add_tsub_cancel htwo hone]
      have hend : a (k+1)+((a k-a (k+1))+(edge s n d-a k)) ≤ log s := by
        rw [hsum,add_tsub_self_of_le (hone.trans htwo)]
        exact edge_le hs d
      change scanPrefix width z hz (k+1) = _
      rw [prefix_succ,show norm (z k) _ = z k from ite_eq_left hwbound]
      change append (tokenWord s (log s) n (k+d)) (left k) = _
      rw [add_comm k d,token_eq_cut hlt,ih hlt.le]
      have e : edge s n (d+k+1) = a (k+1) := congrArg (edge s n) (add_assoc d k 1)
      rw [e]
      have eq := cut_concat (s:=s) hend
      rwa [add_tsub_self_of_le hone,hsum] at eq
  exact allk k hdk

end TruthLib.EAClosingTokenAssembly
