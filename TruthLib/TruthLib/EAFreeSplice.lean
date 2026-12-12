import TruthLib.EATypedSplice
import TruthLib.EARawConstructorFV

/-! Every free output occurrence comes from an unreplaced free input
row, if the words inserted at replaced variable rows are closed terms. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding TruthLib.EAStrings TruthLib.EAFieldLexer
open TruthLib.EAWordScan TruthLib.EALiteralSubstitution

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem rawFV_bound {s n x : V} (h : RawFV s n x) : x ≤ tokenize s (log s) n := by
  rcases h with ⟨j,_,hj⟩
  rw [← hj.2.2.1]
  unfold name
  exact (pi₂_le_self _).trans (EA.znth_le _ _)

private theorem rawFV_local : LocallyDelta0 (fun v : Fin 3 → V => RawFV (v 0) (v 1) (v 2)) := by
  let f (i : Fin 3) := LocallyDelta0Function.var (V := V) i
  exact freeSlot_comp (tokenize_local.comp₃ (f 0) (packetWidth_local.comp₁ (f 0)) (f 1))
    (LocallyDelta0Function.sub.comp₂ (f 1) (.const 1)) (f 2)

theorem free_splice (s width : V) {piece : V → V} (hd : LocallyDelta0Function₁ piece)
    (hsize : ∀ j < EA.lh s, 0 < piece j ∧ piece j ≤ Exp.exp width)
    {keep : V → Prop} (hKeep : LocallyDelta0Pred keep)
    (hVar : ∀ j < EA.lh s, tag s j = 1 → ∃ n,
      ParsedPacket (piece j) n 1 ∧ (∀ x, RawFV (piece j) n x → name s j = x ∧ keep j))
    (hHead : ∀ j < EA.lh s, tag s j ≠ 1 → HeadPacket (piece j) (arity s j) (tag s j) ∧
      name (tokenize (piece j) (log (piece j)) 1) 0 = name s j) :
    ∀ i < EA.lh s, sort s i ≠ 0 → ∃ n ≤ log (chunk s i width piece hd),
      ParsedPacket (chunk s i width piece hd) n (sort s i) ∧
      ∀ x ≤ tokenize (chunk s i width piece hd) (log (chunk s i width piece hd)) n,
        RawFV (chunk s i width piece hd) n x → ∃ j ≤ i, FreeOcc s i j x ∧ keep j := by
  let w := fun i => chunk s i width piece hd
  let hw := chunk_local s width hd
  let b (i : Fin 2) := LocallyDelta0Function.var (V := V) i
  let c (i : Fin 3) := LocallyDelta0Function.var (V := V) i
  let d (i : Fin 4) := LocallyDelta0Function.var (V := V) i
  have hUse : LocallyDelta0 fun (v : Fin 3 → V) => ∃ j ≤ v 2, FreeOcc s (v 2) j (v 0) ∧ keep j :=
    LocallyDelta0.bexs_le_function (c 2)
      ((freeOcc_comp (.const s) (d 3) (d 0) (d 1)).and (hKeep.pred_comp (d 0)))
  have hOut : LocallyDelta0 fun (v : Fin 2 → V) =>
      ∀ x ≤ tokenize (w (v 1)) (log (w (v 1))) (v 0),
        RawFV (w (v 1)) (v 0) x → ∃ j ≤ v 1, FreeOcc s (v 1) j x ∧ keep j :=
    LocallyDelta0.ball_le_function
      (tokenize_local.comp₃ (hw.comp₁ (b 1)) (packetWidth_local.comp₁ (hw.comp₁ (b 1))) (b 0))
      ((rawFV_local.comp₃ (hw.comp₁ (c 2)) (c 1) (c 0)).imp hUse)
  intro row hrow hs
  refine typed_splice_induction s width hd (D := fun _ => True)
    (fun j hj _ => hsize j hj) (fun i hi _ hn => (hHead i hi hn).1)
    (LocallyDelta0.of_definable (by definability)) (fun _ _ _ _ => trivial)
    (fun i z n => ∀ x ≤ tokenize z (log z) n, RawFV z n x → ∃ j ≤ i, FreeOcc s i j x ∧ keep j)
    hOut ?_ ?_ ?_ row hrow trivial hs
  · intro i hi _ h
    by_cases ht : tag s i = 1
    · obtain ⟨n,hn,hf⟩ := hVar i hi ht
      refine ⟨n,hn,?_⟩
      intro x _ hx
      obtain ⟨hName,hKeep⟩ := hf x hx
      exact ⟨i,le_rfl,(freeOcc_leaf h).mpr ⟨rfl,ht,hName⟩,hKeep⟩
    · have hh := (hHead i hi ht).1
      rw [h] at hh
      refine ⟨1,parsed_leaf hh,?_⟩
      intro x _ hx
      exact (ht ((rawFV_leaf hh).mp hx).1).elim
  · intro i hi _ h0 ha hpL _ hh n hN hF _
    have hn := nonvar (Or.inl ha)
    have hhName := (hHead i hi hn).2
    intro x _ hx
    obtain ⟨hxL,hxB⟩ := (rawFV_unary hh hN hpL hn).mp hx
    obtain ⟨j,hj,hjF,hjK⟩ := hF x (rawFV_bound hxL) hxL
    refine ⟨j,hj.trans (left_lt h0).le,(freeOcc_unary h0 ha hn).mpr ⟨hjF,?_⟩,hjK⟩
    intro hb
    exact hxB ⟨by simpa only [hh.2.2] using hb.1,hhName.trans hb.2⟩
  · intro i _ _ h0 ha hu hpL hpR hh k hK₁ _ _ n m hN hM hFN hFM _
    have hnon := nonvar (Or.inr ha)
    have hbind : tag s i ≠ 9 ∧ tag s i ≠ 10 := by
      rcases binary_tags ha with h | h | h | h | h <;> simp [h]
    intro x _ hx
    have hNo : ¬ BindsAt s i x := by simp [BindsAt,hbind.1,hbind.2]
    rcases (rawFV_binary hh hN hM (hK₁ ▸ hpL) hnon hbind).mp hx with hxL | hxR
    · obtain ⟨j,hj,hf,hk⟩ := hFN _ (rawFV_bound hxL) hxL
      exact ⟨j,hj.trans (left_lt h0).le,(freeOcc_binary h0 ha hu hnon hNo hpL hpR).mpr (.inl hf),hk⟩
    · obtain ⟨j,hj,hf,hk⟩ := hFM _ (rawFV_bound hxR) hxR
      exact ⟨j,hj.trans (right_lt h0 hu).le,(freeOcc_binary h0 ha hu hnon hNo hpL hpR).mpr (.inr hf),hk⟩

/-- In one literal substitution by closed terms, every free output
variable was a free source variable with no supplied replacement.
Width and closedness are checked only at the free support of this subtree. -/
theorem replacementWord_free_origin_on_free {s n root width : V} (hs : RawComplete s n)
    (hRoot : root < n) (hWidth : log s+1 ≤ width)
    {r : V → V} (hr : LocallyDelta0Function₁ r)
    (hcap : ∀ x, FreeSlot (tokenize s (log s) n) root x → r x ≤ Exp.exp width)
    (hclosed : ∀ x, FreeSlot (tokenize s (log s) n) root x →
      0 < r x → ∃ m, ParsedPacket (r x) m 1 ∧ ∀ y, ¬RawFV (r x) m y)
    (hSort : sort (tokenize s (log s) n) root ≠ 0) :
    let a := tokenize s (log s) n
    let w := replacementWord a root width (tokenWord s (log s) n) r (tokenWord_local s (log s) n) hr
    ∃ m ≤ log w, ParsedPacket w m (sort a root) ∧
      ∀ x, RawFV w m x → FreeSlot a root x ∧ r x = 0 := by
  let a := tokenize s (log s) n
  let token := tokenWord s (log s) n
  let piece := selected a root token r
  let keep := fun j : V => ¬ (FreeOcc a root j (name a j) ∧ 0 < r (name a j))
  have hA : EA.Seq a ∧ EA.lh a = n := tokenize_table _ _ _
  let ht := tokenWord_local s (log s) n
  let hd := selected_local a root ht hr
  let hName := name_locallyDelta0.comp₂ (.const a) (.var (0 : Fin 1))
  have hKeep : LocallyDelta0Pred keep :=
    ((freeOcc_comp (.const a) (.const root) (.var 0) hName).and
      (LocallyDelta0.lt (.const 0) (hr.comp₁ hName))).not
  have hsize := selected_size_on_free (root := root) (r := r) hs hWidth hcap
  have hVar : ∀ j < EA.lh a, tag a j = 1 → ∃ m,
      ParsedPacket (piece j) m 1 ∧ (∀ x, RawFV (piece j) m x → name a j = x ∧ keep j) := by
    intro j hj htag
    have hj' : j<n := hA.2 ▸ hj
    unfold piece selected
    split
    · rename_i h
      obtain ⟨m,hm,hFV⟩ := hclosed _ ⟨j,h.1.1.1,h.1⟩ h.2
      exact ⟨m,hm,fun x hx => (hFV x hx).elim⟩
    · rename_i h
      have h0 : arity a j = 0 := by simp [arity,hA.1,hj.not_ge,htag]
      obtain ⟨hh,hn⟩ := tokenWord_head_name hs hj'
      change HeadPacket (token j) (arity a j) (tag a j) at hh
      change name (tokenize (token j) (log (token j)) 1) 0 = name a j at hn
      rw [h0] at hh
      exact ⟨1,parsed_leaf hh,fun x hx => ⟨hn.symm.trans ((rawFV_leaf hh).mp hx).2,h⟩⟩
  have hHead := selected_head_name hs root r
  obtain ⟨m,hM,hP,hF⟩ := free_splice a width hd hsize hKeep hVar hHead root (hA.2.symm ▸ hRoot) hSort
  refine ⟨m,hM,hP,?_⟩
  intro x hx
  obtain ⟨j,hj,hOcc,hK⟩ := hF x (rawFV_bound hx) hx
  refine ⟨⟨j,hj,hOcc⟩,?_⟩
  by_contra hne
  have hPos : 0 < r (name a j) := by rw [hOcc.2.2.1]; exact pos_iff_ne_zero.mpr hne
  exact hK ⟨hOcc.2.2.1.symm ▸ hOcc,hPos⟩

/-- The original total-table version, with the same output word. -/
theorem replacementWord_free_origin {s n root width : V} (hs : RawComplete s n)
    (hRoot : root < n) (hWidth : log s+1 ≤ width)
    {r : V → V} (hr : LocallyDelta0Function₁ r)
    (hcap : ∀ x, r x ≤ Exp.exp width)
    (hclosed : ∀ x, 0 < r x → ∃ m, ParsedPacket (r x) m 1 ∧ ∀ y, ¬RawFV (r x) m y)
    (hSort : sort (tokenize s (log s) n) root ≠ 0) :
    let a := tokenize s (log s) n
    let w := replacementWord a root width (tokenWord s (log s) n) r (tokenWord_local s (log s) n) hr
    ∃ m ≤ log w, ParsedPacket w m (sort a root) ∧
      ∀ x, RawFV w m x → FreeSlot a root x ∧ r x = 0 :=
  replacementWord_free_origin_on_free hs hRoot hWidth hr
    (fun x _ => hcap x) (fun x _ => hclosed x) hSort

end TruthLib.EATypedPrefix
