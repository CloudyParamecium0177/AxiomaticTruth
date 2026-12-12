import TruthLib.EATypedSplice
import TruthLib.EARawFGChildren

namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding TruthLib.EAStrings TruthLib.EAFieldLexer
open TruthLib.EAWordScan TruthLib.EALiteralSubstitution
open TruthLib.EAFormulaTemplates TruthLib.EATypedFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem F_local (p : Templates V) : LocallyDelta0Function₂ (F p skeleton) := by
  have hh := (construction p skeleton).result_locallyDelta0
  convert hh.retraction (![1,0] : Fin 2 → Fin 2) using 3
  rfl

private theorem one_add_tsub_one (x : V) : 1+x-1 = x := by
  rw [add_comm,add_tsub_cancel_right]

set_option maxHeartbeats 1500000 in
private theorem F_eq_of_children (p : Templates V) {s t i j : V}
    (hs : sort s i = 2) (ht : sort t j = 2) (hTag : tag s i = tag t j)
    (hL : tag s i ≠ 5 → F p skeleton s (left s i) = F p skeleton t (left t j))
    (hR : tag s i = 7 ∨ tag s i = 8 →
      F p skeleton s (right s i) = F p skeleton t (right t j)) :
    F p skeleton s i = F p skeleton t j := by
  rw [F_G_typed p hs,F_G_typed p ht]
  apply congrArg (append (p.text 0))
  change emitG p (logicalTag s i) (F p skeleton s (left s i)) (F p skeleton s (right s i)) =
    emitG p (logicalTag t j) (F p skeleton t (left t j)) (F p skeleton t (right t j))
  have hlTag : logicalTag s i = logicalTag t j := by simp only [logicalTag,hTag]
  rw [← hlTag]
  by_cases h5 : tag s i = 5
  · simp [logicalTag,h5,emitG]
  rw [hL h5]
  by_cases h78 : tag s i = 7 ∨ tag s i = 8
  · rw [hR h78]
  have h7 : tag s i ≠ 7 := fun e => h78 (Or.inl e)
  have h8 : tag s i ≠ 8 := fun e => h78 (Or.inr e)
  by_cases h6 : tag s i = 6
  · simp [logicalTag,h6,emitG]
  by_cases h9 : tag s i = 9
  · simp [logicalTag,h9,emitG]
  by_cases h10 : tag s i = 10
  · simp [logicalTag,h10,emitG]
  · simp [logicalTag,h5,h6,h7,h8,h9,h10,emitG]

theorem typed_splice_F (p : Templates V) (s width : V)
    {piece : V → V} (hd : LocallyDelta0Function₁ piece)
    (hsize : ∀ j < EA.lh s, 0 < piece j ∧ piece j ≤ Exp.exp width)
    (hVar : ∀ j < EA.lh s, tag s j = 1 → ∃ n, ParsedPacket (piece j) n 1)
    (hHead : ∀ j < EA.lh s, tag s j ≠ 1 → HeadPacket (piece j) (arity s j) (tag s j)) :
    ∀ i < EA.lh s, sort s i ≠ 0 → ∃ n ≤ log (chunk s i width piece hd),
      ParsedPacket (chunk s i width piece hd) n (sort s i) ∧
      (sort s i = 2 →
        F p skeleton s i =
          F p skeleton (tokenize (chunk s i width piece hd)
            (log (chunk s i width piece hd)) n) (n-1)) := by
  let w := fun i => chunk s i width piece hd
  let hW := chunk_local s width hd
  let hS := sort_locallyDelta0.comp₂ (.const s) (LocallyDelta0Function.var (V := V) (0 : Fin 1))
  let b := LocallyDelta0Function.var (V := V) (0 : Fin 2)
  let i₀ := LocallyDelta0Function.var (V := V) (1 : Fin 2)
  let hWi := hW.retraction (Fin.succ : Fin 1 → Fin 2)
  let hSi := hS.retraction (Fin.succ : Fin 1 → Fin 2)
  intro row hrow hs
  refine typed_splice_induction s width hd (D := fun _ => True)
    (fun j hj _ => hsize j hj) (fun j hj _ => hHead j hj)
    (LocallyDelta0.of_definable (by definability)) (fun _ _ _ _ => trivial)
    (fun i z n => sort s i = 2 → F p skeleton s i = F p skeleton (tokenize z (log z) n) (n-1))
    ?_ ?_ ?_ ?_ row hrow trivial hs
  · exact (LocallyDelta0.eq hSi (.const 2)).imp <|
      LocallyDelta0.eq ((F_local p).comp₂ (.const s) i₀)
        ((F_local p).comp₂ (tokenize_local.comp₃ hWi (packetWidth_local.comp₁ hWi) b)
          (LocallyDelta0Function.sub.comp₂ b (.const 1)))
  · intro i hi _ h
    obtain ⟨n,hN⟩ := splice_leaf hVar hHead hi h
    exact ⟨n,hN,by simp [sort_leaf h]⟩
  · intro i _ _ _ ha _ hsort hh n hN hNF hOut hf
    have hk : sort s (left s i) = 2 := hsort.symm.trans hf
    have hN2 : ParsedPacket (w (left s i)) n 2 := hk ▸ hN
    obtain ⟨htag,hchild⟩ := raw_F_unary_children p hh hN2
    have hnot : ¬ (tag s i = 7 ∨ tag s i = 8) := by
      intro e
      have h' := ha
      unfold arity at h'
      rcases e with e | e <;> simp only [e] at h' <;>
        repeat' (split at h' <;> simp_all)
    apply F_eq_of_children p hf (hOut.2.2.2.trans hf)
    · simpa only [one_add_tsub_one] using htag.symm
    · intro _
      simpa only [one_add_tsub_one] using (hNF hk).trans hchild.symm
    · exact fun e => (hnot e).elim
  · intro i _ _ _ _ _ _ _ hh k hK₁ hK₂ hK n m hN hM hNF hMF hOut hf
    let cs := tokenize (append (piece i) (append (w (left s i)) (w (right s i))))
      (log (append (piece i) (append (w (left s i)) (w (right s i))))) (1+(n+m))
    obtain ⟨eh,_⟩ := rawConcat_embeddings hh.1 (rawConcat_complete hN.1 hM.1)
    have base0 : (0:V) < EA.lh (tokenize (piece i) (log (piece i)) 1) := by
      rw [(tokenize_table _ _ _).2]; simp
    have htag : tag cs (n+m) = tag s i := by
      simpa only [add_zero] using (eh.tag_eq base0).trans hh.2.2
    have hfinal : sort cs (n+m) = 2 := by
      simpa only [one_add_tsub_one] using hOut.2.2.2.trans hf
    rw [one_add_tsub_one]
    apply F_eq_of_children p hf hfinal htag.symm
    · intro hn5
      have k2 : k = 2 := by
        rcases hK with ⟨_,_,h⟩ | ⟨h,_,_⟩ | ⟨_,e,_⟩
        · exact False.elim (by simp [h] at hf)
        · exact False.elim (hn5 h)
        · exact e
      have hN2 : ParsedPacket (w (left s i)) n 2 := k2 ▸ hN
      have hM2 : ParsedPacket (w (right s i)) m 2 := k2 ▸ hM
      have hC := raw_F_binary_children p hh hN2 hM2
      exact (hNF (hK₁.trans k2)).trans hC.2.1.symm
    · intro h78
      have k2 : k = 2 := by
        rcases hK with ⟨_,_,h⟩ | ⟨h,_,_⟩ | ⟨_,e,_⟩
        · exact False.elim (by simp [h] at hf)
        · exact False.elim (by simp [h] at h78)
        · exact e
      have hN2 : ParsedPacket (w (left s i)) n 2 := k2 ▸ hN
      have hM2 : ParsedPacket (w (right s i)) m 2 := k2 ▸ hM
      have hC := raw_F_binary_children p hh hN2 hM2
      exact (hMF (hK₂.trans k2)).trans hC.2.2.symm

theorem reparse_replacementWord_F (p : Templates V) {s n root width : V} (hs : RawComplete s n)
    (hRoot : root < n) (hWidth : log s+1 ≤ width)
    {r : V → V} (hr : LocallyDelta0Function₁ r)
    (hcap : ∀ x, r x ≤ Exp.exp width)
    (hterm : ∀ x, 0 < r x → ∃ m, ParsedPacket (r x) m 1)
    (hSort : sort (tokenize s (log s) n) root ≠ 0) :
    let a := tokenize s (log s) n
    let w := replacementWord a root width (tokenWord s (log s) n) r (tokenWord_local s (log s) n) hr
    ∃ m ≤ log w, ParsedPacket w m (sort a root) ∧
      (sort a root = 2 →
        F p skeleton a root = F p skeleton (tokenize w (log w) m) (m-1)) := by
  let a := tokenize s (log s) n
  have hA : EA.Seq a ∧ EA.lh a = n := tokenize_table _ _ _
  let ht := tokenWord_local s (log s) n
  let hd := selected_local a root ht hr
  have hsize := selected_size_on_free (root := root) (r := r) hs hWidth (fun x _ => hcap x)
  have hVar := selected_var_on_free (root := root) (r := r) hs (fun x _ => hterm x)
  have hHead := selected_head_name hs root r
  exact typed_splice_F p a width hd hsize hVar
    (fun j hj h => (hHead j hj h).1) root (hA.2.symm ▸ hRoot) hSort

/-- The actual lexer-selected registry, with unique lexical count, sees
exactly the same logical template after substitution at a formula row. -/
theorem reparse_replacementWord_rawF (p : Templates V) {s n root width : V}
    (hs : RawComplete s n) (hRoot : root < n) (hWidth : log s+1 ≤ width)
    {r : V → V} (hr : LocallyDelta0Function₁ r)
    (hcap : ∀ x, r x ≤ Exp.exp width)
    (hterm : ∀ x, 0 < r x → ∃ m, ParsedPacket (r x) m 1)
    (hSort : sort (rawTokens s) root = 2) :
    let w := replacementWord (rawTokens s) root width (tokenWord s (log s) n) r
      (tokenWord_local s (log s) n) hr
    (∃ m ≤ log w, ParsedPacket w m 2) ∧
      F p skeleton (rawTokens s) root =
        F p skeleton (rawTokens w) (EA.lh (rawTokens w)-1) := by
  rw [rawTokens_of_complete hs] at hSort ⊢
  obtain ⟨m,hm,hp,hF⟩ := reparse_replacementWord_F p hs hRoot hWidth hr hcap hterm
    (hSort.symm ▸ (by simp : (2:V) ≠ 0))
  let w := replacementWord (tokenize s (log s) n) root width (tokenWord s (log s) n) r
    (tokenWord_local s (log s) n) hr
  have hL : EA.lh (rawTokens w) = m := (rawTokens_spec hp.1).2.1
  refine ⟨⟨m,hm,hSort ▸ hp⟩,?_⟩
  change F p skeleton (tokenize s (log s) n) root =
    F p skeleton (rawTokens w) (EA.lh (rawTokens w)-1)
  rw [hL,rawTokens_of_complete hp.1]
  exact hF hSort

end TruthLib.EATypedPrefix
