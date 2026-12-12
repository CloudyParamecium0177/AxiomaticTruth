import TruthLib.EAClosingFusionRestriction

namespace TruthLib.EAClosingFusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan EAClosingTokenAssembly EAClosingWordCuts
open EAPaperInstanceGraph
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem token_singleton {s : V} (h : RawComplete s 1) :
    tokenWord s (log s) 1 0=s := by
  rw [token_eq_cut (by simp : (0:V)<1),zero_add,edge_end,edge_zero h,tsub_zero,cut_whole h.1]

open scoped Classical

/-- Crossing one unary row disables only the name it binds. Zero here
means “keep the original token”, not the word for the numeral zero. -/
noncomputable def underUnary (s i : V) (r : V → V) (x : V) : V :=
  if BindsAt s i x then 0 else r x

theorem underUnary_local (s i : V) {r : V → V} (hr : LocallyDelta0Function₁ r) :
    LocallyDelta0Function₁ (underUnary s i r) :=
  LocallyDelta0Function.ite (bindsAt_comp (.const s) (.const i) (.var 0)) (.const 0) hr

theorem underUnary_binder {s i x : V} (ht : tag s i=9 ∨ tag s i=10)
    (hx : name s i=x) (r : V → V) : underUnary s i r = suppress x r := by
  funext y
  simp only [underUnary,BindsAt,ht,hx,suppress,true_and,(eq_comm : x=y ↔ y=x)]

theorem underUnary_nonbinder {s i : V} (ht : tag s i≠9 ∧ tag s i≠10)
    (r : V → V) : underUnary s i r = r := by
  funext y
  simp [underUnary,BindsAt,ht.1,ht.2]

theorem underUnary_single {s i x : V} (hb : ¬BindsAt s i x) (w : V) :
    underUnary s i (single x w) = single x w := by
  funext y
  by_cases he : y=x
  · simp [underUnary,he,hb]
  · simp [underUnary,single,he]

/-- The body map is specified only on free names of the body, including
those captured by the head. No bound on unused entries is necessary. -/
theorem replacementWord_unary_scoped {s i W : V} (hi : 0<i) (ha : arity s i=1)
    {tok r q : V → V} (ht : LocallyDelta0Function₁ tok)
    (hr : LocallyDelta0Function₁ r) (hq : LocallyDelta0Function₁ q)
    (hw : 0<tok i ∧ tok i≤Exp.exp W)
    (agree : ∀ x, FreeSlot s (left s i) x → q x=underUnary s i r x) :
    replacementWord s i W tok r ht hr =
      append (tok i) (replacementWord s (left s i) W tok q ht hq) := by
  let a := selected s i tok r
  let b := selected s (left s i) tok q
  have hnv := nonvar (Or.inl ha)
  have hei : a i=tok i := selected_nonvariable hnv ..
  change chunk s i W a (selected_local s i ht hr)=_
  rw [chunk_unary hi ha _ (hei.symm ▸ hw),hei]
  congr 1
  unfold chunk replacementWord
  apply prefix_congr
  intro j _
  let u := j+lowRow s (left s i)
  change a u = b u
  unfold a b selected
  rw [freeOcc_unary hi ha hnv]
  by_cases hf : FreeOcc s (left s i) u (name s u)
  · rw [agree _ ⟨u,hf.1.1,hf⟩]
    by_cases hb : BindsAt s i (name s u) <;> simp [hf,underUnary,hb]
  · simp [hf]

/-- A reparsed unary packet emits its literal header, then the body's
scan with the scoped replacement. Only the header must fit this fixed
width: the body is scanned at the same width on both sides. -/
theorem act_unary_scoped {h s n t k W : V} (hh : HeadPacket h 1 t)
    (hs : ParsedPacket s n k) (hk : k≠0) (hW : h≤Exp.exp W)
    {r q : V → V} (hr : LocallyDelta0Function₁ r) (hq : LocallyDelta0Function₁ q)
    (agree : ∀ x, RawFV s n x → q x=underUnary (tokenize h (log h) 1) 0 r x) :
    act W (append h s) (1+n) r hr = append h (act W s n q hq) := by
  let z := append h s
  let a := tokenize z (log z) (1+n)
  let tok := tokenWord z (log z) (1+n)
  obtain ⟨eh,es⟩ := rawConcat_embeddings hh.1 hs.1
  have hi : (0:V)<EA.lh (tokenize h (log h) 1) := by rw [(tokenize_table ..).2]; simp
  have ha : arity a n=1 := by simpa only [add_zero] using (eh.arity_eq hi).trans hh.2.1
  have hword : tok n=h := by
    simpa only [add_zero,token_singleton hh.1] using concat_token_left hh.1 hs.1 (i:=0) (by simp)
  have hidx : 1+n-1=n := by rw [add_comm,add_tsub_cancel_right]
  have hb : n-1 < EA.lh (tokenize s (log s) n) := by
    rw [(tokenize_table ..).2]; exact pred_lt_self_of_pos hs.2.1
  have step (x : V) (hx : FreeSlot a (left a n) x) : q x=underUnary a n r x := by
    have hf : RawFV s n x := (es.freeSlot_iff hb (hs.2.2.2.symm ▸ hk)).mp
      (by simpa only [zero_add,left] using hx)
    have bind : BindsAt a n x ↔ BindsAt (tokenize h (log h) 1) 0 x := by
      simpa only [add_zero] using eh.binds_eq (x:=x) hi
    rw [agree x hf]
    simp only [underUnary,bind]
  change replacementWord a (1+n-1) W tok r _ hr=_
  rw [hidx,replacementWord_unary_scoped hs.2.1 ha _ hr hq
    (hword.symm ▸ And.intro hh.1.1 hW) step,hword]
  congr 1
  have hrest := act_embedding hs hk es
    (fun j hj => by simpa only [zero_add] using concat_token_right hh.1 hs.1 hj) W q hq
  simpa only [zero_add,left,a,tok,z,act] using hrest

/-- For any nonbinding unary constructor the original map remains valid.
The arity hypothesis already excludes variable tokens. -/
theorem act_unary_nonbinder {h s n t k W : V} (hh : HeadPacket h 1 t)
    (hs : ParsedPacket s n k) (hk : k≠0) (hW : h≤Exp.exp W)
    (hb : t≠9 ∧ t≠10) (r : V → V) (hr : LocallyDelta0Function₁ r) :
    act W (append h s) (1+n) r hr = append h (act W s n r hr) := by
  apply act_unary_scoped hh hs hk hW hr hr
  intro x _
  rw [underUnary_nonbinder (hh.2.2.symm ▸ hb)]

/-- Single-name substitution commutes literally with a unary row
when that unary row does not bind its target. The row can be an unrelated binder. -/
theorem active_unary {s i x w W : V} (hi : 0<i) (ha : arity s i=1)
    (hb : ¬BindsAt s i x) {tok : V → V} (ht : LocallyDelta0Function₁ tok)
    (hw : 0<tok i ∧ tok i≤Exp.exp W) :
    replacementWord s i W tok (single x w) ht (single_local ..) =
    append (tok i) (replacementWord s (left s i) W tok (single x w) ht (single_local ..)) := by
  apply replacementWord_unary_scoped hi ha ht (single_local ..) (single_local ..) hw
  intro y _
  rw [underUnary_single hb]

/-- This is the actual reparsed packet equation, not a recurrence about
a row of the pre-substitution array. -/
theorem act_unary {h s n t k x w W : V} (hh : HeadPacket h 1 t)
    (hs : ParsedPacket s n k) (hk : k≠0) (hW : h≤Exp.exp W)
    (hb : ¬ BindsAt (tokenize h (log h) 1) 0 x) :
    act W (append h s) (1+n) (single x w) (single_local ..) =
    append h (act W s n (single x w) (single_local ..)) := by
  apply act_unary_scoped hh hs hk hW (single_local ..) (single_local ..)
  intro y _
  rw [underUnary_single hb]

end TruthLib.EAClosingFusion
