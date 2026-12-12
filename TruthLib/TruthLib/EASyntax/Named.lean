import TruthLib.EASyntax.Substitution
import TruthLib.EAClosingRepresentations
import TruthLib.EAFreeSplice

/-! Internal environments of closed names, indexed by witness discipline.
Entry 0 in a table denotes absence; lookup there returns the positive word
for the numeral 0. No step compares the values of distinct term codes. -/

namespace TruthLib.EAPaperTruthRead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAPaperRawCT TruthLib.EASuccessorNumeral
open TruthLib.EAFixedGraphDisquotation TruthLib.EAFixedGraphWords
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix
open TruthLib.EALiteralSubstitution TruthLib.EAStrings TruthLib.EAWordScan
open TruthLib.EAPaperInstanceGraph TruthLib.EATypedPrefix
open TruthLib.EAPaperLeafChildGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

abbrev Name (closed : Bool) := {w : V // NameAllowed closed w}

noncomputable def nameAt (e y : V) : V :=
  if EA.znth e y=0 then numeralWord 0 else EA.znth e y

theorem nameAt_local (e : V) : LocallyDelta0Function₁ (nameAt e) :=
  let k := LocallyDelta0Function.znth.comp₂ (.const e) (.var 0)
  LocallyDelta0Function.ite (LocallyDelta0.eq k (.const 0)) (.const (numeralWord 0)) k

abbrev NameEnv (closed : Bool) := {e : V // ∀ y, NameAllowed closed (nameAt e y)}

theorem name_nz {closed : Bool} {w : V} (h : NameAllowed closed w) : w ≠ 0 := by
  intro hz
  obtain ⟨i,hi,_,_,_⟩ := h.1
  have he : rawTokens (0:V) = 0 := by
    simp [rawTokens,RawComplete]
  rw [hz,he,show EA.lh (0:V)=0 from EA.lh_empty] at hi
  exact (lt_add_one i).not_ge (hi.symm ▸ zero_le)

noncomputable def name {closed : Bool} (e : NameEnv (V := V) closed) (y : V) :
    Name (V := V) closed := ⟨nameAt e.1 y,e.2 y⟩

theorem nameAt_put_self {closed : Bool} (e x : V) (w : Name (V := V) closed) :
    nameAt (densePut e x w.1) x = w.1 := by
  unfold nameAt
  rw [densePut_read,ite_eq_left rfl,ite_eq_right (name_nz w.2)]

theorem nameAt_put_of_ne (e x y w : V) (h : x ≠ y) :
    nameAt (densePut e x w) y = nameAt e y := by
  simp [nameAt,densePut_read,h.symm]

noncomputable def put {closed : Bool} (e : NameEnv (V := V) closed) (x : V)
    (w : Name (V := V) closed) : NameEnv (V := V) closed :=
  ⟨densePut e.1 x w.1,fun y => by
    by_cases he : x=y
    · subst y; rw [nameAt_put_self]; exact w.2
    · rw [nameAt_put_of_ne _ _ _ _ he]; exact e.2 y⟩

theorem read_put {closed : Bool} (e : NameEnv (V := V) closed) (x : V) (w : Name (V := V) closed) :
    name (put e x w) x = w :=
  Subtype.ext (nameAt_put_self e.1 x w)

theorem keep_put {closed : Bool} (e : NameEnv (V := V) closed) (x y : V)
    (w : Name (V := V) closed) (h : x ≠ y) : name (put e x w) y = name e y :=
  Subtype.ext (nameAt_put_of_ne e.1 x y w.1 h)

noncomputable def numeralName (closed : Bool) (a : V) : Name (V := V) closed :=
  ⟨numeralWord a,numeral_closed a,.inr ⟨a,rfl⟩⟩

noncomputable def emptyEnv (closed : Bool) : NameEnv (V := V) closed :=
  ⟨0,fun y => by
    have hz : EA.znth (0:V) y = 0 := le_antisymm (EA.znth_le _ _) zero_le
    rw [nameAt,hz,ite_eq_left rfl]; exact (numeralName (V := V) closed 0).2⟩

noncomputable def seed (closed : Bool) (a : V) : NameEnv (V := V) closed :=
  put (emptyEnv closed) 0 (numeralName closed a)

theorem seed_reads {closed : Bool} (a : V) :
    value (name (seed closed a) 0).1 = a := by
  rw [seed,read_put]
  exact numeral_value a

noncomputable def closingWords (p n e : V) : V → V :=
  selected (rawTokens p) (n-1) (tokenWord p (log p) n) (nameAt e)

theorem closingWords_local (p n e : V) : LocallyDelta0Function₁ (closingWords p n e) :=
  selected_local _ _ (tokenWord_local ..) (nameAt_local e)

/-- The bound covers both original lexical rows and internally named
closed terms read out of a coded environment. -/
noncomputable def closingWidth (p e : V) : V := (log p+1)+(e+numeralWord 0+1)

noncomputable def close (p e : V) : V :=
  let n := EA.lh (rawTokens p)
  scanPrefix (closingWidth p e) (closingWords p n e) (closingWords_local p n e) n

theorem words_admissible {p n : V} (hp : RawComplete p n)
    {closed : Bool} (e : NameEnv (V := V) closed) {i : V} (hi : i<n) :
    0 < closingWords p n e.1 i ∧ closingWords p n e.1 i ≤ Exp.exp (closingWidth p e.1) := by
  unfold closingWords selected
  split
  · let x := nameAt e.1 (EATypedPrefix.name (rawTokens p) i)
    have hx : 0 < x := pos_iff_ne_zero.mpr (name_nz (e.2 _))
    have hB : x ≤ e.1+numeralWord 0 := by
      unfold x nameAt
      split
      · exact le_add_self
      · exact (EA.znth_le _ _).trans le_self_add
    refine ⟨hx, (code_lt hx).le.trans (EA.exp_monotone_le.mpr ?_)⟩
    exact (add_le_add_left ((packetWidth_le x).trans hB) 1).trans le_add_self
  · obtain ⟨hpos,hb⟩ := tokenWord_bound hp.2 hi
    exact ⟨hpos,hb.trans (EA.exp_monotone_le.mpr le_self_add)⟩

/-- This support theorem needs equality of the actual literal names. It
does not assume equality of values is enough for the original truth T. -/
theorem close_eq_on_free {p : V} {closed : Bool} {e f : NameEnv (V := V) closed}
    (hp : RawComplete p (EA.lh (rawTokens p)))
    (he : ∀ x, HasFree p x → name e x = name f x) :
    close p e.1 = close p f.1 := by
  apply EAClosingRepresentations.same_scan
  · intro i hi
    unfold closingWords selected
    by_cases hf : FreeOcc (rawTokens p) (EA.lh (rawTokens p)-1) i
        (EATypedPrefix.name (rawTokens p) i)
    · simp only [hf,true_and]
      have hfree : HasFree p (EATypedPrefix.name (rawTokens p) i) := by
        refine ⟨_,hp,?_⟩
        unfold RawFV
        rw [← rawTokens_of_complete hp]
        exact ⟨i,hf.1.1,hf⟩
      have heq := congrArg Subtype.val (he _ hfree)
      change nameAt e.1 _ = nameAt f.1 _ at heq
      rw [heq]
    · rw [ite_eq_right (fun h => hf h.1),ite_eq_right (fun h => hf h.1)]
  · exact fun i hi => words_admissible hp e hi
  · exact fun i hi => words_admissible hp f hi

theorem nameAt_le (e x : V) : nameAt e x ≤ e+numeralWord 0 := by
  unfold nameAt
  split
  · exact le_add_self
  · exact (EA.znth_le _ _).trans le_self_add

theorem close_is_replace {p n : V} (hp : ParsedPacket p n 2) (e : V) :
    close p e = replacementWord (tokenize p (log p) n) (n-1) (closingWidth p e)
      (tokenWord p (log p) n) (nameAt e) (tokenWord_local ..) (nameAt_local ..) := by
  have hl := (rawTokens_spec hp.1).2.1
  unfold close replacementWord
  rw [hl]
  have hlow : lowRow (tokenize p (log p) n) (n-1) = 0 := by
    simp [lowRow,hp.2.2.1]
  simp only [hlow,tsub_zero,sub_add_self_of_le (pos_iff_one_le.mp hp.2.1)]
  apply prefix_congr
  intro j _
  rw [closingWords,rawTokens_of_complete hp.1]
  simp [shiftedPiece]

theorem nameAt_cap (p : V) {closed : Bool} (e : NameEnv (V := V) closed) (x : V) :
    nameAt e.1 x ≤ Exp.exp (closingWidth p e.1) := by
  have hp : 0 < nameAt e.1 x := pos_iff_ne_zero.mpr (name_nz (e.2 x))
  exact (code_lt hp).le.trans (EA.exp_monotone_le.mpr
    ((add_le_add_left ((packetWidth_le _).trans (nameAt_le e.1 x)) 1).trans le_add_self))

/-- The literal name environment closes every syntactically legal formula,
for both witness conventions. This is an internal splice proof, not a
judgment about the truth of the resulting packet. -/
theorem close_sent {p : V} (hp : FormulaWord p) {closed : Bool} (e : NameEnv (V := V) closed) :
    SentenceWord (close p e.1) := by
  obtain ⟨n,hp⟩ := hp
  rw [close_is_replace hp]
  exact EASyntax.act_closed hp (by simp) (nameAt_local e.1)
    le_self_add (fun y _ => ⟨nameAt_cap p e y,(e.2 y).1⟩)

end TruthLib.EAPaperTruthRead
