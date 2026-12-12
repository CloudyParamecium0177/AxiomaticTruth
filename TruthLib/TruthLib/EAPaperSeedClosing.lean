import TruthLib.EAPaperNameClosingLaws
import TruthLib.EASyntax.Substitution

/-! Closing a word with at most one free variable uses the corresponding
literal name from the environment. No comparison of term values is involved. -/
namespace TruthLib.EASyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAFieldLexer EATypedPrefix
open EAStrings EAClosingFusion EAPaperTruthRead EAPaperRawCT EAPaperInstanceGraph
open EAFixedGraphDisquotation

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- A substitution on a formula with at most one free name only
consults that name. Width and positivity are required at x alone, never
on unrelated entries. The conclusion is literal equality of words. -/
theorem act_oneFree_eq_replaceName {p x n W : V} {r : V → V}
    (hp : OneFree x p) (hn : ParsedPacket p n 2) (hr : LocallyDelta0Function₁ r)
    (hW : log p + 1 ≤ W) (pos : 0 < r x) (cap : r x ≤ Exp.exp W) :
    act W p n r hr = replaceName x p (r x) := by
  rw [replaceName_eq_act hn]
  apply act_congr_on_fv hn hr (single_local ..) hW le_self_add
  · intro y hy
    rw [hp.2 y ⟨n,hn.1,hy⟩, single, ite_eq_left rfl]
    exact ⟨cap,(code_lt pos).le.trans (EA.exp_monotone_le.mpr le_add_self)⟩
  · intro y hy
    rw [hp.2 y ⟨n,hn.1,hy⟩, single, ite_eq_left rfl]

/-- The assertion also holds when x does not occur. Names in every other
slot are immaterial, and no increase of the code width is required. -/
theorem close_oneFree {closed : Bool} {p x : V} (hp : OneFree x p)
    (e : NameEnv (V := V) closed) :
    close p e.1 = replaceName x p (nameAt e.1 x) := by
  obtain ⟨n,hn⟩ := hp.1
  rw [close_width hn e le_rfl]
  exact act_oneFree_eq_replaceName hp hn (nameAt_local e.1) le_self_add
    (pos_iff_ne_zero.mpr (name_nz (e.2 x))) (nameAt_cap p e x)

end TruthLib.EASyntax

namespace TruthLib.EAPaperSeedClosing
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperTruthRead EAPaperRawCT EASuccessorNumeral

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem seed_close (closed : Bool) {p : V} (hp : OneFree 0 p) (a : V) :
    close p (seed closed a).1 = replaceName 0 p (numeralWord a) := by
  have he : nameAt (seed closed a).1 0 = numeralWord a :=
    congrArg Subtype.val (read_put (emptyEnv closed) 0 (numeralName closed a))
  rw [EASyntax.close_oneFree hp,he]

end TruthLib.EAPaperSeedClosing
