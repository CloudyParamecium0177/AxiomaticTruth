import PropSnd.NumeralRule.NativeLiteralPairProof

/-! A fixed binary wiring operation for graph certificates. This is for
the successor of the paired stage, whose two arguments are themselves pairs.
The existential witnesses are the actual values of the child circuits. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 300000
abbrev Rel := Semisentence ℒₒᵣ 3

omit [V ⊧ₘ* 𝗣𝗔] in
theorem tripleSlots {n : Nat} (v : Fin n → V) (i j k : Fin n) :
    (fun r => FirstOrder.Semiterm.val (standardModel V) v Empty.elim
      (![(#i : ClosedSemiterm ℒₒᵣ n),#j,#k] r)) = ![v i,v j,v k] := by
  funext r; fin_cases r <;> rfl

def join (p q r : Rel) : Rel :=
  “z a b. ∃ x y, !p x a b ∧ !q y a b ∧ !r z x y”

def joinCoeff (p q r : Rel) : Semisentence ℒₒᵣ 5 :=
  “z y x b a. !p x a b → !q y a b → !r z x y → !(join p q r) z a b”

omit [V ⊧ₘ* 𝗣𝗔] in
theorem join_models (p q r : Rel) (z a b : V) :
    Semiformula.Evalbm V ![z,a,b] (join p q r) ↔
      ∃ x y : V, Semiformula.Evalbm V ![x,a,b] p ∧ Semiformula.Evalbm V ![y,a,b] q ∧
        Semiformula.Evalbm V ![z,x,y] r := by
  simp [join,tripleSlots]

theorem pa_joinCoeff (p q r : Rel) : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' joinCoeff p q r := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,joinCoeff,tripleSlots]
  intro a b x y z hp hq hr
  exact (join_models p q r z a b).mpr ⟨x,y,hp,hq,hr⟩

/-- Output either field of either input pair; the unused input is simply
absent. The graph of the literal native pairing operation is not changed. -/
def field (second right : Bool) : Rel :=
  match second,right with
  | false,false => “z a b. ∃ t, !NativeLiteralPairProof.graph a z t”
  | false,true  => “z a b. ∃ t, !NativeLiteralPairProof.graph a t z”
  | true,false  => “z a b. ∃ t, !NativeLiteralPairProof.graph b z t”
  | true,true   => “z a b. ∃ t, !NativeLiteralPairProof.graph b t z”

def fieldCoeff (second right : Bool) : Semisentence ℒₒᵣ 4 :=
  match second,right with
  | false,false => “t z b a. !NativeLiteralPairProof.graph a z t → !(field false false) z a b”
  | false,true  => “t z b a. !NativeLiteralPairProof.graph a t z → !(field false true) z a b”
  | true,false  => “t z b a. !NativeLiteralPairProof.graph b z t → !(field true false) z a b”
  | true,true   => “t z b a. !NativeLiteralPairProof.graph b t z → !(field true true) z a b”

theorem pa_fieldCoeff (second right : Bool) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' fieldCoeff second right := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  cases second <;> cases right <;>
    simp [models_iff,fieldCoeff,field,tripleSlots] <;>
    intro a b z t h <;> exact ⟨t,h⟩

open private graph_eval from PropSnd.NumeralRule.NativeLiteralPairProof in
theorem field_models (second right : Bool) (z a b : V) :
    Semiformula.Evalbm V ![z,a,b] (field second right) ↔
      let v := if second then b else a
      z = if right then π₂ v else π₁ v := by
  cases second <;> cases right <;>
    simp [field,tripleSlots,graph_eval] <;> constructor
  · rintro ⟨t,h⟩; rw [h,pi₁_pair]
  · rintro rfl; exact ⟨π₂ a,(pair_unpair a).symm⟩
  · rintro ⟨t,h⟩; rw [h,pi₂_pair]
  · rintro rfl; exact ⟨π₁ a,(pair_unpair a).symm⟩
  · rintro ⟨t,h⟩; rw [h,pi₁_pair]
  · rintro rfl; exact ⟨π₂ b,(pair_unpair b).symm⟩
  · rintro ⟨t,h⟩; rw [h,pi₂_pair]
  · rintro rfl; exact ⟨π₁ b,(pair_unpair b).symm⟩

end
end PropSnd.NumeralRule.NativeD1Wire
