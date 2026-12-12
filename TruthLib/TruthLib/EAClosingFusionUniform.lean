import TruthLib.EAClosingFusion
import TruthLib.EAWordParameter

/-! Uniform elementary evaluation of a whole raw replacement scan as the
packet, its internal token length, and the binder state vary. This is
needed to apply EA induction to nested substitutions. -/
namespace TruthLib.EAClosingFusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem tokenWord_comp {k : ℕ} {s m n i : (Fin k → V) → V}
    (hs : LocallyDelta0Function s) (hm : LocallyDelta0Function m)
    (hn : LocallyDelta0Function n) (hi : LocallyDelta0Function i) :
    LocallyDelta0Function (fun v => tokenWord (s v) (m v) (n v) (i v)) := by
  let j := LocallyDelta0Function.sub.comp₂ (LocallyDelta0Function.sub.comp₂ hn (.const 1)) hi
  let cu := LocallyDelta0Function.pi₁.comp₁ (lexRow_local.comp₃ hs hm j)
  let st := LocallyDelta0Function.ite (LocallyDelta0.eq j (.const 0)) (.const 0)
    (LocallyDelta0Function.pi₁.comp₁ (lexRow_local.comp₃ hs hm (LocallyDelta0Function.sub.comp₂ j (.const 1))))
  let w := LocallyDelta0Function.sub.comp₂ cu st
  exact LocallyDelta0Function.add.comp₂ (LocallyDelta0Function.exp.comp₁ w)
    (frontField_local.comp (f := ![s,m,_,_]) (Fin.forall_fin_succ.mpr ⟨hs,Fin.forall_fin_succ.mpr
      ⟨hm,Fin.forall_fin_succ.mpr ⟨st,Fin.forall_fin_succ.mpr ⟨w,finZeroElim⟩⟩⟩⟩))

/-- Whole-packet scan, not an external recursive traversal of formulas. -/
noncomputable def maskedScan (W : V) (R : V → V → V)
    (hR : LocallyDelta0Function (fun v : Fin 2 → V => R (v 0) (v 1)))
    (s n a : V) : V :=
  let t := tokenize s (log s) n
  let r := R a
  let hr : LocallyDelta0Function₁ r := hR.comp₂ (.const a) (.var 0)
  scanPrefix W (selected t (n-1) (tokenWord s (log s) n) r)
    (selected_local t (n-1) (tokenWord_local ..) hr) n

theorem maskedScan_local (W : V) (R : V → V → V)
    (hR : LocallyDelta0Function (fun v : Fin 2 → V => R (v 0) (v 1))) :
    LocallyDelta0Function (fun v : Fin 3 → V => maskedScan W R hR (v 0) (v 1) (v 2)) := by
  classical
  let f := fun (p : Fin 3 → V) => selected (tokenize (p 0) (log (p 0)) (p 1))
    (p 1-1) (tokenWord (p 0) (log (p 0)) (p 1)) (R (p 2))
  let x (i : Fin 4) := LocallyDelta0Function.var (V:=V) i
  let m := packetWidth_local.comp₁ (x 1)
  let t := tokenize_local.comp₃ (x 1) m (x 2)
  let root := LocallyDelta0Function.sub.comp₂ (x 2) (.const 1)
  let name := name_locallyDelta0.comp₂ t (x 0)
  let rx := hR.comp₂ (x 3) name
  have hf : LocallyDelta0Function (fun v : Fin 4 → V => f (v ·.succ) (v 0)) :=
    LocallyDelta0Function.ite ((freeOcc_comp t root (x 0) name).and (LocallyDelta0.lt (.const 0) rx))
      rx (tokenWord_comp (x 1) m (x 2) (x 0))
  let v (j : Fin 3) := LocallyDelta0Function.var (V:=V) j
  have hg := (family W f hf).result_locallyDelta0.comp_cons
    (LocallyDelta0Function.sub.comp₂ (v 1) (.const 1)) v
  have he := LocallyDelta0Function.ite (LocallyDelta0.eq (v 1) (.const 0)) (.const 1) hg
  have eq : (fun p : Fin 3 → V => if p 1=0 then (1:V) else (family W f hf).result p (p 1-1)) =
      (fun p : Fin 3 → V => maskedScan W R hR (p 0) (p 1) (p 2)) := by
    funext p
    dsimp only [maskedScan,scanPrefix]
    split <;> rename_i hh
    · simp
    · simpa only [hh,ite_false] using specialize_scan W f hf p (selected_local _ _ (tokenWord_local ..) (hR.comp₂ (.const _) (.var 0))) (p 1-1)
  rw [←eq]
  exact he

end TruthLib.EAClosingFusion
