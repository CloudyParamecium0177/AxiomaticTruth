import PropSnd.NumeralRule.NativeDeductiveSchema
namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open Pat
/-- This finite check only validates the *shape* of a fixed derivation.
Its soundness below constructs a proof checked by PA itself. -/
def Plan.accept : Plan → List Pat → Bool
  | .ax i, Γ =>
    match Γ[i]? with
    | some p => decide (p.dual ∈ Γ)
    | _ => false
  | .both i l r, Γ =>
    match Γ[i]? with
    | some (.conj p q) => l.accept (p::Γ) && r.accept (q::Γ)
    | _ => false
  | .either i d, Γ =>
    match Γ[i]? with
    | some (.disj p q) => d.accept (p::q::Γ)
    | _ => false
  | .eigen i d, Γ =>
    match Γ[i]? with
    | some (.full p) => d.accept (p::Γ.map (ren Nat.succ))
    | _ => false
  | .inst i k d, Γ =>
    match Γ[i]? with
    | some (.someQ p) => d.accept (ren (replaceTop k) p::Γ)
    | _ => false

theorem Plan.valid (A : Sig V) (Γ : List Pat) (d : Plan)
    (h : d.accept Γ = true) : Valid (Γ.map (out A)) d := by
  induction d generalizing Γ with
  | ax i =>
    cases e : Γ[i]? with
    | none => simp [accept,e] at h
    | some p =>
      simp [accept,e] at h
      apply Valid.ax (p:=out A p) (by simp [e])
      have H := List.mem_map_of_mem (f:=out A) h
      simpa only [out,read_dual] using H
  | both i l r hl hr =>
    cases e : Γ[i]? with
    | none => simp [accept,e] at h
    | some u =>
      cases u <;> simp [accept,e] at h
      case conj p q =>
        apply Valid.both (p:=out A p) (q:=out A q)
        · simp [e,out,Pat.read]
        · exact hl _ h.1
        · exact hr _ h.2
  | either i d ih =>
    cases e : Γ[i]? with
    | none => simp [accept,e] at h
    | some u =>
      cases u <;> simp [accept,e] at h
      case disj p q =>
        apply Valid.either (p:=out A p) (q:=out A q)
        · simp [e,out,Pat.read]
        · exact ih _ h
  | eigen i d ih =>
    cases e : Γ[i]? with
    | none => simp [accept,e] at h
    | some u =>
      cases u <;> simp [accept,e] at h
      case full p =>
        apply Valid.eigen (m:=Pat.read A (up name) p)
        · simp [e,out,Pat.read]
        · rw [out_eigen]
          have E : out A ∘ ren Nat.succ = (Bootstrapping.Semiformula.shift : Form V → Form V) ∘ out A := by
            funext z; exact out_shift A z
          simpa only [List.map_cons,List.map_map,E] using ih _ h
  | inst i k d ih =>
    cases e : Γ[i]? with
    | none => simp [accept,e] at h
    | some u =>
      cases u <;> simp [accept,e] at h
      case someQ p =>
        apply Valid.inst (m:=Pat.read A (up name) p)
        · simp [e,out,Pat.read]
        · rw [out_inst]
          exact ih _ h

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

/-- Cut a real PA proof against the first (negative) hypothesis. -/
def discharge : Program :=
  let s := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let h := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  node 8 s (.pair p (.pair (node 6 (.ins p s) h) d))

theorem discharge_ok {Γ : List (Form V)} {p : Form V} {h d : V}
    (hp : Proof 0 h p.val) (hd : PA.DerivationOf d (seq (∼p::Γ))) :
    PA.DerivationOf (discharge.eval ⟪seq Γ,p.val,h,d⟫) (seq Γ) := by
  let s := seq Γ
  have hs : IsFormulaSet ℒₒᵣ (insert p.val s) := by simp [s,seq_ok]
  have hD : PA.DerivationOf (wkRule (insert p.val s) h) (insert p.val s) :=
    ⟨by simp,Theory.Derivation.wkRule hs (by intro x hx; simp at hx; simp [hx])
      ((proof_empty _ _).mp hp)⟩
  have e : discharge.eval ⟪seq Γ,p.val,h,d⟫ =
      cutRule s p.val (wkRule (insert p.val s) h) d := by
    simp [s,discharge,node,cutRule,wkRule]
  rw [e]
  exact ⟨by simp [s],Theory.Derivation.cutRule hD hd⟩

end
end PropSnd.NumeralRule.NativeDeductive

