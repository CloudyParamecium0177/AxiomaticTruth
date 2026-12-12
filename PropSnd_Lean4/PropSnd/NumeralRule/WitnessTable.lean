import PropSnd.NumeralRule.WitnessOmegaGraph

/-! Arithmetic encoding of Paper IV's proposed signs and sparse numeral
witnesses. Sign bits are indexed by sentence code; the witness list is
consumed in increasing code order. All programs are model-internal, and
their fixed graph formulas mention no truth predicate. -/
namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code
open scoped LO.FirstOrder.Arithmetic Classical

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def two : Program := .constant 2
private def four : Program := .constant 4
private def powTwo (n : Program) : Program := .loop n .zero .one (.times two Program.acc)
def signBit (bits i : Program) : Program := .modulo (.quot bits (powTwo i)) two

private def payload (a : Program) : Program := .quot a four
private def innerUniversal (a : Program) : Program := payload (payload a)
def exNameP (a : Program) : Program := .fst (innerUniversal a)
def exMatrixP (a : Program) : Program := payload (.snd (innerUniversal a))

/-- Recognize only the actual old-syntax existential constructor by
exact reconstruction of the parsed code. -/
def exTagP (a : Program) : Program :=
  .testEq a (.exQ (exNameP a) (exMatrixP a))

theorem exTagP_sound {a : V} (h : (exTagP .arg).eval a = 1) :
    a = exQ ((exNameP .arg).eval a) ((exMatrixP .arg).eval a) := by
  rw [exTagP, Program.eqPass] at h
  simpa [Program.exQ, Program.allQ, Program.neg, Program.tag, Program.constant,
    Code.exQ, Code.allQ, Code.neg, one_add_one_eq_two,
    show (2:V)+1=3 from by exact_mod_cast (by decide : (2:ℕ)+1=3),
    show (3:V)+1=4 from by exact_mod_cast (by decide : (3:ℕ)+1=4)] using h

theorem exTagP_parts (x q : V) :
    (exNameP .arg).eval (exQ x q) = x ∧ (exMatrixP .arg).eval (exQ x q) = q := by
  have dn (a : V) : Code.neg a / 4 = a := by simpa [Code.neg] using Code.tag_div a 1 (by decide)
  have da (a b : V) : allQ a b / 4 = ⟪a,b⟫ := by simpa [allQ] using Code.tag_div ⟪a,b⟫ 3 (by decide)
  simp [exNameP, exMatrixP, innerUniversal, payload, four, Code.exQ, Program.constant,
    one_add_one_eq_two,
    show (2:V)+1=3 from by exact_mod_cast (by decide : (2:ℕ)+1=3),
    show (3:V)+1=4 from by exact_mod_cast (by decide : (3:ℕ)+1=4), dn, da]

theorem exTagP_exact (a : V) : (exTagP .arg).eval a = 1 ↔ ∃ x q, a = exQ x q := by
  constructor
  · intro h
    exact ⟨_,_,exTagP_sound h⟩
  · rintro ⟨x,q,rfl⟩
    have h := exTagP_parts x q
    rw [exTagP, Program.eqPass]
    simpa [Program.exQ, Program.allQ, Program.neg, Program.tag, Program.constant, Code.exQ,
      Code.allQ, Code.neg, one_add_one_eq_two,
      show (2:V)+1=3 from by exact_mod_cast (by decide : (2:ℕ)+1=3),
      show (3:V)+1=4 from by exact_mod_cast (by decide : (3:ℕ)+1=4),
      exNameP, exMatrixP] using congrArg₂ exQ h.1.symm h.2.symm

private def signs (v : Program) := Program.fst v
private def witnesses (v : Program) := Program.snd v
private def stateList := Program.fst Program.acc
private def stateWs := Program.fst (.snd Program.acc)
private def stateCount := Program.snd (.snd Program.acc)
private def rowSent := Program.call Program.sentenceTest Program.k
private def rowPositive := signBit (signs (.snd Program.par)) Program.k

/-- The state stores the growing signed list (initially K), the separate
witness-instance list, and the number of used witnesses. -/
def advance : Program :=
  .condEq rowSent .one
    (.condEq rowPositive .one
      (.condEq (exTagP Program.k) .one
        (.pair (.snoc stateList Program.k)
          (.pair (.snoc stateWs (.replace (exNameP Program.k)
             (.num (.entry (witnesses (.snd Program.par)) stateCount)) (exMatrixP Program.k)))
           (.plus stateCount .one)))
        (.pair (.snoc stateList Program.k) (.pair stateWs stateCount)))
      (.pair (.snoc stateList (.neg Program.k)) (.pair stateWs stateCount)))
    Program.acc

private def initialState : Program := .pair (.fst .arg) (.pair .zero .zero)

def scanP (k b v : Program) : Program :=
  .loop (.plus b .one) (.pair k v) initialState advance

noncomputable def scanSteps (k v n : V) : V :=
  (Program.recN initialState advance).eval ⟪n,⟪k,v⟫⟫

theorem scanP_eval (k b v : Program) (a : V) :
    (scanP k b v).eval a = scanSteps (k.eval a) (v.eval a) (b.eval a+1) := by
  simp [scanP, scanSteps, Program.loop]

@[simp] theorem scanSteps_zero (k v : V) : scanSteps k v 0 = ⟪k,⟪0,0⟫⟫ := by
  simp [scanSteps,initialState]

theorem scanSteps_succ (k v n : V) :
    scanSteps k v (n+1) = advance.eval ⟪n,⟪scanSteps k v n,⟪k,v⟫⟫⟫ := by
  simp [scanSteps, Program.eval_rec_succ]

private def appendAll (k s : Program) : Program :=
  .loop (.length s) (.pair k s) (.fst .arg) (.snoc Program.acc (.entry (.snd Program.par) Program.k))

theorem appendAll_eval (l s : Program) (a : V) :
    (appendAll l s).eval a = appendPart (l.eval a) (s.eval a) (len (s.eval a)) := by
  simp [appendAll, appendPart, appendProg, Program.loop]

/-- Output K followed by the sign list and then the ordered witness list. -/
def updateP : Program :=
  let k := Program.fst .arg
  let b := Program.fst (.snd .arg)
  let v := Program.snd (.snd .arg)
  let s := scanP k b v
  appendAll (.fst s) (.fst (.snd s))

private def canonicalCheck : Program :=
  let i := Program.fst .arg
  let v := Program.snd .arg
  .condEq (.call Program.sentenceTest i) .one .one (.testEq (signBit (signs v) i) .zero)

def validP : Program :=
  let k := Program.fst .arg
  let b := Program.fst (.snd .arg)
  let v := Program.snd (.snd .arg)
  .testAnd (.testLt (signs v) (powTwo (.plus b .one)))
    (.testAnd (.allBelow canonicalCheck (.plus b .one) v)
      (.testEq (.length (witnesses v)) (.snd (.snd (scanP k b v)))))

def validFormula : Semisentence ℒₒᵣ 3 :=
  “k b v. ∃ t u, !pairDef t b v ∧ !pairDef u k t ∧ !validP.graph 1 u”

def updateFormula : Semisentence ℒₒᵣ 4 :=
  “k b v z. ∃ t u, !pairDef t b v ∧ !pairDef u k t ∧ !updateP.graph z u”

theorem validFormula_read (k b v : V) :
    Semiformula.Evalbm V ![k,b,v] validFormula ↔ validP.eval ⟪k,⟪b,v⟫⟫ = 1 := by
  simp [validFormula, (Program.impl (V := V) validP).spec.iff, eq_comm]

theorem updateFormula_read (k b v z : V) :
    Semiformula.Evalbm V ![k,b,v,z] updateFormula ↔ z = updateP.eval ⟪k,⟪b,v⟫⟫ := by
  simp [updateFormula, (Program.impl (V := V) updateP).spec.iff]

theorem updateFormula_unique (k b v z z' : V)
    (h : Semiformula.Evalbm V ![k,b,v,z] updateFormula)
    (h' : Semiformula.Evalbm V ![k,b,v,z'] updateFormula) : z = z' :=
  ((updateFormula_read k b v z).mp h).trans (((updateFormula_read k b v z').mp h').symm)

theorem updateP_primrec : Primrec (Native.run updateP) := Native.run_primrec _


/-- The coded extension appends the witness-instance list only after all
signed decisions. The signed part starts with the entire original list. -/
theorem updateP_eval (k b v : V) :
    updateP.eval ⟪k,⟪b,v⟫⟫ =
      appendPart (π₁ (scanSteps k v (b+1))) (π₁ (π₂ (scanSteps k v (b+1))))
        (len (π₁ (π₂ (scanSteps k v (b+1))))) := by
  simp [updateP, appendAll_eval, scanP_eval]

theorem validP_character (k b v : V) :
    validP.eval ⟪k,⟪b,v⟫⟫ = 1 ↔
      π₁ v < (powTwo .arg).eval (b+1) ∧
      (∀ i ≤ b, ¬ Sent i → (signBit (.fst .arg) (.snd .arg)).eval ⟪π₁ v,i⟫ = 0) ∧
      len (π₂ v) = π₂ (π₂ (scanSteps k v (b+1))) := by
  simp [validP, canonicalCheck, signs, witnesses, powTwo, signBit, scanP_eval,
    lt_succ_iff_le, Program.sentencePass, ite_eq_left_iff, Program.loop, two, Program.constant]

/-- The model-existence proof's common-witness substep for the actual
arithmetically encoded signs and sparse witness list. The remaining
premise is precisely their finite satisfiability at each standard rank. -/
theorem realizeTable {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (base : Semisentence ℒₒᵣ 2) (k b w big : V) (hbig : CountableWitness.Nonstandard big)
    (finite : ∀ n : ℕ, ∃ v, validP.eval ⟪k,⟪b,v⟫⟫ = 1 ∧
      ∀ i : ℕ, i < n →
        ¬ Level (fun a c => Semiformula.Evalbm V ![a,c] base) i (updateP.eval ⟪k,⟪b,v⟫⟫) w) :
    ∃ v, validP.eval ⟪k,⟪b,v⟫⟫ = 1 ∧
      ∀ i : ℕ, ¬ Level (fun a c => Semiformula.Evalbm V ![a,c] base) i (updateP.eval ⟪k,⟪b,v⟫⟫) w := by
  obtain ⟨v,z,hv,hz,hi⟩ := CountableWitness.realizeChoiceRows cl ind base validFormula
    updateFormula k b w big hbig (updateFormula_unique k b) (by
      intro n
      obtain ⟨v,hv,hs⟩ := finite n
      exact ⟨v,updateP.eval ⟪k,⟪b,v⟫⟫,(validFormula_read k b v).mpr hv,
        (updateFormula_read k b v _).mpr rfl,hs⟩)
  rw [(updateFormula_read k b v z).mp hz] at hi
  exact ⟨v,(validFormula_read k b v).mp hv,hi⟩


/-- Exact arithmetic transition of the compiler. A nonsentence never enters
either list, and a numeral witness is consumed only for a positively signed
literal existential. -/
theorem scanSteps_recurrence (k v i : V) :
    let s := scanSteps k v i
    let c := π₂ (π₂ s)
    scanSteps k v (i+1) =
      if Sent i then
        if (signBit (.fst .arg) (.snd .arg)).eval ⟪π₁ v,i⟫ = 1 then
          if (exTagP .arg).eval i = 1 then
            ⟪concat (π₁ s) i,⟪concat (π₁ (π₂ s))
              (replace ((exNameP .arg).eval i) (num (nth (π₂ v) c))
                ((exMatrixP .arg).eval i)),c+1⟫⟫
          else ⟪concat (π₁ s) i,⟪π₁ (π₂ s),c⟫⟫
        else ⟪concat (π₁ s) (Code.neg i),⟪π₁ (π₂ s),c⟫⟫
      else s := by
  rw [scanSteps_succ]
  simp [advance,stateList,stateWs,stateCount,rowSent,rowPositive,Program.par,Program.k,Program.acc,
    signBit,signs,witnesses,powTwo,Program.loop,Program.sentencePass,exTagP,exNameP,exMatrixP,innerUniversal,payload,two,four,
    Program.exQ,Program.allQ,Program.neg,Program.tag,Program.constant,
    Code.neg,one_add_one_eq_two,
    show (2:V)+1=3 from by exact_mod_cast (by decide : (2:ℕ)+1=3),
    show (3:V)+1=4 from by exact_mod_cast (by decide : (3:ℕ)+1=4)]

end PropSnd.NumeralRule.WitnessTable
