import TruthLib.RigidityArithmeticUpperTowerModel
import TruthLib.RigidityPortableCompiler

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A canonical bounded trace of an arbitrary, possibly external,
predicate. Its remaining bits vanish by the exponential bound. -/
def Table (T : M → Prop) (b d : M) : Prop :=
  TruthLib.Arithmetic.LocalCoding.Table T b d

theorem table_unique {T : M → Prop} (h : LocallyCoded T) (b : M) :
    ∃! d : M, Table T b d :=
  TruthLib.Arithmetic.LocalCoding.table_unique h b

theorem Table.exact {T : M → Prop} {b d : M} (h : Table T b d) (i : M) :
    i ∈ d ↔ i < b ∧ T i :=
  TruthLib.Arithmetic.LocalCoding.Table.exact h i

theorem CountableCT.canonical_table (A : CountableCT) (b : A.carrier) :
    ∃! d : A.carrier, Table A.T b d ∧
      ∀ i : A.carrier, i ∈ d ↔ i < b ∧ (ℒₒᵣ).IsSentence i ∧ A.T i := by
  obtain ⟨d,hd,hu⟩ := table_unique A.coded b
  refine ⟨d,⟨hd,?_⟩,fun t ht => hu t ht.1⟩
  intro i
  rw [hd.exact i]
  exact and_congr_right fun _ => ⟨fun hi => ⟨A.ct.typed hi,hi⟩,And.right⟩

/-- The code is the same for any two predicates agreeing below the
bound; this step uses no agreement at or above the bound. -/
theorem Table.agrees_iff {T U : M → Prop} {b d : M} (h : Table T b d) :
    Table U b d ↔ ∀ i < b, T i ↔ U i :=
  TruthLib.Arithmetic.LocalCoding.Table.agrees_iff h

end TruthLib.RigidityArithmeticUpper.Tower
