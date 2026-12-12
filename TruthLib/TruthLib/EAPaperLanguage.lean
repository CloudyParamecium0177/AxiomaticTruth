import TruthLib.EATruth.Language
import TruthLib.EAPaperDefinitionFormulas

/-! The fixed formulas for the original two interpretations. The uniform
translation to 0, successor, addition, multiplication and equality is
also usable independently of the F/G compiler. -/
namespace TruthLib.EAPaperLanguage
open EAPaperDefinitionFormulas

noncomputable def paperTruthFromSatisfaction (closed : Bool) : PF 2 1 :=
  lower (truthFromSatisfaction closed)

noncomputable def paperSatisfactionFromTruth : PF 1 2 := lower satisfactionFromTruth

end TruthLib.EAPaperLanguage
