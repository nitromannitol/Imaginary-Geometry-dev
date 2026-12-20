import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N20_0Noise

set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_1Pair QuantumZipper.RS
open InteractingSLE.Sec2.Assembly (PCode enc)

/-- Countable dyadic encoding and total continuous decoding of a
continuous Brownian sample. -/
def codeCPath (w : CPath) : PCode := enc w.1

def decodeCPath (c : PCode) : CPath := ⟨decodeAngle c,continuous_decodeAngle c⟩

theorem measurable_codeCPath : Measurable codeCPath :=
  IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_subtype_coe

theorem measurable_decodeCPath : Measurable decodeCPath :=
  measurable_decodeAngle.subtype_mk

theorem decodeCPath_codeCPath (w : CPath) : decodeCPath (codeCPath w)=w :=
  Subtype.ext (decodeAngle_enc w.2)

end IGBlueprint.Lib.N22_1
