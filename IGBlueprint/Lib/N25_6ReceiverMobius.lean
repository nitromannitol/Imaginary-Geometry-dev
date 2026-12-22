import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N17_2Raw

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Real Möbius change of receiving coordinate, built directly
from the existing sphere exchange and translation. This early
local definition avoids importing the later field comparison. -/
def ψ (y : ℝ) : SphereMap := exchange ∘ translate (y : ℂ) ∘ exchange

theorem continuous_ψ (y : ℝ) : Continuous (ψ y) :=
  N17_2Rev.continuous_exchange.comp ((N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange)

theorem translate_cancel (a : ℂ) (p : Sph) : translate (-a) (translate a p)=p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt (z+a+-a)=pt z
    rw [add_neg_cancel_right]

theorem ψ_cancel (y : ℝ) (p : Sph) : ψ (-y) (ψ y p)=p := by
  change exchange (translate ((-y : ℝ) : ℂ)
    (exchange (exchange (translate (y : ℂ) (exchange p)))))=p
  rw [N3_2.exchange_exchange,Complex.ofReal_neg,translate_cancel,N3_2.exchange_exchange]

theorem injective_ψ (y : ℝ) : Function.Injective (ψ y) :=
  (show Function.LeftInverse (ψ (-y)) (ψ y) from ψ_cancel y).injective

theorem ψ_zero (y : ℝ) : ψ y (pt 0)=pt 0 := by
  change exchange (translate (y : ℂ) (exchange (pt 0)))=pt 0
  rw [N17_2Ends.exchange_pt_zero]
  exact N17_2Ends.exchange_pole

theorem ψ_half (y : ℝ) : MapsTo (ψ y) half half :=
  N17_2Raw.mapsTo_exchange_half.comp ((N5_2L.translate_half (a:=(y:ℂ)) (by simp)).comp
    N17_2Raw.mapsTo_exchange_half)

theorem ψ_closure (y : ℝ) : MapsTo (ψ y) (closure half) (closure half) :=
  (ψ_half y).closure (continuous_ψ y)

def denom (y : ℝ) (z : ℂ) : ℂ := 1+(y:ℂ)*z

theorem ψ_neg_pt {y : ℝ} {z : ℂ} (hz : denom y z≠0) :
    ψ (-y) (pt z)=pt (z/denom y z) := by
  by_cases h0 : z=0
  · subst z
    rw [ψ_zero,zero_div]
  change exchange (translate ((-y:ℝ):ℂ) (exchange (pt z)))=pt (z/denom y z)
  rw [N6_3.exchange_pt h0]
  change exchange (pt (-z⁻¹+((-y:ℝ):ℂ)))=pt (z/denom y z)
  have hE : -z⁻¹+((-y:ℝ):ℂ) = -denom y z / z := by
    simp only [Complex.ofReal_neg,denom]
    field_simp
    ring
  rw [hE,N6_3.exchange_pt (div_ne_zero (neg_ne_zero.mpr hz) h0)]
  congr 1
  field_simp

end IGBlueprint.Lib.N25_6
