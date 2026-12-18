import IGBlueprint.Lib.N4_1ItoGrid
import IGBlueprint.Lib.N4_1ItoQuadraticError

/-! The predictable coefficients for the compensated square are
computed in the same pair of driving martingales. -/
set_option autoImplicit false
noncomputable section
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {M Q G D H I : ℝ≥0 → Ω → ℝ}

def squareLinear (M G P D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  2*G t ω * P t ω - 2*M t ω * D t ω ^ 2

def squareSecond (G H D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  2*G t ω * H t ω + D t ω ^ 2

theorem square_trade_step {u v : ℝ≥0} {ω : Ω} {K B C e l a F : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hb : 0 ≤ B) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hQ : Q v ω-Q u ω = (M v ω)^2-(M u ω)^2-a)
    (hh : |H u ω| ≤ K) (hm : |M v ω-M u ω| ≤ 2*K)
    (hd : |D u ω| ≤ K) (hx : |G u ω| ≤ K)
    (hr : |tradeError M Q (fun t x => D t x - 2*H t x*M t x) H G ω u v| ≤
      C*|M v ω-M u ω|^3 + B*l)
    (hf : F = 2*K*C+K+B)
    (he : 0 ≤ e) (hg : |G v ω-G u ω| ≤ e) (hem : |M v ω-M u ω| ≤ e)
    (hs : |tradeError M Q (fun t x => D t x - 2*H t x*M t x) H G ω u v| ≤
      C*|M v ω-M u ω|^3 + e*l)
    (hj : |D u ω ^ 2*a - (I v ω - I u ω)| ≤ e*a) :
    |tradeError M Q (squareLinear M G (fun t x => D t x - 2*H t x*M t x) D)
      (squareSecond G H D) (fun t x => G t x ^ 2 - I t x) ω u v| ≤
      (2*K*C+F*(2*K+2*K*F))*|M v ω-M u ω|^3 +
      (2*K*e + (F*F*e^2+F*(1+K)*e) + e)*(l+a) := by
  have h : tradeError M Q (fun t x => D t x - 2*H t x*M t x) H G ω u v =
      G v ω-G u ω - (D u ω*(M v ω-M u ω) + H u ω*((M v ω-M u ω)^2-a)) := by
    unfold tradeError
    rw [hQ]
    ring
  rw [h] at hr hs
  refine le_trans (le_of_eq ?_)
    (compensated_square_error hk hc hb hl ha hh hm hd hx hr hf he hg hem hs hj)
  unfold tradeError squareLinear squareSecond
  rw [hQ]
  congr 1
  ring

end IGBlueprint.Lib.N4_1
