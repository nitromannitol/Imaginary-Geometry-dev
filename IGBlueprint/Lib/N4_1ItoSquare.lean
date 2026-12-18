import IGBlueprint.Lib.N4_1ItoSquareStep
import IGBlueprint.Lib.N4_1ItoSquareCell

/-! Sum the two variation controls for the bracket calculation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

def squareCost (K F e : ℝ) := 2*K*e + (F*F*e^2+F*(1+K)*e) + e

theorem square_trades {Ω : Type*} {M Q D H G I : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {A : ℝ≥0 → ℝ} {α : ℝ → ℝ} {C B K : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hm : ∀ t, |M t ω| ≤ K) (hg : ∀ t, |G t ω| ≤ K)
    (hd : ∀ t, |D t ω| ≤ K) (hh : ∀ t, |H t ω| ≤ K)
    (hmc : UniformContinuous (M · ω)) (hgc : UniformContinuous (G · ω))
    (hdc : UniformContinuous (fun t => D t ω ^ 2))
    (hQ : ∀ t, Q t ω = M t ω ^ 2 - A t)
    (hI : SquareClock (D · ω) A (I · ω) K α)
    (ht : ControlledTrades M Q (fun t x => D t x - 2*H t x*M t x) H G C B ω) :
    let F := 2*K*C+K+B
    ControlledTrades M Q (squareLinear M G (fun t x => D t x - 2*H t x*M t x) D)
      (squareSecond G H D) (fun t x => G t x ^ 2 - I t x) (2*K*C+F*(2*K+2*K*F))
      (squareCost K F (B+2*K+2*K^2)) ω := by
  intro F
  let E := B+2*K+2*K^2
  have hE : B ≤ E := by unfold E;nlinarith
  have he : 0 ≤ E := hb.trans hE
  have hf : 0 ≤ F := by unfold F;positivity
  let P := fun t x => D t x - 2*H t x*M t x
  obtain ⟨L,hL,hb',hsmall⟩ := ht
  have hstep (u v : ℝ≥0) (huv : u ≤ v) (e : ℝ) (he' : 0 ≤ e)
      (hs : |tradeError M Q P H G ω u v| ≤ C*|M v ω-M u ω|^3 + e*(L v-L u))
      (h : SquareCell (M · ω) (G · ω) (D · ω) A (I · ω) e u v) :
      |tradeError M Q (squareLinear M G P D) (squareSecond G H D)
        (fun t x => G t x ^ 2 - I t x) ω u v| ≤
        (2*K*C+F*(2*K+2*K*F))*|M v ω-M u ω|^3 + squareCost K F e*((L+A) v-(L+A) u) := by
    rw [show (L+A) v-(L+A) u = (L v-L u)+(A v-A u) by simp only [Pi.add_apply];ring]
    have hq : Q v ω-Q u ω = M v ω^2-M u ω^2-(A v-A u) := by rw [hQ,hQ];ring
    have hmv : |M v ω-M u ω| ≤ 2*K :=
      (abs_sub _ _).trans ((add_le_add (hm v) (hm u)).trans_eq (two_mul K).symm)
    exact square_trade_step hk hc hb (hL u v huv).1 (hI.mono huv) hq
      (hh u) hmv (hd u) (hg u) (hb' u v huv) (show F = _ from rfl) he' h.1 h.2.1 hs h.2.2
  have hl (u v) (huv : u ≤ v) :
      0 ≤ (L+A) v-(L+A) u ∧ (L+A) v-(L+A) u ≤ squareCost K F E := by
    have he' : E ≤ squareCost K F E := le_add_of_nonneg_left (by positivity)
    have h := hL u v huv
    simp only [Pi.add_apply]
    constructor
    · linarith [hI.mono huv]
    · apply le_trans _ he'
      unfold E
      nlinarith [hI.bound u v huv]
  refine ⟨L+A,hl,?_,?_⟩
  · intro u v huv
    exact hstep u v huv E he ((hb' u v huv).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hE (hL u v huv).1)))
      (hI.coarse hk hm hg hd hb huv)
  · intro ε hε
    have htend : Tendsto (squareCost K F) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (squareCost K F) := by unfold squareCost;fun_prop
      simpa [squareCost] using (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
    obtain ⟨e,he',heε⟩ := (hp.and (htend.eventually (gt_mem_nhds hε))).exists
    obtain ⟨a,ha,ha'⟩ := hsmall e he'
    obtain ⟨b,hb,hb''⟩ := hI.fine hmc hgc hdc he'
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro u v huv h
    obtain ⟨h1,h2⟩ := le_min_iff.1 h
    exact (hstep u v huv e he'.le (ha' _ _ huv h1) (hb'' _ _ huv h2)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right heε.le (hl _ _ huv).1))

end IGBlueprint.Lib.N4_1
