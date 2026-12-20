import IGBlueprint.Lib.N29_1BoundaryTrack
import IGBlueprint.Lib.N29_1DyadicTip
import IGBlueprint.Marks
import IGBlueprint.Lib.N20_2ColB
import IGBlueprint.Lib.N24_5H

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib

/-- The genuine old-point trajectory in the plane word is a non-pole radial
trajectory in the moving inward word, with only a constant whole-turn change
of absolute angle. -/
theorem old_point_angle {e : PlaneRay} (he : e.generated) {s t x y : ℝ} (hst : s < t)
    (hold : e.oldPoint s t x y) :
    let T := (t-s).toNNReal
    let W := (e.inward s).W
    ∃ θ : ℝ → ℝ, N20_2.ColHyp W θ T ∧
      cis (θ 0) = cis (x-e.U s) ∧ cis (θ T) = cis (y-e.U t) ∧
      θ 0-θ T = (x-e.U s)-(y-e.U t) := by
  intro T W
  obtain ⟨g,hgs,hgt,hg⟩ := hold
  let c := e.U s - fracTurn (e.U s)
  let θ := fun u : ℝ => g (s+u)+c
  have hT : (T : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hst' : s+(T : ℝ) = t := by rw [hT]; ring
  have hmaps : MapsTo (fun u : ℝ => s+u) (Icc 0 (T : ℝ)) (Icc s t) :=
    fun u hu => ⟨by linarith [hu.1],by linarith [hu.2,hT]⟩
  have hWeq (u : ℝ) (hu : 0 ≤ u) : W u.toNNReal = c-e.U (s+u) := by
    change -fracTurn (e.U s)-(e.U (s+(u.toNNReal : ℝ))-e.U s) = _
    rw [Real.coe_toNNReal _ hu]
    dsimp [c]
    ring
  have hUc := N24_5.continuous_U_of_generated he
  have hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T : ℝ)) :=
    (continuous_const.sub (hUc.comp (continuous_const.add continuous_id))).continuousOn.congr
      (fun u hu => hWeq u hu.1)
  have hθ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : HasDerivWithinAt θ
      (-Real.cot ((W u.toNNReal-θ u)/2)) (Icc 0 T) u := by
    have hd := ((hg _ (hmaps hu)).2.scomp u ((hasDerivAt_id u).const_add s).hasDerivWithinAt hmaps).add_const c
    rw [hWeq u hu.1]
    have harg : (c-e.U (s+u)-θ u)/2 = -((g (s+u)+e.U (s+u))/2) := by dsimp [θ]; ring
    rw [harg,Real.cot_eq_cos_div_sin,Real.cos_neg,Real.sin_neg,div_neg,neg_neg]
    simpa [θ,Real.cot_eq_cos_div_sin] using hd
  have hθn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : 0 < Real.sin ((θ u-W u.toNNReal)/2) := by
    rw [hWeq u hu.1]
    have harg : (θ u-(c-e.U (s+u)))/2 = (g (s+u)+e.U (s+u))/2 := by dsimp [θ]; ring
    rw [harg]
    have hh := (hg _ (hmaps hu)).1
    unfold fullTurn at hh
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.1]) (by linarith [hh.2])
  obtain ⟨k,hk,-⟩ := tipLog_viewedAt he s
  have hc : c = (-k : ℤ)*fullTurn := by dsimp [c]; rw [hk]; push_cast; ring
  have hcs (a : ℝ) : cis (a+c) = cis a := by
    rw [N21_2.cis_add,hc]
    unfold fullTurn
    rw [mul_comm ((-k : ℤ) : ℝ),N21_2.cis_int,mul_one]
  have hgs' : g s = x-e.U s := by linarith
  have hgt' : g t = y-e.U t := by linarith
  have hθ0 : θ 0 = x-e.U s+c := by dsimp [θ]; rw [add_zero,hgs']
  have hθT : θ T = y-e.U t+c := by dsimp [θ]; rw [hst',hgt']
  refine ⟨θ,⟨T.coe_nonneg,hW,hθ,hθn⟩,?_,?_,?_⟩
  · rw [hθ0,hcs]
  · rw [hθT,hcs]
  · rw [hθ0,hθT]; ring

/-- The normalized inverse logarithm and Jacobian angle at every intact old
bank point converge with their exact real branch. -/
theorem old_point_log_limits {e : PlaneRay} (he : e.generated) {s t x y : ℝ} (hst : s < t)
    (hold : e.oldPoint s t x y) :
    let T := (t-s).toNNReal
    let W := (e.inward s).W
    let v := cis (y-e.U t)
    let δ := (x-e.U s)-(y-e.U t)
    Tendsto (logRatio D (radialInv W T) (-(T : ℝ))) (𝓝[D] v)
      (𝓝 ((δ : ℂ)*Complex.I)) ∧
    Tendsto (fun z => (jacobianIntegral W T z).im) (𝓝[D] v) (𝓝 δ) ∧
    Tendsto (radialInv W T) (𝓝[D] v) (𝓝 (cis (x-e.U s))) := by
  intro T W v δ
  obtain ⟨θ,hC,h0,h1,hΔ⟩ := old_point_angle he hst hold
  have hh := boundary_log_limits hC.hW hC.hv (fun u hu => (hC.hs u hu).ne')
  rw [h0,h1,hΔ] at hh
  exact hh

end IGBlueprint.Lib.N29_1
