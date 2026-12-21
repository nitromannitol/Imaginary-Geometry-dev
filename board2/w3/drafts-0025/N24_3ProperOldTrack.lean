import IGBlueprint.Lib.N29_1OldImage
import IGBlueprint.Lib.N22_1LiftTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The genuine old-point trajectory in the plane word is a non-pole radial
trajectory in the moving inward word, with only a constant whole-turn change
of absolute angle. -/
theorem proper_old_point_angle {e : PlaneRay} {s t x y : ℝ} (he : e.geometricTo t) (hst : s < t)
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
  have hUc := he.2.1
  have hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T : ℝ)) :=
    (continuousOn_const.sub (hUc.comp (continuous_const.add continuous_id).continuousOn
      (fun u hu => (hmaps hu).2))).congr (fun u hu => hWeq u hu.1)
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
  have hc : c = (e.index s:ℝ)*fullTurn := N22_1.index_spec e s
  have hcs (a : ℝ) : cis (a+c) = cis a := by
    rw [N21_2.cis_add,hc]
    unfold fullTurn
    rw [mul_comm (e.index s:ℝ),N21_2.cis_int,mul_one]
  have hgs' : g s = x-e.U s := by linarith
  have hgt' : g t = y-e.U t := by linarith
  have hθ0 : θ 0 = x-e.U s+c := by dsimp [θ]; rw [add_zero,hgs']
  have hθT : θ T = y-e.U t+c := by dsimp [θ]; rw [hst',hgt']
  refine ⟨θ,⟨T.coe_nonneg,hW,hθ,hθn⟩,?_,?_,?_⟩
  · rw [hθ0,hcs]
  · rw [hθT,hcs]
  · rw [hθ0,hθT]; ring

/-- The actual intact old bank admits surviving interior points on a
neighborhood of its initial access, with the exact terminal landing. -/
theorem proper_old_point_forward_limit {e : PlaneRay} {s t x y : ℝ}
    (he : e.geometricTo t) (hst : s<t) (hold : e.oldPoint s t x y) :
    let T := (t-s).toNNReal
    let W := (e.inward s).W
    radialDomain W T∈𝓝[D] (cis (x-e.U s)) ∧
    Tendsto (radialMap W T) (𝓝[D] (cis (x-e.U s))) (𝓝 (cis (y-e.U t))) := by
  intro T W
  obtain ⟨θ,hC,h0,h1,-⟩ := proper_old_point_angle he hst hold
  have hh := N29_1.forward_old_arc hC
  rwa [h0,h1] at hh

end IGBlueprint.Lib.N24_3
