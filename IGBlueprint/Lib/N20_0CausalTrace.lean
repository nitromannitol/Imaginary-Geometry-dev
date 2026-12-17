import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N20_0Driver

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- Radial geometry up to a fixed horizon reads only the circle-valued prefix
of the driver. -/
theorem radial_geometry_prefix_of_cis {W V : Angle} {T : ℝ≥0}
    (h : ∀ t ≤ T, cis (W t) = cis (V t)) :
    ∀ t ≤ T, radialDomain W t = radialDomain V t ∧ radialMap W t = radialMap V t ∧
      radialInv W t = radialInv V t ∧ radialTip W t = radialTip V t := by
  intro t ht
  have hn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) : cis (-W u.toNNReal) = cis (-V u.toNNReal) := by
    have he (x : ℝ) : cis (-x) = (cis x)⁻¹ := by simp [cis, Complex.exp_neg]
    rw [he, he, h _ ((Real.toNNReal_le_iff_le_coe).2 hu.2 |>.trans ht)]
  have hs : DiskSol W t = DiskSol V t := by
    funext z y
    unfold DiskSol
    congr 2
    apply propext
    exact forall_congr' fun u => imp_congr_right fun hu => by rw [hn u hu]
  have hd : radialDomain W t = radialDomain V t := by unfold radialDomain; rw [hs]
  have hm : radialMap W t = radialMap V t := by funext z; unfold radialMap; rw [hs]
  have hi : radialInv W t = radialInv V t := by funext z; unfold radialInv; rw [hd, hm]
  exact ⟨hd, hm, hi, by simp only [radialTip, hi, h t ht]⟩

theorem diskGenerated_prefix_of_cis {W V : Angle} {T : ℝ≥0}
    (h : ∀ t ≤ T, cis (W t) = cis (V t)) : diskGenerated W T ↔ diskGenerated V T := by
  obtain ⟨hd, hm, hi, -⟩ := radial_geometry_prefix_of_cis h T le_rfl
  have htip : radialTip W '' Icc 0 T = radialTip V '' Icc 0 T :=
    image_congr fun u hu => (radial_geometry_prefix_of_cis h u hu.2).2.2.2
  simp only [diskGenerated, hd, hm, hi, htip]

/-- A measurable tip readout at a time t can use any continuous driver with
the same circle values at all earlier real times. Thus it can be evaluated on
the observed past, without using future Brownian values or a future lift. -/
theorem exteriorTipM_of_prefix {a : PlaneRay} (ha : a.generated) {V : ℝ → ℝ} (hV : Continuous V)
    {t : ℝ} (h : ∀ r ≤ t, cis (V r) = cis (a.U r)) : exteriorTipM V t = a.η t := by
  have hU := (continuous_of_generated ha).1
  have hE := exteriorGenerated_of_generated ha
  obtain ⟨F, η, -, -, -, hlim, -⟩ := exists_exterior_tip_limit hU hE
  have hη : η = a.η := (exteriorTipM_eq hU hE hlim).symm.trans (exteriorTipM_eq_generated ha)
  have hl := (hlim t).tendsto_at (mem_Ici.2 le_rfl)
  rw [hη] at hl
  obtain ⟨N, hN⟩ := exists_nat_ge (-t)
  have he : (fun n : ℕ => finiteExteriorTip a.U (-(n : ℝ)) t) =ᶠ[atTop]
      (fun n => (Real.exp (-(n : ℝ)) : ℂ) *
        (N20_1T.tipM (t + (n : ℝ)).toNNReal (exteriorDriver V (-(n : ℝ))))⁻¹) := by
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    let s : ℝ := -(n : ℝ)
    let T := (t + (n : ℝ)).toNNReal
    have hst : s ≤ t := by dsimp [s]; linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
    have hT : (T : ℝ) = t-s := by
      change (↑((t + (n : ℝ)).toNNReal) : ℝ) = t - s
      rw [Real.coe_toNNReal _ (by dsimp [s] at hst; linarith)]
      dsimp [s]; ring
    have hstT : s + (T : ℝ) = t := by rw [hT]; ring
    have hc (u : ℝ≥0) (hu : u ≤ T) : cis (exteriorDriver V s u) = cis (exteriorDriver a.U s u) := by
      have hn (x : ℝ) : cis (-x) = (cis x)⁻¹ := by simp [cis, Complex.exp_neg]
      simp only [exteriorDriver, hn]
      rw [h _ (by linarith [show (u : ℝ) ≤ T from NNReal.coe_le_coe.2 hu])]
    have hg : diskGenerated (exteriorDriver V s) T := (diskGenerated_prefix_of_cis hc).2 ((hE s).2 T)
    have htt : radialTip (exteriorDriver a.U s) T = radialInv (exteriorDriver a.U s) T (cis (-a.U t)) := by
      simp only [radialTip, exteriorDriver, hstT]
    change finiteExteriorTip a.U s t = (Real.exp s : ℂ) * (N20_1T.tipM T (exteriorDriver V s))⁻¹
    rw [N20_1T.tipM_eq (continuous_exteriorDriver hV s) hg, (radial_geometry_prefix_of_cis hc T le_rfl).2.2.2, htt]
    unfold finiteExteriorTip finiteExterior
    congr 3
    dsimp [T,s]; ring_nf
  exact (hl.congr' he).limUnder_eq

end IGBlueprint.Lib.N20_0
