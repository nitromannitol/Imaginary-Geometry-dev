import IGBlueprint.Lib.N50_2FinChd
import IGBlueprint.Lib.N36_2FinMrp
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 50.2: the tip of the path to the target is the tip of the inverted ray

`tip_match`: if the chain after the level `s` is the radial path to `y` in the disk `l`, then the image of the tip of the path at the time `t` is
`u + 1/η(s+t)`, for the inverted ray `η`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Match toHalf_mem)
open IGBlueprint.Lib.N20_1T (rho rho_nonneg rho_lt_one tendsto_rho tendsto_radialInv_tip)

theorem radialInv_time0 {W : Angle} (hg : diskGenerated W 0) {z : ℂ} (hz : z ∈ D) : radialInv W 0 z = z := by
  have hD := hg.2.2.1.mapsTo hz
  obtain ⟨f, hf⟩ := hD
  have he : radialMap W 0 (radialInv W 0 z) = radialInv W 0 z :=
    (Classical.epsilon_spec (show ∃ f, DiskSol W 0 (radialInv W 0 z) f from ⟨f, hf⟩)).1
  exact he.symm.trans (hg.2.2.2.1.1 hz)

/-- **The tip.** -/
theorem tip_match {K s : ℝ} {e : Inward} {x : PlaneRay} {z u y : ℂ} {l : Lens} {g : HField} (hch : e.chain) (hp : e.projects x) (hx : x.generated)
    (M : Match K e s z u y l g) (hW : Continuous (radialTarget K .bare y g).W) (hg : ∀ t, diskGenerated (radialTarget K .bare y g).W t)
    (hl : ContinuousOn (l.chartAt z) (closure half)) (hy : y ∈ H) (t : ℝ≥0) :
    l.chartAt z (diskToHalf y (pt (radialTip (radialTarget K .bare y g).W t))) = translate u (invert (pt (x.η (s + t)))) := by
  obtain ⟨κ, h1, h2⟩ := M
  set W := (radialTarget K .bare y g).W with hWd
  set W₀ : Angle := fun r => e.w (s + r) with hW₀
  have e2 : W = fun r => κ + W₀ r := funext fun r => by rw [(h1 r).1, add_comm]
  have hW₀c : Continuous W₀ := by
    have : W₀ = fun r => W r - κ := funext fun r => by rw [e2]; ring
    rw [this]; exact hW.sub continuous_const
  have hcD : closure D = closedBall (0:ℂ) 1 := closure_ball _ one_ne_zero
  set ζ : ℕ → ℂ := fun m => ((rho m : ℝ) : ℂ) * cis (W₀ t) with hζ
  have hnc : ∀ a : ℝ, ‖cis a‖ = 1 := N34_5FinDsk.norm_cis
  have hζD : ∀ m, ζ m ∈ D := fun m => by
    refine mem_ball_zero_iff.2 ?_
    rw [norm_mul, hnc, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rho_nonneg m)]; exact rho_lt_one m
  have hζ1 : ∀ m, ((rho m : ℝ) : ℂ) * cis (W t) = cis κ * ζ m := fun m => by
    have : cis (W t) = cis κ * cis (W₀ t) := by rw [e2, cis_mul_cis]
    rw [this, hζ]; ring
  -- the inverse chain
  have hR : ∀ m, radialInv W t (((rho m : ℝ) : ℂ) * cis (W t)) = cis κ * radialInv W₀ t (ζ m) := fun m => by
    rw [hζ1, e2]; exact N20_1.radialInv_rotate hW₀c (hζD m) κ
  have hin : ∀ m, radialInv W t (((rho m : ℝ) : ℂ) * cis (W t)) ∈ D := fun m => by
    have h3 : ((rho m : ℝ) : ℂ) * cis (W t) ∈ D := by
      rw [hζ1]; refine mem_ball_zero_iff.2 ?_; rw [norm_mul, hnc, one_mul]; exact mem_ball_zero_iff.1 (hζD m)
    exact N20_2.mem_D_of_mem ((hg t).2.2.1.mapsTo h3)
  have hcc : cis κ * cis (-κ) = 1 := by rw [cis_mul_cis, add_neg_cancel]; simp [cis]
  have hstep : ∀ m, localCoord (e.f s) (radialInv W₀ t (ζ m)) = localCoord (e.f (s + t)) (ζ m) := fun m => by
    rcases eq_or_ne t 0 with rfl | ht
    · have h3 : cis κ * ζ m ∈ D := by
        refine mem_ball_zero_iff.2 ?_; rw [norm_mul, hnc, one_mul]; exact mem_ball_zero_iff.1 (hζD m)
      have h4 : cis κ * radialInv W₀ 0 (ζ m) = cis κ * ζ m := (hR m).symm.trans (by rw [hζ1]; exact radialInv_time0 (hg 0) h3)
      have h5 : cis κ ≠ 0 := fun h => by have := hnc κ; rw [h] at this; simp at this
      rw [mul_left_cancel₀ h5 h4]; simp
    · have h3 : s < s + t := lt_add_of_pos_right _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
      rw [hch.2.2.2.2 s (s + t) h3 (ζ m) (hζD m)]
      congr 2
      · show W₀ = fun r : ℝ≥0 => e.w (s + r) + ((0:ℤ):ℝ) * fullTurn
        funext r; push_cast; ring
      · rw [add_sub_cancel_left, Real.toNNReal_coe]
  have hf : ∀ m, pt (localCoord (e.f (s + t)) (ζ m)) = invert (x.inv (s + t) (pt (ζ m))) := fun m => by
    rw [hp.1.2.2 (s + t) (ζ m) (hζD m)]
    refine N11_1FinGeo.pt_value fun h3 => ?_
    have h4 := (hch.2.2.2.1 (s + t)).1.2.2.1.mapsTo (show pt (ζ m) ∈ disc from ⟨_, hζD m, rfl⟩)
    have h3 : e.f (s + t) (pt (ζ m)) = pole := h3
    rw [h3] at h4
    obtain ⟨w, -, h5⟩ := h4
    exact OnePoint.coe_ne_infty _ h5
  have key : ∀ m, l.chartAt z (diskToHalf y (pt (radialInv W t (((rho m : ℝ) : ℂ) * cis (W t))))) =
      translate u (invert (x.inv (s + t) (pt (ζ m)))) := fun m => by
    rw [h2 _ (hin m), hR m, show cis κ * radialInv W₀ t (ζ m) * cis (-κ) = radialInv W₀ t (ζ m) by linear_combination radialInv W₀ t (ζ m) * hcc,
      hstep m, ← hf m]
    show _ = pt (_ + u)
    rw [add_comm]
  -- the limits
  have hdh := N59_2Fin.continuous_diskToHalf y hy
  have hmD : ∀ v ∈ D, diskToHalf y (pt v) ∈ half := fun v hv => by
    obtain ⟨h3, h4⟩ := toHalf_mem hy hv
    rw [h3]; exact ⟨_, h4, rfl⟩
  have hdc : Continuous fun v : ℂ => diskToHalf y (pt v) := hdh.comp OnePoint.continuous_coe
  have hT := tendsto_radialInv_tip (hg t)
  have hTc : diskToHalf y (pt (radialTip W t)) ∈ closure half :=
    mem_closure_of_tendsto ((hdc.tendsto _).comp hT) (Eventually.of_forall fun m => hmD _ (hin m))
  have L1 : Tendsto (fun m => l.chartAt z (diskToHalf y (pt (radialInv W t (((rho m : ℝ) : ℂ) * cis (W t)))))) atTop
      (𝓝 (l.chartAt z (diskToHalf y (pt (radialTip W t))))) :=
    (hl _ hTc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hdc.tendsto _).comp hT, Eventually.of_forall fun m => subset_closure (hmD _ (hin m))⟩)
  have ha := ((hx (s + t)).2.2.2 (s + t) le_rfl).2.1
  have hcw : cis (x.w (s + t)) = cis (W₀ t) := by
    obtain ⟨-, ⟨i, hi⟩, -⟩ := hp.1
    rw [N29_6Fin.cis_w, (hi (s + t)).1]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-i, ?_⟩
    simp only [hW₀]; unfold fullTurn; push_cast; ring
  have hζl : Tendsto (fun m => pt (ζ m)) atTop (𝓝[closure disc] (pt (cis (W₀ t)))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp ?_, Eventually.of_forall fun m => subset_closure ⟨_, hζD m, rfl⟩⟩
    have h3 := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_rho).mul_const (cis (W₀ t))
    simpa using h3
  have hmem : pt (cis (W₀ t)) ∈ closure disc := mem_closure_of_tendsto (tendsto_nhds_of_tendsto_nhdsWithin hζl) (Eventually.of_forall fun m => ⟨_, hζD m, rfl⟩)
  have L2 : Tendsto (fun m => translate u (invert (x.inv (s + t) (pt (ζ m))))) atTop (𝓝 (translate u (invert (pt (x.η (s + t)))))) := by
    have h3 : Tendsto (fun m => x.inv (s + t) (pt (ζ m))) atTop (𝓝 (pt (x.η (s + t)))) := by
      rw [← ha.2, show cpt (x.w (s + t)) = pt (cis (W₀ t)) from congrArg pt hcw]
      exact (ha.1.1.2 _ hmem).tendsto.comp hζl
    exact (((N30_2Trace.continuous_translate u).comp SphereTopology.continuous_invert).tendsto _).comp h3
  exact tendsto_nhds_unique (L1.congr key) L2

end IGBlueprint.Lib.N50_2Fin
