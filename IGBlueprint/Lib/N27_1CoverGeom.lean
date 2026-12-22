import IGBlueprint.Lib.N27_1CapChainBare
import IGBlueprint.Lib.N27_1FrozenRead
import IGBlueprint.Lib.N20_0View

/-! Node 27.1 (board draft, igc-c2): **the geometry behind cover-event membership.**

The cover event asks that a template's chart tests pass at the stop datum. Three facts make this
automatic for templates high enough above the cap:

* `norm_f_sub_le`: an opening sends `w` in the closed upper half-plane to within `2‖w‖ / Im z` of
  the tip direction `cis a.w`. A cap of radius `r` is therefore sent near `cis a.w` once `Im z` is
  large;
* `inv_tip_of_reg`, `exists_delta_tip`: at regular stop data, the exterior inverse sends
  `cis (lifted w)` to the tip, and it is continuous there on the closed disc. So points of the
  closed disc near the tip direction are sent into any open neighbourhood of the tip;
* `mem_test_of_near`: together, a chart test passes as soon as `2 r / Im z` is below the tip
  continuity modulus;
* `le_abs_loc`: the mark location of the lifted word grows at least like `Im z · sin (g / 2)`
  off the pivot. So the far-set and the location conditions of the word set hold for high
  templates. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CoverGeom

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := by
  simp only [cis]
  exact Complex.norm_exp_ofReal_mul_I u

theorem cis_neg (u : ℝ) : cis (-u) = (cis u)⁻¹ := by
  simp only [cis]
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- **The opening sends the closed upper half-plane near `0` to near the tip direction.** -/
theorem norm_f_sub_le (o : Opening) (hz : 0 < o.z.im) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖o.f w - cis o.a.w‖ ≤ 2 * ‖w‖ / o.z.im := by
  have h1 : o.z ≠ 0 := OpeningLift.z_ne_zero o hz
  have hd0 : w - star o.z ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this
    linarith
  have hws : w ≠ star o.z := sub_ne_zero.1 hd0
  have key : o.f w - cis o.a.w =
      cis o.a.w * (w * (star o.z - o.z)) / (o.z * (w - star o.z)) := by
    simp only [Opening.f, Opening.poleImage]
    field_simp
    ring
  have hn : ‖star o.z - o.z‖ ≤ 2 * ‖o.z‖ := by
    calc ‖star o.z - o.z‖ ≤ ‖star o.z‖ + ‖o.z‖ := norm_sub_le _ _
      _ = 2 * ‖o.z‖ := by rw [Complex.star_def, Complex.norm_conj]; ring
  have hd : o.z.im ≤ ‖w - star o.z‖ := by
    have h2 := Complex.abs_im_le_norm (w - star o.z)
    have him : (w - star o.z).im = w.im + o.z.im := by
      rw [Complex.sub_im, Complex.star_def, Complex.conj_im]
      ring
    rw [him] at h2
    linarith [le_abs_self (w.im + o.z.im)]
  have hzn : 0 < ‖o.z‖ := norm_pos_iff.2 h1
  have hdn : 0 < ‖w - star o.z‖ := norm_pos_iff.2 hd0
  rw [key]
  simp only [norm_div, norm_mul, norm_cis, one_mul]
  rw [div_le_div_iff₀ (mul_pos hzn hdn) hz]
  calc ‖w‖ * ‖star o.z - o.z‖ * o.z.im ≤ ‖w‖ * (2 * ‖o.z‖) * o.z.im :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (norm_nonneg w)) hz.le
    _ = (2 * ‖w‖ * ‖o.z‖) * o.z.im := by ring
    _ ≤ (2 * ‖w‖ * ‖o.z‖) * ‖w - star o.z‖ :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 2 * ‖w‖ * (‖o.z‖ * ‖w - star o.z‖) := by ring

/-- The exterior inverse sends the lifted tip direction to the tip. -/
theorem inv_lifted_tip {e : PlaneRay} (hg : e.generated) (s ρ : ℝ) :
    e.inv s (pt (cis (e.lifted ρ s).w)) = pt (e.η s) := by
  have h := (N24_5Ray.atTip_of_generated hg s).2
  show e.inv s (pt (cis (-e.U s))) = pt (e.η s)
  rw [cis_neg, ← N20_0.cis_fracTurn_view (e.U s), ← cis_neg]
  exact h

/-- The tip identity at regular stop data. -/
theorem inv_tip_of_reg {x : ℝ × PlaneRay} (hreg : RadCap.Reg x) (ρ : ℝ) :
    x.2.inv x.1 (pt (cis (x.2.lifted ρ x.1).w)) = pt (x.2.η x.1) := by
  obtain ⟨e, hg, -, hx2⟩ := hreg
  rw [hx2]
  show (e.absolute x.1).inv x.1 (pt (cis (-(e.absolute x.1).U x.1))) =
    pt ((e.absolute x.1).η x.1)
  rw [StopAgree.inv_absolute le_rfl, StopAgree.absolute_U_of_le le_rfl,
    StopAgree.absolute_eta_of_le le_rfl]
  exact inv_lifted_tip hg x.1 ρ

/-- The exterior inverse at regular stop data is continuous on the closed disc. -/
theorem continuousOn_inv_of_reg {x : ℝ × PlaneRay} (hreg : RadCap.Reg x) :
    ContinuousOn (x.2.inv x.1) (closure disc) := by
  obtain ⟨e, hg, -, hx2⟩ := hreg
  have hat := FrozenRead.atTip_absolute hg (T := x.1) (s := x.1) le_rfl
  rw [← hx2] at hat
  exact hat.1.2

/-- **Tip continuity.** Points of the closed disc near the lifted tip direction are sent into any
open neighbourhood of the tip. -/
theorem exists_delta_tip {x : ℝ × PlaneRay} (hreg : RadCap.Reg x) (ρ : ℝ) {O : Set ℂ}
    (hO : IsOpen O) (hη : x.2.η x.1 ∈ O) :
    ∃ δ > 0, ∀ v : ℂ, ‖v‖ ≤ 1 → ‖v - cis (x.2.lifted ρ x.1).w‖ < δ →
      x.2.inv x.1 (pt v) ∈ pt '' O := by
  have hmem : pt (cis (x.2.lifted ρ x.1).w) ∈ closure disc :=
    CapSelect.pt_mem_closure_disc (norm_cis _).le
  have hopen : IsOpen (pt '' O : Set Sph) := OnePoint.isOpenMap_coe O hO
  have h1 : Tendsto (x.2.inv x.1) (𝓝[closure disc] (pt (cis (x.2.lifted ρ x.1).w)))
      (𝓝 (pt (x.2.η x.1))) := by
    have h := continuousOn_inv_of_reg hreg _ hmem
    rw [ContinuousWithinAt, inv_tip_of_reg hreg ρ] at h
    exact h
  obtain ⟨u, hu, hcu, hsub⟩ := mem_nhdsWithin.1 (h1 (hopen.mem_nhds ⟨_, hη, rfl⟩))
  have hu' : IsOpen ((pt : ℂ → Sph) ⁻¹' u) := hu.preimage OnePoint.continuous_coe
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu' (cis (x.2.lifted ρ x.1).w) hcu
  refine ⟨δ, hδ, fun v hv hvc => ?_⟩
  have hvb : v ∈ ball (cis (x.2.lifted ρ x.1).w) δ := by
    rw [mem_ball, dist_eq_norm]
    exact hvc
  exact hsub ⟨hball hvb, CapSelect.pt_mem_closure_disc hv⟩

/-- **A chart test passes for a template high enough above the cap.** -/
theorem mem_test_of_near {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) {ρ : ℝ}
    {T0 : CapOpening.Template} (hz : 0 < T0.z.im) {K C O : Set ℂ} {r δ : ℝ}
    (hK : ∀ d ∈ K, 0 ≤ d.im ∧ ‖d‖ ≤ r) (hOC : O ⊆ C) {x : ℝ × PlaneRay}
    (hreg : RadCap.Reg x) (hx : x.2 ∈ N20_0.planeCont)
    (hδ : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖v - cis (x.2.lifted ρ x.1).w‖ < δ →
      x.2.inv x.1 (pt v) ∈ pt '' O)
    (hsmall : 2 * r / T0.z.im < δ) : x ∈ CapSelect.test Gc ρ T0 K C := by
  have hchart : ∀ w ∈ closure D, Gc (N22_1.prefixRead x, w) = x.2.inv x.1 (pt w) := by
    obtain ⟨e, hg, hc, hx2⟩ := hreg
    have h := FrozenRead.chart_absolute hGc hg hc (T := x.1) (s := x.1) le_rfl
    rw [← hx2] at h
    exact h
  refine mem_iInter₂.2 fun d hd => ?_
  have hoz : 0 < (CapOpening.opening ρ T0 x).z.im := hz
  have hf1 : ‖(CapOpening.opening ρ T0 x).f d‖ ≤ 1 :=
    OpeningLift.norm_f_le_one _ hoz (hK d hd).1
  have hfa : (CapOpening.opening ρ T0 x).a = x.2.lifted ρ x.1 := CapOpening.opening_a hx
  have hnear : ‖(CapOpening.opening ρ T0 x).f d - cis (x.2.lifted ρ x.1).w‖ < δ := by
    rw [← hfa]
    calc ‖(CapOpening.opening ρ T0 x).f d - cis (CapOpening.opening ρ T0 x).a.w‖
        ≤ 2 * ‖d‖ / (CapOpening.opening ρ T0 x).z.im := norm_f_sub_le _ hoz (hK d hd).1
      _ ≤ 2 * r / (CapOpening.opening ρ T0 x).z.im :=
          div_le_div_of_nonneg_right (by linarith [(hK d hd).2]) hoz.le
      _ < δ := hsmall
  show Gc (N22_1.prefixRead x, (CapOpening.opening ρ T0 x).f d) ∈ pt '' C
  rw [hchart _ (CapSelect.mem_closure_D hf1)]
  obtain ⟨u, hu, hu'⟩ := hδ _ hf1 hnear
  exact ⟨u, hOC hu, hu'⟩

/-- **The mark location grows with the template height** off the pivot. -/
theorem le_abs_loc {z : ℂ} (hz : 0 < z.im) {g : ℝ} (hg0 : 0 < g) (hg1 : g < 2 * π)
    (hs : Real.sin (Complex.arg z + g / 2) ≠ 0) :
    z.im * Real.sin (g / 2) ≤ |CoverWords.loc z g| := by
  have hsin : 0 < Real.sin (g / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.im_le_norm z)
  have habs : 0 < |Real.sin (Complex.arg z + g / 2)| := abs_pos.2 hs
  rw [CoverWords.loc, abs_div, abs_of_pos (mul_pos hzn hsin), le_div_iff₀ habs]
  have h1 : |Real.sin (Complex.arg z + g / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : z.im * Real.sin (g / 2) * |Real.sin (Complex.arg z + g / 2)| ≤
      z.im * Real.sin (g / 2) :=
    mul_le_of_le_one_right (mul_pos hz hsin).le h1
  have h3 : z.im * Real.sin (g / 2) ≤ ‖z‖ * Real.sin (g / 2) :=
    mul_le_mul_of_nonneg_right (Complex.im_le_norm z) hsin.le
  linarith

/-- Off the pivot `θ = 2 arg z` the sine in the location is nonzero. -/
theorem sin_ne_zero_of_pivot {z : ℂ} (hz : 0 < z.im) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 2 * π)
    (hp : θ ≠ 2 * Complex.arg z) : Real.sin (Complex.arg z + (2 * π - θ) / 2) ≠ 0 := by
  have ha0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 hz.le
  have ha1 : Complex.arg z ≤ π := Complex.arg_le_pi z
  have heq : Complex.arg z + (2 * π - θ) / 2 = (Complex.arg z - θ / 2) + π := by ring
  rw [heq, Real.sin_add_pi]
  refine neg_ne_zero.2 fun h0 => hp ?_
  have h := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h0
  linarith

end CoverGeom

end IGBlueprint.Lib.N27_1
