import IGBlueprint.Lib.N13_1FinSide
import IGBlueprint.Lib.N13_1FinPull
import IGBlueprint.Lib.N12_1FinWk
import IGBlueprint.Bridges

/-!
# Node 13.1: dilations, and the charts between two shields

`aff a 0` is the dilation by `a`. `sideD_aff`, `ratio_aff`: the side derivative and the side ratio do not change under
a dilation. `btw_unique`: the chart between two shields is unique up to a dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N17_2Chart (aff aff_pt pole_mem pt_zero_mem)
open IGBlueprint.Lib.N7_2Fin (Nrm gS pk)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### Dilations -/

theorem aff_zero (a : ℝ) : aff a 0 (pt 0) = pt 0 := by rw [aff_pt]; simp

theorem aff_real (a x : ℝ) : aff a 0 (realPt x) = realPt (a * x) := by
  show aff a 0 (pt x) = pt _
  rw [aff_pt]; simp

theorem aff_comp (x y : ℝ) : aff x 0 ∘ aff y 0 = aff (x * y) 0 := by
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt _ = pt _
    congr 1; push_cast; ring

theorem aff_one : aff 1 0 = id := by
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => show pt _ = pt z; congr 1; simp

theorem aff_inv {a : ℝ} (ha : a ≠ 0) : aff a⁻¹ 0 ∘ aff a 0 = id := by
  rw [aff_comp, inv_mul_cancel₀ ha, aff_one]

theorem aff_inv' {a : ℝ} (ha : a ≠ 0) : aff a 0 ∘ aff a⁻¹ 0 = id := by
  rw [aff_comp, mul_inv_cancel₀ ha, aff_one]

theorem aff_bank {a : ℝ} (ha : 0 < a) (s : Side) : aff a 0 '' s.physicalRay = s.physicalRay := by
  ext p; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨a * x, ?_, (aff_real a x).symm⟩
    show 0 < s.sign * (a * x)
    rw [mul_left_comm]; exact mul_pos ha hx
  · rintro ⟨x, hx, rfl⟩
    refine ⟨realPt (a⁻¹ * x), ⟨a⁻¹ * x, ?_, rfl⟩, ?_⟩
    · show 0 < s.sign * (a⁻¹ * x)
      rw [mul_left_comm]; exact mul_pos (inv_pos.2 ha) hx
    · rw [aff_real, mul_inv_cancel_left₀ ha.ne']

theorem aff_chf {a : ℝ} (ha : 0 < a) : N12_1Fin.ChF (aff a 0) := ⟨(Emb.aff ha 0).cht, aff_zero a, rfl⟩

theorem middle_aff {a : ℝ} (ha : 0 < a) {c : Curve} (hc : Middle c) : Middle (c.map (aff a 0)) :=
  N12_1Fin.mid_image (aff_chf ha) hc

/-- **Charts between the same two curves differ by a dilation.** -/
theorem btw_unique {L R : Curve} {f g : SphereMap} (hf : Btw L R f) (hg : Btw L R g) :
    ∃ a : ℝ, 0 < a ∧ EqOn f (g ∘ aff a 0) (closure half) := by
  have h1 := hf.emb.strip hf.zero
  have h2 := hg.emb.strip hg.zero
  have h3 : f '' half = g '' half := region_unique h1 h2 fun s => by
    cases s
    · rw [hf.left, hg.left]
    · rw [hf.right, hg.right]
  rw [h3] at h1
  obtain ⟨a, ha, h⟩ := N17_2Chart.stripChart_unique (fun h => by
    obtain ⟨p, hp, e⟩ := h
    obtain ⟨z, -, hz⟩ := hg.emb.up hp
    rw [e] at hz
    exact OnePoint.coe_ne_infty z hz) h1 h2
  rw [N17_2Chart.dilation_eq] at h
  exact ⟨a, ha, h⟩

/-- The shore chart of a dilated curve. -/
theorem chart_aff {a : ℝ} (ha : 0 < a) {c : Curve} (hc : Middle c) (s : Side) : ∃ b : ℝ, 0 < b ∧
    ∀ x ∈ s.ray, gS (c.map (aff a 0)) s (a * x) = b⁻¹ * gS c s x := by
  have hd := middle_aff ha hc
  have hN := nrm_of_middle hc s
  have hN' := nrm_of_middle hd s
  have hB := side_btw hc s
  have hB' := side_btw hd s
  have hE := Emb.aff ha 0
  have hopen : (c.map (aff a 0)).openTrace = aff a 0 '' c.openTrace := by
    obtain ⟨m1, m2, m3⟩ := map_facts hc.1.2.2 hE.cont
    rw [openTrace_simple hd.2.1, openTrace_simple hc.2.1, m1, m2, m3]
    ext p; constructor
    · rintro ⟨⟨q, hq, rfl⟩, hn⟩
      exact ⟨q, ⟨hq, fun h => hn (h.elim (fun h => .inl (by rw [h])) fun h => .inr (by rw [show q = _ from h]; rfl))⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hn⟩, rfl⟩
      refine ⟨⟨q, hq, rfl⟩, fun h => hn ?_⟩
      have hq' := hc.1.2.2 hq
      rcases h with h | h
      · exact .inl (hE.inj hq' (hc.1.2.2 (start_mem c)) h)
      · exact .inr (hE.inj hq' (hc.1.2.2 (N7_3Fin.finish_mem c)) h)
  have hB2 : Btw (sidePair s (c.map (aff a 0))).1 (sidePair s (c.map (aff a 0))).2
      (aff a 0 ∘ (incident c s.sign).chart) := by
    refine ⟨hE.comp hB.emb, by rw [Function.comp_apply, hB.zero, aff_zero], ?_, ?_⟩
    · show (aff a 0 ∘ _) '' _ = _
      rw [image_comp]
      have h1 : (incident c s.sign).chart '' Side.left.physicalRay = _ := hB.left
      rw [h1]
      cases s
      · show aff a 0 '' (alongRay .left).openTrace = (alongRay .left).openTrace
        rw [ray_open_trace, aff_bank ha]
      · exact hopen.symm
    · show (aff a 0 ∘ _) '' _ = _
      rw [image_comp]
      have h1 : (incident c s.sign).chart '' Side.right.physicalRay = _ := hB.right
      rw [h1]
      cases s
      · exact hopen.symm
      · show aff a 0 '' (alongRay .right).openTrace = (alongRay .right).openTrace
        rw [ray_open_trace, aff_bank ha]
  obtain ⟨b, hb, heq⟩ := btw_unique hB2 hB'
  refine ⟨b⁻¹, inv_pos.2 hb, fun x hx => ?_⟩
  rw [inv_inv]
  have hax : a * x ∈ s.ray := by
    show 0 < s.sign * (a * x)
    rw [mul_left_comm]; exact mul_pos ha hx
  have h1 := heq (realPt_mem (gS c s x))
  have h2 : (incident c s.sign).chart (realPt (gS c s x)) = realPt x := (hN.inv x hx).2
  have h3 : (incident (c.map (aff a 0)) s.sign).chart (realPt (gS (c.map (aff a 0)) s (a * x))) = realPt (a * x) :=
    (hN'.inv _ hax).2
  rw [Function.comp_apply, Function.comp_apply, h2, aff_real, aff_real, ← h3] at h1
  exact realPt_inj (hB'.emb.inj (realPt_mem _) (realPt_mem _) h1)

/-- **The side ratio does not change under a dilation.** -/
theorem ratio_aff {a : ℝ} (ha : 0 < a) {c : Curve} (hc : Middle c) {s : Side} {x y : ℝ} (hx : x ∈ s.ray)
    (hy : y ∈ s.ray) : sideRatio (c.map (aff a 0)) (a * x) (a * y) = sideRatio c x y := by
  obtain ⟨b, hb, h⟩ := chart_aff ha hc s
  have hr : ∀ {x : ℝ}, x ∈ s.ray → a * x ∈ s.ray := fun {x} hx => by
    show 0 < s.sign * (a * x)
    rw [mul_left_comm]; exact mul_pos ha hx
  rw [(nrm_of_middle (middle_aff ha hc) s).rEq (hr hx) (hr hy), (nrm_of_middle hc s).rEq hx hy, h x hx, h y hy,
    abs_mul, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.2 (inv_ne_zero hb.ne'))]

/-- **The side derivative does not change under a dilation.** -/
theorem sideD_aff {a : ℝ} (ha : 0 < a) {c : Curve} (hc : Middle c) {s : Side} {x : ℝ} (hx : x ∈ s.ray) :
    sideD (c.map (aff a 0)) (a * x) = sideD c x := by
  obtain ⟨b, hb, h⟩ := chart_aff ha hc s
  have hax : a * x ∈ s.ray := by
    show 0 < s.sign * (a * x)
    rw [mul_left_comm]; exact mul_pos ha hx
  have hN := nrm_of_middle hc s
  have hN' := nrm_of_middle (middle_aff ha hc) s
  obtain ⟨d, hd, hd1⟩ := hN.hasDeriv hx
  obtain ⟨e, he, he1⟩ := hN'.hasDeriv hax
  have h1 : HasDerivAt (fun y => gS (c.map (aff a 0)) s (a * y)) (e * a) x := by
    have h2 : HasDerivAt (fun y : ℝ => a * y) a x := by simpa using (hasDerivAt_id x).const_mul a
    exact HasDerivAt.comp x (h := fun y : ℝ => a * y) he1 h2
  have h2 : HasDerivAt (fun y => gS (c.map (aff a 0)) s (a * y)) (b⁻¹ * d) x := by
    refine (hd1.const_mul b⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [(N7_2Fin.ray_open s).mem_nhds hx] with y hy using h y hy
  have h3 := h1.unique h2
  rw [hN'.dEq hax, hN.dEq hx, hd1.deriv, he1.deriv, h x hx, abs_mul, abs_mul, abs_of_pos ha,
    abs_of_pos (inv_pos.2 hb)]
  have h4 : |gS c s x| ≠ 0 := abs_ne_zero.2 (N7_2Fin.ray_ne (hN.inv x hx).1)
  have h5 : b ≠ 0 := hb.ne'
  have h6 : a * |x| * e = |x| * (b⁻¹ * d) := by rw [← h3]; ring
  rw [h6]
  field_simp

end IGBlueprint.Lib.N13_1Fin
