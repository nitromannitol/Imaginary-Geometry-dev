import IGBlueprint.Lib.N40_2CorNice
import IGBlueprint.Lib.N14_2Null
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N28_1FinArc

/-!
# Node 40.2, repaired form: a given point of the circle is not hit on a short window after the start

`Esc`: the pairs of a point and a path such that the path stays away from the point on each short window with small
oscillation after the start. `ae_esc`: for a legal word and a point of the circle other than the start, almost every path is
in `Esc`. The proof reads the chord of the opened word (`N14_2.ordinary_polar`) through the opening of node 24.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_2Rep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.SW IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N28_1Fin (measurable_driver abs_window_ge)

variable {o : Opening} {q : ℝ} {j : ℕ} {r : Radial} {a : CircleWord}

/-! ### From the chord to the opened path -/

/-- A property of the chord up to its exit holds for the opened path. -/
theorem ae_cut (hq : 0 < q) (ho : o.valid) (hl : o.word.legal) (μ : ℝ) {S : Set Curve} (hS : MeasurableSet S)
    (h : ∀ᵐ c ∂chordal q o.word, c.through (outerCircle o.R) ∈ S) : ∀ᵐ r ∂radial q μ o.a, o.cut r ∈ S := by
  have g := geo_of_valid ho
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  set b := μ * Real.sqrt q with hb
  have hμ : b / Real.sqrt q = μ := by rw [hb]; field_simp
  set J := diskK q b 0 o.a with hJ
  have hK := RepDisk.diskKernels_diskK (b := b) (C := 0) hq
  have hfst : J.map Prod.fst = radial q μ o.a := by rw [← hμ]; exact (hK.2 _ ho.1.1).1.1
  have hpJ : IsProbabilityMeasure J := hK.1.2 _ ho.1.1
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ho.1
  have hrg := ae_rg (μ := μ) hq hε hcl
  obtain ⟨A⟩ := exists_gset (q := q) (μ := μ) (o := o) (J := J) (by
    rw [hfst]
    filter_upwards [hrg] with r hr
    exact ⟨hr.reg rfl, hr.gp.sol⟩)
  obtain ⟨c, hcm, hc⟩ := exists_cutM A g
  obtain ⟨-, hequ, -⟩ := (N24_1Fin.n24_1_of.2 q b 0 o hq ho).1
  have hLm : Measurable (o.localField q b 0) := by
    have : o.localField q b 0 = fun h => restrictField (hCap (2 * o.R)) (XF g q b 0 h) :=
      funext (localField_eq ho q b 0)
    rw [this]
    exact (N2_3R.measurable_restrictField (N24_1Fin.hCap_le _)).comp (measurable_XF _ q b 0)
  have hΦ : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q b 0 x.2)) J := by
    refine ⟨fun x => (c x.1, o.localField q b 0 x.2),
      (hcm.comp measurable_fst).prodMk (hLm.comp measurable_snd), ?_⟩
    filter_upwards [A.ae] with x hx
    rw [hc _ hx]
  have h1 : ∀ᵐ x ∂paired q o.word, x.1.through (outerCircle o.R) ∈ S := by
    have hm := N15_6.paired_fst hq hl.1
    rw [← hm] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have h2 : ∀ᵐ y ∂o.reference q, y.1 ∈ S := by
    refine (ae_map_iff ?_ (measurable_fst hS)).2 h1
    exact (((N6_1C.measurable_through (isClosed_outer o.R)).comp measurable_fst).prodMk
      ((N2_3R.measurable_restrictField (N24_1Fin.hCap_le _)).comp measurable_snd)).aemeasurable
  have h3 : ∀ᵐ x ∂J, o.cut x.1 ∈ S := ae_of_ae_map hΦ (hequ.1.ae_le h2)
  rw [← hfst]
  have h4 : ∀ᵐ x ∂J, c x.1 ∈ S := by
    filter_upwards [h3, A.ae] with x hx hxA
    rwa [hc _ hxA]
  have h5 := (ae_map_iff (p := fun r => c r ∈ S) measurable_fst.aemeasurable (hcm hS)).2 h4
  have h6 := (ae_map_iff (p := fun r => r ∈ A.G) measurable_fst.aemeasurable A.meas).2 A.ae
  filter_upwards [h5, h6] with r h7 h8
  rwa [hc _ h8] at h7

/-- The opened path does not hit a given point of the line. -/
theorem ae_cut_polar (hq : ordinary q) (ho : o.valid) (h : Strict q j o.a) (μ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ∀ᵐ r ∂radial q μ o.a, realPt x ∉ (o.cut r).trace := by
  have hl := word_legal (geo_of_valid ho) h
  refine ae_cut hq.1 ho hl μ (S := {c | realPt x ∉ c.trace}) (N15_3.measurableSet_mem_trace' _).compl ?_
  filter_upwards [N14_2.ordinary_polar hq hl hx] with c hc hx
  refine hc (((N37_3.trace_through_subset _ _).trans (image_mono fun t ht => ?_)) hx)
  exact ⟨ht.1, ht.2.trans (N37_3.firstTime_mem _ _).2⟩

/-- The points of the opened path before the exit. -/
theorem inv_mem_cut (hr : Reg o r) (g : Geo o) {u : ℝ≥0} (hu : u < o.time r) :
    pt (o.inv (radialTip r.W u)) ∈ (o.cut r).trace := by
  have ht0 : 0 < o.time r := bot_le.trans_lt hu
  rw [cut_eq hr g, N15_3G1Cut.trace_ofRaw]
  refine ⟨⟨((u / o.time r : ℝ≥0) : ℝ), NNReal.coe_nonneg _, by
    exact_mod_cast (div_le_one₀ ht0).2 hu.le⟩, ?_⟩
  show pt (o.inv (radialTip r.W ((o.time r : ℝ) * ((u / o.time r : ℝ≥0) : ℝ)).toNNReal)) = _
  rw [← NNReal.coe_mul, Real.toNNReal_coe, mul_div_cancel₀ _ ht0.ne']

/-- A given point of the circle is not hit before the exit from the opening. -/
theorem ae_before_exit (hq : ordinary q) (ho : o.valid) (h : Strict q j o.a) (μ : ℝ) {z : ℂ} (hz : z ∈ circle)
    (hz0 : z ≠ cis o.a.w) :
    ∀ᵐ r ∂radial q μ o.a, Reg o r → ∀ u < o.time r, radialTip r.W u ≠ z := by
  have g := geo_of_valid ho
  by_cases hp : z = o.poleImage
  · refine ae_of_all _ fun r hr u hu => ?_
    rw [hp]
    exact (hr.exit_spec g.z_big g.R_pos).2.2.2 u hu.le
  obtain ⟨θ, hθ, rfl⟩ := IGBlueprint.Lib.N28_1Fin.exists_angle (o.a.w + o.pivot - 2 * π) hz
  set x := θ - o.a.w with hx
  have hθx : θ = o.a.w + x := by rw [hx]; ring
  have hp1 := (pivot_spec o g.z_pos).1
  have hxr : x < o.pivot := by linarith [hθ.2]
  have hxl : o.pivot - 2 * π < x := by
    refine lt_of_le_of_ne (by linarith [hθ.1]) fun h0 => hp ?_
    rw [hθx, ← h0, ← (pivot_spec o g.z_pos).2]
    have := IGBlueprint.Lib.N28_1Fin.cis_add_turn (o.a.w + o.pivot) (-1)
    rw [show th0 o = o.a.w + o.pivot from rfl, ← this]
    congr 1; push_cast; ring
  have hx0 : x ≠ 0 := fun h0 => hz0 (by rw [hθx, h0, add_zero])
  have hpl : place o x ≠ 0 := by
    rcases lt_or_gt_of_ne hx0 with h0 | h0
    · exact (place_zero g ▸ place_lt g.z_pos h0 (by linarith [hp1.1]) hxl).ne
    · exact (place_zero g ▸ place_lt g.z_pos h0 hxr (by linarith [hp1.2])).ne'
  filter_upwards [ae_cut_polar hq ho h μ hpl] with r h1 hr u hu he
  have h2 := inv_mem_cut hr g hu
  rw [he, hθx, inv_cis g hxl hxr] at h2
  exact h1 h2

/-! ### The event -/

/-- The path stays away from the point on every short calm window after the start. -/
def Esc : Set (ℂ × Radial) :=
  {x | ∀ d : ℚ, 0 < d → (d : ℝ) < 1/65536 → x.2 ∈ Calm d → ∃ n : ℕ, ∀ t : ℚ, (t : ℝ) ∈ Icc (0 : ℝ) d →
    1/((n : ℝ)+1) ≤ dist (N20_1T.tipM (t : ℝ).toNNReal x.2.W) x.1}

theorem measurableSet_calm (d : ℚ) : MeasurableSet (Calm d) := by
  have : Calm d = ⋂ u : ℚ, ⋂ (_ : (u : ℝ) ∈ Icc (0 : ℝ) d),
      {r : Radial | |r.W (u : ℝ).toNNReal - r.W 0| ≤ 1/128} := by
    ext r; simp only [Calm, mem_ofPred_eq, mem_iInter]
  rw [this]
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
    measurableSet_le (((measurable_driver _).sub (measurable_driver _)).abs) measurable_const

theorem measurableSet_esc : MeasurableSet Esc := by
  have he : Esc = ⋂ d : ℚ, ⋂ (_ : 0 < d), ⋂ (_ : (d : ℝ) < 1/65536), ((Prod.snd ⁻¹' Calm d)ᶜ ∪
      ⋃ n : ℕ, ⋂ t : ℚ, ⋂ (_ : (t : ℝ) ∈ Icc (0 : ℝ) d), {x : ℂ × Radial |
        1/((n : ℝ)+1) ≤ dist (N20_1T.tipM (t : ℝ).toNNReal x.2.W) x.1}) := by
    ext x
    simp only [Esc, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_preimage, mem_iUnion, imp_iff_not_or]
  rw [he]
  refine MeasurableSet.iInter fun d => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurable_snd (measurableSet_calm d)).compl.union (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun t =>
      MeasurableSet.iInter fun _ => ?_)
  exact measurableSet_le measurable_const
    ((((N20_1T.measurable_tipM _).comp N20_1R.measurable_W).comp measurable_snd).dist measurable_fst)

/-- A path which misses the point on the short calm windows is in the event. -/
theorem mem_esc (hA : AllGen r.W) {z : ℂ} (h : ∀ δ : ℝ≥0, (δ : ℝ) < 1/65536 →
    (∀ u ≤ δ, |r.W u - r.W 0| ≤ 1/128) → ∀ u ≤ δ, radialTip r.W u ≠ z) : (z, r) ∈ Esc := by
  intro d hd hdl hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : ((d : ℝ).toNNReal : ℝ) = d := Real.coe_toNNReal _ hd'.le
  have h1 := h _ (by rw [hdc]; exact hdl) (calm_all hA hd hc)
  let F : ℝ → ℝ := fun t => dist (radialTip r.W t.toNNReal) z
  have hF : Continuous F := (hA.tip0.comp continuous_real_toNNReal).dist continuous_const
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hd'.le) hF.continuousOn
  have hpos : 0 < F m := dist_pos.2 (h1 _ (Real.toNNReal_le_toNNReal hm.2))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  refine ⟨n, fun t ht => ?_⟩
  rw [N20_1T.tipM_eq hA.cont (hA.gen0 _)]
  exact hn.le.trans (hmin ht)

/-- A path in the event misses the point on the short calm windows. -/
theorem miss_of_esc (hA : AllGen r.W) {z : ℂ} (h : (z, r) ∈ Esc) {d : ℚ} (hd : 0 < d) (hdl : (d : ℝ) < 1/65536)
    (hosc : ∀ u ≤ (d : ℝ).toNNReal, |r.W u - r.W 0| ≤ 1/128) {u : ℝ≥0} (hu : (u : ℝ) ≤ d) : radialTip r.W u ≠ z := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨n, hn⟩ := h d hd hdl fun u hu => hosc _ (Real.toNNReal_le_toNNReal hu.2)
  intro he
  have h1 := abs_window_ge (a := 0) (b := d) (f := fun t : ℝ => dist (radialTip r.W t.toNNReal) z)
    ((hA.tip0.comp continuous_real_toNNReal).dist continuous_const) (by simpa using hd') (m := 1/((n : ℝ)+1))
    (fun t ht => by
      have := hn t (by simpa using ht)
      rwa [N20_1T.tipM_eq hA.cont (hA.gen0 _)] at this) (t := u) ⟨by simp, hu⟩
  simp only [Real.toNNReal_coe, he, dist_self] at h1
  have : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
  linarith

/-- **A given point of the circle other than the start is not hit on short windows after the start.** -/
theorem ae_esc (hq : ordinary q) (h : Strict q j a) (μ : ℝ) {z : ℂ} (hz : z ∈ circle) (hz0 : z ≠ cis a.w) :
    ∀ᵐ r ∂radial q μ a, (z, r) ∈ Esc := by
  have hn := ae_nice hq h μ
  obtain ⟨o, rfl, hs⟩ := exists_opening h.legal
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h.legal
  filter_upwards [hn, ae_before_exit hq hs.valid h μ hz hz0, ae_rg (μ := μ) hq.1 hε hcl] with r h0 h1 h2
  have hr : Reg o r := h2.reg rfl
  exact mem_esc h0.gen fun δ hδ hosc u hu => h1 hr u (hu.trans_lt (lt_time hs hr hδ hosc))

end IGBlueprint.Lib.N40_2Rep
