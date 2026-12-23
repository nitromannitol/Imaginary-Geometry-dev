import IGBlueprint.Lib.N40_3FinRetChd
import IGBlueprint.Lib.N40_3FinRetSeg
import IGBlueprint.Lib.N40_3FinRetOpn
import IGBlueprint.Lib.N40_2RepPolA

/-!
# Node 40.3: two radial paths of one field near their common start

`disk_pair`: the statement of `chord_pair` in the disk, by two openings with one chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N40_2Rep (Choice fieldLaw dlaw dlaw_coupling isProb_dlaw ae_read)
open IGBlueprint.Lib.ExtMillerWu (hd)

variable {p : Seed} {o o₁ o₂ : Opening} {j j₁ j₂ : ℕ} {r r₁ r₂ : Radial} {c₀ d : ℝ}

/-- **The opened path and the field in the cap.** -/
theorem read_cut (hq : ordinary p.q) (v : o.valid) (S : Strict p.q j o.a) :
    ∃ G : Fld (hCap (2*o.R)) → Curve, Measurable G ∧ (∀ᵐ x ∂(paired p.q o.word).map (seen o.R), G x.2 = x.1) ∧
      (∀ᵐ x ∂dlaw p o.a, G (o.localField p.q p.b p.C x.2) = o.cut x.1 ∧ (o.cut x.1).Simple ∧ Reg o x.1 ∧ AllGen x.1.W) ∧
      ∀ P : Fld (hCap (2*o.R)) → Prop, (∀ᵐ y ∂((paired p.q o.word).map (seen o.R)).map Prod.snd, P y) →
        ∀ᵐ x ∂dlaw p o.a, P (o.localField p.q p.b p.C x.2) := by
  have g := geo_of_valid v
  set J := dlaw p o.a with hJ
  set μ := p.b / Real.sqrt p.q
  have hK := RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hq.1
  have hfst : J.map Prod.fst = radial p.q μ o.a := (hK.2 _ S.ord).1.1
  have hpJ : IsProbabilityMeasure J := hK.1.2 _ S.ord
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls v.1
  have hrg := ae_rg (μ := μ) hq.1 hε hcl
  obtain ⟨A⟩ := exists_gset (q := p.q) (μ := μ) (o := o) (J := J) (by
    rw [hfst]
    filter_upwards [hrg] with r hr
    exact ⟨hr.reg rfl, hr.gp.sol⟩)
  obtain ⟨c, hcm, hc⟩ := exists_cutM A g
  obtain ⟨-, hequ, G, hGm, hG1, hG2⟩ := (N24_1Fin.n24_1_of.2 p.q p.b p.C o hq.1 v).1
  have hLm : Measurable (o.localField p.q p.b p.C) := by
    have : o.localField p.q p.b p.C = fun h => restrictField (hCap (2 * o.R)) (XF g p.q p.b p.C h) :=
      funext (localField_eq v p.q p.b p.C)
    rw [this]
    exact (N2_3R.measurable_restrictField (N24_1Fin.hCap_le _)).comp (measurable_XF _ p.q p.b p.C)
  have hΦ : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField p.q p.b p.C x.2)) J := by
    refine ⟨fun x => (c x.1, o.localField p.q p.b p.C x.2),
      (hcm.comp measurable_fst).prodMk (hLm.comp measurable_snd), ?_⟩
    filter_upwards [A.ae] with x hx
    rw [hc _ hx]
  refine ⟨G, hGm, hG2, ?_, fun P hP => ?_⟩
  · have h1 := ae_of_ae_map hΦ hG1
    have h2 : ∀ᵐ r ∂J.map Prod.fst, (o.cut r).Simple ∧ Reg o r ∧ AllGen r.W := by
      rw [hfst]
      filter_upwards [ae_fine hq v S μ, hrg, ae_nice hq S μ] with r h1 h2 h3
      exact ⟨h1.1, h2.reg rfl, h3.gen⟩
    filter_upwards [h1, ae_of_ae_map measurable_fst.aemeasurable h2] with x h3 h4
    exact ⟨h3, h4⟩
  · have h1 : ∀ᵐ x ∂o.reference p.q, P x.2 := ae_of_ae_map measurable_snd.aemeasurable hP
    exact ae_of_ae_map hΦ (hequ.1.ae_le h1)

/-- The first points of the opened path are first points of the path. -/
theorem cut_first (hr : Reg o r) (g : Geo o) (hs : (o.cut r).Simple) (n : ℕ) :
    ∃ ε > 0, ∀ w ∈ (o.cut r).finiteTrace, 0 < w.im → ‖w‖ < ε → o.f w ∈ radialTip r.W '' Icc 0 (lst n) := by
  have hne := (hr.exit_spec g.z_big g.R_pos).2.2.2
  have hinj := tip_injOn hr g hs
  set K := (fun t => o.inv (radialTip r.W t)) '' Icc (lst n) (o.time r) with hK
  have hKc : IsClosed K := by
    refine (isCompact_Icc.image_of_continuousOn fun t ht => ?_).isClosed
    have h1 : ContinuousAt o.inv (radialTip r.W t) := by
      have h2 : radialTip r.W t - o.poleImage ≠ 0 := sub_ne_zero.2 (hne t ht.2)
      unfold Opening.inv
      exact ContinuousAt.div (by fun_prop) (by fun_prop) h2
    exact (h1.comp hr.tip_cont.continuousAt).continuousWithinAt
  have h0 : (0 : ℂ) ∉ K := by
    rintro ⟨t, ht, h1⟩
    have h2 : radialTip r.W t = radialTip r.W 0 := by
      have := f_inv g.z_pos (hne t ht.2)
      rw [← this, show o.inv (radialTip r.W t) = 0 from h1, f_zero g.z_pos, hr.tip_zero]
    have h3 := hinj (show t ∈ Iic _ from ht.2) (show (0 : ℝ≥0) ∈ Iic _ from mem_Iic.2 zero_le) h2
    exact (lst_pos n).ne' (le_antisymm (ht.1.trans h3.le) zero_le)
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl 0 h0
  refine ⟨ε, hε, fun w hw hwi hwn => ?_⟩
  have h2 : pt w ∈ (o.cut r).trace := hw
  rw [cut_eq hr g, N15_3G1Cut.trace_ofRaw] at h2
  obtain ⟨u, hu⟩ := h2
  set t : ℝ≥0 := ((o.time r : ℝ) * (u : ℝ)).toNNReal
  have h3 : o.inv (radialTip r.W t) = w := OnePoint.coe_injective hu
  have ht : t ≤ o.time r := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg _) u.2.1)]
    exact mul_le_of_le_one_right (NNReal.coe_nonneg _) u.2.2
  refine ⟨t, ⟨zero_le, ?_⟩, by rw [← h3, f_inv g.z_pos (hne t ht)]⟩
  by_contra h4
  exact h1 (by rwa [mem_ball, dist_zero_right]) ⟨t, ⟨(not_le.1 h4).le, ht⟩, h3⟩

/-- **From the opened paths to the paths.** -/
theorem beg_of_cut (hw : o₂.a.w = o₁.a.w) (hz : o₂.z = o₁.z) (g₁ : Geo o₁) (g₂ : Geo o₂) (R₁ : Reg o₁ r₁) (R₂ : Reg o₂ r₂)
    (S₁ : (o₁.cut r₁).Simple) (S₂ : (o₂.cut r₂).Simple) (A₁ : AllGen r₁.W) (A₂ : AllGen r₂.W)
    (h : ∀ n : ℕ, ¬ dimH ((o₁.cut r₁).finiteTrace ∩ (o₂.cut r₂).finiteTrace ∩ hd (1 / ((n : ℝ) + 1))) ≤ ENNReal.ofReal d) :
    Beg d r₁.W r₂.W := by
  intro n hle
  obtain ⟨ε₁, he₁, i₁⟩ := cut_first R₁ g₁ S₁ n
  obtain ⟨ε₂, he₂, i₂⟩ := cut_first R₂ g₂ S₂ n
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min he₁ he₂)
  have ef : o₂.f = o₁.f := by funext w; unfold Opening.f Opening.poleImage; rw [hw, hz]
  rw [segC_trace n A₁, segC_trace n A₂] at hle
  set A := radialTip r₁.W '' Icc 0 (lst n) ∩ radialTip r₂.W '' Icc 0 (lst n) ∩ D
  have hdiff : DifferentiableOn ℂ o₁.inv D := by
    intro v hv
    have h2 : v - o₁.poleImage ≠ 0 := fun h0 => by
      have h3 : ‖v‖ < 1 := by simpa [D] using hv
      rw [sub_eq_zero.1 h0, norm_pole g₁.z_pos] at h3; exact lt_irrefl _ h3
    have h3 : DifferentiableAt ℂ (fun v => (v * star o₁.z - o₁.poleImage * o₁.z) / (v - o₁.poleImage)) v :=
      DifferentiableAt.div ((differentiableAt_id.mul_const _).sub_const _) (differentiableAt_id.sub_const _) h2
    exact h3.differentiableWithinAt
  have h1 := ExtMillerWu.dimH_image_open isOpen_ball hdiff (A := A) inter_subset_right
  refine h m ((dimH_mono ?_).trans (h1.trans hle))
  rintro w ⟨⟨w1, w2⟩, w3, w4⟩
  have w5 : ‖w‖ < min ε₁ ε₂ := by
    rw [mem_ball, dist_zero_right] at w4; exact w4.trans hm
  have w6 : 0 < w.im := w3
  refine ⟨o₁.f w, ⟨⟨i₁ w w1 w6 (w5.trans_le (min_le_left _ _)), ?_⟩, f_mem_D g₁.z_pos w6⟩, inv_f g₁.z_pos w6.le⟩
  rw [← ef]; exact i₂ w w2 w6 (w5.trans_le (min_le_right _ _))

/-- **Two radial paths of one field near their start.** -/
theorem disk_pair {F : CircleWord → DiskField → Radial} (hF : Choice p F) (hk : flowing p.q) {a₁ a₂ : CircleWord} {z : ℂ}
    {R x : ℝ} (v₁ : (⟨a₁, z, R, x⟩ : Opening).valid) (v₂ : (⟨a₂, z, R, x⟩ : Opening).valid) (S₁ : Strict p.q j₁ a₁)
    (S₂ : Strict p.q j₂ a₂) (hw : a₂.w = a₁.w) {S : Set ℝ} (hS : S.Finite)
    (hh : ∀ y ∉ S, (⟨a₂, z, R, x⟩ : Opening).word.heights p.q y = (⟨a₁, z, R, x⟩ : Opening).word.heights p.q y + c₀)
    (hL : ∀ h, (⟨a₂, z, R, x⟩ : Opening).localField p.q p.b p.C (shift h c₀) =
      shift ((⟨a₁, z, R, x⟩ : Opening).localField p.q p.b p.C h) c₀)
    (hl : fieldLaw p a₂ = (fieldLaw p a₁).map fun h => shift h c₀)
    (hc : c₀ ≠ 0) (hd0 : 0 ≤ d) (hd1 : d < gd p.q |c₀|) :
    ∀ᵐ h ∂fieldLaw p a₁, Beg d (F a₁ h).W (F a₂ (shift h c₀)).W := by
  have hq : ordinary p.q := ⟨hk.1, hk.2.le⟩
  set o₁ : Opening := ⟨a₁, z, R, x⟩ with ho₁
  set o₂ : Opening := ⟨a₂, z, R, x⟩ with ho₂
  have g₁ := geo_of_valid v₁
  have g₂ := geo_of_valid v₂
  have L₁ := word_legal g₁ S₁
  have L₂ := word_legal g₂ S₂
  obtain ⟨G₁, m₁, e₁, c₁, P₁⟩ := read_cut (o := o₁) hq v₁ S₁
  obtain ⟨G₂, m₂, e₂, c₂, -⟩ := read_cut (o := o₂) hq v₂ S₂
  have h1 := P₁ _ (chord_pair hk L₁ L₂ hS hh hc hd0 hd1 g₁.R_pos m₁ m₂ e₁ e₂)
  have h2 := ae_read hF hk.1 S₁.ord S₁.legal (q := {x | (G₁ (o₁.localField p.q p.b p.C x.2) = o₁.cut x.1 ∧
    (o₁.cut x.1).Simple ∧ Reg o₁ x.1 ∧ AllGen x.1.W) ∧ ∀ n : ℕ,
      ¬ dimH ((G₁ (o₁.localField p.q p.b p.C x.2)).finiteTrace ∩
        (G₂ (shift (o₁.localField p.q p.b p.C x.2) c₀)).finiteTrace ∩ hd (1 / ((n : ℝ) + 1))) ≤ ENNReal.ofReal d})
      (c₁.and h1)
  have h3 := ae_read hF hk.1 S₂.ord S₂.legal (q := {x | G₂ (o₂.localField p.q p.b p.C x.2) = o₂.cut x.1 ∧
    (o₂.cut x.1).Simple ∧ Reg o₂ x.1 ∧ AllGen x.1.W}) c₂
  rw [hl] at h3
  filter_upwards [h2, ae_of_ae_map (N40_2Rep.measurable_shiftD c₀).aemeasurable h3] with h ⟨⟨b1, b2, b3, b4⟩, b5⟩ ⟨d1, d2, d3, d4⟩
  refine beg_of_cut (o₁ := o₁) (o₂ := o₂) hw rfl g₁ g₂ b3 d3 b2 d2 b4 d4 fun n => ?_
  have := b5 n
  rw [b1, ← hL, d1] at this
  exact this

end IGBlueprint.Lib.N40_3Fin
