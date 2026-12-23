import IGBlueprint.Lib.N37_4FinCrdBas
import IGBlueprint.Lib.N37_4FinPsC
import IGBlueprint.Lib.N37_4FinLen
import IGBlueprint.Lib.N15_8FinCorr
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N42_4FinCpt

/-!
# Node 37.4, `ChordStep`: the path of a line through a lens

`between_fun`: the part of a packed line between two of its points, as a function. `chart_inv`: the moved chart back and the chart of the lens
forward give the projection of the compactified plane. `pull_curve`: the same for a curve in the closed lens. `mid_curve`, `head_curve`: the
projection of the part of the line on the clock of the ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin

/-- The part of the arc of a line between two parameters. -/
def arcF (f : ℝ → ℂ) (s t x : ℝ) : Sph := pt (lineArc f (s + (t - s) * x))

variable {f : ℝ → ℂ} {s t x : ℝ}

theorem arc_par (hst : s < t) (hx : x ∈ Icc (0 : ℝ) 1) : s + (t - s) * x ∈ Icc s t :=
  ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

theorem arcF_cont (hf : ProperLine f) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) : ContinuousOn (arcF f s t) (Icc 0 1) :=
  OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn hf).comp (by fun_prop) fun _ hx =>
    Icc_subset_Icc hs ht (arc_par hst hx))

/-- **The part of a packed line between two of its points.** -/
theorem between_fun {a : Passage} (ha : ProperLine a.pos) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) :
    a.packedLine.between (pt (lineArc a.pos s)) (pt (lineArc a.pos t)) = Curve.ofFun (arcF a.pos s t) := by
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.le.trans ht⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst.le, ht⟩
  have h1 := (between_eq ha hsI htI hst).1
  obtain ⟨φ, h⟩ := packed_par ha
  have e : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → a.packedLine.firstTime {pt (lineArc a.pos s)} = φ s :=
    fun {s} hs => by rw [← h.run s hs]; exact firstTime_run h.simple (h.mem s hs)
  have e2 : a.packedLine.between (pt (lineArc a.pos s)) (pt (lineArc a.pos t)) = a.packedLine.part (φ s) (φ t) := by
    unfold Curve.between; rw [e hsI, e htI]
  have hF := arcF_cont ha hs ht hst
  have hc : Continuous fun u : unitInterval => arcF a.pos s t u := hF.comp_continuous continuous_subtype_val fun u => u.2
  have e3 : Curve.ofFun (arcF a.pos s t) = Curve.ofRaw ⟨_, hc⟩ := N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hd : 0 < t - s := sub_pos.2 hst
  refine N15_8Fin.ext_trace ?_ ?_ ?_ ?_
  · rw [e2]; exact N4_5B.simple_part h.simple (h.mem s hsI).1 (h.mono hsI htI hst) (h.mem t htI).2
  · rw [e3]
    refine N4_5B.simple_ofRaw fun u v he => Subtype.ext ?_
    have h2 := lineArc_injOn ha (Icc_subset_Icc hs ht (arc_par hst u.2)) (Icc_subset_Icc hs ht (arc_par hst v.2)) (OnePoint.coe_injective he)
    exact mul_left_cancel₀ hd.ne' (add_left_cancel h2)
  · rw [e2, N1_1J.part_start, h.run s hsI, N4_3Rep.start_ofFun hF]
    show _ = pt (lineArc a.pos (s + (t - s) * 0))
    rw [mul_zero, add_zero]
  · rw [h1, N30_2Trace.trace_ofFun hF, image_image]
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(y - s) / (t - s), ⟨div_nonneg (sub_nonneg.2 hy.1) hd.le, (div_le_one hd).2 (by linarith [hy.2])⟩, ?_⟩
      show pt (lineArc a.pos (s + (t - s) * ((y - s) / (t - s)))) = _
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, arc_par hst hy, rfl⟩

/-! ### The charts -/

variable {l : Lens} {c : ℂ}

theorem inv_spec (h : Tame l) (hc : c.re = 0) {y : Sph} (hy : y ∈ closure (tl l c).room) :
    InverseOn (tl l c).chart (closure half) y ∈ closure half ∧ (tl l c).chart (InverseOn (tl l c).chart (closure half) y) = y := by
  obtain ⟨x, hx, he⟩ := (h.tl_valid hc).2.2.2.1.surjOn hy
  exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ (tl l c).chart x = y) ⟨x, hx, he⟩

/-- **From the moved chart to the chart of the lens.** -/
theorem chart_inv (h : Tame l) (hc : c.re = 0) (hc1 : cexp c = 1) {y : Sph} (hy : y ∈ closure (tl l c).room) :
    l.chartAt 0 (InverseOn (tl l c).chart (closure half) y) = expPacked y := by
  obtain ⟨h1, h2⟩ := inv_spec h hc hy
  set x := InverseOn (tl l c).chart (closure half) y
  have h3 : l.chartAt 0 x = expPacked (l.chart x) := by
    show translate 0 (expPacked (l.chart x)) = _
    rcases expPacked (l.chart x) with _ | z
    · rfl
    · exact congrArg pt (add_zero z)
  obtain ⟨h4, h5⟩ := h.vals h1
  rw [h3, ← h2]
  show _ = expPacked (pt (slD c (value (l.chart x))))
  rw [h5]
  rcases h4 with h4 | h4
  · rw [h4]; exact congrArg expPacked (congrArg pt (slD_neg c).symm)
  · have h6 : value (l.chart x) = pk (unpk (value (l.chart x))) := (pk_unpk h4).symm
    have h7 : value (pt (value (l.chart x))) = value (l.chart x) := rfl
    rw [h7, h6, slD_pk, exp_pk, exp_pk, exp_shL hc1]

theorem inv_cont (h : Tame l) (hc : c.re = 0) : ContinuousOn (InverseOn (tl l c).chart (closure half)) (closure (tl l c).room) := by
  have hv := h.tl_valid hc
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  rw [continuousOn_iff_isClosed]
  intro A hA
  refine ⟨(tl l c).chart '' (closure half ∩ A), ((hK.inter_right hA).image_of_continuousOn (hv.2.2.1.mono inter_subset_left)).isClosed, ?_⟩
  ext y; constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨(inv_spec h hc h2).1, h1⟩, (inv_spec h hc h2).2⟩, h2⟩
  · rintro ⟨⟨x, ⟨hx, hxA⟩, rfl⟩, h2⟩
    refine ⟨?_, h2⟩
    have h3 := inv_spec h hc h2
    show InverseOn _ _ _ ∈ A
    rwa [hv.2.2.2.1.injOn h3.1 hx h3.2]

/-- **A curve in the closed lens**, read in the moved chart and written in the chart of the lens. -/
theorem pull_curve (h : Tame l) (hc : c.re = 0) (hc1 : cexp c = 1) {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1))
    (hm : ∀ x ∈ Icc (0 : ℝ) 1, F x ∈ closure (tl l c).room) (hE : ContinuousOn (fun x => expPacked (F x)) (Icc 0 1)) :
    ((Curve.ofFun F).map (InverseOn (tl l c).chart (closure half))).map (l.chartAt 0) = Curve.ofFun fun x => expPacked (F x) := by
  have h1 : ContinuousOn (fun x => InverseOn (tl l c).chart (closure half) (F x)) (Icc 0 1) := (inv_cont h hc).comp hF hm
  have h2 : ∀ x ∈ Icc (0 : ℝ) 1, l.chartAt 0 (InverseOn (tl l c).chart (closure half) (F x)) = expPacked (F x) := fun x hx => chart_inv h hc hc1 (hm x hx)
  rw [N62_7Fin.map_ofFun hF h1, N62_7Fin.map_ofFun h1 (hE.congr h2)]
  exact (N5_2.ofFun_congr fun x hx => (h2 x hx).symm).symm

/-! ### The clocks -/

theorem clk_of {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 1)) (hm : MonotoneOn φ (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1) : N62_7Fin.Clk φ := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨hm, fun x hx => ⟨h0 ▸ hm z hx hx.1, h1 ▸ hm hx o hx.2⟩, ?_⟩
  have h2 := intermediate_value_Icc zero_le_one hc
  rwa [h0, h1] at h2

variable {U : Window} {q : Ray} {σ r₀ r₁ : ℝ}

theorem exp_arc {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : expPacked (pt (lineArc f u)) = pt (cexp (f (lt u))) := by rw [lineArc_mid hu, exp_pk]

/-- **The part between two times.** -/
theorem mid_curve (h : N28_2Fin.Fine U q) (hσ : σ ∈ Alive U q) (hf : ∀ t ≤ σ, cexp (f t) = posAt U q t) (h0 : r₀ ∈ Ioo (0 : ℝ) 1)
    (h1 : r₁ ∈ Ioo (0 : ℝ) 1) (h01 : r₀ < r₁) (he : lt r₁ = σ) : ContinuousOn (fun x => expPacked (arcF f r₀ r₁ x)) (Icc 0 1) ∧
      (Curve.ofFun fun x => expPacked (arcF f r₀ r₁ x)) = Curve.ofFun (midF U q (lt r₀) σ) := by
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, r₀ + (r₁ - r₀) * x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨h0.1.trans_le (arc_par h01 hx).1, (arc_par h01 hx).2.trans_lt h1.2⟩
  have hl : lt r₀ < σ := he ▸ lt_strictMono h0 h1 h01
  have hd : 0 < σ - lt r₀ := sub_pos.2 hl
  set φ : ℝ → ℝ := fun x => (lt (r₀ + (r₁ - r₀) * x) - lt r₀) / (σ - lt r₀) with hφ
  have hc : ContinuousOn φ (Icc 0 1) :=
    ((continuousOn_lt.comp (f := fun x : ℝ => r₀ + (r₁ - r₀) * x) (by fun_prop) hm).sub continuousOn_const).div_const _
  have hk : N62_7Fin.Clk φ := by
    refine clk_of hc (fun x hx y hy hxy => ?_) (by simp [hφ]) ?_
    · refine div_le_div_of_nonneg_right (sub_le_sub_right (lt_strictMono.monotoneOn (hm x hx) (hm y hy) ?_) _) hd.le
      nlinarith
    · show (lt (r₀ + (r₁ - r₀) * 1) - lt r₀) / _ = 1
      rw [mul_one, add_sub_cancel, he, div_self hd.ne']
  have hv : ∀ x ∈ Icc (0 : ℝ) 1, midF U q (lt r₀) σ (φ x) = expPacked (arcF f r₀ r₁ x) := fun x hx => by
    have h2 : lt (r₀ + (r₁ - r₀) * x) ≤ σ := he ▸ lt_strictMono.monotoneOn (hm x hx) h1 (arc_par h01 hx).2
    show pt (posAt U q (lt r₀ + (σ - lt r₀) * φ x)) = _
    rw [hφ, arcF, exp_arc (hm x hx), hf _ h2]
    beta_reduce
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have hg := mid_cont h hσ hl.le
  exact ⟨(hg.comp hc hk.maps).congr fun x hx => (hv x hx).symm, N62_7Fin.ofFun_reparam hg hk hv⟩

/-- **The part before a time.** -/
theorem head_curve (h : N28_2Fin.Fine U q) (hσ : σ ∈ Alive U q) (hf : ∀ t ≤ σ, cexp (f t) = posAt U q t)
    (h1 : r₁ ∈ Ioo (0 : ℝ) 1) (he : lt r₁ = σ) : ContinuousOn (fun x => expPacked (arcF f 0 r₁ x)) (Icc 0 1) ∧
      (Curve.ofFun fun x => expPacked (arcF f 0 r₁ x)) = Curve.ofFun (headF U q σ) := by
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ r₁ * x ∧ r₁ * x ≤ r₁ := fun x hx => ⟨mul_nonneg h1.1.le hx.1, mul_le_of_le_one_right h1.1.le hx.2⟩
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 - r₁ * x := fun x hx => by linarith [(hm x hx).2, h1.2]
  have hp := lt_pos h1
  set φ : ℝ → ℝ := fun x => (r₁ * x / (1 - r₁ * x)) / (r₁ / (1 - r₁)) with hφ
  have hc : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.div_const (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (hd x hx).ne') _
  have hk : N62_7Fin.Clk φ := by
    refine clk_of hc (fun x hx y hy hxy => ?_) (by simp [hφ]) ?_
    · refine div_le_div_of_nonneg_right ?_ hp.le
      rw [div_le_div_iff₀ (hd x hx) (hd y hy)]
      nlinarith [mul_le_mul_of_nonneg_left hxy h1.1.le]
    · show (r₁ * 1 / (1 - r₁ * 1)) / _ = 1
      rw [mul_one, div_self hp.ne']
  have hv : ∀ x ∈ Icc (0 : ℝ) 1, headF U q σ (φ x) = expPacked (arcF f 0 r₁ x) := fun x hx => by
    have e0 : arcF f 0 r₁ x = pt (lineArc f (r₁ * x)) := by unfold arcF; rw [zero_add, sub_zero]
    rcases hx.1.eq_or_lt with rfl | h0
    · rw [e0, mul_zero, lineArc_zero, show φ 0 = 0 by simp [hφ]]
      exact (ite_eq_left le_rfl).trans (ite_eq_left rfl).symm
    · have h2 : r₁ * x ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos h1.1 h0, (hm x hx).2.trans_lt h1.2⟩
      have h3 : lt (r₁ * x) ≤ σ := he ▸ lt_strictMono.monotoneOn h2 h1 (hm x hx).2
      have h4 : 0 < φ x := div_pos (lt_pos h2) hp
      have h5 : Real.log (φ x) = lt (r₁ * x) - σ := by
        rw [← he]; exact Real.log_div (lt_pos h2).ne' hp.ne'
      rw [e0, exp_arc h2, hf _ h3]
      refine (ite_eq_right h4.not_ge).trans ?_
      rw [h5, add_sub_cancel]
  have hg := head_cont h hσ
  exact ⟨(hg.comp hc hk.maps).congr fun x hx => (hv x hx).symm, N62_7Fin.ofFun_reparam hg hk hv⟩

end IGBlueprint.Lib.N37_4Fin
