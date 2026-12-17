import IGBlueprint.Lib.N4_5ZD

/-!
# Node 4.5, the frozen value: the gap ray

Condition (c) of the flow data. Pick the base point `x₀ = ±1` on the side ray, with real image
`y` on the base. The ray `Q` of real points on the far side of `y` misses the trace up to every
time before the closing time `closeTime a p`, which is the time of the exit (`⊤` when the exit is
the pole). Every real point between `y` and the exit lies on the base, by connectedness of the
chart image of the side ray (`mem_base`). Real points of the trace before the closing time are
records, so they come before the exit (`gap_ray`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZE

open IGBlueprint IGBlueprint.Lib.PathMeasurable

local notation "QH" => QuantumZipper.H
open scoped Classical in
/-- The closing time of a pocket: a time before the lifetime at which the stage reaches the exit
when there is one, the lifetime otherwise, and `⊤` when the exit is the pole. -/
def closeTime (a : Stage) (p : Pocket) : ℝ≥0∞ :=
  if p.exit = pole then ⊤ else
    if h : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ pt (a.η t) = p.exit then
      ((Classical.choose h : ℝ≥0) : ℝ≥0∞) else a.life

theorem exists_time {a : Stage} (hgen : a.generated) {q : Sph}
    (hq : q ∈ a.path.trace) (hne : q ≠ pole) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ pt (a.η t) = q := by
  have hg := good_of_generated hgen
  rw [path_eq_raw hg, IGBlueprint.Lib.N4_7Dim.trace_ofRaw] at hq
  obtain ⟨u, rfl⟩ := hq
  rw [raw_apply, ite_eq_left hg] at hne ⊢
  by_cases hu : (u : ℝ) < 1
  · set t₀ : ℝ≥0 := ((u : ℝ) / (1 - u)).toNNReal
    have e : a.fromTime u = pt (a.η t₀) := by simp only [Stage.fromTime, ite_eq_left hu, t₀]
    rw [e]
    by_cases ht : (t₀ : ℝ≥0∞) ≤ a.life
    · exact ⟨t₀, ht, rfl⟩
    · have hlt : a.life < t₀ := not_le.1 ht
      have htop : a.life ≠ ⊤ := ne_top_of_lt hlt
      refine ⟨a.life.toNNReal, by rw [ENNReal.coe_toNNReal htop], ?_⟩
      rw [hgen.2.2.1 t₀ hlt.le]
  · by_cases hl : a.life = ⊤
    · exact absurd (by simp only [Stage.fromTime, hu, Stage.endPoint, hl]; rfl) hne
    · refine ⟨a.life.toNNReal, by rw [ENNReal.coe_toNNReal hl], ?_⟩
      simp only [Stage.fromTime, hu, ↓reduceIte, Stage.endPoint, hl]

/-- A stage whose path reaches the pole lives for ever. -/
theorem life_top_of_pole {a : Stage} (hgen : a.generated) (hq : pole ∈ a.path.trace) :
    a.life = ⊤ := by
  by_contra hl
  have hg := good_of_generated hgen
  rw [path_eq_raw hg, IGBlueprint.Lib.N4_7Dim.trace_ofRaw] at hq
  obtain ⟨u, hu⟩ := hq
  rw [raw_apply, ite_eq_left hg] at hu
  by_cases h1 : (u : ℝ) < 1
  · simp only [Stage.fromTime, h1, ↓reduceIte] at hu
    exact OnePoint.coe_ne_infty _ hu
  · simp only [Stage.fromTime, h1, ↓reduceIte, Stage.endPoint, hl] at hu
    exact OnePoint.coe_ne_infty _ hu

theorem exit_mem {a : Stage} {p : Pocket} (hp : p.ofChord a.path) : p.exit ∈ a.path.trace := by
  have h := hp.2.2.2.2.1.1.2.2
  show p.chart pole ∈ _
  rw [h]
  exact ⟨p.last, ⟨by linarith [hp.1, hp.2.1], hp.2.2.1⟩, rfl⟩

theorem closeTime_spec {a : Stage} {p : Pocket} (hp : p.ofChord a.path) (hgen : a.generated)
    (hne : p.exit ≠ pole) :
    pt (a.η (closeTime a p).toNNReal) = p.exit ∧ closeTime a p ≠ ⊤ := by
  unfold closeTime
  rw [ite_eq_right hne]
  split_ifs with h
  · exact ⟨by rw [ENNReal.toNNReal_coe]; exact (Classical.choose_spec h).2, ENNReal.coe_ne_top⟩
  · obtain ⟨t, ht, he⟩ := exists_time hgen (exit_mem hp) hne
    have hte : (t : ℝ≥0∞) = a.life := le_antisymm ht (not_lt.1 fun hlt => h ⟨t, hlt, he⟩)
    rw [← hte, ENNReal.toNNReal_coe]
    exact ⟨he, ENNReal.coe_ne_top⟩

theorem closeTime_le {a : Stage} {p : Pocket} (hp : p.ofChord a.path) (hgen : a.generated) :
    closeTime a p ≤ a.life := by
  by_cases hne : p.exit = pole
  · rw [life_top_of_pole hgen (hne ▸ exit_mem hp)]; exact le_top
  · unfold closeTime
    rw [ite_eq_right hne]
    split_ifs with h
    · exact (Classical.choose_spec h).1.le
    · exact le_rfl

/-- **The pocket closes before the end of the stage**: if the exit is not the pole, the closing
time comes before the lifetime. This holds whenever the lifetime is infinite (`early_of_top`). -/
def Early (a : Stage) (p : Pocket) : Prop := p.exit ≠ pole → closeTime a p < a.life

theorem early_of_top {a : Stage} {p : Pocket} (hp : p.ofChord a.path) (hgen : a.generated)
    (hl : a.life = ⊤) : Early a p := fun hne => by
  rw [hl]; exact lt_top_iff_ne_top.2 (closeTime_spec hp hgen hne).2

theorem lt_life {a : Stage} {p : Pocket} (hp : p.ofChord a.path) (hgen : a.generated)
    {s : ℝ≥0∞} (hs : s < closeTime a p) : s < a.life :=
  lt_of_lt_of_le hs (closeTime_le hp hgen)

section Base

variable {a : Stage} {p : Pocket} {c : Curve}

/-- The real coordinate of the chart on the real line. -/
def hR (p : Pocket) (x : ℝ) : ℝ := (value (p.chart (realPt x))).re

theorem base_pt (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.ray) :
    p.chart (realPt x) = realPt (hR p x) ∧ hR p x ∈ p.side.ray := by
  have hb : p.chart (realPt x) ∈ p.base := ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨q, hq, hq'⟩ := hp.2.2.2.2.2.1 hb
  have hv : hR p x = q := by unfold hR; rw [← hq']; rfl
  rw [hv, hq']
  exact ⟨rfl, hq⟩

theorem convex_ray (s : Side) : Convex ℝ s.ray := by
  intro u hu v hv α β hα hβ hαβ
  have hu' : 0 < s.sign * u := hu
  have hv' : 0 < s.sign * v := hv
  show 0 < s.sign * (α • u + β • v)
  simp only [smul_eq_mul]
  have e : s.sign * (α * u + β * v) = α * (s.sign * u) + β * (s.sign * v) := by ring
  rw [e]
  rcases hα.lt_or_eq with hα' | hα'
  · exact add_pos_of_pos_of_nonneg (mul_pos hα' hu') (mul_nonneg hβ hv'.le)
  · rw [← hα'] at hαβ ⊢
    simp only [zero_add] at hαβ
    rw [hαβ]; simpa using hv'

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem continuous_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem realPt_mem_cl (x : ℝ) : realPt x ∈ closure half :=
  IGBlueprint.Lib.N1_1.pt_mem_cl (by simp)

theorem continuousOn_hR (hp : p.ofChord c) : ContinuousOn (hR p) p.side.ray := by
  intro x hx
  have hcont : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hne : p.chart (realPt x) ≠ pole := by
    rw [(base_pt hp hx).1]; exact OnePoint.coe_ne_infty _
  have h1 : ContinuousWithinAt (fun x => p.chart (realPt x)) p.side.ray x :=
    (hcont _ (realPt_mem_cl x)).comp continuous_realPt.continuousWithinAt
      fun x _ => realPt_mem_cl x
  have h2 : ContinuousAt (fun q => (value q).re) (p.chart (realPt x)) :=
    Complex.continuous_re.continuousAt.comp (IGBlueprint.Lib.N4_5.continuousAt_value hne)
  exact ContinuousAt.comp_continuousWithinAt (f := fun x => p.chart (realPt x)) h2 h1

/-- The chart tends to the exit along the side ray. -/
theorem tendsto_exit (hp : p.ofChord c) :
    Tendsto (fun x : ℝ => p.chart (realPt (p.side.sign * x))) atTop (𝓝 p.exit) := by
  have hcont : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hc : Tendsto (fun x : ℝ => ((p.side.sign * x : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    have : (fun x : ℝ => ‖((p.side.sign * x : ℝ) : ℂ)‖) =ᶠ[atTop] fun x => x := by
      filter_upwards [eventually_ge_atTop 0] with x hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have : |p.side.sign| = 1 := by cases p.side <;> simp [Side.sign]
      rw [this, one_mul, abs_of_nonneg hx]
    exact tendsto_id.congr' this.symm
  have hpole : Tendsto (fun x : ℝ => realPt (p.side.sign * x)) atTop (𝓝 pole) := by
    have := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at this
    exact this.comp hc
  have hpole' : Tendsto (fun x : ℝ => realPt (p.side.sign * x)) atTop (𝓝[closure half] pole) :=
    tendsto_nhdsWithin_iff.2 ⟨hpole, Eventually.of_forall fun x => realPt_mem_cl _⟩
  exact (hcont pole IGBlueprint.Lib.N17_2Chart.pole_mem).tendsto.comp hpole'

/-- **Real points between `y` and a farther base value lie on the base.** -/
theorem mem_base (hp : p.ofChord c) {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ p.side.ray)
    (hx₁ : x₁ ∈ p.side.ray) {q : ℝ} (hq1 : p.side.sign * hR p x₀ ≤ p.side.sign * q)
    (hq2 : p.side.sign * q < p.side.sign * hR p x₁) : realPt q ∈ p.base := by
  have hpre : IsPreconnected (hR p '' p.side.ray) :=
    (convex_ray p.side).isPreconnected.image _ (continuousOn_hR hp)
  have hsg : p.side.sign = 1 ∨ p.side.sign = -1 := by cases p.side <;> simp [Side.sign]
  obtain ⟨x₂, hx₂, hx₂q⟩ : q ∈ hR p '' p.side.ray := by
    rcases hsg with h | h <;> rw [h] at hq1 hq2
    · exact hpre.Icc_subset (mem_image_of_mem _ hx₀) (mem_image_of_mem _ hx₁)
        ⟨by linarith, by linarith⟩
    · exact hpre.Icc_subset (mem_image_of_mem _ hx₁) (mem_image_of_mem _ hx₀)
        ⟨by linarith, by linarith⟩
  refine ⟨realPt x₂, ⟨x₂, hx₂, rfl⟩, ?_⟩
  rw [(base_pt hp hx₂).1, hx₂q]

theorem sign_cases (s : Side) : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]

theorem mul_mem_ray (s : Side) {x : ℝ} (hx : 0 < x) : s.sign * x ∈ s.ray := by
  show 0 < s.sign * (s.sign * x)
  rw [← mul_assoc, sign_sq, one_mul]; exact hx

theorem le_abs_sign (s : Side) (u : ℝ) : s.sign * u ≤ |u| := by
  rcases sign_cases s with h | h <;> rw [h]
  · simpa using le_abs_self u
  · simpa using neg_abs_le u |> fun h => by linarith [neg_le_abs u]

theorem abs_of_ray {s : Side} {u : ℝ} (hu : u ∈ s.ray) : |u| = s.sign * u := by
  have hu' : 0 < s.sign * u := hu
  rcases sign_cases s with h | h <;> rw [h] at hu' ⊢
  · rw [one_mul] at hu' ⊢; exact abs_of_pos hu'
  · rw [abs_of_neg (by linarith)]; ring

/-- **The exit, when finite, is a real point of the closed side ray**, and the real coordinate of
the chart tends to it along the side ray. -/
theorem exit_real (hp : p.ofChord c) (hne : p.exit ≠ pole) :
    (value p.exit).im = 0 ∧ 0 ≤ p.side.sign * (value p.exit).re ∧
      Tendsto (fun x : ℝ => hR p (p.side.sign * x)) atTop (𝓝 (value p.exit).re) := by
  have hv : Tendsto (fun x : ℝ => value (p.chart (realPt (p.side.sign * x)))) atTop
      (𝓝 (value p.exit)) :=
    (IGBlueprint.Lib.N4_5.continuousAt_value hne).tendsto.comp (tendsto_exit hp)
  have hev : ∀ᶠ x : ℝ in atTop, value (p.chart (realPt (p.side.sign * x))) =
      ((hR p (p.side.sign * x) : ℝ) : ℂ) ∧ hR p (p.side.sign * x) ∈ p.side.ray := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    obtain ⟨h1, h2⟩ := base_pt hp (mul_mem_ray p.side hx)
    exact ⟨by rw [h1]; rfl, h2⟩
  have hre : Tendsto (fun x : ℝ => hR p (p.side.sign * x)) atTop (𝓝 (value p.exit).re) :=
    (Complex.continuous_re.tendsto _).comp hv
  have him := (Complex.continuous_im.tendsto _).comp hv
  refine ⟨tendsto_nhds_unique him (tendsto_const_nhds.congr' (hev.mono fun x hx => ?_)), ?_, hre⟩
  · simp only [Function.comp_apply, hx.1, Complex.ofReal_im]
  · exact ge_of_tendsto (hre.const_mul p.side.sign) (hev.mono fun x hx => le_of_lt hx.2)

/-- **The record property at the closing time**: before the closing time, the real points of
the trace on the side ray of the pocket lie before the exit. -/
def RecAt (a : Stage) (p : Pocket) : Prop :=
  p.exit ≠ pole → ∀ t : ℝ≥0, (t : ℝ≥0∞) < closeTime a p → (a.η t).im = 0 →
    0 < p.side.sign * (a.η t).re → p.side.sign * (a.η t).re < p.side.sign * (value p.exit).re

/-- Before the lifetime, the exit is a new record (SimpleStage). -/
theorem recAt_of_early (hp : p.ofChord a.path) (hgen : a.generated) (hs : SimpleStage a)
    (hE : Early a p) : RecAt a p := by
  intro hne t hts him _
  obtain ⟨hτ, hτtop⟩ := closeTime_spec hp hgen hne
  have htτ : t < (closeTime a p).toNNReal := by
    rw [← ENNReal.coe_toNNReal hτtop] at hts; exact_mod_cast hts
  obtain ⟨him_e, hsg_e, -⟩ := exit_real hp hne
  have hητ : a.η (closeTime a p).toNNReal = value p.exit := by rw [← hτ]; rfl
  have hτ0 : 0 < (closeTime a p).toNNReal := lt_of_le_of_lt (zero_le (a := t)) htτ
  obtain ⟨s', hrec⟩ := hs.2.1 _ hτ0 (by rw [ENNReal.coe_toNNReal hτtop]; exact hE hne)
    (by rw [hητ]; exact him_e)
  have hr1 : 0 < s'.sign * (value p.exit).re := by
    have := hrec.2.1; rw [hητ] at this; exact this
  have hs'eq : s'.sign = p.side.sign := by
    rcases sign_cases s' with h1 | h1 <;> rcases sign_cases p.side with h2 | h2 <;>
      rw [h1] at hr1 ⊢ <;> rw [h2] at hsg_e ⊢ <;> linarith
  have hlt := hrec.2.2 t htτ him
  rw [hs'eq, hητ] at hlt
  exact hlt

/-- **The gap ray.** -/
theorem gap_ray (hp : p.ofChord a.path) (hgen : a.generated) (hE : RecAt a p) :
    ∃ x₀ ∈ p.side.ray, ∃ y : ℝ, Tendsto (localCoord p.chart) (𝓝[QH] (x₀ : ℂ)) (𝓝 (y : ℂ)) ∧
      ∃ Q : Set ℂ, Convex ℝ Q ∧ IsClosed Q ∧ ¬ Bornology.IsBounded Q ∧ (∀ q ∈ Q, q.im = 0) ∧
        (y : ℂ) ∈ Q ∧ ∀ s : ℝ≥0, (s : ℝ≥0∞) < closeTime a p → Disjoint (a.η '' Icc 0 s) Q := by
  have hx₀ : p.side.sign ∈ p.side.ray := by
    show 0 < p.side.sign * p.side.sign; rw [sign_sq]; exact one_pos
  obtain ⟨hb₀, hy₀⟩ := base_pt hp hx₀
  have hy₀' : 0 < p.side.sign * hR p p.side.sign := hy₀
  refine ⟨p.side.sign, hx₀, hR p p.side.sign, ?_,
    {q : ℂ | q.im = 0 ∧ p.side.sign * hR p p.side.sign ≤ p.side.sign * q.re}, ?_, ?_, ?_,
    fun q hq => hq.1, ⟨by simp, by simp⟩, ?_⟩
  · have hne : p.chart (pt (p.side.sign : ℂ)) ≠ pole := by
      rw [show pt (p.side.sign : ℂ) = realPt p.side.sign from rfl, hb₀]
      exact OnePoint.coe_ne_infty _
    have h := IGBlueprint.Lib.N4_5ZD.chart_tendsto hp hne
    rw [show pt (p.side.sign : ℂ) = realPt p.side.sign from rfl, hb₀] at h
    exact h
  · intro u hu v hv α β hα hβ hαβ
    refine ⟨by simp [hu.1, hv.1], ?_⟩
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    have e : p.side.sign * hR p p.side.sign =
        α * (p.side.sign * hR p p.side.sign) + β * (p.side.sign * hR p p.side.sign) := by
      rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hu.2 hα, mul_le_mul_of_nonneg_left hv.2 hβ]
  · exact (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
  · intro hB
    obtain ⟨R, hR'⟩ := hB.exists_norm_le
    have hyR := hR' ((hR p p.side.sign : ℝ) : ℂ) ⟨by simp, by simp⟩
    have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hyR
    set u : ℝ := hR p p.side.sign + p.side.sign * (R + 1)
    have hsu : p.side.sign * u = p.side.sign * hR p p.side.sign + (R + 1) := by
      simp only [u]; rw [mul_add, ← mul_assoc, sign_sq, one_mul]
    have hz := hR' (u : ℂ) ⟨by simp, by simp only [Complex.ofReal_re]; linarith⟩
    rw [Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [le_abs_sign p.side u]
  · intro s hs'
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨him, hge⟩
    have hts : (t : ℝ≥0∞) < closeTime a p := lt_of_le_of_lt (by exact_mod_cast ht.2) hs'
    have hfar : ∃ x₁ ∈ p.side.ray, p.side.sign * (a.η t).re < p.side.sign * hR p x₁ := by
      by_cases hne : p.exit = pole
      · have hopen : IsOpen ((((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 |(a.η t).re|)ᶜ) :=
          OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
        have hmem : pole ∈ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 |(a.η t).re|)ᶜ :=
          fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
        have hev := (tendsto_exit hp).eventually (hopen.mem_nhds (hne ▸ hmem))
        obtain ⟨x, hx, hx0⟩ := (hev.and (eventually_gt_atTop 0)).exists
        have hray := mul_mem_ray p.side hx0
        obtain ⟨h1, h2⟩ := base_pt hp hray
        refine ⟨p.side.sign * x, hray, ?_⟩
        rw [h1] at hx
        have hlt : |(a.η t).re| < |hR p (p.side.sign * x)| := by
          by_contra hle
          apply hx
          refine ⟨((hR p (p.side.sign * x) : ℝ) : ℂ), ?_, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          exact not_lt.1 hle
        rw [abs_of_ray h2] at hlt
        linarith [le_abs_sign p.side (a.η t).re]
      · obtain ⟨-, -, hlim⟩ := exit_real hp hne
        have hlt := hE hne t hts him (lt_of_lt_of_le hy₀' hge)
        have hev := (hlim.const_mul p.side.sign).eventually (lt_mem_nhds hlt)
        obtain ⟨x, hx, hx0⟩ := (hev.and (eventually_gt_atTop 0)).exists
        exact ⟨p.side.sign * x, mul_mem_ray p.side hx0, hx⟩
    obtain ⟨x₁, hx₁, hlt⟩ := hfar
    have hbase := mem_base hp hx₀ hx₁ hge hlt
    have htr : realPt (a.η t).re ∈ a.path.trace := by
      have h := IGBlueprint.Lib.N4_5Q.mem_finiteTrace hgen t
      have e : realPt (a.η t).re = pt (a.η t) := by
        show pt _ = pt _
        congr 1
        exact Complex.ext (by simp) (by simp [him])
      rw [e]; exact h
    exact Set.disjoint_left.1 hp.2.2.2.2.2.2.1 hbase htr

end Base

end IGBlueprint.Lib.N4_5ZE

namespace IGBlueprint.Lib.N4_5ZE

open IGBlueprint IGBlueprint.Lib.N4_5W

/-- **The flow data at the closing time**: `FlowData4` at `σ = closeTime a p` without the gap ray,
which `gap_ray` supplies. -/
def FlowData5 (k : ℝ) (w : Word) (a : Stage) (p : Pocket) : Prop :=
  ∃ r : ℝ≥0 → ℝ, Tendsto r (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime a p))
      atTop ∧
    (∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime a p), 0 < s ∧
      ∀ x : ℝ, |x| < r s → p.chart (pt x) ≠ pole ∧
        ((value (p.chart (pt x))).im ≤ 0 ∨ value (p.chart (pt x)) ∈ a.η '' Icc 0 s)) ∧
    ∃ e : Unit ⊕ (Fin w.left.length ⊕ Fin w.right.length) → EReal,
      (∀ j, Tendsto (fun s => ((lamF a p s * fjumps w (fun _ : Unit => a) () s j + muF a p s : ℝ) :
        EReal)) (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime a p)) (𝓝 (e j))) ∧
      IGBlueprint.Lib.N4_5Y.jset e ⊆ p.changes w ∧
      ∀ x ∉ p.changes w,
        IGBlueprint.Lib.N4_5Y.jstepSum (fconst k w) (fweights k w) e x = p.pocketHeights w k x

theorem flowData4_of_5 (k : ℝ) (w : Word) {a : Stage} {p : Pocket} (hp : p.ofChord a.path)
    (hgen : a.generated) (hE : RecAt a p) (h : FlowData5 k w a p) :
    IGBlueprint.Lib.N4_5ZD.FlowData4 k w a p (closeTime a p) := by
  obtain ⟨r, hr, hBL, e, he, hset, hval⟩ := h
  obtain ⟨x₀, hx₀, y, hφ, Q, hQc, hQcl, hQu, hQR, hyQ, hdis⟩ := gap_ray hp hgen hE
  have hlt : ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime a p),
      (s : ℝ≥0∞) < closeTime a p :=
    Filter.preimage_mem_comap self_mem_nhdsWithin
  exact ⟨r, hr, hBL, ⟨x₀, hx₀, y, hφ, Q, hQc, hQcl, hQu, hQR, hyQ,
    hlt.mono fun s hs => ⟨lt_life hp hgen hs, hdis s hs⟩⟩, e, he, hset, hval⟩

/-- **The frozen value from `FlowData5` at every eligible pocket.** -/
theorem frozenValue_of_flow5 (k : ℝ) (w : Word)
    (h : ∀ a : Stage, a.generated → a.toDrive.frozen w → SimpleStage a → a.W 0 = 0 →
        a.toDrive.transports w →
      a.life = ⊤ → ∀ p : Pocket, p.eligible w a.path → FlowData5 k w a p) :
    FrozenValue k w :=
  IGBlueprint.Lib.N4_5ZD.frozenValue_of_flow4 k w fun a ha hf hs hW0 htr hl p hp =>
    ⟨closeTime a p, by rw [hl]; exact le_top,
      flowData4_of_5 k w hp.1 ha (recAt_of_early hp.1 ha hs (early_of_top hp.1 ha hl))
        (h a ha hf hs hW0 htr hl p hp)⟩

end IGBlueprint.Lib.N4_5ZE
