import IGBlueprint.Lib.N10_7Quiet
import IGBlueprint.Lib.N10_7Test
import IGBlueprint.Lib.N10_7Second
import IGBlueprint.Lib.N10_7Stage
import IGBlueprint.Lib.N10_7Jumps
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.StageLaw

/-!
Node 10.7: a later stochastic piece of the first walk comes near the bottom end only with
exponentially small probability. The two places where the disk enters are the continuity of
the composed chart up to the boundary of the strip and the lower bound of the modulus at both
ends of the strip and on the side bank.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_7
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass IGBlueprint.Lib.CurveBorel InteractingSLE LQGMetric

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "QH" => QuantumZipper.H

/-- A successful test of the rational points gives a point of the trace mapped into `O`. -/
theorem exists_of_hit {O : Set Sph} {g : Sph → Sph} {c : Curve}
    (hg : ContinuousOn g (closure half)) (hc : c.trace ⊆ closure half)
    (h : Hit O g c) : ∃ z ∈ c.trace, g z ∈ O := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  obtain ⟨j, m, hmeet, hall⟩ := h
  obtain ⟨z, hz, hzb⟩ := not_disjoint_iff.1 hmeet
  refine ⟨z, hz, ?_⟩
  by_contra hzO
  have hzc := hc hz
  have hr0 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 hg z hzc _ hr0
  have hzq : z ∈ closure (range qHalf) := by
    have := closure_mono half_subset_closure_qHalf hzc
    rwa [closure_closure] at this
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 hzq _ (lt_min hδ hr0)
  have hib : qHalf i ∈ ball (qHalf j) (2/((m:ℝ)+1)) := by
    rw [mem_ball]
    have h3 := dist_triangle (qHalf i) z (qHalf j)
    rw [dist_comm (qHalf i) z] at h3
    have h4 := min_le_right δ (1/((m:ℝ)+1))
    have h5 : (2:ℝ)/((m:ℝ)+1) = 1/((m:ℝ)+1) + 1/((m:ℝ)+1) := by ring
    have h6 := mem_ball.1 hzb
    linarith
  apply hall i hib
  rw [mem_thickening_iff]
  refine ⟨g z, hzO, hcont (qHalf i) (subset_closure (qHalf_mem i)) ?_⟩
  rw [dist_comm]
  exact hi.trans_le (min_le_left _ _)

/-- The sampled path under the field of a word has the chordal law. -/
theorem pathAt_law {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} (hw : PassWordOK k s w)
    (hr : w.ready) : (w.field k).map (fun y => pathAt k w y) = chordal k w := by
  have h1 : (paired k w).map Prod.fst = chordal k w := N4_5ZT.paired_fst hk.1 hw.1
  have haem : AEMeasurable (fun p : Stage × HField => p.1.path) (coupled k w) :=
    measurable_fst.comp_aemeasurable (N4_5K.aem_pair hk.1 hw.1)
  have h2 : (coupled k w).map (fun p : Stage × HField => p.1.path) = chordal k w := by
    rw [← h1]; unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (N4_5K.aem_pair hk.1 hw.1)]
    rfl
  have h3 := N7_4.coupled_eq_map_sampleStage hk hr N42_1Sampler.sampler_sampleStage
  have h4 := N7_4.measurable_sampleStage_field N42_1Sampler.sampler_sampleStage k w
  rw [← h3] at haem h2
  rw [AEMeasurable.map_map_of_aemeasurable haem h4.aemeasurable] at h2
  rw [← h2]
  refine Measure.map_congr ?_
  filter_upwards [stage_end_ae hk hw hr] with y hy
  exact (pathAt_eq hy.1).symm

/-- A chart of the closed upper half plane into itself, finite at finite points. -/
structure NiceMap (g : Sph → Sph) : Prop where
  cont : ContinuousOn g (closure half)
  maps : MapsTo g (closure half) (closure half)
  finite : ∀ z : ℂ, 0 ≤ z.im → g (pt z) ≠ pole
  diff : DifferentiableOn ℂ (localCoord g) QH
  inj : InjOn (localCoord g) QH
  mapsH : MapsTo (localCoord g) QH QH
  pole_eq : g pole = pole

theorem mem_closure_half_pt {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half :=
  N4_5.pt_mem_closure_half hz

theorem im_nonneg_of_mem_closure_half {z : ℂ} (hz : pt z ∈ closure half) : 0 ≤ z.im := by
  have hcl : IsClosed (((↑) : ℂ → Sph) '' {w : ℂ | w.im < 0})ᶜ :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl
  have hsub : half ⊆ (((↑) : ℂ → Sph) '' {w : ℂ | w.im < 0})ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, hvw⟩
    have h1 : v = w := OnePoint.coe_injective hvw
    have h2 : 0 < w.im := hw
    have h3 : v.im < 0 := hv
    rw [h1] at h3
    linarith
  have h := closure_minimal hsub hcl hz
  by_contra hneg
  exact h ⟨z, not_le.1 hneg, rfl⟩

theorem NiceMap.value_im {g : Sph → Sph} (hg : NiceMap g) {z : ℂ} (hz : 0 ≤ z.im) :
    g (pt z) = pt (value (g (pt z))) ∧ 0 ≤ (value (g (pt z))).im := by
  obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (hg.finite z hz)
  have h1 : g (pt z) = pt v := hv.symm
  have h2 : value (g (pt z)) = v := by rw [h1]; rfl
  have h3 := hg.maps (mem_closure_half_pt hz)
  rw [h1] at h3
  refine ⟨by rw [h2]; exact h1, ?_⟩
  rw [h2]
  exact im_nonneg_of_mem_closure_half h3

theorem near_bottom_eq (d : ℝ) :
    End.bottom.near d = ((↑) : ℂ → Sph) '' ball (0:ℂ) (Real.exp (-d)) := by
  ext p
  have hdef : p ∈ End.bottom.near d ↔ p = pt 0 ∨ (p ≠ pole ∧ level p < -d) := Iff.rfl
  rw [hdef]
  constructor
  · rintro (h | ⟨hp, hl⟩)
    · exact ⟨0, mem_ball_self (Real.exp_pos _), h.symm⟩
    · obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hp
      subst hv
      refine ⟨v, ?_, rfl⟩
      rw [mem_ball_zero_iff]
      have h1 : Real.log ‖v‖ < -d := hl
      rcases eq_or_ne v 0 with h0 | h0
      · rw [h0, norm_zero]; exact Real.exp_pos _
      · exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).1 h1
  · rintro ⟨v, hv, rfl⟩
    rcases eq_or_ne v 0 with h0 | h0
    · left; rw [h0]; rfl
    · right
      refine ⟨OnePoint.coe_ne_infty v, ?_⟩
      show Real.log ‖v‖ < -d
      rw [mem_ball_zero_iff] at hv
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 hv

theorem isOpen_near_bottom (d : ℝ) : IsOpen (End.bottom.near d) := by
  rw [near_bottom_eq]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

/-- The incident pocket chart of a middle arc is such a map. -/
theorem niceMap_incident {M : Curve} (hM : Middle M) (s : Side) :
    NiceMap (incident M s.sign).chart := by
  have hfull := N7_3ActiveStep.full_ray_pocket_ext (c := M) (s := s) hM.2.1 hM.1
    (disjoint_middle_physicalRay hM s)
  have hq := hfull.2.1
  have hexit : (incident M s.sign).chart pole = pole := hfull.2.2.2.2.2.2.2
  set q := incident M s.sign
  have hchart := hq.2.2.2.2.1
  have hcont : ContinuousOn q.chart (closure half) := hchart.1.1.2
  have hbij := hchart.1.1.1.2.2.1
  have hinj : InjOn q.chart (closure half) := hchart.2
  have hqin : onSphere q.dom ⊆ half := (N6_6Region.dom_in hq).trans sdiff_subset
  have hqm : MapsTo q.chart half half := fun p hp => hqin (hbij.mapsTo hp)
  have hqcl : MapsTo q.chart (closure half) (closure half) := hqm.closure_of_continuousOn hcont
  have hfin : ∀ z : ℂ, 0 ≤ z.im → q.chart (pt z) ≠ pole := by
    intro z hz h
    have hpc : (pole : Sph) ∈ closure half := by
      have h1 := hqcl (mem_closure_half_pt hz)
      rwa [h] at h1
    have h2 := hinj (mem_closure_half_pt hz) hpc (h.trans hexit.symm)
    exact OnePoint.coe_ne_infty z h2
  have hin : ∀ w : ℂ, w ∈ QH → pt w ∈ half := fun w hw => ⟨w, hw, rfl⟩
  have hval : ∀ w : ℂ, w ∈ QH → q.chart (pt w) = pt (localCoord q.chart w) ∧
      localCoord q.chart w ∈ QH := by
    intro w hw
    have h1 := hqm (hin w hw)
    obtain ⟨v, hv, hvq⟩ := h1
    have h2 : localCoord q.chart w = v := by
      show value (q.chart (pt w)) = v
      rw [← hvq]; rfl
    refine ⟨by rw [h2]; exact hvq.symm, ?_⟩
    rw [h2]; exact hv
  refine ⟨hcont, hqcl, hfin, ?_, ?_, fun w hw => (hval w hw).2, hexit⟩
  · intro w hw
    have h1 := hchart.1.1.1.2.2.2.2 w (hin w hw) (hfin w (le_of_lt hw))
    exact h1.differentiableWithinAt
  · intro x hx y hy hxy
    have h1 : q.chart (pt x) = q.chart (pt y) := by
      rw [(hval x hx).1, (hval y hy).1, hxy]
    have h2 := hinj (mem_closure_half_pt (le_of_lt hx)) (mem_closure_half_pt (le_of_lt hy)) h1
    exact OnePoint.coe_injective h2

/-- The recorded chart of a running cursor is such a map. -/
theorem niceMap_record {k : ℝ} {s : Side} {u : Wall} {h0 : HField} {c : Cursor}
    (hg : CursorGeom k s u h0 c) (hnd : c.done = false) :
    NiceMap (fun z => if z ∈ closure half then c.chart z else pole) := by
  obtain ⟨_, _, _, hcont, hmaps, hdiff, hinj, himg, hpole, _⟩ := hg.chart_spec hnd
  set g : Sph → Sph := fun z => if z ∈ closure half then c.chart z else pole with hgdef
  have heq : EqOn g c.chart (closure half) := fun z hz => if_pos hz
  have hlc : EqOn (localCoord g) (localCoord c.chart) QH := by
    intro w hw
    show value (g (pt w)) = value (c.chart (pt w))
    rw [heq (mem_closure_half_pt (le_of_lt hw))]
  have hpc : (pole : Sph) ∈ closure half := by
    have h1 : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => mem_closure_half_pt hz
    have h2 : Tendsto (fun t : ℝ => pt ((t:ℂ) * Complex.I)) atTop (𝓝 pole) := by
      have h3 : Tendsto (fun t : ℝ => (t:ℂ) * Complex.I) atTop (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_abs_atTop_atTop.congr fun t => ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h4 : Tendsto ((↑) : ℂ → Sph) (coclosedCompact ℂ) (𝓝 pole) :=
        OnePoint.tendsto_coe_infty
      rw [coclosedCompact_eq_cocompact] at h4
      exact h4.comp h3
    refine isClosed_closure.mem_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact h1 _ (by simpa using ht)
  refine ⟨hcont.congr heq, fun z hz => ?_, fun z hz => ?_, hdiff.congr hlc, ?_, ?_, ?_⟩
  · rw [heq hz]; exact hmaps hz
  · rw [heq (mem_closure_half_pt hz)]; exact hg.finite_on_cl hnd z hz
  · intro x hx y hy hxy
    rw [hlc hx, hlc hy] at hxy
    exact hinj hx hy hxy
  · intro w hw
    rw [hlc hw]
    have h1 : localCoord c.chart w ∈ localCoord c.chart '' QH := mem_image_of_mem _ hw
    rw [himg] at h1
    exact h1.1
  · rw [heq hpc]; exact hpole

/-- The one stage bound: the path of a word with labels meets the preimage of a small disk
about the bottom end with exponentially small probability. -/
theorem stage_near_le {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} {K c : ℝ}
    (hb : ∀ (F : ℂ → ℂ) (U : Set ℂ) (t : Side) (h D : ℝ),
      DifferentiableOn ℂ F Sopen → InjOn F Sopen → MapsTo F Sopen Sopen →
      ContinuousOn F Sclosed → IsOpen U → U ⊆ Sopen →
      (∀ z ∈ closure U, z ∈ Sopen → z ∉ U → h + D ≤ (F z).re) →
      (∀ z ∈ closure U, z.im = bankCoord t.opp → h + D ≤ (F z).re) →
      (∃ B : ℝ, ∀ z ∈ closure U, B < |z.re| → h + D ≤ (F z).re) →
      (∀ x ∈ closure U, x.im = bankCoord t → (F x).re ≤ h + D / 2 →
        ∀ z ∈ Ico 0 (2 * Real.exp x.re), -2 < w.cum t z) →
      (chordal k w).real {γ | enters γ {z ∈ closure U | (F z).re ≤ h}}
        ≤ K * Real.exp (-c * D))
    (hw : PassWordOK k s w) (hr : w.ready) {g q : Sph → Sph} (hg : NiceMap g) (hq : NiceMap q)
    {d : ℝ} (hd : 2 * Real.log 2 < d)
    (hroot : ∀ x : ℝ, x = 0 ∨ x ∈ s.ray → ∃ z : ℝ, q (g (pt x)) = realPt z ∧ 1 ≤ |z|)
    {O : Set Sph} (hO : ∀ x ∈ closure half, (x ∈ O ↔ q x ∈ End.bottom.near d)) :
    (w.field k) {y | Hit O g (pathAt k w y)}
      ≤ ENNReal.ofReal (K * Real.exp (-c * (d/2 - Real.log 2))) := by
  set φ : ℂ → ℂ := fun z => value (q (g (pt z))) with hφ
  set e : ℂ := (Real.exp (-d) : ℂ) * Complex.I with he
  set F : ℂ → ℂ := fun ζ => Complex.log (φ (Complex.exp ζ) + e) with hF
  have hd0 : 0 < d := lt_trans (by positivity) hd
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- the composed chart on the closed half plane
  have hgq : ∀ z : ℂ, 0 ≤ z.im → q (g (pt z)) = pt (φ z) ∧ 0 ≤ (φ z).im := by
    intro z hz
    have h1 := hg.value_im hz
    have h2 := hq.value_im h1.2
    have h3 : q (g (pt z)) = q (pt (value (g (pt z)))) := by rw [← h1.1]
    refine ⟨?_, ?_⟩
    · show q (g (pt z)) = pt (value (q (g (pt z))))
      rw [h3]; exact h2.1
    · show 0 ≤ (value (q (g (pt z)))).im
      rw [h3]; exact h2.2
  have heim : e.im = Real.exp (-d) := by
    simp only [he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hpos : ∀ z : ℂ, 0 ≤ z.im → 0 < (φ z + e).im := by
    intro z hz
    rw [Complex.add_im, heim]
    have := (hgq z hz).2
    have := Real.exp_pos (-d)
    linarith
  have hne : ∀ z : ℂ, 0 ≤ z.im → φ z + e ≠ 0 := by
    intro z hz h
    have := hpos z hz
    rw [h] at this
    simp at this
  have hexp : ∀ ζ ∈ Sclosed, 0 ≤ (Complex.exp ζ).im := by
    intro ζ hζ
    rw [Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hζ.1 hζ.2)
  have hexpo : ∀ ζ ∈ Sopen, Complex.exp ζ ∈ QH := by
    intro ζ hζ
    show 0 < (Complex.exp ζ).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hζ.1 hζ.2)
  have hsub : Sopen ⊆ Sclosed := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hSo : IsOpen Sopen :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hcomp : ∀ ζ ∈ Sopen, φ (Complex.exp ζ)
      = localCoord q (localCoord g (Complex.exp ζ)) := by
    intro ζ hζ
    have h1 := hg.value_im (le_of_lt (hexpo ζ hζ) : 0 ≤ (Complex.exp ζ).im)
    show value (q (g (pt (Complex.exp ζ)))) = value (q (pt (value (g (pt (Complex.exp ζ))))))
    rw [← h1.1]
  have hFre : ∀ ζ, (F ζ).re = Real.log ‖φ (Complex.exp ζ) + e‖ := fun ζ => Complex.log_re _
  have hnorm : ∀ z : ℂ, 0 ≤ z.im → ‖φ z‖ ≤ ‖φ z + e‖ := by
    intro z hz
    have h1 := (hgq z hz).2
    have h2 : Complex.normSq (φ z) ≤ Complex.normSq (φ z + e) := by
      rw [Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im, heim]
      have h3 : e.re = 0 := by
        simp only [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        ring
      rw [h3, add_zero]
      have := (Real.exp_pos (-d)).le
      nlinarith
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h2
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2
  -- regularity of the logarithm
  have hFd : DifferentiableOn ℂ F Sopen := by
    have h1 : DifferentiableOn ℂ (fun ζ => localCoord q (localCoord g (Complex.exp ζ)) + e)
        Sopen :=
      (hq.diff.comp (hg.diff.comp Complex.differentiable_exp.differentiableOn
        (fun ζ hζ => hexpo ζ hζ)) (fun ζ hζ => hg.mapsH (hexpo ζ hζ))).add_const e
    have h2 : DifferentiableOn ℂ (fun ζ => φ (Complex.exp ζ) + e) Sopen :=
      h1.congr fun ζ hζ => by rw [hcomp ζ hζ]
    exact h2.clog fun ζ hζ => Or.inr (ne_of_gt (hpos _ (hexp ζ (hsub hζ))))
  have hFi : InjOn F Sopen := by
    intro x hx y hy hxy
    have h1 : φ (Complex.exp x) + e = φ (Complex.exp y) + e := by
      have h2 := congrArg Complex.exp hxy
      rwa [Complex.exp_log (hne _ (hexp x (hsub hx))),
        Complex.exp_log (hne _ (hexp y (hsub hy)))] at h2
    have h3 := add_right_cancel h1
    rw [hcomp x hx, hcomp y hy] at h3
    have h4 := hq.inj (hg.mapsH (hexpo x hx)) (hg.mapsH (hexpo y hy)) h3
    have h5 := hg.inj (hexpo x hx) (hexpo y hy) h4
    have hπ := Real.pi_pos
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hx.1]) hx.2.le
      (by linarith [hy.1]) hy.2.le h5
  have hFm : MapsTo F Sopen Sopen := by
    intro ζ hζ
    have h1 := hpos _ (hexp ζ (hsub hζ))
    have h2 : (F ζ).im = Complex.arg (φ (Complex.exp ζ) + e) := Complex.log_im _
    refine ⟨?_, ?_⟩
    · rw [h2]
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun h => ?_
      exact h1.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    · rw [h2]
      exact lt_of_le_of_ne (Complex.arg_le_pi _) fun h => h1.ne' (Complex.arg_eq_pi_iff.1 h).2
  -- continuity of the composed chart up to the boundary of the half plane
  have hφc : ContinuousOn φ {z : ℂ | 0 ≤ z.im} := by
    have h1 : ContinuousOn (fun z : ℂ => q (g (pt z))) {z : ℂ | 0 ≤ z.im} :=
      (hq.cont.comp hg.cont hg.maps).comp OnePoint.continuous_coe.continuousOn
        fun z hz => mem_closure_half_pt hz
    intro z hz
    have h2 : q (g (pt z)) ≠ pole := by
      rw [(hgq z hz).1]; exact OnePoint.coe_ne_infty _
    have h3 : ContinuousWithinAt (fun z : ℂ => q (g (pt z))) {z : ℂ | 0 ≤ z.im} z := h1 z hz
    exact ContinuousAt.comp_continuousWithinAt (g := value)
      (f := fun z : ℂ => q (g (pt z))) (N4_5.continuousAt_value h2) h3
  have hFc : ContinuousOn F Sclosed := by
    have h1 : ContinuousOn (fun ζ => φ (Complex.exp ζ) + e) Sclosed :=
      (hφc.comp Complex.continuous_exp.continuousOn hexp).add continuousOn_const
    exact h1.clog fun ζ hζ => Or.inr (ne_of_gt (hpos _ (hexp ζ hζ)))
  set U : Set ℂ := {z ∈ Sopen | (F z).re < -(d/2)} with hU
  have hUo : IsOpen U :=
    (Complex.continuous_re.comp_continuousOn hFd.continuousOn).isOpen_inter_preimage hSo
      isOpen_Iio
  have hUsub : U ⊆ Sopen := fun z hz => hz.1
  have hScl : IsClosed Sclosed :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)
  have hUcl : closure U ⊆ Sclosed := closure_minimal (hUsub.trans hsub) hScl
  have hsum : -d + Real.log 2 + (d/2 - Real.log 2) = -(d/2) := by ring
  -- lower bounds: at both ends of the strip and on the side bank
  have hlow : ∀ z : ℂ, 0 ≤ z.im → Real.exp (-(d/2)) ≤ ‖φ z‖ →
      -(d/2) ≤ Real.log ‖φ z + e‖ := by
    intro z hz h
    have h1 := h.trans (hnorm z hz)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hexpd : Real.exp (-(d/2)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have h0big : 1 ≤ ‖φ 0‖ := by
    obtain ⟨z, hz, hz1⟩ := hroot 0 (Or.inl rfl)
    have h1 : φ 0 = (z : ℂ) := by
      show value (q (g (pt 0))) = (z : ℂ)
      have h2 : (pt ((0:ℝ):ℂ) : Sph) = pt 0 := by rw [Complex.ofReal_zero]
      rw [← h2, hz]; rfl
    rw [h1, Complex.norm_real, Real.norm_eq_abs]; exact hz1
  have hnear0 : ∃ δ > 0, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < δ → Real.exp (-(d/2)) ≤ ‖φ z‖ := by
    have h1 := hφc 0 (by simp)
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousWithinAt_iff.1 h1 (1 - Real.exp (-(d/2)))
      (by linarith)
    refine ⟨δ, hδ, fun z hz hzδ => ?_⟩
    have h3 := h2 (x := z) hz (by rwa [dist_zero_right])
    rw [dist_eq_norm] at h3
    have h4 := norm_sub_norm_le (φ 0) (φ z)
    rw [norm_sub_rev] at h4
    linarith
  have hfar : ∃ R > 0, ∀ z : ℂ, 0 ≤ z.im → R < ‖z‖ → Real.exp (-(d/2)) ≤ ‖φ z‖ := by
    set N : Set Sph := (((↑) : ℂ → Sph) '' closedBall (0:ℂ) 1)ᶜ with hN
    have hNo : IsOpen N := ((isCompact_closedBall (0:ℂ) 1).image
      OnePoint.continuous_coe).isClosed.isOpen_compl
    have hNp : (pole : Sph) ∈ N := by
      rintro ⟨v, _, hv⟩
      exact OnePoint.coe_ne_infty v hv
    have hpc : (pole : Sph) ∈ closure half := by
      have h2 : Tendsto (fun t : ℝ => pt ((t:ℂ) * Complex.I)) atTop (𝓝 pole) := by
        have h3 : Tendsto (fun t : ℝ => (t:ℂ) * Complex.I) atTop (cocompact ℂ) := by
          rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_abs_atTop_atTop.congr fun t => ?_
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h4 : Tendsto ((↑) : ℂ → Sph) (coclosedCompact ℂ) (𝓝 pole) :=
          OnePoint.tendsto_coe_infty
        rw [coclosedCompact_eq_cocompact] at h4
        exact h4.comp h3
      refine isClosed_closure.mem_of_tendsto h2 ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact mem_closure_half_pt (by simpa using ht)
    have h1 : ContinuousWithinAt (fun x => q (g x)) (closure half) pole :=
      (hq.cont.comp hg.cont hg.maps) pole hpc
    have h2 : (fun x => q (g x)) pole = pole := by
      show q (g pole) = pole
      rw [hg.pole_eq, hq.pole_eq]
    have h3 : ∀ᶠ x in 𝓝[closure half] pole, q (g x) ∈ N := by
      have h4 := h1
      unfold ContinuousWithinAt at h4
      rw [h2] at h4
      exact h4 (hNo.mem_nhds hNp)
    rw [eventually_nhdsWithin_iff] at h3
    have h5 : ∀ᶠ z in cocompact ℂ, pt z ∈ closure half → q (g (pt z)) ∈ N := by
      have h4 : Tendsto ((↑) : ℂ → Sph) (coclosedCompact ℂ) (𝓝 pole) :=
        OnePoint.tendsto_coe_infty
      rw [coclosedCompact_eq_cocompact] at h4
      exact h4.eventually h3
    obtain ⟨C, hC, hCs⟩ := Filter.mem_cocompact.1 h5
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0:ℂ)
    refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z hz hzR => ?_⟩
    have hzC : z ∈ Cᶜ := fun h => by
      have h6 := hR h
      rw [mem_closedBall_zero_iff] at h6
      exact absurd (h6.trans (le_max_left R 1)) (not_le.2 hzR)
    have h7 := hCs hzC (mem_closure_half_pt hz)
    rw [(hgq z hz).1] at h7
    have h8 : 1 < ‖φ z‖ := by
      by_contra h9
      exact h7 ⟨φ z, mem_closedBall_zero_iff.2 (not_lt.1 h9), rfl⟩
    linarith
  -- apply the one bank test
  have hbound := hb F U s.opp (-d + Real.log 2) (d/2 - Real.log 2) hFd hFi hFm hFc hUo hUsub
    (by
      intro z _ hz hzU
      rw [hsum]
      exact not_lt.1 fun h => hzU ⟨hz, h⟩)
    (by
      intro z hz hzim
      rw [hsum, hFre]
      have hzc := hUcl hz
      have hopp : s.opp.opp = s := by cases s <;> rfl
      rw [hopp] at hzim
      set x : ℝ := s.sign * Real.exp z.re with hx
      have hxz : Complex.exp z = (x : ℂ) := by
        have h1 : Complex.exp z = (Real.exp z.re : ℂ) * Complex.exp ((z.im : ℂ) * Complex.I) := by
          conv_lhs => rw [← Complex.re_add_im z]
          rw [Complex.exp_add, ← Complex.ofReal_exp]
        rw [h1, hzim, hx]
        cases s
        · have h2 : bankCoord Side.left = π := rfl
          have h3 : Side.sign Side.left = -1 := rfl
          rw [h2, h3, Complex.exp_pi_mul_I]
          push_cast; ring
        · have h2 : bankCoord Side.right = 0 := rfl
          have h3 : Side.sign Side.right = 1 := rfl
          rw [h2, h3]
          simp
      have hxray : x ∈ s.ray := by
        show 0 < s.sign * x
        have h1 : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
        rw [hx, ← mul_assoc, h1, one_mul]
        exact Real.exp_pos _
      obtain ⟨y, hy, hy1⟩ := hroot x (Or.inr hxray)
      have h1 : φ (Complex.exp z) = (y : ℂ) := by
        show value (q (g (pt (Complex.exp z)))) = (y : ℂ)
        rw [hxz, hy]; rfl
      refine hlow _ (hexp z hzc) ?_
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
      linarith)
    (by
      obtain ⟨δ, hδ, hn⟩ := hnear0
      obtain ⟨R, hR, hf⟩ := hfar
      refine ⟨max (-Real.log δ) (Real.log R), fun z hz hzB => ?_⟩
      rw [hsum, hFre]
      have hzc := hUcl hz
      refine hlow _ (hexp z hzc) ?_
      rcases lt_abs.1 hzB with h | h
      · refine hf _ (hexp z hzc) ?_
        rw [Complex.norm_exp]
        exact (Real.log_lt_iff_lt_exp hR).1 (lt_of_le_of_lt (le_max_right _ _) h)
      · refine hn _ (hexp z hzc) ?_
        rw [Complex.norm_exp]
        have h1 : z.re < Real.log δ := by
          have := le_max_left (-Real.log δ) (Real.log R)
          linarith
        exact (Real.lt_log_iff_exp_lt hδ).1 h1)
    (by
      intro x _ _ _ z hz
      have h1 := hw.2 z hz.1
      have h2 : -2 < avoid k := by
        unfold avoid; linarith [hk.1]
      exact lt_of_lt_of_le h2 h1)
  -- the event is contained in the event of the test
  set E : Set Curve := {γ | enters γ {z ∈ closure U | (F z).re ≤ -d + Real.log 2}} with hE
  have hsubE : ∀ᵐ y ∂w.field k, Hit O g (pathAt k w y) → pathAt k w y ∈ E := by
    filter_upwards [stage_end_ae hk hw hr] with y hy hit
    have hpath := pathAt_eq hy.1
    have htr : (pathAt k w y).trace ⊆ closure half := hpath ▸ path_in_closure_half hy.1
    obtain ⟨z, hz, hzO⟩ := exists_of_hit hg.cont htr hit
    have hzc := htr hz
    have hnear : q (g z) ∈ End.bottom.near d := (hO _ (hg.maps hzc)).1 hzO
    rw [near_bottom_eq] at hnear
    obtain ⟨v, hv, hvq⟩ := hnear
    rw [mem_ball_zero_iff] at hv
    have hzp : z ≠ pole := by
      rintro rfl
      rw [hg.pole_eq, hq.pole_eq] at hvq
      exact OnePoint.coe_ne_infty v hvq
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hzp
    subst ha
    have haim : 0 ≤ a.im := im_nonneg_of_mem_closure_half hzc
    have hva : φ a = v := by
      show value (q (g (pt a))) = v
      rw [show (pt a : Sph) = (a : Sph) from rfl, ← hvq]; rfl
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [hva] at h0big
      have : Real.exp (-d) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      linarith
    set ζ : ℂ := Complex.log a with hζ
    have hexpζ : Complex.exp ζ = a := Complex.exp_log ha0
    have hζS : ζ ∈ Sclosed := by
      refine ⟨?_, ?_⟩
      · rw [hζ, Complex.log_im]; exact Complex.arg_nonneg_iff.2 haim
      · rw [hζ, Complex.log_im]; exact Complex.arg_le_pi _
    have hre : (F ζ).re < -d + Real.log 2 := by
      rw [hFre, hexpζ]
      have h1 : ‖φ a + e‖ < 2 * Real.exp (-d) := by
        have h2 : ‖e‖ = Real.exp (-d) := by
          rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
        have h3 := norm_add_le (φ a) e
        rw [h2, hva] at h3
        rw [hva]
        linarith
      have h4 : 0 < ‖φ a + e‖ := norm_pos_iff.2 (hne a haim)
      have h5 := Real.log_lt_log h4 h1
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h5
      linarith
    have hζU : ζ ∈ closure U := by
      have hcl : ζ ∈ closure Sopen := by
        have h1 : Sopen = Set.univ ×ℂ Ioo 0 π := by
          ext z; simp [Sopen, Complex.mem_reProdIm]
        rw [h1, Complex.closure_reProdIm, closure_univ, closure_Ioo Real.pi_pos.ne]
        exact ⟨mem_univ _, hζS.1, hζS.2⟩
      have hlt : (F ζ).re < -(d/2) := by linarith
      have h2 : ∀ᶠ z in 𝓝[Sclosed] ζ, (F z).re < -(d/2) :=
        ((Complex.continuous_re.comp_continuousOn hFc) ζ hζS).eventually_lt_const hlt
      have h3 : ∀ᶠ z in 𝓝[Sopen] ζ, z ∈ U := by
        filter_upwards [nhdsWithin_mono ζ hsub h2, self_mem_nhdsWithin] with z hz hzS
        exact ⟨hzS, hz⟩
      have : (𝓝[Sopen] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      exact mem_closure_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) h3
    refine ⟨ζ, ⟨hζS, ?_⟩, hζU, hre.le⟩
    show pt (Complex.exp ζ) ∈ (pathAt k w y).trace
    rw [hexpζ]
    exact hz
  have haem : AEMeasurable (fun y => pathAt k w y) (w.field k) :=
    ((measurable_pathAt k).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hle : (w.field k) {y | Hit O g (pathAt k w y)} ≤ chordal k w E := by
    refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply haem E) |>.trans_eq ?_
    · filter_upwards [hsubE] with y hy using hy
    · rw [pathAt_law hk hw hr]
  haveI : IsProbabilityMeasure (chordal k w) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  refine hle.trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hbound

/-- Moving the positions of a wall without changing its increments keeps its values. -/
theorem range_val_subset {u v : Wall} (hu : u.valid) (hv : v.valid) (hb : v.bottom = u.bottom)
    (hd : v.steps.map Prod.snd = u.steps.map Prod.snd) : range v.val ⊆ range u.val := by
  rintro _ ⟨x, rfl⟩
  have hlen : v.steps.length = u.steps.length := by
    have := congrArg List.length hd
    simpa using this
  have hdiff : ∀ i : v.Idx, v.diff i = u.diff (finCongr hlen i) := by
    intro i
    have h1 : (v.steps.map Prod.snd)[(i:ℕ)]? = (u.steps.map Prod.snd)[(i:ℕ)]? := by rw [hd]
    have hi : (i:ℕ) < u.steps.length := hlen ▸ i.2
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.2,
      List.getElem?_eq_getElem hi] at h1
    exact Option.some.inj h1
  have key : ∃ y, ∀ i : v.Idx, (u.pos (finCongr hlen i) ≤ y ↔ v.pos i ≤ x) := by
    set S : Finset v.Idx := Finset.univ.filter fun i => v.pos i ≤ x with hS
    by_cases hne : S.Nonempty
    · have hMx : v.pos (S.max' hne) ≤ x := (Finset.mem_filter.1 (S.max'_mem hne)).2
      refine ⟨u.pos (finCongr hlen (S.max' hne)), fun i => ?_⟩
      rw [hu.1.le_iff_le]
      constructor
      · intro h
        have h' : i ≤ S.max' hne := h
        exact le_trans (hv.1.monotone h') hMx
      · intro h
        have h' : i ≤ S.max' hne := S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        exact h'
    · refine ⟨0, fun i => ⟨fun h => absurd h (not_le.2 (hu.2 _)), fun h => ?_⟩⟩
      exact absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩ hne
  obtain ⟨y, hy⟩ := key
  refine ⟨y, ?_⟩
  unfold Wall.val
  rw [hb]
  congr 1
  refine (Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_).symm
  rw [hdiff i]
  exact if_congr (hy i).symm rfl rfl

/-- **Later stochastic pieces of the first walk stay away from the bottom end.** -/
theorem later_bound {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ r d, Input107 k s .bottom u r d →
      r.law {h | ¬ ∀ m, 0 < m → r.stochastic h (false, m) →
        Disjoint (r.piece h (false, m)).trace (End.bottom.near d)}
        ≤ ENNReal.ofReal (cost107 A a d) := by
  obtain ⟨K, c, hK, hc, hb⟩ := labelled_one_bank hk (finite_walkLabels k u)
  set N : ℕ := u.steps.length + 3 with hN
  set T : ℝ := Real.exp (c * Real.log 2) with hT
  have hT0 : 0 < T := Real.exp_pos _
  refine ⟨N * K * T + T, c/2, by positivity, by positivity, fun r d hI => ?_⟩
  have hI' := hI
  obtain ⟨hrk, hrs, huv, hbot, hsteps, hfree, hM, hd0⟩ := hI
  have hk' : ordinary r.k := hrk ▸ hk
  have hv : (r.u.inSide r.disk).valid := N7_3.valid_inSide_of_middle huv hM
  have hfree' : ∀ i, 1 ≤ r.u.pos i := fun i => by simpa [End.markFree] using hfree i
  obtain ⟨_, hP, _⟩ := IGBlueprint.Lib.N7_3.n7_3_strict r.k r.s (r.u.inSide r.disk) hk' hv
  have : IsProbabilityMeasure r.law := hP
  have hexpT : Real.exp (-c * (d/2 - Real.log 2)) = T * Real.exp (-(c/2) * d) := by
    rw [hT, ← Real.exp_add]; congr 1; ring
  unfold cost107
  rcases le_or_gt d (2 * Real.log 2) with hsmall | hbig
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : (1:ℝ) ≤ T * Real.exp (-(c/2) * d) := by
      rw [hT, ← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith
    have h2 : (0:ℝ) ≤ N * K * T * Real.exp (-(c/2) * d) := by positivity
    nlinarith
  have hlabels : walkLabels k (r.u.inSide r.disk) ⊆ walkLabels k u := by
    have hsteps' : (r.u.inSide r.disk).steps.map Prod.snd = u.steps.map Prod.snd := by
      rw [← hsteps]
      simp [Wall.inSide, List.map_map, Function.comp_def]
    have hb' : (r.u.inSide r.disk).bottom = u.bottom := hbot
    have h1 : wallValues (r.u.inSide r.disk) ⊆ wallValues u :=
      insert_subset_insert (range_val_subset hu hv hb' hsteps')
    unfold walkLabels
    dsimp only
    gcongr
  set O₀ : Set Sph := r.disk.chart ⁻¹' End.bottom.near d with hO₀
  have hnice : NiceMap r.disk.chart := niceMap_incident hM r.s
  obtain ⟨O, hO, hOeq⟩ := (_root_.continuousOn_iff'.1 hnice.cont) _ (isOpen_near_bottom d)
  have hOiff : ∀ x ∈ closure half, (x ∈ O ↔ r.disk.chart x ∈ End.bottom.near d) := by
    intro x hx
    constructor
    · intro h
      have h1 : x ∈ O ∩ closure half := ⟨h, hx⟩
      rw [← hOeq] at h1
      exact h1.1
    · intro h
      have h1 : x ∈ r.disk.chart ⁻¹' End.bottom.near d ∩ closure half := ⟨h, hx⟩
      rw [hOeq] at h1
      exact h1.1
  set G : ℕ → Set LaunchData := fun m => {p | p.2.2.ready ∧ PassWordOK r.k r.s p.2.2 ∧
    (∀ z : ℝ, 0 ≤ z → ∀ e : Side, p.2.2.cum e z ∈ walkLabels k u) ∧
    NiceMap (p.2.1 m).2.2.2 ∧
    (∀ x : ℝ, x = 0 ∨ x ∈ r.s.ray →
      ∃ z : ℝ, r.disk.chart ((p.2.1 m).2.2.2 (pt x)) = realPt z ∧ 1 ≤ |z|)} with hG
  set q : ℝ≥0∞ := ENNReal.ofReal (K * Real.exp (-c * (d/2 - Real.log 2))) with hq
  set E : ℕ → Set HField := fun m => {h | r.stochastic h (false, m) ∧
    ((((), (r.up h).history m, ((r.up h).cursor m).w) : LaunchData) ∈ G m) ∧
    ∃ z ∈ (r.stage h (false, m)).path.trace, ((r.up h).cursor m).chart z ∈ O} with hE
  have hEq : ∀ m, r.law (E m) ≤ q := by
    intro m
    refine launch_stage_le r hk' hv m hO (G m) q fun p hp => ?_
    obtain ⟨hready, hok, hlab, hg, hroot⟩ := hp
    have hok' : PassWordOK k r.s p.2.2 := hrk ▸ hok
    have hbw := hb p.2.2 hready (fun z hz => hlab z hz .left) (fun z hz => hlab z hz .right)
    rw [hrk]
    exact stage_near_le hk hbw hok' hready hg hnice hbig hroot hOiff
  have hsub : ∀ᵐ h ∂r.law, (¬ ∀ m, 0 < m → r.stochastic h (false, m) →
      Disjoint (r.piece h (false, m)).trace (End.bottom.near d)) →
      h ∈ ⋃ m ∈ Finset.range N, E m := by
    have hlabs : ∀ᵐ h ∂r.law, ∀ n z, 0 ≤ z → ∀ e : Side,
        ((r.up h).cursor n).w.cum e z ∈ walkLabels k (r.u.inSide r.disk) := by
      have h1 := walks_labelled hk' r.s hv
      have h2 : ∀ᵐ h ∂r.law, ∀ n z, 0 ≤ z → ∀ e : Side,
          ((r.up h).cursor n).w.cum e z ∈ walkLabels r.k (r.u.inSide r.disk) ∧
          ((r.up h).down.cursor n).w.cum e z ∈ walkLabels r.k (r.u.inSide r.disk) := h1
      filter_upwards [h2] with h hh n z hz e
      exact hrk ▸ (hh n z hz e).1
    filter_upwards [walkFacts_ae r hk' hv, used_index_lt hk hI', hlabs,
      root_far r hk' hv hM hfree'] with h hf hidx hlab hroot hbad
    push_neg at hbad
    obtain ⟨m, hm, hst, hmeet⟩ := hbad
    have hnm : m < (r.up h).length := hst.1
    have hready : ((r.up h).cursor m).w.ready := hst.2
    have hnd := running_of_lt_length (r.up h) hnm
    have hgen := hf.up_gen m hnd hready
    have hmN : m < N := hidx (false, m) hst.1
    have hrec : ((r.up h).history m m).2.2.2 =
        fun z => if z ∈ closure half then ((r.up h).cursor m).chart z else pole := by
      simp only [Pass.history, min_self, Cursor.record]
    obtain ⟨y, hy, hynear⟩ := not_disjoint_iff.1 hmeet
    rw [stochastic_piece_trace hM hf hst] at hy
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
    have hzc : z ∈ closure half := path_in_closure_half hgen hz
    obtain ⟨_, _, _, _, hmaps, _⟩ := (hf.up_geom m).chart_spec hnd
    refine mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hmN, hst, ?_, z, hz, ?_⟩
    · refine ⟨hready, (hf.up_geom m).word_ok, fun x hx e => hlabels (hlab m x hx e), ?_, ?_⟩
      · show NiceMap ((r.up h).history m m).2.2.2
        rw [hrec]
        exact niceMap_record (hf.up_geom m) hnd
      · intro x hx
        show ∃ w : ℝ, r.disk.chart (((r.up h).history m m).2.2.2 (pt x)) = realPt w ∧ 1 ≤ |w|
        rw [hrec]
        dsimp only
        rw [if_pos (mem_closure_half_pt (by simp : (0:ℝ) ≤ ((x:ℂ)).im))]
        exact hroot m hm hnd x hx
    · exact (hOiff _ (hmaps hzc)).2 hynear
  calc r.law {h | ¬ ∀ m, 0 < m → r.stochastic h (false, m) →
        Disjoint (r.piece h (false, m)).trace (End.bottom.near d)}
      ≤ r.law (⋃ m ∈ Finset.range N, E m) := measure_mono_ae hsub
    _ ≤ ∑ m ∈ Finset.range N, r.law (E m) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _m ∈ Finset.range N, q := Finset.sum_le_sum fun m _ => hEq m
    _ = ENNReal.ofReal (N * (K * Real.exp (-c * (d/2 - Real.log 2)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((N * K * T + T) * Real.exp (-(c/2) * d)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hexpT]
        have h1 : 0 ≤ T * Real.exp (-(c/2) * d) := by positivity
        nlinarith

end IGBlueprint.Lib.N10_7
