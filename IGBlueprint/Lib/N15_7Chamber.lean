import IGBlueprint.Lib.N15_5LeftFree
import IGBlueprint.Lib.N15_3Pole
import IGBlueprint.Lib.N15_3Tip
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N9_8U
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N6_6Region
import IGBlueprint.Lib.N4_5D
import InteractingSLE.Spec.Supplement.SBFrontier

/-!
# Node 15.7 (board draft): deterministic protected gap chamber (`freeArc_of_avoid_arc`)

Given `R` with `FreeLeft R ∧ overOne R` (incident left pocket `D₀ = incident R (-1)`, incident
right excursion `J = incident R 1` with `J.entry ∈ realPt '' Ioo 0 1`, `J.exit ∈ realPt '' Ioi 1`),
and `L₀` simple half-plane chord missing the preimage `[x₁, x₂] ⊆ (0, ∞)` of `(J.arc R).trace`
under `D₀.chart` while visiting `(0, x₁)` and `(x₂, ∞)`, constructs `C : Chamber` with:
  `C.gap (L₀.map D₀.chart) R ∧ (J.arc R).trace ⊆ (R.between C.leave C.enter).openTrace ∧
   Disjoint (J.arc R).trace (L₀.map D₀.chart).trace`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_5 IGBlueprint.Lib.N3_2

/-- A continuous injective function on `(0, 1)` taking positive values and tending to `0` at `0⁺`
is strictly increasing. -/
private theorem strictMonoOn_Ioo_of_tendsto_zero {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioo 0 1)) (hi : InjOn f (Ioo 0 1))
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t) (ht0 : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    StrictMonoOn f (Ioo 0 1) := by
  intro a ha b hb hab
  by_contra hle
  push_neg at hle
  have hlt : f b < f a := hle.lt_of_ne fun h => hab.ne (hi ha hb h.symm)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f a := ht0 (Iio_mem_nhds (hpos a ha))
  obtain ⟨c, hc_lt, hcI⟩ := (hev.and (Ioo_mem_nhdsGT ha.1)).exists
  have hc_mem : c ∈ Ioo (0 : ℝ) 1 := ⟨hcI.1, hcI.2.trans ha.2⟩
  rcases le_total (f c) (f b) with hcb | hbc
  · have hsub : Icc c a ⊆ Ioo 0 1 := fun t ht => ⟨hcI.1.trans_le ht.1, ht.2.trans_lt ha.2⟩
    obtain ⟨d, hd, hfd⟩ := intermediate_value_Icc hcI.2.le (hc.mono hsub) ⟨hcb, hlt.le⟩
    have hdb : d ≠ b := ne_of_lt (hd.2.trans_lt hab)
    exact hdb (hi (hsub hd) hb hfd)
  · have hsub : Icc a b ⊆ Ioo 0 1 := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    obtain ⟨e, he, hfe⟩ := intermediate_value_Icc' hab.le (hc.mono hsub) ⟨hbc, hc_lt.le⟩
    have hce : c ≠ e := ne_of_lt (hcI.2.trans_le he.1)
    exact hce (hi hc_mem (hsub he) hfe.symm)

/-- `exchange` (`z ↦ -1/z`) is a `StripChart` of `half` swapping `pt 0` and `pole`. -/
theorem stripChart_exchange : StripChart exchange half pole (pt 0) := by
  have him : ∀ z : ℂ, 0 < z.im → 0 < (-z⁻¹).im := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
    simp only [Complex.neg_im, Complex.inv_im, neg_neg]
    simpa [neg_div] using div_pos hz hns
  have hmaps : MapsTo exchange half half := by
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := fun h => by
      have him : 0 < z.im := hz
      rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
    exact ⟨-z⁻¹, him z hz, by simp [exchange, dilation, invert, atInfinity, pt, hz0]⟩
  have hbij : BijOn exchange half half :=
    ⟨hmaps, N7_1C.exchange_injective.injOn, fun w hw =>
      ⟨exchange w, hmaps hw, exchange_exchange w⟩⟩
  refine ⟨⟨⟨⟨N17_2Close.stripChart_id.1.1.1.1, N17_2Close.stripChart_id.1.1.1.1, hbij,
    N17_2Rev.continuous_exchange.continuousOn, ?_⟩,
    N17_2Rev.continuous_exchange.continuousOn⟩, ?_, ?_⟩,
    N7_1C.exchange_injective.injOn⟩
  · intro z hz _
    have hzH : 0 < z.im := N17_2Chart.mem_half.1 hz
    have hz0 : z ≠ 0 := fun h => by simp [h] at hzH
    have hev : (fun w : ℂ => localCoord exchange w) =ᶠ[𝓝 z] (fun w : ℂ => -w⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      simp [localCoord, exchange, dilation, invert, atInfinity, value, pt, hw]
    exact (differentiableAt_inv hz0).neg.congr_of_eventuallyEq hev
  · simp [exchange, dilation, invert, atInfinity, pt, pole]
  · simp [exchange, dilation, invert, atInfinity, pt, pole]

/-- The preimage of `(incident R 1).arc R` under `(incident R (-1)).chart` is a compact subinterval
`[x₁, x₂] ⊆ (0, ∞)` when `FreeLeft R ∧ overOne R`. -/
theorem arc_preimage_Icc {R : Curve} (hR : FreeLeft R) (hov : overOne R) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      (incident R (-1)).chart (realPt x₁) = (incident R 1).entry ∧
      (incident R (-1)).chart (realPt x₂) = (incident R 1).exit ∧
      ((incident R 1).arc R).trace = (incident R (-1)).chart '' (realPt '' Icc x₁ x₂) := by
  let D₀ := incident R (-1)
  let J := incident R 1
  have hD₀ : D₀.ofChord R := hR.incident_base.1
  have hpc : ContinuousOn D₀.chart (closure half) := hD₀.2.2.2.2.1.1.1.2
  have hpi : InjOn D₀.chart (closure half) := hD₀.2.2.2.2.1.2
  have hbank : D₀.chart '' Side.right.physicalRay = R.openTrace := hR.bank_right
  -- Since `J.entry ∈ realPt '' Ioo 0 1` and `J.exit ∈ realPt '' Ioi 1`, `0 < J.first < J.last < 1`
  obtain ⟨y₁, hy₁, hJe⟩ := hov.2.2.1
  obtain ⟨y₂, hy₂, hJx⟩ := hov.2.2.2
  have hJf_pos : 0 < J.first := by
    refine lt_of_le_of_ne hov.1.1 fun h => ?_
    have h0 : R.run J.first = pt 0 := by rw [← h]; exact hR.2.1.1
    have := h0.symm.trans (hov.1.2.2.2.2.1.1.2.1.symm.trans hJe.symm)
    have : (0 : ℝ) = y₁ := by exact_mod_cast OnePoint.coe_injective this
    linarith [hy₁.1]
  have hJl_lt1 : J.last < 1 := by
    refine lt_of_le_of_ne hov.1.2.2.1 fun h => ?_
    have h1 : R.run J.last = pole := by rw [h]; exact hR.2.1.2.1
    have := h1.symm.trans (hov.1.2.2.2.2.1.1.2.2.symm.trans hJx.symm)
    exact OnePoint.coe_ne_infty _ this.symm
  have hopen_sub : (J.arc R).trace ⊆ R.openTrace := by
    rw [Pocket.arc, N15_1.trace_part R hov.1.1 hov.1.2.1.le hov.1.2.2.1]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ⟨hJf_pos.trans_le ht.1, ht.2.trans_lt hJl_lt1⟩, rfl⟩
  have hent_mem : J.entry ∈ R.openTrace := by
    change J.chart (pt 0) ∈ R.openTrace
    rw [hov.1.2.2.2.2.1.1.2.1]
    exact ⟨J.first, ⟨hJf_pos, hov.1.2.1.trans hJl_lt1⟩, rfl⟩
  have hext_mem : J.exit ∈ R.openTrace := by
    change J.chart pole ∈ R.openTrace
    rw [hov.1.2.2.2.2.1.1.2.2]
    exact ⟨J.last, ⟨hJf_pos.trans hov.1.2.1, hJl_lt1⟩, rfl⟩
  rw [← hbank] at hent_mem hext_mem
  obtain ⟨_, ⟨x₁, hx₁r, rfl⟩, hx₁e⟩ := hent_mem
  obtain ⟨_, ⟨x₂, hx₂r, rfl⟩, hx₂e⟩ := hext_mem
  have hx₁ : 0 < x₁ := by simpa [Side.ray, Side.sign] using hx₁r
  have hx₂ : 0 < x₂ := by simpa [Side.ray, Side.sign] using hx₂r
  -- Continuous bijection `f_pos : (0, ∞) → (0, 1)` sending `x ↦ R.firstTime {D₀.chart (realPt x)}`
  -- is strictly increasing since `D₀.chart (pt 0) = pt 0 = R.run 0` and `D₀.chart pole = pole = R.run 1`
  have hinv_cont : ContinuousOn (InverseOn D₀.chart (closure half)) (D₀.chart '' closure half) :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hpc hpi
  have hreal_pre : ∀ z ∈ R.openTrace, ∃ x : ℝ, 0 < x ∧ D₀.chart (realPt x) = z := fun z hz => by
    rw [← hbank] at hz
    obtain ⟨_, ⟨x, hxr, rfl⟩, hxe⟩ := hz
    exact ⟨x, by simpa [Side.ray, Side.sign] using hxr, hxe⟩
  let g : ℝ → ℝ := fun t =>
    (value (InverseOn D₀.chart (closure half) (R.run t))).re
  have hg_val : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t ∧ D₀.chart (realPt (g t)) = R.run t := fun t ht => by
    obtain ⟨x, hx, hxe⟩ := hreal_pre (R.run t) ⟨t, ht, rfl⟩
    have hinv : InverseOn D₀.chart (closure half) (R.run t) = realPt x := by
      rw [← hxe]; exact N6_6Branch.inverse_at hD₀ (N9_8.realPt_mem_closure_half x)
    have hgx : g t = x := by simp [g, hinv, realPt, value, pt]
    rw [hgx]; exact ⟨hx, hxe⟩
  have hg_cont : ContinuousOn g (Ioo 0 1) := by
    have h1 : ContinuousOn (fun t => InverseOn D₀.chart (closure half) (R.run t)) (Ioo 0 1) := by
      refine hinv_cont.comp (N17_2Window.continuous_run R).continuousOn fun t ht => ?_
      obtain ⟨x, _, hxe⟩ := hreal_pre (R.run t) ⟨t, ht, rfl⟩
      exact ⟨realPt x, N9_8.realPt_mem_closure_half x, hxe⟩
    intro t ht
    obtain ⟨x, _, hxe⟩ := hreal_pre (R.run t) ⟨t, ht, rfl⟩
    have hinv : InverseOn D₀.chart (closure half) (R.run t) = realPt x := by
      rw [← hxe]; exact N6_6Branch.inverse_at hD₀ (N9_8.realPt_mem_closure_half x)
    have hne : InverseOn D₀.chart (closure half) (R.run t) ≠ pole := by
      rw [hinv]; exact OnePoint.coe_ne_infty _
    exact ContinuousAt.comp_continuousWithinAt (g := fun z : Sph => (value z).re)
      (f := fun s => InverseOn D₀.chart (closure half) (R.run s))
      (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value hne)) (h1 t ht)
  have hg_inj : InjOn g (Ioo 0 1) := fun t₁ ht₁ t₂ ht₂ h => by
    have h1 := (hg_val t₁ ht₁).2
    have h2 := (hg_val t₂ ht₂).2
    rw [h] at h1
    exact hR.1 (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) (h1.symm.trans h2)
  have hg_lim0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t => InverseOn D₀.chart (closure half) (R.run t)) (𝓝[>] 0) (𝓝 (pt 0)) := by
      have hinv0 : InverseOn D₀.chart (closure half) (pt 0) = pt 0 := by
        have he : D₀.chart (pt 0) = pt 0 := hR.ends.1
        simpa [he] using N6_6Branch.inverse_at hD₀ N6_6.pt_zero_mem_closure_half
      have hc := hinv_cont (pt 0) ⟨pt 0, N6_6.pt_zero_mem_closure_half, hR.ends.1⟩
      rw [ContinuousWithinAt, hinv0] at hc
      refine hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by rw [← hR.2.1.1]; exact ((N17_2Window.continuous_run R).tendsto 0).mono_left nhdsWithin_le_nhds) ?_)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      obtain ⟨x, _, hxe⟩ := hreal_pre (R.run t) ⟨t, ht, rfl⟩
      exact ⟨realPt x, N9_8.realPt_mem_closure_half x, hxe⟩
    have h2 := Complex.continuous_re.continuousAt.comp
      (N4_5.continuousAt_value (OnePoint.coe_ne_infty (0 : ℂ)))
    simpa [g, Function.comp_def, value, pt] using h2.tendsto.comp h1
  have hg_mono : StrictMonoOn g (Ioo 0 1) :=
    strictMonoOn_Ioo_of_tendsto_zero hg_cont hg_inj (fun t ht => (hg_val t ht).1) hg_lim0
  have hgx1 : g J.first = x₁ := by
    have h1 := (hg_val J.first ⟨hJf_pos, hov.1.2.1.trans hJl_lt1⟩).2
    have h2 := h1.trans (hov.1.2.2.2.2.1.1.2.1.symm.trans hx₁e.symm)
    exact N4_5D.realPt_inj (hpi (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h2)
  have hgx2 : g J.last = x₂ := by
    have h1 := (hg_val J.last ⟨hJf_pos.trans hov.1.2.1, hJl_lt1⟩).2
    have h2 := h1.trans (hov.1.2.2.2.2.1.1.2.2.symm.trans hx₂e.symm)
    exact N4_5D.realPt_inj (hpi (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h2)
  have hx₁₂ : x₁ < x₂ := by
    rw [← hgx1, ← hgx2]
    exact hg_mono ⟨hJf_pos, hov.1.2.1.trans hJl_lt1⟩ ⟨hJf_pos.trans hov.1.2.1, hJl_lt1⟩ hov.1.2.1
  refine ⟨x₁, x₂, hx₁, hx₁₂, hx₁e, hx₂e, ?_⟩
  rw [Pocket.arc, N15_1.trace_part R hov.1.1 hov.1.2.1.le hov.1.2.2.1]
  have himg_g : g '' Icc J.first J.last = Icc x₁ x₂ := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      have htI : t ∈ Ioo 0 1 := ⟨hJf_pos.trans_le ht.1, ht.2.trans_lt hJl_lt1⟩
      exact ⟨hgx1 ▸ hg_mono.monotoneOn ⟨hJf_pos, hov.1.2.1.trans hJl_lt1⟩ htI ht.1,
        hgx2 ▸ hg_mono.monotoneOn htI ⟨hJf_pos.trans hov.1.2.1, hJl_lt1⟩ ht.2⟩
    · intro x hx
      have hsub : Icc J.first J.last ⊆ Ioo 0 1 := fun t ht => ⟨hJf_pos.trans_le ht.1, ht.2.trans_lt hJl_lt1⟩
      have hconn : IsPreconnected (g '' Icc J.first J.last) :=
        (convex_Icc J.first J.last).isPreconnected.image g (hg_cont.mono hsub)
      exact hconn.Icc_subset ⟨J.first, left_mem_Icc.2 hov.1.2.1.le, hgx1⟩
        ⟨J.last, right_mem_Icc.2 hov.1.2.1.le, hgx2⟩ hx
  rw [← himg_g]
  ext z
  simp only [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨realPt (g t), ⟨g t, ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
    exact (hg_val t ⟨hJf_pos.trans_le ht.1, ht.2.trans_lt hJl_lt1⟩).2
  · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    exact ⟨t, ht, (hg_val t ⟨hJf_pos.trans_le ht.1, ht.2.trans_lt hJl_lt1⟩).2.symm⟩

/-- For `FreeLeft R`, the preimage along `(incident R (-1)).chart` gives a strictly increasing
continuous bijection `(0, 1) → (0, ∞)` identifying `R.between (D₀.chart (realPt a)) (D₀.chart (realPt b))`
with `D₀.chart '' (realPt '' Icc a b)` and its open trace with `D₀.chart '' (realPt '' Ioo a b)`. -/
theorem freeLeft_right_bank_order {R : Curve} (hR : FreeLeft R) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    let D₀ := incident R (-1)
    let za := D₀.chart (realPt a)
    let zb := D₀.chart (realPt b)
    R.precedes za zb ∧
    (R.between za zb).trace = D₀.chart '' (realPt '' Icc a b) ∧
    (R.between za zb).openTrace = D₀.chart '' (realPt '' Ioo a b) := by
  intro D₀ za zb
  have hD₀ : D₀.ofChord R := hR.incident_base.1
  have hpc : ContinuousOn D₀.chart (closure half) := hD₀.2.2.2.2.1.1.1.2
  have hpi : InjOn D₀.chart (closure half) := hD₀.2.2.2.2.1.2
  have hbank : D₀.chart '' Side.right.physicalRay = R.openTrace := hR.bank_right
  have hinv_cont : ContinuousOn (InverseOn D₀.chart (closure half)) (D₀.chart '' closure half) :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hpc hpi
  have hreal_pre : ∀ z ∈ R.openTrace, ∃ x : ℝ, 0 < x ∧ D₀.chart (realPt x) = z := fun z hz => by
    rw [← hbank] at hz
    obtain ⟨_, ⟨x, hxr, rfl⟩, hxe⟩ := hz
    exact ⟨x, by simpa [Side.ray, Side.sign] using hxr, hxe⟩
  let g : ℝ → ℝ := fun t => (value (InverseOn D₀.chart (closure half) (R.run t))).re
  have hg_val : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t ∧ D₀.chart (realPt (g t)) = R.run t := fun t ht => by
    obtain ⟨x, hx, hxe⟩ := hreal_pre (R.run t) ⟨t, ht, rfl⟩
    have hinv : InverseOn D₀.chart (closure half) (R.run t) = realPt x := by
      rw [← hxe]; exact N6_6Branch.inverse_at hD₀ (N9_8.realPt_mem_closure_half x)
    have hgx : g t = x := by simp [g, hinv, realPt, value, pt]
    rw [hgx]; exact ⟨hx, hxe⟩
  have hg_cont : ContinuousOn g (Ioo 0 1) := by
    have h1 : ContinuousOn (fun t => InverseOn D₀.chart (closure half) (R.run t)) (Ioo 0 1) := by
      refine hinv_cont.comp (N17_2Window.continuous_run R).continuousOn fun t ht => ?_
      obtain ⟨x, _, hxe⟩ := hreal_pre (R.run t) ⟨t, ht, rfl⟩
      exact ⟨realPt x, N9_8.realPt_mem_closure_half x, hxe⟩
    intro t ht
    obtain ⟨x, _, hxe⟩ := hreal_pre (R.run t) ⟨t, ht, rfl⟩
    have hinv : InverseOn D₀.chart (closure half) (R.run t) = realPt x := by
      rw [← hxe]; exact N6_6Branch.inverse_at hD₀ (N9_8.realPt_mem_closure_half x)
    have hne : InverseOn D₀.chart (closure half) (R.run t) ≠ pole := by
      rw [hinv]; exact OnePoint.coe_ne_infty _
    exact ContinuousAt.comp_continuousWithinAt (g := fun z : Sph => (value z).re)
      (f := fun s => InverseOn D₀.chart (closure half) (R.run s))
      (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value hne)) (h1 t ht)
  have hg_inj : InjOn g (Ioo 0 1) := fun t₁ ht₁ t₂ ht₂ h => by
    have h1 := (hg_val t₁ ht₁).2
    have h2 := (hg_val t₂ ht₂).2
    rw [h] at h1
    exact hR.1 (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) (h1.symm.trans h2)
  have hg_lim0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t => InverseOn D₀.chart (closure half) (R.run t)) (𝓝[>] 0) (𝓝 (pt 0)) := by
      have hinv0 : InverseOn D₀.chart (closure half) (pt 0) = pt 0 := by
        have he : D₀.chart (pt 0) = pt 0 := hR.ends.1
        simpa [he] using N6_6Branch.inverse_at hD₀ N6_6.pt_zero_mem_closure_half
      have hc := hinv_cont (pt 0) ⟨pt 0, N6_6.pt_zero_mem_closure_half, hR.ends.1⟩
      rw [ContinuousWithinAt, hinv0] at hc
      refine hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by rw [← hR.2.1.1]; exact ((N17_2Window.continuous_run R).tendsto 0).mono_left nhdsWithin_le_nhds) ?_)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      obtain ⟨x, _, hxe⟩ := hreal_pre (R.run t) ⟨t, ht, rfl⟩
      exact ⟨realPt x, N9_8.realPt_mem_closure_half x, hxe⟩
    have h2 := Complex.continuous_re.continuousAt.comp
      (N4_5.continuousAt_value (OnePoint.coe_ne_infty (0 : ℂ)))
    simpa [g, Function.comp_def, value, pt] using h2.tendsto.comp h1
  have hg_mono : StrictMonoOn g (Ioo 0 1) :=
    strictMonoOn_Ioo_of_tendsto_zero hg_cont hg_inj (fun t ht => (hg_val t ht).1) hg_lim0
  have hza_open : za ∈ R.openTrace := by
    rw [← hbank]; exact ⟨realPt a, ⟨a, by show 0 < Side.right.sign * a; simp [Side.sign, ha], rfl⟩, rfl⟩
  have hzb_open : zb ∈ R.openTrace := by
    rw [← hbank]; exact ⟨realPt b, ⟨b, by show 0 < Side.right.sign * b; simp [Side.sign]; linarith, rfl⟩, rfl⟩
  obtain ⟨ta, hta, htae⟩ := hza_open
  obtain ⟨tb, htb, htbe⟩ := hzb_open
  have hga : g ta = a := N4_5D.realPt_inj (hpi (N9_8.realPt_mem_closure_half _)
    (N9_8.realPt_mem_closure_half _) ((hg_val ta hta).2.trans htae))
  have hgb : g tb = b := N4_5D.realPt_inj (hpi (N9_8.realPt_mem_closure_half _)
    (N9_8.realPt_mem_closure_half _) ((hg_val tb htb).2.trans htbe))
  have htab : ta < tb := by
    by_contra hge
    have hle := hg_mono.monotoneOn htb hta (not_lt.1 hge)
    linarith
  have hfta : R.firstTime {za} = ta := by
    obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first isClosed_singleton R
      ⟨⟨ta, Ioo_subset_Icc_self hta⟩, by rwa [← N61_1.run_of_mem (Ioo_subset_Icc_self hta)]⟩
    have := hR.1 u0.2 (Ioo_subset_Icc_self hta) ((N61_1.run_of_mem u0.2).trans (hu0e.trans htae.symm))
    exact hu0.symm.trans this
  have hftb : R.firstTime {zb} = tb := by
    obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first isClosed_singleton R
      ⟨⟨tb, Ioo_subset_Icc_self htb⟩, by rwa [← N61_1.run_of_mem (Ioo_subset_Icc_self htb)]⟩
    have := hR.1 u0.2 (Ioo_subset_Icc_self htb) ((N61_1.run_of_mem u0.2).trans (hu0e.trans htbe.symm))
    exact hu0.symm.trans this
  have hprec : R.precedes za zb :=
    ⟨⟨ta, Ioo_subset_Icc_self hta, htae⟩, ⟨tb, Ioo_subset_Icc_self htb, htbe⟩,
      by rw [hfta, hftb]; exact htab.le⟩
  have hsubI : Icc ta tb ⊆ Ioo 0 1 := fun t ht => ⟨hta.1.trans_le ht.1, ht.2.trans_lt htb.2⟩
  have himg_cc : g '' Icc ta tb = Icc a b := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hga ▸ hg_mono.monotoneOn hta (hsubI ht) ht.1,
        hgb ▸ hg_mono.monotoneOn (hsubI ht) htb ht.2⟩
    · intro x hx
      have hconn : IsPreconnected (g '' Icc ta tb) :=
        (convex_Icc ta tb).isPreconnected.image g (hg_cont.mono hsubI)
      exact hconn.Icc_subset ⟨ta, left_mem_Icc.2 htab.le, hga⟩ ⟨tb, right_mem_Icc.2 htab.le, hgb⟩ hx
  have himg_oo : g '' Ioo ta tb = Ioo a b := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hga ▸ hg_mono hta (hsubI (Ioo_subset_Icc_self ht)) ht.1,
        hgb ▸ hg_mono (hsubI (Ioo_subset_Icc_self ht)) htb ht.2⟩
    · intro x hx
      obtain ⟨t, ht, hgt⟩ := himg_cc.symm.subset (Ioo_subset_Icc_self hx)
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun heq => ?_, lt_of_le_of_ne ht.2 fun heq => ?_⟩, hgt⟩
      · subst heq; linarith [hx.1, hga, hgt]
      · subst heq; linarith [hx.2, hgb, hgt]
  refine ⟨hprec, ?_, ?_⟩
  · rw [Curve.between, hfta, hftb, N15_1.trace_part R hta.1.le htab.le htb.2.le, ← himg_cc]
    ext z; simp only [mem_image]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨realPt (g t), ⟨g t, ⟨t, ht, rfl⟩, rfl⟩, (hg_val t (hsubI ht)).2.trans h⟩,
      fun ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, h⟩ => ⟨t, ht, (hg_val t (hsubI ht)).2.symm.trans h⟩⟩
  · -- Open trace of `R.between za zb` equals `R.run '' Ioo ta tb` = `D₀.chart '' (realPt '' Ioo a b)`
    have hopen_eq : (R.between za zb).openTrace = R.run '' Ioo ta tb := by
      rw [Curve.between, hfta, hftb]
      exact N15_1.openTrace_part' hR.1 hta.1.le htab htb.2.le
    rw [hopen_eq, ← himg_oo]
    ext z; simp only [mem_image]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨realPt (g t), ⟨g t, ⟨t, ht, rfl⟩, rfl⟩,
        (hg_val t (hsubI (Ioo_subset_Icc_self ht))).2.trans h⟩,
      fun ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, h⟩ =>
        ⟨t, ht, (hg_val t (hsubI (Ioo_subset_Icc_self ht))).2.symm.trans h⟩⟩

/-- If a simple half-plane chord `L₀` misses `[x₁, x₂] ⊆ (0, ∞)` while visiting both `(0, x₁)` and
`(x₂, ∞)`, then its incident right pocket `p* = incident L₀ x₁` has base `realPt '' Ioo a* b*`
strictly containing `[x₁, x₂]`. -/
theorem pocket_of_avoid_Icc {L₀ : Curve} (hLs : L₀.Simple) (hLh : halfChord L₀)
    {x₁ x₂ u₀ v₀ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hmiss : Disjoint L₀.realTrace (Icc x₁ x₂))
    (hu0 : 0 < u₀) (hux : u₀ < x₁) (hxv : x₂ < v₀)
    (huL : u₀ ∈ L₀.realTrace) (hvL : v₀ ∈ L₀.realTrace) :
    let p := incident L₀ x₁
    ∃ a b : ℝ, 0 < a ∧ a < x₁ ∧ x₂ < b ∧
      p.ofChord L₀ ∧ p.side = .right ∧
      p.entry = realPt a ∧ p.exit = realPt b ∧
      p.base = realPt '' Ioo a b := by
  intro p
  have hx1_off : realPt x₁ ∉ L₀.trace := fun h => disjoint_left.1 hmiss h ⟨le_rfl, hx₁₂.le⟩
  have hp : N9_8.ispec L₀ x₁ p :=
    N9_8.incident_spec (N6_6Pocket.exists_ispec hLs hLh.1 hLh.2.1 hLh.2.2 hx1_off)
  have hside : p.side = .right :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by show 0 < Side.right.sign * x₁; simp [Side.sign, hx₁])
  have hpc := hp.1.2.2.2.2.1.1.1.2
  have hpre_conn : IsPreconnected (realPt ⁻¹' p.base) := by
    have hbase_conn : IsPreconnected p.base := by
      have hray : IsPreconnected p.side.physicalRay :=
        (N4_5ZE.convex_ray p.side).isPreconnected.image realPt N6_6.isEmbedding_realPt.continuous.continuousOn
      exact hray.image p.chart (hpc.mono fun _ ⟨y, _, hy⟩ => hy ▸ N9_8.realPt_mem_closure_half y)
    have hsub : p.base ⊆ range realPt := fun z hz => by
      obtain ⟨y, _, hy⟩ := hp.1.2.2.2.2.2.1 hz; exact ⟨y, hy⟩
    exact (N6_6.isEmbedding_realPt.isPreconnected_image).mp
      (by rw [Set.image_preimage_eq_of_subset hsub]; exact hbase_conn)
  have hbase_sub : p.base ⊆ realPt '' Ioo u₀ v₀ := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := hp.1.2.2.2.2.2.1 hz
    have hseg : Icc (min x₁ y) (max x₁ y) ⊆ realPt ⁻¹' p.base :=
      hpre_conn.Icc_subset
        (by rcases le_total x₁ y with h | h <;> simp [h, hp.2.1, hz])
        (by rcases le_total x₁ y with h | h <;> simp [h, hp.2.1, hz])
    refine ⟨y, ⟨?_, ?_⟩, rfl⟩
    · by_contra hle
      exact disjoint_left.1 hp.1.2.2.2.2.2.2.1
        (hseg ⟨min_le_of_right_le (not_lt.1 hle), le_max_of_le_left hux.le⟩) huL
    · by_contra hle
      exact disjoint_left.1 hp.1.2.2.2.2.2.2.1
        (hseg ⟨min_le_of_left_le (hx₁₂.trans hxv).le, le_max_of_le_right (not_lt.1 hle)⟩) hvL
  have hcl_base : closure p.base ⊆ realPt '' Icc u₀ v₀ :=
    closure_minimal (hbase_sub.trans (image_mono Ioo_subset_Icc_self))
      (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed
  have hentry_cl : p.entry ∈ closure p.base := by
    have h0cl : pt 0 ∈ closure p.side.physicalRay := by
      have : pt 0 = realPt 0 := by simp [realPt]
      rw [this]; exact N14_1.zero_mem_closure_ray p.side
    have hsub : p.side.physicalRay ⊆ closure half :=
      fun _ ⟨w, _, hw⟩ => hw ▸ N9_8.realPt_mem_closure_half w
    have hcont := hpc (pt 0) N6_6.pt_zero_mem_closure_half
    haveI : (𝓝[p.side.physicalRay] pt 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0cl
    exact mem_closure_of_tendsto (hcont.mono_left (nhdsWithin_mono _ hsub))
      (eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem _ hz)
  have hexit_cl : p.exit ∈ closure p.base := by
    have h1cl : pole ∈ closure p.side.physicalRay := N14_1.pole_mem_closure_ray p.side
    have hsub : p.side.physicalRay ⊆ closure half :=
      fun _ ⟨w, _, hw⟩ => hw ▸ N9_8.realPt_mem_closure_half w
    have hcont := hpc pole N17_2Chart.pole_mem
    haveI : (𝓝[p.side.physicalRay] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1cl
    exact mem_closure_of_tendsto (hcont.mono_left (nhdsWithin_mono _ hsub))
      (eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem _ hz)
  obtain ⟨a, haI, hae⟩ := hcl_base hentry_cl
  obtain ⟨b, hbI, hbe⟩ := hcl_base hexit_cl
  have hrec := N6_6Rec.rec_of_simple hLs hLh.1 hLh.2.1 hLh.2.2
  have hpf_mem : p.first ∈ unitInterval := ⟨hp.1.1, hp.1.2.1.le.trans hp.1.2.2.1⟩
  have hpl_mem : p.last ∈ unitInterval := ⟨hp.1.1.trans hp.1.2.1.le, hp.1.2.2.1⟩
  have hpf_run : L₀.run p.first = realPt a := hp.1.2.2.2.2.1.1.2.1.symm.trans hae.symm
  have hpl_run : L₀.run p.last = realPt b := hp.1.2.2.2.2.1.1.2.2.symm.trans hbe.symm
  have haL : a ∈ L₀.realTrace := ⟨p.first, hpf_mem, hpf_run⟩
  have hbL : b ∈ L₀.realTrace := ⟨p.last, hpl_mem, hpl_run⟩
  have hab : a < b := by
    by_contra hge
    rcases (not_lt.1 hge).eq_or_lt with heq | hgt
    · exact hp.1.2.1.ne (hLs hpf_mem hpl_mem (hpf_run.trans (by rw [← heq, hpl_run])))
    · have hlt := N4_5D.times_lt hLs hLh.1 hLh.2.1 hrec hpl_mem hpf_mem hpl_run hpf_run
        (by rw [abs_of_pos (hu0.trans_le hbI.1), abs_of_pos (hu0.trans_le haI.1)]; exact hgt)
        (mul_nonneg (hu0.trans_le hbI.1).le (hu0.trans_le haI.1).le)
      linarith [hp.1.2.1]
  have hax1 : a < x₁ := by
    by_contra hge
    have hlt : x₁ < a := lt_of_le_of_ne (not_lt.1 hge) (fun h => hx1_off (h ▸ haL))
    have hbase_le : ∀ w ∈ realPt ⁻¹' p.base, w < a := fun w hw => by
      by_contra hge'
      exact disjoint_left.1 hp.1.2.2.2.2.2.2.1
        (hpre_conn.Icc_subset hp.2.1 hw ⟨hlt.le, not_lt.1 hge'⟩) haL
    have hcl_le : closure p.base ⊆ realPt '' Icc u₀ a :=
      closure_minimal (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hbase_sub hz
        exact ⟨w, ⟨hw.1.le, (hbase_le w hz).le⟩, rfl⟩)
        (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed
    obtain ⟨w, hw, hwe⟩ := hcl_le hexit_cl
    have := N4_5D.realPt_inj (hwe.trans hbe.symm)
    linarith [hw.2]
  have hx1b : x₁ < b := by
    by_contra hge
    have hlt : b < x₁ := lt_of_le_of_ne (not_lt.1 hge) (fun h => hx1_off (h.symm ▸ hbL))
    have hbase_ge : ∀ w ∈ realPt ⁻¹' p.base, b < w := fun w hw => by
      by_contra hle'
      exact disjoint_left.1 hp.1.2.2.2.2.2.2.1
        (hpre_conn.Icc_subset hw hp.2.1 ⟨not_lt.1 hle', hlt.le⟩) hbL
    have hcl_ge : closure p.base ⊆ realPt '' Icc b v₀ :=
      closure_minimal (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hbase_sub hz
        exact ⟨w, ⟨(hbase_ge w hz).le, hw.2.le⟩, rfl⟩)
        (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed
    obtain ⟨w, hw, hwe⟩ := hcl_ge hentry_cl
    have := N4_5D.realPt_inj (hwe.trans hae.symm)
    linarith [hw.1]
  have hx2b : x₂ < b := by
    by_contra hle
    exact disjoint_left.1 hmiss hbL ⟨hx1b.le, not_lt.1 hle⟩
  have hbase_eq : p.base = realPt '' Ioo a b := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨y, _, rfl⟩ := hp.1.2.2.2.2.2.1 hz
      have hseg : Icc (min x₁ y) (max x₁ y) ⊆ realPt ⁻¹' p.base :=
        hpre_conn.Icc_subset
          (by rcases le_total x₁ y with h | h <;> simp [h, hp.2.1, hz])
          (by rcases le_total x₁ y with h | h <;> simp [h, hp.2.1, hz])
      refine ⟨y, ⟨?_, ?_⟩, rfl⟩
      · by_contra hle
        exact disjoint_left.1 hp.1.2.2.2.2.2.2.1
          (hseg ⟨min_le_of_right_le (not_lt.1 hle), le_max_of_le_left hax1.le⟩) haL
      · by_contra hle
        exact disjoint_left.1 hp.1.2.2.2.2.2.2.1
          (hseg ⟨min_le_of_left_le hx1b.le, le_max_of_le_right (not_lt.1 hle)⟩) hbL
    · rintro _ ⟨y, ⟨hay, hyb⟩, rfl⟩
      -- Since `a ∈ closure (realPt ⁻¹' p.base)` and `b ∈ closure (realPt ⁻¹' p.base)`, pick `w₁ < y < w₂` in `realPt ⁻¹' p.base`
      have hcl_pre : ∀ r, realPt r ∈ closure p.base → r ∈ closure (realPt ⁻¹' p.base) := fun r hr => by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let U : Set Sph := pt '' Metric.ball (r : ℂ) ε
        have hUo : IsOpen U := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
        obtain ⟨z, hzU, hzb⟩ := mem_closure_iff.1 hr U hUo ⟨(r : ℂ), Metric.mem_ball_self hε, rfl⟩
        obtain ⟨w, _, rfl⟩ := hp.1.2.2.2.2.2.1 hzb
        obtain ⟨c, hcB, hce⟩ := hzU
        have hcw : c = (w : ℂ) := OnePoint.coe_injective hce
        rw [hcw, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] at hcB
        exact ⟨w, hzb, by rw [Real.dist_eq, abs_sub_comm]; exact hcB⟩
      obtain ⟨w₁, hw₁, hw₁d⟩ := Metric.mem_closure_iff.1 (hcl_pre a (hae ▸ hentry_cl)) (y - a) (sub_pos.2 hay)
      obtain ⟨w₂, hw₂, hw₂d⟩ := Metric.mem_closure_iff.1 (hcl_pre b (hbe ▸ hexit_cl)) (b - y) (sub_pos.2 hyb)
      rw [Real.dist_eq, abs_lt] at hw₁d hw₂d
      exact hpre_conn.Icc_subset hw₁ hw₂ ⟨by linarith, by linarith⟩
  exact ⟨a, b, hu0.trans_le haI.1, hax1, hx2b, hp.1, hside, hae.symm, hbe.symm, hbase_eq⟩

/-- Under a continuous injective `StripChart` `D₀.chart` on `closure half`, mapping `L₀` preserves
order and identifies `(L₀.map D₀.chart).between (D₀.chart (p.entry)) (D₀.chart (p.exit))` with
the `D₀.chart`-image of `p.arc L₀`. -/
theorem map_between_of_stripChart {R L₀ : Curve} (hR : FreeLeft R)
    (hLs : L₀.Simple) (hLh : halfChord L₀) {p : Pocket} (hp : p.ofChord L₀) :
    let D₀ := incident R (-1)
    let L := L₀.map D₀.chart
    L.Simple ∧ L.trace = D₀.chart '' L₀.trace ∧
    L.precedes (D₀.chart p.entry) (D₀.chart p.exit) ∧
    (L.between (D₀.chart p.entry) (D₀.chart p.exit)).trace = D₀.chart '' (p.arc L₀).trace ∧
    (L.between (D₀.chart p.entry) (D₀.chart p.exit)).openTrace = D₀.chart '' (p.arc L₀).openTrace := by
  intro D₀ L
  have hD₀ : D₀.ofChord R := hR.incident_base.1
  have hpc : ContinuousOn D₀.chart (closure half) := hD₀.2.2.2.2.1.1.1.2
  have hpi : InjOn D₀.chart (closure half) := hD₀.2.2.2.2.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hmap : L = Curve.ofRaw (N17_2Chart.comp D₀.chart L₀.rep hpc (fun u => hLh.2.2 (N17_2Chart.rep_mem_trace L₀ u))) :=
    N17_2Chart.map_eq hK hLh.2.2 hpc
  set q : RawCurve := N17_2Chart.comp D₀.chart L₀.rep hpc (fun u => hLh.2.2 (N17_2Chart.rep_mem_trace L₀ u))
  have hq_inj : Function.Injective q := fun a b hab =>
    N7_1C.injective_rep hLs (hpi (hLh.2.2 (N17_2Chart.rep_mem_trace L₀ a))
      (hLh.2.2 (N17_2Chart.rep_mem_trace L₀ b)) hab)
  have hLs' : L.Simple := by rw [hmap]; exact N4_5B.simple_ofRaw hq_inj
  have hL_clock : 0 < Curve.clock q 1 := N6_3.clock_pos_of_ne (u := 1) (hq_inj.ne one_ne_zero)
  let Φ : unitInterval → unitInterval := N4_3Rep.Phi q
  have hΦ_mono : StrictMono Φ := fun a b hab =>
    lt_of_le_of_ne (N4_3Rep.Phi_mono q hab.le) fun heq =>
      hab.ne (hq_inj (N4_3Rep.eq_of_Phi_eq q hL_clock heq))
  have hΦ_surj : Function.Surjective Φ := N4_3Rep.Phi_surj q hL_clock
  have hrun_Φ : ∀ s : unitInterval, L.run (Φ s : ℝ) = D₀.chart (L₀.run (s : ℝ)) := fun s => by
    rw [hmap, N15_3P.run_ofRaw_eq hL_clock (Φ s).2 rfl]
    change D₀.chart (L₀.rep s) = D₀.chart (L₀.run (s : ℝ))
    rw [N1_2.run_eq_rep]
  have htr_eq : L.trace = D₀.chart '' L₀.trace := by
    rw [hmap, N19_2.trace_ofRaw]
    ext z; simp only [mem_range, mem_image]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨L₀.rep u, N17_2Chart.rep_mem_trace L₀ u, rfl⟩
    · rintro ⟨w, hw, rfl⟩; rw [N7_1C.trace_eq_range] at hw; obtain ⟨u, rfl⟩ := hw; exact ⟨u, rfl⟩
  have hpf_mem : p.first ∈ unitInterval := ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩
  have hpl_mem : p.last ∈ unitInterval := ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩
  let sf : unitInterval := ⟨p.first, hpf_mem⟩
  let sl : unitInterval := ⟨p.last, hpl_mem⟩
  have hsfl : sf < sl := hp.2.1
  have hΦ_lt : (Φ sf : ℝ) < (Φ sl : ℝ) := hΦ_mono hsfl
  have hent_eq : D₀.chart p.entry = L.run (Φ sf : ℝ) := by
    rw [hrun_Φ sf]; exact congrArg D₀.chart hp.2.2.2.2.1.1.2.1
  have hext_eq : D₀.chart p.exit = L.run (Φ sl : ℝ) := by
    rw [hrun_Φ sl]; exact congrArg D₀.chart hp.2.2.2.2.1.1.2.2
  have hft_f : L.firstTime {D₀.chart p.entry} = (Φ sf : ℝ) := by
    obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first isClosed_singleton L
      ⟨Φ sf, by rw [← N61_1.run_of_mem (Φ sf).2, ← hent_eq]; rfl⟩
    have := hLs' u0.2 (Φ sf).2 ((N61_1.run_of_mem u0.2).trans (hu0e.trans hent_eq))
    exact hu0.symm.trans this
  have hft_l : L.firstTime {D₀.chart p.exit} = (Φ sl : ℝ) := by
    obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first isClosed_singleton L
      ⟨Φ sl, by rw [← N61_1.run_of_mem (Φ sl).2, ← hext_eq]; rfl⟩
    have := hLs' u0.2 (Φ sl).2 ((N61_1.run_of_mem u0.2).trans (hu0e.trans hext_eq))
    exact hu0.symm.trans this
  refine ⟨hLs', htr_eq,
    ⟨⟨(Φ sf : ℝ), (Φ sf).2, hent_eq.symm⟩, ⟨(Φ sl : ℝ), (Φ sl).2, hext_eq.symm⟩,
      by rw [hft_f, hft_l]; exact hΦ_lt.le⟩, ?_, ?_⟩
  · rw [Curve.between, hft_f, hft_l, N15_1.trace_part L (Φ sf).2.1 hΦ_lt.le (Φ sl).2.2,
      Pocket.arc, N15_1.trace_part L₀ hp.1 hp.2.1.le hp.2.2.1]
    ext z; simp only [mem_image]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have htI : t ∈ unitInterval := ⟨(Φ sf).2.1.trans ht1, ht2.trans (Φ sl).2.2⟩
      obtain ⟨s, hs⟩ := hΦ_surj ⟨t, htI⟩
      have hs1 : p.first ≤ (s : ℝ) := by
        by_contra hlt
        have hlt' : (Φ s : ℝ) < (Φ sf : ℝ) := hΦ_mono (show s < sf from not_le.1 hlt)
        have hst : (Φ s : ℝ) = t := congrArg Subtype.val hs
        linarith
      have hs2 : (s : ℝ) ≤ p.last := by
        by_contra hlt
        have hlt' : (Φ sl : ℝ) < (Φ s : ℝ) := hΦ_mono (show sl < s from not_le.1 hlt)
        have hst : (Φ s : ℝ) = t := congrArg Subtype.val hs
        linarith
      refine ⟨L₀.run (s : ℝ), ⟨(s : ℝ), ⟨hs1, hs2⟩, rfl⟩, ?_⟩
      rw [← hrun_Φ s, congrArg Subtype.val hs]
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      have htI : t ∈ unitInterval := ⟨hp.1.trans ht1, ht2.trans hp.2.2.1⟩
      let st : unitInterval := ⟨t, htI⟩
      refine ⟨(Φ st : ℝ), ⟨hΦ_mono.monotone (show sf ≤ st from ht1),
        hΦ_mono.monotone (show st ≤ sl from ht2)⟩, hrun_Φ st⟩
  · rw [Curve.between, hft_f, hft_l, N15_1.openTrace_part' hLs' (Φ sf).2.1 hΦ_lt (Φ sl).2.2,
      Pocket.arc, N15_1.openTrace_part' hLs hp.1 hp.2.1 hp.2.2.1]
    ext z; simp only [mem_image]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have htI : t ∈ unitInterval := ⟨(Φ sf).2.1.trans ht1.le, ht2.le.trans (Φ sl).2.2⟩
      obtain ⟨s, hs⟩ := hΦ_surj ⟨t, htI⟩
      have hst : (Φ s : ℝ) = t := congrArg Subtype.val hs
      have hs1 : p.first < (s : ℝ) := by
        by_contra hle
        have hle' : (Φ s : ℝ) ≤ (Φ sf : ℝ) := hΦ_mono.monotone (show s ≤ sf from not_lt.1 hle)
        linarith
      have hs2 : (s : ℝ) < p.last := by
        by_contra hle
        have hle' : (Φ sl : ℝ) ≤ (Φ s : ℝ) := hΦ_mono.monotone (show sl ≤ s from not_lt.1 hle)
        linarith
      refine ⟨L₀.run (s : ℝ), ⟨(s : ℝ), ⟨hs1, hs2⟩, rfl⟩, ?_⟩
      rw [← hrun_Φ s, hst]
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      have htI : t ∈ unitInterval := ⟨hp.1.trans ht1.le, ht2.le.trans hp.2.2.1⟩
      let st : unitInterval := ⟨t, htI⟩
      refine ⟨(Φ st : ℝ), ⟨hΦ_mono (show sf < st from ht1),
        hΦ_mono (show st < sl from ht2)⟩, hrun_Φ st⟩

/-- A right pocket of `L₀` is disjoint from `InteractingSLE.leftSideOf L₀.finiteTrace`. -/
theorem disjoint_right_pocket_leftSideOf {L₀ : Curve} {p : Pocket}
    (hp : p.ofChord L₀) (hside : p.side = .right) :
    Disjoint (points p.dom) (InteractingSLE.leftSideOf L₀.finiteTrace) := by
  refine disjoint_left.2 fun z hz hzL => ?_
  obtain ⟨_, y, hy, hyn, hyC⟩ := hzL
  obtain ⟨w, _, hcomp⟩ := hp.2.2.2.1
  have heq : connectedComponentIn (QuantumZipper.H \ L₀.finiteTrace) z = points p.dom := by
    have hz' : z ∈ connectedComponentIn (QuantumZipper.H \ L₀.finiteTrace) w := by
      convert hz using 1; exact hcomp.symm
    rw [hcomp]
    exact (connectedComponentIn_eq hz').symm
  rw [heq] at hyC
  have hcl : realPt y ∈ closure (onSphere p.dom) :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨(y : ℂ), hyC, rfl⟩
  rcases N6_6Region.closed_cases hp hcl with hdom | hbase | ⟨u, -, hu⟩
  · obtain ⟨c, hc, hce⟩ := hdom
    have hcy : c = (y : ℂ) := OnePoint.coe_injective hce
    have him : 0 < c.im := (N9_8.dom_subset hp hc).1
    rw [hcy, Complex.ofReal_im] at him
    exact lt_irrefl 0 him
  · obtain ⟨r, hr, hre⟩ := hp.2.2.2.2.2.1 hbase
    have hry : r = y := N4_5D.realPt_inj hre
    rw [hside] at hr
    have : 0 < y := by simpa [Side.ray, Side.sign, hry] using hr
    linarith
  · exact hyn (by change realPt y ∈ L₀.trace; rw [← hu]; exact N9_8.run_mem_trace L₀ u)

/-- A left pocket of `R` is disjoint from `InteractingSLE.rightSideOf R.finiteTrace`. -/
theorem disjoint_left_pocket_rightSideOf {R : Curve} {p : Pocket}
    (hp : p.ofChord R) (hside : p.side = .left) :
    Disjoint (points p.dom) (InteractingSLE.rightSideOf R.finiteTrace) := by
  refine disjoint_left.2 fun z hz hzR => ?_
  obtain ⟨_, y, hy, hyn, hyC⟩ := hzR
  obtain ⟨w, _, hcomp⟩ := hp.2.2.2.1
  have heq : connectedComponentIn (QuantumZipper.H \ R.finiteTrace) z = points p.dom := by
    have hz' : z ∈ connectedComponentIn (QuantumZipper.H \ R.finiteTrace) w := by
      convert hz using 1; exact hcomp.symm
    rw [hcomp]
    exact (connectedComponentIn_eq hz').symm
  rw [heq] at hyC
  have hcl : realPt y ∈ closure (onSphere p.dom) :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨(y : ℂ), hyC, rfl⟩
  rcases N6_6Region.closed_cases hp hcl with hdom | hbase | ⟨u, -, hu⟩
  · obtain ⟨c, hc, hce⟩ := hdom
    have hcy : c = (y : ℂ) := OnePoint.coe_injective hce
    have him : 0 < c.im := (N9_8.dom_subset hp hc).1
    rw [hcy, Complex.ofReal_im] at him
    exact lt_irrefl 0 him
  · obtain ⟨r, hr, hre⟩ := hp.2.2.2.2.2.1 hbase
    have hry : r = y := N4_5D.realPt_inj hre
    rw [hside] at hr
    have : y < 0 := by simpa [Side.ray, Side.sign, hry] using hr
    linarith
  · exact hyn (by change realPt y ∈ R.trace; rw [← hu]; exact N9_8.run_mem_trace R u)

/-- Deterministic chamber construction: given `R` with `FreeLeft R ∧ overOne R`, `(x₁, x₂)` from
`arc_preimage_Icc`, and `L₀` simple half-plane chord missing `[x₁, x₂]` while visiting `(0, x₁)`
and `(x₂, ∞)`, constructs `C : Chamber` witnessing `freeArc (L₀.map (incident R (-1)).chart, R)`. -/
theorem freeArc_of_avoid_arc {R L₀ : Curve} (hR : FreeLeft R) (hov : overOne R)
    {x₁ x₂ u₀ v₀ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (harc : ((incident R 1).arc R).trace = (incident R (-1)).chart '' (realPt '' Icc x₁ x₂))
    (hLs : L₀.Simple) (hLh : halfChord L₀)
    (hmiss : Disjoint L₀.realTrace (Icc x₁ x₂))
    (hu0 : 0 < u₀) (hux : u₀ < x₁) (hxv : x₂ < v₀)
    (huL : u₀ ∈ L₀.realTrace) (hvL : v₀ ∈ L₀.realTrace) :
    freeArc (L₀.map (incident R (-1)).chart, R) := by
  let D₀ := incident R (-1)
  let L := L₀.map D₀.chart
  have hD₀ : D₀.ofChord R := hR.incident_base.1
  have hD₀_sc : StripChart D₀.chart (onSphere D₀.dom) (R.run D₀.first) (R.run D₀.last) :=
    hD₀.2.2.2.2.1
  have hD₀_pc : ContinuousOn D₀.chart (closure half) := hD₀_sc.1.1.2
  have hD₀_pi : InjOn D₀.chart (closure half) := hD₀_sc.2
  have hD₀_np : pole ∉ onSphere D₀.dom := fun h => by
    obtain ⟨w, _, hw⟩ := h; exact OnePoint.coe_ne_infty w hw
  have hD₀_dom_sub : onSphere D₀.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ ⟨w, (N9_8.dom_subset hD₀ hw).1, rfl⟩
  -- Construct the incident right pocket `p* = incident L₀ x₁` with base `(a, b) ⊇ [x₁, x₂]`
  obtain ⟨a, b, ha0, hax1, hx2b, hp, hpside, hpent, hpext, hpbase⟩ :=
    pocket_of_avoid_Icc hLs hLh hx₁ hx₁₂ hmiss hu0 hux hxv huL hvL
  set p := incident L₀ x₁
  have hp_dom_sub : onSphere p.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ ⟨w, (N9_8.dom_subset hp hw).1, rfl⟩
  have hp_np : pole ∉ onSphere p.dom := fun h => by
    obtain ⟨w, _, hw⟩ := h; exact OnePoint.coe_ne_infty w hw
  have hp_sc : StripChart p.chart (onSphere p.dom) (realPt a) (realPt b) := by
    have h := hp.2.2.2.2.1
    rw [show L₀.run p.first = realPt a from hp.2.2.2.2.1.1.2.1.symm.trans hpent,
      show L₀.run p.last = realPt b from hp.2.2.2.2.1.1.2.2.symm.trans hpext] at h
    exact h
  -- Define `C : Chamber`
  let C : Chamber := ⟨D₀.chart '' onSphere p.dom, D₀.chart (realPt b), D₀.chart (realPt a)⟩
  -- 1. `C.marked` via `N17_2Comp.stripChart_comp`
  have hsc1 : StripChart (p.chart ∘ exchange) (onSphere p.dom) (realPt b) (realPt a) := by
    have h := N17_2Comp.stripChart_comp hp_np hp_sc stripChart_exchange subset_rfl
    rw [hp_sc.1.1.1.2.2.1.image_eq, hp_sc.1.2.1, hp_sc.1.2.2] at h
    exact h
  have hscC : StripChart (D₀.chart ∘ (p.chart ∘ exchange)) C.U C.enter C.leave :=
    N17_2Comp.stripChart_comp hD₀_np hD₀_sc hsc1 hp_dom_sub
  -- 2. Precedence and trace identities for `L` and `R`
  obtain ⟨hLs', hLtr, hLprec, hLbet_tr, hLbet_open⟩ := map_between_of_stripChart hR hLs hLh hp
  rw [hpent, hpext] at hLprec hLbet_tr hLbet_open
  obtain ⟨hRprec, hRbet_tr, hRbet_open⟩ := freeLeft_right_bank_order hR ha0 (hax1.trans (hx₁₂.trans hx2b))
  -- 3. `frontier C.U = l.trace ∪ r.trace` and `Disjoint l.openTrace r.openTrace`
  have hCU_open : IsOpen C.U := hscC.1.1.1.2.1.1
  have hCU_conn : IsConnected C.U := hscC.1.1.1.2.1.2
  have hCU_sub_D₀ : C.U ⊆ onSphere D₀.dom := by
    rintro _ ⟨z, hz, rfl⟩
    exact hD₀_sc.1.1.1.2.2.1.mapsTo (hp_dom_sub hz)
  have hcl_p : closure (onSphere p.dom) = onSphere p.dom ∪ p.base ∪ (p.arc L₀).trace := by
    apply Subset.antisymm
    · intro z hz
      rcases N6_6Region.closed_cases hp hz with h1 | h2 | ⟨u, hu, huL⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · right; rw [Pocket.arc, N15_1.trace_part L₀ hp.1 hp.2.1.le hp.2.2.1]; exact ⟨u, hu, huL⟩
    · refine union_subset (union_subset subset_closure (N6_6Region.base_closure hp)) ?_
      rw [Pocket.arc, N15_1.trace_part L₀ hp.1 hp.2.1.le hp.2.2.1]
      rintro _ ⟨u, hu, rfl⟩
      exact (N6_6Region.run_mem hp hLs ⟨hp.1.trans hu.1, hu.2.trans hp.2.2.1⟩).2 hu
  have hcl_CU : closure C.U = D₀.chart '' closure (onSphere p.dom) := by
    apply Subset.antisymm
    · refine (N19_2.closure_subset_image hscC).trans ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨(p.chart ∘ exchange) z, N19_2.image_closure_subset hsc1 ⟨z, hz, rfl⟩, rfl⟩
    · exact (hD₀_pc.mono (closure_minimal (hp_dom_sub.trans subset_closure) isClosed_closure)).image_closure
  have ha_arc : realPt a ∈ (p.arc L₀).trace := by
    rw [Pocket.arc, N15_1.trace_part L₀ hp.1 hp.2.1.le hp.2.2.1]
    exact ⟨p.first, left_mem_Icc.2 hp.2.1.le, hp.2.2.2.2.1.1.2.1.symm.trans hpent⟩
  have hb_arc : realPt b ∈ (p.arc L₀).trace := by
    rw [Pocket.arc, N15_1.trace_part L₀ hp.1 hp.2.1.le hp.2.2.1]
    exact ⟨p.last, right_mem_Icc.2 hp.2.1.le, hp.2.2.2.2.1.1.2.2.symm.trans hpext⟩
  have hfr_CU : frontier C.U = (L.between C.leave C.enter).trace ∪ (R.between C.leave C.enter).trace := by
    rw [frontier, hCU_open.interior_eq, hcl_CU, hcl_p, hLbet_tr, hRbet_tr]
    ext z; simp only [mem_diff, mem_image, mem_union]
    constructor
    · rintro ⟨⟨w, (hw | hw) | hw, rfl⟩, hnot⟩
      · exact (hnot ⟨w, hw, rfl⟩).elim
      · rw [hpbase] at hw
        obtain ⟨y, hy, rfl⟩ := hw
        exact Or.inr ⟨realPt y, ⟨y, Ioo_subset_Icc_self hy, rfl⟩, rfl⟩
      · exact Or.inl ⟨w, hw, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
      · refine ⟨⟨w, Or.inr hw, rfl⟩, fun ⟨u, hu, heq⟩ => ?_⟩
        have hwcl : w ∈ closure half := hLh.2.2 (by
          rw [Pocket.arc, N15_1.trace_part L₀ hp.1 hp.2.1.le hp.2.2.1] at hw
          obtain ⟨t, ht, rfl⟩ := hw; exact N9_8.run_mem_trace L₀ t)
        have hwu : u = w := hD₀_pi (hp_dom_sub hu |> subset_closure) hwcl heq
        subst hwu
        have : u ∈ L₀.trace := by
          rw [Pocket.arc, N15_1.trace_part L₀ hp.1 hp.2.1.le hp.2.2.1] at hw
          obtain ⟨t, ht, rfl⟩ := hw; exact N9_8.run_mem_trace L₀ t
        exact (N6_6Region.dom_in hp hu).2 this
      · refine ⟨⟨realPt y, ?_, rfl⟩, fun ⟨u, hu, heq⟩ => ?_⟩
        · rcases hy.1.eq_or_lt with rfl | hay
          · exact Or.inr ha_arc
          · rcases hy.2.eq_or_lt with rfl | hyb
            · exact Or.inr hb_arc
            · exact Or.inl (Or.inr (by rw [hpbase]; exact ⟨y, ⟨hay, hyb⟩, rfl⟩))
        · have hwu : u = realPt y :=
            hD₀_pi (hp_dom_sub hu |> subset_closure) (N9_8.realPt_mem_closure_half y) heq
          subst hwu
          obtain ⟨c, hc, hce⟩ := hp_dom_sub hu
          have hcy : c = (y : ℂ) := OnePoint.coe_injective hce
          have him : 0 < c.im := hc
          rw [hcy, Complex.ofReal_im] at him
          exact lt_irrefl 0 him
  have hdis_open : Disjoint (L.between C.leave C.enter).openTrace (R.between C.leave C.enter).openTrace := by
    rw [hLbet_open, hRbet_open, ← hpbase, Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    have hw₁cl : w₁ ∈ closure half := hLh.2.2 (by
      rw [Pocket.arc, N15_1.openTrace_part' hLs hp.1 hp.2.1 hp.2.2.1] at hw₁
      obtain ⟨t, _, rfl⟩ := hw₁; exact N9_8.run_mem_trace L₀ t)
    have hw₂cl : w₂ ∈ closure half := by
      rw [hpbase] at hw₂; obtain ⟨y, _, rfl⟩ := hw₂; exact N9_8.realPt_mem_closure_half y
    have h12 : w₂ = w₁ := hD₀_pi hw₂cl hw₁cl heq
    subst h12
    have hmem : w₂ ∈ L₀.trace := by
      rw [Pocket.arc, N15_1.openTrace_part' hLs hp.1 hp.2.1 hp.2.2.1] at hw₁
      obtain ⟨t, _, rfl⟩ := hw₁; exact N9_8.run_mem_trace L₀ t
    exact disjoint_left.1 hp.2.2.2.2.2.2.1 hw₂ hmem
  -- 4. `∃ V ∈ betweenComponents R.finiteTrace L.finiteTrace, C.U = pt '' V`
  let V : Set ℂ := ((↑) : ℂ → Sph) ⁻¹' C.U
  have hCU_eq_V : C.U = pt '' V := by
    ext z; constructor
    · intro hz
      obtain ⟨w, _, rfl⟩ := hD₀_dom_sub (hCU_sub_D₀ hz)
      exact ⟨w, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact hw
  have hV_sub_H : V ⊆ QuantumZipper.H \ (R.finiteTrace ∪ L.finiteTrace) := by
    intro w hw
    have hwD : pt w ∈ onSphere D₀.dom := hCU_sub_D₀ hw
    obtain ⟨w', hw', heq⟩ := hwD
    have hww' : w' = w := OnePoint.coe_injective heq
    have hw_dom : w ∈ points D₀.dom := hww' ▸ hw'
    refine ⟨(N9_8.dom_subset hD₀ hw_dom).1, ?_⟩
    rintro (hRmem | hLmem)
    · exact (N9_8.dom_subset hD₀ hw_dom).2 hRmem
    · obtain ⟨u, hu, heq'⟩ := hw
      have hLm' : pt w ∈ L.trace := hLmem
      rw [hLtr] at hLm'
      obtain ⟨v, hvL, hvq⟩ := hLm'
      have huv : u = v := hD₀_pi (hp_dom_sub hu |> subset_closure) (hLh.2.2 hvL) (heq'.trans hvq.symm)
      subst huv
      exact (N6_6Region.dom_in hp hu).2 hvL
  have hV_open : IsOpen V := hCU_open.preimage OnePoint.continuous_coe
  have hV_conn : IsConnected V := by
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := hCU_conn.nonempty
      rw [hCU_eq_V] at hz; obtain ⟨w, hw, _⟩ := hz; exact ⟨w, hw⟩
    · exact (OnePoint.isOpenEmbedding_coe.isPreconnected_image).mp
        (by change IsPreconnected (pt '' V); rw [← hCU_eq_V]; exact hCU_conn.isPreconnected)
  obtain ⟨z₀, hz₀V⟩ := hV_conn.nonempty
  have hV_eq_comp : V = connectedComponentIn (QuantumZipper.H \ (R.finiteTrace ∪ L.finiteTrace)) z₀ := by
    apply Subset.antisymm
    · exact hV_conn.isPreconnected.subset_connectedComponentIn hz₀V hV_sub_H
    · refine (isPreconnected_connectedComponentIn (F := QuantumZipper.H \ (R.finiteTrace ∪ L.finiteTrace))
        (x := z₀)).subset_of_closure_inter_subset hV_open
        ⟨z₀, mem_connectedComponentIn (hV_sub_H hz₀V), hz₀V⟩ ?_
      rintro w ⟨hwcl, hwC⟩
      have hwX := connectedComponentIn_subset _ _ hwC
      by_contra hwnV
      have hfr : pt w ∈ frontier C.U := by
        refine ⟨by rw [hCU_eq_V]; exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hwcl, rfl⟩, ?_⟩
        rw [hCU_open.interior_eq, hCU_eq_V]
        rintro ⟨c, hc, hce⟩; exact hwnV (OnePoint.coe_injective hce ▸ hc)
      rw [hfr_CU] at hfr
      rcases hfr with hLfr | hRfr
      · exact hwX.2 (Or.inr (by
          change pt w ∈ L.trace
          rw [hLbet_tr] at hLfr
          obtain ⟨u, hu, hwu⟩ := hLfr
          rw [hLtr]; refine ⟨u, ?_, hwu⟩
          rw [Pocket.arc, N15_1.trace_part L₀ hp.1 hp.2.1.le hp.2.2.1] at hu
          obtain ⟨t, _, rfl⟩ := hu; exact N9_8.run_mem_trace L₀ t))
      · exact hwX.2 (Or.inl (by
          change pt w ∈ R.trace
          rw [hRbet_tr] at hRfr
          obtain ⟨_, ⟨y, hy, rfl⟩, hwy⟩ := hRfr
          have hy0 : 0 < y := ha0.trans_le hy.1
          have hmem : D₀.chart (realPt y) ∈ R.openTrace := by
            rw [← hR.bank_right]
            exact ⟨realPt y, ⟨y, by show 0 < Side.right.sign * y; simp [Side.sign, hy0], rfl⟩, rfl⟩
          obtain ⟨t, ht, hte⟩ := hmem
          exact ⟨t, Ioo_subset_Icc_self ht, hte.trans hwy⟩))
  have hz₀_notR : z₀ ∉ InteractingSLE.rightSideOf R.finiteTrace := by
    have hz₀D : z₀ ∈ points D₀.dom := by
      obtain ⟨w, hw, heq⟩ := hCU_sub_D₀ hz₀V
      exact OnePoint.coe_injective heq ▸ hw
    exact disjoint_left.1 (disjoint_left_pocket_rightSideOf hD₀ hR.side_eq) hz₀D
  have hz₀_notL : z₀ ∉ InteractingSLE.leftSideOf L.finiteTrace := by
    -- Clopen separation via `W_L = pt ⁻¹' (D₀.chart '' (pt '' leftSideOf L₀.finiteTrace))` in `H \ L.finiteTrace`
    let W_L : Set ℂ := ((↑) : ℂ → Sph) ⁻¹' (D₀.chart '' (pt '' InteractingSLE.leftSideOf L₀.finiteTrace))
    have hL₀_left_open : IsOpen (InteractingSLE.leftSideOf L₀.finiteTrace) :=
      InteractingSLE.Theorem14.SB.isOpen_leftSideOf
        (by simpa [(N9_8.isClosed_finiteTrace L₀).closure_eq] using inter_subset_left)
    have hWL_open : IsOpen W_L :=
      (N17_2Comp.isOpen_image hD₀_np hD₀_sc
        (OnePoint.isOpenMap_coe _ hL₀_left_open)
        (fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, hw.1.1, rfl⟩)).preimage OnePoint.continuous_coe
    have hWL_sub : W_L ⊆ QuantumZipper.H \ L.finiteTrace := by
      rintro w ⟨_, ⟨u, huL, rfl⟩, hDu⟩
      have hDu_dom : (w : Sph) ∈ onSphere D₀.dom := by
        rw [← hDu]; exact hD₀_sc.1.1.1.2.2.1.mapsTo ⟨u, huL.1.1, rfl⟩
      obtain ⟨w', hw', heq⟩ := hDu_dom
      refine ⟨(N9_8.dom_subset hD₀ (OnePoint.coe_injective heq ▸ hw')).1, fun hLmem => ?_⟩
      have hLm' : pt w ∈ L.trace := hLmem
      rw [hLtr] at hLm'
      obtain ⟨v, hvL, hvq⟩ := hLm'
      have huv : pt u = v := hD₀_pi (subset_closure ⟨u, huL.1.1, rfl⟩) (hLh.2.2 hvL) (hDu.trans hvq.symm)
      exact huL.1.2 (by change pt u ∈ L₀.trace; rw [huv]; exact hvL)
    have hWL_cl : closure W_L ∩ (QuantumZipper.H \ L.finiteTrace) ⊆ W_L := by
      rintro w ⟨hwcl, hwH, hwL⟩
      have hpt_cl : pt w ∈ closure (onSphere D₀.dom) := by
        refine closure_mono ?_ (image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hwcl, rfl⟩)
        rintro _ ⟨c, ⟨_, ⟨u, hu, rfl⟩, hDu⟩, rfl⟩
        exact hDu ▸ hD₀_sc.1.1.1.2.2.1.mapsTo ⟨u, hu.1.1, rfl⟩
      rcases N6_6Region.closed_cases hD₀ hpt_cl with hdom | hbase | ⟨t, ht, hRt⟩
      · obtain ⟨u, hu, hDu⟩ := hD₀_sc.1.1.1.2.2.1.surjOn hdom
        obtain ⟨u0, hu0H, rfl⟩ := hu
        have hu0_notL : u0 ∉ L₀.finiteTrace := fun h =>
          hwL (by change pt w ∈ L.trace; rw [hLtr]; exact ⟨pt u0, h, hDu⟩)
        have hu0_cl : u0 ∈ closure (InteractingSLE.leftSideOf L₀.finiteTrace) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          let U := D₀.chart '' (pt '' (Metric.ball u0 ε ∩ QuantumZipper.H))
          have hUo : IsOpen U := N17_2Comp.isOpen_image hD₀_np hD₀_sc
            (OnePoint.isOpenMap_coe _ (Metric.isOpen_ball.inter N1_1.isOpen_H))
            (fun _ ⟨c, hc, hce⟩ => hce ▸ ⟨c, hc.2, rfl⟩)
          have hwU : w ∈ ((↑) : ℂ → Sph) ⁻¹' U :=
            ⟨pt u0, ⟨u0, ⟨Metric.mem_ball_self hε, hu0H⟩, rfl⟩, hDu⟩
          obtain ⟨w', hw'U, hw'WL⟩ := mem_closure_iff.1 hwcl (((↑) : ℂ → Sph) ⁻¹' U)
            (hUo.preimage OnePoint.continuous_coe) hwU
          obtain ⟨_, ⟨c₁, hc₁, rfl⟩, hDc₁⟩ := hw'U
          obtain ⟨_, ⟨c₂, hc₂, rfl⟩, hDc₂⟩ := hw'WL
          have hc12 : c₁ = c₂ := OnePoint.coe_injective
            (hD₀_pi (subset_closure ⟨c₁, hc₁.2, rfl⟩) (subset_closure ⟨c₂, hc₂.1.1, rfl⟩) (hDc₁.trans hDc₂.symm))
          exact ⟨c₂, hc₂, by rw [← hc12, dist_comm]; exact hc₁.1⟩
        have hu0_left : u0 ∈ InteractingSLE.leftSideOf L₀.finiteTrace := by
          obtain ⟨u1, hu1C, hu1L⟩ := mem_closure_iff.1 hu0_cl
            (connectedComponentIn (QuantumZipper.H \ L₀.finiteTrace) u0)
            ((N1_1.isOpen_H.sdiff (N9_8.isClosed_finiteTrace L₀)).connectedComponentIn)
            (mem_connectedComponentIn ⟨hu0H, hu0_notL⟩)
          obtain ⟨_, y, hy, hyn, hyC⟩ := hu1L
          refine ⟨⟨hu0H, hu0_notL⟩, y, hy, hyn, ?_⟩
          rwa [connectedComponentIn_eq hu1C]
        exact ⟨pt u0, ⟨u0, hu0_left, rfl⟩, hDu⟩
      · exfalso
        obtain ⟨r, _, hre⟩ := hD₀.2.2.2.2.2.1 hbase
        have hwr : w = (r : ℂ) := OnePoint.coe_injective hre.symm
        have him : 0 < w.im := hwH
        rw [hwr, Complex.ofReal_im] at him
        exact lt_irrefl 0 him
      · exfalso
        have ht0 : t ≠ 0 := fun h => by
          rw [h, show R.run 0 = pt 0 from hR.2.1.1] at hRt
          have hw0 : w = 0 := OnePoint.coe_injective hRt.symm
          have him : 0 < w.im := hwH
          rw [hw0, Complex.zero_im] at him; exact lt_irrefl 0 him
        have ht1 : t ≠ 1 := fun h => by
          rw [h, show R.run 1 = pole from hR.2.1.2.1] at hRt
          exact OnePoint.coe_ne_infty w hRt.symm
        have hopenR : pt w ∈ R.openTrace :=
          ⟨t, ⟨lt_of_le_of_ne (hD₀.1.trans ht.1) ht0.symm, lt_of_le_of_ne (ht.2.trans hD₀.2.2.1) ht1⟩, hRt⟩
        rw [← hR.bank_right] at hopenR
        obtain ⟨_, ⟨x, hxr, rfl⟩, hDx⟩ := hopenR
        have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hxr
        have hx_off : realPt x ∉ L₀.trace := fun h => hwL (by change pt w ∈ L.trace; rw [hLtr]; exact ⟨realPt x, h, hDx⟩)
        obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hLs hLh.1 hLh.2.1 hLh.2.2 hx_off
        have hqside : q.side = .right :=
          N6_6.side_eq_of_sign (N6_6.ispec_sign hq) (by show 0 < Side.right.sign * x; simp [Side.sign, hx0])
        obtain ⟨U₁, hU₁o, hxU₁, hU₁sub⟩ := N6_6Region.half_near (N6_6Region.dom_region hq.1).1
          (N6_6Region.dom_closed hq.1) hx_off (N6_6Region.base_closure hq.1 hq.2.1)
          ((N6_6Region.dom_in hq.1).trans sdiff_subset)
        have hinv_cont := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hD₀_pc hD₀_pi
        have hinv_w : InverseOn D₀.chart (closure half) (pt w) = realPt x := by
          rw [← hDx]; exact N6_6Branch.inverse_at hD₀ (N9_8.realPt_mem_closure_half x)
        have hpre := (hinv_cont (pt w) ⟨realPt x, N9_8.realPt_mem_closure_half x, hDx⟩)
        rw [ContinuousWithinAt, hinv_w] at hpre
        obtain ⟨V₁, hV₁o, hwV₁, hV₁sub⟩ := mem_nhdsWithin.1 (hpre (hU₁o.mem_nhds hxU₁))
        obtain ⟨w', hw'V₁, hw'WL⟩ := mem_closure_iff.1 hwcl (((↑) : ℂ → Sph) ⁻¹' V₁)
          (hV₁o.preimage OnePoint.continuous_coe) hwV₁
        obtain ⟨_, ⟨u, huL, rfl⟩, hDu⟩ := hw'WL
        have huU₁ : pt u ∈ U₁ := by
          have h1 : InverseOn D₀.chart (closure half) (pt w') = pt u := by
            have := N6_6Branch.inverse_at hD₀ (subset_closure ⟨u, huL.1.1, rfl⟩)
            rw [hDu] at this; exact this
          rw [← h1]
          exact hV₁sub ⟨hw'V₁, ⟨pt u, subset_closure ⟨u, huL.1.1, rfl⟩, hDu⟩⟩
        have hu_dom : u ∈ points q.dom := by
          obtain ⟨c, hc, hce⟩ := hU₁sub ⟨huU₁, ⟨u, huL.1.1, rfl⟩⟩
          exact OnePoint.coe_injective hce ▸ hc
        exact disjoint_left.1 (disjoint_right_pocket_leftSideOf hq.1 hqside) hu_dom huL
    -- Now if `z₀ ∈ leftSideOf L.finiteTrace`, its component meets `W_L` near a negative real point `y`,
    -- forcing `z₀ ∈ W_L` by clopenness, contradicting `disjoint_right_pocket_leftSideOf hp hpside`!
    intro hz₀L
    obtain ⟨_, y, hy, hyn, hyC⟩ := hz₀L
    have hy_base : realPt y ∈ D₀.base := by
      rw [hR.incident_base.2]
      exact ⟨y, by show 0 < Side.left.sign * y; simp [Side.sign]; linarith, rfl⟩
    have ⟨_, ⟨x, hxr, rfl⟩, hDx⟩ := hy_base
    have hxneg : x < 0 := by
      rw [hR.side_eq] at hxr; simpa [Side.ray, Side.sign] using hxr
    have hx_off : realPt x ∉ L₀.trace := fun h => hyn (by change pt (y : ℂ) ∈ L.trace; rw [hLtr]; exact ⟨realPt x, h, hDx⟩)
    obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hLs hLh.1 hLh.2.1 hLh.2.2 hx_off
    have hq_left : points q.dom ⊆ InteractingSLE.leftSideOf L₀.finiteTrace := fun u hu => by
      obtain ⟨w, _, hcomp⟩ := hq.1.2.2.2.1
      have heq : connectedComponentIn (QuantumZipper.H \ L₀.finiteTrace) u = points q.dom := by
        have hu' : u ∈ connectedComponentIn (QuantumZipper.H \ L₀.finiteTrace) w := by
          convert hu using 1; exact hcomp.symm
        rw [hcomp]; exact (connectedComponentIn_eq hu').symm
      refine ⟨N9_8.dom_subset hq.1 hu, x, hxneg, hx_off, ?_⟩
      rw [heq]
      exact N9_8.mem_closure_points hq
    obtain ⟨U₁, hU₁o, hxU₁, hU₁sub⟩ := N6_6Region.half_near (N6_6Region.dom_region hq.1).1
      (N6_6Region.dom_closed hq.1) hx_off (N6_6Region.base_closure hq.1 hq.2.1)
      ((N6_6Region.dom_in hq.1).trans sdiff_subset)
    obtain ⟨U₂, hU₂o, hyU₂, hU₂sub⟩ := N6_6Region.half_near (N6_6Region.dom_region hD₀).1
      (N6_6Region.dom_closed hD₀) (fun h => disjoint_left.1 hD₀.2.2.2.2.2.2.1 hy_base h)
      (N6_6Region.base_closure hD₀ hy_base) ((N6_6Region.dom_in hD₀).trans sdiff_subset)
    have hinv_cont := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hD₀_pc hD₀_pi
    have hinv_y : InverseOn D₀.chart (closure half) (realPt y) = realPt x := by
      rw [← hDx]; exact N6_6Branch.inverse_at hD₀ (N9_8.realPt_mem_closure_half x)
    have hpre := hinv_cont (realPt y) ⟨realPt x, N9_8.realPt_mem_closure_half x, hDx⟩
    rw [ContinuousWithinAt, hinv_y] at hpre
    obtain ⟨V₁, hV₁o, hyV₁, hV₁sub⟩ := mem_nhdsWithin.1 (hpre (hU₁o.mem_nhds hxU₁))
    have hy_in : (y : ℂ) ∈ ((↑) : ℂ → Sph) ⁻¹' (V₁ ∩ U₂) := ⟨hyV₁, hyU₂⟩
    obtain ⟨w, hwVU, hwC⟩ := mem_closure_iff.1 hyC (((↑) : ℂ → Sph) ⁻¹' (V₁ ∩ U₂))
      ((hV₁o.inter hU₂o).preimage OnePoint.continuous_coe) hy_in
    have hwH : w ∈ QuantumZipper.H := (connectedComponentIn_subset _ _ hwC).1
    have hw_dom : pt w ∈ onSphere D₀.dom := hU₂sub ⟨hwVU.2, ⟨w, hwH, rfl⟩⟩
    obtain ⟨u, hu, hDu⟩ := hD₀_sc.1.1.1.2.2.1.surjOn hw_dom
    obtain ⟨u0, hu0H, rfl⟩ := hu
    have hu_in_U₁ : pt u0 ∈ U₁ := by
      have h1 : InverseOn D₀.chart (closure half) (pt w) = pt u0 := by
        rw [← hDu]; exact N6_6Branch.inverse_at hD₀ (subset_closure ⟨u0, hu0H, rfl⟩)
      rw [← h1]
      exact hV₁sub ⟨hwVU.1, ⟨pt u0, subset_closure ⟨u0, hu0H, rfl⟩, hDu⟩⟩
    have hu0_q : u0 ∈ points q.dom := by
      obtain ⟨c, hc, hce⟩ := hU₁sub ⟨hu_in_U₁, ⟨u0, hu0H, rfl⟩⟩
      exact OnePoint.coe_injective hce ▸ hc
    have hwWL : w ∈ W_L := ⟨pt u0, ⟨u0, hq_left hu0_q, rfl⟩, hDu⟩
    have hcomp_sub : connectedComponentIn (QuantumZipper.H \ L.finiteTrace) z₀ ⊆ W_L :=
      (isPreconnected_connectedComponentIn (F := QuantumZipper.H \ L.finiteTrace) (x := z₀)).subset_of_closure_inter_subset
        hWL_open ⟨w, hwC, hwWL⟩
        (fun z hz => hWL_cl ⟨hz.1, connectedComponentIn_subset _ _ hz.2⟩)
    have hz₀WL : z₀ ∈ W_L := hcomp_sub (mem_connectedComponentIn ⟨(hV_sub_H hz₀V).1, fun h => (hV_sub_H hz₀V).2 (Or.inr h)⟩)
    obtain ⟨_, ⟨u1, hu1L, rfl⟩, hDu1⟩ := hz₀WL
    obtain ⟨u2, hu2p, hDu2⟩ := hz₀V
    have hu12 : pt u1 = u2 := hD₀_pi (subset_closure ⟨u1, hu1L.1.1, rfl⟩) (subset_closure (hp_dom_sub hu2p)) (hDu1.trans hDu2.symm)
    have hu1p : u1 ∈ points p.dom := by
      rw [← hu12] at hu2p
      obtain ⟨c, hc, hce⟩ := hu2p
      exact OnePoint.coe_injective hce ▸ hc
    exact disjoint_left.1 (disjoint_right_pocket_leftSideOf hp hpside) hu1p hu1L
  have hV_between : V ∈ InteractingSLE.betweenComponents R.finiteTrace L.finiteTrace :=
    ⟨z₀, hV_sub_H hz₀V, hz₀_notR, hz₀_notL, hV_eq_comp⟩
  -- 5. Assemble `freeArc (L, R)`
  refine ⟨C, ⟨⟨_, hscC⟩, ⟨V, hV_between, hCU_eq_V⟩, hLprec, hRprec, hfr_CU, hdis_open⟩, ?_, ?_⟩
  · rw [harc, hRbet_open]
    exact image_mono (image_mono fun x hx => ⟨hax1.trans_le hx.1, hx.2.trans_lt hx2b⟩)
  · rw [harc, hLtr, Set.disjoint_left]
    rintro _ ⟨_, ⟨x, hxI, rfl⟩, rfl⟩ ⟨v, hvL, hvq⟩
    have hxv' : v = realPt x := hD₀_pi (hLh.2.2 hvL) (N9_8.realPt_mem_closure_half x) hvq
    rw [hxv'] at hvL
    exact disjoint_left.1 hmiss hvL hxI

end IGBlueprint.Lib.N15_7
