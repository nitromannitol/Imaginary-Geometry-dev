import IGBlueprint.Lib.N72_9FinCovArg
import IGBlueprint.Lib.N72_11Fin

/-!
# Node 72.9, `SweepStep`: swallowed points are visited while the circle has a free point

`Fl U`: at every time `t` at which the circle has a free point, every point of the circle (other than `1`) off the closure of the free domain is on the trace.
`fl_marked`: it holds for the driver of the path of `boundaryConeExample`, from the steps of 72.11 (`c = 0 = crit 8`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinSwp
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (Whole)
open IGBlueprint.Lib.N72_2Fin.Fo (w_compact)
open IGBlueprint.Lib.N72_11Fin
open IGBlueprint.ConeProfile (markedLaw)

/-- **Swallowed points are visited**, for the driver `U`. -/
def Fl (U : Angle) : Prop := ∀ (t : ℝ≥0) (e y : ℝ), cis e ∈ closure (radialDomain U t) \ radialTip U '' Icc 0 t →
  cis y ∉ closure (radialDomain U t) → cis y ≠ 1 → cis y ∈ radialTip U '' Icc 0 t

/-- Every angle in one turn. -/
theorem angle_turn (y : ℝ) : ∃ a ∈ Ico (0 : ℝ) fullTurn, cis a = cis y := by
  have h0 := toIcoMod_mem_Ico Real.two_pi_pos 0 y
  refine ⟨toIcoMod Real.two_pi_pos 0 y, by simpa [fullTurn] using h0, ?_⟩
  unfold cis
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-toIcoDiv Real.two_pi_pos 0 y, ?_⟩
  rw [toIcoMod]; push_cast; rw [zsmul_eq_mul]; ring

theorem ex_mark (a : ℝ) (ha : a ≠ boundaryConeExample.closing) : ¬IGBlueprint.Lib.N72_11Fin.circleMark boundaryConeExample a := by
  rintro (h | ⟨b, h⟩ | ⟨b, h⟩)
  · exact ha h
  · simp [boundaryConeExample, Word.bare, Word.atSide, Side.select] at h
  · simp [boundaryConeExample, Word.bare, Word.atSide, Side.select] at h

theorem bare_cum (s : Side) (r : ℝ) : Word.bare.cum s r = 0 := by
  cases s <;> exact Fin.sum_univ_zero (fun i : Fin 0 => if |(([] : Marks).get i).1| ≤ r then (([] : Marks).get i).2 else 0)

theorem ex_sum (s : Side) (a : ℝ) : ConeProfile.sideSum boundaryConeExample s a = 0 := by
  have h : ConeProfile.clockwiseSum boundaryConeExample a = 0 := by
    unfold ConeProfile.clockwiseSum
    rw [N72_9FinCov.ex_c]
    have h1 : ∀ s r, boundaryConeExample.word.cum s r = 0 := bare_cum
    rw [h1, h1]; simp
  unfold ConeProfile.sideSum
  rw [h, N72_9FinCov.ex_c]
  cases s <;> simp [Side.select]

/-- The sum of a word is continuous from the right. -/
theorem cum_right_near (w : Word) (s : Side) (r : ℝ) : ∀ᶠ r' in 𝓝[>] r, w.cum s r' = w.cum s r := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ r' in 𝓝[>] r, (|((w.atSide s).get i).1| ≤ r' ↔ |((w.atSide s).get i).1| ≤ r) := fun i => by
    rcases le_or_gt |((w.atSide s).get i).1| r with h | h
    · filter_upwards [self_mem_nhdsWithin] with r' hr'
      exact iff_of_true (h.trans (le_of_lt hr')) h
    · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h)] with r' hr'
      exact iff_of_false (not_le.2 hr') (not_le.2 h)
  filter_upwards [eventually_all.2 h] with r' hr'
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => by simp only [hr' i]

/-- **All sums of a frame of the example are `0`.** -/
theorem frame_cum {d : N72_2Fin.Frame} (g : d.Good boundaryConeExample) {θ : ℝ → ℝ} (hθ : Turn d.chart d.e θ) (s : Side) {r : ℝ} (hr : 0 < r) :
    d.word.cum s r = 0 := by
  have hz : ∀ z : ℝ, 0 < z → ∃ y ∈ s.ray, y ≠ 0 ∧ |y| = z ∧ (s = .right → y = z) ∧ (s = .left → y = -z) := fun z hz => by
    cases s
    · exact ⟨-z, mem_left.2 (neg_lt_zero.2 hz), (neg_lt_zero.2 hz).ne, by rw [abs_neg, abs_of_pos hz], by simp, by simp⟩
    · exact ⟨z, mem_right.2 hz, hz.ne', abs_of_pos hz, by simp, by simp⟩
  have key : ∀ z : ℝ, 0 < z → d.word.cum s z ≠ 0 → ∃ y ∈ s.ray, |y| = z ∧ θ y = boundaryConeExample.closing := fun z h0 h => by
    obtain ⟨y, h1, h2, h3, -⟩ := hz z h0
    refine ⟨y, h1, h3, ?_⟩
    by_contra hn
    obtain ⟨h4, h5⟩ := hθ.mem y h2
    have := (g.marks s y h1 _ h4 h5).2 (ex_mark _ hn)
    rw [h3, ex_sum] at this
    exact h this
  by_contra hn
  obtain ⟨y₁, h1, h2, h3⟩ := key r hr hn
  obtain ⟨r', h4, h5⟩ := ((cum_right_near d.word s r).and self_mem_nhdsWithin).exists
  have h5' : r < r' := h5
  obtain ⟨y₂, h6, h7, h8⟩ := key r' (hr.trans h5') (by rw [h4]; exact hn)
  have : y₁ = y₂ := by
    cases s
    · exact hθ.monoL.injOn (mem_left.1 h1) (mem_left.1 h6) (h3.trans h8.symm)
    · exact hθ.monoR.injOn (mem_right.1 h1) (mem_right.1 h6) (h3.trans h8.symm)
  rw [← h2, ← h7, this] at h5'
  exact lt_irrefl _ h5'

/-- **The path of the example visits its swallowed points.** -/
theorem fl_marked : ∀ᵐ x ∂markedLaw boundaryConeExample, Fl x.1.W := by
  have hp : boundaryConeExample.good := N72_9Fin.Cut.ex_good (half_pos N72_9Fin.Cut.period_pos)
  have hc : -2 < boundaryConeExample.c := by rw [N72_9FinCov.ex_c]; norm_num
  obtain ⟨E, hE, hgood, hae⟩ := nearStep boundaryConeExample hp hc
  have h1 : ∀ᵐ x ∂markedLaw boundaryConeExample, ∀ d ∈ E, Tail 8 d.word (d.path 8 x.2) ∧ Late (d.path 8 x.2) := by
    refine (ae_ball_iff hE).2 fun d hd => ?_
    have g := hgood d hd
    exact ae_of_ae_map g.meas (g.law.ae_le ((tailStep 8 d.word (by norm_num) g.legal).and (lateStep 8 d.word (by norm_num) g.legal)))
  filter_upwards [hae, h1] with x ⟨hr, hx⟩ hE1 t e y hF hn hy1
  change cis e ∈ closure (x.1.dom t) \ x.1.trace t at hF
  change cis y ∉ closure (x.1.dom t) at hn
  change cis y ∈ x.1.trace t
  obtain ⟨e₀, he₀, hee⟩ := angle_turn e
  obtain ⟨y₀, hy₀, hyy⟩ := angle_turn y
  rw [← hee] at hF
  rw [← hyy] at hn hy1 ⊢
  have hy0 : 0 < y₀ := lt_of_le_of_ne hy₀.1 fun h => hy1 (by rw [← h]; simp [cis])
  obtain ⟨d, hd, hdy, h2, τ, hτ, h3⟩ : ∃ d ∈ E, d.e ≠ y₀ ∧ cis d.e ∈ closure (x.1.dom t) \ x.1.trace t ∧
      ∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = ((d.path 8 x.2).part 0 τ).map d.chart := by
    rcases lt_trichotomy e₀ y₀ with h | h | h
    · obtain ⟨d, hd, h1, h2⟩ := hx t e₀ 0 y₀ hF le_rfl hy0 hy₀.2.le ⟨he₀.1, h.le⟩
      exact ⟨d, hd, h1.2.ne, h2⟩
    · exact absurd (h ▸ hF.1) hn
    · obtain ⟨d, hd, h1, h2⟩ := hx t e₀ y₀ fullTurn hF hy0.le hy₀.2 le_rfl ⟨h.le, he₀.2.le⟩
      exact ⟨d, hd, h1.1.ne', h2⟩
  have g := hgood d hd
  obtain ⟨θ, hθ⟩ := chartStep _ _ g.mem g.chart
  obtain ⟨y', hy', hθy⟩ : ∃ y' ≠ 0, θ y' = y₀ := by
    rcases lt_or_gt_of_ne hdy with h | h
    · obtain ⟨y', h1, h2⟩ := hθ.surjL y₀ ⟨h, hy₀.2⟩; exact ⟨y', h1.ne, h2⟩
    · obtain ⟨y', h1, h2⟩ := hθ.surjR y₀ ⟨hy0, h⟩; exact ⟨y', h1.ne', h2⟩
  have hpt : d.chart (realPt y') = cpt y₀ := by rw [(hθ.mem y' hy').2, hθy]
  obtain ⟨s, hs⟩ : ∃ s : Side, y' ∈ s.ray := by
    rcases lt_or_gt_of_ne hy' with h | h
    exacts [⟨.left, mem_left.2 h⟩, ⟨.right, mem_right.2 h⟩]
  -- near `y'` everything is swallowed and on the same ray
  have hray : ∀ᶠ z in 𝓝 y', z ∈ s.ray := by
    cases s
    · filter_upwards [gt_mem_nhds (mem_left.1 hs)] with z hz using mem_left.2 hz
    · filter_upwards [lt_mem_nhds (mem_right.1 hs)] with z hz using mem_right.2 hz
  have hy2 : cpt y₀ ∉ closure (pt '' x.1.dom t) := fun h => hn (by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; exact h)
  have hline : ∀ y : ℝ, realPt y ∈ closure half := fun y => N7_4Fin.pt_mem_closed (z := (y : ℂ)) (by simp)
  have hcont : Continuous fun z : ℝ => d.chart (realPt z) :=
    g.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) hline
  have hsw : ∀ᶠ z in 𝓝 y', d.chart (realPt z) ∉ closure (pt '' x.1.dom t) :=
    hcont.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds (by show d.chart (realPt y') ∈ _; rw [hpt]; exact hy2))
  obtain ⟨a, b, hab, hI⟩ := (mem_nhds_iff_exists_Ioo_subset.1 (hray.and hsw))
  have hR : Reread d.chart d.chart d.word s a b 0 := by
    refine ⟨0, le_rfl, fun r hr => frame_cum g hθ s hr, fun z hz => ⟨z, (hI hz).1, ?_, rfl⟩, fun u v hu huv hv => ⟨u, v, huv, fun z hz => ?_⟩⟩
    · refine abs_pos.2 fun h => ?_
      have := (hI hz).1
      rw [h] at this; have : 0 < s.sign * (0 : ℝ) := this; simp at this
    · have h4 := hI ⟨hu.trans_lt hz.1, hz.2.trans_le hv⟩
      refine ⟨⟨h4.1, abs_pos.2 fun h => ?_⟩, z, hz, rfl⟩
      have := h4.1
      rw [h] at this; have : 0 < s.sign * (0 : ℝ) := this; simp at this
  have h4 := (core hr g.chart g.inj h2 hτ h3 (hE1 d hd).1 (hE1 d hd).2 hR).1 (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact (hI hz).2) (by unfold crit; norm_num)
  have h5 : cpt y₀ ∈ x.1.path.trace := h4 ⟨_, ⟨y', hab, rfl⟩, hpt⟩
  have h6 := old_mem hr h5 hy2
  rw [hr.arc_trace] at h6
  obtain ⟨z, hz, h7⟩ := h6
  rwa [OnePoint.coe_injective h7] at hz

end IGBlueprint.Lib.N72_9FinSwp
