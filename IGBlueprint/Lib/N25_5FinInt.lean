import IGBlueprint.Lib.N25_5FinRead
import LQGMetric.Complex.HarmonicComp

/-! The difference of the two means in the bank chart is almost surely locally integrable up to the
diameter: its second moment at a point is bounded uniformly, by the reading of a radial bump of
radius comparable to the height of the point (Lib for node 25.5). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal ComplexConjugate
open IGBlueprint LQGMetric IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpFun bumpMass bumpMass_pos integral_mul_bumpFun_of_harmonic
  tsupport_bumpFun_subset contDiff_bumpFun bumpFun_nonneg bumpFun_le hasCompactSupport_bumpFun)

namespace IGBlueprint.Lib.N25_5Fin

open N25_5BankRectangle

/-! ### Geometry of the bump at a point -/

theorem bump_rect {w : ℂ} {δ u s : ℝ} (hw : w ∈ halfDisk u) (hδ : 0 < δ)
    (hs : u + 5 * δ ≤ s) : bankRect (w.re - 3 * δ) (w.re + 3 * δ) (w.im + 2 * δ) ⊆ ball 0 s := by
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  have hw0 : 0 < w.im := hw.1
  have hwu : ‖w‖ < u := mem_ball_zero_iff.1 hw.2
  change w.re - 3 * δ < p.re at h1
  change p.re ≤ w.re + 3 * δ at h2
  change 0 < p.im at h3
  change p.im ≤ w.im + 2 * δ at h4
  have hr : |p.re| ≤ |w.re| + 3 * δ := by
    have h5 : |p.re - w.re| ≤ 3 * δ := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 := abs_sub_abs_le_abs_sub p.re w.re
    linarith
  have hx := Complex.abs_re_le_norm w
  have hy : w.im ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm w)
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h7 : p.re ^ 2 ≤ (|w.re| + 3 * δ) ^ 2 := by
    rw [← sq_abs p.re]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h8 : p.im ^ 2 ≤ (w.im + 2 * δ) ^ 2 := pow_le_pow_left₀ h3.le h4 2
  have h9 : ‖p‖ ^ 2 ≤ (‖w‖ + 5 * δ) ^ 2 := by
    rw [hp]
    nlinarith [sq_abs w.re, mul_le_mul_of_nonneg_left hx hδ.le, mul_le_mul_of_nonneg_left hy hδ.le,
      sq_nonneg δ]
  rw [mem_ball_zero_iff]
  have := (sq_le_sq₀ (norm_nonneg p) (by positivity)).1 h9
  linarith

theorem closedBall_sub_rect {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : 2 * δ < w.im) :
    closedBall w (2 * δ) ⊆ bankRect (w.re - 3 * δ) (w.re + 3 * δ) (w.im + 2 * δ) := by
  intro p hp
  rw [mem_closedBall, dist_eq_norm] at hp
  have h1 := abs_le.1 ((Complex.abs_re_le_norm (p - w)).trans hp)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm (p - w)).trans hp)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change w.re - 3 * δ < p.re; linarith [h1.1]
  · change p.re ≤ w.re + 3 * δ; linarith [h1.2]
  · change 0 < p.im; linarith [h2.1]
  · change p.im ≤ w.im + 2 * δ; linarith [h2.2]

/-! ### From points to the half disk -/

/-- If every point value has a second moment at most `C`, the square integral is a.s. finite. -/
theorem ae_lintegral_sq_lt_top {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S : Set ℂ} (hS : IsOpen S) (hSne : S.Nonempty) (hSv : volume S < ⊤) {C : ℝ≥0∞} (hC : C < ⊤)
    {E : Set Ω} {g : Ω → ℂ → ℝ} (hg : ∀ᵐ x ∂P, x ∈ E → ContinuousOn (g x) S)
    (h : ∀ w ∈ S, ∃ Z : Ω → ℝ≥0∞, AEMeasurable Z P ∧ ∫⁻ x, Z x ∂P ≤ C ∧
      ∀ᵐ x ∂P, x ∈ E → Z x = ENNReal.ofReal (g x w ^ 2)) :
    ∀ᵐ x ∂P, x ∈ E → ∫⁻ w in S, ENNReal.ofReal (g x w ^ 2) < ⊤ := by
  classical
  choose! Z hZm hZi hZe using h
  obtain ⟨y₀, hy₀⟩ := hSne
  let a : ℕ → SimpleFunc ℂ ℂ := fun k => SimpleFunc.approxOn id measurable_id S y₀ hy₀ k
  have ha : ∀ k w, a k w ∈ S := fun k w => SimpleFunc.approxOn_mem measurable_id hy₀ k w
  have halim : ∀ w ∈ S, Tendsto (fun k => a k w) atTop (𝓝 w) := fun w hw =>
    SimpleFunc.tendsto_approxOn measurable_id hy₀ (subset_closure hw)
  let μ : Measure ℂ := volume.restrict S
  let Q : ℕ → Ω → ℝ≥0∞ := fun k x => ∑ v ∈ (a k).range, Z v x * μ (a k ⁻¹' {v})
  have hran : ∀ k, ∀ v ∈ (a k).range, v ∈ S := fun k v hv => by
    obtain ⟨w, rfl⟩ := SimpleFunc.mem_range.1 hv
    exact ha k w
  have hQ : ∀ k x, Q k x = ∫⁻ w, Z (a k w) x ∂μ := fun k x => by
    have h1 := SimpleFunc.lintegral_eq_lintegral ((a k).map fun v => Z v x) μ
    rw [SimpleFunc.map_lintegral] at h1
    exact h1.symm
  have hQm : ∀ k, AEMeasurable (Q k) P := fun k =>
    Finset.aemeasurable_fun_sum _ fun v hv => (hZm v (hran k v hv)).mul_const _
  have hQi : ∀ k, ∫⁻ x, Q k x ∂P ≤ C * μ univ := fun k => by
    show ∫⁻ x, ∑ v ∈ (a k).range, Z v x * μ (a k ⁻¹' {v}) ∂P ≤ _
    rw [lintegral_finsetSum' _ fun v hv => (hZm v (hran k v hv)).mul_const _]
    calc ∑ v ∈ (a k).range, ∫⁻ x, Z v x * μ (a k ⁻¹' {v}) ∂P
        ≤ ∑ v ∈ (a k).range, C * μ (a k ⁻¹' {v}) := Finset.sum_le_sum fun v hv => by
          rw [lintegral_mul_const'' _ (hZm v (hran k v hv))]
          gcongr
          exact hZi v (hran k v hv)
      _ = C * μ univ := by
          rw [← Finset.mul_sum, SimpleFunc.sum_range_measure_preimage_singleton]
  have hμ : μ univ < ⊤ := by
    show volume.restrict S univ < ⊤
    rwa [Measure.restrict_apply_univ]
  have hfin : ∀ᵐ x ∂P, liminf (fun k => Q k x) atTop < ⊤ := by
    refine ae_lt_top' (aemeasurable_liminf hQm) (ne_of_lt ?_)
    refine ((lintegral_liminf_le' hQm).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hQi))).trans_lt ?_
    exact ENNReal.mul_lt_top hC hμ
  have hcount : (⋃ k, ((a k).range : Set ℂ)).Countable :=
    countable_iUnion fun k => (a k).range.finite_toSet.countable
  have hall : ∀ᵐ x ∂P, ∀ v ∈ ⋃ k, ((a k).range : Set ℂ), x ∈ E → Z v x = ENNReal.ofReal (g x v ^ 2) :=
    (ae_ball_iff hcount).2 fun v hv => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hv
      exact hZe v (hran k v hk)
  filter_upwards [hg, hfin, hall] with x hgx hfx hZx hxE
  refine lt_of_le_of_lt ?_ hfx
  calc ∫⁻ w in S, ENNReal.ofReal (g x w ^ 2)
      = ∫⁻ w in S, liminf (fun k => Z (a k w) x) atTop := by
        refine setLIntegral_congr_fun hS.measurableSet fun w hw => ?_
        have hc : ContinuousAt (g x) w := (hgx hxE).continuousAt (hS.mem_nhds hw)
        have h1 := ENNReal.tendsto_ofReal ((hc.tendsto.comp (halim w hw)).pow 2)
        refine (Tendsto.liminf_eq (h1.congr fun k => ?_)).symm
        exact (hZx _ (mem_iUnion.2 ⟨k, SimpleFunc.mem_range_self (a k) w⟩) hxE).symm
    _ ≤ liminf (fun k => ∫⁻ w in S, Z (a k w) x) atTop :=
        lintegral_liminf_le fun k => ((a k).map fun v => Z v x).measurable
    _ = liminf (fun k => Q k x) atTop := by
        exact congrArg (fun q : ℕ → ℝ≥0∞ => liminf q atTop) (funext fun k => (hQ k x).symm)

theorem integrableOn_of_sq {S : Set ℂ} (hS : IsOpen S) (hSv : volume S < ⊤) {g : ℂ → ℝ}
    (hg : ContinuousOn g S) (h : ∫⁻ w in S, ENNReal.ofReal (g w ^ 2) < ⊤) : IntegrableOn g S := by
  refine ⟨hg.aestronglyMeasurable hS.measurableSet, ?_⟩
  refine lt_of_le_of_lt (b := ∫⁻ w in S, (1 + ENNReal.ofReal (g w ^ 2))) (lintegral_mono fun w => ?_) ?_
  · rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs, ← sq_abs]
    nlinarith [sq_nonneg (|g w| - 1), abs_nonneg (g w)]
  · rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    exact ENNReal.add_lt_top.2 ⟨hSv, h⟩

/-- Integrability on the half disks gives local integrability of the odd reflection. -/
theorem locallyIntegrableOn_of_halfDisks {r : ℝ} {g : ℂ → ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 r)) (h : ∀ n, IntegrableOn g (halfDisk (u n))) :
    LocallyIntegrableOn (oddExt g) (ball (0 : ℂ) r) := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  obtain ⟨n, hn⟩ := (hu.eventually (lt_mem_nhds hx)).exists
  refine ⟨ball 0 (u n), mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)), ?_⟩
  have h1 : IntegrableOn (oddExt g) (halfDisk (u n)) :=
    (h n).congr_fun (fun z hz => (oddExt_of_pos hz.1).symm) (isOpen_halfDisk _).measurableSet
  have h2 : IntegrableOn (oddExt g) (lowDisk (u n)) := by
    have e : lowDisk (u n) = Complex.conjLIE ⁻¹' halfDisk (u n) := by
      ext z
      show z.im < 0 ∧ z ∈ ball (0:ℂ) (u n) ↔ 0 < (conj z).im ∧ conj z ∈ ball (0:ℂ) (u n)
      rw [mem_ball_zero_iff, mem_ball_zero_iff, Complex.norm_conj, Complex.conj_im, neg_pos]
    have h3 : IntegrableOn (g ∘ Complex.conjLIE) (lowDisk (u n)) := by
      rw [e]
      exact ((Complex.conjLIE.measurePreserving).integrableOn_comp_preimage
        Complex.conjLIE.toHomeomorph.measurableEmbedding).2 (h n)
    exact h3.neg.congr_fun (fun z hz => (oddExt_of_neg hz.1).symm) (isOpen_lowDisk _).measurableSet
  have h3 : IntegrableOn (oddExt g) {z : ℂ | z.im = 0} := by
    rw [IntegrableOn, Measure.restrict_eq_zero.2 volume_im_eq_zero]
    exact integrable_zero_measure
  refine ((h1.union h2).union h3).mono_set fun z hz => ?_
  rcases lt_trichotomy z.im 0 with h | h | h
  · exact Or.inl (Or.inr ⟨h, hz⟩)
  · exact Or.inr h
  · exact Or.inl (Or.inl ⟨h, hz⟩)

variable {Ω : Type} {G₁ G mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {b : Background} {h M₁ M : Ω → Fld b.U} {A B : Ω → Window} {f : Ω → ℂ → ℂ} {r : ℝ}

/-- The difference of the means in the chart is harmonic on the missed half disk. -/
theorem Setup.harmonic (H : Setup G₁ G mΩ P b h M₁ M A B f r) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      Harmonic (halfDisk r) (hvalue (M x - M₁ x) ∘ f x) := by
  filter_upwards [H.hs, H.hf, H.hm.2.2.2.1, H.hm₁.2.2.2.1] with x h1 h2 h3 h4 h5
  obtain ⟨d, hd, hrep⟩ := exists_harmonic_sub h1.1 h3 h4
  have hcomp : Harmonic (halfDisk r) (d ∘ f x) :=
    LQGMetric.harmonicOnNhd_comp_holo (B x).isOpen (isOpen_hd r) hd h2.2.1 h5
  intro w hw
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hcomp w hw)
  filter_upwards [(isOpen_hd r).mem_nhds hw] with v hv
  exact hvalue_eq (B x).isOpen (h1.1.trans h1.2) hd hrep (h5 hv)

end IGBlueprint.Lib.N25_5Fin
