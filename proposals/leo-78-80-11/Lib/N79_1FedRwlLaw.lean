import IGBlueprint.Lib.N79_1FedRwlCht
import IGBlueprint.Lib.N79_1FedConWrd

/-!
# `LinePart` of node 79.1: the law of the field read by `Φ`

`law_transfer`: almost sure properties of the restricted field of the steps `b` hold for the field of the steps `b₀` read by an `Inner` chart at which the data of
`b₀` are the constant of `b`. This is the argument of `N79_1FedConLaw`, where the chart is given from the other side.
`clean`: a legal word may be replaced by one without passive marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedRwl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedRwf (Inner)
open IGBlueprint.Lib.N79_1FedCon (mem_disc disc_le stepsOf stepsOf_valid steps_word flat_lims)
open IGBlueprint.Lib.N79_1PosSta (halfDisc_eq)
open IGBlueprint.Lib.N79_1Edge (halfBall)
open IGBlueprint.AnnularCut (halfDisc)

variable {Φ : ℂ → ℂ} {a : ℂ → ℝ} {c ε q v : ℝ}

theorem at_real (I : Inner Φ a c ε) {t : ℝ} (h : |t + c| < 2 * ε) : Φ t = ((Φ t).re : ℂ) ∧ ContinuousAt Φ (t : ℂ) :=
  ⟨pt_real I h, ((cht I).diff.differentiableAt (isOpen_ball.mem_nhds (mem_big (real_big h)))).continuousAt⟩

/-- The argument is bounded in a smaller half disc. -/
theorem arg_bound (I : Inner Φ a c ε) : ∃ B, ∀ z ∈ points (halfDisc c (3 / 2 * ε)), |a z| ≤ B := by
  have hε := I.pos
  set A := points (halfDisc c (2 * ε)) with hA
  set K : Set ℂ := closedBall (((-c : ℝ) : ℂ)) (3 / 2 * ε) ∩ {z : ℂ | 0 ≤ z.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hn : ∀ z ∈ K, ‖z + c‖ < 2 * ε := fun z hz => by
    have h1 := hz.1
    rw [mem_closedBall, dist_eq_norm, Complex.ofReal_neg, sub_neg_eq_add] at h1
    linarith
  have hKA : K ⊆ closure A := fun z hz => by
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h0 | h0
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
      have h1 := hn z hz
      rw [e] at h1 ⊢
      rw [hA, halfDisc_eq]
      refine N79_1Edge.mem_closure_halfBall ?_
      rwa [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, ← sub_neg_eq_add] at h1
    · exact subset_closure (mem_disc.2 ⟨h0, hn z hz⟩)
  have hlim : ∀ z ∈ K, ∃ y, Tendsto a (𝓝[A] z) (𝓝 y) := fun z hz => by
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h0 | h0
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
      have h1 := hn z hz
      rw [e] at h1 ⊢
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h1
      exact ⟨0, I.zero _ h1⟩
    · exact ⟨a z, I.lift.1 z (mem_disc.2 ⟨h0, hn z hz⟩)⟩
  obtain ⟨B, hB'⟩ := hKc.exists_bound_of_continuousOn (continuousOn_extendFrom hKA hlim)
  refine ⟨B, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := mem_disc.1 hz
  have hzK : z ∈ K := ⟨by rw [mem_closedBall, dist_eq_norm, Complex.ofReal_neg, sub_neg_eq_add]; exact h2.le, h1.le⟩
  have h3 := hB' z hzK
  rwa [extendFrom_eq (hKA hzK) (I.lift.1 z (mem_disc.2 ⟨h1, hn z hzK⟩)), Real.norm_eq_abs] at h3

theorem pull_equiv {b₀ b : Steps} (hb₀ : b₀.valid) (hb : b.valid) (I : Inner Φ a c ε)
    (h₀ : ∀ x : ℝ, |x + c| < 2 * ε → (Φ x).re ∉ b₀.changes ∧ b₀.value (Φ x).re = v) (h₁ : ∀ x ∉ b.changes, b.value x = v) :
    Equivalent (b₀.law.map (coordField (halfDisc c ε) Φ a (chi q))) (b.law.map (restrictField (halfDisc c ε))) := by
  have hε := I.pos
  obtain ⟨hM₀, ⟨B₀, hB₀⟩, hl₀⟩ := N25_6Fin.mean_spec hb₀
  obtain ⟨hM, ⟨B₁, hB₁⟩, hl⟩ := N25_6Fin.mean_spec hb
  obtain ⟨B₂, hB₂⟩ := arg_bound I
  have d1 := I.diff
  have i1 := I.inj
  have m1 := I.up
  have hin : ∀ {z : ℂ}, z ∈ points (halfBall (-c) (3 / 2 * ε)) → 0 < z.im ∧ ‖z + c‖ < 2 * ε := fun {z} hz => by
    rw [← halfDisc_eq] at hz
    exact ⟨(mem_disc.1 hz).1, by have := (mem_disc.1 hz).2; linarith⟩
  have hsub : points (halfBall (-c) (3 / 2 * ε)) ⊆ {ζ : ℂ | ‖ζ + c‖ < 2 * ε} := fun z hz => (hin hz).2
  have hreal : ∀ t : ℝ, |t - -c| < 3 / 2 * ε → |t + c| < 2 * ε := fun t ht => by rw [sub_neg_eq_add] at ht; linarith
  have hnear : ∀ t : ℝ, |t + c| < 2 * ε → ∀ᶠ z in 𝓝[H] (t : ℂ), z ∈ points (halfDisc c (2 * ε)) := fun t ht => by
    have h3 : ∀ᶠ ζ : ℂ in 𝓝 (t : ℂ), ‖ζ + c‖ < 2 * ε := ((continuous_id.add continuous_const).norm.tendsto (t : ℂ)).eventually_lt_const (by
      show ‖(t : ℂ) + c‖ < 2 * ε
      rwa [← Complex.ofReal_add, Complex.norm_real])
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with ζ h4 h5 using mem_disc.2 ⟨h5, h4⟩
  rw [halfDisc_eq]
  refine N79_1Edge.equivalent_halfBall (x := -c) (ρ := 3 / 2 * ε) (ε := ε) (σ := chi q) (U := hWin) (m := b₀.mean) (M := b.mean) (a := a)
    (f := Φ) hε (by linarith) b.changes.finite_toSet ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl⟩ hM₀ (d1.mono hsub) (i1.mono hsub)
    (fun z hz => m1 z (hin hz).2 (hin hz).1) ?_ hM ?_ ?_ ?_
  · exact N4_1.harmonicOnNhd_lift (halfBall _ _).isOpen (d1.mono hsub)
      ⟨I.lift.1.mono fun z hz => mem_disc.2 (hin hz), fun z hz => I.lift.2 z (mem_disc.2 (hin hz))⟩
  · intro t ht K hK hKc
    obtain ⟨e, hc⟩ := at_real I (hreal t ht)
    have hn : Φ t ∉ K := fun h => by
      have h1 : 0 < (Φ t).im := hK h
      rw [e, Complex.ofReal_im] at h1
      exact lt_irrefl _ h1
    exact nhdsWithin_le_nhds (hc.eventually (hKc.isClosed.isOpen_compl.mem_nhds hn))
  · refine ⟨B₀ + |chi q| * B₂ + B₁, fun z hz => ?_⟩
    have h1 := hB₀ _ (m1 z (hin hz).2 (hin hz).1)
    have h2 := hB₁ z (hin hz).1
    have h3 := hB₂ z (by rw [halfDisc_eq]; exact hz)
    have h4 : |chi q * a z| ≤ |chi q| * B₂ := by rw [abs_mul]; gcongr
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h4)) h2)
  · intro t ht htF
    have ht' := hreal t ht
    obtain ⟨e, hc⟩ := at_real I ht'
    obtain ⟨g1, g2⟩ := h₀ t ht'
    set s : ℝ := (Φ t).re with hsd
    have k1 : Tendsto Φ (𝓝[H] (t : ℂ)) (𝓝[H] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨e ▸ hc.tendsto.mono_left nhdsWithin_le_nhds, (hnear t ht').mono fun z hz => ?_⟩
      exact m1 z (mem_disc.1 hz).2 (mem_disc.1 hz).1
    have k2 := (hl₀ s g1).comp k1
    have k3 : Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0) :=
      (I.zero t ht').comp (tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, hnear t ht'⟩)
    have k4 := (k2.sub (k3.const_mul (chi q))).sub (hl t htF)
    rw [g2, h₁ t htF, mul_zero, sub_zero, sub_self] at k4
    exact k4

theorem law_transfer {b₀ b : Steps} (hb₀ : b₀.valid) (hb : b.valid) (I : Inner Φ a c ε)
    (h₀ : ∀ x : ℝ, |x + c| < 2 * ε → (Φ x).re ∉ b₀.changes ∧ b₀.value (Φ x).re = v) (h₁ : ∀ x ∉ b.changes, b.value x = v)
    {P : Fld (halfDisc c ε) → Prop} (h : ∀ᵐ g ∂b.law, P (restrictField (halfDisc c ε) g)) :
    ∀ᵐ g ∂b₀.law, P (coordField (halfDisc c ε) Φ a (chi q) g) := by
  have hε := I.pos
  have := HalfDiscLine.prob_steps hb
  have s1 : StandardBorelSpace (Fld (halfDisc c ε)) := LQGMetric.standardBorelSpace_distOn _
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have d1 := I.diff
  have i1 := I.inj
  have m1 := I.up
  have h2 : ∀ ζ ∈ points (halfDisc c ε), 0 < ζ.im ∧ ‖ζ + c‖ < 2 * ε := fun ζ hζ =>
    ⟨(mem_disc.1 hζ).1, by have := (mem_disc.1 hζ).2; linarith⟩
  have hm : Measurable (coordField (halfDisc c ε) Φ a (chi q) : HField → _) := N79Transfer.measurable_pull (d1.mono fun ζ hζ => (h2 ζ hζ).2)
    (i1.mono fun ζ hζ => (h2 ζ hζ).2) (fun ζ hζ => m1 ζ (h2 ζ hζ).2 (h2 ζ hζ).1)
    (continuousOn_const.mul (I.lift.1.mono fun ζ hζ => mem_disc.2 (h2 ζ hζ)))
  exact ae_of_ae_map hm.aemeasurable ((pull_equiv (q := q) hb₀ hb I h₀ h₁).1.ae_le
    (N79_1Image.ae_map_of_standard (N79Transfer.measurable_restrict (disc_le c ε)).aemeasurable h))

/-- **The passive marks can be removed.** -/
theorem clean (hq : flowing q) {w : Word} (hw : w.legal) : ∃ w' : Word, w'.legal ∧ paired q w = paired q w' ∧
    ∀ x v ρ : ℝ, 0 < ρ → x ≠ 0 → (∀ t : ℝ, |t - x| < ρ → t ∉ w.marks → w.heights q t = v) → x ∉ w'.marks ∧ w'.heights q x = v := by
  set b := stepsOf q w with hb
  have hv : b.valid := stepsOf_valid q w
  have ho := N5_2.word_ordered b q 0 0
  have hS : (w.breaks : Set ℝ).Finite := w.breaks.finite_toSet
  have hh : ∀ y ∉ (w.breaks : Set ℝ), w.heights q y = (b.word q 0 0).heights q y := fun y hy => by
    have h1 := N5_2Fin.lim_eq_of_notMem hv (y := y) hy
    have hm : y ∉ (b.word q 0 0).marks := by
      rw [N5_2Fin.word_marks hv, add_zero, not_or, not_not]
      exact ⟨fun h => hy (by rw [h]; exact N42_1Fin.breaks_iff.2 (mem_insert _ _)), h1.1.trans h1.2.symm⟩
    rw [N5_2Fin.word_heights hq.1 hv _ _ hm, add_zero, h1.2, zero_mul, add_zero]; rfl
  have hc := N8_4Fin.cum_of_heights hq.1 hw.1 ho hS hh
  refine ⟨b.word q 0 0, ⟨ho, fun s r hr => (hc s r hr) ▸ hw.2 s r hr⟩, N33_1FinBd.paired_eq_of_heights hq.1 hw.1 ho hS hh,
    fun x v ρ hρ hx h => ?_⟩
  obtain ⟨h1, h2⟩ := flat_lims hv hρ (x := x) (v := v) fun t ht hn => h t ht fun hm => hn (N42_1Fin.breaks_iff.2 hm)
  have hm : x ∉ (b.word q 0 0).marks := by
    rw [N5_2Fin.word_marks hv, add_zero, not_or, not_not]
    exact ⟨hx, h1.trans h2.symm⟩
  exact ⟨hm, by rw [N5_2Fin.word_heights hq.1 hv _ _ hm, add_zero, h2, zero_mul, add_zero]⟩

end IGBlueprint.Lib.N79_1FedRwl
