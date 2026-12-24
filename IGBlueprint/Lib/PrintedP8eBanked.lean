import IGBlueprint.Lib.PrintedP8eBank

/-!
# The banks of a stopped line

At one sample, in every side chart at a point of the line before the time of stopping, the field of
the stopped line has the height of the flow line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_1Parts
  IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N4_1Diff IGBlueprint.Lib.N59_2Fin
  IGBlueprint.Lib.N62_8Fin InteractingSLE QuantumZipper

variable {k : ℝ} {w : Word} {a : Stage} {σ0 : ℝ≥0∞} {v : ℂ → ℝ}
  {c : Passage} {σs : Side} {m r : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ}
  {τ : ℝ → ℝ≥0}

theorem chart_restrict (C : SideChart c σs m r Φ L α ρ) {r₁ : ℝ} (h1 : 0 < r₁) (h2 : r₁ ≤ r) :
    SideChart c σs m r₁ Φ L α ρ := by
  have := chart_shift C (x₀ := 0) h1 (by simpa using h2)
  simpa [C.at_] using this

theorem marked_finite {G : ℂ → ℂ} {s t : ℝ} (hG : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo s t))
    (w : Word) : {x : ℝ | x ∈ Ioo s t ∧ (G x).re ∈ w.marks}.Finite := by
  refine Finite.of_finite_image (f := fun x : ℝ => (G x).re) ((marks_fin w).subset ?_)
    (hG.injOn.mono (show {x : ℝ | x ∈ Ioo s t ∧ (G x).re ∈ w.marks} ⊆ Ioo s t from
      fun x hx => hx.1))
  rintro _ ⟨x, hx, rfl⟩; exact hx.2

/-- Near a point which is not sent to a mark the height is constant. -/
theorem height_nhds {G : ℂ → ℂ} {s t x : ℝ}
    (hG : ContinuousOn (fun x : ℝ => (G x).re) (Ioo s t)) (hx : x ∈ Ioo s t)
    (hm : (G x).re ∉ w.marks) : ∀ᶠ y in 𝓝 x, y ∈ Ioo s t ∧ (G y).re ∉ w.marks ∧
      w.heights k (G y).re = w.heights k (G x).re := by
  have hc : ContinuousAt (fun x : ℝ => (G x).re) x := hG.continuousAt (isOpen_Ioo.mem_nhds hx)
  have h1 : ∀ᶠ y : ℝ in 𝓝 x, (G y).re ∈ (w.marks)ᶜ :=
    hc.preimage_mem_nhds ((marks_fin w).isClosed.isOpen_compl.mem_nhds hm)
  have h2 := hc.eventually (N7_3Geometry.heights_eventually_eq w k hm)
  filter_upwards [h1, h2, isOpen_Ioo.mem_nhds hx] with y hy1 hy2 hy3
  exact ⟨hy3, hy1, hy2⟩

theorem real_add (x₀ : ℝ) {x : ℝ} :
    Tendsto (fun z : ℂ => (x₀ : ℂ) + z) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝[QuantumZipper.H] ((x₀ + x : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · rw [Complex.ofReal_add]
    exact ((continuous_const.add continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    show 0 < ((x₀ : ℂ) + z).im
    simpa using (show 0 < z.im from hz)

theorem real_neBot (x : ℝ) : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  refine ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, ?_, ?_⟩
  · show 0 < ((x : ℂ) + (ε / 2 : ℝ) * Complex.I).im
    simp [hε]
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

/-- **A representative of the field of a stopped line has the flow line heights on the banks**, at
one sample: in a side chart it is bounded near the diameter and has the bank height as limit at
almost every point of it. -/
theorem bank_heights (h : Reg w a) (htr : Traced w a) (hw : w.ordered) (hl : 0 < a.life)
    {S : Set Sample} (hS : ∀ p ∈ S, p.1.ready) {g0 : HField} (htc : (w, (a, g0)) ∈ timeCarrier k S)
    (hσ : σ0 ≤ a.life) (A : Rides c a.η a.life τ) (ha0 : c.offset = 0)
    (hdata : ∀ j : ℚ, 0 < (j : ℝ).toNNReal → (((j : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < σ0 →
      TimeData k w a σ0 v (j : ℝ).toNNReal)
    (C : SideChart c σs m r Φ L α ρ) (hr : (τ m : ℝ≥0∞) < σ0)
    (hm : MapsTo Φ (halfDisk r) (offLine a σ0)) :
    ∃ r' ∈ Ioc 0 r, ∃ b : ℝ,
      (∃ B, ∀ z ∈ halfDisk r', |v (Φ z) - chi k * α z| ≤ B) ∧
      (∀ᵐ x : ℝ, x ∈ Ioo (-r') r' →
        Tendsto (fun z => v (Φ z) - chi k * α z) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 b)) ∧
      ∀ x ∈ Ioo (-r') r', ∀ y ∈ Ioo (-r') r', x < y → bankHeight k c σs L ρ x y = b := by
  have hW := drv_cont h
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [C.pos], C.pos⟩
  set s : ℝ → ℝ≥0 := fun x => τ (ρ x) with hs
  obtain ⟨hsc, hsi⟩ := chart_times A C
  have hs0 : s 0 = τ m := by simp only [hs, C.at_]
  have hslife : ∀ x ∈ Ioo (-r) r, (s x : ℝ≥0∞) < a.life := fun x hx =>
    A.lt _ (Ioo_subset_Ico_self (chart_param A C hx).1)
  have hΦs : ∀ x ∈ Ioo (-r) r, Φ x = a.η (s x) := fun x hx => (chart_param A C hx).2
  have hHo : offLine a σ0 ⊆ QuantumZipper.H := sdiff_subset
  -- a later point of the line in the half plane
  obtain ⟨x1, hx1, hs1, him1⟩ : ∃ x1 ∈ Ioo (-r) r, s 0 < s x1 ∧ 0 < (Φ x1).im := by
    have hr0 := C.pos
    have hhalf : r / 2 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
    have hnhalf : -(r / 2) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith : -r < r) hsc hsi with hmo | hmo
    · obtain ⟨x, hx, him⟩ := h_point h.gen h.fr.1 h.zero A C h0 hhalf (by linarith : (0:ℝ) < r / 2)
      have hx' : x ∈ Ioo (-r) r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨x, hx', hmo h0 hx' hx.1, him⟩
    · obtain ⟨x, hx, him⟩ := h_point h.gen h.fr.1 h.zero A C hnhalf h0
        (by linarith : -(r / 2) < 0)
      have hx' : x ∈ Ioo (-r) r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨x, hx', hmo hx' h0 hx.2, him⟩
  -- the half disc stays off the hull before that point
  have hx1c : (x1 : ℂ) ∈ closure (halfDisk r) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have h1 : |x1| < r := abs_lt.2 hx1
    set d : ℝ := min (ε / 2) ((r - |x1|) / 2) with hd
    have hd0 : 0 < d := lt_min (by positivity) (by linarith)
    refine ⟨(x1 : ℂ) + (d : ℝ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · show 0 < ((x1 : ℂ) + (d : ℝ) * Complex.I).im
      simpa using hd0
    · rw [mem_ball_zero_iff]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hd0.le]
      linarith [min_le_right (ε / 2) ((r - |x1|) / 2)]
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hd0.le]
      linarith [min_le_left (ε / 2) ((r - |x1|) / 2)]
  have hD : ∀ T : ℝ≥0, T < s x1 → (T : ℝ≥0∞) < σ0 →
      MapsTo Φ (halfDisk r) (QuantumZipper.H \ fwdHull a.toDrive.realDriver T) := by
    intro T hTs hTσ z hz
    have hTl : (T : ℝ≥0∞) ≤ a.life := hTσ.le.trans hσ
    set U : Set ℂ := insert (x1 : ℂ) (halfDisk r) with hU
    have hUb : U ⊆ base r := insert_subset (real_base hx1) half_base
    have hUc : IsPreconnected U :=
      convex_half.isPreconnected.subset_closure (subset_insert _ _)
        (insert_subset hx1c subset_closure)
    have hCo : Φ '' U ⊆ IGBlueprint.H \ a.η '' Icc 0 T := by
      rintro _ ⟨u, hu, rfl⟩
      rcases mem_insert_iff.1 hu with rfl | hu
      · refine ⟨him1, ?_⟩
        rintro ⟨t, ht, hte⟩
        rw [hΦs x1 hx1] at hte
        have h2 := h.inj (ht.2.trans hTs.le |> fun h3 =>
          (ENNReal.coe_le_coe.2 h3).trans (hslife x1 hx1).le) (hslife x1 hx1).le hte
        exact absurd (h2 ▸ ht.2) (not_le.2 hTs)
      · have h1 := offLine_anti a hTσ.le ENNReal.coe_ne_top (hm hu)
        rwa [offLine_coe h] at h1
    have hsub := sub_off_hull h hl hTl (hUc.image _ (C.cont.mono hUb)) hCo
      (z := Φ x1) (mem_image_of_mem _ (mem_insert _ _))
      (by rw [hΦs x1 hx1]; exact later_mem_closure h hTs.le (hslife x1 hx1))
    exact hsub (mem_image_of_mem _ (mem_insert_of_mem _ hz))
  have hoff : ∀ T : ℝ≥0, (T : ℝ≥0∞) ≤ a.life → ∀ x ∈ Ioo (-r) r, s x ≤ T →
      Φ x ∉ QuantumZipper.H \ fwdHull a.toDrive.realDriver T := by
    intro T hTl x hx hsx hc
    have h1 := off_hull_sub h hl hTl hc
    rw [offLine_coe h] at h1
    exact h1.2 ⟨s x, ⟨zero_le, hsx⟩, (hΦs x hx).symm⟩
  -- the time
  have hlt : (s 0 : ℝ≥0∞) < min (s x1 : ℝ≥0∞) σ0 :=
    lt_min (ENNReal.coe_lt_coe.2 hs1) (hs0 ▸ hr)
  obtain ⟨t', ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨j, hj1, hj2⟩ := rat_between (ENNReal.coe_lt_coe.1 ht1)
  set T : ℝ≥0 := (j : ℝ).toNNReal with hTj
  have hTm : (T : ℝ≥0∞) < min (s x1 : ℝ≥0∞) σ0 := (ENNReal.coe_lt_coe.2 hj2).trans ht2
  have hTs : T < s x1 := ENNReal.coe_lt_coe.1 (hTm.trans_le (min_le_left _ _))
  have hTσ : (T : ℝ≥0∞) < σ0 := hTm.trans_le (min_le_right _ _)
  have hT0 : 0 < T := lt_of_le_of_lt zero_le hj1
  have hTl : (T : ℝ≥0∞) ≤ a.life := hTσ.le.trans hσ
  obtain ⟨MT, vT, hvT, hvTr, hMT, hodd⟩ := hdata j hT0 hTσ
  -- a smaller chart, before the time
  obtain ⟨r0, hr00, hr0r, hr0s⟩ : ∃ r0 > 0, r0 ≤ r ∧ ∀ x ∈ Ioo (-r0) r0, s x < T := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), s x < T :=
      (hsc.continuousAt (isOpen_Ioo.mem_nhds h0)).eventually (gt_mem_nhds hj1)
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min e r, lt_min he C.pos, min_le_right _ _, fun x hx => h2 ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (abs_lt.2 hx).trans_le (min_le_left _ _)
  have C0 := chart_restrict C hr00 hr0r
  have hI0 : Ioo (-r0) r0 ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) hr0r
  have hH0 : halfDisk r0 ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball hr0r hz.2⟩
  have hcol := fun p (hp : p ∈ Ioo (-r0) r0) =>
    collar_limits h hl hT0 hTl C0 ((hD T hTs hTσ).mono_left hH0)
      (fun x hx => hoff T hTl x (hI0 hx) (hr0s x hx).le) (hm.mono_left hH0) hvT hvTr hMT hodd hp
  set V : ℂ → ℝ := fun z => v (Φ z) - chi k * α z with hV
  set b : ℝ := bankHeight k c σs L ρ (-(r0 / 2)) (r0 / 2) with hb
  have hbank : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, x < y → bankHeight k c σs L ρ x y = b :=
    fun x hx y hy hxy => bank_const k A C hx hy hxy (hI0 ⟨by linarith, by linarith⟩)
      (hI0 ⟨by linarith, by linarith⟩) (by linarith)
  -- at the points of the half plane
  have key : ∀ x2 ∈ Ioo (-r0) r0, 0 < (Φ x2).im → ∀ ε > 0, ∃ x3 ∈ Ioo (x2 - ε) (x2 + ε),
      x3 ∈ Ioo (-r0) r0 ∧ Tendsto V (𝓝[QuantumZipper.H] (x3 : ℂ)) (𝓝 b) := by
    intro x2 hx2 him ε hε
    have hx2r := hI0 hx2
    have hs2T : s x2 < T := hr0s x2 hx2
    have hs20 : 0 < s x2 := by
      have h1 := (chart_param A C hx2r).1
      have h2 := A.mono ⟨le_rfl, one_pos⟩ (Ioo_subset_Ico_self h1) h1.1
      rwa [A.zero] at h2
    have hev : ∀ᶠ t in 𝓝 (s x2), 0 < (a.η t).im := by
      refine (Complex.continuous_im.comp h.cont).continuousAt.eventually (lt_mem_nhds ?_)
      show 0 < (a.η (s x2)).im
      rw [← hΦs x2 hx2r]; exact him
    obtain ⟨l, u, ⟨hls, hsu⟩, hlu⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hs20⟩
      ⟨_, hs2T⟩).1 hev
    obtain ⟨jq, hq1, hq2⟩ := rat_between hls
    obtain ⟨j0, h01, h02⟩ := rat_between (lt_min hsu hs2T)
    set q : ℝ≥0 := (jq : ℝ).toNNReal with hqj
    set T0 : ℝ≥0 := (j0 : ℝ).toNNReal with hT0j
    have hq0 : 0 < q := lt_of_le_of_lt zero_le hq1
    have hT0T : T0 < T := h02.trans_le (min_le_right _ _)
    have hT00 : 0 < T0 := hs20.trans h01
    have hT0σ : (T0 : ℝ≥0∞) < σ0 := (ENNReal.coe_lt_coe.2 hT0T).trans hTσ
    have hT0l : (T0 : ℝ≥0∞) < a.life := hT0σ.trans_le hσ
    have hql : (q : ℝ≥0∞) < a.life :=
      (ENNReal.coe_lt_coe.2 (hq2.trans h01)).trans hT0l
    have hup : ∀ t : ℝ≥0, q < t → t ≤ T0 → a.η t ∈ IGBlueprint.H := fun t ht1' ht2' =>
      hlu ⟨hq1.trans ht1', ht2'.trans_lt (h02.trans_le (min_le_left _ _))⟩
    obtain ⟨R, ho, hb'⟩ := later_facts h hS htc (j := jq) (q := q) hqj.symm hq0 hql
    have hev2 : ∀ᶠ x in 𝓝 x2, q < s x ∧ s x < T0 := by
      have hc := hsc.continuousAt (isOpen_Ioo.mem_nhds hx2r)
      exact (hc.eventually (lt_mem_nhds hq2)).and (hc.eventually (gt_mem_nhds h01))
    obtain ⟨e2, he2, h2⟩ := Metric.eventually_nhds_iff.1 hev2
    set r2 : ℝ := min (min e2 ε) (r0 - |x2|) with hr2
    have hr20 : 0 < r2 := lt_min (lt_min he2 hε) (sub_pos.2 (abs_lt.2 hx2))
    have hr2e : r2 ≤ e2 := (min_le_left _ _).trans (min_le_left _ _)
    have hr2ε : r2 ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
    have hr2x : |x2| + r2 ≤ r0 := by linarith [min_le_right (min e2 ε) (r0 - |x2|)]
    have hs2 : ∀ x ∈ Ioo (-r2) r2, q < s (x2 + x) ∧ s (x2 + x) < T0 := by
      intro x hx
      refine h2 ?_
      rw [Real.dist_eq, add_sub_cancel_left]
      exact (abs_lt.2 hx).trans_le hr2e
    have hI2 : ∀ x ∈ Ioo (-r2) r2, x2 + x ∈ Ioo (-r0) r0 := by
      intro x hx
      refine abs_lt.1 ((abs_add_le _ _).trans_lt ?_)
      linarith [abs_lt.2 hx]
    have C2 := chart_shift C (x₀ := x2) hr20 (hr2x.trans hr0r)
    have hH2 : MapsTo (fun z : ℂ => (x2 : ℂ) + z) (halfDisk r2) (halfDisk r) := by
      intro z hz
      refine ⟨show 0 < ((x2 : ℂ) + z).im by simpa using (show 0 < z.im from hz.1),
        mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [mem_ball_zero_iff.1 hz.2]
    obtain ⟨M0, v0, hv0, hv0r, hM0, hodd0⟩ := hdata j0 hT00 hT0σ
    have hD2 := (hD T0 (hT0T.trans hTs) hT0σ).comp hH2
    have hreal2 : ∀ x ∈ Ioo (-r2) r2, Φ ((x2 : ℂ) + (x : ℂ)) ∉
        QuantumZipper.H \ fwdHull a.toDrive.realDriver T0 := by
      intro x hx
      rw [← Complex.ofReal_add]
      exact hoff T0 hT0l.le _ (hI0 (hI2 x hx)) (hs2 x hx).2.le
    obtain ⟨δ0, hδ0, G0, e0, -, hG0m, hG0c, hG0v, ⟨B0, hB0⟩, hG0o⟩ :=
      collar_limits h hl hT00 hT0l.le C2 hD2 hreal2 (hm.comp hH2) hv0 hv0r hM0 hodd0
        (p := 0) ⟨by linarith, hr20⟩
    rw [zero_sub, zero_add] at hG0m hG0c hG0v hG0o
    obtain ⟨δ, hδ, Gm, e, -, hGm, -, -, -, -⟩ := hcol x2 hx2
    -- a point which is not sent to a mark
    set d : ℝ := min δ0 (min δ r2) with hd
    have hd0 : 0 < d := lt_min hδ0 (lt_min hδ hr20)
    have hdδ0 : d ≤ δ0 := min_le_left _ _
    have hdr2 : d ≤ r2 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨y, hy, hyf⟩ := ((Ioo_infinite hd0).sdiff
      (marked_finite hG0m (a.reword w T0))).nonempty
    have hyδ0 : y ∈ Ioo (-δ0) δ0 := ⟨by linarith [hy.1], hy.2.trans_le hdδ0⟩
    have hyr2 : y ∈ Ioo (-r2) r2 := ⟨by linarith [hy.1], hy.2.trans_le hdr2⟩
    have hym : (G0 y).re ∉ (a.reword w T0).marks := fun hc => hyf ⟨hyδ0, hc⟩
    obtain ⟨e3, he3, h3⟩ := Metric.eventually_nhds_iff.1
      (height_nhds (w := a.reword w T0) (k := k) hG0c hyδ0 hym)
    set r1 : ℝ := min e3 (r2 - |y|) with hr1
    have hr10 : 0 < r1 := lt_min he3 (sub_pos.2 (abs_lt.2 hyr2))
    have hr1y : |y| + r1 ≤ r2 := by linarith [min_le_right e3 (r2 - |y|)]
    have C3 := chart_shift C2 (x₀ := y) hr10 hr1y
    have hry := (chart_param A C (hI0 (hI2 y hyr2))).1
    have hbk : Banked k M0 c (ρ (x2 + y)) := by
      have hTT : (T0 : ℝ≥0∞) ≤ a.life := hT0l.le
      exact stage_banked (k := k) h R hb' ho A ha0 hT0l
        (reads_of_rep (N4_1Gap.reword_ordered htr hw hTT) (active_rep h hT00 hTT hM0))
        hup hry (hs2 y hyr2).1 (hs2 y hyr2).2
    have hH3 : MapsTo (fun z : ℂ => (y : ℂ) + z) (halfDisk r1) (halfDisk r2) := by
      intro z hz
      refine ⟨show 0 < ((y : ℂ) + z).im by simpa using (show 0 < z.im from hz.1),
        mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [mem_ball_zero_iff.1 hz.2]
    have hm3 : MapsTo (fun z : ℂ => Φ ((x2 : ℂ) + ((y : ℂ) + z))) (halfDisk r1) (points hWin) :=
      fun z hz => hHo (hm (hH2 (hH3 hz)))
    obtain ⟨r3, ⟨hr30, hr31⟩, hB⟩ := hbk σs r1 _ _ _ _ C3 hm3
    have C4 := chart_restrict C3 hr30 hr31
    have hH4 : halfDisk r3 ⊆ halfDisk r1 := fun z hz => ⟨hz.1, ball_subset_ball hr31 hz.2⟩
    have hm4 : MapsTo (fun z : ℂ => Φ ((x2 : ℂ) + ((y : ℂ) + z))) (halfDisk r3) (offLine a T0) :=
      fun z hz => off_hull_sub h hl hT0l.le (hD2 (hH3 (hH4 hz)))
    obtain ⟨hrep, hcont⟩ := coord_rep (M := M0) (v := v0) (A := offLine a T0) sdiff_subset hv0
      hv0r C4 hm4 (chi k)
    set b0 : ℝ := (a.reword w T0).heights k (G0 y).re - e0 with hb0
    have hr3 : ∀ x ∈ Ioo (-r3) r3, y + x ∈ Ioo (-δ0) δ0 ∧ (G0 (y + x : ℝ)).re ∉
        (a.reword w T0).marks ∧ (a.reword w T0).heights k (G0 (y + x : ℝ)).re =
          (a.reword w T0).heights k (G0 y).re := by
      intro x hx
      refine h3 ?_
      rw [Real.dist_eq, add_sub_cancel_left]
      exact (abs_lt.2 hx).trans_le (hr31.trans (min_le_left _ _))
    have hlim0 : ∀ x ∈ Ioo (-r3) r3, Tendsto (fun z => v0 (Φ ((x2 : ℂ) + ((y : ℂ) + z))) -
        chi k * α ((x2 : ℂ) + ((y : ℂ) + z))) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 b0) := by
      intro x hx
      obtain ⟨h4, h5, h6⟩ := hr3 x hx
      have h7 := (hG0v _ h4 h5).comp (real_add y (x := x))
      rw [h6] at h7
      exact h7
    have hbv0 : boundaryValue (coordField (hCap r3) (fun z => Φ ((x2 : ℂ) + ((y : ℂ) + z)))
        (fun z => α ((x2 : ℂ) + ((y : ℂ) + z))) (chi k) M0) (Ioo (-r3) r3) b0 := by
      refine thin_limit hcont (C := B0 + 0) (fun z hz => ?_)
        (Eventually.of_forall fun x hx => hlim0 x hx) _ hrep
      have hz1 := hH3 (hH4 hz)
      have hz2 : (y : ℂ) + z ∈ ball ((0 : ℝ) : ℂ) δ0 := by
        rw [Complex.ofReal_zero, mem_ball_zero_iff]
        refine (norm_add_le _ _).trans_lt ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.1]
        have h8 : ‖z‖ < r3 := mem_ball_zero_iff.1 hz.2
        have h9 : (G0 (y + r3 / 2 : ℝ)).re = (G0 (y + r3 / 2 : ℝ)).re := rfl
        have h10 := (hr3 (‖z‖) ⟨by linarith [norm_nonneg z], h8⟩).1.2
        linarith
      rw [add_zero]
      exact hB0 _ hz2 hz1.1
    have hb4 : b0 = b := by
      have h4 := hB (-(r3 / 2)) ⟨by linarith, by linarith⟩ (r3 / 2) ⟨by linarith, by linarith⟩
        (by linarith)
      have h5 : ∀ t : ℝ, |t| < r3 → x2 + (y + t) ∈ Ioo (-r) r := by
        intro t ht
        refine hI0 (hI2 _ (abs_lt.1 ((abs_add_le _ _).trans_lt ?_)))
        linarith [ht.trans_le hr31]
      have h6 : |-(r3 / 2)| < r3 := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
      have h7 : |r3 / 2| < r3 := by rw [abs_of_pos (by linarith)]; linarith
      have h8 := hbank _ (h5 _ h6) _ (h5 _ h7) (by linarith)
      have h9 : bankHeight k c σs (fun z w_1 => L ((x2 : ℂ) + ((y : ℂ) + z))
          ((x2 : ℂ) + ((y : ℂ) + w_1))) (fun x => ρ (x2 + (y + x))) (-(r3 / 2)) (r3 / 2) =
          bankHeight k c σs L ρ (x2 + (y + -(r3 / 2))) (x2 + (y + r3 / 2)) := by
        unfold bankHeight
        push_cast
        rfl
      rw [h9, h8] at h4
      exact boundaryValue_unique isOpen_Ioo ⟨0, by linarith, hr30⟩ hbv0 h4
    refine ⟨x2 + y, ⟨by linarith [hy.1], by linarith [hy.2.trans_le (hdr2.trans hr2ε)]⟩,
      hI2 y hyr2, ?_⟩
    have h4 := hG0v y hyδ0 hym
    have h5 := h4.add (hG0o y hyδ0)
    rw [add_zero, ← hb0, hb4] at h5
    have h7 := real_add (-x2) (x := x2 + y)
    rw [neg_add_cancel_left] at h7
    have h6 := h5.comp h7
    refine h6.congr fun z => ?_
    have e1 : (x2 : ℂ) + (((-x2 : ℝ) : ℂ) + z) = z := by push_cast; ring
    simp only [Function.comp, e1, hV]
    ring
  -- the limits at the points near a given one
  have hVlim : ∀ {p δ : ℝ} {G : ℂ → ℂ} {e : ℝ},
      (∀ x ∈ Ioo (p - δ) (p + δ), (G x).re ∉ (a.reword w T).marks →
        Tendsto (fun z => vT (Φ z) - chi k * α z) (𝓝[QuantumZipper.H] (x : ℂ))
          (𝓝 ((a.reword w T).heights k (G x).re - e))) →
      (∀ x ∈ Ioo (p - δ) (p + δ),
        Tendsto (fun z => v (Φ z) - vT (Φ z)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0)) →
      ∀ x ∈ Ioo (p - δ) (p + δ), (G x).re ∉ (a.reword w T).marks →
        Tendsto V (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ((a.reword w T).heights k (G x).re - e)) := by
    intro p δ G e h1 h2 x hx hxm
    have h3 := (h1 x hx hxm).add (h2 x hx)
    rw [add_zero] at h3
    refine h3.congr fun z => ?_
    simp only [hV]; ring
  have hall : ∀ x ∈ Ioo (-r0) r0, ∀ᶠ x' in 𝓝[≠] x, x' ∈ Ioo (-r0) r0 →
      Tendsto V (𝓝[QuantumZipper.H] (x' : ℂ)) (𝓝 b) := by
    intro x hx
    obtain ⟨δ, hδ, Gm, e, -, hGm, hGc, hGv, -, hGo⟩ := hcol x hx
    set F : Set ℝ := {y | y ∈ Ioo (x - δ) (x + δ) ∧ (Gm y).re ∈ (a.reword w T).marks} with hF
    have hFf : (F \ {x}).Finite := (marked_finite hGm (a.reword w T)).subset sdiff_subset
    have h1 : ∀ᶠ x' in 𝓝[≠] x, x' ∈ Ioo (x - δ) (x + δ) ∧ x' ∉ F \ {x} := by
      refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
      · exact isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      · exact hFf.isClosed.isOpen_compl.mem_nhds fun hc => hc.2 rfl
    filter_upwards [h1, self_mem_nhdsWithin] with x' hx' hne hx'0
    have hx'm : (Gm x').re ∉ (a.reword w T).marks := fun hc => hx'.2 ⟨⟨hx'.1, hc⟩, hne⟩
    have hV' := hVlim hGv hGo x' hx'.1 hx'm
    obtain ⟨e4, he4, h4⟩ := Metric.eventually_nhds_iff.1
      ((height_nhds (w := a.reword w T) (k := k) hGc hx'.1 hx'm).and
        (isOpen_Ioo.mem_nhds hx'0 : ∀ᶠ y in 𝓝 x', y ∈ Ioo (-r0) r0))
    have hnear : ∀ y, |y - x'| < e4 → (y ∈ Ioo (x - δ) (x + δ) ∧
        (Gm y).re ∉ (a.reword w T).marks ∧ (a.reword w T).heights k (Gm y).re =
          (a.reword w T).heights k (Gm x').re) ∧ y ∈ Ioo (-r0) r0 := fun y hy =>
      h4 (by rwa [Real.dist_eq])
    have he5 : (0 : ℝ) < e4 / 2 := by linarith
    have hd1 : |x' - e4 / 2 - x'| < e4 := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos he5]; linarith
    have hd2 : |x' + e4 / 2 - x'| < e4 := by
      rw [add_sub_cancel_left, abs_of_pos he5]; linarith
    have hu := (hnear _ hd1).2
    have hv' := (hnear _ hd2).2
    obtain ⟨x2, hx2, him⟩ := h_point h.gen h.fr.1 h.zero A C (hI0 hu) (hI0 hv')
      (by linarith : x' - e4 / 2 < x' + e4 / 2)
    have hx2d : |x2 - x'| < e4 / 2 := abs_lt.2 ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
    have hx20 := (hnear x2 (hx2d.trans (by linarith))).2
    obtain ⟨x3, hx3, -, h3⟩ := key x2 hx20 him (e4 / 2) (by linarith)
    have hx3d : |x3 - x'| < e4 := by
      have h5 : |x3 - x2| < e4 / 2 := abs_lt.2 ⟨by linarith [hx3.1], by linarith [hx3.2]⟩
      have h6 := abs_sub_le x3 x2 x'
      linarith
    obtain ⟨⟨hx3I, hx3m, hx3h⟩, -⟩ := hnear x3 hx3d
    have h7 := hVlim hGv hGo x3 hx3I hx3m
    have := real_neBot x3
    rw [hx3h] at h7
    rwa [tendsto_nhds_unique h7 h3] at hV'
  -- the conclusion
  obtain ⟨δ, hδ, Gm, e, -, -, -, -, ⟨B, hB⟩, hGo⟩ := hcol 0 ⟨by linarith, hr00⟩
  have h00 : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
  have h1 : ∀ᶠ z in 𝓝[QuantumZipper.H] (((0 : ℝ)) : ℂ), |v (Φ z) - vT (Φ z)| < 1 := by
    have h2 := (hGo 0 h00).abs
    rw [abs_zero] at h2
    exact h2.eventually (gt_mem_nhds one_pos)
  obtain ⟨δ1, hδ1, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set r' : ℝ := min (min δ r0) δ1 with hr'
  have hr'0 : 0 < r' := lt_min (lt_min hδ hr00) hδ1
  have hr'δ : r' ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hr'r0 : r' ≤ r0 := (min_le_left _ _).trans (min_le_right _ _)
  have hr'r : r' ≤ r := hr'r0.trans hr0r
  have C' := chart_restrict C hr'0 hr'r
  have hH' : halfDisk r' ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball hr'r hz.2⟩
  have hI' : Ioo (-r') r' ⊆ Ioo (-r0) r0 := Ioo_subset_Ioo (by linarith) hr'r0
  have hbd : ∀ z ∈ halfDisk r', |V z| ≤ B + 1 := by
    intro z hz
    have hzn : ‖z‖ < r' := mem_ball_zero_iff.1 hz.2
    have h3 := hB z (by
      rw [Complex.ofReal_zero, mem_ball_zero_iff]; exact hzn.trans_le hr'δ) hz.1
    have h4 : |v (Φ z) - vT (Φ z)| < 1 := h2 ⟨by
      rw [Complex.ofReal_zero, mem_ball_zero_iff]; exact hzn.trans_le (min_le_right _ _), hz.1⟩
    have e1 : V z = (vT (Φ z) - chi k * α z) + (v (Φ z) - vT (Φ z)) := by
      simp only [hV]; ring
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add h3 h4.le)
  have hae : ∀ᵐ x : ℝ, x ∈ Ioo (-r') r' → Tendsto V (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 b) := by
    set E : Set ℝ := {x | x ∈ Ioo (-r0) r0 ∧ ¬Tendsto V (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 b)}
      with hE
    have hE0 : volume E = 0 := by
      refine measure_null_of_locally_null E fun x hx => ?_
      have h3 := eventually_nhdsWithin_iff.1 (hall x hx.1)
      refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds h3) self_mem_nhdsWithin,
        measure_mono_null (t := {x}) (fun y hy => ?_) (by simp)⟩
      by_contra hne
      exact hy.2.2 (hy.1 hne hy.2.1)
    refine (measure_eq_zero_iff_ae_notMem.1 hE0).mono fun x hx hxI => ?_
    by_contra hc
    exact hx ⟨hI' hxI, hc⟩
  exact ⟨r', ⟨hr'0, hr'r⟩, b, ⟨B + 1, hbd⟩, hae, fun x hx y hy hxy =>
    hbank x (hI0 (hI' hx)) y (hI0 (hI' hy)) hxy⟩

end IGBlueprint.PrintedIV.Segment
