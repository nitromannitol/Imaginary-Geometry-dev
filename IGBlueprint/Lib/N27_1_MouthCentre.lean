import IGBlueprint.Lib.N27_1_MouthCorridor
import IGBlueprint.Lib.N27_1_BankOrder
import IGBlueprint.Lib.N27_3_RealWindow

/-! Piece 9.14 of node 27.1: a chart at the mouth of a located approach. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω}

/-- Times near an isolated time are isolated, and a horizontal translation of the
straightening chart straightens there. -/
theorem mouth_isolated {y : ℝ × PlaneRay} {s : ℝ} (hs : s < y.1)
    (hiso : (oldLine y.2 y.1).isolatedIn (Iic y.1) s) {f : Flattening}
    (hf : f.straight (oldLine y.2 y.1) s) {N : Set ℝ} (hN : N ∈ 𝓝 s)
    (hmono : StrictMonoOn (fun t => (f.F ((oldLine y.2 y.1).pos t)).re) N)
    (himN : ∀ t ∈ N, (f.F ((oldLine y.2 y.1).pos t)).im = 0) :
    ∀ᶠ u in 𝓝 s, (oldLine y.2 y.1).isolatedIn (Iic y.1) u ∧
      (∃ f' : Flattening, f'.straight (oldLine y.2 y.1) u ∧ ∀ z, (f'.F z).im = (f.F z).im) ∧
      (f.F ((oldLine y.2 y.1).pos u)).im = 0 ∧ u ∈ N := by
  set a := oldLine y.2 y.1 with ha
  obtain ⟨⟨δ, hδ, hdI, hcont, hinj, hlf⟩, _, hfar⟩ := hiso
  have hPf := hf.1
  have hK : Ioo (s - δ/2) (s + δ/2) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have h1 := hfar _ hK
  have hcs : ContinuousAt a.pos s :=
    hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hV := hcs.eventually (isClosed_closure.isOpen_compl.mem_nhds h1)
  filter_upwards [hK, hV, Iio_mem_nhds hs, interior_mem_nhds.2 hN] with u huK huV huT huN
  have hsub : Icc (u - δ/2) (u + δ/2) ⊆ Icc (s - δ) (s + δ) :=
    Icc_subset_Icc (by linarith [huK.1]) (by linarith [huK.2])
  have hsec : secantDomain (Icc (u - δ/2) (u + δ/2)) ⊆ secantDomain (Icc (s - δ) (s + δ)) :=
    fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩
  have huI : u ∈ Icc (s - δ) (s + δ) := ⟨by linarith [huK.1], by linarith [huK.2]⟩
  refine ⟨⟨⟨δ/2, half_pos hδ, fun z hz => hdI (hsub hz), hcont.mono hsub, hinj.mono hsub,
    hlf.1.mono hsec, fun q hq => hlf.2 q (hsec hq)⟩, (show u ≤ y.1 from huT.le), ?_⟩,
    ?_, himN u (interior_subset huN), interior_subset huN⟩
  · intro M hM hc
    have hcover : Iic y.1 \ M ⊆ (Iic y.1 \ Ioo (s - δ/2) (s + δ/2))
        ∪ (Icc (s - δ/2) (s + δ/2) \ interior M) := by
      intro z hz
      by_cases hzK : z ∈ Ioo (s - δ/2) (s + δ/2)
      · exact Or.inr ⟨Ioo_subset_Icc_self hzK, fun h => hz.2 (interior_subset h)⟩
      · exact Or.inl ⟨hz.1, hzK⟩
    have hc' := closure_mono (image_mono hcover) hc
    rw [image_union, closure_union] at hc'
    rcases hc' with hc' | hc'
    · exact huV hc'
    · have hsub' : Icc (s - δ/2) (s + δ/2) \ interior M ⊆ Icc (s - δ) (s + δ) :=
        diff_subset.trans (Icc_subset_Icc (by linarith) (by linarith))
      have hcl : IsClosed (a.pos '' (Icc (s - δ/2) (s + δ/2) \ interior M)) :=
        ((isCompact_Icc.diff isOpen_interior).image_of_continuousOn
          (hcont.mono hsub')).isClosed
      rw [hcl.closure_eq] at hc'
      obtain ⟨z, hz, e⟩ := hc'
      have hzu : z = u := hinj (hsub' hz) huI e
      exact hz.2 (hzu ▸ mem_interior_iff_mem_nhds.2 hM)
  · set q : ℂ := ((f.F (a.pos u)).re : ℂ) with hq
    have himu := himN u (interior_subset huN)
    have hFu : f.F (a.pos u) = q := by
      apply Complex.ext
      · simp [hq]
      · rw [himu]
        simp [hq]
    refine ⟨⟨f.F.trans (Homeomorph.addRight (-q)), f.L⟩,
      ⟨⟨hPf.1, fun z _ w _ hne => ?_⟩, ?_, interior N,
        isOpen_interior.mem_nhds huN, ?_, ?_⟩, fun z => ?_⟩
    · obtain ⟨h2, h3⟩ := hPf.2 z (mem_univ _) w (mem_univ _) hne
      refine ⟨?_, h3⟩
      change ArgOf (f.L z w) (((f.F w + -q) - (f.F z + -q)) / (w - z))
      rw [add_sub_add_right_eq_sub]
      exact h2
    · change f.F (a.pos u) + -q = 0
      rw [hFu, add_neg_cancel]
    · intro p1 hp q1 hq1 hpq
      have := hmono (interior_subset hp) (interior_subset hq1) hpq
      change (f.F (a.pos p1) + -q).re < (f.F (a.pos q1) + -q).re
      simp only [Complex.add_re, Complex.neg_re]
      simp only at this
      linarith
    · intro z hz
      change (f.F (a.pos z) + -q).im = 0
      simp [himN z (interior_subset hz), hq]
    · change (f.F z + -q).im = (f.F z).im
      simp [hq]

/-- A sequence approaching the image of the centre from the side of a half disk is the image
of points of the half disk that tend to the centre. -/
theorem mouth_access {g : ℂ → ℂ} {f : Flattening} {e : Side} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn g (closure (halfDisk R))) (hi : InjOn g (closure (halfDisk R)))
    (hd : DifferentiableOn ℂ g (halfDisk R)) (h0 : f.F (g 0) = 0)
    (hreal : ∀ x : ℝ, |x| ≤ R → (f.F (g x)).im = 0)
    (hsign : ∀ w ∈ halfDisk R, e.sign * (f.F (g w)).im < 0)
    {z : ℕ → ℂ} (hz : Tendsto (fun n => f.F (z n)) atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, e.sign * (f.F (z n)).im < 0) :
    ∃ w : ℕ → ℂ, (∀ n, w n ∈ halfDisk R) ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, g (w n) = z n := by
  set D := halfDisk R with hD
  set h : ℂ → ℂ := fun w => f.F (g w) with hh
  have hhc : ContinuousOn h (closure D) := f.F.continuous.comp_continuousOn hc
  have hhi : InjOn h (closure D) := fun a ha b hb e => hi ha hb (f.F.injective e)
  have h0D : (0 : ℂ) ∈ closure D := by
    have := mouth_real (s := R) (x := 0) (by simpa using hR)
    simpa using this
  have hcpt : IsCompact (closure D) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure (mouth_closure R)
  have hDo : IsOpen D := (mouth_region hR).1
  have hDc : IsPreconnected D := (mouth_region hR).2.isPreconnected
  have hmemI : ∀ τ : ℝ, 0 < τ → τ < R → (τ : ℂ) * Complex.I ∈ D := by
    intro τ h1 h2
    refine (mouth_mem _ _).2 ⟨by simpa using h1, ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le]
    exact h2
  set C := closure D ∩ sphere (0 : ℂ) R with hC
  have h0C : (0 : ℂ) ∉ h '' C := by
    rintro ⟨w, ⟨hw, hws⟩, he⟩
    have : w = 0 := hhi hw h0D (he.trans h0.symm)
    rw [this, mem_sphere_zero_iff_norm, norm_zero] at hws
    exact hR.ne hws
  have hCc : IsClosed (h '' C) :=
    ((hcpt.inter_right isClosed_sphere).image_of_continuousOn
      (hhc.mono inter_subset_left)).isClosed
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hCc.isOpen_compl 0 h0C
  set V : Set ℂ := Metric.ball 0 ε ∩ {q | e.sign * q.im < 0} with hV
  have hVc : IsPreconnected V := by
    refine ((convex_ball 0 ε).inter ?_).isPreconnected
    cases e
    · have : {q : ℂ | Side.left.sign * q.im < 0} = {q : ℂ | 0 < q.im} := by
        ext q
        simp [Side.sign]
      rw [this]
      exact convex_halfSpace_im_gt 0
    · have : {q : ℂ | Side.right.sign * q.im < 0} = {q : ℂ | q.im < 0} := by
        ext q
        simp [Side.sign]
      rw [this]
      exact convex_halfSpace_im_lt 0
  have hopen : IsOpen (h '' D) := by
    have han : AnalyticOnNhd ℂ g D := hd.analyticOnNhd hDo
    have hg : IsOpen (g '' D) := by
      rcases han.is_constant_or_isOpen hDc with ⟨q, hq⟩ | ho
      · exfalso
        have h1 := hmemI (R/2) (half_pos hR) (half_lt_self hR)
        have h2 := hmemI (R/4) (by positivity) (by linarith)
        have h3 := hi (subset_closure h1) (subset_closure h2) ((hq _ h1).trans (hq _ h2).symm)
        have h4 := congrArg Complex.im h3
        simp at h4
        linarith
      · exact ho D Subset.rfl hDo
    have : h '' D = f.F '' (g '' D) := (image_image _ _ _).symm
    rw [this]
    exact f.F.isOpenMap _ hg
  have hsub : V ⊆ h '' D := by
    refine hVc.subset_of_closure_inter_subset hopen ?_ ?_
    · have hτ : Tendsto (fun τ : ℝ => (τ : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[closure D] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h1 : Continuous fun τ : ℝ => (τ : ℂ) * Complex.I := by fun_prop
          have h2 := h1.tendsto 0
          simp only [Complex.ofReal_zero, zero_mul] at h2
          exact h2.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hR] with τ hτ
          exact subset_closure (hmemI τ hτ.1 hτ.2)
      have h1 := (hhc 0 h0D).tendsto.comp hτ
      have h2 : h 0 = 0 := h0
      rw [h2] at h1
      obtain ⟨τ, h3, h4⟩ :=
        ((h1.eventually (Metric.ball_mem_nhds 0 hε)).and (Ioo_mem_nhdsGT hR)).exists
      have h5 := hmemI τ h4.1 h4.2
      exact ⟨h ((τ : ℂ) * Complex.I), ⟨h3, hsign _ h5⟩, mem_image_of_mem _ h5⟩
    · rintro q ⟨hq, hqV⟩
      have hq' : q ∈ h '' closure D :=
        closure_minimal (image_mono subset_closure)
          (hcpt.image_of_continuousOn hhc).isClosed hq
      obtain ⟨w, hw, rfl⟩ := hq'
      have him : 0 ≤ w.im :=
        closure_minimal (fun v hv => ((mouth_mem _ _).1 hv).1.le)
          (isClosed_le continuous_const Complex.continuous_im) hw
      have hn : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 (mouth_closure _ hw)
      rcases him.eq_or_lt with h1 | h1
      · exfalso
        have e1 : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← h1])
        have h2 : (h w).im = 0 := by
          have h3 := hreal w.re ((Complex.abs_re_le_norm w).trans hn)
          rw [← e1] at h3
          exact h3
        have h4 : e.sign * (h w).im < 0 := hqV.2
        rw [h2, mul_zero] at h4
        exact lt_irrefl _ h4
      rcases hn.eq_or_lt with h2 | h2
      · exact absurd (mem_image_of_mem h (show w ∈ C from
          ⟨hw, mem_sphere_zero_iff_norm.2 h2⟩)) (hb hqV.1)
      · exact mem_image_of_mem _ ((mouth_mem _ _).2 ⟨h1, h2⟩)
  set w : ℕ → ℂ := fun n =>
    if hn : z n ∈ g '' D then hn.choose else ((R/2 : ℝ) : ℂ) * Complex.I with hw
  have hwD : ∀ n, w n ∈ D := by
    intro n
    by_cases hn : z n ∈ g '' D
    · simp only [hw, dif_pos hn]
      exact hn.choose_spec.1
    · simp only [hw, dif_neg hn]
      exact hmemI _ (half_pos hR) (half_lt_self hR)
  have hgw : ∀ᶠ n in atTop, g (w n) = z n := by
    filter_upwards [hz.eventually (Metric.ball_mem_nhds 0 hε), hs] with n h1 h2
    obtain ⟨v, hv, he⟩ := hsub ⟨h1, h2⟩
    have hn : z n ∈ g '' D := ⟨v, hv, f.F.injective he⟩
    simp only [hw, dif_pos hn]
    exact hn.choose_spec.2
  refine ⟨w, hwD, ?_, hgw⟩
  refine hcpt.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (hwD n)) fun q hq hcl => ?_
  obtain ⟨ψ, hψ, hlim⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hcl
  have h1 : Tendsto (w ∘ ψ) atTop (𝓝[closure D] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => subset_closure (hwD _)⟩
  have h2 := (hhc q hq).tendsto.comp h1
  have h3 : Tendsto (h ∘ (w ∘ ψ)) atTop (𝓝 0) := by
    refine (hz.comp hψ.tendsto_atTop).congr' ?_
    filter_upwards [hψ.tendsto_atTop.eventually hgw] with n hn
    change f.F (z (ψ n)) = f.F (g (w (ψ n)))
    rw [hn]
  have h4 : h q = 0 := tendsto_nhds_unique h2 h3
  exact hhi hq h0D (h4.trans h0.symm)

theorem centreMouth {r : Rc} {y : ℝ × PlaneRay} {M : Fld (ctr d)}
    (hm : ReadsFinal k (ctr d) y M) (hl : located d r y) :
    ∃ c t f, Mouth d k r y (hvalue M) c t f := by
  obtain ⟨hex, _, _, _, hbank⟩ := hm
  obtain ⟨hs, hiso, hpos, happ⟩ := hl
  obtain ⟨hz, f, hf, hside⟩ := happ
  obtain ⟨r0, g0, p, L0, F0, hr0, hgd, hgm, hgr, hsp, hpT, hread⟩ :=
    hbank r.2.2.1 hs hiso hpos d.e
  obtain ⟨x₀, hx₀, hpx⟩ := hsp
  obtain ⟨hgc, hgi, hPL, hlift, hLt, hpc, hpm, hord, harg, hlim⟩ := hread
  set a := oldLine y.2 y.1 with ha
  set s := r.2.2.1 with hsdef
  obtain ⟨hPf, hf0, N, hN, hmono, himN⟩ := hf
  have hg0x : g0 (x₀ : ℂ) = a.pos s := by rw [(hpm x₀ hx₀).2, hpx]
  have hcp : ContinuousAt p x₀ := hpc.continuousAt (isOpen_Ioo.mem_nhds hx₀)
  have hev := mouth_isolated hs hiso ⟨hPf, hf0, N, hN, hmono, himN⟩ hN hmono himN
  rw [← ha, ← hpx] at hev
  obtain ⟨η1, hη1, h1⟩ := Metric.eventually_nhds_iff.1 (hcp.eventually hev)
  have hwin := N27_3.real_window (a := a) (s := s) (T := y.1)
    (by
      have e : a.I ∩ Iic y.1 = Iic y.1 := inter_self _
      rw [e]
      exact hiso) hs ⟨hPf, hf0, N, hN, hmono, himN⟩
  obtain ⟨O, hOsub, hOo, hOm⟩ := _root_.eventually_nhds_iff.1 hwin
  have hx₀a : |x₀| < r0 := abs_lt.2 hx₀
  have hx₀c : (x₀ : ℂ) ∈ closure (halfDisk r0) := mouth_real hx₀a
  have hgO : ∀ᶠ w in 𝓝[closure (halfDisk r0)] (x₀ : ℂ), g0 w ∈ O :=
    (hgc _ hx₀c).tendsto.eventually (hOo.mem_nhds (by rw [hg0x]; exact hOm))
  obtain ⟨η2, hη2, h2⟩ := Metric.mem_nhdsWithin_iff.1 hgO
  set R : ℝ := min (min η1 η2) (r0 - |x₀|) / 2 with hRdef
  have hm0 : 0 < min (min η1 η2) (r0 - |x₀|) := lt_min (lt_min hη1 hη2) (sub_pos.2 hx₀a)
  have hR : 0 < R := half_pos hm0
  have hR1 : R < η1 := (half_lt_self hm0).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hR2 : R < η2 := (half_lt_self hm0).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hR0 : R + |x₀| < r0 := by
    have := (half_lt_self hm0).trans_le (min_le_right (min η1 η2) (r0 - |x₀|))
    rw [← hRdef] at this
    linarith
  have hT : MapsTo (fun w : ℂ => w + (x₀ : ℂ)) (halfDisk R) (halfDisk r0) := by
    intro w hw
    have hw' := (mouth_mem _ _).1 hw
    refine (mouth_mem _ _).2 ⟨by simpa using hw'.1, ?_⟩
    have := norm_add_le w (x₀ : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact lt_of_le_of_lt this (by linarith [hw'.2])
  have hTc : MapsTo (fun w : ℂ => w + (x₀ : ℂ)) (closure (halfDisk R))
      (closure (halfDisk r0)) := hT.closure (continuous_id.add continuous_const)
  have hJ : MapsTo (fun x : ℝ => x + x₀) (Ioo (-R) R) (Ioo (-r0) r0) := by
    intro x hx
    have h3 := abs_add_le x x₀
    have h4 : |x| < R := abs_lt.2 hx
    exact abs_lt.1 (lt_of_le_of_lt h3 (by linarith))
  set g1 : ℂ → ℂ := fun w => g0 (w + x₀) with hg1
  have hg1c : ContinuousOn g1 (closure (halfDisk R)) :=
    hgc.comp (continuous_id.add continuous_const).continuousOn hTc
  have hg1i : InjOn g1 (closure (halfDisk R)) := fun z hz w hw e =>
    add_right_cancel (hgi (hTc hz) (hTc hw) e)
  have hg1d : DifferentiableOn ℂ g1 (halfDisk R) :=
    hgd.comp (differentiableOn_id.add_const _) hT
  have hdiam : ∀ x : ℝ, |x| ≤ R →
      g1 (x : ℂ) = a.pos (p (x + x₀)) ∧ (f.F (a.pos (p (x + x₀)))).im = 0 ∧
        p (x + x₀) ∈ N := by
    intro x hx
    have h3 : x + x₀ ∈ Ioo (-r0) r0 :=
      abs_lt.1 (lt_of_le_of_lt (abs_add_le x x₀) (by linarith))
    have h4 : dist (x + x₀) x₀ < η1 := by
      rw [Real.dist_eq, add_sub_cancel_right]
      linarith
    refine ⟨?_, (h1 h4).2.2.1, (h1 h4).2.2.2⟩
    change g0 ((x : ℂ) + (x₀ : ℂ)) = _
    rw [← Complex.ofReal_add]
    exact (hpm _ h3).2
  have hdim : ∀ x : ℝ, |x| ≤ R → (f.F (g1 x)).im = 0 := by
    intro x hx
    rw [(hdiam x hx).1]
    exact (hdiam x hx).2.1
  have hne : ∀ w ∈ halfDisk R, (f.F (g1 w)).im ≠ 0 := by
    intro w hw h0
    have hwO : g1 w ∈ O := by
      refine h2 ⟨?_, hTc (subset_closure hw)⟩
      rw [mem_ball, dist_eq_norm]
      change ‖w + (x₀ : ℂ) - x₀‖ < η2
      rw [add_sub_cancel_right]
      exact ((mouth_mem _ _).1 hw).2.trans hR2
    have h3 : g1 w ∈ a.earlier y.1 := (hOsub _ hwO).2 h0
    have h4 : a.earlier y.1 ⊆ y.2.trace y.1 := by
      refine closure_minimal ?_ hex.2.1.isClosed
      rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
      change Complex.exp (y.2.tipLog u) + 0 ∈ _
      rw [add_zero, hex.2.2.2.2.2.1 u hu]
      exact mem_insert_of_mem _ ⟨u, hu, rfl⟩
    have h5 := hgr (hT hw)
    exact (interior_subset h5).2 (h4 h3)
  set h : ℂ → ℝ := fun w => (f.F (g1 w)).im with hh
  have hhc : ContinuousOn h (halfDisk R) :=
    Complex.continuous_im.comp_continuousOn
      (f.F.continuous.comp_continuousOn (hg1c.mono subset_closure))
  have hDc : IsPreconnected (halfDisk R) := (mouth_region hR).2.isPreconnected
  have hw0 : ((R/2 : ℝ) : ℂ) * Complex.I ∈ halfDisk R := by
    refine (mouth_mem _ _).2 ⟨by simpa using half_pos hR, ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hR).le]
    exact half_lt_self hR
  have hconst : ∀ u ∈ halfDisk R, ∀ v ∈ halfDisk R, h u < 0 → h v < 0 := by
    intro u hu v hv hlt
    by_contra hc
    have hv0 : 0 < h v := lt_of_le_of_ne (not_lt.1 hc) (hne v hv).symm
    obtain ⟨q, hq, he⟩ := hDc.intermediate_value hu hv hhc ⟨hlt.le, hv0.le⟩
    exact hne q hq he
  obtain ⟨e', he'⟩ : ∃ e' : Side, ∀ w ∈ halfDisk R, e'.sign * h w < 0 := by
    rcases lt_or_gt_of_ne (hne _ hw0) with h3 | h3
    · refine ⟨.right, fun w hw => ?_⟩
      have := hconst _ hw0 w hw h3
      simpa [Side.sign] using this
    · refine ⟨.left, fun w hw => ?_⟩
      have h4 : 0 < h w := by
        refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne w hw).symm
        exact lt_asymm (hconst w hw _ hw0 hlt) h3
      simpa [Side.sign] using h4
  set lam0 : ℝ := R/4 with hlam
  have hlam0 : 0 < lam0 := by positivity
  set K : Set ℂ := closure (halfDisk 2) with hK
  have hKm : MapsTo (fun z : ℂ => (lam0 : ℂ) * z) (halfDisk 2) (halfDisk R) := by
    intro z hz
    have hz' := (mouth_mem _ _).1 hz
    refine (mouth_mem _ _).2 ⟨by simpa using mul_pos hlam0 hz'.1, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    have := mul_le_mul_of_nonneg_left hz'.2.le hlam0.le
    rw [hlam] at this ⊢
    linarith
  have hKc : MapsTo (fun z : ℂ => (lam0 : ℂ) * z) K (closure (halfDisk R)) :=
    hKm.closure (continuous_const.mul continuous_id)
  have hKn : ∀ z ∈ K, ‖(lam0 : ℂ) * z‖ ≤ R/2 := by
    intro z hz
    have h3 : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.1 (mouth_closure _ hz)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    have := mul_le_mul_of_nonneg_left h3 hlam0.le
    rw [hlam] at this ⊢
    linarith
  have heq : e'.sign = d.e.sign := by
    have hinj : InjOn (fun z : ℂ => g1 ((lam0 : ℂ) * z)) K := by
      intro u hu v hv e
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hlam0.ne')
        (hg1i (hKc hu) (hKc hv) e)
    have hcont : ContinuousOn (fun z : ℂ => g1 ((lam0 : ℂ) * z)) K :=
      hg1c.comp (continuous_const.mul continuous_id).continuousOn hKc
    have hpl : PairLift K (fun z : ℂ => g1 ((lam0 : ℂ) * z))
        (fun u v => L0 ((lam0 : ℂ) * u + x₀) ((lam0 : ℂ) * v + x₀)) := by
      have hl0 : (lam0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam0.ne'
      refine ⟨?_, fun z hz w hw hne' => ?_⟩
      · refine hPL.1.comp (f := fun q : ℂ × ℂ =>
          ((lam0 : ℂ) * q.1 + x₀, (lam0 : ℂ) * q.2 + x₀)) (by fun_prop) ?_
        rintro q ⟨h3, h4, h5⟩
        exact ⟨hTc (hKc h3), hTc (hKc h4), fun e =>
          h5 (mul_left_cancel₀ hl0 (add_right_cancel e))⟩
      · obtain ⟨h3, h4⟩ := hPL.2 _ (hTc (hKc hz)) _ (hTc (hKc hw))
          (fun e => hne' (mul_left_cancel₀ hl0 (add_right_cancel e)))
        refine ⟨?_, h4⟩
        have hwz : w - z ≠ 0 := sub_ne_zero.2 hne'.symm
        have hdiff : (lam0 : ℂ) * w + x₀ - ((lam0 : ℂ) * z + x₀) = (lam0 : ℂ) * (w - z) := by
          ring
        rw [hdiff] at h3
        have e : (g1 ((lam0 : ℂ) * w) - g1 ((lam0 : ℂ) * z)) / (w - z)
            = (lam0 : ℂ) * ((g0 ((lam0 : ℂ) * w + x₀) - g0 ((lam0 : ℂ) * z + x₀))
              / ((lam0 : ℂ) * (w - z))) := by
          simp only [hg1]
          field_simp
        rw [e]
        exact mouth_argOf hlam0 h3
    have hreal : ∀ z ∈ K, z.im = 0 → (f.F (g1 ((lam0 : ℂ) * z))).im = 0 := by
      intro z hz h0
      have e : (lam0 : ℂ) * z = ((lam0 * z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [h0]
      rw [e]
      refine hdim _ ?_
      have h3 := hKn z hz
      rw [e, Complex.norm_real, Real.norm_eq_abs] at h3
      linarith
    have hsg' : ∀ z ∈ K, 0 < z.im →
        0 < e'.sign * (-f.F (g1 ((lam0 : ℂ) * z))).im := by
      intro z hz h0
      have h3 : (lam0 : ℂ) * z ∈ halfDisk R :=
        (mouth_mem _ _).2 ⟨by simpa using mul_pos hlam0 h0,
          lt_of_le_of_lt (hKn z hz) (half_lt_self hR)⟩
      have h4 := he' _ h3
      rw [Complex.neg_im, mul_neg]
      exact neg_pos.2 h4
    have hI : Complex.I ∈ K :=
      subset_closure ((mouth_mem _ _).2 ⟨by simp, by simp⟩)
    have hcv : Convex ℝ K :=
      ((convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) 2)).closure
    have h1K : ((1 : ℝ) : ℂ) ∈ K := mouth_real (by norm_num)
    have hm1K : ((-1 : ℝ) : ℂ) ∈ K := mouth_real (by norm_num)
    have hpos1 : |lam0| ≤ R := by
      rw [abs_of_pos hlam0, hlam]
      linarith
    have hneg1 : |-lam0| ≤ R := by rwa [abs_neg]
    have hgv : ∀ x : ℝ, |lam0 * x| ≤ R →
        (f.F (g1 ((lam0 : ℂ) * (x : ℂ)))).re = (f.F (a.pos (p (lam0 * x + x₀)))).re := by
      intro x hx
      rw [← Complex.ofReal_mul, (hdiam _ hx).1]
    have hin : ∀ x : ℝ, |x| ≤ R → x + x₀ ∈ Ioo (-r0) r0 := fun x hx =>
      abs_lt.1 (lt_of_le_of_lt (abs_add_le x x₀) (by linarith))
    have hN1 := (hdiam _ hpos1).2.2
    have hN2 := (hdiam _ hneg1).2.2
    have hv1 := hgv 1 (by rwa [mul_one])
    have hv2 := hgv (-1) (by rwa [mul_neg_one])
    rw [mul_one] at hv1
    rw [mul_neg_one] at hv2
    have hsd : d.e.sign = 1 ∨ d.e.sign = -1 := by
      cases d.e <;> simp [Side.sign]
    rcases hsd with hsd | hsd
    · have hp12 : p (lam0 + x₀) < p (-lam0 + x₀) := by
        refine (hord _ (hin _ hpos1) _ (hin _ hneg1)).2 ?_
        rw [hsd]
        linarith
      have h3 := hmono hN1 hN2 hp12
      simp only at h3
      rw [← hv1, ← hv2] at h3
      have h4 := BankOrder (f := f) (e := e') (x := 1) (y := -1) hcont hinj hpl hPf hcv hI
        hreal hsg' h1K hm1K h3
      rw [hsd]
      cases e'
      · simp [Side.sign] at h4
        linarith
      · rfl
    · have hp12 : p (-lam0 + x₀) < p (lam0 + x₀) := by
        refine (hord _ (hin _ hneg1) _ (hin _ hpos1)).2 ?_
        rw [hsd]
        linarith
      have h3 := hmono hN2 hN1 hp12
      simp only at h3
      rw [← hv1, ← hv2] at h3
      have h4 := BankOrder (f := f) (e := e') (x := -1) (y := 1) hcont hinj hpl hPf hcv hI
        hreal hsg' hm1K h1K h3
      rw [hsd]
      cases e'
      · rfl
      · simp [Side.sign] at h4
        linarith
  have hsg : ∀ w ∈ halfDisk R, d.e.sign * (f.F (g1 w)).im < 0 := by
    intro w hw
    rw [← heq]
    exact he' w hw
  have hR' : 0 < R/2 := half_pos hR
  have hmono' := closure_mono (mouth_disk_mono (half_le_self hR.le))
  have hg10 : g1 0 = a.pos s := by
    change g0 (0 + (x₀ : ℂ)) = _
    rw [zero_add, hg0x]
  obtain ⟨w, hwD, hw0t, hwz⟩ := mouth_access (g := g1) (f := f) (e := d.e) hR'
    (hg1c.mono hmono') (hg1i.mono hmono')
    (hg1d.mono (mouth_disk_mono (half_le_self hR.le)))
    (by rw [hg10, hf0])
    (fun x hx => hdim x (hx.trans (half_le_self hR.le)))
    (fun v hv => hsg v (mouth_disk_mono (half_le_self hR.le) hv))
    (z := fun i => d.z (r.2.2.2 i) - d.z 0)
    (by
      have := (f.F.continuous.tendsto (a.pos s)).comp hz
      rwa [hf0] at this) hside
  set c : Frame d.b := ⟨R/3, fun v => g1 v + d.z 0, fun v => F0 (v + x₀),
    fun u v => L0 (u + x₀) (v + x₀), fun n => (w n).re, fun n => (w n).im,
    fun n => ((mouth_mem _ _).1 (hwD n)).1, fun _ => 0⟩ with hc
  have hchart : chartOf d c = g1 := funext fun v => add_sub_cancel_right _ _
  have h3R : 3 * c.ρ = R := by
    change 3 * (R/3) = R
    ring
  refine ⟨c, fun x => p (x + x₀), f, ?_⟩
  unfold Mouth
  dsimp only
  rw [hchart, h3R, ← ha, ← hsdef]
  refine ⟨show (0 : ℝ) < R/3 by positivity, hg1d, fun v hv => hgm (hTc hv),
    fun v hv => hgr (hT hv), ?_, ?_, ?_, hsg, ?_, ?_, ?_⟩
  · refine ⟨hg1c, hg1i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, fun z hz w hw hne' => ?_⟩
      · refine hPL.1.comp (f := fun q : ℂ × ℂ => (q.1 + x₀, q.2 + x₀)) (by fun_prop) ?_
        rintro q ⟨h3, h4, h5⟩
        exact ⟨hTc h3, hTc h4, fun e => h5 (add_right_cancel e)⟩
      · obtain ⟨h3, h4⟩ := hPL.2 _ (hTc hz) _ (hTc hw) (fun e => hne' (add_right_cancel e))
        rw [add_sub_add_right_eq_sub] at h3
        exact ⟨h3, h4⟩
    · refine ⟨hlift.1.comp (continuous_id.add continuous_const).continuousOn hT,
        fun v hv => ?_⟩
      have e : deriv g1 v = deriv g0 (v + x₀) := deriv_comp_add_const g0 (x₀ : ℂ) v
      rw [e]
      exact hlift.2 _ (hT hv)
    · intro v hv
      have h3 : Tendsto (fun u : ℂ => u + x₀) (𝓝[≠] v) (𝓝[≠] (v + x₀)) :=
        tendsto_nhdsWithin_iff.2
          ⟨((continuous_id.add continuous_const).tendsto v).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun u hu e => hu (add_right_cancel e)⟩
      exact (hLt _ (hT hv)).comp h3
    · exact hpc.comp (continuous_id.add continuous_const).continuousOn hJ
    · intro x hx
      refine ⟨(hpm _ (hJ hx)).1, ?_⟩
      change g0 ((x : ℂ) + (x₀ : ℂ)) = _
      rw [← Complex.ofReal_add]
      exact (hpm _ (hJ hx)).2
    · intro x hx z hz
      rw [hord _ (hJ hx) _ (hJ hz), add_sub_add_right_eq_sub]
    · intro x hx z hz hlt
      change _ = _ + L0 ((x : ℂ) + x₀) ((z : ℂ) + x₀)
      rw [← Complex.ofReal_add, ← Complex.ofReal_add]
      exact harg _ (hJ hx) _ (hJ hz) hlt
    · intro x hx
      have h3 : Tendsto (fun u : ℂ => u + x₀) (𝓝[halfDisk R] (x : ℂ))
          (𝓝[halfDisk r0] ((x + x₀ : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hT⟩
        rw [Complex.ofReal_add]
        exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      exact (hlim _ (hJ hx)).comp h3
  · rw [zero_add, hpx]
  · intro x hx
    have h4 : dist (x + x₀) x₀ < η1 := by
      rw [Real.dist_eq, add_sub_cancel_right]
      exact (abs_lt.2 hx).trans hR1
    exact ⟨hpT (hJ hx), (h1 h4).1, (h1 h4).2.1⟩
  · exact (Complex.continuous_re.tendsto 0).comp hw0t
  · exact (Complex.continuous_im.tendsto 0).comp hw0t
  · filter_upwards [hwz] with n hn
    have e : c.aff n Complex.I = w n := Complex.re_add_im (w n)
    change g1 (c.aff n Complex.I) + d.z 0 = _
    rw [e, hn, sub_add_cancel]

end Items
end IGBlueprint.Lib.N27_1.Q025
