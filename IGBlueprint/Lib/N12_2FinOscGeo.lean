import IGBlueprint.Lib.N12_2FinLocDefs

/-!
# Node 12.2: curves with the same ends

`Tame r H c`: between its first exit from the ball at `0` and its last entry to the ball at the pole the curve stays in the band of
half-height `H`. `mat_of_ste`: two tame curves with the same `ste n` match off this band.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.Osc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N12_2Fin
open IGBlueprint.Lib.N12_1Fin (Mat iso_of)
open IGBlueprint.Lib.N6_5Fin (Par par_rev share Share)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- The middle part is in a band. -/
def Tame (r H : ℝ) (c : Curve) : Prop := ∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I, u ≤ v → v ≤ w → c.run u ∉ sBall (pt 0) r → c.run w ∉ sBall pole r →
  c.run v ∈ band 0 |H|

theorem ball_open (x : Sph) (r : ℝ) : IsOpen (sBall x r) := by
  have : sBall x r = (N6_3.outside x r)ᶜ := (compl_compl _).symm
  rw [this]; exact (N6_3.isClosed_outside _ _).isOpen_compl

/-- The first exit from a ball at the start. -/
theorem first_exit {x : Curve} {p : Sph} {r : ℝ} (h0 : x.start ∈ sBall p r) (h1 : x.finish ∉ sBall p r) :
    0 < x.firstTime (sBall p r)ᶜ ∧ x.firstTime (sBall p r)ᶜ ≤ 1 ∧ x.run (x.firstTime (sBall p r)ᶜ) ∉ sBall p r ∧
      sdist p (x.run (x.firstTime (sBall p r)ᶜ)) ≤ r ∧ ∀ t, 0 ≤ t → t < x.firstTime (sBall p r)ᶜ → x.run t ∈ sBall p r := by
  have hZ : IsClosed (sBall p r)ᶜ := (ball_open p r).isClosed_compl
  have hK : IsCompact (I ∩ x.run ⁻¹' (sBall p r)ᶜ) := isCompact_Icc.inter_right (hZ.preimage (N17_2Window.continuous_run x))
  have hI1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨a, ha, hm⟩ := hK.exists_isLeast ⟨1, hI1, h1⟩
  have e : x.firstTime (sBall p r)ᶜ = a := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (Or.inr ⟨ha.1, ha.2⟩)) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    · rintro y (rfl | hy)
      exacts [zero_le_one, hy.1.1]
    · rintro y (rfl | hy)
      exacts [ha.1.2, hm ⟨hy.1, hy.2⟩]
  rw [e]
  have h2 : ∀ t, 0 ≤ t → t < a → x.run t ∈ sBall p r := fun t h0 hta => by
    by_contra h3; exact absurd (hm ⟨⟨h0, hta.le.trans ha.1.2⟩, h3⟩) (not_le.2 hta)
  have a0 : 0 < a := lt_of_le_of_ne ha.1.1 fun h => ha.2 (by rw [← h]; exact h0)
  refine ⟨a0, ha.1.2, ha.2, ?_, h2⟩
  have hc : Tendsto (fun t => sdist p (x.run t)) (𝓝[<] a) (𝓝 (sdist p (x.run a))) :=
    ((N6_3.continuous_sdist_map continuous_id p).comp (N17_2Window.continuous_run x)).tendsto a |>.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT a0] with t ht
  exact le_of_lt (h2 t ht.1.le ht.2)

theorem far_balls {z : Sph} {r : ℝ} (hr : r ≤ 1) (h0 : sdist (pt 0) z ≤ r) (h1 : sdist pole z ≤ r) : False := by
  have h2 := CurveBorel.sdist_triangle pole z (pt 0)
  rw [CurveBorel.sdist_comm z] at h2
  have h5 : sdist pole (pt 0) = Real.pi := by
    rw [N1_1.sdist_pole_pt]; norm_num; ring
  linarith [Real.pi_gt_three]

/-- The two times at which a curve leaves and enters the balls. -/
theorem two_times {x : Curve} (hx : x.Simple) {r : ℝ} (hr : r ≤ 1) (h0 : x.start ∈ sBall (pt 0) r) (h1 : x.finish ∈ sBall pole r) :
    ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ x.through (sBall (pt 0) r)ᶜ = x.part 0 a ∧ x.rev.through (sBall pole r)ᶜ = (x.part b 1).rev ∧
      (x.run a ∉ sBall (pt 0) r ∧ x.run b ∉ sBall pole r) ∧ (∀ t, 0 ≤ t → t < a → x.run t ∈ sBall (pt 0) r) ∧
      ∀ t, b < t → t ≤ 1 → x.run t ∈ sBall pole r := by
  have n0 : x.finish ∉ sBall (pt 0) r := fun h => far_balls hr (le_of_lt h) (le_of_lt h1)
  have n1 : x.start ∉ sBall pole r := fun h => far_balls hr (le_of_lt h0) (le_of_lt h)
  obtain ⟨a1, a2, a3, a4, a5⟩ := first_exit h0 n0
  obtain ⟨b1, b2, b3, b4, b5⟩ := first_exit (x := x.rev) (p := pole) (r := r) (by rw [N31_6.start_rev]; exact h1) (by rw [N31_6.finish_rev]; exact n1)
  set a := x.firstTime (sBall (pt 0) r)ᶜ with ha
  set T := x.rev.firstTime (sBall pole r)ᶜ with hT
  obtain ⟨φ, hφ⟩ := par_rev hx
  obtain ⟨q, hq, hqT⟩ := hφ.surj T ⟨b1.le, b2⟩
  have er : x.rev.run T = x.run (1 - q) := by rw [← hqT]; exact hφ.run q hq
  rw [er] at b3 b4
  have q0 : 0 < q := lt_of_le_of_ne hq.1 fun h => b1.ne (by rw [← hqT, ← h, hφ.zero])
  have q1 : q < 1 := lt_of_le_of_ne hq.2 fun h => far_balls hr (le_of_lt h0) (by
    have := b4; rwa [h, sub_self] at this)
  have hball : ∀ t, 1 - q < t → t ≤ 1 → x.run t ∈ sBall pole r := fun t h2 h3 => by
    have h4 : 1 - t ∈ I := ⟨by linarith, by linarith⟩
    have h5 := b5 (φ (1 - t)) (hφ.mem _ h4).1 (by rw [← hqT]; exact hφ.mono h4 hq (by linarith))
    have h6 := hφ.run _ h4
    simp only [sub_sub_cancel] at h6
    rwa [h6] at h5
  have hab : a < 1 - q := by
    rcases lt_trichotomy a (1 - q) with h | h | h
    · exact h
    · exact (far_balls hr a4 (by rw [h]; exact b4)).elim
    · exact (far_balls hr a4 (le_of_lt (hball a h a2))).elim
  refine ⟨a, 1 - q, a1, hab, by linarith, rfl, ?_, ⟨a3, b3⟩, a5, hball⟩
  have h2 := (rev_parts' hx hφ (s := 1 - q) (by linarith) (by linarith)).1
  rw [sub_sub_cancel, hqT] at h2
  exact h2

/-- **Common ends and middles in a band.** -/
theorem mat_of_parts {x y : Curve} (hx : x.Simple) (hy : y.Simple) {H a b u v : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hu : 0 < u)
    (huv : u < v) (hv : v < 1) (e1 : x.part 0 a = y.part 0 u) (e2 : x.part b 1 = y.part v 1) (h1 : ∀ t ∈ Icc a b, x.run t ∈ band 0 |H|)
    (h2 : ∀ t ∈ Icc u v, y.run t ∈ band 0 |H|) : Mat H x y := by
  obtain ⟨θ, hθ⟩ := share hx hy le_rfl ha (hab.trans hb).le le_rfl hu (huv.trans hv).le e1
  obtain ⟨η, hη⟩ := share hx hy (ha.trans hab).le hb le_rfl (hu.trans huv).le hv le_rfl e2
  have hd := sub_pos.2 hab
  have hd' := sub_pos.2 huv
  let μ : ℝ → ℝ := fun t => u + (v - u) * ((t - a) / (b - a))
  have μa : μ a = u := by simp [μ]
  have μb : μ b = v := by simp [μ, div_self hd.ne']
  have μm : StrictMono μ := fun s t hst => by
    have h1 : (s - a) / (b - a) < (t - a) / (b - a) := div_lt_div_of_pos_right (by linarith) hd
    have := mul_lt_mul_of_pos_left h1 hd'
    show u + _ < u + _
    linarith
  let ψ : ℝ → ℝ := fun t => if t ≤ a then θ t else if t ≤ b then μ t else η t
  have ψ1 : ∀ t, t ≤ a → ψ t = θ t := fun t ht => by simp only [ψ, ite_eq_left ht]
  have ψ2 : ∀ t, a ≤ t → t ≤ b → ψ t = μ t := fun t h1 h2 => by
    rcases h1.eq_or_lt with rfl | h1
    · rw [ψ1 _ le_rfl, hθ.right, μa]
    · simp only [ψ, ite_eq_right (not_le.2 h1), ite_eq_left h2]
  have ψ3 : ∀ t, b ≤ t → ψ t = η t := fun t h1 => by
    rcases h1.eq_or_lt with rfl | h1
    · rw [ψ2 _ hab.le le_rfl, μb, hη.left]
    · simp only [ψ, ite_eq_right (not_le.2 (hab.trans h1)), ite_eq_right (not_le.2 h1)]
  have m1 : ∀ t, a ≤ t → t ≤ b → μ t ∈ Icc u v := fun t h1 h2 => by
    rw [← μa, ← μb]
    exact ⟨μm.monotone h1, μm.monotone h2⟩
  have hmem : ∀ t ∈ I, ψ t ∈ I := fun t ht => by
    rcases le_total t a with h1 | h1
    · rw [ψ1 t h1]
      have h2 := hθ.mem t ⟨ht.1, h1⟩
      exact ⟨h2.1, h2.2.trans (huv.trans hv).le⟩
    rcases le_total t b with h2 | h2
    · rw [ψ2 t h1 h2]
      exact ⟨hu.le.trans (m1 t h1 h2).1, (m1 t h1 h2).2.trans hv.le⟩
    · rw [ψ3 t h2]
      have h3 := hη.mem t ⟨h2, ht.2⟩
      exact ⟨(hu.trans huv).le.trans h3.1, h3.2⟩
  have s1 : StrictMonoOn ψ (Icc 0 a) := hθ.mono.congr fun t ht => (ψ1 t ht.2).symm
  have s2 : StrictMonoOn ψ (Icc a b) := (μm.strictMonoOn _).congr fun t ht => (ψ2 t ht.1 ht.2).symm
  have s3 : StrictMonoOn ψ (Icc b 1) := hη.mono.congr fun t ht => (ψ3 t ht.1).symm
  have s12 : StrictMonoOn ψ (Icc 0 b) := by
    have := s1.union s2 (c := a) ⟨right_mem_Icc.2 ha.le, fun t ht => ht.2⟩
      ⟨left_mem_Icc.2 hab.le, fun t ht => ht.1⟩
    rwa [Icc_union_Icc_eq_Icc ha.le hab.le] at this
  have s123 : StrictMonoOn ψ I := by
    have := s12.union s3 (c := b) ⟨right_mem_Icc.2 (ha.trans hab).le, fun t ht => ht.2⟩
      ⟨left_mem_Icc.2 hb.le, fun t ht => ht.1⟩
    rwa [Icc_union_Icc_eq_Icc (ha.trans hab).le hb.le] at this
  have hsurj : ∀ w ∈ I, ∃ t ∈ I, ψ t = w := fun w hw => by
    rcases le_total w u with h1 | h1
    · obtain ⟨t, ht, he⟩ := hθ.surj w ⟨hw.1, h1⟩
      exact ⟨t, ⟨ht.1, ht.2.trans (hab.trans hb).le⟩, (ψ1 t ht.2).trans he⟩
    rcases le_total w v with h2 | h2
    · have hq : (w - u) / (v - u) ∈ I := ⟨div_nonneg (sub_nonneg.2 h1) hd'.le,
        (div_le_one hd').2 (by linarith)⟩
      have h3 := mul_nonneg hd.le hq.1
      have h4 := mul_le_mul_of_nonneg_left hq.2 hd.le
      have h5 : a ≤ a + (b - a) * ((w - u) / (v - u)) := by linarith
      have h6 : a + (b - a) * ((w - u) / (v - u)) ≤ b := by linarith
      refine ⟨_, ⟨ha.le.trans h5, h6.trans hb.le⟩, (ψ2 _ h5 h6).trans ?_⟩
      show u + (v - u) * ((a + (b - a) * ((w - u) / (v - u)) - a) / (b - a)) = w
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne', mul_div_cancel₀ _ hd'.ne', add_sub_cancel]
    · obtain ⟨t, ht, he⟩ := hη.surj w ⟨h2, hw.2⟩
      exact ⟨t, ⟨(ha.trans hab).le.trans ht.1, ht.2⟩, (ψ3 t ht.1).trans he⟩
  obtain ⟨e, he⟩ := iso_of hmem s123 hsurj
  refine ⟨e, fun t => ?_⟩
  have r1 : x.rep t = x.run t := (N17_2Chart.run_coe x t).symm
  have r2 : y.rep (e t) = y.run (ψ t) := by rw [← he, N17_2Chart.run_coe]
  rw [r1, r2]
  rcases le_total (t : ℝ) a with h3 | h3
  · left; rw [ψ1 _ h3]; exact (hθ.run t ⟨t.2.1, h3⟩).symm
  rcases le_total (t : ℝ) b with h4 | h4
  · right
    rw [ψ2 _ h3 h4]
    exact ⟨h1 _ ⟨h3, h4⟩, h2 _ (m1 _ h3 h4)⟩
  · left; rw [ψ3 _ h4]; exact (hη.run t ⟨h4, t.2.2⟩).symm

/-- **Curves with the same ends match** off a band. -/
theorem mat_of_ste {n : ℕ} {H : ℝ} {x y : Curve} (hx : x.Simple) (hy : y.Simple) (x0 : x.start ∈ sBall (pt 0) (1 / (n + 1)))
    (x1 : x.finish ∈ sBall pole (1 / (n + 1))) (y0 : y.start ∈ sBall (pt 0) (1 / (n + 1))) (y1 : y.finish ∈ sBall pole (1 / (n + 1)))
    (tx : Tame (1 / (n + 1)) H x) (ty : Tame (1 / (n + 1)) H y) (h : ste n x = ste n y) : Mat H x y := by
  have hr : (1 : ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨a, b, a1, a2, a3, a4, a5, ⟨a6, a7⟩, -, -⟩ := two_times hx hr x0 x1
  obtain ⟨u, v, u1, u2, u3, u4, u5, ⟨u6, u7⟩, -, -⟩ := two_times hy hr y0 y1
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1 : x.through (sBall (pt 0) (1 / (n + 1)))ᶜ = y.through (sBall (pt 0) (1 / (n + 1)))ᶜ := h1
  have h2 : x.rev.through (sBall pole (1 / (n + 1)))ᶜ = y.rev.through (sBall pole (1 / (n + 1)))ᶜ := h2
  rw [a4, u4] at h1
  rw [a5, u5] at h2
  have h3 := congrArg Curve.rev h2
  rw [N14_1.rev_rev_curve, N14_1.rev_rev_curve] at h3
  refine mat_of_parts hx hy a1 a2 a3 u1 u2 u3 h1 h3 (fun t ht => ?_) fun t ht => ?_
  · exact tx a ⟨a1.le, (a2.trans a3).le⟩ t ⟨a1.le.trans ht.1, ht.2.trans a3.le⟩ b ⟨(a1.trans a2).le, a3.le⟩ ht.1 ht.2 a6 a7
  · exact ty u ⟨u1.le, (u2.trans u3).le⟩ t ⟨u1.le.trans ht.1, ht.2.trans u3.le⟩ v ⟨(u1.trans u2).le, u3.le⟩ ht.1 ht.2 u6 u7

/-- Parts of tame curves are tame. -/
theorem Tame.part {r H : ℝ} {c : Curve} (h : Tame r H c) (hc : c.Simple) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    Tame r H (c.part s t) := by
  obtain ⟨φ, hφ⟩ := N6_5Fin.par_part hc hs hst ht
  have hd := sub_pos.2 hst
  have key : ∀ u ∈ I, s + (t - s) * u ∈ I := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  intro u hu v hv w hw huv hvw h1 h2
  obtain ⟨u', hu', rfl⟩ := hφ.surj u hu
  obtain ⟨v', hv', rfl⟩ := hφ.surj v hv
  obtain ⟨w', hw', rfl⟩ := hφ.surj w hw
  rw [hφ.run _ hu'] at h1
  rw [hφ.run _ hw'] at h2
  rw [hφ.run _ hv']
  have m1 := (hφ.mono.le_iff_le hu' hv').1 huv
  have m2 := (hφ.mono.le_iff_le hv' hw').1 hvw
  exact h _ (key u' hu') _ (key v' hv') _ (key w' hw') (by nlinarith) (by nlinarith) h1 h2

/-- A matching off a band is an ordered matching near the ends. -/
theorem ordered_of_mat {H v : ℝ} {c d : Curve} (h : Mat H c d) (hv : |H| ≤ v) (e : End) : OrderedMatch (e.near v) c d := by
  have hdis : ∀ z ∈ e.near v, z ∉ band 0 |H| := fun z hz hb => by
    obtain ⟨b1, b2⟩ := hb
    rcases near_iff.1 hz with rfl | ⟨h1, h2, h3⟩
    · cases e
      exacts [b2 (Or.inl rfl), b1 (Or.inl rfl)]
    · cases e
      · refine b2 (Or.inr ⟨h2, ?_⟩)
        have h3 : v < -1 * level z := h3
        linarith
      · refine b1 (Or.inr ⟨h1, ?_⟩)
        have h3 : v < 1 * level z := h3
        linarith
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun t ht => (hf t).resolve_right fun h1 => ?_⟩
  rcases ht with ht | ht
  exacts [hdis _ ht h1.1, hdis _ ht h1.2]

end IGBlueprint.Lib.N12_2Fin.Osc
