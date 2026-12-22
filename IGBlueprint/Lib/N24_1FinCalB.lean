import IGBlueprint.Lib.N24_1FinCal

/-!
# Node 24.1: the calibration of the opening

The calibration at the anchor is the constant `calC`; hence `cal_eq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW

variable (o : Opening)

/-- The geometric part of the validity of an opening. -/
structure Geo (o : Opening) : Prop where
  ordered : o.a.ordered
  R_pos : 0 < o.R
  z_big : 8 * o.R < o.z.im
  marks : ∀ i, cis (o.a.v i) ≠ o.poleImage

theorem Geo.z_pos {o : Opening} (g : Geo o) : 0 < o.z.im := by linarith [g.R_pos, g.z_big]

theorem Geo.gap_ne {o : Opening} (g : Geo o) : ∀ i, o.a.gap i ≠ o.pivot := gap_ne_pivot g.z_pos g.marks

theorem geo_of_valid {o : Opening} (hv : o.valid) : Geo o :=
  ⟨hv.1.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩

variable {o}

/-- The mean of the word on the half-plane. -/
theorem word_mean_eq (g : Geo o) (q : ℝ) {w : ℂ} (hw : 0 < w.im) :
    o.word.mean q w = lHarm q o.a.ρ (Rt o) o.location w := by
  have hord := word_ordered o g.z_pos g.marks g.ordered
  rw [lHarm_word o g.gap_ne q (x := o.location) (gL := fun x => x) (gR := fun x => x)
    (fun _ _ => rfl) (fun _ _ => rfl), Sec4.eq_meanHarmonic_of_isBoundedHarmonicExtension q o.word.ρL o.word.ρR
      (N37_3.mean_spec q o.word) (show w ∈ QuantumZipper.H from hw)]
  congr 1
  · funext j; exact min_eq_right (hord.2.1 j)
  · funext j; exact max_eq_right (hord.2.2.2 j)

theorem mem_marks (g : Geo o) (i : o.a.Idx) : o.location i ∈ o.word.marks := by
  by_cases hi : Rt o i
  · have hm : (o.location i, o.a.ρ i) ∈ o.word.right := by
      unfold Opening.word
      exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨by simp, decide_eq_true hi⟩, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hm
    have : o.word.xR j = o.location i := by unfold Word.xR; rw [hj]
    rw [← this]
    exact Or.inr (Or.inr ⟨j, rfl⟩)
  · have hm : (o.location i, o.a.ρ i) ∈ o.word.left := by
      unfold Opening.word
      exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨by simp, decide_eq_true
        (lt_of_le_of_ne (not_lt.1 hi) (g.gap_ne i).symm)⟩, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hm
    have : o.word.xL j = o.location i := by unfold Word.xL; rw [hj]
    rw [← this]
    exact Or.inr (Or.inl ⟨j, rfl⟩)

theorem slit_one_sub {u : ℂ} (h : ‖u‖ ≤ 1) (h1 : u ≠ 1) : 1 - u ∈ Complex.slitPlane := by
  left
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  refine lt_of_le_of_ne ((Complex.re_le_norm u).trans h) fun he => h1 ?_
  have h2 : Complex.normSq u ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) h
  rw [Complex.normSq_apply, he] at h2
  have h3 : u.im = 0 := by nlinarith [mul_self_nonneg u.im, mul_self_eq_zero.1 (le_antisymm (by linarith : u.im * u.im ≤ 0) (mul_self_nonneg _))]
  exact Complex.ext he h3

theorem norm_f_real (hz : 0 < o.z.im) (x : ℝ) : ‖o.f x‖ = 1 := by
  have hne : (x : ℂ) - star o.z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im,
      Complex.ofReal_im] at this
    linarith
  have h1 : ‖(x : ℂ) - star o.z‖ = ‖(x : ℂ) - o.z‖ := by
    rw [← Complex.norm_conj ((x : ℂ) - o.z), map_sub, Complex.conj_ofReal, Complex.star_def]
  unfold Opening.f
  rw [norm_div, norm_mul, norm_pole hz, one_mul, h1, div_self]
  rw [← h1]; exact norm_ne_zero_iff.2 hne

/-- The angular terms are continuous at a boundary point off the marks. -/
theorem tendsto_ang (hz : 0 < o.z.im) {x φ : ℝ} (hne : o.f x ≠ cis φ) :
    Tendsto (fun w => ang φ (o.f w)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (ang φ (o.f x))) := by
  have hf : Tendsto o.f (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (o.f x)) :=
    ((continuousOn_f hz) x (by simp)).mono_left (nhdsWithin_mono _ fun w (hw : 0 < w.im) => hw.le)
  have hs : 1 - o.f x * cis (-φ) ∈ Complex.slitPlane := by
    refine slit_one_sub ?_ fun h => hne ?_
    · rw [norm_mul, norm_cis, norm_f_real hz, one_mul]
    · have h2 : cis (-φ) * cis φ = 1 := by
        rw [cis_mul_cis, neg_add_cancel]; simp [cis]
      calc o.f x = o.f x * cis (-φ) * cis φ := by rw [mul_assoc, h2, mul_one]
        _ = cis φ := by rw [h, one_mul]
  exact (Complex.continuousAt_arg hs).tendsto.comp ((hf.mul_const _).const_sub 1)

theorem calibration_eq (hv : o.valid) {q : ℝ} (b C : ℝ) :
    o.calibration q b C = calC o q C b := by
  have g := geo_of_valid hv
  have hz := g.z_pos
  have hzb := g.z_big
  have hR := g.R_pos
  have hx := hv.2.2.2.2.1
  have hxm := hv.2.2.2.2.2
  have hx3 : ‖(o.x : ℂ)‖ < 3 * o.R := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hx.2]
  have h3 := norm_z_gt o hzb hR
  have h3c : 3 * o.R < ‖conj o.z‖ := by rwa [Complex.norm_conj]
  have hx0 : o.x ≠ 0 := fun h => by
    have := hx.1; rw [h, abs_zero] at this; linarith
  have hinj : ∀ v : ℂ, o.f o.x = v → o.inv v = o.x := fun v h => by
    rw [← h]; exact inv_f hz (by simp)
  have hne0 : o.f o.x ≠ cis o.a.w := fun h => by
    have h1 := hinj _ h
    rw [← f_zero hz, inv_f hz (by simp)] at h1
    exact hx0 (by exact_mod_cast h1.symm)
  have hnei : ∀ i, o.f o.x ≠ cis (o.a.v i) := fun i h => by
    have h1 := hinj _ h
    refine hxm ?_
    have h2 : o.location i = o.x := by rw [Opening.location, h1, Complex.ofReal_re]
    rw [← h2]; exact mem_marks g i
  set l := 𝓝[QuantumZipper.H] (o.x : ℂ) with hl
  have hne : l.NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]
    simp [QuantumZipper.Hbar]
  -- the left side converges to its value at the anchor
  have hharm : Tendsto (fun w => o.a.harmonic q C (o.f w)) l (𝓝 (o.a.harmonic q C (o.f o.x))) := by
    simp only [harmonic_eq, cHarm]
    exact (((tendsto_ang hz hne0).const_mul _).const_sub _).sub
      (tendsto_finsetSum _ fun i _ => (tendsto_ang hz (hnei i)).const_mul _)
  have hplog : ∀ a : ℂ, 3 * o.R < ‖a‖ → Tendsto (poleLog a) l (𝓝 (poleLog a o.x)) := fun a ha =>
    (((differentiableOn_poleLog ha.le).continuousOn).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx3))).tendsto.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ w in l, ‖w‖ < 3 * o.R := by
    have := (isOpen_ball (x := (0 : ℂ)) (ε := 3 * o.R)).mem_nhds (mem_ball_zero_iff.2 hx3)
    filter_upwards [nhdsWithin_le_nhds this] with w hw using mem_ball_zero_iff.1 hw
  have hcorr : Tendsto (o.correction q b) l (𝓝 (o.correction q b o.x)) := by
    have hL : Tendsto o.lift l (𝓝 (o.lift o.x)) := by
      rw [lift_eq o hzb hR hx3]
      refine Tendsto.congr' ?_ (((hplog _ h3).const_add (o.a.w * Complex.I)).sub (hplog _ h3c))
      filter_upwards [hnear] with w hw using (lift_eq o hzb hR hw).symm
    have hDl : Tendsto o.dlift l (𝓝 (o.dlift o.x)) := by
      rw [dlift_eq o hzb hR hx3]
      refine Tendsto.congr' ?_ (((hplog _ h3c).const_mul 2).const_sub _)
      filter_upwards [hnear] with w hw using (dlift_eq o hzb hR hw).symm
    unfold Opening.correction
    exact ((((Complex.continuous_im.tendsto _).comp hL).const_mul _).add
      (((Complex.continuous_re.tendsto _).comp hL).const_mul _)).sub
      (((Complex.continuous_im.tendsto _).comp hDl).const_mul _)
  -- the right side
  have hmean : Tendsto (fun w => lHarm q o.a.ρ (Rt o) o.location w) l (𝓝 (o.word.heights q o.x)) := by
    refine Tendsto.congr' ?_ ((N37_3.mean_spec q o.word).2.2 o.x hxm)
    filter_upwards [self_mem_nhdsWithin] with w hw using word_mean_eq g q hw
  have hpole : Tendsto (poleFun (o.a.strength q) b o.z) l (𝓝 0) := by
    rw [← poleFun_real (o.a.strength q) b (a := o.z) hz.ne' o.x]
    exact (continuousAt_poleFun _ _ hz.ne' o.x).tendsto.mono_left nhdsWithin_le_nhds
  have hR2 := (hmean.add hpole).add_const (calC o q C b)
  have hL2 := hharm.add hcorr
  have hEq : (fun w => o.a.harmonic q C (o.f w) + o.correction q b w) =ᶠ[l] fun w =>
      lHarm q o.a.ρ (Rt o) o.location w + poleFun (o.a.strength q) b o.z w + calC o q C b := by
    filter_upwards [self_mem_nhdsWithin, hnear] with w hw hw3
    exact mean_pre o hzb hR g.ordered g.marks q b C hw3 hw
  have hlim := tendsto_nhds_unique (hR2.congr' hEq.symm) hL2
  unfold Opening.calibration
  rw [← hlim]
  ring

/-- **The calibrated mean of the opening.** -/
theorem cal_eq (hv : o.valid) (q b C : ℝ) {w : ℂ} (hw : ‖w‖ < 3 * o.R) (hwi : 0 < w.im) :
    o.a.harmonic q C (o.f w) + (o.correction q b w - o.calibration q b C) =
      o.word.mean q w + poleFun (o.a.strength q) b o.z w := by
  have g := geo_of_valid hv
  have := mean_pre o g.z_big g.R_pos g.ordered g.marks q b C hw hwi
  rw [calibration_eq hv, word_mean_eq g q hwi]
  linarith

end IGBlueprint.Lib.N24_1Fin
