import IGBlueprint.Lib.N62_8FinDetGrm
import IGBlueprint.Lib.N62_8FinDetHgt
import IGBlueprint.Lib.N29_5FinUnif

/-!
# Node 62.8: the small window at the contact

`half_fill`: a flat injective image of a half disc fills a half disc at its real boundary point.
`clear_disc`: the image of a small half disc under the receiver is a clear side of the wall.
`grows`: a chart of a cap which is real on one flat side runs there in the positive direction.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

/-- The closed half disc. -/
def lid (r : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ ≤ r}

theorem lid_compact (r : ℝ) : IsCompact (lid r) := by
  have h : lid r = closedBall 0 r ∩ {z | 0 ≤ z.im} := by
    ext z; simp only [lid, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq]; tauto
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem half_lid (r : ℝ) : halfDisk r ⊆ lid r := fun _ hz => ⟨le_of_lt hz.1, (mem_ball_zero_iff.1 hz.2).le⟩

theorem lid_base {r r' : ℝ} (h : r' < r) : lid r' ⊆ base r := fun _ hz => ⟨hz.1, hz.2.trans_lt h⟩

theorem half_fill {g : ℂ → ℂ} {r r' : ℝ} (hr' : 0 < r') (hrr : r' < r) (hc : ContinuousOn g (base r)) (hi : InjOn g (base r))
    (h0 : g 0 = 0) (hre : ∀ x ∈ Ioo (-r) r, (g (x : ℝ)).im = 0) (hup : ∀ z ∈ base r, 0 < z.im → 0 < (g z).im)
    (ho : IsOpen (g '' halfDisk r')) : ∃ e > 0, ∀ w : ℂ, 0 < w.im → ‖w‖ < e → w ∈ g '' halfDisk r' := by
  have hK := lid_compact r'
  have hKb := lid_base hrr
  have hS : IsCompact (lid r' ∩ sphere 0 r') := hK.inter_right isClosed_sphere
  have h1 : IsClosed (g '' (lid r' ∩ sphere 0 r')) :=
    (hS.image_of_continuousOn (hc.mono (inter_subset_left.trans hKb))).isClosed
  have h0b : (0 : ℂ) ∈ base r := ⟨le_rfl, by rw [norm_zero]; linarith⟩
  have h2 : (0 : ℂ) ∉ g '' (lid r' ∩ sphere 0 r') := by
    rintro ⟨z, hz, he⟩
    have h3 := hi (hKb hz.1) h0b (he.trans h0.symm)
    have h4 := mem_sphere_zero_iff_norm.1 hz.2
    rw [h3, norm_zero] at h4
    exact hr'.ne h4
  obtain ⟨e, he, h3⟩ := Metric.isOpen_iff.1 h1.isOpen_compl 0 h2
  refine ⟨e, he, ?_⟩
  set B : Set ℂ := {w | 0 < w.im} ∩ ball 0 e with hB
  have hBc : IsPreconnected B := ((convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) e)).isPreconnected
  have key : B ⊆ g '' halfDisk r' := by
    refine hBc.subset_of_closure_inter_subset ho ?_ ?_
    · have h4 : Tendsto (fun x : ℝ => g ((x : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
        have h5 := hc 0 h0b
        rw [ContinuousWithinAt, h0] at h5
        refine h5.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have : Tendsto (fun x : ℝ => (x : ℂ) * Complex.I) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) :=
            (Continuous.mul Complex.continuous_ofReal continuous_const).tendsto 0
          rw [Complex.ofReal_zero, zero_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (hr'.trans hrr)] with x hx
          exact ⟨by simpa using hx.1.le, by simpa [abs_of_pos hx.1] using hx.2⟩
      obtain ⟨x, h6, h7⟩ := ((h4.eventually (ball_mem_nhds 0 he)).and (Ioo_mem_nhdsGT hr')).exists
      have h8 : (x : ℂ) * Complex.I ∈ halfDisk r' :=
        ⟨show 0 < ((x : ℂ) * Complex.I).im by simpa using h7.1, by simpa [abs_of_pos h7.1] using h7.2⟩
      exact ⟨_, ⟨hup _ (hKb (half_lid _ h8)) h8.1, h6⟩, ⟨_, h8, rfl⟩⟩
    · rintro w ⟨hw, hwB⟩
      have h4 : closure (g '' halfDisk r') ⊆ g '' lid r' :=
        closure_minimal (image_mono (half_lid r')) (hK.image_of_continuousOn (hc.mono hKb)).isClosed
      obtain ⟨z, hz, rfl⟩ := h4 hw
      refine ⟨z, ⟨?_, ?_⟩, rfl⟩
      · rcases hz.1.lt_or_eq with h | h
        · exact h
        · have h5 : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [← h])
          have h6 := hre z.re (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (hz.2.trans_lt hrr)))
          rw [h5] at h6
          exact absurd (show 0 < (g z).im from hwB.1) (by rw [h6]; exact lt_irrefl _)
      · rw [mem_ball_zero_iff]
        refine lt_of_le_of_ne hz.2 fun h => h3 hwB.2 ⟨z, ⟨hz, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩
  exact fun w h1 h2 => key ⟨h1, mem_ball_zero_iff.2 h2⟩

variable {U : Window} {d : Receiver} {A : Passage} {x₀ s' r₁ : ℝ} {L : ℂ → ℂ → ℝ} {ρ : ℝ → ℝ}

theorem seat_open (hS : Seat d A U x₀ s' r₁ L ρ) {r' : ℝ} (hr : r' ≤ r₁) : IsOpen (seat d x₀ '' halfDisk r') :=
  QuantumZipper.CA.Koebe.isOpen_image_of_injOn (N26_2.isOpen_halfDisk r₁) hS.chart.diff (hS.chart.inj.mono half_sub_base)
    (fun _ hz => ⟨hz.1, ball_subset_ball hr hz.2⟩) (N26_2.isOpen_halfDisk r')

theorem seat_zero (hS : Seat d A U x₀ s' r₁ L ρ) : seat d x₀ 0 = A.pos s' := by
  have := (hS.chart.mem 0 ⟨by linarith [hS.chart.pos], hS.chart.pos⟩).2
  rwa [Complex.ofReal_zero, hS.chart.at_] at this

/-- **The clear side.** -/
theorem clear_disc (hS : Seat d A U x₀ s' r₁ L ρ) {f : Flattening} (hf : f.straight A s') {r' : ℝ} (hr' : 0 < r')
    (hr1 : r' ≤ r₁) : ∀ᶠ z in 𝓝 (A.pos s'), 0 < -(f.F z).im * d.s.opp.sign → z ∈ seat d x₀ '' halfDisk r' := by
  obtain ⟨r, hr, m, f1, -, f3⟩ := flat_turn hS hf
  set m := min r r' / 2 with hm
  have hmin : 0 < min r r' := lt_min hr.1 hr'
  have hm0 : 0 < m := half_pos hmin
  have hmr : m < r := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hmr' : m ≤ r' := (half_le_self hmin.le).trans (min_le_right _ _)
  have hsub : base r ⊆ base r₁ := base_mono hr.2
  let e : ℂ ≃ₜ ℂ := f.F.trans (Homeomorph.mulLeft₀ _ (sign_ne d.s))
  have he : flat d x₀ f = e ∘ seat d x₀ := rfl
  obtain ⟨δ, hδ, h1⟩ := half_fill (g := flat d x₀ f) hm0 hmr
    (by rw [he]; exact e.continuous.comp_continuousOn (hS.chart.cont.mono hsub))
    (by rw [he]; exact e.injective.comp_injOn (hS.chart.inj.mono hsub))
    (by rw [flat, seat_zero hS, hf.2.1, mul_zero]) f1 (fun z hz => (f3 z hz).1)
    (by rw [he, image_comp]; exact e.isOpenMap _ (seat_open hS (hmr'.trans hr1)))
  have h0 : e (A.pos s') = 0 := by
    show ((d.s.sign : ℝ) : ℂ) * f.F (A.pos s') = 0
    rw [hf.2.1, mul_zero]
  have h2 : ∀ᶠ z in 𝓝 (A.pos s'), ‖e z‖ < δ := by
    have h3 := e.continuous.continuousAt (x := A.pos s')
    rw [ContinuousAt, h0] at h3
    filter_upwards [h3.eventually (ball_mem_nhds 0 hδ)] with z hz using mem_ball_zero_iff.1 hz
  filter_upwards [h2] with z hz hz'
  have h4 : (e z).im = -(f.F z).im * d.s.opp.sign := by
    show (((d.s.sign : ℝ) : ℂ) * f.F z).im = _
    rw [Complex.im_ofReal_mul]
    cases d.s <;> simp [Side.sign, Side.opp]
  rw [← h4] at hz'
  obtain ⟨v, hv, h5⟩ := h1 _ hz' hz
  exact ⟨v, ⟨hv.1, ball_subset_ball hmr' hv.2⟩, e.injective h5⟩

/-- **The direction of the free side.** -/
theorem grows {P : ℂ → ℂ} {s : Side} (hc : ContinuousOn P (closure (halfDisk 2))) (hd : DifferentiableOn ℂ P (halfDisk 2))
    (hm : MapsTo P (halfDisk 2) H) (hi : InjOn P (halfDisk 2)) (hr : ∀ x ∈ s.ray, |x| ≤ 2 → (P (x : ℝ)).im = 0) :
    ∀ x ∈ s.ray, |x| ≤ 2 → s.sign * (P 0).re < s.sign * (P (x : ℝ)).re := by
  have hcl : ∀ x : ℝ, |x| ≤ 2 → (x : ℂ) ∈ closure (halfDisk 2) := fun x hx => N36_1Fin.real_mem_cap (abs_le.1 hx)
  have hv : ∀ x : ℝ, (x : ℂ) ∈ ball ((s.sign : ℝ) : ℂ) 1 → x ∈ s.ray ∧ |x| < 2 := fun x hx => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hx
    revert hx
    cases s <;> simp only [Side.sign, Side.ray, mem_ofPred_eq, abs_lt] <;> rintro ⟨h1, h2⟩ <;>
      refine ⟨by linarith, by linarith, by linarith⟩
  have hbs : ball ((s.sign : ℝ) : ℂ) 1 ⊆ ball 0 2 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have h1 : ‖((s.sign : ℝ) : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; cases s <;> simp [Side.sign]
    have h2 := norm_add_le (z - (s.sign : ℝ)) ((s.sign : ℝ) : ℂ)
    rw [sub_add_cancel, h1] at h2
    linarith
  have hsub : QuantumZipper.H ∩ ball ((s.sign : ℝ) : ℂ) 1 ⊆ halfDisk 2 := fun z hz => ⟨hz.1, hbs hz.2⟩
  have hlim : ∀ x : ℝ, (x : ℂ) ∈ ball ((s.sign : ℝ) : ℂ) 1 → Tendsto P (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (P x)) := fun x hx => by
    have h1 : 𝓝[QuantumZipper.H] (x : ℂ) = 𝓝[QuantumZipper.H ∩ ball 0 2] (x : ℂ) :=
      (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hbs hx)))).symm
    rw [h1]
    exact (hc _ (hcl x (hv x hx).2.le)).mono_left (nhdsWithin_mono _ subset_closure)
  obtain ⟨G, hG⟩ := InteractingSLE.Sec5.Aux61TwoS.exists_isPosReflect (Ξ := P) (v := s.sign) one_pos (hd.mono hsub)
    (fun z hz => hm (hsub hz)) (hi.mono hsub) fun x hx => by
      have h1 := (Complex.continuous_im.tendsto _).comp (hlim x hx)
      rwa [hr x (hv x hx).1 (hv x hx).2.le] at h1
  have hGP : ∀ x : ℝ, (x : ℂ) ∈ ball ((s.sign : ℝ) : ℂ) 1 → G x = P x := fun x hx => by
    have hne := InteractingSLE.FiniteEndpoint.neBot_nhdsWithin_H (Complex.ofReal_im x)
    exact tendsto_nhds_unique (hG.tendsto hx) (hlim x hx)
  have hder : ∀ x : ℝ, |x - s.sign| < 1 → HasDerivAt (fun y : ℝ => (P y).re) (deriv G x).re x := fun x hx => by
    have hb : ∀ y : ℝ, |y - s.sign| < 1 → (y : ℂ) ∈ ball ((s.sign : ℝ) : ℂ) 1 := fun y hy => by
      rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (hG.diff.differentiableAt (isOpen_ball.mem_nhds (hb x hx))).hasDerivAt.real_of_complex
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y : ℝ in 𝓝 x, |y - s.sign| < 1 :=
      (isOpen_lt (by fun_prop : Continuous fun y : ℝ => |y - s.sign|) continuous_const).mem_nhds hx
    filter_upwards [h2] with y hy
    rw [hGP y (hb y hy)]
  have hpos : ∀ x : ℝ, |x - s.sign| < 1 → 0 < deriv (fun y : ℝ => (P y).re) x := fun x hx => by
    rw [(hder x hx).deriv]
    exact (hG.deriv_pos (by rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])).2
  have hcr : ContinuousOn (fun y : ℝ => (P y).re) (Icc (-2) 2) := Complex.continuous_re.comp_continuousOn
    (hc.comp Complex.continuous_ofReal.continuousOn fun y hy => hcl y (abs_le.2 hy))
  intro x hx hx2
  have hP0 : (P 0).re = (fun y : ℝ => (P y).re) 0 := by simp
  rw [hP0]
  rw [abs_le] at hx2
  cases s with
  | right =>
    simp only [Side.sign, one_mul] at hpos ⊢
    have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hx
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 2) (hcr.mono (Icc_subset_Icc_left (by norm_num))) (fun y hy => ?_)
      ⟨le_rfl, zero_le_two⟩ ⟨hx0.le, hx2.2⟩ hx0
    rw [interior_Icc] at hy
    exact hpos y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  | left =>
    simp only [Side.sign, neg_mul, one_mul, neg_lt_neg_iff] at hpos ⊢
    have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hx
    refine strictMonoOn_of_deriv_pos (convex_Icc (-2 : ℝ) 0) (hcr.mono (Icc_subset_Icc_right (by norm_num))) (fun y hy => ?_)
      ⟨hx2.1, hx0.le⟩ ⟨by norm_num, le_rfl⟩ hx0
    rw [interior_Icc] at hy
    exact hpos y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)

end IGBlueprint.Lib.N62_8Fin
