import IGBlueprint.Lib.N62_8FinDetSml
import IGBlueprint.Lib.N62_8FinDetFol

/-!
# Node 62.8: `CutStep`

`landing_of`: the start of a cap which sees the wall and the stage only near the contact is a landing of the stage.
`cutStep`: the cap in the coordinate of the receiver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin

variable {k θ q t x₀ s' t' s₀ r₁ r' : ℝ} {U : Window} {S : Set Sample} {h : Fld U} {w : Word} {X : Stage} {g : HField}
  {d : Receiver} {A C : Passage} {L : ℂ → ℂ → ℝ} {ρ σ : ℝ → ℝ}

/-- A visit of the passage, read in the half disc, is a visit of the stage. -/
theorem same_visit (hG : StageGood k S w X g) (hP : Picture k θ h w X g d q A C t x₀ s' t') (hS : Seat d A U x₀ s' r₁ L ρ)
    (hs₀ : 0 ≤ s₀) (hσ : Carried d X.path C s₀ t σ) {r : ℝ} (hr : r ∈ Icc s₀ t) {z : ℂ} (hz : z ∈ base r₁) :
    C.pos (σ r) = seat d x₀ z ↔ stand X r = (x₀ : ℂ) + z := by
  have h1 : X.path.run r = pt (stand X r) := stand_pt hG ⟨hs₀.trans hr.1, hr.2.trans_lt hP.time.2⟩
  obtain ⟨h2, -, h3⟩ := hσ.mem r hr
  rw [h1] at h2 h3
  have h4 : localCoord d.F (stand X r) = C.pos (σ r) := congrArg value h3
  rw [← h4]
  exact (coord_inj hP.maps hP.inj).eq_iff h2 (hS.rim z hz)

/-- **The start of the cap is a landing.** -/
theorem landing_of (hG : StageGood k S w X g) (hP : Picture k θ h w X g d q A C t x₀ s' t') (hS : Seat d A U x₀ s' r₁ L ρ)
    (hmk : ∀ y ∈ w.marks, r₁ ≤ |y - x₀|) (hs₀ : 0 ≤ s₀) (hσ : Carried d X.path C s₀ t σ) {R : RecordCap} (hl : Lands R A C)
    {p : ℝ} (hp : |p| < r₁) (ho : R.old = ρ p) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioc s₀ t) (hi : R.incoming = σ t₁)
    (hx : stand X t₁ = (x₀ : ℂ) + (p : ℂ)) :
    ∃ τ : ℝ≥0, StrongMarkov.cl X τ = t₁ ∧ X.landingEnd w d.s q τ := by
  obtain ⟨v, hv, N, hN, hl⟩ := hl
  have h01 : Icc s₀ t ⊆ Ico (0 : ℝ) 1 := fun r hr => ⟨hs₀.trans hr.1, hr.2.trans_lt hP.time.2⟩
  have ht₁I : t₁ ∈ Icc s₀ t := ⟨ht₁.1.le, ht₁.2⟩
  have hpI : p ∈ Ioo (-r₁) r₁ := abs_lt.1 hp
  -- near `t₁` the stage is off the line
  have hnear : ∀ᶠ r in 𝓝[Icc s₀ t] t₁, r < t₁ → 0 < (stand X r).im := by
    have c1 : Tendsto σ (𝓝[Icc s₀ t] t₁) (𝓝 R.incoming) := by rw [hi]; exact hσ.cont t₁ ht₁I
    have c2 : Tendsto (fun r => (stand X r).re - x₀) (𝓝[Icc s₀ t] t₁) (𝓝 p) := by
      have h1 : ContinuousWithinAt (fun r => (stand X r).re - x₀) (Icc s₀ t) t₁ :=
        (Complex.continuous_re.continuousAt.comp_continuousWithinAt
          (((stand_cont hG).mono h01) t₁ ht₁I)).sub continuousWithinAt_const
      have h2 : (stand X t₁).re - x₀ = p := by rw [hx]; simp
      rw [ContinuousWithinAt, h2] at h1; exact h1
    have c3 : ∀ᶠ y in 𝓝 p, y ∈ Ioo (-r₁) r₁ ∧ ρ y ∈ N := by
      have h1 := hS.chart.time.continuousAt (Ioo_mem_nhds hpI.1 hpI.2)
      rw [ContinuousAt, ← ho] at h1
      filter_upwards [Ioo_mem_nhds hpI.1 hpI.2, h1.eventually hN] with y a b using ⟨a, b⟩
    filter_upwards [c1.eventually (Ioi_mem_nhds hv), c2.eventually c3, self_mem_nhdsWithin] with r a1 a2 a3 a4
    refine lt_of_le_of_ne (stand_up hG (h01 a3)) fun h0 => ?_
    have h5 : stand X r = (x₀ : ℂ) + (((stand X r).re - x₀ : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
    have h6 := (same_visit hG hP hS hs₀ hσ a3 (z := (((stand X r).re - x₀ : ℝ) : ℂ)) (real_mem_base a2.1)).2 h5
    rw [(hS.chart.mem _ a2.1).2] at h6
    exact hl (σ r) ⟨a1, by rw [hi]; exact hσ.mono a3 ht₁I a4⟩ _ a2.2 h6
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Ico s₀ t₁, ∀ r ∈ Ioo u t₁, 0 < (stand X r).im := by
    obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 hnear
    refine ⟨max s₀ (t₁ - δ), ⟨le_max_left _ _, max_lt ht₁.1 (by linarith)⟩, fun r hr => ?_⟩
    have h2 := (le_max_left _ _).trans_lt hr.1
    have h3 := (le_max_right _ _).trans_lt hr.1
    refine h1 ⟨?_, h2.le, hr.2.le.trans ht₁.2⟩ hr.2
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2]
  have hb := hS.real p hpI
  have hrun : X.path.run t₁ = realPt (x₀ + p) := by
    rw [stand_pt hG (h01 ht₁I), hx, ← Complex.ofReal_add]; rfl
  exact N4_6ClockAlive.landingEnd_of_clock hG.gen hG.contW hG.zero hG.life hG.simple (hs₀.trans hu.1) hu.2
    (ht₁.2.trans_lt hP.time.2) hrun (hP.read.2.2.1 hb)
    (fun hm => absurd (hmk _ hm) (not_le.2 (by rwa [add_sub_cancel_left]))) (hP.read.2.2.2 _ hb) fun r hr => by
      rw [stand_pt hG (h01 ⟨hu.1.trans hr.1.le, hr.2.le.trans ht₁.2⟩)]
      exact ⟨_, hu' r hr, rfl⟩

/-- **Piece 1.** -/
theorem cutStep : CutStep k := by
  intro U O S θ q t x₀ s' t' h w X g d A C hG hP hxm hO hAO hD hV
  obtain ⟨D, -, f, hf, -, -⟩ := hD
  obtain ⟨R₀, hR₀, hmk⟩ := marks_off hxm
  obtain ⟨r₁, hr₁, L, ρ, hS⟩ := exists_seat hP hR₀
  obtain ⟨s₀, hs₀, σ, hσt, hσ⟩ := hP.incoming
  have hs₀I : s₀ ∈ Icc s₀ t := ⟨le_rfl, hs₀.2.le⟩
  have htI : t ∈ Icc s₀ t := ⟨hs₀.2.le, le_rfl⟩
  have hσ0 : σ s₀ < t' := by rw [← hσt]; exact hσ.mono hs₀I htI hs₀.2
  obtain ⟨r', hr'⟩ := exists_small (σ := σ) hG hP hS hs₀ hσ0
  have h01 : Icc s₀ t ⊆ Ico (0 : ℝ) 1 := fun r hr => ⟨hs₀.1.trans hr.1, hr.2.trans_lt hP.time.2⟩
  -- the window
  have hWo : IsOpen (points O ∩ seat d x₀ '' halfDisk r') := O.isOpen.inter (seat_open hS hr'.lt.le)
  let V : Window := ⟨points O ∩ seat d x₀ '' halfDisk r', hWo⟩
  have hVO : V ≤ O := fun z hz => hz.1
  have hclr : A.clearSide s' d.s.opp V := by
    refine ⟨f, hf, ?_⟩
    filter_upwards [clear_disc hS hf hr'.pos hr'.lt.le, O.isOpen.mem_nhds hAO] with z h1 h2 h3
    exact ⟨h2, h1 h3⟩
  obtain ⟨R, i1, i2, i3, i4⟩ := hV V hVO hclr _ (wall_nhds hS)
  have hi := i1
  obtain ⟨j1, -, j3, ⟨c1, c2, -, -⟩, jA, jC, ⟨x, y, ⟨-, f1, f2, f3, -, f4, f5, -⟩, -⟩, ⟨u, hu, v, hv, -, hvi, hdis, -, harc⟩,
    -, -⟩ := hi
  rw [j1] at f1 f2 f3
  obtain ⟨P, hB⟩ := exists_back hS hr'.lt f1 f3 (j3.trans fun z hz => hz.2)
  have hopp : d.s.opp.opp = d.s := by cases d.s <;> rfl
  have hPb : ∀ z ∈ closure (halfDisk 2), P z ∈ base r₁ := fun z hz => lid_base hr'.lt (hB.mem z hz)
  have hPi : InjOn P (closure (halfDisk 2)) := fun z hz z' hz' he => f2 hz hz' (by rw [← hB.eq z hz, ← hB.eq z' hz', he])
  have h0m : (0 : ℂ) ∈ closure (halfDisk 2) := N36_1Fin.zero_mem_cap
  have hrm : ∀ x : ℝ, |x| ≤ 2 → (x : ℂ) ∈ closure (halfDisk 2) := fun x hx => N36_1Fin.real_mem_cap (abs_le.1 hx)
  -- the wall
  have hwall : ∀ x ∈ d.s.ray, |x| ≤ 2 → (P (x : ℝ)).im = 0 := fun x hx hx2 => by
    obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := i3 ⟨_, ⟨x, ⟨by rw [hopp]; exact hx, abs_le.1 hx2⟩, rfl⟩, rfl⟩
    rw [← hB.eq _ (hrm x hx2), ← (hS.chart.mem p hp).2] at he
    rw [← hS.chart.inj (real_mem_base hp) (hPb _ (hrm x hx2)) he, Complex.ofReal_im]
  have h0im : (P 0).im = 0 := by
    have h1 : Tendsto (fun x : ℝ => (P (x : ℝ)).im) (𝓝[d.s.ray ∩ Icc (-2) 2] 0) (𝓝 (P 0).im) := by
      have h2 : ContinuousOn (fun x : ℝ => (P (x : ℝ)).im) (Icc (-2) 2) := Complex.continuous_im.comp_continuousOn
        (hB.cont.comp Complex.continuous_ofReal.continuousOn fun x hx => hrm x (abs_le.2 hx))
      have h3 := h2 0 ⟨by norm_num, by norm_num⟩
      rw [ContinuousWithinAt, Complex.ofReal_zero] at h3
      exact h3.mono_left (nhdsWithin_mono _ inter_subset_right)
    have h4 : (𝓝[d.s.ray ∩ Icc (-2) 2] (0 : ℝ)).NeBot := by
      rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)))]
      cases d.s
      · rw [show Side.left.ray = Iio (0 : ℝ) by ext x; simp [Side.ray, Side.sign]]; infer_instance
      · rw [show Side.right.ray = Ioi (0 : ℝ) by ext x; simp [Side.ray, Side.sign]]; infer_instance
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx using (hwall x hx.1 (abs_le.2 hx.2)).symm
  set p := (P 0).re with hp
  have hP0 : P 0 = (p : ℂ) := Complex.ext (by simp [hp]) (by simp [h0im])
  have hpr : |p| ≤ r' := by
    have := (hB.mem 0 h0m).2
    rwa [hP0, Complex.norm_real, Real.norm_eq_abs] at this
  have hold : R.old = ρ p := hr'.old p hpr _ (jA ⟨le_rfl, c1⟩) c1 (by rw [← f4, ← hP0, hB.eq 0 h0m])
  -- the time of the start
  have hiI : R.incoming ∈ C.I := jC ⟨le_rfl, (c2.1.trans c2.2.le)⟩
  have hiv : ∀ {u : ℝ}, u ∈ C.I → u ≤ t' → ∀ z ∈ closure (halfDisk 2), C.pos u = R.chart.f z →
      ∃ r ∈ Ioc s₀ t, σ r = u ∧ stand X r = (x₀ : ℂ) + P z := fun {u} hu hut z hz he => by
    rw [← hB.eq z hz] at he
    have h1 := hr'.late _ (hB.mem z hz) u hu he
    obtain ⟨r, hr, h2⟩ := intermediate_value_Icc hs₀.2.le hσ.cont ⟨h1.le, by rw [hσt]; exact hut⟩
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h3 => ?_, hr.2⟩, h2, ?_⟩
    · rw [h3, h2] at h1; exact lt_irrefl _ h1
    · exact (same_visit hG hP hS hs₀.1 hσ hr (hPb z hz)).1 (by rw [h2, he])
  obtain ⟨t₁, ht₁, hσ₁, hst₁⟩ := hiv hiI c2.1 0 h0m f5.symm
  have ht₁I : t₁ ∈ Icc s₀ t := ⟨ht₁.1.le, ht₁.2⟩
  obtain ⟨τ, hτ, hland⟩ := landing_of hG hP hS (fun y hy => hr₁.2.trans (hmk y hy)) hs₀.1 hσ i2 (hpr.trans_lt hr'.lt) hold ht₁
    hσ₁.symm (by rw [hst₁, hP0])
  have hLa := N4_6PrefixGeom.clock_raw_pos_alive hG.gen hG.contW hG.zero hG.life
  have htip : ∀ u : ℝ≥0, stand X (StrongMarkov.cl X u) = X.η u := fun u => by
    unfold stand; rw [N4_6ClockAlive.run_cl_eq hG.gen hLa]; rfl
  have hfoot : (x₀ : ℂ) + P 0 = X.η τ := by rw [← hst₁, ← hτ, htip]
  have hre : ∀ z ∈ closure (halfDisk 2), ((x₀ : ℂ) + P z).im = 0 →
      ∃ x ∈ Ioo (-r₁) r₁, P z = (x : ℂ) ∧ ((x₀ : ℂ) + P z).re = x₀ + x := fun z hz h0 => by
    have h1 : (P z).im = 0 := by simpa using h0
    have h2 : P z = ((P z).re : ℂ) := Complex.ext (by simp) (by simp [h1])
    refine ⟨(P z).re, abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hPb z hz).2), h2, by simp⟩
  have hTc : ContinuousOn (fun z => (x₀ : ℂ) + P z) (closure (halfDisk 2)) := continuousOn_const.add hB.cont
  have hTi : InjOn (fun z => (x₀ : ℂ) + P z) (closure (halfDisk 2)) := fun z hz z' hz' he => hPi hz hz' (add_left_cancel he)
  have hTd : DifferentiableOn ℂ (fun z => (x₀ : ℂ) + P z) (halfDisk 2) := (differentiableOn_const _).add hB.diff
  have hTu : MapsTo (fun z => (x₀ : ℂ) + P z) (halfDisk 2) (points d.cap) := fun z hz =>
    hS.cap ⟨(hB.up hz).1, ball_subset_ball hr'.lt.le (hB.up hz).2⟩
  have hTw : ∀ x ∈ d.s.ray, |x| ≤ 2 → ((x₀ : ℂ) + P (x : ℝ)).im = 0 := fun x hx hx2 => by
    simpa using hwall x hx hx2
  have hgr := grows (s := d.s) hTc hTd (fun z hz => by have := hTu hz; rw [cap_points] at this; exact this.1)
    (hTi.mono subset_closure) hTw
  refine ⟨V, hVO, R, fun z => (x₀ : ℂ) + P z, τ, i1, i4, ⟨hland, hfoot, hTc, hTi, hTd, hTu, fun z hz => hS.rim _ (hPb z hz),
    hB.eq, fun z hz h0 => ?_, fun x hx hx2 => ⟨hTw x hx hx2, ?_⟩, fun x hx hx2 => ?_, fun z hz u hu he => ?_⟩⟩
  · obtain ⟨x, hx, -, h1⟩ := hre z hz h0
    simp only [h1]
    refine ⟨fun hm => ?_, hP.read.2.2.1 (hS.real x hx)⟩
    have := hr₁.2.trans (hmk _ hm)
    rw [add_sub_cancel_left] at this
    exact absurd (abs_lt.2 hx) (not_lt.2 this)
  · rw [← hfoot]; exact hgr x hx hx2
  · obtain ⟨m, hm, he⟩ := harc ⟨_, ⟨x, ⟨hx, abs_le.1 hx2⟩, rfl⟩, rfl⟩
    have hmI : m ∈ C.I := hP.pathC.ord.out hv hiI ⟨hm.1, hm.2.le⟩
    obtain ⟨r, hr, h1, h2⟩ := hiv hmI (hm.2.le.trans c2.1) _ (hrm x hx2) he
    have hrt : r < t₁ := by
      by_contra hn
      have h3 := hσ.mono.monotoneOn ht₁I ⟨hr.1.le, hr.2⟩ (not_lt.1 hn)
      rw [h1, hσ₁] at h3
      exact absurd hm.2 (not_lt.2 h3)
    obtain ⟨e, -, he1, he2⟩ := N4_6LandingDensity.exists_alive_time_of_run hG.gen hG.contW hG.zero hG.life
      (h01 ⟨hr.1.le, hr.2⟩)
    refine ⟨e, ?_, ?_⟩
    · by_contra hn
      have h3 := StrongMarkov.cl_mono X (not_le.1 hn).le
      rw [hτ, he1] at h3
      exact absurd hrt (not_lt.2 h3)
    · rw [← htip, he1, h2]
  · rw [← htip] at he
    have hr1 : StrongMarkov.cl X u ≤ t₁ := by rw [← hτ]; exact StrongMarkov.cl_mono X hu
    have hr0 : 0 ≤ StrongMarkov.cl X u := (StrongMarkov.cl_mem X u).1
    have hzc := subset_closure hz
    rcases le_total (StrongMarkov.cl X u) s₀ with h1 | h1
    · exact hr'.off _ ⟨hr0, h1⟩ _ (hB.mem z hzc) he.symm
    · have hI : StrongMarkov.cl X u ∈ Icc s₀ t := ⟨h1, hr1.trans ht₁.2⟩
      have h2 := (same_visit hG hP hS hs₀.1 hσ hI (hPb z hzc)).2 he.symm
      rw [hB.eq z hzc] at h2
      refine Set.disjoint_left.1 hdis ⟨z, hz, rfl⟩ (Or.inr ⟨_, ⟨(hσ.mem _ hI).2.1, ?_⟩, h2⟩)
      show σ (StrongMarkov.cl X u) ≤ R.incoming
      rw [← hσ₁]; exact hσ.mono.monotoneOn hI ht₁I hr1

end IGBlueprint.Lib.N62_8Fin
