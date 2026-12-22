import IGBlueprint.Lib.N6_5FinGerm

/-!
# Node 6.5: common small stubs give common ends
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)
open N6_3 (outside isClosed_outside outside_eq)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- The clock of the reversed curve. -/
theorem par_rev {c : Curve} (hc : c.Simple) : ∃ φ, Par c.rev (fun t => c.run (1 - t)) φ := by
  have hi : Function.Injective (N17_2Rev.revRaw c.rep) := fun a b h => by
    have h1 : c.rep (unitInterval.symm a) = c.rep (unitInterval.symm b) := h
    exact unitInterval.symm_involutive.injective (N7_1C.injective_rep hc h1)
  obtain ⟨φ, h⟩ := par_ofRaw hi
  rw [← N17_2Rev.rev_eq] at h
  refine ⟨φ, h.simple, h.mem, fun t ht => (h.run t ht).trans ?_, h.mono, h.surj⟩
  simp only [projIcc_of_mem _ ht]
  exact (N1_2.run_eq_rep c _).symm

theorem ball_zero_pole {z : Sph} {r : ℝ} (hr : r ≤ 1) (h0 : z ∈ sBall (pt 0) r)
    (h1 : z ∈ sBall pole r) : False := by
  have h2 := CurveBorel.sdist_triangle pole z (pt 0)
  have h3 : sdist pole z < r := h1
  have h4 : sdist z (pt 0) < r := by rw [CurveBorel.sdist_comm]; exact h0
  have h5 : sdist pole (pt 0) = Real.pi := by
    rw [N1_1.sdist_pole_pt]
    norm_num
    ring
  linarith [Real.pi_gt_three]

/-- The first exit from the ball at the start. -/
theorem stub_out {x : Curve} (hx : Good x) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    x.stub r = x.part 0 (x.firstTime (outside (pt 0) r)) ∧
      0 < x.firstTime (outside (pt 0) r) ∧ x.firstTime (outside (pt 0) r) < 1 := by
  have h0 : x.start = pt 0 := hx.2.1
  have hp := N6_3.firstTime_outside_pos x hr
  rw [h0] at hp
  refine ⟨by rw [N6_3.stub_eq, h0], hp, ?_⟩
  -- the pole is outside
  by_contra hn
  have h1 : x.firstTime (outside (pt 0) r) = 1 := le_antisymm (ft_mem _ x).2 (not_lt.1 hn)
  have hO : IsOpen (sBall pole r) := by
    have : sBall pole r = (outside pole r)ᶜ := (compl_compl _).symm
    rw [this]; exact (isClosed_outside _ _).isOpen_compl
  have hm : x.run 1 ∈ sBall pole r := by
    rw [show x.run 1 = pole from hx.2.2.1]
    show sdist pole pole < r
    rw [CurveBorel.sdist_self]; exact hr
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (hO.preimage (N17_2Window.continuous_run x)) 1 hm
  obtain ⟨t, ht, ht1⟩ := exists_between (show max 0 (1 - ε) < 1 from max_lt one_pos (by linarith))
  have h2 : t ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(max_lt_iff.1 ht).2]
  have h3 : x.run t ∉ outside (pt 0) r :=
    first_min ((le_max_left _ _).trans ht.le) (by rw [h1]; exact ht1)
  exact ball_zero_pole hr1 (not_not.1 h3) (hεs h2)

theorem stub_in {x : Curve} (hx : Good x) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ b, 0 < b ∧ b < 1 ∧ (x.rev.stub r).trace = x.run '' Icc b 1 ∧
      (x.rev.stub r).finish = x.run b ∧ ∀ t ∈ Ioc b 1, x.run t ∈ sBall pole r := by
  obtain ⟨φ, hφ⟩ := par_rev hx.1
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hs : x.rev.start = pole := by
    have := hφ.run 0 h0I
    rw [hφ.zero, sub_zero] at this
    exact this.trans hx.2.2.1
  have hfin : x.rev.run 1 = pt 0 := by
    have := hφ.run 1 ⟨zero_le_one, le_rfl⟩
    rw [hφ.one, sub_self] at this
    exact this.trans hx.2.1
  set T := x.rev.firstTime (outside pole r) with hT
  have hTI : T ∈ I := ft_mem _ _
  have hT0 : 0 < T := by
    have := N6_3.firstTime_outside_pos x.rev hr
    rwa [hs] at this
  have hstub : x.rev.stub r = x.rev.part 0 T := by rw [N6_3.stub_eq, hs]
  obtain ⟨q, hq, hqT⟩ := hφ.surj T hTI
  have hq0 : 0 < q := by
    refine lt_of_le_of_ne hq.1 fun h => hT0.ne ?_
    rw [← hqT, ← h, hφ.zero]
  have hball : ∀ t ∈ Ioc (1 - q) 1, x.run t ∈ sBall pole r := by
    intro t ht
    have h1 : 1 - t ∈ I := ⟨by linarith [ht.2], by linarith [ht.1, hq.2]⟩
    have h2 : φ (1 - t) < T := by
      rw [← hqT]; exact hφ.mono h1 hq (by linarith [ht.1])
    have h3 := first_min (hφ.mem _ h1).1 h2
    have h4 := hφ.run _ h1
    simp only [sub_sub_cancel] at h4
    rw [h4] at h3
    exact not_not.1 h3
  have hq1 : q < 1 := by
    refine lt_of_le_of_ne hq.2 fun h => ?_
    -- the start is in the closure of the ball at the pole
    subst h
    have hO : IsOpen (sBall (pt 0) r) := by
      have : sBall (pt 0) r = (outside (pt 0) r)ᶜ := (compl_compl _).symm
      rw [this]; exact (isClosed_outside _ _).isOpen_compl
    have hm : x.run 0 ∈ sBall (pt 0) r := by
      rw [show x.run 0 = pt 0 from hx.2.1]
      show sdist (pt 0) (pt 0) < r
      rw [CurveBorel.sdist_self]; exact hr
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (hO.preimage (N17_2Window.continuous_run x)) 0 hm
    obtain ⟨t, ht, ht1⟩ := exists_between (show 0 < min 1 ε from lt_min one_pos hε)
    have h2 : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(lt_min_iff.1 ht1).2]
    exact ball_zero_pole hr1 (hεs h2)
      (hball t ⟨by linarith, (ht1.trans_le (min_le_left _ _)).le⟩)
  refine ⟨1 - q, by linarith, by linarith, ?_, ?_, hball⟩
  · rw [hstub, N15_1.trace_part _ le_rfl hT0.le hTI.2]
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hφ.surj v ⟨hv.1, hv.2.trans hTI.2⟩
      rw [hφ.run u hu]
      refine mem_image_of_mem _ ⟨?_, by linarith [hu.1]⟩
      have h1 := hv.2
      rw [← hqT, hφ.mono.le_iff_le hu hq] at h1
      linarith
    · rintro ⟨t, ht, rfl⟩
      have h1 : 1 - t ∈ I := ⟨by linarith [ht.2], by linarith [ht.1, hq.2]⟩
      refine ⟨φ (1 - t), ⟨(hφ.mem _ h1).1, ?_⟩, ?_⟩
      · rw [← hqT]; exact hφ.mono.monotoneOn h1 hq (by linarith [ht.1])
      · have h4 := hφ.run _ h1
        simpa only [sub_sub_cancel] using h4
  · rw [hstub, N1_1J.part_finish, ← hqT, hφ.run q hq]

/-- **Common small stubs give common ends.** -/
theorem stubs_parts {x₁ x₂ : Curve} (h1 : Good x₁) (h2 : Good x₂) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (h : stubs r (x₁, x₁.rev) = stubs r (x₂, x₂.rev)) :
    ∃ a b u v, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < u ∧ u < v ∧ v < 1 ∧ x₁.part 0 a = x₂.part 0 u ∧
      x₁.part b 1 = x₂.part v 1 := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
  have e1' : x₁.stub r = x₂.stub r := e1
  have e2' : x₁.rev.stub r = x₂.rev.stub r := e2
  obtain ⟨a1, a2, a3⟩ := stub_out h1 hr hr1
  obtain ⟨u1, u2, u3⟩ := stub_out h2 hr hr1
  obtain ⟨b, b0, b1, b2, b3, b4⟩ := stub_in h1 hr hr1
  obtain ⟨v, v0, v1, v2, v3, v4⟩ := stub_in h2 hr hr1
  set a := x₁.firstTime (outside (pt 0) r)
  set u := x₂.firstTime (outside (pt 0) r)
  have key : ∀ {x : Curve} {p q : ℝ} (_ : 0 < q) (_ : p ≤ 1)
      (_ : p = x.firstTime (outside (pt 0) r)) (_ : ∀ t ∈ Ioc q 1, x.run t ∈ sBall pole r), p ≤ q := by
    intro x p q hq hp1 hp hb
    by_contra hn
    obtain ⟨t, ht, htp⟩ := exists_between (not_le.1 hn)
    have h3 : x.run t ∉ outside (pt 0) r := first_min (hq.trans ht).le (hp ▸ htp)
    exact ball_zero_pole hr1 (not_not.1 h3) (hb t ⟨ht, (htp.trans_le hp1).le⟩)
  have hab : a ≤ b := key b0 a3.le rfl b4
  have huv : u ≤ v := key v0 u3.le rfl v4
  have htail : x₁.part b 1 = x₂.part v 1 := by
    refine part_ext h1.1 h2.1 b0.le b1 le_rfl v0.le v1 le_rfl ?_ ?_
      (h1.2.2.1.trans h2.2.2.1.symm)
    · rw [← b2, ← v2, e2']
    · rw [← b3, ← v3, e2']
  obtain ⟨θ, hθ⟩ := share h1.1 h2.1 b0.le b1 le_rfl v0.le v1 le_rfl htail
  obtain ⟨m, hm, hm1⟩ := exists_between b1
  have im : m ∈ Icc b 1 := ⟨hm.le, hm1.le⟩
  have i1 : (1 : ℝ) ∈ Icc b 1 := ⟨b1.le, le_rfl⟩
  have ib : b ∈ Icc b 1 := ⟨le_rfl, b1.le⟩
  refine ⟨a, m, u, θ m, a2, hab.trans_lt hm, hm1, u2, huv.trans_lt ?_, ?_, ?_, ?_⟩
  · have := hθ.mono ib im hm
    rwa [hθ.left] at this
  · have := hθ.mono im i1 hm1
    rwa [hθ.right] at this
  · rw [← a1, ← u1, e1']
  · rw [hθ.part h1.1 h2.1 b0.le le_rfl v0.le le_rfl im i1 hm1, hθ.right]

end IGBlueprint.Lib.N6_5Fin
