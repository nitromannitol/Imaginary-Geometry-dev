import IGBlueprint.Lib.S2_N11_4ProtectedPieces
import IGBlueprint.Lib.S2_N11_4GateGeom
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N9_4FinCnjA
import IGBlueprint.Lib.N37_4FinBnkB
import IGBlueprint.Lib.S2_N11_4Check

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-!
# `MidPiece`: the geometry of the domain after the departure
-/

namespace IGBlueprint.Lib.N11_4ProtectedStroke

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture IGBlueprint.Lib.N16_1Fin
open InteractingSLE InteractingSLE.MartChar.RealFlow

/-! ### A curve is its first part and what follows it -/

theorem trace_through_after (d : Curve) (Z : Set Sph) :
    d.trace ⊆ (d.through Z).trace ∪ (d.after (d.through Z)).trace := by
  have hT0 := N2_9.firstTime_nonneg d Z
  have hT1 := N2_9.firstTime_le_one d Z
  obtain ⟨t, ht, h1, h2⟩ := Classical.epsilon_spec (show ∃ a, ∃ t ∈ unitInterval,
    d.part 0 t = d.through Z ∧ d.part t 1 = a from ⟨d.part (d.firstTime Z) 1, _, ⟨hT0, hT1⟩, rfl, rfl⟩)
  have e2 : d.part t 1 = d.after (d.through Z) := h2
  rintro _ ⟨s, hs, rfl⟩
  rw [← e2, ← h1, N15_1.trace_part d le_rfl ht.1 ht.2, N15_1.trace_part d ht.1 ht.2 le_rfl]
  rcases le_total s t with h | h
  · exact Or.inl ⟨s, ⟨hs.1, h⟩, rfl⟩
  · exact Or.inr ⟨s, ⟨h, hs.2⟩, rfl⟩

/-! ### The size of the departure -/

theorem pt_of_low {q : Sph} {h : ℝ} (hq : low h q) : ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ Real.exp h := by
  rcases hq with rfl | ⟨hp, hl⟩
  · exact ⟨0, rfl, by rw [norm_zero]; exact (Real.exp_pos _).le⟩
  induction q using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z =>
    refine ⟨z, rfl, ?_⟩
    rcases eq_or_ne z 0 with rfl | hz
    · rw [norm_zero]
      exact (Real.exp_pos _).le
    have hl' : Real.log ‖z‖ < h := hl
    calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log (norm_pos_iff.2 hz)).symm
      _ ≤ Real.exp h := (Real.exp_lt_exp.2 hl').le

theorem pt_of_band {q : Sph} {H : ℝ} (hq : q ∈ band 0 H) (h0 : q ≠ pt 0) :
    ∃ z : ℂ, q = pt z ∧ z ≠ 0 ∧ Real.exp (-H) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp H := by
  obtain ⟨h1, h2⟩ := hq
  have hp : q ≠ pole := fun h => h1 (Or.inl h)
  induction q using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z =>
    have hz : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
    have hu : Real.log ‖z‖ ≤ H := by
      have : ¬ (0 + H < level (pt z)) := fun h => h1 (Or.inr ⟨h0, h⟩)
      rw [zero_add] at this
      exact not_lt.1 this
    have hl : -H ≤ Real.log ‖z‖ := by
      have : ¬ (level (pt z) < 0 - H) := fun h => h2 (Or.inr ⟨hp, h⟩)
      rw [zero_sub] at this
      exact not_lt.1 this
    have e := Real.exp_log (norm_pos_iff.2 hz)
    refine ⟨z, rfl, hz, ?_, ?_⟩
    · rw [← e]
      exact Real.exp_le_exp.2 hl
    · rw [← e]
      exact Real.exp_le_exp.2 hu

/-- A front crossing of a box with a broad tube stays in a disc which depends on the box only. -/
theorem front_bound {F : BoxData} {N : ℕ} {H L : ℝ} (hv : N11_4R.boxValid F N H)
    (hb : ∀ i, i < F.outer.n → F.outer.patch i ∩ closure half ⊆ End.bottom.near (-(4 * L)))
    {u : Curve} (hu : F.front u) (hc : u.trace ⊆ closure half) :
    ∀ q ∈ u.trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ max (Real.exp (4 * L)) (Real.exp H) := by
  obtain ⟨hU, -, hK, hfol, -⟩ := hu
  have e : F.box.toW u = u := hU.symm
  have ecr : F.box.crossing u = (u.rev.through F.box.v).rev := by
    simp only [EndBox.crossing, e]
  have eV : (F.box.toV u).rev = u.rev.after (u.rev.through F.box.v) := by
    simp only [EndBox.toV, e, ecr, N14_1.rev_rev_curve]
  intro q hq
  have hq' : q ∈ u.rev.trace := by rwa [N14_1.trace_rev_eq]
  rcases trace_through_after u.rev F.box.v hq' with h | h
  · obtain ⟨-, harea, -, -, -, -, -, hcr, -⟩ := hv
    have hq2 : q ∈ (F.box.crossing u).trace := by
      rw [ecr, N14_1.trace_rev_eq]
      exact h
    have hqa : q ∈ F.box.area :=
      image_mono (fun z hz => hz.1.1) ((hcr _ hK).2.2.2 hq2)
    have h0 : q ≠ pt 0 := fun h => (harea hqa).2 (Or.inl h)
    obtain ⟨z, hz, -, -, hn⟩ := pt_of_band (harea hqa) h0
    exact ⟨z, hz, hn.trans (le_max_right _ _)⟩
  · rw [eV] at hfol
    obtain ⟨i, hi, hqi⟩ := N11_4.follows_trace hfol h
    have h1 : low (-(-(4 * L))) (End.bottom.turn q) := hb i hi ⟨hqi, hc hq⟩
    rw [neg_neg] at h1
    obtain ⟨z, hz, hn⟩ := pt_of_low h1
    exact ⟨z, hz, hn.trans (le_max_left _ _)⟩

/-! ### The word -/

theorem mark_top {p : Profile} (hp : p.valid) {k E : ℝ} (hE : p.clearEnds E) (s : Side) (m : ℝ × ℝ)
    (hm : m ∈ (p.protectedWord k).atSide s) : |m.1| < Real.exp E := by
  have e : (p.protectedWord k).atSide s = p.wallWeights k abs s := by
    cases s <;> rfl
  rw [e] at hm
  unfold Profile.wallWeights at hm
  split_ifs at hm with h
  · unfold Wall.marks at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · rw [abs_zero]
      exact Real.exp_pos _
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    have hx' : x ∈ (p.wall s).steps.map fun x => (x.1, (fun y => avoid k + |y|) ((p.wall s).val x.1) -
        (fun y => avoid k + |y|) ((p.wall s).prior x.1)) := hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hy
    have pos : 0 < y.1 := by
      have := (hp.1 s).2 i
      rw [← hi]
      exact this
    have far : |Real.log y.1| < E := by
      have := hE.2 s i
      rw [← hi]
      exact this
    have hs : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
    show |s.sign * y.1| < Real.exp E
    rw [abs_mul, hs, one_mul, abs_of_pos pos]
    calc y.1 = Real.exp (Real.log y.1) := (Real.exp_log pos).symm
      _ < Real.exp E := Real.exp_lt_exp.2 (abs_lt.1 far).2
  · rcases List.mem_singleton.1 hm with rfl
    rw [abs_zero]
    exact Real.exp_pos _

theorem mem_marks {w : Word} {m : ℝ} (hm : m ∈ w.marks) : m = 0 ∨ ∃ s, ∃ a ∈ w.atSide s, a.1 = m := by
  rcases hm with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨.left, _, List.get_mem _ i, rfl⟩
  · exact Or.inr ⟨.right, _, List.get_mem _ j, rfl⟩

theorem cum_total {w : Word} {s : Side} {r : ℝ} (hw : ∀ m ∈ w.atSide s, |m.1| ≤ r) :
    w.cum s r = w.total s := by
  unfold Word.total Word.cum
  exact Finset.sum_congr rfl fun i _ => if_pos (hw _ (List.get_mem _ i))

theorem cum_none {w : Word} {s : Side} {r : ℝ} (hw : ∀ m ∈ w.atSide s, r < |m.1|) : w.cum s r = 0 := by
  unfold Word.cum
  exact Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hw _ (List.get_mem _ i)))

/-! ### The windows -/

theorem window_bottom {v a r : ℝ} (ha : 0 < a) (h : dilation a (realPt v) ∈ End.bottom.near (-r)) :
    a * |v| ≤ Real.exp r := by
  have h1 : low (-(-r)) (dilation a (realPt v)) := h
  rw [neg_neg] at h1
  obtain ⟨z, hz, hn⟩ := pt_of_low h1
  have e : dilation a (realPt v) = pt ((a : ℂ) * v) := rfl
  rw [e] at hz
  rw [← pt_injective hz, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le,
    Real.norm_eq_abs] at hn
  exact hn

theorem window_top {v : ℂ} {a r : ℝ} (ha : 0 < a) (h : dilation a (pt v) ∈ End.top.near (-r)) :
    Real.exp (-r) < a * ‖v‖ := by
  have h1 : low (-(-r)) (exchange (dilation a (pt v))) := h
  rw [neg_neg] at h1
  have e : dilation a (pt v) = pt ((a : ℂ) * v) := rfl
  rw [e] at h1
  rcases eq_or_ne ((a : ℂ) * v) 0 with h0 | h0
  · rw [h0, N17_2Ends.exchange_pt_zero] at h1
    rcases h1 with h1 | ⟨h1, -⟩
    · exact absurd h1 (by simp [pole, pt])
    · exact absurd rfl h1
  have ex : exchange (pt ((a : ℂ) * v)) = pt (-((a : ℂ) * v)⁻¹) := by
    show dilation (-1) (invert (pt ((a : ℂ) * v))) = _
    have : invert (pt ((a : ℂ) * v)) = pt ((a : ℂ) * v)⁻¹ := if_neg h0
    rw [this]
    show pt (((-1 : ℝ) : ℂ) * ((a : ℂ) * v)⁻¹) = _
    push_cast
    rw [neg_one_mul]
  rw [ex] at h1
  have hn : ‖((a : ℂ) * v)‖ = a * ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hpos : 0 < a * ‖v‖ := hn ▸ norm_pos_iff.2 h0
  rcases h1 with h1 | ⟨-, h1⟩
  · exact absurd (pt_injective h1) (neg_ne_zero.2 (inv_ne_zero h0))
  have h2 : Real.log ‖-((a : ℂ) * v)⁻¹‖ < r := h1
  rw [norm_neg, norm_inv, hn, Real.log_inv] at h2
  calc Real.exp (-r) < Real.exp (Real.log (a * ‖v‖)) := Real.exp_lt_exp.2 (by linarith)
    _ = a * ‖v‖ := Real.exp_log hpos

/-! ### The domain -/

theorem isPreconnected_far (R : ℝ) (hR : 0 ≤ R) : IsPreconnected {z : ℂ | 0 < z.im ∧ R < ‖z‖} := by
  have e : {z : ℂ | 0 < z.im ∧ R < ‖z‖} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioi R ×ˢ Ioo 0 π) := by
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
      have a0 : 0 < Complex.arg z := by
        rcases (Complex.arg_nonneg_iff.2 hz.le).lt_or_eq with h | h
        · exact h
        · have := (Complex.arg_eq_zero_iff.1 h.symm).2
          exact absurd this hz.ne'
      have a1 : Complex.arg z < π := Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')
      exact ⟨(‖z‖, Complex.arg z), ⟨hn, a0, a1⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
      have r0 : 0 < r := hR.trans_lt hr
      refine ⟨?_, ?_⟩
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos r0 (Real.sin_pos_of_mem_Ioo ht)
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg r0.le]
        exact hr
  rw [e]
  refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- A chart of a component of the complement of a bounded path, which goes to the point at infinity
there, has the points beyond the path in its image. -/
theorem far_mem {X U : Set Sph} {ψ : SphereMap} (hU : IsComp X U) (hψ : ContinuousOn ψ (closure half))
    (him : ψ '' half = U) (hpole : ψ pole = pole) {R : ℝ} (hR : 0 ≤ R)
    (hX : ∀ z : ℂ, 0 < z.im → R < ‖z‖ → pt z ∈ X) (hUh : U ⊆ half) :
    ∀ z : ℂ, 0 < z.im → R < ‖z‖ → pt z ∈ U := by
  have hp : (pole : Sph) ∈ closure half := by
    have : Tendsto (fun y : ℝ => pt ((y : ℂ) * Complex.I)) atTop (𝓝 pole) := by
      refine (OnePoint.tendsto_coe_infty.comp ?_)
      rw [coclosedCompact_eq_cocompact]
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) ?_
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with y hy
      rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy]
      rfl
    refine mem_closure_of_tendsto this ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact ⟨(y : ℂ) * Complex.I, by show 0 < ((y : ℂ) * Complex.I).im; simpa using hy, rfl⟩
  have hcl : (pole : Sph) ∈ closure U := by
    have h1 : ψ pole ∈ closure (ψ '' half) :=
      ContinuousWithinAt.mem_closure_image ((hψ _ hp).mono subset_closure) hp
    rwa [him, hpole] at h1
  set N : Set Sph := (pt '' Metric.closedBall (0 : ℂ) R)ᶜ with hN
  have hNo : IsOpen N :=
    ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hpN : (pole : Sph) ∈ N := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨q, hqN, hqU⟩ := mem_closure_iff.1 hcl N hNo hpN
  obtain ⟨z, hz, e⟩ := hUh hqU
  have hzn : R < ‖z‖ := by
    by_contra h
    exact hqN ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h), e⟩
  have hB : pt '' {z : ℂ | 0 < z.im ∧ R < ‖z‖} ⊆ U := by
    refine N11_4GateGeom.sub_comp hU ((isPreconnected_far R hR).image _
      OnePoint.continuous_coe.continuousOn) ?_ ⟨q, ⟨z, ⟨hz, hzn⟩, e⟩, hqU⟩
    rintro _ ⟨w, ⟨hw, hwn⟩, rfl⟩
    exact hX w hw hwn
  intro w hw hwn
  exact hB ⟨w, ⟨hw, hwn⟩, rfl⟩

/-! ### The geometry after the departure, from the stage of the cut path -/

theorem mid_geom {p : Profile} (hp : p.valid) (k : ℝ) {J₀ J₁ : Junction} (hbot : J₀.e = .bottom)
    (htop : J₁.e = .top) {x : MidChord} {c : Stage} {t : ℝ≥0} (hc : c ∈ GoodSt)
    (hm : c ∈ wordM (p.protectedWord k)) (ht : 0 < t)
    (hxd : x.d = ⟨c.reword (p.protectedWord k) t, segChart (c.segment t)⟩)
    (hxP : x.P = c.segment t) (hxc : x.c = rayC)
    {h0 h1 M R E₀ E₁ : ℝ} (hh0 : x.height₀ J₀ .free = h0) (hh1 : x.height₁ J₁ .free = h1)
    (hR0 : 0 ≤ R) (hR : ∀ q ∈ (c.segment t).trace, ∃ z, q = pt z ∧ ‖z‖ ≤ R)
    (hE₀ : p.clearEnds E₀) (hE₁ : p.clearEnds E₁) (c0 : 20 * J₀.L - h0 ≤ -E₀)
    (c1 : E₁ ≤ h1 - 20 * J₁.L) (cR : R ≤ Real.exp (h1 - 20 * J₁.L)) (cR' : R < Real.exp (h1 - M))
    (harea₁ : (J₁.box .free).F.box.area ⊆ band 0 M) (hvalid₁ : (J₁.box .free).F.box.valid)
    {O : Set Sph} (hO : IsOpen O) (hOa : O ⊆ (J₀.box .free).F.box.area)
    (hOm : dilation (Real.exp h0) (c.segment t).finish ∈ O) :
    MidGeom J₀ J₁ x (fun s => (p.protectedWord k).cum s 0) (fun s => (p.protectedWord k).total s)
      (wallReading (p.protectedWord k)) := by
  set w := p.protectedWord k with hw
  have hord : w.ordered := N7_2Algebra.Profile.wordFor_ordered hp k abs
  set y := c.segment t with hy
  set ψ := segChart y with hψ
  obtain ⟨U, hU, hch⟩ := segChart_chord hc ht
  rw [← hy] at hU hch
  rw [← hψ] at hch
  have hψc : ContinuousOn ψ (closure half) := hch.1.2
  have him : ψ '' half = U := hch.1.1.2.2.1.image_eq
  have hUh : U ⊆ half := by
    obtain ⟨z₀, -, e⟩ := hU
    rw [e]
    exact (connectedComponentIn_subset _ _).trans diff_subset
  have h0half : (pt 0 : Sph) ∈ closure half := by
    have := N9_8.realPt_mem_closure_half 0
    simpa [realPt] using this
  -- the two zooms
  have e0 : (zoomData J₀.e (x.height₀ J₀ .free) x.d).f = dilation (Real.exp h0) ∘ ψ := by
    rw [hh0, hbot, hxd]
    show dilation (Real.exp (-((-1) * h0))) ∘ ψ = _
    rw [neg_one_mul, neg_neg]
  have e1 : (zoomData J₁.e (x.height₁ J₁ .free) x.d).f = dilation (Real.exp (-h1)) ∘ ψ := by
    rw [hh1, htop, hxd]
    show dilation (Real.exp (-(1 * h1))) ∘ ψ = _
    rw [one_mul]
  have a0 := Real.exp_pos h0
  have a1 := Real.exp_pos (-h1)
  have hxw : x.d.w = c.reword w t := by rw [hxd]
  have hxf : x.d.f = ψ := by rw [hxd]
  have hdep : ∀ s, departSide J₀.e s = s := fun s => by rw [departSide, if_pos hbot]
  -- off the path the boundary is the walls
  have read : ∀ (s : Side) (u : ℝ), u ∈ s.ray → ψ (realPt u) ∉ y.trace →
      ∃ x₀, 0 < s.sign * x₀ ∧ ψ (realPt u) = realPt x₀ ∧ (c.reword w t).cum s |u| = w.cum s |x₀| :=
    fun s u hu hv => N11_4GateGeom.bank_reading hord hc hm ht s hu hv
  have rays : ∀ (s : Side) (x₀ : ℝ), 0 < s.sign * x₀ → (realPt x₀ : Sph) ∈ (rayC s).trace :=
    fun s x₀ h => ray_sub_rayC s ⟨x₀, h, rfl⟩
  -- beyond the image of the tip
  have flanks : ∀ (s : Side) (u : ℝ), u ∈ s.ray → ψ (realPt u) ∉ (⋃ t, (x.c t).trace) →
      x.d.w.cum s |u| = 0 := by
    intro s u hu hv
    have hn : ¬ (rightImg (fun r => s.sign * c.toDrive.realDriver r) 0 t -
        s.sign * c.toDrive.realDriver t ≤ s.sign * u) := by
      intro h
      apply hv
      refine mem_iUnion.2 ⟨s, ?_⟩
      rw [hxc]
      refine closure_minimal (ray_sub_rayC s) ?_ (N11_4GateGeom.bank_beyond hc ht s u h)
      exact (N4_1.isCompact_trace _).isClosed
    rw [hxw]
    refine cum_none fun a ha => ?_
    have hW := realDriver_cont hc.2.2.1.1
    have hW0 := realDriver_zero' hc.2.2.2
    have ht0 := NNReal.coe_nonneg t
    have hWt : c.toDrive.realDriver t = c.W t := by
      show c.W (t : ℝ).toNNReal = c.W t
      rw [Real.toNNReal_coe]
    obtain ⟨hL, hR'⟩ := N11_4GateGeom.force_all hc hm t
    have habs : |u| = s.sign * u := by
      have h9 : 0 < s.sign * u := hu
      cases s
      · have e : Side.left.sign = -1 := rfl
        rw [e, neg_one_mul] at h9 ⊢
        exact abs_of_neg (by linarith)
      · have e : Side.right.sign = 1 := rfl
        rw [e, one_mul] at h9 ⊢
        exact abs_of_pos h9
    rw [habs]
    refine (not_le.1 hn).trans_le ?_
    cases s
    · have e : Side.left.sign = -1 := rfl
      simp only [e, neg_one_mul]
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 ha
      have hai : a.1 = (c.reword w t).xL i := by rw [← hi]; rfl
      have h1' := rightImg_mono_index (w := fun r => -c.toDrive.realDriver r) hW.neg ht0
        (show (0 : ℝ) ≤ -w.xL (Fin.cast N15_1M.length_left_rw i) from neg_nonneg.2 (hord.2.1 _))
      have hle := le_rightImg (w := fun r => -c.toDrive.realDriver r) hW.neg 0 ht0
      have h2 : a.1 = -rightImg (fun r => -c.toDrive.realDriver r)
          (-w.xL (Fin.cast N15_1M.length_left_rw i)) t - c.W t := by
        rw [hai]
        refine (N15_1M.xL_rw i).trans ?_
        rw [hL]
      rw [h2, ← hWt, abs_of_nonpos (by linarith)]
      linarith
    · have e : Side.right.sign = 1 := rfl
      simp only [e, one_mul]
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 ha
      have haj : a.1 = (c.reword w t).xR j := by rw [← hj]; rfl
      have h1' := rightImg_mono_index (w := c.toDrive.realDriver) hW ht0
        (show (0 : ℝ) ≤ w.xR (Fin.cast N15_1M.length_right_rw j) from hord.2.2.2 _)
      have hle := le_rightImg (w := c.toDrive.realDriver) hW 0 ht0
      have h2 : a.1 = rightImg c.toDrive.realDriver (w.xR (Fin.cast N15_1M.length_right_rw j)) t -
          c.W t := by
        rw [haj]
        refine (N15_1M.xR_rw j).trans ?_
        rw [hR']
      rw [h2, ← hWt, abs_of_nonneg (by linarith)]
      linarith
  -- marks of the walls
  have near0 : ∀ (s : Side) (r : ℝ), 0 ≤ r → r ≤ Real.exp (-E₀) → w.cum s r = w.cum s 0 := by
    intro s r hr hra
    exact cum_near (fun m hm h => mark_far hp hE₀ s m hm h) hr hra
  have far1 : ∀ (s : Side) (r : ℝ), Real.exp E₁ ≤ r → w.cum s r = w.total s := by
    intro s r hr
    exact cum_total fun m hm => (mark_top hp hE₁ s m hm).le.trans hr
  have win0 : ∀ v : ℝ, dilation (Real.exp h0) (realPt v) ∈ J₀.e.near (-(20 * J₀.L)) →
      |v| ≤ Real.exp (-E₀) := by
    intro v h
    rw [hbot] at h
    have := window_bottom a0 h
    calc |v| = Real.exp (-h0) * (Real.exp h0 * |v|) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-h0) * Real.exp (20 * J₀.L) :=
            mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = Real.exp (20 * J₀.L - h0) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-E₀) := Real.exp_le_exp.2 c0
  have win1 : ∀ v : ℝ, dilation (Real.exp (-h1)) (realPt v) ∈ J₁.e.near (-(20 * J₁.L)) →
      Real.exp (h1 - 20 * J₁.L) < |v| := by
    intro v h
    rw [htop] at h
    have := window_top (v := (v : ℂ)) a1 h
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    calc Real.exp (h1 - 20 * J₁.L) = Real.exp h1 * Real.exp (-(20 * J₁.L)) := by
            rw [← Real.exp_add]; congr 1
      _ < Real.exp h1 * (Real.exp (-h1) * |v|) := mul_lt_mul_of_pos_left this (Real.exp_pos _)
      _ = |v| := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have onpath : ∀ v : ℝ, Real.exp (h1 - 20 * J₁.L) < |v| → (realPt v : Sph) ∉ y.trace := by
    intro v hv h
    obtain ⟨z, hz, hn⟩ := hR _ h
    have : ((v : ℂ)) = z := pt_injective hz
    rw [← this, Complex.norm_real, Real.norm_eq_abs] at hn
    linarith
  have hnorm : ∀ x₀ : ℝ, ‖value (realPt x₀)‖ = |x₀| := fun x₀ => by
    show ‖(x₀ : ℂ)‖ = |x₀|
    rw [Complex.norm_real, Real.norm_eq_abs]
  have offhalf : ∀ x₀ : ℝ, (realPt x₀ : Sph) ∉ half := fun x₀ =>
    N15_1.pt_notMem_half (z := (x₀ : ℂ)) (by simp)
  refine
    { region := ?_, banks := ?_, meets₀ := ?_, meets₁ := ?_, readings₀ := ?_, readings₁ := ?_,
      off_path := ?_, off_flanks := ?_, clean₀ := ?_, clean₁ := ?_, launch_off := ?_ }
  · have e : half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) = half \ y.trace := by
      rw [← Set.diff_diff, hxc, half_off_rays, hxP]
    have er : x.d.region = U := by
      show x.d.f '' half = U
      rw [hxf, him]
    rw [e, er]
    exact hU
  · rintro s _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [hxf, hdep, hxc, hxP]
    by_cases hv : ψ (realPt u) ∈ y.trace
    · exact Or.inr hv
    obtain ⟨x₀, hx₀, he, -⟩ := read s u hu hv
    rw [he]
    exact Or.inl (rays s x₀ hx₀)
  · have hcont : ContinuousOn (dilation (Real.exp h0) ∘ ψ) (closure half) :=
      (N17_2Rev.continuous_dilation a0).comp_continuousOn hψc
    have hat : (dilation (Real.exp h0) ∘ ψ) (pt 0) ∈ O := by
      show dilation (Real.exp h0) (ψ (pt 0)) ∈ O
      rw [hch.2.1]
      exact hOm
    have hne : (𝓝[half] (pt 0 : Sph)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0half
    have hev : ∀ᶠ q in 𝓝[half] (pt 0 : Sph), (dilation (Real.exp h0) ∘ ψ) q ∈ O ∧ q ∈ half :=
      (((hcont _ h0half).mono subset_closure).eventually (hO.mem_nhds hat)).and self_mem_nhdsWithin
    obtain ⟨q, hq, hqh⟩ := hev.exists
    refine ⟨_, ?_, hOa hq⟩
    show _ ∈ (zoomData J₀.e (x.height₀ J₀ .free) x.d).f '' half
    rw [e0]
    exact ⟨q, hqh, rfl⟩
  · have hne : (J₁.box .free).F.box.area.Nonempty :=
      ⟨_, ⟨0, by constructor <;> norm_num, rfl⟩⟩
    obtain ⟨q, hq⟩ := hne
    have hq0 : q ≠ pt 0 := fun h => (harea₁ hq).2 (Or.inl h)
    obtain ⟨z, rfl, hz, hlo, -⟩ := pt_of_band (harea₁ hq) hq0
    have hzh : pt z ∈ half := hvalid₁.2.2 hq
    obtain ⟨z', hz', ez⟩ := hzh
    have hzim : 0 < z.im := by
      rw [← pt_injective ez]
      exact hz'
    have him' : 0 < ((Real.exp h1 : ℂ) * z).im := by
      rw [Complex.im_ofReal_mul]
      exact mul_pos (Real.exp_pos _) hzim
    have hbig : R < ‖(Real.exp h1 : ℂ) * z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine cR'.trans_le ?_
      rw [sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
    have hmem : pt ((Real.exp h1 : ℂ) * z) ∈ U := by
      refine far_mem (X := half \ y.trace) hU hψc him hch.2.2 hR0 (fun w hw hwn => ?_) hUh _ him' hbig
      refine ⟨⟨w, hw, rfl⟩, fun h => ?_⟩
      obtain ⟨z'', hz'', hn⟩ := hR _ h
      rw [← pt_injective hz''] at hn
      linarith
    rw [← him] at hmem
    obtain ⟨q', hq', e'⟩ := hmem
    refine ⟨pt z, ?_, hq⟩
    show _ ∈ (zoomData J₁.e (x.height₁ J₁ .free) x.d).f '' half
    rw [e1]
    refine ⟨q', hq', ?_⟩
    show dilation (Real.exp (-h1)) (ψ q') = pt z
    rw [e']
    show pt (((Real.exp (-h1) : ℝ) : ℂ) * ((Real.exp h1 : ℂ) * z)) = pt z
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  · intro s u hu hwin
    rw [e0] at hwin
    rw [hxf]
    refine ⟨fun hv => ?_, fun hv => flanks s u hu hv⟩
    rw [hxP] at hv
    obtain ⟨x₀, -, he, hcum⟩ := read s u hu hv
    have h9 : |x₀| ≤ Real.exp (-E₀) := win0 x₀ (by
      have h8 : dilation (Real.exp h0) (ψ (realPt u)) ∈ J₀.e.near (-(20 * J₀.L)) := hwin
      rwa [he] at h8)
    rw [hxw, hcum]
    exact near0 s _ (abs_nonneg _) h9
  · intro s u hu hwin
    rw [e1] at hwin
    have h8 : dilation (Real.exp (-h1)) (ψ (realPt u)) ∈ J₁.e.near (-(20 * J₁.L)) := hwin
    have hv : ψ (realPt u) ∉ y.trace := by
      intro h
      obtain ⟨z, hz, hn⟩ := hR _ h
      rw [hz, htop] at h8
      have h7 := window_top a1 h8
      have : Real.exp (h1 - 20 * J₁.L) < ‖z‖ := by
        calc Real.exp (h1 - 20 * J₁.L) = Real.exp h1 * Real.exp (-(20 * J₁.L)) := by
                rw [← Real.exp_add]; congr 1
          _ < Real.exp h1 * (Real.exp (-h1) * ‖z‖) := mul_lt_mul_of_pos_left h7 (Real.exp_pos _)
          _ = ‖z‖ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    obtain ⟨x₀, -, he, hcum⟩ := read s u hu hv
    rw [he] at h8
    have h9 := win1 x₀ h8
    rw [hxw, hcum]
    exact far1 s _ ((Real.exp_le_exp.2 c1).trans h9.le)
  · intro s u hu hv
    rw [hxf, hxP] at hv
    rw [hxf, hxw]
    obtain ⟨x₀, -, he, hcum⟩ := read s u hu hv
    rw [hcum]
    show w.cum s |x₀| = w.cum s ‖value (ψ (realPt u))‖
    rw [he, hnorm]
  · intro s u hu hv
    rw [hxf] at hv
    exact flanks s u hu hv
  · intro m hmm hm0 hwin
    rw [e0] at hwin ⊢
    rw [hxw] at hmm
    rw [hxf, hxP]
    have hoh := N11_4GateGeom.mark_off_half hord hc hm ht hmm hm0
    rcases N11_4GateGeom.bank_marks hord hc hm ht hmm hm0 with h | ⟨m₀, hm₀, he⟩
    · exact Or.inr ⟨h, hoh⟩
    left
    have h8 : dilation (Real.exp h0) (ψ (realPt m)) ∈ J₀.e.near (-(20 * J₀.L)) := hwin
    rw [show ψ (realPt m) = realPt m₀ from he] at h8
    have h9 := win0 m₀ h8
    have m00 : m₀ = 0 := by
      rcases mem_marks hm₀ with h | ⟨s, a, ha, rfl⟩
      · exact h
      by_contra h
      exact absurd (mark_far hp hE₀ s a ha h) (not_lt.2 h9)
    show dilation (Real.exp h0) (ψ (realPt m)) = J₀.e.turn (pt 0)
    rw [show ψ (realPt m) = realPt m₀ from he, m00, hbot]
    show pt (((Real.exp h0 : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) = pt 0
    rw [Complex.ofReal_zero, mul_zero]
  · intro m hmm hm0 hwin
    rw [e1] at hwin
    have hmm' : m ∈ (c.reword w t).marks := by rw [← hxw]; exact hmm
    have h8 : dilation (Real.exp (-h1)) (ψ (realPt m)) ∈ J₁.e.near (-(20 * J₁.L)) := hwin
    rcases N11_4GateGeom.bank_marks hord hc hm ht hmm' hm0 with h | ⟨m₀, hm₀, he⟩
    · rw [← hψ, ← hy] at h
      obtain ⟨z, hz, hn⟩ := hR _ h
      rw [hz, htop] at h8
      have h7 := window_top a1 h8
      have : Real.exp (h1 - 20 * J₁.L) < ‖z‖ := by
        calc Real.exp (h1 - 20 * J₁.L) = Real.exp h1 * Real.exp (-(20 * J₁.L)) := by
                rw [← Real.exp_add]; congr 1
          _ < Real.exp h1 * (Real.exp (-h1) * ‖z‖) := mul_lt_mul_of_pos_left h7 (Real.exp_pos _)
          _ = ‖z‖ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    rw [show ψ (realPt m) = realPt m₀ from he] at h8
    have h9 := win1 m₀ h8
    rcases mem_marks hm₀ with h | ⟨s, a, ha, rfl⟩
    · rw [h, abs_zero] at h9
      exact absurd h9 (Real.exp_pos _).not_gt
    exact absurd ((mark_top hp hE₁ s a ha).trans_le (Real.exp_le_exp.2 c1)) h9.not_gt
  · intro h
    have h7 : (J₁.box .free).F.box.v ⊆ (J₁.box .free).F.box.area := by
      rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
    have h8 := h7 h
    have el : (zoomData J₁.e (x.height₁ J₁ .free) x.d).launch = dilation (Real.exp (-h1)) y.finish := by
      show (zoomData J₁.e (x.height₁ J₁ .free) x.d).f (pt 0) = _
      rw [e1]
      show dilation (Real.exp (-h1)) (ψ (pt 0)) = _
      rw [hch.2.1]
    rw [el] at h8
    obtain ⟨z, hz, hn⟩ := hR y.finish ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [hz] at h8
    have hne : dilation (Real.exp (-h1)) (pt z) ≠ pt 0 := fun h => (harea₁ h8).2 (Or.inl h)
    obtain ⟨z', hz', -, hlo, -⟩ := pt_of_band (harea₁ h8) hne
    have ez : ((Real.exp (-h1) : ℝ) : ℂ) * z = z' := pt_injective hz'
    rw [← ez, norm_mul, Complex.norm_real, Real.norm_of_nonneg a1.le] at hlo
    have : Real.exp (h1 - M) ≤ R := by
      calc Real.exp (h1 - M) = Real.exp h1 * Real.exp (-M) := by rw [sub_eq_add_neg, Real.exp_add]
        _ ≤ Real.exp h1 * (Real.exp (-h1) * ‖z‖) := mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
        _ = ‖z‖ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ R := hn
    linarith

/-! ### `MidPiece` -/

theorem midPiece_of {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) : MidPiece k p := by
  obtain ⟨good, hleg, -⟩ := depart_ok hp hk
  set w := p.protectedWord k with hw
  filter_upwards [eventually_gt_atTop 0] with L hL0
  intro J₀ J₁ hE hbot htop hJp hJL
  refine ⟨100 * L + |J₀.H| + |J₁.H| + 1, fun D₀ D₁ h0 h1 c0 c1 => ?_⟩
  set d₀ := base k p with hd₀
  set dd : ChordData := dz J₀ d₀ D₀ with hdd
  set F : BoxData := box₀ J₀ with hF
  have hV : N11_4R.boxValid F J₀.N J₀.H := (hE.ok₀.models.midBox J₀.i).valid
  have hV1 : N11_4R.boxValid (box₁ J₁) J₁.N J₁.H := (hE.ok₁.models.midBox J₁.i).valid
  have hEb : F.box.valid := hV.1
  have dgood : dd.good := good_zoom good _ _
  have hdf : dd.f = dilation (Real.exp (h₀ J₀ D₀)) := by
    show dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) ∘ id = _
    rw [hbot]
    show dilation (Real.exp (-((-1) * h₀ J₀ D₀))) = _
    rw [neg_one_mul, neg_neg]
  have hlaunch : dd.launch = pt 0 := by
    show dd.f (pt 0) = pt 0
    rw [hdf]
    show pt (((Real.exp (h₀ J₀ D₀) : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  have hgoal : dd.goal = pole := by
    show dd.f pole = pole
    rw [hdf]
    rfl
  have h0w : dd.launch ∉ F.box.w := by
    rw [hlaunch]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pt_notMem_half (z := 0) rfl (hEb.2.2 ⟨z, hz, h⟩)
  have hgw : dd.goal ∉ F.box.w := by
    rw [hgoal]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pole_notMem_half (hEb.2.2 ⟨z, hz, h⟩)
  have hZ : IsClosed F.box.w := N11_3Fin.w_closed hEb
  have hZH : F.box.w ⊆ half := fun q hq => hEb.2.2 (image_mono (sep_subset _ _) hq)
  obtain ⟨L', -, -, hae⟩ := gate_markov_stage k hk dd dgood dgood.1 F.box.w hZ hZH h0w hgw
  have hArcs : N11_3Fin.Arcs F.box.w {c | F.front c} := front_arcsR hV
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hEb
  have hpass : ∀ᵐ c ∂dd.law k, c ∈ F.startEvent → c.through F.box.w ≠ c := by
    filter_upwards [N11_3Fin.ae_ends hk dgood (show dd.w.legal from hleg)] with c hc hs he
    have : (F.box.toW c).finish ∈ F.box.w := hs.2.1
    rw [show F.box.toW c = c from he, hc.2] at this
    exact hgw this
  have hac : fr k J₀ d₀ D₀ ≪ ((dd.law k).restrict
      {c | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c}).map (fun c => c.through F.box.w) := by
    refine Measure.absolutelyContinuous_of_le (Measure.map_mono ?_ mW)
    have hset : (dd.law k).restrict F.startEvent =
        (dd.law k).restrict (F.startEvent ∩ {c | c.through F.box.w ≠ c}) := by
      refine Measure.restrict_congr_set (eventuallyEq_set.2 ?_)
      filter_upwards [hpass] with c hc
      exact ⟨fun hs => ⟨hs, hc hs⟩, fun hs => hs.1⟩
    change (dd.law k).restrict F.startEvent ≤ _
    rw [hset]
    have hsub : F.startEvent ∩ {c : Curve | c.through F.box.w ≠ c} ⊆
        {c : Curve | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c} :=
      fun c hc => ⟨(show F.front (F.box.toW c) from hc.1).2.1, hc.2⟩
    exact Measure.restrict_mono hsub le_rfl
  have hfront : ∀ᵐ u ∂fr k J₀ d₀ D₀, F.front u := by
    refine (ae_map_iff mW.aemeasurable hArcs.meas).2 ?_
    have mS : MeasurableSet F.startEvent := hArcs.meas.preimage mW
    exact (ae_restrict_mem mS).mono fun c hc => hc
  filter_upwards [hac.ae_le hae, hfront] with u hu hfu
  obtain ⟨-, ⟨c, t, hc, hm, ht, hsw, hys⟩, huy, hyc⟩ := hu
  set y := gateBack k dd F.box.w u with hy
  set h : ℝ := h₀ J₀ D₀ with hh
  have ddw : dd.w = w := rfl
  rw [ddw] at hm hsw
  have hdc : Continuous (dilation (Real.exp h)) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have huy' : u = y.map (dilation (Real.exp h)) := by
    rw [N14_4.mapOnTrace_apply hyc, hdf] at huy
    exact huy.symm
  have huc : u.trace ⊆ closure half := by
    rw [huy', N62_6Fin.trace_map' hdc.continuousOn]
    rintro _ ⟨q, hq, rfl⟩
    have e : dilation (Real.exp h) = dd.f := hdf.symm
    have hm' : MapsTo (dilation (Real.exp h)) half half :=
      (extended_dil (Real.exp_pos h)).1.2.2.1.mapsTo
    exact hm'.closure hdc (hyc hq)
  have o0 : 0 ≤ (J₀.box .free).off := mul_nonneg (Nat.cast_nonneg _) hE.ok₀.pos.le
  have o1 : 0 ≤ (J₁.box .free).off := mul_nonneg (Nat.cast_nonneg _) hE.ok₁.pos.le
  have hD0 : D₀ ≤ h := le_add_of_nonneg_right o0
  have hD1 : D₁ ≤ h₁ J₁ D₁ := le_add_of_nonneg_right o1
  have a0 := abs_nonneg J₀.H
  have a1 := abs_nonneg J₁.H
  have b0 := le_abs_self J₀.H
  have b1 := le_abs_self J₁.H
  have hpos : 0 ≤ h := by linarith
  -- the size of the departure
  have hbroad : ∀ i, i < F.outer.n → F.outer.patch i ∩ closure half ⊆ End.bottom.near (-(4 * L)) := by
    have e : F.outer = (J₀.A.mid J₀.i).broad := (hE.ok₀.models.midBox J₀.i).outer
    have T := ((hE.ok₀.models.midThrough J₀.i).1).banks
    rw [hbot, hJL] at T
    rw [e]
    exact T
  set R : ℝ := Real.exp (max (4 * L) J₀.H) with hRd
  have ubound : ∀ q ∈ u.trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ R := by
    intro q hq
    obtain ⟨z, hz, hn⟩ := front_bound hV hbroad hfu huc q hq
    exact ⟨z, hz, hn.trans (max_le (Real.exp_le_exp.2 (le_max_left _ _))
      (Real.exp_le_exp.2 (le_max_right _ _)))⟩
  have ybound : ∀ q ∈ (c.segment t).trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ R := by
    intro q hq
    rw [← hys] at hq
    have h9 : dilation (Real.exp h) q ∈ u.trace := by
      rw [huy', N62_6Fin.trace_map' hdc.continuousOn]
      exact mem_image_of_mem _ hq
    obtain ⟨z, hz, hn⟩ := ubound _ h9
    induction q using OnePoint.rec with
    | infty => exact absurd hz.symm (OnePoint.coe_ne_infty z)
    | coe q =>
      have e : ((Real.exp h : ℝ) : ℂ) * q = z := pt_injective hz
      refine ⟨q, rfl, le_trans ?_ hn⟩
      rw [← e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos h).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hpos)
  -- the end of the departure
  obtain ⟨η, hη, -, hpatch0, hfin⟩ := (hE.ok₀.models.midInner J₀.i).corridor
  have hpatch : F.small.patch 0 = F.box.F '' tipPatch η := hpatch0
  have hsmall : F.small.valid := hV.2.2.2.2.1
  set O : Set Sph := F.box.F '' tipPatch η with hOd
  have hOo : IsOpen O := by
    rw [← hpatch]
    exact hsmall.2 0 hsmall.1
  have hOa : O ⊆ (J₀.box .free).F.box.area := by
    refine image_mono fun z hz => ?_
    obtain ⟨⟨r0, r1⟩, i0⟩ := hz
    have : 0 ≤ |z.im| := abs_nonneg _
    have hη' : |z.im| < 1 - η := i0
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    linarith [hη.1]
  have hOm : dilation (Real.exp h) (c.segment t).finish ∈ O := by
    have e : F.box.toW u = u := hfu.1.symm
    have ecr : F.box.crossing u = (u.rev.through F.box.v).rev := by
      simp only [EndBox.crossing, e]
    have hcf : (F.box.crossing u).finish = u.finish := by
      rw [ecr, N9_4Fin.finish_rev', N37_4Fin.through_start]
      exact N1_1J.part_start u 1 0
    have h9 := hfin _ hfu.2.2.1
    have h8 : (F.box.crossing u).finish ∈ O := by
      rw [← hpatch]
      exact h9
    rw [hcf, huy', N62_6Fin.finish_map' hdc.continuousOn, hys] at h8
    exact h8
  -- the data of the chord
  have hxd : (xm k J₀ d₀ rayC D₀ D₁ u).d =
      ⟨c.reword w t, segChart (c.segment t)⟩ := by
    show zoomData J₀.e (-h) (gateData k dd F.box.w u) = _
    have eg : gateData k dd F.box.w u = ⟨c.reword w t, dilation (Real.exp h) ∘ segChart (c.segment t)⟩ := by
      show (⟨segWord dd.w y, dd.f ∘ segChart y⟩ : ChordData) = _
      rw [ddw, hsw, hdf, ← hys]
    rw [eg]
    have ef : zoomData J₀.e h (⟨c.reword w t, segChart (c.segment t)⟩ : ChordData) =
        ⟨c.reword w t, dilation (Real.exp h) ∘ segChart (c.segment t)⟩ := by
      show (⟨_, dilation (Real.exp (-(J₀.e.sign * h))) ∘ _⟩ : ChordData) = _
      rw [hbot]
      show (⟨_, dilation (Real.exp (-((-1) * h))) ∘ _⟩ : ChordData) = _
      rw [neg_one_mul, neg_neg]
    rw [← ef]
    have ec : zoomData J₀.e (-h) (zoomData J₀.e h (⟨c.reword w t, segChart (c.segment t)⟩ : ChordData)) =
        ⟨c.reword w t, segChart (c.segment t)⟩ := by
      have := zoomData_cancel J₀.e (-h) (⟨c.reword w t, segChart (c.segment t)⟩ : ChordData)
      rwa [neg_neg] at this
    exact ec
  have hxP : (xm k J₀ d₀ rayC D₀ D₁ u).P = c.segment t := by
    show zoomEnd J₀.e (-h) u = _
    have eu : u = zoomEnd J₀.e h y := by
      rw [zoom_apply, hbot]
      show u = y.map (dilation (Real.exp (-((-1) * h))))
      rw [neg_one_mul, neg_neg]
      exact huy'
    rw [eu, zoom_cancel_neg, hys]
  have hJL1 : J₁.L = L := hE.scale.symm.trans hJL
  have hM : max (4 * L) J₀.H ≤ h₁ J₁ D₁ - 20 * J₁.L := by
    rw [hJL1]
    exact max_le (by linarith) (by linarith)
  have hM' : max (4 * L) J₀.H < h₁ J₁ D₁ - J₁.H := max_lt (by linarith) (by linarith)
  refine mid_geom hp k (J₀ := J₀) (J₁ := J₁) hbot htop hc hm ht hxd hxP rfl
    (h0 := h) (h1 := h₁ J₁ D₁) (M := J₁.H) (R := R) (E₀ := D₀ - 40 * L) (E₁ := D₁ - 40 * L)
    rfl rfl (Real.exp_pos _).le ybound c0 c1 (by rw [hJL]; linarith) (by rw [hJL1]; linarith)
    (Real.exp_le_exp.2 hM) (Real.exp_lt_exp.2 hM') hV1.2.1 hV1.1 hOo hOa hOm

end IGBlueprint.Lib.N11_4ProtectedStroke

end
