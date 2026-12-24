import IGBlueprint.Lib.N11_4LrwSep

/-!
# Node 11.4, the short curve at a label: from below the walls to the faces of the box

`Across μ H θ r r' R' R a b`: the arc `μ` of the closed half plane crosses the ring `r < |z| < R` between the times `a` and `b`; its box, with the chart `H`, lies
in the smaller ring `r' < |z| < R'`; before `a` it stays in `|z| ≤ r'`, after `b` in `|z| ≥ R'`.
`Across.reach`: in the slit ring, off the crossing, the point below each wall is joined to at least one face of the box.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib
open N11_4Md
open IGBlueprint.Lib.N11_4Lrs (door door_ball)

local notation "I" => unitInterval

/-- A crossing of the ring with its box. -/
structure Across (μ : Curve) (H : ℂ ≃ₜ ℂ) (θ : ℝ → ℝ) (r r' R' R a b : ℝ) : Prop where
  simple : μ.Simple
  closed : μ.trace ⊆ closure half
  chart : Charted μ H θ
  r0 : 0 < r
  r1 : r < r'
  rR : r' < R'
  R1 : R' < R
  a0 : 0 ≤ a
  aθ : a < θ (-10)
  θb : θ 10 < b
  b1 : b ≤ 1
  enter : ∃ z, μ.run a = pt z ∧ ‖z‖ = r
  leave : ∃ z, μ.run b = pt z ∧ ‖z‖ = R
  mid : ∀ s ∈ Ioo a b, ∃ z, μ.run s = pt z ∧ r < ‖z‖ ∧ ‖z‖ < R
  before : ∀ s ∈ Icc 0 a, ∃ z, μ.run s = pt z ∧ ‖z‖ ≤ r'
  after : ∀ s ∈ Icc b 1, ∀ z, μ.run s = pt z → R' ≤ ‖z‖
  box : ∀ z ∈ closedBall (0 : ℂ) 10, r' < ‖H z‖ ∧ ‖H z‖ < R'

/-- A path in an open set of the plane, from a connecting set. -/
theorem path_off {U : Set ℂ} (oU : IsOpen U) {E : Set Sph} (hE : IsPreconnected E) (hEU : E ⊆ pt '' U) {z w : ℂ} (hz : pt z ∈ E) (hw : pt w ∈ E) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ g 0 = z ∧ g 1 = w ∧ ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ U := by
  have rng : pt '' (pt ⁻¹' E) = E := image_preimage_eq_of_subset fun q hq => let ⟨z, _, h⟩ := hEU hq; ⟨z, h⟩
  have hE' : IsPreconnected (pt ⁻¹' E) := (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 (rng.symm ▸ hE)
  have hin : pt ⁻¹' E ⊆ U := fun x hx => by
    obtain ⟨y, hy, e⟩ := hEU hx
    exact OnePoint.coe_injective e ▸ hy
  have hsub : pt ⁻¹' E ⊆ connectedComponentIn U z := hE'.subset_connectedComponentIn hz hin
  have hpath : IsPathConnected (connectedComponentIn U z) :=
    (oU.connectedComponentIn.isConnected_iff_isPathConnected).1 (isConnected_connectedComponentIn_iff.2 (hin hz))
  have hj := hpath.joinedIn z (hsub hz) w (hsub hw)
  refine ⟨hj.somePath.extend, hj.somePath.continuous_extend.continuousOn, by simp, by simp, fun u hu => ?_⟩
  rw [Path.extend_apply _ hu]
  exact connectedComponentIn_subset _ _ (hj.somePath_mem ⟨u, hu⟩)

/-- **An arc which hangs on a closed set at one point does not separate two points more.** -/
theorem join_arc {μ : Curve} (hμ : μ.Simple) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) {G : Set Sph} (hG : IsClosed G) {x : Sph}
    (hint : G ∩ μ.run '' Icc s t ⊆ {x}) {E : Set Sph} (hE : IsPreconnected E) (hd : Disjoint E G) {p f : Sph} (hp : p ∈ E) (hf : f ∈ E)
    (hp' : p ∉ μ.run '' Icc s t) (hf' : f ∉ μ.run '' Icc s t) :
    ∃ E', IsPreconnected E' ∧ p ∈ E' ∧ f ∈ E' ∧ Disjoint E' (G ∪ μ.run '' Icc s t) := by
  have tr := N15_1.trace_part μ hs hst.le ht
  rw [← tr] at hint hp' hf' ⊢
  exact N11_4Rba.jan_join hG (N19_2.isCompact_trace _).isClosed (Set.Subsingleton.isPreconnected (subsingleton_singleton.anti hint)) hE
    (N74_1Full.isConnected_compl_trace (N4_5B.simple_part hμ hs hst ht)).isPreconnected hd disjoint_compl_left hp hf hp' hf'

/-- The point below the wall `s`. -/
def under (s : Side) (ρ : ℝ) : ℂ := turned s ρ (Real.pi / 4)

theorem under_lowq (s : Side) {r R ρ : ℝ} (hr : 0 < r) (h : ρ ∈ Ioo r R) : under s ρ ∈ lowq s r R :=
  turned_lowq s hr h ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem im_nn {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := N9_3.im_nonneg_of_mem_closure_half h

section
variable {μ : Curve} {H : ℂ ≃ₜ ℂ} {θ : ℝ → ℝ} {r r' R' R a b : ℝ}

namespace Across

theorem run_eq {p : Sph} {z : ℂ} (h : p = pt z) : p = pt (value p) := by rw [h]; rfl

variable (A : Across μ H θ r r' R' R a b)
include A

theorem R0 : 0 < R := A.r0.trans (A.r1.trans (A.rR.trans A.R1))

theorem ab : a < b := A.aθ.trans ((A.chart.mono (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)).trans A.θb)

theorem chart_time {x : ℝ} (hx : x ∈ Icc (-10 : ℝ) 10) : θ x ∈ Ioo a b :=
  ⟨A.aθ.trans_le (A.chart.mono.monotoneOn (by constructor <;> norm_num) hx hx.1),
    (A.chart.mono.monotoneOn hx (by constructor <;> norm_num) hx.2).trans_lt A.θb⟩

theorem time {s : ℝ} (hs : s ∈ Icc a b) : s ∈ I := ⟨A.a0.trans hs.1, hs.2.trans A.b1⟩

/-- The points of the crossing in the plane. -/
theorem plane {s : ℝ} (hs : s ∈ Icc a b) : ∃ z, μ.run s = pt z ∧ r ≤ ‖z‖ ∧ ‖z‖ ≤ R ∧ 0 ≤ z.im := by
  have key : ∀ z, μ.run s = pt z → 0 ≤ z.im := fun z hz => im_nn (hz ▸ A.closed ⟨s, A.time hs, rfl⟩)
  have hrR : r ≤ R := (A.r1.trans (A.rR.trans A.R1)).le
  rcases hs.1.eq_or_lt with rfl | h1
  · obtain ⟨z, h, h'⟩ := A.enter
    exact ⟨z, h, h'.ge, h'.le.trans hrR, key z h⟩
  rcases hs.2.eq_or_lt with rfl | h2
  · obtain ⟨z, h, h'⟩ := A.leave
    exact ⟨z, h, hrR.trans h'.ge, h'.le, key z h⟩
  · obtain ⟨z, h, h3, h4⟩ := A.mid s ⟨h1, h2⟩
    exact ⟨z, h, h3.le, h4.le, key z h⟩

theorem above {z : ℂ} (h : pt z ∈ μ.trace) : 0 ≤ z.im := im_nn (A.closed h)

theorem below_off {s : Side} {ρ ρ' : ℝ} {z : ℂ} (h : z ∈ lowq s ρ ρ') : pt z ∉ μ.trace := fun hz =>
  absurd h.2.2.1 (not_lt.2 (A.above hz))

/-- The crossing separates the points below the two walls. -/
theorem no_way {ρ : ℝ} (hρ : ρ ∈ Ioo r R) {E : Set Sph} (hE : IsPreconnected E) (hEd : E ⊆ pt '' dom r R) (hd : Disjoint E (μ.run '' Icc a b))
    (h0 : pt (under .right ρ) ∈ E) (h1 : pt (under .left ρ) ∈ E) : False := by
  have cR : IsClosed (μ.run '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont μ).mono fun s hs => A.time hs)).isClosed
  have oU : IsOpen (dom r R ∩ pt ⁻¹' (μ.run '' Icc a b)ᶜ) := (dom_open r R).inter (cR.isOpen_compl.preimage OnePoint.continuous_coe)
  obtain ⟨g, cg, g0, g1, gU⟩ := path_off oU hE (fun q hq => by
    obtain ⟨z, hz, rfl⟩ := hEd hq
    exact ⟨z, ⟨hz, disjoint_left.1 hd hq⟩, rfl⟩) h0 h1
  have hm : ∀ t ∈ Icc a b, μ.run t = pt (value (μ.run t)) := fun t ht => by
    obtain ⟨z, hz, -⟩ := A.plane ht
    exact run_eq hz
  obtain ⟨u, hu, t, ht, e⟩ := sep A.r0 (m := fun t => value (μ.run t)) A.ab.le
    ((N10_8Fin.Wc.value_cont (K := μ.run '' Icc a b) (by
      rintro ⟨t, ht, e⟩
      obtain ⟨z, hz, -⟩ := A.plane ht
      exact OnePoint.coe_ne_infty z (hz.symm.trans e))).comp ((N11_3Fin.run_cont μ).mono fun s hs => A.time hs) (mapsTo_image _ _))
    (fun t ht => by
      obtain ⟨z, hz, h1, -, h2⟩ := A.plane ht
      have e : value (μ.run t) = z := by rw [hz]; rfl
      simp only [e]; exact ⟨h2, h1⟩)
    (by obtain ⟨z, hz, h⟩ := A.enter
        have e : value (μ.run a) = z := by rw [hz]; rfl
        simp only [e]; exact h.le)
    (by obtain ⟨z, hz, h⟩ := A.leave
        have e : value (μ.run b) = z := by rw [hz]; rfl
        simp only [e]; exact h.ge)
    cg (fun u hu => (gU u hu).1) (by rw [g0]; exact under_lowq _ A.r0 hρ) (by rw [g1]; exact under_lowq _ A.r0 hρ)
  exact (gU u hu).2 ⟨t, ht, by rw [hm t ht]; exact congrArg pt e.symm⟩

/-- The box lies in the smaller ring, in the half plane. -/
theorem box_dom {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 10) : H z ∈ dom r' R' := ⟨(A.box z hz).1, (A.box z hz).2, Or.inl (A.chart.im z hz)⟩

/-- One half of the chart. -/
theorem half_chart {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ W : Set Sph, IsPreconnected W ∧ W ⊆ pt '' dom r' R' ∧ Disjoint W μ.trace ∧ pt (H (door σ)) ∈ W ∧
      ∀ z ∈ closedBall (0 : ℂ) 10, 0 < σ * z.im → pt (H z) ∈ W := by
  have cH : Continuous fun z => pt (H z) := OnePoint.continuous_coe.comp H.continuous
  have cv : IsPreconnected (closedBall (0 : ℂ) 10 ∩ {z | 0 < σ * z.im}) := by
    refine ((convex_closedBall _ _).inter ?_).isPreconnected
    rcases hσ with rfl | rfl
    · simpa using convex_halfSpace_im_gt 0
    · simpa using convex_halfSpace_im_lt 0
  refine ⟨_, cv.image _ cH.continuousOn, ?_, ?_, ⟨_, ⟨door_ball hσ, ?_⟩, rfl⟩, fun z h1 h2 => ⟨z, ⟨h1, h2⟩, rfl⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, A.box_dom hz.1, rfl⟩
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨s, hs, e⟩
    obtain ⟨x, -, -, hx⟩ := A.chart.only s hs z hz.1 e
    have h2 : 0 < σ * z.im := hz.2
    rw [hx] at h2; simp at h2
  · change 0 < σ * (2 * σ)
    rcases hσ with rfl | rfl <;> norm_num

theorem arcs_join (s : Side) {ρ : ℝ} (hρ : ρ ∈ Ioo r R) :
    ∃ E, IsPreconnected E ∧ pt (under s ρ) ∈ E ∧ pt (under s.opp ρ) ∈ E ∧
      Disjoint E ((frame r R ∪ μ.run '' Icc a (θ (-1))) ∪ μ.run '' Icc (θ 1) b) := by
  have q : ∀ s : Side, under s ρ ∈ dom r R := fun s => lowq_dom _ _ _ (under_lowq s A.r0 hρ)
  have off : ∀ (s : Side) (u v : ℝ), 0 ≤ u → v ≤ 1 → pt (under s ρ) ∉ μ.run '' Icc u v := by
    rintro s u v hu hv ⟨t, ht, e⟩
    exact A.below_off (under_lowq s A.r0 hρ) ⟨t, ⟨hu.trans ht.1, ht.2.trans hv⟩, e⟩
  have t1 := A.chart_time (x := -1) (by constructor <;> norm_num)
  have t2 := A.chart_time (x := 1) (by constructor <;> norm_num)
  have t12 : θ (-1) < θ 1 := A.chart.mono (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  have fr : ∀ t ∈ Ioo a b, μ.run t ∉ frame r R := fun t ht h => by
    obtain ⟨z, hz, h1, h2⟩ := A.mid t ht
    rw [hz] at h
    refine mem_frame.1 h ⟨h1, h2, ?_⟩
    by_contra hn
    push Not at hn
    have h3 : 0 ≤ z.im := A.above ⟨t, A.time (Ioo_subset_Icc_self ht), hz⟩
    have h4 : z = 0 := Complex.ext hn.2 (le_antisymm hn.1 h3)
    rw [h4, norm_zero] at h1
    exact lt_asymm A.r0 h1
  have cF := frame_closed r R
  obtain ⟨E, kE, pE, fE, dE⟩ := join_arc A.simple A.a0 t1.1 (t1.2.le.trans A.b1) (x := μ.run a) cF (by
      rintro _ ⟨h, t, ht, rfl⟩
      rcases ht.1.eq_or_lt with rfl | h1
      · rfl
      · exact absurd h (fr t ⟨h1, ht.2.trans_lt t1.2⟩))
    ((dom_conn A.r0).image _ OnePoint.continuous_coe.continuousOn) (disjoint_compl_right (a := pt '' dom r R)) ⟨_, q s, rfl⟩ ⟨_, q s.opp, rfl⟩
    (off _ _ _ A.a0 (t1.2.le.trans A.b1)) (off _ _ _ A.a0 (t1.2.le.trans A.b1))
  refine join_arc A.simple (A.a0.trans t2.1.le) t2.2 A.b1 (x := μ.run b)
    (cF.union (isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont μ).mono fun u hu => A.time ⟨hu.1, hu.2.trans t1.2.le⟩)).isClosed) ?_
    kE dE pE fE (off _ _ _ (A.a0.trans t2.1.le) A.b1) (off _ _ _ (A.a0.trans t2.1.le) A.b1)
  rintro _ ⟨h, t, ht, rfl⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · rfl
  rcases h with h | ⟨v, hv, e⟩
  · exact absurd h (fr t ⟨t2.1.trans_le ht.1, h1⟩)
  · have := A.simple (A.time ⟨hv.1, hv.2.trans t1.2.le⟩) (A.time ⟨t2.1.le.trans ht.1, ht.2⟩) e
    exact absurd (hv.2.trans_lt (t12.trans_le ht.1)) (not_lt.2 this.ge)

/-- **From below each wall one reaches a face of the box, in the slit ring, off the crossing.** -/
theorem reach (s : Side) {ρ : ℝ} (hρ : ρ ∈ Ioo r R) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ E, IsPreconnected E ∧ E ⊆ pt '' dom r R ∧ Disjoint E (μ.run '' Icc a b) ∧ pt (under s ρ) ∈ E ∧
      pt (H (door σ)) ∈ E := by
  have cH : Continuous fun z => pt (H z) := OnePoint.continuous_coe.comp H.continuous
  obtain ⟨E, kE, pE, fE, dE⟩ := A.arcs_join s hρ
  have t1 := A.chart_time (x := -1) (by constructor <;> norm_num)
  have t2 := A.chart_time (x := 1) (by constructor <;> norm_num)
  set O : Set Sph := (frame r R ∪ μ.run '' Icc a (θ (-1))) ∪ μ.run '' Icc (θ 1) b with hO
  have comp : ∀ {u v : ℝ}, a ≤ u → v ≤ b → IsClosed (μ.run '' Icc u v) := fun hu hv =>
    (isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont μ).mono fun u hu' => A.time ⟨hu.trans hu'.1, hu'.2.trans hv⟩)).isClosed
  have cO : IsClosed O := ((frame_closed r R).union (comp le_rfl t1.2.le)).union (comp t2.1.le le_rfl)
  obtain ⟨g, cg, g0, g1, gU⟩ := path_off (U := pt ⁻¹' Oᶜ) (cO.isOpen_compl.preimage OnePoint.continuous_coe) kE (fun q hq => by
    have h1 := disjoint_left.1 dE hq
    by_contra hn
    refine h1 (Or.inl (Or.inl ?_))
    rintro ⟨z, hz, rfl⟩
    exact hn ⟨z, h1, rfl⟩) pE fE
  have gd : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ dom r R := fun u hu => by
    by_contra hn
    exact gU u hu (Or.inl (Or.inl (mem_frame.2 hn)))
  have cg' : ContinuousOn (fun u => pt (g u)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn cg
  set Z : Set Sph := μ.run '' Icc a b with hZ
  have cZ : IsClosed Z := comp le_rfl le_rfl
  -- the path meets the crossing
  set S : Set ℝ := Icc 0 1 ∩ (fun u => pt (g u)) ⁻¹' Z with hS
  have cS : IsClosed S := cg'.preimage_isClosed_of_isClosed isClosed_Icc cZ
  have nS : S.Nonempty := by
    by_contra hn
    have hd : Disjoint ((fun u => pt (g u)) '' Icc 0 1) Z := by
      rw [disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ h
      exact hn ⟨u, hu, h⟩
    have h0 : pt (under s ρ) ∈ (fun u => pt (g u)) '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, congrArg pt g0⟩
    have h1 : pt (under s.opp ρ) ∈ (fun u => pt (g u)) '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, congrArg pt g1⟩
    have sub : (fun u => pt (g u)) '' Icc 0 1 ⊆ pt '' dom r R := by
      rintro _ ⟨u, hu, rfl⟩; exact ⟨_, gd u hu, rfl⟩
    cases s
    · exact A.no_way hρ (isPreconnected_Icc.image _ cg') sub hd h1 h0
    · exact A.no_way hρ (isPreconnected_Icc.image _ cg') sub hd h0 h1
  have bS : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
  set u₀ := sInf S with hu₀
  have u₀S : u₀ ∈ S := cS.csInf_mem nS bS
  have early : ∀ u ∈ Ico 0 u₀, pt (g u) ∉ Z := fun u hu h =>
    absurd (csInf_le bS (show u ∈ S from ⟨⟨hu.1, hu.2.le.trans u₀S.1.2⟩, h⟩)) (not_le.2 hu.2)
  have u₀0 : 0 < u₀ := by
    refine lt_of_le_of_ne u₀S.1.1 fun h => ?_
    have h1 := u₀S.2
    rw [← h] at h1
    obtain ⟨t, ht, e⟩ := h1
    have e' : μ.run t = pt (under s ρ) := e.trans (congrArg pt g0)
    exact A.below_off (under_lowq s A.r0 hρ) ⟨t, A.time ht, e'⟩
  -- there it lies in the chart
  obtain ⟨t, ht, e⟩ := u₀S.2
  have e' : μ.run t = pt (g u₀) := e
  have tθ : t ∈ Icc (θ (-1)) (θ 1) := by
    constructor
    · by_contra hn
      exact gU u₀ u₀S.1 (Or.inl (Or.inr ⟨t, ⟨ht.1, (not_le.1 hn).le⟩, e'⟩))
    · by_contra hn
      exact gU u₀ u₀S.1 (Or.inr ⟨t, ⟨(not_le.1 hn).le, ht.2⟩, e'⟩)
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    (A.chart.cont.mono (Icc_subset_Icc (by norm_num) (by norm_num))) tθ
  have hgx : g u₀ = H x := OnePoint.coe_injective (e'.symm.trans (A.chart.on x ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have oN : IsOpen (H '' ball (0 : ℂ) 10) := H.isOpenMap _ isOpen_ball
  have hxN : g u₀ ∈ H '' ball (0 : ℂ) 10 := ⟨x, by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.2 hx).trans_lt (by norm_num), hgx.symm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((cg u₀ u₀S.1).preimage_mem_nhdsWithin (oN.mem_nhds hxN))
  set v := max 0 (u₀ - ε / 2) with hv
  have v0 : 0 ≤ v := le_max_left _ _
  have vu : v < u₀ := max_lt u₀0 (by linarith)
  have v1 : v ∈ Icc (0 : ℝ) 1 := ⟨v0, vu.le.trans u₀S.1.2⟩
  obtain ⟨z, hz, hzv⟩ := hball (show v ∈ ball u₀ ε ∩ Icc 0 1 from ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := le_max_right 0 (u₀ - ε / 2)
    constructor <;> linarith, v1⟩)
  have hz' : z ∈ closedBall (0 : ℂ) 10 := ball_subset_closedBall hz
  have zim : z.im ≠ 0 := by
    intro h
    have h1 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
    have h2 : z.re ∈ Icc (-10 : ℝ) 10 := abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz'))
    refine early v ⟨v0, vu⟩ ⟨θ z.re, Ioo_subset_Icc_self (A.chart_time h2), ?_⟩
    rw [A.chart.on _ h2, ← h1, hzv]
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * z.im := by
    rcases lt_or_gt_of_ne zim with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨W, kW, Wd, dW, pW, hW⟩ := A.half_chart hσ
  have sub : Icc 0 v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl v1.2
  refine ⟨σ, hσ, ((fun u => pt (g u)) '' Icc 0 v) ∪ W, (isPreconnected_Icc.image _ (cg'.mono sub)).union (pt (H z)) ⟨v, ⟨v0, le_rfl⟩, congrArg pt hzv.symm⟩
    (hW z hz' hpos) kW, union_subset ?_ (Wd.trans (image_mono (dom_mono A.r1.le A.R1.le))), Disjoint.union_left ?_
    (dW.mono_right (image_mono fun s hs => A.time hs)), Or.inl ⟨0, ⟨le_rfl, v0⟩, congrArg pt g0⟩, Or.inr pW⟩
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨_, gd u (sub hu), rfl⟩
  · rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩
    exact early u ⟨hu.1, hu.2.trans_lt vu⟩

end Across
end
end IGBlueprint.Lib.N11_4Lrw
