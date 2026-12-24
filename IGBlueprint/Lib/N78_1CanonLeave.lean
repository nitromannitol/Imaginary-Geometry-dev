import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.Lib.N78_1MeansRoot
import IGBlueprint.Lib.N78_1HeldRoot
import IGBlueprint.Lib.N78_1MeansData
import IGBlueprint.Lib.N77_4DeformCurve
import IGBlueprint.Lib.N77_4DeformGap
import IGBlueprint.Lib.N77_4DeformPole
import IGBlueprint.Lib.N77_4DeformSqueeze
import IGBlueprint.Lib.N29_1SideTranslate
import IGBlueprint.Lib.N29_5FinOrd
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N15_7FinGap
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N17_2Window

/-! Node 78.1, a piece of `means_flow`: the canonical record of a chamber is a chamber. The proof is by Penn (P93). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The canonical record is a chamber: the edge heights of the terminal chamber are the segment between the
finishes of the two lifts (of length `fullTurn`), so their middle is on its closure. -/
theorem p93_chart_image {g : SphereMap} {U : Region} {x y : Sph} (h : StripChart g U x y) :
    g '' closure half = closure U := by
  have hb : BijOn g half U := h.1.1.1.2.2.1
  have hc : ContinuousOn g (closure half) := h.1.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine Subset.antisymm ?_ (closure_minimal ?_ (hK.image_of_continuousOn hc).isClosed)
  · rw [← hb.image_eq]; exact hc.image_closure
  · rw [← hb.image_eq]; exact image_mono subset_closure

/-- Every real point lies on the closure of the half-plane. -/
theorem p93_real_cl (t : ℝ) : pt (t : ℂ) ∈ closure half := by
  have hc : Continuous fun δ : ℝ => pt ((t : ℂ) + δ * Complex.I) := by
    show Continuous ((fun z : ℂ => (z : OnePoint ℂ)) ∘ fun δ : ℝ => (t : ℂ) + δ * Complex.I)
    exact OnePoint.continuous_coe.comp (by fun_prop)
  have h1 : Tendsto (fun δ : ℝ => pt ((t : ℂ) + δ * Complex.I)) (𝓝[>] 0) (𝓝 (pt (t : ℂ))) := by
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun δ hδ => ?_)
  exact IGBlueprint.Lib.N17_2Chart.mem_half.2 (by simpa using hδ)

/-- The Möbius map of the half-plane with `0 ↦ a - b⁻¹` and `∞ ↦ a`. -/
def p93_slide (a b : ℝ) : SphereMap := translate (a : ℂ) ∘ exchange ∘ translate (b : ℂ)

theorem p93_slide_real (a b : ℝ) {t : ℝ} (h : t + b ≠ 0) :
    p93_slide a b (realPt t) = realPt (a - (t + b)⁻¹) := by
  show translate (a : ℂ) (exchange (pt ((t : ℂ) + b))) = _
  have h1 : ((t : ℂ) + b) ≠ 0 := by exact_mod_cast h
  rw [IGBlueprint.Lib.N59_2Fin.exchange_of_ne h1]
  exact congrArg pt (by push_cast; ring)

theorem p93_slide_pole (a b : ℝ) : p93_slide a b pole = realPt a := by
  show translate (a : ℂ) (exchange pole) = _
  rw [IGBlueprint.Lib.N59_2Fin.exchange_pole]
  exact congrArg pt (by simp)

theorem p93_slide_cont (a b : ℝ) : Continuous (p93_slide a b) :=
  (IGBlueprint.Lib.N30_2Trace.continuous_translate _).comp
    (IGBlueprint.Lib.N17_2Rev.continuous_exchange.comp (IGBlueprint.Lib.N30_2Trace.continuous_translate _))

theorem p93_slide_inj (a b : ℝ) : Function.Injective (p93_slide a b) :=
  (IGBlueprint.Lib.N5_2L.translate_injective _).comp
    (IGBlueprint.Lib.N7_1C.exchange_injective.comp (IGBlueprint.Lib.N5_2L.translate_injective _))

theorem p93_slide_cl (a b : ℝ) : MapsTo (p93_slide a b) (closure half) (closure half) := fun _ h =>
  IGBlueprint.Lib.N5_2L.translate_closure (by simp)
    (IGBlueprint.Lib.N17_2Raw.mapsTo_exchange (IGBlueprint.Lib.N5_2L.translate_closure (by simp) h))

theorem p93_translate_bij (a : ℝ) : BijOn (translate (a : ℂ)) half half := by
  refine ⟨IGBlueprint.Lib.N5_2L.translate_half (by simp), (IGBlueprint.Lib.N5_2L.translate_injective _).injOn,
    fun z hz => ?_⟩
  refine ⟨translate (-(a : ℂ)) z, IGBlueprint.Lib.N5_2L.translate_half (by simp) hz, ?_⟩
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (by ring)

theorem p93_slide_bij (a b : ℝ) : BijOn (p93_slide a b) half half :=
  (p93_translate_bij a).comp (IGBlueprint.Lib.N15_7Fin.bij_exchange.comp (p93_translate_bij b))

/-- A chart of a region composed with a Möbius map of the half-plane is again a chart. -/
theorem p93_strip_slide {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y) (a : ℝ) {b : ℝ}
    (hb : b ≠ 0) : StripChart (f ∘ p93_slide a b) U (f (realPt (a - b⁻¹))) (f (realPt a)) := by
  obtain ⟨⟨⟨⟨hH, hUr, hbij, hfc, hfd⟩, hfcl⟩, hx, hy⟩, hfi⟩ := hf
  have hcl : ContinuousOn (f ∘ p93_slide a b) (closure half) :=
    hfcl.comp (p93_slide_cont a b).continuousOn (p93_slide_cl a b)
  refine ⟨⟨⟨⟨hH, hUr, hbij.comp (p93_slide_bij a b), hcl.mono subset_closure, fun z hz hne => ?_⟩, hcl⟩, ?_, ?_⟩,
    hfi.comp (p93_slide_inj a b).injOn (p93_slide_cl a b)⟩
  · have hz' : 0 < z.im := IGBlueprint.Lib.N17_2Chart.mem_half.1 hz
    have him : ∀ v : ℂ, 0 < v.im → v + b ≠ 0 := fun v hv h => by
      have := congrArg Complex.im h
      simp at this; linarith
    have hval : ∀ v : ℂ, 0 < v.im → p93_slide a b (pt v) = pt (-(v + b)⁻¹ + a) := fun v hv => by
      show translate (a : ℂ) (exchange (pt (v + b))) = _
      rw [IGBlueprint.Lib.N59_2Fin.exchange_of_ne (him v hv)]; rfl
    have hm : pt (-(z + b)⁻¹ + a) ∈ half := hval z hz' ▸ (p93_slide_bij a b).mapsTo hz
    have hne' : f (pt (-(z + b)⁻¹ + a)) ≠ pole := by rw [← hval z hz']; exact hne
    have h1 := hfd _ hm hne'
    have h2 : DifferentiableAt ℂ (fun v : ℂ => -(v + b)⁻¹ + a) z := by
      have h3 : DifferentiableAt ℂ (fun v : ℂ => v + (b : ℂ)) z := by fun_prop
      exact (h3.fun_inv (him z hz')).fun_neg.add_const _
    refine (h1.comp z h2).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with v hv
    exact congrArg (fun q => value (f q)) (hval v hv)
  · show f (p93_slide a b (pt 0)) = _
    rw [show (pt 0 : Sph) = realPt 0 from congrArg pt Complex.ofReal_zero.symm,
      p93_slide_real a b (by simpa using hb), zero_add]
  · show f (p93_slide a b pole) = _
    rw [p93_slide_pole]

/-- A chart of a region can be moved so that it sends `0` and `∞` to any two distinct boundary points. -/
theorem p93_strip_move {h : SphereMap} {U : Region} {x y p q : Sph} (hf : StripChart h U x y)
    (hp : p ∈ frontier half) (hq : q ∈ frontier half) (hpq : p ≠ q) : ∃ f, StripChart f U (h p) (h q) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, realPt r ≠ p ∧ realPt r ≠ q := by
    have : ({p, q} : Set Sph).Finite := by simp
    obtain ⟨r, hr⟩ := (this.preimage (f := realPt)
      (fun a _ b _ e => Complex.ofReal_injective (OnePoint.coe_injective e))).infinite_compl.nonempty
    exact ⟨r, fun e => hr (Or.inl e), fun e => hr (Or.inr e)⟩
  have get : ∀ v ∈ frontier half, realPt r ≠ v → ∃ t : ℝ, p93_slide r 1 (realPt t) = v := fun v hv hne => by
    rcases IGBlueprint.Lib.N17_2Far.frontier_half_cases hv with rfl | ⟨c, rfl⟩
    · refine ⟨-1, ?_⟩
      show translate (r : ℂ) (exchange (translate ((1 : ℝ) : ℂ) (pt ((-1 : ℝ) : ℂ)))) = pole
      rw [show translate ((1 : ℝ) : ℂ) (pt ((-1 : ℝ) : ℂ)) = pt 0 from congrArg pt (by push_cast; ring),
        IGBlueprint.Lib.N59_2Fin.exchange_zero]
      rfl
    · have h1 : r - c ≠ 0 := fun h => hne (congrArg realPt (by linarith))
      refine ⟨(r - c)⁻¹ - 1, ?_⟩
      rw [p93_slide_real _ _ (by rw [sub_add_cancel]; exact inv_ne_zero h1), sub_add_cancel, inv_inv,
        sub_sub_cancel]
      rfl
  obtain ⟨t, rfl⟩ := get p hp hr.1
  obtain ⟨u, rfl⟩ := get q hq hr.2
  have h1 : u - t ≠ 0 := fun e => hpq (by rw [show u = t by linarith])
  have h2 := p93_strip_slide (p93_strip_slide hf r (b := 1) one_ne_zero) u (inv_ne_zero h1)
  rw [inv_inv, sub_sub_cancel] at h2
  exact ⟨_, h2⟩

/-- A connected part of the set which meets one of its components lies in that component. -/
theorem p93_comp_sub {O U N : Set Sph} (hU : IsComp O U) (hN : IsPreconnected N) (hNO : N ⊆ O)
    (hm : (N ∩ U).Nonempty) : N ⊆ U := by
  obtain ⟨z, -, rfl⟩ := hU
  obtain ⟨w, hwN, hwU⟩ := hm
  rw [connectedComponentIn_eq hwU]
  exact hN.subset_connectedComponentIn hwN hNO

/-- A point of the closure of a component of the strip off a closed set, which is itself in the strip and off
that set, lies in the component. -/
theorem p93_clO {m : ℝ} {K U : Set Sph} (hK : IsClosed K)
    (hU : IsComp (pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ K) U) {z : ℂ} (hz : pt z ∈ closure U)
    (hzs : z.re ∈ Ioo 0 m) (hzK : pt z ∉ K) : pt z ∈ U := by
  have hpc : Continuous pt := OnePoint.continuous_coe
  have hW : IsOpen ({w : ℂ | w.re ∈ Ioo 0 m} ∩ pt ⁻¹' Kᶜ) :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (hK.isOpen_compl.preimage hpc)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW z ⟨hzs, hzK⟩
  have hsub : pt '' Metric.ball z r ⊆ U := by
    refine p93_comp_sub hU ((convex_ball z r).isPreconnected.image _ hpc.continuousOn) ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, (hball hw).1, rfl⟩, (hball hw).2⟩
    · obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hz _ (OnePoint.isOpenMap_coe _ Metric.isOpen_ball)
        ⟨z, Metric.mem_ball_self hr, rfl⟩
      exact ⟨v, hv1, hv2⟩
  exact hsub ⟨z, Metric.mem_ball_self hr, rfl⟩

/-- Beside a point of the outer edge off the walls a chamber covers a half-disk, so the heights of the chamber on
the edge contain a neighbourhood of the height of that point. -/
theorem p93_edge_open {m : ℝ} (hm : 0 < m) {K U : Set Sph} (hK : IsClosed K)
    (hU : IsComp (pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ K) U) {y : ℝ}
    (hy : pt ((m : ℂ) + y * Complex.I) ∈ closure U) (hyK : pt ((m : ℂ) + y * Complex.I) ∉ K) :
    ∃ ε > 0, ∀ y' : ℝ, |y' - y| < ε → pt ((m : ℂ) + y' * Complex.I) ∈ closure U := by
  set z0 : ℂ := (m : ℂ) + y * Complex.I with hz0
  have hpc : Continuous pt := OnePoint.continuous_coe
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage hpc) z0 hyK
  set r' := min r m with hr'
  have hr'0 : 0 < r' := lt_min hr hm
  have hr'r : r' ≤ r := min_le_left _ _
  set N0 : Set ℂ := Metric.ball z0 r' ∩ {z | z.re < m} with hN0
  have hUO : U ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} := by
    obtain ⟨w, -, e⟩ := hU
    rw [e]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hNO : pt '' N0 ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ K := by
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hd : ‖z - z0‖ < r' := by rw [← dist_eq_norm]; exact hz1
    have e : (z - z0).re = z.re - m := by simp [hz0]
    have hre : |z.re - m| < r' := by rw [← e]; exact (Complex.abs_re_le_norm _).trans_lt hd
    rw [abs_lt] at hre
    have hr'm : r' ≤ m := min_le_right _ _
    refine ⟨⟨z, ⟨by linarith [hre.1], hz2⟩, rfl⟩, hball ?_⟩
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le hz1 hr'r
  have hNpc : IsPreconnected (pt '' N0) :=
    ((convex_ball z0 r').inter (convex_halfSpace_re_lt m)).isPreconnected.image _ hpc.continuousOn
  have hNU : pt '' N0 ⊆ U := by
    refine p93_comp_sub hU hNpc hNO ?_
    obtain ⟨v, ⟨z, hz, rfl⟩, hvU⟩ := mem_closure_iff.1 hy _
      (OnePoint.isOpenMap_coe _ Metric.isOpen_ball) ⟨z0, Metric.mem_ball_self hr'0, rfl⟩
    obtain ⟨w, hw, e⟩ := hUO hvU
    have e' : w = z := OnePoint.coe_injective e
    exact ⟨_, ⟨z, ⟨hz, by rw [← e']; exact hw.2⟩, rfl⟩, hvU⟩
  refine ⟨r' / 2, by linarith, fun y' hy' => ?_⟩
  have hcl : (m : ℂ) + y' * Complex.I ∈ closure N0 := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ := min ε (r' / 4) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; exact half_pos (lt_min hε (by linarith))
    have hδε : δ < ε := by have := min_le_left ε (r' / 4); rw [hδ]; linarith
    have hδr : δ ≤ r' / 8 := by have := min_le_right ε (r' / 4); rw [hδ]; linarith
    refine ⟨(m : ℂ) + y' * Complex.I - (δ : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have e1 : ((m : ℂ) + y' * Complex.I - (δ : ℂ) - z0).re = -δ := by simp [hz0]
      have e2 : ((m : ℂ) + y' * Complex.I - (δ : ℂ) - z0).im = y' - y := by simp [hz0]
      have := Complex.norm_le_abs_re_add_abs_im ((m : ℂ) + y' * Complex.I - (δ : ℂ) - z0)
      rw [e1, e2, abs_neg, abs_of_pos hδ0] at this
      linarith
    · show ((m : ℂ) + y' * Complex.I - (δ : ℂ)).re < m
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      linarith
    · rw [dist_eq_norm, sub_sub_cancel]
      simpa [abs_of_pos hδ0] using hδε
  exact closure_mono hNU (map_mem_closure hpc hcl (mapsTo_image pt N0))

/-- `0` and `∞` are boundary points of the half-plane. -/
theorem p93_frontier_pts : (pt 0 : Sph) ∈ frontier half ∧ pole ∈ frontier half := by
  have h0 : (pt 0 : Sph) ∈ closure half := Complex.ofReal_zero ▸ p93_real_cl 0
  rw [IGBlueprint.Lib.N17_2Far.isOpen_half.frontier_eq]
  refine ⟨⟨h0, fun h => ?_⟩, ⟨?_, ?_⟩⟩
  · have := IGBlueprint.Lib.N17_2Chart.mem_half.1 h
    simp at this
  · rw [← IGBlueprint.Lib.N59_2Fin.exchange_zero]
    exact IGBlueprint.Lib.N17_2Raw.mapsTo_exchange h0
  · rintro ⟨z, -, e⟩
    exact OnePoint.coe_ne_infty z e

/-- A chamber cannot touch the outer edge at a single isolated point of the end of an arc: the boundary of the
chamber near that point would run along the arc on both sides of it, against the injectivity of a chart. -/
theorem p93_bank {m p : ℝ} (hm : 0 < m) {K U : Set Sph} (hK : IsClosed K)
    (hU : IsComp (pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ K) U) {g : SphereMap} {x y : Sph}
    (hg : StripChart g U x y) (hg0 : g (pt 0) = pt ((m : ℂ) + p * Complex.I))
    {γ : ℝ → ℂ} (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγ1 : γ 1 = (m : ℂ) + p * Complex.I) {ε : ℝ} (hε : 0 < ε) (hεm : ε ≤ m)
    (hnear : ∀ z : ℂ, ‖z - ((m : ℂ) + p * Complex.I)‖ < ε → pt z ∈ K → ∃ t ∈ Icc (0 : ℝ) 1, z = γ t)
    (hiso : ∀ y : ℝ, |y - p| < ε → pt ((m : ℂ) + y * Complex.I) ∈ closure U → y = p) : False := by
  set z0 : ℂ := (m : ℂ) + p * Complex.I with hz0
  have hpc : Continuous pt := OnePoint.continuous_coe
  set φ : ℝ → Sph := fun t => g (pt (t : ℂ)) with hφ
  have hφc : Continuous φ :=
    hg.1.1.2.comp_continuous (hpc.comp Complex.continuous_ofReal) p93_real_cl
  have hφ0 : φ 0 = pt z0 := by
    show g (pt ((0 : ℝ) : ℂ)) = _
    rw [Complex.ofReal_zero]
    exact hg0
  have hφi : ∀ s t, φ s = φ t → s = t := fun s t e =>
    Complex.ofReal_injective (OnePoint.coe_injective (hg.2 (p93_real_cl s) (p93_real_cl t) e))
  have hφU : ∀ t, φ t ∉ U := by
    intro t ht
    rw [← hg.1.1.1.2.2.1.image_eq] at ht
    obtain ⟨w, hw, e⟩ := ht
    have := hg.2 (subset_closure hw) (p93_real_cl t) e
    rw [this] at hw
    have := IGBlueprint.Lib.N17_2Chart.mem_half.1 hw
    simp at this
  have hφcl : ∀ t, φ t ∈ closure U := fun t => by
    rw [← p93_chart_image hg]
    exact ⟨_, p93_real_cl t, rfl⟩
  have hUO : U ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} := by
    obtain ⟨w, -, e⟩ := hU
    rw [e]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hre : ∀ z : ℂ, pt z ∈ closure U → z.re ∈ Icc 0 m := by
    intro z hz
    have c := closure_mono hUO hz
    have : z ∈ closure {z : ℂ | z.re ∈ Ioo 0 m} := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact c
    have e : {z : ℂ | z.re ∈ Ioo 0 m} = Complex.re ⁻¹' Ioo 0 m := rfl
    rwa [e, Complex.closure_preimage_re, closure_Ioo hm.ne] at this
  -- near `0` the values of the chart on the real line are close to the point
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ > 0, ∀ t : ℝ, dist t 0 < δ → φ t ∈ pt '' Metric.ball z0 ε := by
    have ho : IsOpen (pt '' Metric.ball z0 ε) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
    have hmem : φ 0 ∈ pt '' Metric.ball z0 ε := by
      rw [hφ0]
      exact ⟨z0, Metric.mem_ball_self hε, rfl⟩
    exact Metric.eventually_nhds_iff.1 ((hφc.tendsto 0).eventually (ho.mem_nhds hmem))
  -- so they lie on the arc, before its end
  have onArc : ∀ t : ℝ, |t| < δ → t ≠ 0 → ∃ s ∈ Ico (0 : ℝ) 1, φ t = pt (γ s) := by
    intro t ht t0
    obtain ⟨z, hz, e⟩ := hδb t (by rwa [Real.dist_eq, sub_zero])
    have hz' : ‖z - z0‖ < ε := by rw [← dist_eq_norm]; exact hz
    have hcl : pt z ∈ closure U := by rw [e]; exact hφcl t
    have hne0 : z ≠ z0 := fun h => t0 (hφi t 0 (by rw [← e, h, hφ0]))
    have hrm : |z.re - m| < ε := by
      have h1 : (z - z0).re = z.re - m := by simp [hz0]
      rw [← h1]
      exact (Complex.abs_re_le_norm _).trans_lt hz'
    by_cases hK' : pt z ∈ K
    · obtain ⟨s, hs, rfl⟩ := hnear z hz' hK'
      refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h1 => hne0 ?_⟩, e.symm⟩
      rw [h1, hγ1]
    · exfalso
      obtain ⟨h0, h1⟩ := hre z hcl
      rcases h1.lt_or_eq with h1 | h1
      · rcases h0.lt_or_eq with h0 | h0
        · exact hφU t (by rw [← e]; exact p93_clO hK hU hcl ⟨h0, h1⟩ hK')
        · rw [← h0, abs_lt] at hrm
          linarith [hrm.1]
      · have hz2 : z = (m : ℂ) + (z.im : ℂ) * Complex.I := Complex.ext (by simp [h1]) (by simp)
        have him : |z.im - p| < ε := by
          have h2 : (z - z0).im = z.im - p := by simp [hz0]
          rw [← h2]
          exact (Complex.abs_im_le_norm _).trans_lt hz'
        have := hiso z.im him (by rw [← hz2]; exact hcl)
        exact hne0 (by rw [hz2, this])
  -- the arc is a closed embedding of the interval
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  set Γ : Icc (0 : ℝ) 1 → Sph := fun s => pt (γ s) with hΓ
  have hΓc : Continuous Γ := hpc.comp hγc.restrict
  have hΓi : Function.Injective Γ := fun a b e =>
    Subtype.ext (hγi a.2 b.2 (OnePoint.coe_injective e))
  have hemb : Topology.IsClosedEmbedding Γ := hΓc.isClosedEmbedding hΓi
  -- on each side of `0` the chart covers a final piece of the arc
  have tail : ∀ I0 : Set ℝ, IsPreconnected I0 → I0 ⊆ {t | |t| < δ ∧ t ≠ 0} →
      (∀ η > 0, ∃ t ∈ I0, |t| < η) → ∃ a < 1, ∀ s, a < s → s < 1 → ∃ t ∈ I0, φ t = pt (γ s) := by
    intro I0 hI0 hsub hacc
    set T : Set ℝ := Subtype.val '' (Γ ⁻¹' (φ '' I0)) with hT
    have hJ : φ '' I0 ⊆ range Γ := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, e⟩ := onArc t (hsub ht).1 (hsub ht).2
      exact ⟨⟨s, Ico_subset_Icc_self hs⟩, e.symm⟩
    have hTc : IsPreconnected T := by
      have h1 : IsPreconnected (Γ ⁻¹' (φ '' I0)) := by
        rw [← hemb.isInducing.isPreconnected_image, image_preimage_eq_of_subset hJ]
        exact hI0.image _ hφc.continuousOn
      exact h1.image _ continuous_subtype_val.continuousOn
    have memT : ∀ t ∈ I0, ∀ s ∈ Icc (0 : ℝ) 1, φ t = pt (γ s) → s ∈ T := fun t ht s hs e =>
      ⟨⟨s, hs⟩, ⟨t, ht, e⟩, rfl⟩
    have outT : ∀ s ∈ T, ∃ t ∈ I0, φ t = pt (γ s) := by
      rintro _ ⟨⟨s, hs⟩, ⟨t, ht, e⟩, rfl⟩
      exact ⟨t, ht, e⟩
    obtain ⟨t0, ht0, -⟩ := hacc 1 one_pos
    obtain ⟨a, ha, ea⟩ := onArc t0 (hsub ht0).1 (hsub ht0).2
    refine ⟨a, ha.2, fun s has hs1 => outT s ?_⟩
    have hKc : IsCompact ((fun u => pt (γ u)) '' Icc 0 s) :=
      isCompact_Icc.image_of_continuousOn
        (hpc.comp_continuousOn (hγc.mono (Icc_subset_Icc_right hs1.le)))
    have hnot : pt z0 ∉ (fun u => pt (γ u)) '' Icc 0 s := by
      rintro ⟨u, hu, e⟩
      have : u = 1 := hγi ⟨hu.1, hu.2.trans hs1.le⟩ ⟨zero_le_one, le_rfl⟩
        (by rw [hγ1]; exact OnePoint.coe_injective e)
      linarith [hu.2]
    obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 ((hφc.tendsto 0).eventually
      (hKc.isClosed.isOpen_compl.mem_nhds (by rw [hφ0]; exact hnot)))
    obtain ⟨t, ht, htη⟩ := hacc η hη
    obtain ⟨s', hs', e'⟩ := onArc t (hsub ht).1 (hsub ht).2
    have hs's : s < s' := by
      by_contra hle
      exact hηb (by rwa [Real.dist_eq, sub_zero]) ⟨s', ⟨hs'.1, not_lt.1 hle⟩, e'.symm⟩
    exact hTc.Icc_subset (memT t0 ht0 a (Ico_subset_Icc_self ha) ea)
      (memT t ht s' (Ico_subset_Icc_self hs') e') ⟨has.le, hs's.le⟩
  obtain ⟨a1, ha1, h1⟩ := tail (Ioo 0 δ) isPreconnected_Ioo
    (fun t ht => ⟨by rw [abs_of_pos ht.1]; exact ht.2, ht.1.ne'⟩)
    (fun η hη => by
      have hmin : 0 < min η δ := lt_min hη hδ
      refine ⟨min η δ / 2, ⟨by linarith, by linarith [min_le_right η δ]⟩, ?_⟩
      rw [abs_of_pos (by linarith)]
      linarith [min_le_left η δ])
  obtain ⟨a2, ha2, h2⟩ := tail (Ioo (-δ) 0) isPreconnected_Ioo
    (fun t ht => ⟨by rw [abs_of_neg ht.2]; linarith [ht.1], ht.2.ne⟩)
    (fun η hη => by
      have hmin : 0 < min η δ := lt_min hη hδ
      refine ⟨-(min η δ / 2), ⟨by linarith [min_le_right η δ], by linarith⟩, ?_⟩
      rw [abs_of_neg (by linarith)]
      linarith [min_le_left η δ])
  have hmx : max a1 a2 < 1 := max_lt ha1 ha2
  obtain ⟨t1, ht1, e1⟩ := h1 ((max a1 a2 + 1) / 2) (by linarith [le_max_left a1 a2]) (by linarith)
  obtain ⟨t2, ht2, e2⟩ := h2 ((max a1 a2 + 1) / 2) (by linarith [le_max_right a1 a2]) (by linarith)
  have := hφi t1 t2 (e1.trans e2.symm)
  linarith [ht1.1, ht2.2]

/-- The heights on the outer edge of a chamber between an arc ending at height `p` and a wall meeting the edge
only at height `q` form a closed interval or a point; in particular their middle is one of them. -/
theorem p93_middle {m p q : ℝ} (hm : 0 < m) (hpq : p < q) {B C U : Set Sph} (hB : IsClosed B)
    (hC : IsClosed C) (hU : IsComp (pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ (B ∪ C)) U) {x y : Sph}
    {h : SphereMap} (hch : StripChart h U x y)
    {γ : ℝ → ℂ} (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγ1 : γ 1 = (m : ℂ) + p * Complex.I) (hγre : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).re = m → t = 1)
    (hBsub : ∀ w ∈ B, (∃ z : ℂ, w = pt z ∧ z.re = 0) ∨ ∃ t ∈ Icc (0 : ℝ) 1, w = pt (γ t))
    (hCe : ∀ y : ℝ, pt ((m : ℂ) + y * Complex.I) ∈ C → y = q)
    (hS : ∀ y : ℝ, pt ((m : ℂ) + y * Complex.I) ∈ closure U → y ∈ Icc p q)
    (hne : ∃ y : ℝ, pt ((m : ℂ) + y * Complex.I) ∈ closure U) :
    (sInf {y : ℝ | pt ((m : ℂ) + y * Complex.I) ∈ closure U} +
      sSup {y : ℝ | pt ((m : ℂ) + y * Complex.I) ∈ closure U}) / 2 ∈
      {y : ℝ | pt ((m : ℂ) + y * Complex.I) ∈ closure U} := by
  set S := {y : ℝ | pt ((m : ℂ) + y * Complex.I) ∈ closure U} with hSd
  have hpc : Continuous pt := OnePoint.continuous_coe
  have hf : Continuous fun y : ℝ => pt ((m : ℂ) + y * Complex.I) := by
    show Continuous (pt ∘ fun y : ℝ => (m : ℂ) + y * Complex.I)
    exact hpc.comp (by fun_prop)
  have hSc : IsClosed S := isClosed_closure.preimage hf
  have offB : ∀ y : ℝ, pt ((m : ℂ) + y * Complex.I) ∈ B → y = p := by
    intro y hy
    rcases hBsub _ hy with ⟨z, e, hz⟩ | ⟨t, ht, e⟩
    · have := congrArg Complex.re (OnePoint.coe_injective e)
      simp at this
      linarith
    · have e' := OnePoint.coe_injective e
      have h1 : t = 1 := hγre t ht (by rw [← e']; simp)
      rw [h1, hγ1] at e'
      have := congrArg Complex.im e'
      simpa using this
  have hopen : IsOpen (S ∩ Ioo p q) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyS, hyI⟩
    have hK : pt ((m : ℂ) + y * Complex.I) ∉ B ∪ C := by
      rintro (h1 | h1)
      · exact hyI.1.ne' (offB y h1)
      · exact hyI.2.ne (hCe y h1)
    obtain ⟨ε, hε, hεS⟩ := p93_edge_open hm (hB.union hC) hU hyS hK
    have : Ioo (y - ε) (y + ε) ∩ Ioo p q ⊆ S ∩ Ioo p q := fun y' hy' =>
      ⟨hεS y' (abs_sub_lt_iff.2 ⟨by linarith [hy'.1.2], by linarith [hy'.1.1]⟩), hy'.2⟩
    exact Filter.mem_of_superset
      (inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds hyI.1 hyI.2)) this
  by_cases hmid : (S ∩ Ioo p q).Nonempty
  · obtain ⟨y0, hy0⟩ := hmid
    have hsub : Ioo p q ⊆ S ∩ Ioo p q := by
      refine isPreconnected_Ioo.subset_of_closure_inter_subset hopen ⟨y0, hy0.2, hy0⟩ ?_
      rintro y ⟨h1, h2⟩
      exact ⟨closure_minimal inter_subset_left hSc h1, h2⟩
    have hSeq : S = Icc p q := by
      refine Subset.antisymm (fun y hy => hS y hy) ?_
      rw [← closure_Ioo hpq.ne]
      exact closure_minimal (hsub.trans inter_subset_left) hSc
    rw [hSeq, csInf_Icc hpq.le, csSup_Icc hpq.le]
    constructor <;> linarith
  · have hpS : p ∉ S := by
      intro hpS
      have hcl : pt ((m : ℂ) + p * Complex.I) ∈ closure U := hpS
      rw [← p93_chart_image hch] at hcl
      obtain ⟨b, hb, hbe⟩ := hcl
      have hUO : U ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} := by
        obtain ⟨w, -, e⟩ := hU
        rw [e]
        exact (connectedComponentIn_subset _ _).trans sdiff_subset
      have hbf : b ∈ frontier half := by
        rw [IGBlueprint.Lib.N17_2Far.isOpen_half.frontier_eq]
        refine ⟨hb, fun hbi => ?_⟩
        obtain ⟨w, hw, e⟩ := hUO (hch.1.1.1.2.2.1.mapsTo hbi)
        rw [hbe] at e
        have := congrArg Complex.re (OnePoint.coe_injective e)
        simp at this
        exact hw.2.ne this
      obtain ⟨g, x', y', hg, hg0⟩ : ∃ (g : SphereMap) (x' y' : Sph), StripChart g U x' y' ∧
          g (pt 0) = pt ((m : ℂ) + p * Complex.I) := by
        by_cases hbp : b = pole
        · obtain ⟨f, hf⟩ := p93_strip_move hch hbf p93_frontier_pts.1
            (fun e => OnePoint.coe_ne_infty 0 (e.symm.trans hbp))
          exact ⟨f, _, _, hf, hf.1.2.1.trans hbe⟩
        · obtain ⟨f, hf⟩ := p93_strip_move hch hbf p93_frontier_pts.2 hbp
          exact ⟨f, _, _, hf, hf.1.2.1.trans hbe⟩
      have hz0C : pt ((m : ℂ) + p * Complex.I) ∉ C := fun h1 => hpq.ne (hCe p h1)
      obtain ⟨r, hr, hball⟩ :=
        Metric.isOpen_iff.1 (hC.isOpen_compl.preimage hpc) ((m : ℂ) + p * Complex.I) hz0C
      set ε := min (min r m) (q - p) with hεd
      have hε : 0 < ε := lt_min (lt_min hr hm) (by linarith)
      have hεr : ε ≤ r := (min_le_left _ _).trans (min_le_left _ _)
      have hεm : ε ≤ m := (min_le_left _ _).trans (min_le_right _ _)
      have hεq : ε ≤ q - p := min_le_right _ _
      refine p93_bank hm (hB.union hC) hU hg hg0 hγc hγi hγ1 hε hεm ?_ ?_
      · intro z hz hzK
        rcases hzK with h1 | h1
        · rcases hBsub _ h1 with ⟨z', e, hz'⟩ | ⟨t, ht, e⟩
          · exfalso
            have e' : z = z' := OnePoint.coe_injective e
            have h2 : (z - ((m : ℂ) + p * Complex.I)).re = z.re - m := by simp
            have := (Complex.abs_re_le_norm (z - ((m : ℂ) + p * Complex.I))).trans_lt hz
            rw [h2, e', hz', abs_lt] at this
            linarith [this.1]
          · exact ⟨t, ht, OnePoint.coe_injective e⟩
        · exact absurd h1 (hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith))
      · intro y hy hyS
        have h1 := hS y hyS
        by_contra hyp
        rcases h1.1.lt_or_eq with h2 | h2
        · rcases h1.2.lt_or_eq with h3 | h3
          · exact hmid ⟨y, hyS, h2, h3⟩
          · rw [abs_lt] at hy
            linarith [hy.2]
        · exact hyp h2.symm
    have allq : ∀ y ∈ S, y = q := by
      intro y hy
      have h1 := hS y hy
      rcases h1.1.lt_or_eq with h2 | h2
      · rcases h1.2.lt_or_eq with h3 | h3
        · exact absurd ⟨y, hy, h2, h3⟩ hmid
        · exact h3
      · exact absurd (by rw [h2]; exact hy) hpS
    obtain ⟨y0, hy0⟩ := hne
    have hSq : S = {q} := by
      ext y
      constructor
      · exact allq y
      · rintro rfl
        have := allq y0 hy0
        rw [← this]
        exact hy0
    rw [hSq, csInf_singleton, csSup_singleton]
    show (q + q) / 2 = q
    ring

/-- A held path of the strip which starts at the point of height `σ` of the left edge. -/
structure p93Path (m σ : ℝ) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt ((σ : ℂ) * Complex.I)
  finish : c.finish ∈ pt '' {z : ℂ | z.re = m}
  cl : c.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m})
  first : c.firstTime (pt '' {z : ℂ | z.re = m}) = 1
  finite : pole ∉ c.trace

/-- The lift of a held path by `k` turns. -/
def p93_lift (c : Curve) (k : ℤ) (t : ℝ) : ℂ :=
  IGBlueprint.Lib.N77_4.uc c t + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I

/-- The number of turns of the lower lift bounding the gap. -/
def p93_k0 (s : Bool) : ℤ := if s then 0 else -1

theorem p93_lift_re (c : Curve) (k : ℤ) (t : ℝ) :
    (p93_lift c k t).re = (IGBlueprint.Lib.N77_4.uc c t).re := by
  simp [p93_lift]

theorem p93_lift_im (c : Curve) (k : ℤ) (t : ℝ) :
    (p93_lift c (k + 1) t).im = (p93_lift c k t).im + 2 * Real.pi := by
  simp only [p93_lift, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  push_cast
  ring

theorem p93_cross {m σ : ℝ} {c : Curve} (hm : 0 < m) (h : p93Path m σ c) :
    IGBlueprint.Lib.N77_4.Cross m σ (IGBlueprint.Lib.N77_4.uc c) :=
  IGBlueprint.Lib.N77_4.cross_uc hm h.simple h.finite h.start h.finish h.cl

theorem p93_liftCross {m σ : ℝ} {c : Curve} (hm : 0 < m) (h : p93Path m σ c) (k : ℤ) :
    IGBlueprint.Lib.N77_4.Cross m (σ + 2 * Real.pi * k) (p93_lift c k) := by
  have P := p93_cross hm h
  refine
    { cont := P.cont.add continuousOn_const
      inj := fun s hs t ht e => P.inj hs ht (add_right_cancel e)
      zero := ?_
      re := fun t ht => by rw [p93_lift_re]; exact P.re t ht
      one := by rw [p93_lift_re]; exact P.one }
  show IGBlueprint.Lib.N77_4.uc c 0 + _ = _
  rw [P.zero]
  push_cast
  ring

/-- A held path meets the outer edge only at its end. -/
theorem p93_first {m σ : ℝ} {c : Curve} (h : p93Path m σ c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hre : (IGBlueprint.Lib.N77_4.uc c t).re = m) : t = 1 := by
  have mem : c.run t ∈ pt '' {z : ℂ | z.re = m} := by
    rw [IGBlueprint.Lib.N77_4.run_eq_pt h.finite ht]
    exact ⟨_, hre, rfl⟩
  have : c.firstTime (pt '' {z : ℂ | z.re = m}) ≤ t :=
    csInf_le ⟨0, by
      rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1⟩ (Or.inr ⟨ht, mem⟩)
  rw [h.first] at this
  exact le_antisymm ht.2 this

/-- A member of an ordered pair is a held path. -/
theorem p93_held (I : AnnularCut) (A A' : Curve) (second : Bool)
    (hA : I.ordered (if second then (A, A') else (A', A))) : ∃ σ, p93Path I.modulus σ A := by
  have poles : pole ∉ (if second then (A, A') else (A', A)).1.trace ∧
      pole ∉ (if second then (A, A') else (A', A)).2.trace :=
    IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(hA.1 false).1, (hA.1 false).2.1, (hA.1 false).2.2.1, (hA.1 false).2.2.2.1⟩
      ⟨(hA.1 true).1, (hA.1 true).2.1, (hA.1 true).2.2.1, (hA.1 true).2.2.2.1⟩
      (fun j => ⟨(hA.2.2 j).1, (hA.2.2 j).2.1⟩)
  have mk : ∀ (Y : Curve) (e : Bool),
      (Y = if e then (if second then (A, A') else (A', A)).2 else (if second then (A, A') else (A', A)).1) →
      pole ∉ Y.trace → p93Path I.modulus (if e then I.force else I.driver) Y := by
    intro Y e hY hp
    have q := hA.1 e
    rw [← hY] at q
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := q
    exact ⟨q1, q2, q3, q4, q5, hp⟩
  cases second
  · exact ⟨_, mk A true rfl poles.2⟩
  · exact ⟨_, mk A false rfl poles.1⟩

/-- The closures of the two sides of a line which leaves the strip once, on the far edge. -/
theorem p93_edge_sides {β : ℝ → ℂ} (L : IGBlueprint.Lib.N29_1.ProperLine β) {m c M : ℝ} (one : (β 1).re = m)
    (only : ∀ t, (β t).re = m → t = 1) (high : ∀ z : ℂ, c + M < z.im → z ∈ IGBlueprint.Lib.N29_1.upSet β)
    (low : ∀ z : ℂ, z.im < c - M → z ∈ IGBlueprint.Lib.N29_1.downSet β) (y : ℂ) (hy : y.re = m) :
    (y ∈ closure (IGBlueprint.Lib.N29_1.upSet β) → (β 1).im ≤ y.im) ∧
      (y ∈ closure (IGBlueprint.Lib.N29_1.downSet β) → y.im ≤ (β 1).im) := by
  have S := L.sides
  have cov := S.2.2.2.1
  have up : ∀ z : ℂ, z.re = m → (β 1).im < z.im → z ∈ IGBlueprint.Lib.N29_1.upSet β := by
    intro z hz h
    set R : Set ℂ := {w | w.re = m} ∩ {w | z.im ≤ w.im} with hR
    have pc : IsPreconnected R :=
      ((convex_hyperplane (𝕜 := ℝ) Complex.reLm.isLinear m).inter (convex_halfSpace_im_ge z.im)).isPreconnected
    have sub : R ⊆ IGBlueprint.Lib.N29_1.upSet β ∪ IGBlueprint.Lib.N29_1.downSet β := by
      rw [cov]
      rintro w ⟨w1, w2⟩ ⟨t, rfl⟩
      have := only t w1
      have w2' : z.im ≤ (β t).im := w2
      rw [this] at w2'
      linarith
    refine pc.subset_left_of_subset_union S.1 S.2.1 S.2.2.1 sub ?_ ⟨hz, le_refl z.im⟩
    set h0 : ℝ := max z.im (c + M + 1) with e
    refine ⟨⟨m, h0⟩, ⟨rfl, show z.im ≤ h0 from le_max_left _ _⟩, high _ ?_⟩
    have : c + M + 1 ≤ h0 := le_max_right _ _
    show c + M < h0
    linarith
  have dn : ∀ z : ℂ, z.re = m → z.im < (β 1).im → z ∈ IGBlueprint.Lib.N29_1.downSet β := by
    intro z hz h
    set R : Set ℂ := {w | w.re = m} ∩ {w | w.im ≤ z.im} with hR
    have pc : IsPreconnected R :=
      ((convex_hyperplane (𝕜 := ℝ) Complex.reLm.isLinear m).inter (convex_halfSpace_im_le z.im)).isPreconnected
    have sub : R ⊆ IGBlueprint.Lib.N29_1.downSet β ∪ IGBlueprint.Lib.N29_1.upSet β := by
      rw [union_comm, cov]
      rintro w ⟨w1, w2⟩ ⟨t, rfl⟩
      have := only t w1
      have w2' : (β t).im ≤ z.im := w2
      rw [this] at w2'
      linarith
    refine pc.subset_left_of_subset_union S.2.1 S.1 S.2.2.1.symm sub ?_ ⟨hz, le_refl z.im⟩
    set h0 : ℝ := min z.im (c - M - 1) with e
    refine ⟨⟨m, h0⟩, ⟨rfl, show h0 ≤ z.im from min_le_left _ _⟩, low _ ?_⟩
    have : h0 ≤ c - M - 1 := min_le_right _ _
    show h0 < c - M
    linarith
  constructor
  · intro h
    by_contra hn
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h _ S.2.1 (dn y hy (not_le.1 hn))
    exact Set.disjoint_left.1 S.2.2.1 w2 w1
  · intro h
    by_contra hn
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h _ S.1 (up y hy (not_le.1 hn))
    exact Set.disjoint_left.1 S.2.2.1 w1 w2

/-- A point of the outer edge on the closure of the gap of a held path lies between the ends of the two lifts
bounding the gap. -/
theorem p93_heights (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) {σ : ℝ}
    (HA : p93Path I.modulus σ A) {y : ℝ}
    (hy : (I.modulus : ℂ) + y * Complex.I ∈ closure (I.gap A second)) :
    (p93_lift A (p93_k0 second) 1).im ≤ y ∧ y ≤ (p93_lift A (p93_k0 second + 1) 1).im := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have C := p93_cross hm HA
  have pos : ∀ k : ℤ,
      ((I.extendedLine A).translate k).pos = IGBlueprint.Lib.N77_4.extPath (p93_lift A k) := by
    intro k
    have e : (I.extendedLine A).pos = IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc A) :=
      IGBlueprint.Lib.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ A
    funext t
    show deck k ((I.extendedLine A).pos t) = _
    rw [e]
    simp only [deck, IGBlueprint.Lib.N77_4.extPath, p93_lift, fullTurn]
    push_cast
    ring
  set P : ℤ → ℝ → ℂ := fun k => IGBlueprint.Lib.N77_4.extPath (p93_lift A k) with hP
  have L : ∀ k, IGBlueprint.Lib.N29_1.ProperLine (P k) := fun k => (p93_liftCross hm HA k).properLine hm
  -- a bound on the heights of the held path
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k t, |(P k t).im - 2 * Real.pi * k| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn C.cont
    have b : ∀ u ∈ Icc (0 : ℝ) 1, |(IGBlueprint.Lib.N77_4.uc A u).im| ≤ M :=
      fun u hu => (Complex.abs_im_le_norm _).trans (hM u hu)
    refine ⟨M, fun k t => ?_⟩
    have key : ∃ u ∈ Icc (0 : ℝ) 1, (P k t).im = (IGBlueprint.Lib.N77_4.uc A u).im + 2 * Real.pi * k := by
      simp only [hP]
      rcases le_total t 0 with h0 | h0
      · exact ⟨0, left_mem_Icc.2 zero_le_one, by
          rw [IGBlueprint.Lib.N77_4.extPath_left _ h0]; simp [p93_lift]⟩
      rcases le_total 1 t with h1 | h1
      · exact ⟨1, right_mem_Icc.2 zero_le_one, by
          rw [IGBlueprint.Lib.N77_4.extPath_right _ h1]; simp [p93_lift]⟩
      exact ⟨t, ⟨h0, h1⟩, by
        rw [IGBlueprint.Lib.N77_4.extPath_mid _ ⟨h0, h1⟩]; simp [p93_lift]⟩
    obtain ⟨u, hu, e⟩ := key
    rw [e, add_sub_cancel_right]
    exact b u hu
  have high : ∀ (k : ℤ) (z : ℂ), 2 * Real.pi * k + M < z.im → z ∈ IGBlueprint.Lib.N29_1.upSet (P k) := by
    intro k z hz
    have sub : {w : ℂ | z.im ≤ w.im} ⊆ (range (P k))ᶜ := by
      rintro w hw ⟨t, rfl⟩
      have := (abs_le.1 (hM k t)).2
      have hw' : z.im ≤ (P k t).im := hw
      linarith
    have pc : IsPreconnected {w : ℂ | z.im ≤ w.im} := (convex_halfSpace_im_ge z.im).isPreconnected
    refine eventually_atTop.2 ⟨z.im, fun y hy => ?_⟩
    exact pc.subset_connectedComponentIn (show (y : ℂ) * Complex.I ∈ {w : ℂ | z.im ≤ w.im} by simpa using hy)
      sub (show z ∈ {w : ℂ | z.im ≤ w.im} from le_refl z.im)
  have low : ∀ (k : ℤ) (z : ℂ), z.im < 2 * Real.pi * k - M → z ∈ IGBlueprint.Lib.N29_1.downSet (P k) := by
    intro k z hz
    have sub : {w : ℂ | w.im ≤ z.im} ⊆ (range (P k))ᶜ := by
      rintro w hw ⟨t, rfl⟩
      have := (abs_le.1 (hM k t)).1
      have hw' : (P k t).im ≤ z.im := hw
      linarith
    have pc : IsPreconnected {w : ℂ | w.im ≤ z.im} := (convex_halfSpace_im_le z.im).isPreconnected
    refine eventually_atBot.2 ⟨z.im, fun y hy => ?_⟩
    exact pc.subset_connectedComponentIn (show (y : ℂ) * Complex.I ∈ {w : ℂ | w.im ≤ z.im} by simpa using hy)
      sub (show z ∈ {w : ℂ | w.im ≤ z.im} from le_refl z.im)
  have gapeq : I.gap A second =
      IGBlueprint.Lib.N29_1.upSet (P (p93_k0 second)) ∩ IGBlueprint.Lib.N29_1.downSet (P (p93_k0 second + 1)) := by
    have t0 : I.extendedLine A = (I.extendedLine A).translate 0 := by
      have : deck 0 = id := by funext w; simp [deck]
      show _ = ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage)
      rw [this]; rfl
    have up : ∀ k : ℤ, ((I.extendedLine A).translate k).above = IGBlueprint.Lib.N29_1.upSet (P k) := by
      intro k
      show IGBlueprint.Lib.N29_1.upSet ((I.extendedLine A).translate k).pos = _
      rw [pos]
    have dn : ∀ k : ℤ, ((I.extendedLine A).translate k).below = IGBlueprint.Lib.N29_1.downSet (P k) := by
      intro k
      show IGBlueprint.Lib.N29_1.downSet ((I.extendedLine A).translate k).pos = _
      rw [pos]
    have up0 : (I.extendedLine A).above = IGBlueprint.Lib.N29_1.upSet (P 0) := by rw [t0]; exact up 0
    have dn0 : (I.extendedLine A).below = IGBlueprint.Lib.N29_1.downSet (P 0) := by rw [t0]; exact dn 0
    unfold AnnularCut.gap
    cases second
    · simp only [p93_k0, Bool.false_eq_true, if_false]
      rw [up (-1), dn0]; rfl
    · simp only [p93_k0, if_true]
      rw [up0, dn 1]; rfl
  have one : ∀ k, (P k 1).re = I.modulus := by
    intro k
    rw [show P k 1 = p93_lift A k 1 from
      IGBlueprint.Lib.N77_4.extPath_mid _ (right_mem_Icc.2 zero_le_one), p93_lift_re]
    exact C.one
  have only : ∀ k t, (P k t).re = I.modulus → t = 1 := by
    intro k t h
    rcases lt_trichotomy t 1 with t1 | t1 | t1
    · exfalso
      rcases le_total t 0 with h0 | h0
      · rw [show P k t = p93_lift A k 0 + (t : ℂ) from
          IGBlueprint.Lib.N77_4.extPath_left _ h0] at h
        have : (p93_lift A k 0).re = 0 := by
          rw [p93_lift_re, C.zero]; simp
        rw [Complex.add_re, this, Complex.ofReal_re] at h
        linarith
      have t01 : t ∈ Icc (0 : ℝ) 1 := ⟨h0, t1.le⟩
      rw [show P k t = p93_lift A k t from IGBlueprint.Lib.N77_4.extPath_mid _ t01, p93_lift_re] at h
      have := p93_first HA t01 h
      linarith
    · exact t1
    · exfalso
      rw [show P k t = p93_lift A k 1 + ((t - 1 : ℝ) : ℂ) from
        IGBlueprint.Lib.N77_4.extPath_right _ t1.le] at h
      have : (p93_lift A k 1).re = I.modulus := by rw [p93_lift_re]; exact C.one
      rw [Complex.add_re, this, Complex.ofReal_re] at h
      linarith
  have es := fun k => p93_edge_sides (L k) (one k) (only k) (c := 2 * Real.pi * k) (M := M) (high k) (low k)
  have hz : ((I.modulus : ℂ) + y * Complex.I).re = I.modulus := by simp
  have hzi : ((I.modulus : ℂ) + y * Complex.I).im = y := by simp
  rw [gapeq] at hy
  have c := closure_inter_subset_inter_closure _ _ hy
  have e0 := (es (p93_k0 second) _ hz).1 c.1
  have e1 := (es (p93_k0 second + 1) _ hz).2 c.2
  have p1 : ∀ k, P k 1 = p93_lift A k 1 := fun k =>
    IGBlueprint.Lib.N77_4.extPath_mid _ (right_mem_Icc.2 zero_le_one)
  rw [hzi, p1] at e0 e1
  exact ⟨e0, e1⟩

/-- The walls of the gap: each piece consists of a segment of the left edge and a part of a lift of the held path,
the lower lift for the first piece and the upper one for the second. -/
theorem p93_pieces (I : AnnularCut) (hI : I.marked) (A A' : Curve) (second : Bool)
    (hA' : I.ordered (if second then (A, A') else (A', A))) {σ : ℝ} (HA : p93Path I.modulus σ A) :
    (∀ w ∈ (I.pieces A second).1.trace,
      (∃ z : ℂ, w = pt z ∧ z.re = 0) ∨ ∃ t ∈ Icc (0 : ℝ) 1, w = pt (p93_lift A (p93_k0 second) t)) ∧
    (∀ w ∈ (I.pieces A second).2.trace,
      (∃ z : ℂ, w = pt z ∧ z.re = 0) ∨ ∃ t ∈ Icc (0 : ℝ) 1, w = pt (p93_lift A (p93_k0 second + 1) t)) := by
  have force : I.force - I.driver ∈ Icc 0 fullTurn := hI.2.2.2.2.2.2.1
  have cont : ∀ (f : ℂ → ℂ) (hf : Continuous (OnePoint.map f)) (c : Curve),
      ContinuousOn (atInfinity f ∘ c.run) unitInterval := fun f hf c =>
    (hf.comp (IGBlueprint.Lib.N17_2Window.continuous_run c)).continuousOn
  have mul : Continuous (OnePoint.map fun z : ℂ => z * Complex.I) :=
    (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous
  have dk : ∀ k : ℤ, Continuous (OnePoint.map (deck k)) := fun k =>
    (Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I)).onePointCongr.continuous
  have arcFin : ∀ a b : ℝ,
      ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).finish = pt (b * Complex.I) := by
    intro a b
    have lc : Continuous fun t : ℝ => realPt (a + t * (b - a)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    show (Curve.ofFun _).finish = _
    rw [IGBlueprint.Lib.N27_5.finish_ofFun' (cont _ mul _)]
    have : (linePiece a b).run 1 = realPt (a + 1 * (b - a)) :=
      IGBlueprint.Lib.N27_5.finish_ofFun' lc.continuousOn
    show atInfinity _ ((linePiece a b).run 1) = _
    rw [this, one_mul, add_sub_cancel]
    rfl
  have arcSub : ∀ a b : ℝ, ∀ w ∈ ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).trace,
      ∃ z : ℂ, w = pt z ∧ z.re = 0 := by
    intro a b w hw
    have lc : Continuous fun t : ℝ => realPt (a + t * (b - a)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (f := atInfinity fun z => z * Complex.I) mul] at hw
    unfold linePiece at hw
    rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun lc.continuousOn] at hw
    obtain ⟨-, ⟨t, -, rfl⟩, rfl⟩ := hw
    exact ⟨((a + t * (b - a) : ℝ) : ℂ) * Complex.I, rfl, by simp⟩
  have runmem : ∀ (c : Curve) (x : ℝ), c.run x ∈ c.trace := by
    intro c x
    by_cases h : x ∈ unitInterval
    · exact ⟨x, h, rfl⟩
    by_cases h0 : x < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [Curve.run, h, h0]
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp [Curve.run, h, h0]
  have part : ∀ (c : Curve) (a b : ℝ), (c.part a b).trace ⊆ c.trace := by
    intro c a b
    have pc : Continuous fun t : ℝ => c.run (a + (b - a) * t) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)
    unfold Curve.part
    rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun pc.continuousOn]
    rintro - ⟨t, -, rfl⟩
    exact runmem c _
  have lift0 : ∀ w ∈ A.trace, ∃ t ∈ Icc (0 : ℝ) 1, w = pt (p93_lift A 0 t) := by
    rintro w ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [IGBlueprint.Lib.N77_4.run_eq_pt HA.finite ht]
    congr 1
    simp [p93_lift]
  have liftK : ∀ (k : ℤ), ∀ w ∈ (AnnularCut.liftShift A k).trace,
      ∃ t ∈ Icc (0 : ℝ) 1, w = pt (p93_lift A k t) := by
    intro k w hw
    unfold AnnularCut.liftShift at hw
    rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (f := atInfinity (deck k)) (dk k)] at hw
    obtain ⟨-, ⟨t, ht, rfl⟩, rfl⟩ := hw
    refine ⟨t, ht, ?_⟩
    rw [IGBlueprint.Lib.N77_4.run_eq_pt HA.finite ht]
    show pt (deck k (IGBlueprint.Lib.N77_4.uc A t)) = _
    congr 1
    simp only [deck, p93_lift, fullTurn]
    push_cast
    ring
  have joinSub : ∀ (a b : ℝ) (X : Curve) (k : ℤ), X.start = pt ((b : ℂ) * Complex.I) →
      (∀ w ∈ X.trace, ∃ t ∈ Icc (0 : ℝ) 1, w = pt (p93_lift A k t)) →
      ∀ w ∈ (((linePiece a b).map (atInfinity (fun z => z * Complex.I))).join X).trace,
        (∃ z : ℂ, w = pt z ∧ z.re = 0) ∨ ∃ t ∈ Icc (0 : ℝ) 1, w = pt (p93_lift A k t) := by
    intro a b X k st hX w hw
    rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join ((arcFin a b).trans st.symm)] at hw
    rcases hw with hw | hw
    · exact Or.inl (arcSub a b w hw)
    · exact Or.inr (hX w hw)
  have st : ∀ k : ℤ, (AnnularCut.liftShift A k).start = atInfinity (deck k) A.start := by
    intro k
    show (Curve.ofFun _).start = _
    rw [IGBlueprint.Lib.N4_3Rep.start_ofFun (cont _ (dk k) _)]
    rfl
  unfold AnnularCut.pieces
  cases second
  · have As : A.start = pt ((I.force : ℂ) * Complex.I) := (hA'.1 true).2.1
    have s1 : (AnnularCut.liftShift A (-1)).start = pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) := by
      rw [st, As]
      show ((deck (-1) ((I.force : ℂ) * Complex.I) : ℂ) : Sph) = _
      congr 1
      simp [deck]
      ring
    have closed : ∀ X : Curve, IsClosed {y : ℝ | pt ((y : ℂ) * Complex.I) ∈ X.trace} := fun X =>
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run X)).isClosed.preimage
        (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const))
    have startMem : ∀ X : Curve, X.start ∈ X.trace := fun X => runmem X 0
    have mem : ∀ (X : Curve) (y : ℝ), pt ((y : ℂ) * Complex.I) ∈ X.trace → ∀ d : ℝ,
        X.between (pt ((y : ℂ) * Complex.I)) X.finish =
          X.part (X.firstTime {pt ((y : ℂ) * Complex.I)}) d →
        (X.between (pt ((y : ℂ) * Complex.I)) X.finish).start = pt ((y : ℂ) * Complex.I) := by
      intro X y hy d e
      rw [e, IGBlueprint.Lib.N1_1J.part_start]
      exact (IGBlueprint.Lib.N17_2Step.firstTime_spec hy).2
    have u : pt (((I.nearestBase A .right : ℝ) : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A (-1)).trace := by
      have e : I.nearestBase A .right = sSup (Icc (I.force - fullTurn) I.driver ∩
          {y : ℝ | pt ((y : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A (-1)).trace}) := if_pos rfl
      rw [e]
      refine ((isCompact_Icc.inter_right (closed _)).sSup_mem ⟨I.force - fullTurn, ⟨le_rfl, ?_⟩, ?_⟩).2
      · linarith [force.2]
      · change pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A (-1)).trace
        rw [← s1]; exact startMem _
    have v : pt (((I.nearestBase A .left : ℝ) : ℂ) * Complex.I) ∈ A.trace := by
      have e : I.nearestBase A .left = sInf (Icc I.driver I.force ∩
          {y : ℝ | pt ((y : ℂ) * Complex.I) ∈ A.trace}) := if_neg (by decide)
      rw [e]
      refine ((isCompact_Icc.inter_right (closed _)).sInf_mem ⟨I.force, ⟨?_, le_rfl⟩, ?_⟩).2
      · linarith [force.1]
      · change pt ((I.force : ℂ) * Complex.I) ∈ A.trace
        rw [← As]; exact startMem _
    simp only [Bool.false_eq_true, if_false]
    have e1 : p93_k0 false = -1 := rfl
    have e2 : p93_k0 false + 1 = 0 := rfl
    rw [e2, e1]
    exact ⟨joinSub _ _ _ (-1) (mem _ _ u _ rfl) (fun w h => liftK (-1) w (part _ _ _ h)),
      joinSub _ _ _ 0 (mem _ _ v _ rfl) (fun w h => lift0 w (part _ _ _ h))⟩
  · have As : A.start = pt ((I.driver : ℂ) * Complex.I) := (hA'.1 false).2.1
    simp only [if_true]
    have e1 : p93_k0 true = 0 := rfl
    have e2 : p93_k0 true + 1 = 1 := rfl
    rw [e2, e1]
    refine ⟨joinSub _ _ _ 0 As lift0, joinSub _ _ _ 1 ?_ (liftK 1)⟩
    rw [st, As]
    show ((deck 1 ((I.driver : ℂ) * Complex.I) : ℂ) : Sph) = _
    congr 1
    simp [deck]
    ring

theorem canonLeave_mem (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
    (D : Chamber) (hD : D ∈ I.disks A second) : canonLeave I D ∈ I.disks A second := by
  obtain ⟨A', hA'⟩ := hA
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hD' := hD
  unfold AnnularCut.disks at hD'
  generalize hBC : I.pieces A second = BC at hD'
  obtain ⟨B, C⟩ := BC
  obtain ⟨hcomp, hDm, hgap, henter, -⟩ := hD'
  have hUs : D.U ⊆ I.strip := by
    obtain ⟨z, -, e⟩ := hcomp
    rw [e]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  unfold canonLeave
  split_ifs with hdis
  · exact hD
  set S := edgeHeights I D with hSdef
  set L : Sph := pt ((I.modulus : ℂ) + ((sInf S + sSup S) / 2 : ℝ) * Complex.I) with hLdef
  have hLe : L ∈ I.oneEdge := ⟨_, by simp, rfl⟩
  obtain ⟨σ, HA⟩ := p93_held I A A' second hA'
  obtain ⟨hPB, hPC⟩ := p93_pieces I hI A A' second hA' HA
  rw [hBC] at hPB hPC
  have hX := p93_cross hm HA
  set k := p93_k0 second with hk
  set p := (p93_lift A k 1).im with hp
  have hq : (p93_lift A (k + 1) 1).im = p + 2 * Real.pi := p93_lift_im A k 1
  have hpq : p < p + 2 * Real.pi := by linarith [Real.two_pi_pos]
  have hγ1 : p93_lift A k 1 = (I.modulus : ℂ) + p * Complex.I :=
    Complex.ext (by simp [p93_lift_re, hX.one]) (by simp [hp])
  -- a point of a lift on the outer edge is its end
  have onEdge : ∀ (j : ℤ) (t : ℝ) (y : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (I.modulus : ℂ) + y * Complex.I = p93_lift A j t → y = (p93_lift A j 1).im := by
    intro j t y ht e
    have h1 : t = 1 := p93_first HA ht (by rw [← p93_lift_re A j, ← e]; simp)
    rw [← h1, ← e]
    simp
  have offBase : ∀ (z : ℂ) (y : ℝ), pt ((I.modulus : ℂ) + y * Complex.I) = pt z → z.re = 0 → False := by
    intro z y e hz
    have := congrArg Complex.re (OnePoint.coe_injective e)
    simp at this
    linarith
  have hBe : ∀ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∈ B.trace → y = p := by
    intro y hy
    rcases hPB _ hy with ⟨z, e, hz⟩ | ⟨t, ht, e⟩
    · exact (offBase z y e hz).elim
    · exact onEdge k t y ht (OnePoint.coe_injective e)
  have hCe : ∀ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∈ C.trace → y = p + 2 * Real.pi := by
    intro y hy
    rcases hPC _ hy with ⟨z, e, hz⟩ | ⟨t, ht, e⟩
    · exact (offBase z y e hz).elim
    · rw [← hq]; exact onEdge (k + 1) t y ht (OnePoint.coe_injective e)
  -- the middle height lies on the closure of the chamber
  have hL : L ∈ closure D.U := by
    obtain ⟨h, hh⟩ := hDm
    have hS : ∀ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∈ closure D.U → y ∈ Icc p (p + 2 * Real.pi) := by
      intro y hy
      have h1 : (I.modulus : ℂ) + y * Complex.I ∈ closure (I.gap A second) := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact closure_mono hgap hy
      have := p93_heights I hI A second HA h1
      exact ⟨this.1, this.2.trans_eq hq⟩
    have hne' : ∃ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∈ closure D.U := by
      obtain ⟨x, hx, ⟨z, hz, rfl⟩⟩ := Set.not_disjoint_iff.1 hdis
      refine ⟨z.im, ?_⟩
      have hz' : z.re = I.modulus := hz
      have e : (I.modulus : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.ext (by simp [hz']) (by simp)
      rw [e]
      exact hx
    have hcont : ContinuousOn (p93_lift A k) (Icc 0 1) := hX.cont.add continuousOn_const
    have hinj : InjOn (p93_lift A k) (Icc 0 1) := fun s hs t ht e => hX.inj hs ht (add_right_cancel e)
    have hre : ∀ t ∈ Icc (0 : ℝ) 1, (p93_lift A k t).re = I.modulus → t = 1 := fun t ht h1 =>
      p93_first HA ht (by rw [← p93_lift_re A k]; exact h1)
    have hBc : IsClosed B.trace :=
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run B)).isClosed
    have hCc : IsClosed C.trace :=
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run C)).isClosed
    exact p93_middle (m := I.modulus) (B := B.trace) (C := C.trace) hm hpq hBc hCc hcomp hh hcont hinj hγ1
      hre hPB hCe hS hne'
  -- the entry point is not on the outer edge
  have hne : L ≠ D.enter := by
    intro e
    have hB' : L ∈ B.trace := by rw [e]; exact henter.1
    have hC' : L ∈ C.trace := by rw [e]; exact henter.2
    have h1 := hBe ((sInf S + sSup S) / 2) hB'
    have h2 := hCe ((sInf S + sSup S) / 2) hC'
    linarith [Real.pi_pos]
  -- a chart of the chamber which sends `∞` to the new leave
  have hmk : (⟨D.U, D.enter, L⟩ : Chamber).marked := by
    obtain ⟨h, hh⟩ := hDm
    rw [← p93_chart_image hh] at hL
    obtain ⟨b, hb, hbL⟩ := hL
    have hb0 : h (pt 0) = D.enter := hh.1.2.1
    have hbf : b ∈ frontier half := by
      rw [IGBlueprint.Lib.N17_2Far.isOpen_half.frontier_eq]
      refine ⟨hb, fun hbi => ?_⟩
      have h1 : L ∈ I.strip := hUs (by rw [← hbL]; exact hh.1.1.1.2.2.1.mapsTo hbi)
      obtain ⟨w, hw, e⟩ := h1
      have := congrArg Complex.re (OnePoint.coe_injective e)
      simp at this
      exact hw.2.ne this
    have h0f : (pt 0 : Sph) ∈ frontier half := by
      rw [IGBlueprint.Lib.N17_2Far.isOpen_half.frontier_eq]
      refine ⟨Complex.ofReal_zero ▸ p93_real_cl 0, fun h0 => ?_⟩
      have := IGBlueprint.Lib.N17_2Chart.mem_half.1 h0
      simp at this
    have hb0' : pt 0 ≠ b := fun e => hne (by rw [← hbL, ← e, hb0])
    obtain ⟨f, hf⟩ := p93_strip_move hh h0f hbf hb0'
    rw [hb0, hbL] at hf
    exact ⟨f, hf⟩
  unfold AnnularCut.disks at hD ⊢
  generalize I.pieces A second = BC at hD ⊢
  obtain ⟨B, C⟩ := BC
  obtain ⟨h1, -, h3, h4, -⟩ := hD
  exact ⟨h1, hmk, h3, h4, Or.inl hLe⟩

end IGBlueprint.E3

