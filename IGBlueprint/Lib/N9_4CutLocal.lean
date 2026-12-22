import IGBlueprint.Lib.N9_4Defs
import IGBlueprint.Lib.N7_4SinglePassCore
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! Locality of the side derivative at a free end (node 9.4, the clipped limit). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N9_4
open IGBlueprint QuantumZipper.CA

local notation "QH" => QuantumZipper.H
local notation "QHbar" => QuantumZipper.Hbar

theorem pt_half_iff {z : ℂ} : pt z ∈ half ↔ z ∈ QH := by
  constructor
  · rintro ⟨w, hw, he⟩
    have : w = z := OnePoint.coe_injective he
    exact this ▸ hw
  · exact fun hz => ⟨z, hz, rfl⟩

theorem pt_mem_closure_half {z : ℂ} : pt z ∈ closure half ↔ z ∈ QHbar := by
  have h1 : closure QH = QHbar := Complex.closure_setOfPred_lt_im 0
  have h2 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.isInducing
    |>.closure_eq_preimage_closure_image QH
  rw [← h1, h2]
  rfl

/-- The inverse of a continuous injection of a compact set is continuous on the image. -/
theorem continuousOn_invFunOn_image {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty X] {f : X → Y} {A : Set X} (hA : IsClosed A)
    (hf : ContinuousOn f A) (hi : InjOn f A) :
    ContinuousOn (Function.invFunOn f A) (f '' A) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (t ∩ A), ?_, ?_⟩
  · exact (((ht.inter hA).isCompact).image_of_continuousOn
      (hf.mono inter_subset_right)).isClosed
  · ext y
    constructor
    · rintro ⟨hyt, x, hx, rfl⟩
      rw [mem_preimage, hi.leftInvOn_invFunOn hx] at hyt
      exact ⟨⟨x, ⟨hyt, hx⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn hx]; exact hxt, x, hx, rfl⟩

/-- The half disc above a real point of the base lies in the pocket domain. -/
theorem dom_near_ray {c : Curve} {q : Pocket} {s : Side} (hq : q.ofChord c) (hside : q.side = s)
    (hbase : q.base = s.physicalRay) (hent : q.entry = pt 0) (hext : q.exit = pole)
    {x : ℝ} (hx : x ∈ s.ray) :
    ∀ᶠ w : ℂ in 𝓝 (x : ℂ), w ∈ QH → w ∈ points q.dom := by
  obtain ⟨hat, -, hinv, -⟩ := N7_4.atReal_realInv_props hq hside hbase hent hext
  set u := q.realInv x with hu
  have hus : u ∈ s.ray := (hinv x hx).1
  have hux : q.chart (realPt u) = realPt x := by rw [(hat u hus).2, (hinv x hx).2]
  have hRBC := N6_6.base_conformal hq (hside.symm ▸ hus)
  set F := localCoord q.chart with hF
  set G := schwarzReflect F with hG
  have hu0 : (0 : ℝ) < |u| := abs_pos.2 (by
    intro h0
    have : 0 < s.sign * u := hus
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this)
  have hub : (u : ℂ) ∈ ball (u : ℂ) |u| := mem_ball_self hu0
  have hGd := hRBC.differentiableOn_schwarzReflect
  have hpos := hRBC.deriv_schwarzReflect_pos hub
  have hGF : ∀ z : ℂ, 0 ≤ z.im → G z = F z := fun z hz => by
    rw [hG]; unfold schwarzReflect; rw [if_pos hz]
  have hFu : F u = x := by
    show value (q.chart (pt u)) = x
    rw [show pt (u : ℂ) = realPt u from rfl, hux]; rfl
  have hGu : G u = x := by rw [hGF _ (by simp), hFu]
  have hstrict : HasStrictDerivAt G (deriv G u) u :=
    (hGd.analyticAt (isOpen_ball.mem_nhds hub)).hasStrictDerivAt
  have hne : deriv G u ≠ 0 := fun h0 => by
    have := hpos.2
    rw [h0] at this
    exact lt_irrefl _ this
  have hmap := hstrict.map_nhds_eq hne
  rw [hGu] at hmap
  have himg : G '' ball (u : ℂ) |u| ∈ 𝓝 (x : ℂ) := by
    rw [← hmap]
    exact image_mem_map (isOpen_ball.mem_nhds hub)
  filter_upwards [himg] with w hw hwH
  obtain ⟨z, hz, rfl⟩ := hw
  have hwH' : 0 < (G z).im := hwH
  rcases lt_trichotomy z.im 0 with hz0 | hz0 | hz0
  · exfalso
    have hcz : conj z ∈ ball (u : ℂ) |u| := conj_mem_ball_ofReal hz
    have hczH : conj z ∈ QH := by
      show 0 < (conj z).im
      rw [Complex.conj_im]; linarith
    have h1 : 0 < (F (conj z)).im := hRBC.2.2.2.1 ⟨hczH, hcz⟩
    have h2 : G z = conj (F (conj z)) := by
      rw [hG]; unfold schwarzReflect; rw [if_neg (not_le.2 hz0)]
    rw [h2, Complex.conj_im] at hwH'
    linarith
  · exfalso
    have h1 := hRBC.2.2.1 z hz hz0
    rw [hGF z hz0.ge, h1] at hwH'
    exact lt_irrefl _ hwH'
  · have hzH : z ∈ QH := hz0
    have hm : q.chart (pt z) ∈ onSphere q.dom := by
      rw [← N9_8.image_half hq]; exact ⟨pt z, pt_half_iff.2 hzH, rfl⟩
    obtain ⟨w', hw', he⟩ := hm
    have : G z = w' := by
      rw [hGF z hz0.le]
      show value (q.chart (pt z)) = w'
      rw [← he]; rfl
    rw [this]; exact hw'

/-- **Locality.** Two free chords that agree near the origin have side derivatives whose
ratio tends to one at the free end. -/
theorem sideD_ratio_tendsto {c c' : Curve} {s : Side}
    (hs : c.Simple) (hc : halfChord c) (hfree : Disjoint c.realTrace s.ray)
    (hdisj : Disjoint c.trace s.physicalRay)
    (hs' : c'.Simple) (hc' : halfChord c') (hfree' : Disjoint c'.realTrace s.ray)
    (hdisj' : Disjoint c'.trace s.physicalRay)
    (hloc : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ ball (0 : ℂ) ρ, (z ∈ c.finiteTrace ↔ z ∈ c'.finiteTrace)) :
    Tendsto (fun x => sideD c' x / sideD c x) (𝓝[s.ray] 0) (𝓝 1) := by
  obtain ⟨ρ, hρ, hloc⟩ := hloc
  obtain ⟨-, hq, hqs, -, -, hent, hext, hbase, -⟩ := N7_4.incident_side_of_free hs hc hfree
  obtain ⟨-, hq', hqs', -, -, hent', hext', hbase', -⟩ := N7_4.incident_side_of_free hs' hc' hfree'
  set q := incident c s.sign with hqdef
  set q' := incident c' s.sign with hqdef'
  set F := localCoord q.chart with hF
  set F' := localCoord q'.chart with hF'
  set ψ := Function.invFunOn q'.chart (closure half) with hψ
  set K := q'.chart '' closure half with hK
  have hcc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hcc' : ContinuousOn q'.chart (closure half) := hq'.2.2.2.2.1.1.1.2
  have hi : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have hi' : InjOn q'.chart (closure half) := hq'.2.2.2.2.1.2
  have hU := hq.2.2.2.2.1.1.1.1
  have hU' := hq'.2.2.2.2.1.1.1.1
  have h00 : q.chart (pt 0) = pt 0 := hent
  have h00' : q'.chart (pt 0) = pt 0 := hent'
  have h0cl : pt (0 : ℂ) ∈ closure half := pt_mem_closure_half.2 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
  have hKc : IsClosed K :=
    ((isClosed_closure.isCompact).image_of_continuousOn hcc').isClosed
  have hψc : ContinuousOn ψ K := continuousOn_invFunOn_image isClosed_closure hcc' hi'
  have hψm : ∀ y ∈ K, ψ y ∈ closure half ∧ q'.chart (ψ y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hψ0 : ψ (pt 0) = pt 0 := by
    have := hi'.leftInvOn_invFunOn h0cl
    rwa [h00'] at this
  -- the chart is continuous on the closed half plane
  have hccp : ContinuousOn (fun z : ℂ => q.chart (pt z)) QHbar :=
    hcc.comp OnePoint.continuous_coe.continuousOn fun z hz => pt_mem_closure_half.2 hz
  have h0b : (0 : ℂ) ∈ QHbar := show (0 : ℝ) ≤ (0 : ℂ).im by simp
  have hpne : (pt (0 : ℂ)) ≠ pole := OnePoint.coe_ne_infty _
  have hF0 : F 0 = 0 := by
    show value (q.chart (pt 0)) = 0
    rw [h00]; rfl
  have hev0 : ∀ᶠ z in 𝓝[QHbar] (0 : ℂ), q.chart (pt z) ≠ pole ∧ ‖F z‖ < ρ := by
    have h1 : Tendsto (fun z : ℂ => q.chart (pt z)) (𝓝[QHbar] 0) (𝓝 (pt 0)) := by
      have := hccp 0 h0b
      rwa [ContinuousWithinAt, h00] at this
    have h2 : Tendsto F (𝓝[QHbar] 0) (𝓝 0) := by
      have := (N4_5.continuousAt_value hpne).tendsto.comp h1
      exact this
    refine (h1.eventually (isOpen_ne.mem_nhds hpne)).and ?_
    have := h2.eventually (ball_mem_nhds (0 : ℂ) hρ)
    filter_upwards [this] with z hz
    simpa using hz
  obtain ⟨δ0, hδ0, hδ0'⟩ := Metric.mem_nhdsWithin_iff.1 hev0
  have hsmall : ∀ z ∈ QHbar, z ∈ ball (0 : ℂ) δ0 → q.chart (pt z) ≠ pole ∧ ‖F z‖ < ρ :=
    fun z h1 h2 => hδ0' ⟨h2, h1⟩
  have hQHbar : ∀ z : ℂ, z ∈ QH → z ∈ QHbar := fun z hz => le_of_lt (show (0:ℝ) < z.im from hz)
  have hQHo : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im
  set U := QH ∩ ball (0 : ℂ) δ0 with hUdef
  have hUo : IsOpen U := hQHo.inter isOpen_ball
  have hFdom : ∀ z ∈ QH, F z ∈ points q.dom ∧ q.chart (pt z) = pt (F z) := by
    intro z hz
    have hm : q.chart (pt z) ∈ onSphere q.dom := by
      rw [← N9_8.image_half hq]; exact ⟨pt z, pt_half_iff.2 hz, rfl⟩
    obtain ⟨w, hw, he⟩ := hm
    have : F z = w := by
      show value (q.chart (pt z)) = w
      rw [← he]; rfl
    exact ⟨this ▸ hw, this ▸ he.symm⟩
  have hFc : ContinuousOn F (QHbar ∩ ball (0 : ℂ) δ0) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z : ℂ => q.chart (pt z)) (QHbar ∩ ball (0 : ℂ) δ0) z :=
      (hccp z hz.1).mono inter_subset_left
    exact ContinuousAt.comp_continuousWithinAt
      (N4_5.continuousAt_value (hsmall z hz.1 hz.2).1) h1
  -- one point of the half disc lies in the second domain
  have hseed : ∃ z0 ∈ U, F z0 ∈ points q'.dom := by
    obtain ⟨hat, -, -, -⟩ := N7_4.atReal_realInv_props hq hqs hbase hent hext
    set u0 : ℝ := s.sign * (δ0 / 2) with hu0
    have hu0s : u0 ∈ s.ray := by
      show 0 < s.sign * u0
      have h1 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
      rw [hu0, ← mul_assoc, h1, one_mul]; exact half_pos hδ0
    have habs : |u0| = δ0 / 2 := by
      have h1 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
      rw [hu0, abs_mul, h1, one_mul, abs_of_pos (half_pos hδ0)]
    have hu0b : (u0 : ℂ) ∈ QHbar ∩ ball (0 : ℂ) δ0 := by
      refine ⟨show (0 : ℝ) ≤ (u0 : ℂ).im by simp, ?_⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, habs]
      exact half_lt_self hδ0
    set x0 := q.atReal u0 with hx0
    have hx0s : x0 ∈ s.ray := (hat u0 hu0s).1
    have hFu0 : F u0 = x0 := by
      show value (q.chart (pt u0)) = x0
      rw [show pt (u0 : ℂ) = realPt u0 from rfl, (hat u0 hu0s).2]; rfl
    set z : ℝ → ℂ := fun t => (u0 : ℂ) + t * Complex.I with hz
    have hzt : Tendsto z (𝓝[>] 0) (𝓝 (u0 : ℂ)) := by
      have : Continuous z := by fun_prop
      have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa [hz] using h1
    have hzU : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ U := by
      have h1 := hzt.eventually (isOpen_ball.mem_nhds hu0b.2)
      filter_upwards [h1, self_mem_nhdsWithin] with t ht htp
      refine ⟨?_, ht⟩
      show 0 < (z t).im
      simpa [hz] using htp
    have hFz : Tendsto (fun t => F (z t)) (𝓝[>] 0) (𝓝 (x0 : ℂ)) := by
      have h1 := (hFc _ hu0b).tendsto
      rw [hFu0] at h1
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨hzt, ?_⟩)
      filter_upwards [hzU] with t ht
      exact ⟨hQHbar _ ht.1, ht.2⟩
    have h2 := hFz.eventually (dom_near_ray hq' hqs' hbase' hent' hext' hx0s)
    obtain ⟨t, ht1, ht2⟩ := (hzU.and h2).exists
    exact ⟨z t, ht1, ht2 (N9_8.dom_subset hq (hFdom _ ht1.1).1).1⟩
  have hnotin : ∀ z : ℂ, ‖z‖ < ρ → z ∈ QH \ c.finiteTrace → z ∈ QH \ c'.finiteTrace :=
    fun z hz h => ⟨h.1, fun h' => h.2 ((hloc z (by simpa using hz)).2 h')⟩
  have hdom' : ∀ z ∈ U, F z ∈ points q'.dom := by
    obtain ⟨z0, hz0, hz0d⟩ := hseed
    obtain ⟨b, -, hb⟩ := hq'.2.2.2.1
    have hpre : IsPreconnected (F '' U) := by
      have hUc : IsPreconnected U := by
        have h1 : Convex ℝ QH := convex_halfSpace_im_gt 0
        exact (h1.inter (convex_ball _ _)).isPreconnected
      exact hUc.image F (hFc.mono fun z hz => ⟨hQHbar z hz.1, hz.2⟩)
    have hsub : F '' U ⊆ IGBlueprint.H \ c'.finiteTrace := by
      rintro _ ⟨z, hz, rfl⟩
      exact hnotin _ (hsmall z (hQHbar z hz.1) hz.2).2 (N9_8.dom_subset hq (hFdom z hz.1).1)
    have h1 := hpre.subset_connectedComponentIn (mem_image_of_mem F hz0) hsub
    have h2 : points q'.dom = connectedComponentIn (IGBlueprint.H \ c'.finiteTrace) (F z0) := by
      rw [hb] at hz0d ⊢
      exact connectedComponentIn_eq hz0d
    intro z hz
    rw [h2]
    exact h1 (mem_image_of_mem F hz)
  have hinK : ∀ z ∈ QHbar, z ∈ ball (0 : ℂ) δ0 → q.chart (pt z) ∈ K := by
    intro z hz hzb
    have hcl : z ∈ closure U := by
      have h1 : z ∈ closure QH := by
        rw [show closure QH = QHbar from Complex.closure_setOfPred_lt_im 0]; exact hz
      have h2 := isOpen_ball.inter_closure (s := ball (0 : ℂ) δ0) (t := QH) ⟨hzb, h1⟩
      rwa [inter_comm] at h2
    have h3 : ContinuousWithinAt (fun z : ℂ => q.chart (pt z)) U z :=
      (hccp z hz).mono fun w hw => hQHbar w hw.1
    have h4 := h3.mem_closure_image hcl
    refine closure_minimal ?_ hKc h4
    rintro _ ⟨w, hw, rfl⟩
    have hm : pt (F w) ∈ onSphere q'.dom := ⟨F w, hdom' w hw, rfl⟩
    rw [← N9_8.image_half hq', ← (hFdom w hw.1).2] at hm
    obtain ⟨y, hy, he⟩ := hm
    exact ⟨y, subset_closure hy, he⟩
  set g : ℂ → Sph := fun z => ψ (q.chart (pt z)) with hg
  set h : ℂ → ℂ := fun z => value (g z) with hh
  have hgc : ContinuousOn g (QHbar ∩ ball (0 : ℂ) δ0) :=
    hψc.comp (hccp.mono inter_subset_left) fun z hz => hinK z hz.1 hz.2
  have hg0 : g 0 = pt 0 := by rw [hg]; simp only [h00, hψ0]
  have h00b : (0 : ℂ) ∈ QHbar ∩ ball (0 : ℂ) δ0 := ⟨h0b, mem_ball_self hδ0⟩
  have hev1 : ∀ᶠ z in 𝓝[QHbar ∩ ball (0 : ℂ) δ0] (0 : ℂ), g z ≠ pole := by
    have h1 := (hgc 0 h00b).tendsto
    rw [hg0] at h1
    exact h1.eventually (isOpen_ne.mem_nhds hpne)
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.mem_nhdsWithin_iff.1 hev1
  set r := min δ0 δ1 with hr
  have hr0 : 0 < r := lt_min hδ0 hδ1
  have hb0 : ∀ z ∈ ball (0 : ℂ) r, z ∈ ball (0 : ℂ) δ0 := fun z hz =>
    ball_subset_ball (min_le_left _ _) hz
  have hgne : ∀ z ∈ QHbar, z ∈ ball (0 : ℂ) r → g z ≠ pole := fun z h1 h2 =>
    hδ1' ⟨ball_subset_ball (min_le_right _ _) h2, h1, hb0 z h2⟩
  have hgpt : ∀ z ∈ QHbar, z ∈ ball (0 : ℂ) r → g z = pt (h z) := by
    intro z h1 h2
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hgne z h1 h2)
    simp only [hh, ← hw]
    rfl
  -- interior points
  have hint : ∀ z ∈ QH ∩ ball (0 : ℂ) r, h z ∈ QH ∧ F' (h z) = F z := by
    intro z hz
    have hzU : z ∈ U := ⟨hz.1, hb0 z hz.2⟩
    have hm : pt (F z) ∈ onSphere q'.dom := ⟨F z, hdom' z hzU, rfl⟩
    rw [← N9_8.image_half hq', ← (hFdom z hz.1).2] at hm
    obtain ⟨y, hy, he⟩ := hm
    have hgy : g z = y := by
      show ψ (q.chart (pt z)) = y
      rw [← he]; exact hi'.leftInvOn_invFunOn (subset_closure hy)
    obtain ⟨w, hw, rfl⟩ := hy
    have hhz : h z = w := by rw [hh]; simp only [hgy]; rfl
    refine ⟨hhz ▸ hw, ?_⟩
    show value (q'.chart (pt (h z))) = value (q.chart (pt z))
    rw [hhz]
    exact congrArg value he
  -- real points
  have hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (h z).im = 0 := by
    intro z hz hzim
    have hzb : z ∈ QHbar := show (0 : ℝ) ≤ z.im from hzim.ge
    have hK1 := hinK z hzb (hb0 z hz)
    have hm := hψm _ hK1
    have hgz := hgpt z hzb hz
    have hgz' : ψ (q.chart (pt z)) = pt (h z) := hgz
    rw [hgz'] at hm
    have hw : h z ∈ QHbar := pt_mem_closure_half.1 hm.1
    rcases (show (0 : ℝ) ≤ (h z).im from hw).lt_or_eq with hpos | heq
    swap
    · exact heq.symm
    exfalso
    have hwH : h z ∈ QH := hpos
    have hm2 : q'.chart (pt (h z)) ∈ onSphere q'.dom := by
      rw [← N9_8.image_half hq']; exact ⟨_, pt_half_iff.2 hwH, rfl⟩
    rw [hm.2] at hm2
    obtain ⟨a, ha, hae⟩ := hm2
    have hFa : F z = a := by
      show value (q.chart (pt z)) = a
      rw [← hae]; rfl
    have haH := N9_8.dom_subset hq' ha
    have haρ : ‖a‖ < ρ := hFa ▸ (hsmall z hzb (hb0 z hz)).2
    have haH2 : a ∈ QH \ c.finiteTrace :=
      ⟨haH.1, fun hc0 => haH.2 ((hloc a (by simpa using haρ)).1 hc0)⟩
    have hclosed : IsClosed c.finiteTrace := by
      have : IsCompact c.trace := by
        have : c.trace = range c.rep := by
          ext y
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
          · rintro ⟨t, rfl⟩
            exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
        rw [this]
        exact isCompact_range c.rep.continuous
      exact this.isClosed.preimage OnePoint.continuous_coe
    have hopen : IsOpen (QH \ c.finiteTrace) := hQHo.sdiff hclosed
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen a haH2
    -- the ball meets the first domain
    have hmeet : ∃ p ∈ ball a ε, p ∈ points q.dom := by
      have h1 : z ∈ closure U := by
        have h1 : z ∈ closure QH := by
          rw [show closure QH = QHbar from Complex.closure_setOfPred_lt_im 0]; exact hzb
        have h2 := isOpen_ball.inter_closure (s := ball (0 : ℂ) δ0) (t := QH) ⟨hb0 z hz, h1⟩
        rwa [inter_comm] at h2
      have h3 : ContinuousWithinAt F U z :=
        (hFc z ⟨hzb, hb0 z hz⟩).mono fun w hw => ⟨hQHbar w hw.1, hw.2⟩
      have h4 := h3.mem_closure_image h1
      rw [hFa] at h4
      obtain ⟨p, hp1, v, hv, rfl⟩ := mem_closure_iff.1 h4 _ isOpen_ball (mem_ball_self hε)
      exact ⟨F v, hp1, (hFdom v hv.1).1⟩
    obtain ⟨p, hpb, hpd⟩ := hmeet
    have haq : a ∈ points q.dom := by
      obtain ⟨b, -, hb⟩ := hq.2.2.2.1
      have h1 := (convex_ball a ε).isPreconnected.subset_connectedComponentIn hpb
        (show ball a ε ⊆ IGBlueprint.H \ c.finiteTrace from hball)
      have h2 : points q.dom = connectedComponentIn (IGBlueprint.H \ c.finiteTrace) p := by
        rw [hb] at hpd ⊢
        exact connectedComponentIn_eq hpd
      rw [h2]
      exact h1 (mem_ball_self hε)
    have hm3 : pt a ∈ onSphere q.dom := ⟨a, haq, rfl⟩
    rw [← N9_8.image_half hq, hae] at hm3
    obtain ⟨y, hy, hye⟩ := hm3
    have := hi (subset_closure hy) (pt_mem_closure_half.2 hzb) hye
    rw [this, pt_half_iff] at hy
    have h9 : 0 < z.im := hy
    rw [hzim] at h9
    exact lt_irrefl _ h9
  have hF'd : DifferentiableOn ℂ F' QH := by
    intro w hw
    have hne : q'.chart (pt w) ≠ pole := by
      have hm : q'.chart (pt w) ∈ onSphere q'.dom := by
        rw [← N9_8.image_half hq']; exact ⟨_, pt_half_iff.2 hw, rfl⟩
      obtain ⟨a, -, ha⟩ := hm
      rw [← ha]; exact OnePoint.coe_ne_infty _
    exact (hU'.2.2.2.2 w (pt_half_iff.2 hw) hne).differentiableWithinAt
  have hF'i : InjOn F' QH := by
    intro a ha b hb hab
    have ha' : q'.chart (pt a) ∈ onSphere q'.dom := by
      rw [← N9_8.image_half hq']; exact ⟨_, pt_half_iff.2 ha, rfl⟩
    have hb' : q'.chart (pt b) ∈ onSphere q'.dom := by
      rw [← N9_8.image_half hq']; exact ⟨_, pt_half_iff.2 hb, rfl⟩
    obtain ⟨u, -, hu⟩ := ha'
    obtain ⟨v, -, hv⟩ := hb'
    have e1 : q'.chart (pt a) = q'.chart (pt b) := by
      have : value (q'.chart (pt a)) = value (q'.chart (pt b)) := hab
      rw [← hu, ← hv] at this ⊢
      exact congrArg pt this
    exact OnePoint.coe_injective (hi' (subset_closure (pt_half_iff.2 ha))
      (subset_closure (pt_half_iff.2 hb)) e1)
  have hhc : ContinuousOn h (QHbar ∩ ball (0 : ℂ) r) := by
    intro z hz
    have h1 : ContinuousWithinAt g (QHbar ∩ ball (0 : ℂ) r) z :=
      (hgc z ⟨hz.1, hb0 z hz.2⟩).mono fun w hw => ⟨hw.1, hb0 w hw.2⟩
    exact ContinuousAt.comp_continuousWithinAt (N4_5.continuousAt_value (hgne z hz.1 hz.2)) h1
  have hHo : IsOpen (QH ∩ ball (0 : ℂ) r) := hQHo.inter isOpen_ball
  have hhd : DifferentiableOn ℂ h (QH ∩ ball (0 : ℂ) r) := by
    intro z hz
    have hw := (hint z hz).1
    have hstrict : HasStrictDerivAt F' (deriv F' (h z)) (h z) :=
      (hF'd.analyticAt (hQHo.mem_nhds hw)).hasStrictDerivAt
    have hne : deriv F' (h z) ≠ 0 := deriv_ne_zero_of_injOn hQHo hF'd hF'i hw
    have hinv := hstrict.to_localInverse hne
    have hFz : DifferentiableAt ℂ F z := by
      have hne' : q.chart (pt z) ≠ pole := by
        rw [(hFdom z hz.1).2]; exact OnePoint.coe_ne_infty _
      exact hU.2.2.2.2 z (pt_half_iff.2 hz.1) hne'
    have hcz : ContinuousAt h z :=
      (hhc.mono fun w hw => ⟨hQHbar w hw.1, hw.2⟩).continuousAt (hHo.mem_nhds hz)
    have hev : h =ᶠ[𝓝 z] fun y => hstrict.localInverse F' _ (h z) hne (F y) := by
      have h1 := hcz.eventually (hstrict.eventually_left_inverse hne)
      filter_upwards [h1, hHo.mem_nhds hz] with y hy hyU
      rw [(hint y hyU).2] at hy
      exact hy.symm
    have h2 : DifferentiableAt ℂ (hstrict.localInverse F' _ (h z) hne) (F z) := by
      rw [← (hint z hz).2]
      exact hinv.hasDerivAt.differentiableAt
    exact ((h2.comp z hFz).congr_of_eventuallyEq hev).differentiableWithinAt
  have hRBC : InteractingSLE.R16.IsRealBoundaryConformal h (0 : ℝ) r := by
    refine ⟨by simpa using hhd, by simpa using hhc, by simpa using hreal, ?_, ?_⟩
    · intro z hz
      rw [Complex.ofReal_zero] at hz
      exact (hint z hz).1
    · intro z hz w hw he
      rw [Complex.ofReal_zero] at hz hw
      have h1 : F z = F w := by rw [← (hint z hz).2, ← (hint w hw).2, he]
      have e1 : q.chart (pt z) = q.chart (pt w) := by
        rw [(hFdom z hz.1).2, (hFdom w hw.1).2, h1]
      exact OnePoint.coe_injective (hi (subset_closure (pt_half_iff.2 hz.1))
        (subset_closure (pt_half_iff.2 hw.1)) e1)
  -- the reflected transition map
  set G := schwarzReflect h with hG
  have h0ball : ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := mem_ball_self hr0
  have hGd := hRBC.differentiableOn_schwarzReflect
  have hpos := hRBC.deriv_schwarzReflect_pos h0ball
  have hGh : ∀ z : ℂ, 0 ≤ z.im → G z = h z := fun z hz => by
    rw [hG]; unfold schwarzReflect; rw [if_pos hz]
  have hG0 : G ((0 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_zero, hGh 0 (by simp), hh]
    simp only [hg0]; rfl
  set a : ℝ := (deriv G ((0 : ℝ) : ℂ)).re with ha
  have ha0 : 0 < a := hpos.2
  -- the inverse coordinate tends to zero
  set φ := Function.invFunOn q.chart (closure half) with hφ
  set K0 := q.chart '' closure half with hK0
  have hφc : ContinuousOn φ K0 := continuousOn_invFunOn_image isClosed_closure hcc hi
  obtain ⟨hat, -, hinv, -⟩ := N7_4.atReal_realInv_props hq hqs hbase hent hext
  obtain ⟨hat', -, hinv', -⟩ := N7_4.atReal_realInv_props hq' hqs' hbase' hent' hext'
  have hrayK : ∀ x ∈ s.ray, realPt x ∈ K0 ∧ φ (realPt x) = realPt (q.realInv x) := by
    intro x hx
    have hu := (hinv x hx).1
    have hux : q.chart (realPt (q.realInv x)) = realPt x := by
      rw [(hat _ hu).2, (hinv x hx).2]
    have hcl : realPt (q.realInv x) ∈ closure half :=
      pt_mem_closure_half.2 (show (0 : ℝ) ≤ (((q.realInv x : ℝ) : ℂ)).im by simp)
    refine ⟨⟨_, hcl, hux⟩, ?_⟩
    have := hi.leftInvOn_invFunOn hcl
    rwa [hux] at this
  have hrealInv0 : Tendsto q.realInv (𝓝[s.ray] 0) (𝓝 0) := by
    have h0K : realPt 0 ∈ K0 := ⟨pt 0, h0cl, h00⟩
    have hφ0 : φ (realPt 0) = pt 0 := by
      have := hi.leftInvOn_invFunOn h0cl
      rwa [h00] at this
    have h1 : Tendsto (fun x : ℝ => realPt x) (𝓝[s.ray] 0) (𝓝[K0] (realPt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using (hrayK x hx).1
    have h2 := (hφc _ h0K).tendsto.comp h1
    rw [hφ0] at h2
    have h3 : Tendsto (fun x => realPt (q.realInv x)) (𝓝[s.ray] 0) (𝓝 (pt 0)) := by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (hrayK x hx).2
    have h4 := (N4_5.continuousAt_value hpne).tendsto.comp h3
    have h5 : Tendsto (fun x => (q.realInv x : ℂ)) (𝓝[s.ray] 0) (𝓝 ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero]; exact h4
    exact Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff.2 h5
  have hrayo : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  -- the transition identity
  have htrans : ∀ x ∈ s.ray, ((q.realInv x : ℝ) : ℂ) ∈ ball (0 : ℂ) r →
      q'.realInv x = (G (q.realInv x : ℂ)).re := by
    intro x hx hb
    set u := q.realInv x with hu
    have huc : q.chart (pt u) = realPt x := by
      rw [show pt (u : ℂ) = realPt u from rfl, (hat _ (hinv x hx).1).2, (hinv x hx).2]
    have hu' := (hinv' x hx).1
    have hu'c : q'.chart (realPt (q'.realInv x)) = realPt x := by
      rw [(hat' _ hu').2, (hinv' x hx).2]
    have hcl : realPt (q'.realInv x) ∈ closure half :=
      pt_mem_closure_half.2 (show (0 : ℝ) ≤ (((q'.realInv x : ℝ) : ℂ)).im by simp)
    have hgu : g u = realPt (q'.realInv x) := by
      show ψ (q.chart (pt u)) = _
      rw [huc, ← hu'c]; exact hi'.leftInvOn_invFunOn hcl
    rw [hGh _ (by simp), hh]
    simp only [hgu]
    rfl
  have hsmallu : ∀ᶠ x in 𝓝[s.ray] 0, ((q.realInv x : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    have h1 := hrealInv0.eventually (ball_mem_nhds (0 : ℝ) hr0)
    filter_upwards [h1] with x hx
    rw [mem_ball_zero_iff, Complex.norm_real]
    simpa using hx
  have hratio : ∀ᶠ x in 𝓝[s.ray] 0, sideD c' x / sideD c x
      = |(deriv G (q.realInv x : ℂ)).re * ((G (q.realInv x : ℂ)).re / q.realInv x)⁻¹| := by
    filter_upwards [self_mem_nhdsWithin, hsmallu] with x hx hb
    set u := q.realInv x with hu
    have hxb : realPt x ∈ q.base := hbase ▸ ⟨x, hx, rfl⟩
    obtain ⟨d, hd, hder⟩ := N6_6.realInv_hasDerivAt hq hxb
    have hus : u ∈ s.ray := (hinv x hx).1
    have hu0 : u ≠ 0 := by
      intro h0
      have : 0 < s.sign * u := hus
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    have hbr : ((u : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := by rwa [Complex.ofReal_zero]
    have hGat : HasDerivAt G (deriv G u) (u : ℂ) :=
      (hGd.differentiableAt (isOpen_ball.mem_nhds hbr)).hasDerivAt
    have hGr : HasDerivAt (fun t : ℝ => (G t).re) (deriv G u).re u := hGat.real_of_complex
    have hcomp := hGr.comp x hder
    have hev : q'.realInv =ᶠ[𝓝 x] fun y => (G (q.realInv y : ℂ)).re := by
      have h1 : ∀ᶠ y in 𝓝 x, ((q.realInv y : ℝ) : ℂ) ∈ ball (0 : ℂ) r :=
        (Complex.continuous_ofReal.continuousAt.comp hder.continuousAt).eventually
          (isOpen_ball.mem_nhds hb)
      filter_upwards [h1, hrayo.mem_nhds hx] with y hy hys using htrans y hys hy
    have hder' : HasDerivAt q'.realInv ((deriv G u).re * d) x :=
      hcomp.congr_of_eventuallyEq hev
    have hDc := N7_2Pocket.sideD_eq_single hs hc hdisj hx
    have hDc' := N7_2Pocket.sideD_eq_single hs' hc' hdisj' hx
    have hx0 : x ≠ 0 := by
      intro h0
      have : 0 < s.sign * x := hx
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    have hGu0 : (G (u : ℂ)).re ≠ 0 := by
      rw [← htrans x hx hb]
      intro h0
      have : 0 < s.sign * q'.realInv x := (hinv' x hx).1
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    rw [hDc', hDc, ← hqdef, ← hqdef', hder'.deriv, hder.deriv, htrans x hx hb, ← hu, ← abs_div]
    congr 1
    field_simp
  -- limits
  have hcu : Tendsto (fun x => ((q.realInv x : ℝ) : ℂ)) (𝓝[s.ray] 0) (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hrealInv0
  have hdlim : Tendsto (fun x => (deriv G (q.realInv x : ℂ)).re) (𝓝[s.ray] 0) (𝓝 a) := by
    have h1 : ContinuousAt (deriv G) ((0 : ℝ) : ℂ) :=
      (hGd.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds h0ball)
    exact (Complex.continuous_re.tendsto _).comp (h1.tendsto.comp hcu)
  have hqlim : Tendsto (fun x => (G (q.realInv x : ℂ)).re / q.realInv x) (𝓝[s.ray] 0) (𝓝 a) := by
    have hGat : HasDerivAt G (deriv G ((0 : ℝ) : ℂ)) ((0 : ℝ) : ℂ) :=
      (hGd.differentiableAt (isOpen_ball.mem_nhds h0ball)).hasDerivAt
    have hGr : HasDerivAt (fun t : ℝ => (G t).re) a 0 := hGat.real_of_complex
    have h1 := hGr.tendsto_slope_zero
    have h2 : Tendsto q.realInv (𝓝[s.ray] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hrealInv0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      intro h0
      have : 0 < s.sign * q.realInv x := (hinv x hx).1
      rw [mem_singleton_iff.1 h0, mul_zero] at this
      exact lt_irrefl _ this
    refine (h1.comp h2).congr fun x => ?_
    have h3 : (G ((0 : ℝ) : ℂ)).re = 0 := by rw [hG0, Complex.zero_re]
    simp only [Function.comp, zero_add, h3, sub_zero, smul_eq_mul]
    rw [inv_mul_eq_div]
  have hfin := (hdlim.mul (hqlim.inv₀ ha0.ne')).abs
  rw [mul_inv_cancel₀ ha0.ne', abs_one] at hfin
  exact hfin.congr' (hratio.mono fun x hx => hx.symm)

end IGBlueprint.Lib.N9_4
