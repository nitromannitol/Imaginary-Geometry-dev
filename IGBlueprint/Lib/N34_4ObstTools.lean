import IGBlueprint.Lib.N34_4LateDefs
import IGBlueprint.Lib.N34_4BdryExt
import IGBlueprint.Lib.N34_4BdryTopo

/-! Tools for the obstacles of the half-plane (node 34.4): the boundary extension exists, is a
closed map, is injective as soon as no point cuts the obstacle off the line, and a point that
is joined to a far point off the obstacle and off a long segment of the line is not filled. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

theorem ob_isOpen_H : IsOpen H := isOpen_lt continuous_const continuous_im

theorem ob_isClosed_Hbar : IsClosed Hbar := isClosed_le continuous_const continuous_im

theorem ob_H_sub : H ⊆ Hbar := fun z hz =>
  show (0:ℝ) ≤ z.im from le_of_lt (show (0:ℝ) < z.im from hz)

theorem ob_ofReal_mem (x : ℝ) : (x : ℂ) ∈ Hbar := show (0:ℝ) ≤ (x : ℂ).im by simp

theorem ob_cases {z : ℂ} (hz : z ∈ Hbar) : z ∈ H ∨ z = ((z.re : ℝ) : ℂ) := by
  rcases (show (0:ℝ) ≤ z.im from hz).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr (Complex.ext (by simp) (by simp [← h]))

/-- Points of the closed half-plane are limits of points of the half-plane in every ball. -/
theorem ob_closure_ball {ζ ξ : ℂ} {ρ : ℝ} (hζ : ζ ∈ Hbar) (h : dist ζ ξ < ρ) :
    ζ ∈ closure (H ∩ ball ξ ρ) := by
  have hcont : Continuous fun s : ℝ => ζ + (s : ℂ) * I := by fun_prop
  have h1 : Tendsto (fun s : ℝ => ζ + (s : ℂ) * I) (𝓝[>] 0) (𝓝 ζ) := by
    have := hcont.tendsto 0
    simp only [ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin, h1 (isOpen_ball.mem_nhds (mem_ball.2 h))] with s hs hb
  refine ⟨show (0:ℝ) < (ζ + (s : ℂ) * I).im from ?_, hb⟩
  have h2 : (0:ℝ) ≤ ζ.im := hζ
  have h3 : (0:ℝ) < s := hs
  simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  linarith

theorem ob_hull {B : Set ℂ} (hB : Obstacle44 B) : IsHPHull (fillH B) :=
  isHPHull_fillH_of_isPreconnected hB.1 hB.2.1

theorem ob_ext {B : Set ℂ} (hB : Obstacle44 B) : ∃ h, Ext44 B h := by
  obtain ⟨A, hA, hAc, hAl, hAi, ⟨a, haA, ha⟩, he⟩ := hB.2.2
  obtain ⟨h, h1, h2, h3, h4, h5, h6, h7⟩ := exists_bdry_ext (ob_hull hB) hA hAc hAl hAi haA ha he
    (ConformalImage.isMapOut_mapOut (ob_hull hB))
  exact ⟨h, h1, h2, h3, h4, h5, h6, h7⟩

section Ext
variable {B : Set ℂ} {h : ℂ → ℂ}

/-- The extension is large at large points of the closed half-plane. -/
theorem ob_proper (hh : Ext44 B h) (R : ℝ) : ∃ R' : ℝ, ∀ ζ ∈ Hbar, R' < ‖ζ‖ → R ≤ ‖h ζ‖ := by
  have h1 := hh.proper
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at h1
  have h2 := h1.eventually_ge_atTop R
  rw [eventually_inf_principal, ← comap_norm_atTop, eventually_comap] at h2
  obtain ⟨R', hR'⟩ := (h2.and (eventually_gt_atTop 0)).exists_forall_of_atTop
  have hH : ∀ z ∈ H, R' ≤ ‖z‖ → R ≤ ‖h z‖ := fun z hz hn => (hR' _ hn).1 z rfl hz
  refine ⟨R', fun ζ hζ hn => ?_⟩
  obtain ⟨κ, hκ, hκb⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const continuous_norm) ζ hn
  have h3 : ζ ∈ closure (H ∩ ball ζ κ) := ob_closure_ball hζ (by simpa using hκ)
  have h4 : ContinuousWithinAt h (H ∩ ball ζ κ) ζ :=
    (hh.cont ζ hζ).mono fun z hz => ob_H_sub hz.1
  have h5 : h ζ ∈ closure (h '' (H ∩ ball ζ κ)) := h4.mem_closure_image h3
  have h6 : IsClosed {w : ℂ | R ≤ ‖w‖} := isClosed_le continuous_const continuous_norm
  refine h6.closure_subset_iff.2 ?_ h5
  rintro _ ⟨z, hz, rfl⟩
  exact hH z hz.1 (le_of_lt (hκb hz.2))

/-- Every point of the closure of the exterior is a value of the extension. -/
theorem ob_closure_image (hh : Ext44 B h) {q : ℂ} (hq : q ∈ closure (H \ fillH B)) :
    ∃ ζ ∈ Hbar, h ζ = q := by
  obtain ⟨R', hR'⟩ := ob_proper hh (‖q‖ + 2)
  have hK : IsCompact (h '' (Hbar ∩ closedBall 0 R')) :=
    ((isCompact_closedBall _ _).inter_left ob_isClosed_Hbar).image_of_continuousOn
      (hh.cont.mono inter_subset_left)
  have h1 : q ∈ closure (h '' (Hbar ∩ closedBall 0 R')) := by
    rw [← hh.image] at hq
    rw [Metric.mem_closure_iff] at hq ⊢
    intro ε hε
    obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ := hq (min ε 1) (lt_min hε one_pos)
    refine ⟨h z, ⟨z, ⟨ob_H_sub hz, ?_⟩, rfl⟩, hd.trans_le (min_le_left _ _)⟩
    rw [mem_closedBall, dist_zero_right]
    by_contra hcon
    have h2 := hR' z (ob_H_sub hz) (not_le.1 hcon)
    have h3 := hd.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h3
    have h4 := norm_sub_norm_le (h z) q
    rw [norm_sub_rev] at h3
    linarith
  rw [hK.isClosed.closure_eq] at h1
  obtain ⟨ζ, hζ, he⟩ := h1
  exact ⟨ζ, hζ.1, he⟩

/-- Continuity of the inverse of an injective extension. -/
theorem ob_inv (hh : Ext44 B h) (hi : InjOn h Hbar) {ξ : ℂ} (hξ : ξ ∈ Hbar) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ κ > (0:ℝ), ∀ ζ ∈ Hbar, dist (h ζ) (h ξ) < κ → dist ζ ξ < ρ := by
  obtain ⟨R', hR'⟩ := ob_proper hh (‖h ξ‖ + 1)
  have hK : IsCompact (h '' ((Hbar ∩ closedBall 0 R') \ ball ξ ρ)) :=
    (((isCompact_closedBall _ _).inter_left ob_isClosed_Hbar).diff isOpen_ball).image_of_continuousOn
      (hh.cont.mono fun z hz => hz.1.1)
  have hn : h ξ ∉ h '' ((Hbar ∩ closedBall 0 R') \ ball ξ ρ) := by
    rintro ⟨z, hz, he⟩
    exact hz.2 (hi hz.1.1 hξ he ▸ mem_ball_self hρ)
  obtain ⟨κ, hκ, hκb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hn
  refine ⟨min κ 1, lt_min hκ one_pos, fun ζ hζ hd => ?_⟩
  by_contra hcon
  by_cases hb : ζ ∈ closedBall (0:ℂ) R'
  · exact hκb (mem_ball.2 (hd.trans_le (min_le_left _ _))) ⟨ζ, ⟨⟨hζ, hb⟩, hcon⟩, rfl⟩
  · rw [mem_closedBall, dist_zero_right, not_le] at hb
    have h1 := hR' ζ hζ hb
    have h2 := hd.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h2
    have h3 := norm_sub_norm_le (h ζ) (h ξ)
    linarith

/-- The germ of the exterior at a boundary value: one connected set in a given neighbourhood
whose closure contains all nearby points of the closure of the exterior. -/
theorem ob_germ (hh : Ext44 B h) (hi : InjOn h Hbar) {p : ℂ} (hp : p ∈ closure (H \ fillH B))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ (H \ fillH B) ∩ ball p ε ∧ ∃ κ > (0:ℝ),
      ∀ q ∈ closure (H \ fillH B), dist q p < κ → q ∈ closure S := by
  obtain ⟨ξ, hξ, rfl⟩ := ob_closure_image hh hp
  obtain ⟨ρ, hρ, hρb⟩ := Metric.continuousWithinAt_iff.1 (hh.cont ξ hξ) ε hε
  obtain ⟨κ, hκ, hκb⟩ := ob_inv hh hi hξ hρ
  refine ⟨h '' (H ∩ ball ξ ρ), ?_, ?_, κ, hκ, ?_⟩
  · exact ((convex_halfSpace_im_gt 0).inter (convex_ball ξ ρ)).isPreconnected.image h
      (hh.cont.mono fun z hz => ob_H_sub hz.1)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hh.image ▸ ⟨z, hz.1, rfl⟩, mem_ball.2 (hρb (ob_H_sub hz.1) hz.2)⟩
  · intro q hq hd
    obtain ⟨ζ, hζ, rfl⟩ := ob_closure_image hh hq
    have h1 := ob_closure_ball hζ (hκb ζ hζ hd)
    exact ((hh.cont ζ hζ).mono fun z hz => ob_H_sub hz.1).mem_closure_image h1

/-- If no point cuts the obstacle off the line, then the extension is injective up to the line. -/
theorem ob_injOn (hh : Ext44 B h) (hBc : IsClosed B) (hBi : ∀ z ∈ B, 0 ≤ z.im)
    (hr : ∀ p : ℂ, 0 ≤ p.im → IsPreconnected ((B ∪ Restart.lowerHalf) \ {p})) :
    InjOn h Hbar := by
  have hcl : ∀ x : ℝ, h x ∈ closure (h '' H) := fun x => by
    have h1 : (x:ℂ) ∈ closure H := by
      have := ob_closure_ball (ob_ofReal_mem x) (ξ := (x:ℂ)) (ρ := 1) (by simp)
      exact closure_mono inter_subset_left this
    exact ((hh.cont x (ob_ofReal_mem x)).mono ob_H_sub).mem_closure_image h1
  have him : ∀ x : ℝ, 0 ≤ (h x).im := fun x => by
    have h1 : h '' H ⊆ Hbar := by
      rw [hh.image]; exact fun z hz => ob_H_sub hz.1
    exact closure_minimal h1 ob_isClosed_Hbar (hcl x)
  have hout : ∀ x : ℝ, h x ∉ h '' H := fun x => by rw [hh.image]; exact hh.line x
  have hob : ∀ x : ℝ, h x ∈ B ∪ Restart.lowerHalf := by
    intro x
    by_contra hcon
    have h1 : h x ∈ H \ closure B := by
      refine ⟨?_, fun h2 => hcon (Or.inl (hBc.closure_eq ▸ h2))⟩
      by_contra h2
      exact hcon (Or.inr (show (h x).im ≤ 0 from not_lt.1 h2))
    have hUo : IsOpen (H \ closure B) := ob_isOpen_H.sdiff isClosed_closure
    have hC : connectedComponentIn (H \ closure B) (h x) ∈ 𝓝 (h x) :=
      (hUo.connectedComponentIn).mem_nhds (mem_connectedComponentIn h1)
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 (hcl x) _ hC
    rw [hh.image] at hw2
    refine hh.line x ⟨h1.1, ?_⟩
    rintro ⟨-, h3 | h3⟩
    · exact h1.2 h3
    · refine hw2.2 ⟨hw2.1, Or.inr ?_⟩
      change Bornology.IsBounded (connectedComponentIn (H \ closure B) w)
      rw [← connectedComponentIn_eq hw1]
      exact h3
  have key : ∀ x1 x2 : ℝ, x1 < x2 → h x1 ≠ h x2 := by
    intro x1 x2 hlt he
    refine bdry_inj hh.cont hh.holo hh.inj hout hh.proper hlt he fun x _ hne => ?_
    refine ⟨(B ∪ Restart.lowerHalf) \ {h x1}, hr _ (him x1), ⟨hob x, hne⟩, ?_, ?_, ?_⟩
    · intro hb
      obtain ⟨R, hR⟩ := hb.subset_ball 0
      obtain ⟨R1, h1, h2⟩ : ∃ R1 : ℝ, |R| + 1 < R1 ∧ -((R1:ℂ) * I) ≠ h x1 := by
        by_cases hx : -(((|R| + 2 : ℝ):ℂ) * I) = h x1
        · refine ⟨|R| + 3, by linarith, fun h3 => ?_⟩
          have := congrArg Complex.im (h3.trans hx.symm)
          simp at this
        · exact ⟨|R| + 2, by linarith, hx⟩
      have h3 : -((R1:ℂ) * I) ∈ (B ∪ Restart.lowerHalf) \ {h x1} := by
        refine ⟨Or.inr ?_, h2⟩
        change (-((R1:ℂ) * I)).im ≤ 0
        simp
        linarith [abs_nonneg R]
      have h4 := hR h3
      rw [mem_ball, dist_zero_right, norm_neg, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs] at h4
      linarith [le_abs_self R, le_abs_self R1]
    · rw [Set.disjoint_left]
      rintro z ⟨hz | hz, -⟩ h0 <;>
        obtain ⟨h1, h2⟩ : z ∈ H \ fillH B := (Set.ext_iff.1 hh.image z).1 h0
      · exact h2 ⟨h1, Or.inl (subset_closure hz)⟩
      · exact absurd (show (0:ℝ) < z.im from h1) (not_lt.2 hz)
    · exact fun h1 => h1.2 rfl
  intro z hz w hw he
  rcases ob_cases hz with h1 | h1 <;> rcases ob_cases hw with h2 | h2
  · exact hh.inj h1 h2 he
  · rw [h2] at he
    exact absurd ⟨z, h1, he⟩ (hout _)
  · rw [h1] at he
    exact absurd ⟨w, h2, he.symm⟩ (hout _)
  · rw [h1, h2] at he ⊢
    rcases lt_trichotomy z.re w.re with h3 | h3 | h3
    · exact absurd he (key _ _ h3)
    · rw [h3]
    · exact absurd he.symm (key _ _ h3)

end Ext

theorem ob_lower_diff {p : ℂ} (hp : 0 ≤ p.im) : IsPreconnected (Restart.lowerHalf \ {p}) := by
  have h1 : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
  refine h1.subset_closure ?_ ?_
  · intro z hz
    have hz' : z.im < 0 := hz
    refine ⟨show z.im ≤ 0 from hz'.le, fun h => ?_⟩
    rw [mem_singleton_iff.1 h] at hz'
    exact absurd hz' (not_lt.2 hp)
  · intro z hz
    have h2 : closure {z : ℂ | z.im < 0} = {z : ℂ | z.im ≤ 0} := by
      have := closure_setOfPred_im_lt 0
      exact this
    rw [h2]
    exact hz.1

/-- If every point of the obstacle can reach the line inside the obstacle without passing
through `p`, then `p` does not cut the obstacle. -/
theorem ob_robust {B : Set ℂ} {p : ℂ} (hp : 0 ≤ p.im)
    (hr : ∀ q ∈ B, q ≠ p → ∃ S ⊆ B, IsPreconnected S ∧ q ∈ S ∧ p ∉ S ∧ ∃ r ∈ S, r.im = 0) :
    IsPreconnected ((B ∪ Restart.lowerHalf) \ {p}) := by
  have hb : (-I : ℂ) ∈ Restart.lowerHalf \ {p} := by
    refine ⟨show ((-I : ℂ)).im ≤ 0 by simp, fun h => ?_⟩
    rw [← mem_singleton_iff.1 h] at hp
    simp at hp
    linarith
  refine isPreconnected_of_forall (-I) fun q hq => ?_
  have hsub : Restart.lowerHalf \ {p} ⊆ (B ∪ Restart.lowerHalf) \ {p} :=
    fun z hz => ⟨Or.inr hz.1, hz.2⟩
  rcases hq.1 with h1 | h1
  · obtain ⟨S, hSB, hSc, hqS, hpS, r, hrS, hr0⟩ := hr q h1 hq.2
    refine ⟨(Restart.lowerHalf \ {p}) ∪ S, union_subset hsub fun z hz =>
      ⟨Or.inl (hSB hz), fun h => hpS (mem_singleton_iff.1 h ▸ hz)⟩, Or.inl hb, Or.inr hqS, ?_⟩
    exact (ob_lower_diff hp).union r
      ⟨le_of_eq hr0, fun h => hpS (mem_singleton_iff.1 h ▸ hrS)⟩ hrS hSc
  · exact ⟨_, hsub, hb, ⟨h1, hq.2⟩, ob_lower_diff hp⟩

theorem ob_preconnected {B : Set ℂ}
    (hr : ∀ q ∈ B, ∃ S ⊆ B, IsPreconnected S ∧ q ∈ S ∧ ∃ r ∈ S, r.im = 0) :
    IsPreconnected (B ∪ Restart.lowerHalf) := by
  have hl : IsPreconnected Restart.lowerHalf := (convex_halfSpace_im_le 0).isPreconnected
  refine isPreconnected_of_forall (-I) fun q hq => ?_
  have hb : (-I : ℂ) ∈ Restart.lowerHalf := show ((-I : ℂ)).im ≤ 0 by simp
  rcases hq with h1 | h1
  · obtain ⟨S, hSB, hSc, hqS, r, hrS, hr0⟩ := hr q h1
    exact ⟨Restart.lowerHalf ∪ S, union_subset subset_union_right (hSB.trans subset_union_left),
      Or.inl hb, Or.inr hqS, hl.union r (le_of_eq hr0) hrS hSc⟩
  · exact ⟨_, subset_union_right, hb, h1, hl⟩

/-- The segment `[-L, L]` of the line. -/
def lineSeg (L : ℝ) : Set ℂ := Complex.ofReal '' Icc (-L) L

theorem isCompact_lineSeg (L : ℝ) : IsCompact (lineSeg L) :=
  isCompact_Icc.image continuous_ofReal

theorem lineSeg_sub (L : ℝ) : lineSeg L ⊆ closedBall 0 L := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs]
  exact abs_le.2 hx

/-- The part of the half-plane off a closed ball is preconnected. -/
theorem ob_far_connected {L : ℝ} (hL : 0 ≤ L) : IsPreconnected (H ∩ (closedBall (0:ℂ) L)ᶜ) := by
  have e : H ∩ (closedBall (0:ℂ) L)ᶜ
      = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) '' (Ioi L ×ˢ Ioo 0 π) := by
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hb
      refine ⟨(‖z‖, arg z), ⟨hb, ?_, ?_⟩, ?_⟩
      · exact lt_of_le_of_ne (arg_nonneg_iff.2 (le_of_lt hz)) fun h => by
          have h1 := (arg_eq_zero_iff.1 h.symm).2
          exact (ne_of_gt (show (0:ℝ) < z.im from hz)) h1
      · exact lt_of_le_of_ne (arg_le_pi z) fun h => by
          have h1 := (arg_eq_pi_iff.1 h).2
          exact (ne_of_gt (show (0:ℝ) < z.im from hz)) h1
      · exact norm_mul_exp_arg_mul_I z
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hr0 : 0 < r := lt_of_le_of_lt hL hr
      constructor
      · change 0 < ((r : ℂ) * Complex.exp ((θ : ℂ) * I)).im
        rw [im_ofReal_mul, exp_ofReal_mul_I_im]
        exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
      · rw [mem_compl_iff, mem_closedBall, dist_zero_right, norm_mul, norm_exp_ofReal_mul_I,
          mul_one, norm_real, Real.norm_of_nonneg hr0.le, not_le]
        exact hr
  rw [e]
  refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  fun_prop

theorem ob_far_unbounded (L : ℝ) : ¬ Bornology.IsBounded (H ∩ (closedBall (0:ℂ) L)ᶜ) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  have h1 : (((|L| + |R| + 1 : ℝ) : ℂ) * I) ∈ H ∩ (closedBall (0:ℂ) L)ᶜ := by
    constructor
    · change 0 < ((((|L| + |R| + 1 : ℝ) : ℂ)) * I).im
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      positivity
    · rw [mem_compl_iff, mem_closedBall, dist_zero_right, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity), not_le]
      linarith [le_abs_self L, abs_nonneg R]
  have h2 := hR h1
  rw [mem_ball, dist_zero_right, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
  linarith [le_abs_self R, abs_nonneg L]

/-- **A point joined to a far point is not filled.** -/
theorem ob_notMem_fillH {B : Set ℂ} {L : ℝ} (hL : 0 ≤ L) (hBc : IsClosed B)
    (hBL : B ⊆ closedBall 0 L) {z w : ℂ} (hz : z ∈ H) (hw : w ∉ closedBall (0:ℂ) L)
    (h : w ∈ connectedComponentIn (lineSeg L ∪ B)ᶜ z) : z ∉ fillH B := by
  have hzA : z ∈ (lineSeg L ∪ B)ᶜ := by
    by_contra h1
    rw [connectedComponentIn_eq_empty h1] at h
    exact h
  have hzB : z ∈ H \ closure B := ⟨hz, fun h1 => hzA (Or.inr (hBc.closure_eq ▸ h1))⟩
  set F := H ∩ (closedBall (0:ℂ) L)ᶜ with hF
  have hFB : F ⊆ H \ closure B := fun q hq =>
    ⟨hq.1, fun h1 => hq.2 (hBL (hBc.closure_eq ▸ h1))⟩
  set C := connectedComponentIn (H \ closure B) z with hC
  have hUo : IsOpen (H \ closure B) := ob_isOpen_H.sdiff isClosed_closure
  have hCo : IsOpen C := hUo.connectedComponentIn
  have hzC : z ∈ C := mem_connectedComponentIn hzB
  suffices hne : (C ∩ F).Nonempty by
    obtain ⟨q, hqC, hqF⟩ := hne
    rintro ⟨-, h1 | h1⟩
    · exact hzB.2 h1
    · refine ob_far_unbounded L (h1.subset ?_)
      have h2 : C = connectedComponentIn (H \ closure B) q := connectedComponentIn_eq hqC
      change F ⊆ C
      rw [h2]
      exact (ob_far_connected hL).subset_connectedComponentIn hqF hFB
  by_contra hcon
  have hd : ∀ q ∈ C, q ∉ F := fun q hq h1 => hcon ⟨q, hq, h1⟩
  have hWp : IsPreconnected (connectedComponentIn (lineSeg L ∪ B)ᶜ z) :=
    isPreconnected_connectedComponentIn
  have hsub : connectedComponentIn (lineSeg L ∪ B)ᶜ z ⊆ C := by
    refine hWp.subset_of_closure_inter_subset hCo ⟨z, mem_connectedComponentIn hzA, hzC⟩ ?_
    rintro q ⟨hq1, hq2⟩
    have hq3 := connectedComponentIn_subset _ _ hq2
    have hqB : q ∉ closure B := fun h1 => hq3 (Or.inr (hBc.closure_eq ▸ h1))
    have hqi : 0 ≤ q.im := closure_minimal
      (fun p hp => ob_H_sub (connectedComponentIn_subset _ _ hp).1) ob_isClosed_Hbar hq1
    rcases ob_cases hqi with h1 | h1
    · have h2 : connectedComponentIn (H \ closure B) q ∈ 𝓝 q :=
        (hUo.connectedComponentIn).mem_nhds (mem_connectedComponentIn ⟨h1, hqB⟩)
      obtain ⟨p, hp1, hp2⟩ := mem_closure_iff_nhds.1 hq1 _ h2
      have h3 : C = connectedComponentIn (H \ closure B) q := by
        rw [connectedComponentIn_eq hp1]; exact connectedComponentIn_eq hp2
      rw [h3]
      exact mem_connectedComponentIn ⟨h1, hqB⟩
    · exfalso
      have h2 : q ∈ (closedBall (0:ℂ) L)ᶜ := by
        rw [mem_compl_iff, mem_closedBall, dist_zero_right]
        intro h3
        refine hq3 (Or.inl ⟨q.re, abs_le.1 ?_, h1.symm⟩)
        rw [h1, norm_real, Real.norm_eq_abs] at h3
        exact h3
      obtain ⟨p, hp1, hp2⟩ := mem_closure_iff_nhds.1 hq1 _
        (isClosed_closedBall.isOpen_compl.mem_nhds h2)
      exact hd p hp2 ⟨(connectedComponentIn_subset _ _ hp2).1, hp1⟩
  exact hd w (hsub h) ⟨(connectedComponentIn_subset _ _ (hsub h)).1, hw⟩

end IGBlueprint.Lib.N34_4
