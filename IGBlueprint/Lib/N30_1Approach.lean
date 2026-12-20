import IGBlueprint.Lib.N30_1Disk

/-!
# Node 30.1: the chart-side approach condition

* Near a boundary point a circular domain is locally preconnected (`circular_loc`). At a hole
  the piece `ball x δ \ closedBall a r` is the image of a convex set under the inversion
  `w ↦ a + w⁻¹` (`preconnected_ball_diff_closedBall`).
* A continuous map on the domain, continuous up to `x`, whose values near `f x` avoid a Jordan
  curve `Γ`, sends every small preconnected neighbourhood of `x` to one side of `Γ`. If points
  near `x` go frequently inside, then eventually all do (`approach_of_preconnected`).
* For a face `jordanIn (arc u ∪ arc v)` with `f x` on the open arc of `u` and the values of `f`
  off `arc u`, this is the approach clause of `oneSidedAccess` (`approach_of_face`), also for the
  coordinate of an extended chart (`approach_of_chart`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N30_1Approach

open IGBlueprint
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

/-! ## Inversion of a disk outside a circle -/

/-- The quadratic of the inverted disk. -/
def q (y : ℂ) (c : ℝ) (w : ℂ) : ℝ :=
  1 - 2 * (y.re * w.re - y.im * w.im) + c * (w.re ^ 2 + w.im ^ 2)

lemma convex_q {y : ℂ} {c : ℝ} (hc : 0 ≤ c) : Convex ℝ {w : ℂ | q y c w < 0} := by
  have hconv : ConvexOn ℝ univ (q y c) := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    simp only [q, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]
    have ht' : t = 1 - s := by linarith
    subst ht'
    have h1 : 0 ≤ c * (s * (1 - s)) * ((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) :=
      mul_nonneg (mul_nonneg hc (mul_nonneg hs ht)) (by positivity)
    nlinarith [h1]
  simpa using hconv.convex_lt 0

lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma inv_dist_iff {a x w : ℂ} {r δ : ℝ} (hr : ‖x - a‖ = r) (hw : w ≠ 0) (hδ : 0 ≤ δ) :
    dist (a + w⁻¹) x < δ ↔ q (x - a) (r ^ 2 - δ ^ 2) w < 0 := by
  set y := x - a
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e1 : dist (a + w⁻¹) x = ‖1 - y * w‖ / ‖w‖ := by
    rw [dist_eq_norm, show a + w⁻¹ - x = (1 - y * w) * w⁻¹ by
      field_simp; simp only [y]; ring, norm_mul, norm_inv, div_eq_mul_inv]
  rw [e1, div_lt_iff₀ hn, ← sq_lt_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    norm_sq_eq, norm_sq_eq]
  have hy : r ^ 2 = y.re ^ 2 + y.im ^ 2 := by rw [← hr, norm_sq_eq]
  simp only [q, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.sub_im, Complex.one_im,
    Complex.mul_im]
  rw [hy]
  constructor <;> intro h <;> nlinarith [h]

/-- **A disk minus a closed disk through its center is preconnected.** -/
theorem preconnected_ball_diff_closedBall {a x : ℂ} {r δ : ℝ} (hr : ‖x - a‖ = r) (hδ : 0 < δ)
    (hδr : δ < r) : IsPreconnected (ball x δ \ closedBall a r) := by
  have hr0 : 0 < r := hδ.trans hδr
  set T : Set ℂ := ball 0 r⁻¹ ∩ {w | q (x - a) (r ^ 2 - δ ^ 2) w < 0}
  have hT : Convex ℝ T :=
    (convex_ball _ _).inter (convex_q (by nlinarith))
  have hT0 : ∀ w ∈ T, w ≠ 0 := by
    rintro w hw rfl
    have := hw.2
    simp [q] at this
    linarith
  have himg : ball x δ \ closedBall a r = (fun w => a + w⁻¹) '' T := by
    ext z
    constructor
    · rintro ⟨hz1, hz2⟩
      have hza : r < ‖z - a‖ := by
        simpa [mem_closedBall, dist_eq_norm, not_le] using hz2
      have hne : z - a ≠ 0 := norm_pos_iff.1 (hr0.trans hza)
      refine ⟨(z - a)⁻¹, ⟨?_, ?_⟩, by simp⟩
      · rw [mem_ball, dist_zero_right, norm_inv]
        exact inv_strictAnti₀ hr0 hza
      · have := (inv_dist_iff (a := a) (x := x) hr (inv_ne_zero hne) hδ.le).1
        simp only [inv_inv, add_sub_cancel] at this
        exact this (mem_ball.1 hz1)
    · rintro ⟨w, hw, rfl⟩
      have hw0 := hT0 w hw
      refine ⟨mem_ball.2 ((inv_dist_iff hr hw0 hδ.le).2 hw.2), ?_⟩
      have h1 : ‖w‖ < r⁻¹ := by simpa using hw.1
      have h2 : r < ‖w⁻¹‖ := by
        rw [norm_inv]
        have := inv_strictAnti₀ (norm_pos_iff.2 hw0) h1
        rwa [inv_inv] at this
      simpa [mem_closedBall, dist_eq_norm, not_le] using h2
  rw [himg]
  refine hT.isPreconnected.image _ ?_
  exact continuousOn_const.add (continuousOn_inv₀.mono fun w hw => hT0 w hw)

/-! ## Local preconnectedness of circular domains -/

/-- Near a boundary point, there is just one circle. The domain is either its inside
or its outside within that neighborhood. -/
theorem circular_local_shape {l : ℕ} (a : Fin l → ℂ) (r : Fin l → ℝ)
    (hpos : ∀ i, 0 < r i ∧ closedBall (a i) (r i) ⊆ D)
    (hdisj : ∀ i j, i ≠ j → Disjoint (closedBall (a i) (r i)) (closedBall (a j) (r j)))
    {x : ℂ} (hx : x ∈ frontier (D \ ⋃ i, closedBall (a i) (r i))) :
    ∃ b : ℂ, ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧ x ∈ sphere b R ∧
      ((D \ ⋃ i, closedBall (a i) (r i)) ∩ ball x ε = ball x ε ∩ ball b R ∨
       (D \ ⋃ i, closedBall (a i) (r i)) ∩ ball x ε = ball x ε \ closedBall b R) := by
  set K := fun i => closedBall (a i) (r i)
  have hKc : ∀ i, IsClosed (K i) := fun _ => isClosed_closedBall
  have hOopen : IsOpen (D \ ⋃ i, K i) := isOpen_ball.sdiff (isClosed_iUnion_of_finite hKc)
  have hxc : x ∈ closure (D \ ⋃ i, K i) := frontier_subset_closure hx
  have hxO : x ∉ D \ ⋃ i, K i := (hOopen.frontier_eq ▸ hx).2
  by_cases hK : ∃ i, x ∈ K i
  · obtain ⟨i, hi⟩ := hK
    have hxs : x ∈ sphere (a i) (r i) := by
      apply mem_sphere.mpr
      refine le_antisymm (mem_closedBall.mp hi) (not_lt.1 fun hlt => ?_)
      have hn := isOpen_ball.mem_nhds (mem_ball.mpr hlt)
      obtain ⟨z, hzb, hzO⟩ := mem_closure_iff_nhds.mp hxc _ hn
      exact hzO.2 (mem_iUnion.mpr ⟨i, ball_subset_closedBall hzb⟩)
    have hC : IsClosed (⋃ j ∈ ({i}ᶜ : Set (Fin l)), K j) :=
      (Set.toFinite _).isClosed_biUnion fun j _ => hKc j
    have hxC : x ∉ ⋃ j ∈ ({i}ᶜ : Set (Fin l)), K j := by
      simp only [mem_iUnion, not_exists]
      intro j hj hxj
      exact disjoint_left.mp (hdisj i j (Ne.symm hj)) hi hxj
    obtain ⟨ρ, hρ, hρC⟩ := Metric.isOpen_iff.mp hC.isOpen_compl x hxC
    obtain ⟨ρ', hρ', hρD⟩ := Metric.isOpen_iff.mp isOpen_ball x ((hpos i).2 hi)
    let δ := min ρ ρ'
    refine ⟨a i, r i, δ, (hpos i).1, by positivity, hxs, Or.inr ?_⟩
    ext z
    constructor
    · rintro ⟨⟨_, hz⟩, hzb⟩
      exact ⟨hzb, fun h => hz (mem_iUnion.mpr ⟨i, h⟩)⟩
    · rintro ⟨hzb, hzi⟩
      refine ⟨⟨hρD (ball_subset_ball (min_le_right _ _) hzb), ?_⟩, hzb⟩
      simp only [mem_iUnion, not_exists]
      intro j hzj
      by_cases hji : j = i
      · subst j; exact hzi hzj
      · exact hρC (ball_subset_ball (min_le_left _ _) hzb) (mem_iUnion₂.mpr ⟨j, hji, hzj⟩)
  · have hxU : x ∉ ⋃ j, K j := by simpa only [mem_iUnion] using hK
    have hxs : x ∈ sphere (0 : ℂ) 1 := by
      have hc : x ∈ closure D := closure_mono sdiff_subset hxc
      change x ∈ closure (ball (0 : ℂ) 1) at hc
      rw [closure_ball _ one_ne_zero] at hc
      exact mem_sphere.mpr ((mem_closedBall.mp hc).antisymm (le_of_not_gt
        fun h => hxO ⟨mem_ball.mpr h, hxU⟩))
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp (isClosed_iUnion_of_finite hKc).isOpen_compl x hxU
    refine ⟨0, 1, ρ, one_pos, hρ, hxs, Or.inl ?_⟩
    ext z
    constructor
    · rintro ⟨⟨hzD, _⟩, hzb⟩; exact ⟨hzb, hzD⟩
    · rintro ⟨hzb, hzD⟩; exact ⟨⟨hzD, hρU hzb⟩, hzb⟩

/-- **A circular domain is locally preconnected at its boundary points.** -/
theorem circular_loc {l : ℕ} (a : Fin l → ℂ) (r : Fin l → ℝ)
    (hpos : ∀ i, 0 < r i ∧ closedBall (a i) (r i) ⊆ D)
    (hdisj : ∀ i j, i ≠ j → Disjoint (closedBall (a i) (r i)) (closedBall (a j) (r j)))
    {x : ℂ} (hx : x ∈ frontier (D \ ⋃ i, closedBall (a i) (r i))) :
    ∀ ε > 0, ∃ δ, 0 < δ ∧ δ ≤ ε ∧
      IsPreconnected ((D \ ⋃ i, closedBall (a i) (r i)) ∩ ball x δ) := by
  obtain ⟨b, R, ρ, hR, hρ, hxS, hshape⟩ := circular_local_shape a r hpos hdisj hx
  intro ε hε
  let O := D \ ⋃ i, closedBall (a i) (r i)
  let δ := min (min ε ρ) (R / 2)
  have hδ : 0 < δ := by positivity
  have hδρ : ball x δ ⊆ ball x ρ := ball_subset_ball
    ((min_le_left _ _).trans (min_le_right _ _))
  have heq : O ∩ ball x δ = (O ∩ ball x ρ) ∩ ball x δ := by
    rw [inter_assoc, inter_eq_right.mpr hδρ]
  refine ⟨δ, hδ, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  rw [heq]
  rcases hshape with h | h
  · rw [h, inter_right_comm, inter_eq_right.mpr hδρ]
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  · rw [h]
    have hEq : (ball x ρ \ closedBall b R) ∩ ball x δ = ball x δ \ closedBall b R := by
      ext z
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hδρ h.1, h.2⟩, h.1⟩⟩
    rw [hEq]
    exact preconnected_ball_diff_closedBall (by simpa [dist_eq_norm] using mem_sphere.mp hxS)
      hδ ((min_le_right _ _).trans_lt (by linarith))

/-! ## The approach condition -/

/-- **Approach through a preconnected neighbourhood.** -/
theorem approach_of_preconnected {O Γ : Set ℂ} {f : ℂ → ℂ} {x : ℂ} (hΓ : IsJordanCurve Γ)
    (hloc : ∀ ε > 0, ∃ δ, 0 < δ ∧ δ ≤ ε ∧ IsPreconnected (O ∩ ball x δ))
    (hfO : ContinuousOn f O) (hfx : ContinuousWithinAt f O x)
    (hav : ∃ ε > 0, ∀ z ∈ O, f z ∈ ball (f x) ε → f z ∉ Γ)
    (hfreq : ∃ᶠ z in 𝓝[O] x, f z ∈ jordanIn Γ) :
    ∀ᶠ z in 𝓝[O] x, f z ∈ jordanIn Γ := by
  obtain ⟨ε, hε, hεΓ⟩ := hav
  obtain ⟨η, hη, hηf⟩ := Metric.continuousWithinAt_iff.1 hfx ε hε
  obtain ⟨δ, hδ, hδη, hN⟩ := hloc η hη
  set N := O ∩ ball x δ
  have hNf : ∀ z ∈ N, f z ∈ ball (f x) ε := fun z hz =>
    mem_ball.2 (hηf hz.1 (lt_of_lt_of_le (mem_ball.1 hz.2) hδη))
  have hev : ∀ᶠ z in 𝓝[O] x, z ∈ N := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)]
      with z h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨z₀, hz₀J, hz₀N⟩ := (hfreq.and_eventually hev).exists
  have hpre : IsPreconnected (f '' N) := hN.image f (hfO.mono inter_subset_left)
  have hdis : Disjoint (f '' N) Γ := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩
    exact hεΓ z hz.1 (hNf z hz)
  have hsub := InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hΓ hpre hdis ⟨f z₀, ⟨z₀, hz₀N, rfl⟩, hz₀J⟩
  filter_upwards [hev] with z hz
  exact hsub ⟨z, hz, rfl⟩

/-- **The approach condition at a face.** Let `u, v` be arcs from `a` to `b` meeting only at
their ends, `f x` on the open arc of `u`, and `f` with values in a set `A` disjoint from
`arc u`. If points of `O` near `x` go frequently inside the face, they eventually all do. -/
theorem approach_of_face {O A : Set ℂ} {f : ℂ → ℂ} {x : ℂ} {u v : ℝ → ℂ} {a b : ℂ}
    (hloc : ∀ ε > 0, ∃ δ, 0 < δ ∧ δ ≤ ε ∧ IsPreconnected (O ∩ ball x δ))
    (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) (huv : arc u ∩ arc v ⊆ {a, b})
    (hfO : ContinuousOn f O) (hfx : ContinuousWithinAt f O x) (hmaps : MapsTo f O A)
    (hA : Disjoint A (arc u)) (hpx : f x ∈ arcInt u)
    (hfreq : ∃ᶠ z in 𝓝[O] x, f z ∈ jordanIn (arc u ∪ arc v)) :
    ∀ᶠ z in 𝓝[O] x, f z ∈ jordanIn (arc u ∪ arc v) := by
  have hΓ := isJordanCurve_arc_union hu hv huv
  refine approach_of_preconnected hΓ hloc hfO hfx ?_ hfreq
  -- `f x` is off `arc v`
  have hpv : f x ∉ arc v := by
    intro hp
    obtain ⟨τ, hτ, hτe⟩ := hpx
    have hab := huv ⟨⟨τ, Ioo_subset_Icc_self hτ, hτe⟩, hp⟩
    rcases hab with h | h
    · have := hu.2.1 (Ioo_subset_Icc_self hτ) (left_mem_Icc.2 zero_le_one)
        (hτe.trans (h.trans hu.2.2.1.symm))
      exact hτ.1.ne' this
    · have := hu.2.1 (Ioo_subset_Icc_self hτ) (right_mem_Icc.2 zero_le_one)
        (hτe.trans (h.trans hu.2.2.2.symm))
      exact hτ.2.ne this
  have hvc : IsCompact (arc v) := isCompact_Icc.image_of_continuousOn hv.1
  obtain ⟨ε, hε, hεv⟩ : ∃ ε > 0, ball (f x) ε ∩ arc v = ∅ := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hvc.isClosed.isOpen_compl (f x) hpv
    exact ⟨ε, hε, Set.eq_empty_iff_forall_notMem.2 fun z hz => h hz.1 hz.2⟩
  refine ⟨ε, hε, fun z hz hzb hzΓ => ?_⟩
  rcases hzΓ with h | h
  · exact Set.disjoint_left.1 hA (hmaps hz) h
  · exact (Set.eq_empty_iff_forall_notMem.1 hεv) (f z) ⟨hzb, h⟩

/-! ## The coordinate of an extended chart -/

lemma continuousAt_value {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  rw [← N17_2Chart.pt_value hp]
  show ContinuousAt value ((value p : OnePoint ℂ))
  rw [OnePoint.continuousAt_coe]
  exact continuousAt_id

lemma pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

lemma value_pt (z : ℂ) : value (pt z) = z := rfl

/-- The coordinate of a chart `G` extended to the closure of `pt '' O`: continuous on `O`, with
values in `A`, and continuous up to a boundary point `x` sent to a finite point. -/
theorem chart_props {O A : Set ℂ} {G : SphereMap} (hG : Extended G (pt '' O) (pt '' A))
    {x : ℂ} (hx : x ∈ closure O) {p : ℂ} (hGx : G (pt x) = pt p) :
    ContinuousOn (localCoord G) O ∧ MapsTo (localCoord G) O A ∧
      ContinuousWithinAt (localCoord G) O x ∧ localCoord G x = p := by
  obtain ⟨⟨-, -, hbij, -, -⟩, hcont⟩ := hG
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hmapsO : ∀ z ∈ O, G (pt z) ∈ pt '' A := fun z hz => hbij.1 ⟨z, hz, rfl⟩
  have hclo : ∀ z ∈ closure O, pt z ∈ closure (pt '' O) := fun z hz =>
    image_closure_subset_closure_image hptc ⟨z, hz, rfl⟩
  have hcw : ∀ z ∈ closure O, G (pt z) ≠ pole →
      ContinuousWithinAt (localCoord G) O z := by
    intro z hz hne
    have h1 : ContinuousWithinAt G (closure (pt '' O)) (pt z) := hcont _ (hclo z hz)
    have h2 : ContinuousWithinAt (G ∘ pt) (closure O) z :=
      h1.comp hptc.continuousWithinAt fun w hw => hclo w hw
    exact (ContinuousAt.comp_continuousWithinAt (g := value) (f := G ∘ pt)
      (continuousAt_value hne) h2).mono subset_closure
  refine ⟨fun z hz => ?_, fun z hz => ?_, hcw x hx (by rw [hGx]; exact pt_ne_pole p), ?_⟩
  · obtain ⟨w, -, hw⟩ := hmapsO z hz
    exact hcw z (subset_closure hz) (by rw [← hw]; exact pt_ne_pole w)
  · obtain ⟨w, hwA, hw⟩ := hmapsO z hz
    show value (G (pt z)) ∈ A
    rw [← hw]; exact hwA
  · show value (G (pt x)) = p
    rw [hGx]; rfl

/-- **The approach condition for an extended chart.** This is the last clause of
`oneSidedAccess` for the face `jordanIn (arc u ∪ arc v)`. -/
theorem approach_of_chart {O A : Set ℂ} {G : SphereMap} {x : ℂ}
    (hloc : ∀ ε > 0, ∃ δ, 0 < δ ∧ δ ≤ ε ∧ IsPreconnected (O ∩ ball x δ))
    (hG : Extended G (pt '' O) (pt '' A)) (hx : x ∈ frontier O)
    {u v : ℝ → ℂ} {a b : ℂ} (hu : IsArcFrom u a b) (hv : IsArcFrom v a b)
    (huv : arc u ∩ arc v ⊆ {a, b}) (hA : Disjoint A (arc u)) {p : ℂ} (hp : p ∈ arcInt u)
    (hGx : G (pt x) = pt p)
    (hfreq : ∃ᶠ z in 𝓝[O] x, localCoord G z ∈ jordanIn (arc u ∪ arc v)) :
    ∀ᶠ z in 𝓝[O] x, localCoord G z ∈ jordanIn (arc u ∪ arc v) := by
  obtain ⟨hc, hm, hcx, hfx⟩ := chart_props hG (frontier_subset_closure hx) hGx
  exact approach_of_face hloc hu hv huv hc hcx hm hA (hfx ▸ hp) hfreq

/-- **Either side.** Under the hypotheses of `approach_of_preconnected` without the frequency
condition, points of `O` near `x` eventually all go inside or eventually all go outside. -/
theorem approach_dichotomy {O Γ : Set ℂ} {f : ℂ → ℂ} {x : ℂ} (hΓ : IsJordanCurve Γ)
    (hloc : ∀ ε > 0, ∃ δ, 0 < δ ∧ δ ≤ ε ∧ IsPreconnected (O ∩ ball x δ))
    (hfO : ContinuousOn f O) (hfx : ContinuousWithinAt f O x)
    (hav : ∃ ε > 0, ∀ z ∈ O, f z ∈ ball (f x) ε → f z ∉ Γ) :
    (∀ᶠ z in 𝓝[O] x, f z ∈ jordanIn Γ) ∨ (∀ᶠ z in 𝓝[O] x, f z ∈ jordanOut Γ) := by
  by_cases hfreq : ∃ᶠ z in 𝓝[O] x, f z ∈ jordanIn Γ
  · exact Or.inl (approach_of_preconnected hΓ hloc hfO hfx hav hfreq)
  · right
    rw [Filter.not_frequently] at hfreq
    obtain ⟨ε, hε, hεΓ⟩ := hav
    have hball : ∀ᶠ z in 𝓝[O] x, f z ∈ ball (f x) ε :=
      hfx (ball_mem_nhds _ hε)
    filter_upwards [hfreq, hball, self_mem_nhdsWithin] with z h1 h2 h3
    have hzΓ := hεΓ z h3 h2
    have : f z ∈ jordanIn Γ ∪ jordanOut Γ := by
      rw [← InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut]; exact hzΓ
    exact this.resolve_left h1

end IGBlueprint.Lib.N30_1Approach
