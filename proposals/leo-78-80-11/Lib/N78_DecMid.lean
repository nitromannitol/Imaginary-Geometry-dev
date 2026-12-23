import IGBlueprint.Lib.N78_DecCht
import InteractingSLE.Spec.Supplement.S7ArcUnion
import InteractingSLE.WangWu.ChamberJordan

/-! Node 78.1, the true marks: two accesses to one point have the curve through the point on different sides (`two_access`). If the chart of the region
sends two points of the circle to `P`, the image of the two radii is a Jordan curve through `P`, and the images of the two sectors lie on its two
sides. So no connected set off the region and off `P` meets the boundary of both sectors. (Model: `N1_1Access`.) -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Dec
open InteractingSLE.WangWu

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem cis_add_turn (x : ℝ) : cis (x + 2 * π) = cis x := by
  unfold cis
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have : ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I, mul_one]

theorem cis_ne {x y : ℝ} (h : x < y) (h' : y < x + 2 * π) : cis x ≠ cis y := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h1 : x = y + n * (2 * π) := by
    have h2 : ((x : ℂ)) * Complex.I = ((y + n * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [hn]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
  have hp := Real.pi_pos
  have h3 : (n : ℝ) < 0 := by nlinarith
  have h4 : (-1 : ℝ) < n := by nlinarith
  have h5 : n < 0 := by exact_mod_cast h3
  have h6 : -1 < n := by exact_mod_cast h4
  omega

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

/-- Polar coordinates determine the angle. -/
theorem polar_inj {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : (r : ℂ) * a = s * b) : r = s ∧ a = b := by
  have h1 : r = s := by
    have := congrArg norm h
    rwa [norm_mul, norm_mul, ha, hb, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hs.le] at this
  subst h1
  exact ⟨rfl, mul_left_cancel₀ (by exact_mod_cast hr.ne') h⟩

/-- An open sector of the disc. -/
def sector (a b : ℝ) : Set ℂ := (fun w : ℝ × ℝ => (w.1 : ℂ) * cis w.2) '' (Ioo (0 : ℝ) 1 ×ˢ Ioo a b)

theorem sector_ball (a b : ℝ) : sector a b ⊆ ball 0 1 := by
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_ball_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hw.1.1.le]
  exact hw.1.2

theorem sector_conn (a b : ℝ) : IsPreconnected (sector a b) :=
  ((convex_Ioo (0 : ℝ) 1).isPreconnected.prod (convex_Ioo a b).isPreconnected).image _
    ((Complex.continuous_ofReal.comp continuous_fst).mul (continuous_cis.comp continuous_snd)).continuousOn

theorem ball_cover {x₁ x₂ : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∃ s ∈ Ico (0 : ℝ) 1, z = s * cis x₁) ∨ (∃ s ∈ Ico (0 : ℝ) 1, z = s * cis x₂) ∨ z ∈ sector x₁ x₂ ∨ z ∈ sector x₂ (x₁ + 2 * π) := by
  have hz1 := mem_ball_zero_iff.1 hz
  by_cases h0 : z = 0
  · exact Or.inl ⟨0, ⟨le_rfl, one_pos⟩, by simp [h0]⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  set θ := toIcoMod Real.two_pi_pos x₁ z.arg with hθ
  have hm : θ ∈ Ico x₁ (x₁ + 2 * π) := toIcoMod_mem_Ico _ _ _
  have he : z = ‖z‖ * cis θ := by
    have h1 : cis θ = cis z.arg := by
      have h2 : θ = z.arg - toIcoDiv Real.two_pi_pos x₁ z.arg • (2 * π) := rfl
      unfold cis
      rw [h2, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-toIcoDiv Real.two_pi_pos x₁ z.arg, by simp only [zsmul_eq_mul]; push_cast; ring⟩
    rw [h1]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  rcases hm.1.eq_or_lt with h | h
  · exact Or.inl ⟨‖z‖, ⟨hn.le, hz1⟩, by rw [h]; exact he⟩
  rcases lt_trichotomy θ x₂ with h2 | h2 | h2
  · exact Or.inr (Or.inr (Or.inl ⟨(‖z‖, θ), ⟨⟨hn, hz1⟩, h, h2⟩, he.symm⟩))
  · exact Or.inr (Or.inl ⟨‖z‖, ⟨hn.le, hz1⟩, by rw [← h2]; exact he⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨(‖z‖, θ), ⟨⟨hn, hz1⟩, h2, hm.2⟩, he.symm⟩))

/-- The image of a radius. -/
def rad (G : ℂ → ℂ) (x : ℝ) (s : unitInterval) : ℂ := G ((s : ℝ) * cis x)

section
variable {G : ℂ → ℂ} {x₁ x₂ : ℝ} {P : ℂ} (hc : ContinuousOn G (ball 0 1)) (hi : InjOn G (ball 0 1))

include hc in
theorem rad_cont {x : ℝ} (hx : ContinuousWithinAt G (closedBall 0 1) (cis x)) : Continuous (rad G x) := by
  have hmem : ∀ s : unitInterval, ((s : ℝ) : ℂ) * cis x ∈ closedBall (0 : ℂ) 1 := fun s => by
    rw [mem_closedBall_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    exact s.2.2
  have hq : Continuous fun s : unitInterval => ((s : ℝ) : ℂ) * cis x := by fun_prop
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h1 : ContinuousWithinAt G (closedBall 0 1) (((s : ℝ) : ℂ) * cis x) := by
    rcases s.2.2.eq_or_lt with h | h
    · rw [h, Complex.ofReal_one, one_mul]; exact hx
    · refine (hc.continuousAt (isOpen_ball.mem_nhds ?_)).continuousWithinAt
      rw [mem_ball_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg s.2.1]
      exact h
  exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hq.tendsto s, Eventually.of_forall hmem⟩)

theorem rad_mem {x : ℝ} {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : ((s : ℂ)) * cis x ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact hs.2

theorem rad_one (G : ℂ → ℂ) (x : ℝ) : rad G x 1 = G (cis x) := by simp [rad]
theorem rad_zero (G : ℂ → ℂ) (x : ℝ) : rad G x 0 = G 0 := by simp [rad]

include hi in
/-- Two points on radii (of one or of two different angles) with one image. -/
theorem rad_eq {x y : ℝ} (hx : G (cis x) = P) (hy : G (cis y) = P) (hP : P ∉ G '' ball 0 1) {s t : unitInterval}
    (h : rad G x s = rad G y t) : s = t ∧ (s = 0 ∨ s = 1 ∨ cis x = cis y) := by
  rcases s.2.2.eq_or_lt with hs | hs <;> rcases t.2.2.eq_or_lt with ht | ht
  · have h1 : s = 1 := Subtype.ext hs
    have h2 : t = 1 := Subtype.ext ht
    exact ⟨h1.trans h2.symm, Or.inr (Or.inl h1)⟩
  · have h1 : s = 1 := Subtype.ext hs
    rw [h1, rad_one, hx] at h
    exact absurd ⟨_, rad_mem ⟨t.2.1, ht⟩, h.symm⟩ hP
  · have h1 : t = 1 := Subtype.ext ht
    rw [h1, rad_one, hy] at h
    exact absurd ⟨_, rad_mem ⟨s.2.1, hs⟩, h⟩ hP
  · have h1 := hi (rad_mem ⟨s.2.1, hs⟩) (rad_mem ⟨t.2.1, ht⟩) h
    rcases (s.2.1 : (0:ℝ) ≤ s).eq_or_lt with h0 | h0
    · rw [← h0, Complex.ofReal_zero, zero_mul] at h1
      have h2 : ((t : ℝ) : ℂ) = 0 := by
        rcases mul_eq_zero.1 h1.symm with h3 | h3
        · exact h3
        · exact absurd h3 (Complex.exp_ne_zero _)
      have h3 : s = 0 := Subtype.ext h0.symm
      have h4 : t = 0 := Subtype.ext (by exact_mod_cast h2)
      exact ⟨h3.trans h4.symm, Or.inl h3⟩
    · rcases (t.2.1 : (0:ℝ) ≤ t).eq_or_lt with h5 | h5
      · rw [← h5, Complex.ofReal_zero, zero_mul] at h1
        rcases mul_eq_zero.1 h1 with h3 | h3
        · exact absurd (by exact_mod_cast h3) h0.ne'
        · exact absurd h3 (Complex.exp_ne_zero _)
      · obtain ⟨h6, h7⟩ := polar_inj h0 h5 (norm_cis x) (norm_cis y) h1
        exact ⟨Subtype.ext h6, Or.inr (Or.inr h7)⟩

include hc hi in
/-- The image of the two radii is a Jordan curve. -/
theorem jordan_rad (h12 : x₁ < x₂) (h21 : x₂ < x₁ + 2 * π) (h1 : ContinuousWithinAt G (closedBall 0 1) (cis x₁))
    (h2 : ContinuousWithinAt G (closedBall 0 1) (cis x₂)) (e1 : G (cis x₁) = P) (e2 : G (cis x₂) = P) (hP : P ∉ G '' ball 0 1) :
    LQGMetric.JordanMap.IsJordanCurve (range (rad G x₁) ∪ range (rad G x₂)) := by
  refine InteractingSLE.Supp7.ArcUnion.jordanCurve_union_of_arcs (rad_cont hc h1) (fun s t h => (rad_eq hi e1 e1 hP h).1) (rad_cont hc h2)
    (fun s t h => (rad_eq hi e2 e2 hP h).1) (by rw [rad_zero, rad_zero]) (by rw [rad_one, rad_one, e1, e2]) ?_
  ext w
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    obtain ⟨-, h3 | h3 | h3⟩ := rad_eq hi e1 e2 hP ht.symm
    · exact Or.inl (by rw [h3])
    · exact Or.inr (by rw [h3]; rfl)
    · exact absurd h3 (cis_ne h12 h21)
  · rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨0, by rw [rad_zero, rad_zero]⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨1, by rw [rad_one, rad_one, e1, e2]⟩⟩

include hi in
/-- The sectors do not meet the curve. -/
theorem sector_off (h12 : x₁ < x₂) (h21 : x₂ < x₁ + 2 * π) (e1 : G (cis x₁) = P) (e2 : G (cis x₂) = P) (hP : P ∉ G '' ball 0 1) :
    Disjoint (G '' sector x₁ x₂) (range (rad G x₁) ∪ range (rad G x₂)) ∧
      Disjoint (G '' sector x₂ (x₁ + 2 * π)) (range (rad G x₁) ∪ range (rad G x₂)) := by
  have key : ∀ (r θ x : ℝ), r ∈ Ioo (0 : ℝ) 1 → G (cis x) = P → cis θ ≠ cis x → G (r * cis θ) ∉ range (rad G x) := by
    rintro r θ x hr hx hne ⟨s, hs⟩
    rcases s.2.2.eq_or_lt with h | h
    · have h1 : s = 1 := Subtype.ext h
      rw [h1, rad_one, hx] at hs
      exact hP ⟨_, rad_mem ⟨hr.1.le, hr.2⟩, hs.symm⟩
    · have h1 := hi (rad_mem ⟨s.2.1, h⟩) (rad_mem ⟨hr.1.le, hr.2⟩) hs
      rcases (s.2.1 : (0:ℝ) ≤ s).eq_or_lt with h0 | h0
      · rw [← h0, Complex.ofReal_zero, zero_mul] at h1
        rcases mul_eq_zero.1 h1.symm with h3 | h3
        · exact hr.1.ne' (by exact_mod_cast h3)
        · exact absurd h3 (Complex.exp_ne_zero _)
      · exact hne (polar_inj h0 hr.1 (norm_cis x) (norm_cis θ) h1).2.symm
  have hp := Real.pi_pos
  constructor
  · refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ (h | h)
    · exact key w.1 w.2 x₁ hw.1 e1 (cis_ne hw.2.1 (by linarith [hw.2.2])).symm h
    · exact key w.1 w.2 x₂ hw.1 e2 (cis_ne hw.2.2 (by linarith [hw.2.1])) h
  · refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ (h | h)
    · refine key w.1 w.2 x₁ hw.1 e1 ?_ h
      rw [← cis_add_turn x₁]
      exact cis_ne hw.2.2 (by linarith [hw.2.1])
    · exact key w.1 w.2 x₂ hw.1 e2 (cis_ne hw.2.1 (by linarith [hw.2.2])).symm h

include hc hi in
/-- **Two accesses.** -/
theorem two_access (hd : DifferentiableOn ℂ G (ball 0 1)) (h12 : x₁ < x₂) (h21 : x₂ < x₁ + 2 * π)
    (h1 : ContinuousWithinAt G (closedBall 0 1) (cis x₁))
    (h2 : ContinuousWithinAt G (closedBall 0 1) (cis x₂)) (e1 : G (cis x₁) = P) (e2 : G (cis x₂) = P) (hP : P ∉ G '' ball 0 1)
    {K : Set ℂ} (hK : IsPreconnected K) (hKP : P ∉ K) (hKG : Disjoint K (G '' ball 0 1)) {y₁ y₂ : ℝ} (hy1 : y₁ ∈ Ioo x₁ x₂)
    (hy2 : y₂ ∈ Ioo x₂ (x₁ + 2 * π)) (hc1 : ContinuousWithinAt G (closedBall 0 1) (cis y₁)) (hc2 : ContinuousWithinAt G (closedBall 0 1) (cis y₂))
    (hK1 : G (cis y₁) ∈ K) (hK2 : G (cis y₂) ∈ K) : False := by
  set J := range (rad G x₁) ∪ range (rad G x₂) with hJ
  have hjor : LQGMetric.JordanMap.IsJordanCurve J := jordan_rad hc hi h12 h21 h1 h2 e1 e2 hP
  obtain ⟨hs1, hs2⟩ := sector_off hi h12 h21 e1 e2 hP
  have hJsub : ∀ w ∈ J, w = P ∨ w ∈ G '' ball 0 1 := by
    have : ∀ x, G (cis x) = P → ∀ w ∈ range (rad G x), w = P ∨ w ∈ G '' ball 0 1 := by
      rintro x hx _ ⟨s, rfl⟩
      rcases s.2.2.eq_or_lt with h | h
      · have h1 : s = 1 := Subtype.ext h
        exact Or.inl (by rw [h1, rad_one, hx])
      · exact Or.inr ⟨_, rad_mem ⟨s.2.1, h⟩, rfl⟩
    rintro w (hw | hw)
    exacts [this x₁ e1 w hw, this x₂ e2 w hw]
  have hKJ : K ⊆ Jᶜ := fun w hw hwJ => by
    rcases hJsub w hwJ with h | h
    · exact hKP (h ▸ hw)
    · exact disjoint_left.1 hKG hw h
  -- a preconnected set off the curve which has a limit at a point of the side `A` lies in `A`
  have side : ∀ A B : Set ℂ, IsOpen A → IsOpen B → Disjoint A B → Jᶜ = A ∪ B → frontier B = J → K ⊆ A → False := by
    intro A B hA hB hAB hun hfr hKA
    have key : ∀ (a b y : ℝ), y ∈ Ioo a b → ContinuousWithinAt G (closedBall 0 1) (cis y) → G (cis y) ∈ K → Disjoint (G '' sector a b) J →
        G '' sector a b ⊆ A := by
      intro a b y hy hcy hyK hdis
      have hpre : IsPreconnected (G '' sector a b) := (sector_conn a b).image _ (hc.mono (sector_ball a b))
      have hsub : G '' sector a b ⊆ A ∪ B := fun w hw => hun ▸ (fun h => disjoint_left.1 hdis hw h : w ∈ Jᶜ)
      refine hpre.subset_left_of_subset_union hA hB hAB hsub ?_
      have ht : Tendsto (fun r : ℝ => (r : ℂ) * cis y) (𝓝[<] 1) (𝓝[closedBall 0 1] (cis y)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h3 : Tendsto (fun r : ℝ => (r : ℂ) * cis y) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * cis y)) :=
            (Continuous.tendsto (by fun_prop) 1)
          rw [Complex.ofReal_one, one_mul] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
          exact ball_subset_closedBall (rad_mem ⟨hr.1.le, hr.2⟩)
      have h4 := (hcy.tendsto.comp ht).eventually (hA.mem_nhds (hKA hyK))
      obtain ⟨r, hr, hr'⟩ := (h4.and (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
      exact ⟨_, ⟨_, ⟨(r, y), ⟨hr', hy⟩, rfl⟩, rfl⟩, hr⟩
    have k1 := key _ _ _ hy1 hc1 hK1 hs1
    have k2 := key _ _ _ hy2 hc2 hK2 hs2
    have hball : G '' ball 0 1 ⊆ A ∪ J := by
      rintro _ ⟨z, hz, rfl⟩
      rcases ball_cover (x₁ := x₁) (x₂ := x₂) hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | h | h
      · exact Or.inr (Or.inl ⟨⟨s, hs.1, hs.2.le⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨s, hs.1, hs.2.le⟩, rfl⟩)
      · exact Or.inl (k1 ⟨z, h, rfl⟩)
      · exact Or.inl (k2 ⟨z, h, rfl⟩)
    have hopen : IsOpen (G '' ball 0 1) := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hd hi isOpen_ball Subset.rfl
    have h0 : G 0 ∈ closure B := by
      refine frontier_subset_closure ?_
      rw [hfr]
      exact Or.inl ⟨0, rad_zero G x₁⟩
    obtain ⟨w, hw, hwB⟩ := mem_closure_iff.1 h0 _ hopen ⟨0, mem_ball_self one_pos, rfl⟩
    rcases hball hw with h | h
    · exact disjoint_left.1 hAB h hwB
    · exact (hun ▸ (Or.inr hwB : w ∈ A ∪ B) : w ∈ Jᶜ) h
  have hun := compl_eq_jordanIn_union_jordanOut J
  have hdis := disjoint_jordanIn_jordanOut J
  have hKsub : K ⊆ jordanIn J ∪ jordanOut J := hun ▸ hKJ
  rcases hKsub hK1 with h | h
  · exact side _ _ (isOpen_jordanIn hjor) (isOpen_jordanOut hjor) hdis hun (frontier_jordanOut hjor)
      (hK.subset_left_of_subset_union (isOpen_jordanIn hjor) (isOpen_jordanOut hjor) hdis hKsub ⟨_, hK1, h⟩)
  · exact side _ _ (isOpen_jordanOut hjor) (isOpen_jordanIn hjor) hdis.symm (by rw [union_comm]; exact hun) (frontier_jordanIn hjor)
      (hK.subset_right_of_subset_union (isOpen_jordanIn hjor) (isOpen_jordanOut hjor) hdis hKsub ⟨_, hK1, h⟩)

end

end IGBlueprint.Lib.N78_Dec
