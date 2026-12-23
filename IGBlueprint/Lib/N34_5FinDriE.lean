import IGBlueprint.Lib.N34_5FinDriD

/-!
# Node 34.5, `DriveStep`: the driving point of each level

`Grow`: the hypotheses of `DriveStep`. `Ph F a a'`: the transition map between two levels. `Grow.lim`: the points `W i` of the marks
with levels close to `a` converge to a point `ω a` of the circle, and `ω` is continuous.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

section Field

variable {W W' z z' : ℂ}

theorem fld_sub (hW : ‖W‖ = 1) (hW' : ‖W'‖ = 1) (hz : z ∈ D) :
    fld' W z - fld' W' z = 2 * z ^ 2 * (W' - W) / ((W - z) * (W' - z)) := by
  have h1 := (ne_sub hW hz).2
  have h2 := (ne_sub hW' hz).2
  unfold fld'
  field_simp
  ring

theorem fld_close (hW : ‖W‖ = 1) (hW' : ‖W'‖ = 1) (hz : z ∈ D) : ‖fld' W z - fld' W' z‖ ≤ 2 * ‖W - W'‖ / (1 - ‖z‖) ^ 2 := by
  have h1 := (ne_sub hW hz).1
  have h2 := (ne_sub hW' hz).1
  have h3 := mem_D.1 hz
  have h4 : 0 < 1 - ‖z‖ := by linarith
  rw [fld_sub hW hW' hz, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_two, norm_sub_rev W' W]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by rw [sq]; exact mul_le_mul h1 h2 h4.le (h4.le.trans h1))
  have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h3.le
  nlinarith [norm_nonneg (W - W')]

theorem half_mem : (1 / 2 : ℂ) ∈ D := by rw [mem_D]; norm_num

theorem fld_half (hW : ‖W‖ = 1) (hW' : ‖W'‖ = 1) : 2 / 9 * ‖W - W'‖ ≤ ‖fld' W (1 / 2) - fld' W' (1 / 2)‖ := by
  have h1 := ne_sub hW half_mem
  have h2 := ne_sub hW' half_mem
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h4 : ‖W - 1 / 2‖ ≤ 3 / 2 := (norm_sub_le _ _).trans (by rw [hW, h3]; norm_num)
  have h5 : ‖W' - 1 / 2‖ ≤ 3 / 2 := (norm_sub_le _ _).trans (by rw [hW', h3]; norm_num)
  have h6 : 0 < ‖W - 1 / 2‖ * ‖W' - 1 / 2‖ := mul_pos (norm_pos_iff.2 h1.2) (norm_pos_iff.2 h2.2)
  have h7 : ‖W - 1 / 2‖ * ‖W' - 1 / 2‖ ≤ 9 / 4 := (mul_le_mul h4 h5 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  rw [fld_sub hW hW' half_mem, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_two, h3, norm_sub_rev W' W,
    le_div_iff₀ h6]
  nlinarith [norm_nonneg (W - W')]

theorem fld_lip (hW : ‖W‖ = 1) (hz : ‖z‖ ≤ 1 / 2) (hz' : ‖z'‖ ≤ 1 / 2) : ‖fld' W z' - fld' W z‖ ≤ 9 * ‖z' - z‖ := by
  have h1 := ne_sub hW (z := z) (mem_D.2 (by linarith))
  have h2 := ne_sub hW (z := z') (mem_D.2 (by linarith))
  have h3 : fld' W z' - fld' W z = (z' - z) * (W ^ 2 + W * (z' + z) - z * z') / ((W - z') * (W - z)) := by
    unfold fld'
    have := h1.2
    have := h2.2
    field_simp
    ring
  have h4 : ‖W ^ 2 + W * (z' + z) - z * z'‖ ≤ 9 / 4 := by
    refine (norm_sub_le _ _).trans ?_
    have h5 := norm_add_le (W ^ 2) (W * (z' + z))
    rw [norm_pow, norm_mul, hW, one_mul, one_pow] at h5
    have h6 := norm_add_le z' z
    rw [norm_mul]
    nlinarith [norm_nonneg z, norm_nonneg z']
  have h5 : 1 / 4 ≤ ‖W - z'‖ * ‖W - z‖ := by nlinarith [h1.1, h2.1, norm_nonneg (W - z), norm_nonneg (W - z')]
  rw [h3, norm_div, norm_mul, norm_mul, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (z' - z), mul_le_mul_of_nonneg_left h4 (norm_nonneg (z' - z)),
    mul_le_mul_of_nonneg_left h5 (norm_nonneg (z' - z))]

end Field

/-- The transition map between the levels `a` and `a'`. -/
def Ph (F : ℝ → SphereMap) (a a' : ℝ) (z : ℂ) : ℂ := Function.invFunOn (localCoord (F a)) D (localCoord (F a') z)

theorem Tr.congr {φ ψ : ℂ → ℂ} {h : ℝ} (T : Tr φ h) (he : EqOn ψ φ D) : Tr ψ h where
  diff := T.diff.congr he
  inj := T.inj.congr he.symm
  maps := T.maps.congr he.symm
  zero := (he zero_mem_D).trans T.zero
  der := (EventuallyEq.deriv_eq (he.eventuallyEq_of_mem (ball_mem_nhds _ one_pos))).trans T.der

/-- The hypotheses of `DriveStep`. -/
structure Grow {ι : Type} (U : ℝ → Window) (F : ℝ → SphereMap) (s : ι → ℝ) (W : ι → ℂ) : Prop where
  dense : DenseRange s
  anti : ∀ a a', a ≤ a' → points (U a') ⊆ points (U a)
  chart : ∀ a, normalizedDisk (U a) a (F a)
  norm : ∀ i, ‖W i‖ = 1
  grow : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ i j, s i < s j → |s i - a| < δ → |s j - a| < δ →
    ∀ z ∈ D, localCoord (F (s i)) z ∉ points (U (s j)) → ‖z - W i‖ < ε

variable {ι : Type} {U : ℝ → Window} {F : ℝ → SphereMap} {s : ι → ℝ} {W : ι → ℂ}

theorem Grow.tr (G : Grow U F s W) {a a' : ℝ} (h : a < a') : Tr (Ph F a a') (a' - a) ∧
    ∀ z ∈ D, localCoord (F a') z = localCoord (F a) (Ph F a a' z) := by
  obtain ⟨φ, h1, h2⟩ := exists_tr (G.chart a) (G.chart a') (G.anti _ _ h.le)
  have h3 : EqOn (Ph F a a') φ D := fun z hz => by
    show Function.invFunOn _ D (localCoord (F a') z) = _
    rw [h2 z hz]
    exact (chart_inj (G.chart a)).leftInvOn_invFunOn (h1.maps hz)
  exact ⟨h1.congr h3, fun z hz => by rw [h3 hz]; exact h2 z hz⟩

theorem Grow.self (G : Grow U F s W) (a : ℝ) {z : ℂ} (hz : z ∈ D) : Ph F a a z = z :=
  (chart_inj (G.chart a)).leftInvOn_invFunOn hz

theorem Grow.mem (G : Grow U F s W) {a a' : ℝ} (h : a ≤ a') {z : ℂ} (hz : z ∈ D) : Ph F a a' z ∈ D ∧ ‖Ph F a a' z‖ ≤ ‖z‖ := by
  rcases h.eq_or_lt with rfl | h
  · rw [G.self _ hz]; exact ⟨hz, le_rfl⟩
  · exact ⟨(G.tr h).1.maps hz, (G.tr h).1.norm_le hz⟩

theorem Grow.val (G : Grow U F s W) {a a' : ℝ} (h : a ≤ a') {z : ℂ} (hz : z ∈ D) :
    localCoord (F a') z = localCoord (F a) (Ph F a a' z) := by
  rcases h.eq_or_lt with rfl | h
  · rw [G.self _ hz]
  · exact (G.tr h).2 z hz

theorem Grow.comp (G : Grow U F s W) {a a' a'' : ℝ} (h : a ≤ a') (h' : a' ≤ a'') {z : ℂ} (hz : z ∈ D) :
    Ph F a a'' z = Ph F a a' (Ph F a' a'' z) := by
  have h1 := G.mem h' hz
  refine chart_inj (G.chart a) (G.mem (h.trans h') hz).1 (G.mem h h1.1).1 ?_
  rw [← G.val (h.trans h') hz, ← G.val h h1.1, ← G.val h' hz]

/-- The increment between two marks. -/
theorem Grow.marks (G : Grow U F s W) (DM : DiamStep) (a : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ i j, s i < s j → |s i - a| < δ →
    |s j - a| < δ → ∀ z ∈ D, 6 * (s j - s i) ≤ 1 - ‖z‖ →
      ‖Ph F (s i) (s j) z - z + ((s j - s i : ℝ) : ℂ) * fld' (W i) z‖ ≤ (s j - s i) * (η / (1 - ‖z‖) ^ 2) := by
  obtain ⟨ε, hε, h₀, hh₀, h1⟩ := est DM hη
  obtain ⟨δ, hδ, h2⟩ := G.grow a ε hε
  refine ⟨min δ (h₀ / 2), lt_min hδ (by positivity), fun i j hij hi hj z hz h3 => ?_⟩
  obtain ⟨h4, h5⟩ := G.tr hij
  refine h1 _ _ (W i) h4 (by linarith) ?_ (G.norm i) (fun y hy h6 => ?_) z hz h3
  · have a1 := abs_lt.1 (hi.trans_le (min_le_right _ _))
    have a2 := abs_lt.1 (hj.trans_le (min_le_right _ _))
    linarith [a1.1, a2.2]
  · refine h2 i j hij (hi.trans_le (min_le_left _ _)) (hj.trans_le (min_le_left _ _)) y hy fun h7 => h6 ?_
    obtain ⟨_, ⟨x, hx, rfl⟩, h8⟩ := (G.chart (s j)).1.2.2.1.surjOn (mem_image_of_mem pt h7)
    refine ⟨x, hx, chart_inj (G.chart (s i)) (h4.maps hx) hy ?_⟩
    rw [← h5 x hx]
    show value (F (s j) (pt x)) = _
    rw [h8]; rfl

/-- The points of the marks near a level are close to each other. -/
theorem Grow.cauchy (G : Grow U F s W) (DM : DiamStep) (a : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ i j, |s i - a| < δ → |s j - a| < δ →
    ‖W i - W j‖ ≤ η := by
  obtain ⟨δ₀, hδ₀, hM⟩ := G.marks DM a (η := η / 400) (by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ₀ (min (η / 4000) (1 / 24)) := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; exact lt_min hδ₀ (lt_min (by positivity) (by norm_num))
  have d1 : δ ≤ δ₀ := hδ ▸ min_le_left _ _
  have d2 : δ ≤ η / 4000 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ 1 / 24 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have key : ∀ i j, s i ≤ s j → |s i - a| < δ / 4 → |s j - a| < δ / 4 → ‖W i - W j‖ ≤ η := by
    intro i j hij hi hj
    obtain ⟨k, hk⟩ := G.dense.exists_mem_open (isOpen_Ioo (a := a + 3 * δ / 4) (b := a + δ)) ⟨a + 7 * δ / 8, by constructor <;> linarith⟩
    have hi' := abs_lt.1 hi
    have hj' := abs_lt.1 hj
    have k1 := hk.1
    have k2 := hk.2
    have hjk : s j < s k := by linarith [hj'.2]
    have n0 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have wi : |s i - a| < δ₀ := by linarith
    have wj : |s j - a| < δ₀ := by linarith
    have wk : |s k - a| < δ₀ := by rw [abs_lt]; constructor <;> linarith
    have q4 : η / 400 / (1 - ‖(1 / 2 : ℂ)‖) ^ 2 = η / 100 := by rw [n0]; ring
    have A := hM i k (hij.trans_lt hjk) wi wk _ half_mem (by rw [n0]; linarith [hi'.1])
    have B := hM j k hjk wj wk _ half_mem (by rw [n0]; linarith [hj'.1])
    rw [q4] at A B
    obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = Ph F (s j) (s k) (1 / 2) := ⟨_, rfl⟩
    obtain ⟨m1, m2⟩ := G.mem hjk.le half_mem
    have hc := G.comp hij hjk.le half_mem
    have E : ‖z₁ - 1 / 2‖ ≤ 24 * (s k - s j) := by
      have := (G.tr hjk).1.sub_le (by linarith) half_mem (by rw [n0]; linarith [hj'.1])
      rw [n0] at this
      rw [hz₁]
      linarith
    rw [← hz₁] at m1 m2 hc B
    rw [n0] at m2
    have Cc : ‖Ph F (s i) (s j) z₁ - z₁ + ((s j - s i : ℝ) : ℂ) * fld' (W i) z₁‖ ≤ (s j - s i) * (η / 100) := by
      rcases hij.eq_or_lt with h | h
      · rw [h, G.self _ m1, sub_self, sub_self, Complex.ofReal_zero, zero_mul, add_zero, norm_zero, zero_mul]
      · refine (hM i j h wi wj z₁ m1 (by linarith [hi'.1, hj'.2])).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        rw [← q4, n0]
        gcongr
    have L := fld_lip (G.norm i) (z := 1 / 2) (z' := z₁) n0.le m2
    have H := fld_half (G.norm i) (G.norm j)
    obtain ⟨h₁, hh₁⟩ : ∃ h₁, h₁ = s j - s i := ⟨_, rfl⟩
    obtain ⟨h₂, hh₂⟩ : ∃ h₂, h₂ = s k - s j := ⟨_, rfl⟩
    have hs : s k - s i = h₁ + h₂ := by rw [hh₁, hh₂]; ring
    rw [hs, hc] at A
    rw [← hh₂] at B E
    rw [← hh₁] at Cc
    have p1 : 0 ≤ h₁ := by linarith
    have p2 : h₁ ≤ h₂ := by linarith [hi'.1, hj'.2, hj'.1]
    have p3 : 0 < h₂ := by linarith
    have p4 : h₁ ≤ η / 8000 := by linarith [hi'.1, hj'.2]
    have alg : (h₂ : ℂ) * (fld' (W i) (1 / 2) - fld' (W j) (1 / 2)) =
        (Ph F (s i) (s j) z₁ - 1 / 2 + ((h₁ + h₂ : ℝ) : ℂ) * fld' (W i) (1 / 2)) - (z₁ - 1 / 2 + (h₂ : ℂ) * fld' (W j) (1 / 2)) -
        (Ph F (s i) (s j) z₁ - z₁ + (h₁ : ℂ) * fld' (W i) z₁) + (h₁ : ℂ) * (fld' (W i) z₁ - fld' (W i) (1 / 2)) := by
      push_cast; ring
    have R : h₂ * ‖fld' (W i) (1 / 2) - fld' (W j) (1 / 2)‖ ≤ (h₁ + h₂) * (η / 100) + h₂ * (η / 100) + h₁ * (η / 100) +
        h₁ * (9 * (24 * h₂)) := by
      have e1 : h₂ * ‖fld' (W i) (1 / 2) - fld' (W j) (1 / 2)‖ = ‖(h₂ : ℂ) * (fld' (W i) (1 / 2) - fld' (W j) (1 / 2))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p3.le]
      have e2 : ‖(h₁ : ℂ) * (fld' (W i) z₁ - fld' (W i) (1 / 2))‖ ≤ h₁ * (9 * (24 * h₂)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p1]
        exact mul_le_mul_of_nonneg_left (L.trans (by linarith)) p1
      rw [e1, alg]
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add A B)) Cc)) e2)
    have R2 : h₂ * ‖fld' (W i) (1 / 2) - fld' (W j) (1 / 2)‖ ≤ h₂ * (η / 10) := by
      refine R.trans ?_
      have t1 : (h₁ + h₂) * (η / 100) ≤ (h₂ + h₂) * (η / 100) := by gcongr
      have t2 : h₁ * (η / 100) ≤ h₂ * (η / 100) := by gcongr
      have t3 : h₁ * (9 * (24 * h₂)) ≤ η / 8000 * (9 * (24 * h₂)) := by gcongr
      nlinarith [mul_pos p3 hη]
    have R3 := le_of_mul_le_mul_left R2 p3
    linarith
  refine ⟨δ / 4, by positivity, fun i j hi hj => ?_⟩
  rcases le_total (s i) (s j) with h | h
  · exact key i j h hi hj
  · rw [norm_sub_rev]; exact key j i h hj hi

theorem Grow.near_ne (G : Grow U F s W) (a : ℝ) : (comap s (𝓝 a)).NeBot := comap_neBot fun t ht => by
  obtain ⟨_, h, i, rfl⟩ := mem_closure_iff_nhds.1 (G.dense a) t ht
  exact ⟨i, h⟩

/-- **The driving point of each level.** -/
theorem Grow.lim (G : Grow U F s W) (DM : DiamStep) : ∃ ω : ℝ → ℂ, Continuous ω ∧ (∀ a, ‖ω a‖ = 1) ∧ (∀ i, ω (s i) = W i) ∧
    ∀ a, ∀ η > 0, ∃ δ > 0, ∀ i, |s i - a| < δ → ‖W i - ω a‖ ≤ η := by
  have h1 : ∀ a, ∃ x, Tendsto W (comap s (𝓝 a)) (𝓝 x) := fun a => by
    have := G.near_ne a
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun η hη => ?_⟩)
    obtain ⟨δ, hδ, h2⟩ := G.cauchy DM a (η := η / 2) (by positivity)
    refine ⟨W '' (s ⁻¹' ball a δ), image_mem_map (preimage_mem_comap (ball_mem_nhds _ hδ)), ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [dist_eq_norm]
    exact (h2 i j hi hj).trans_lt (by linarith)
  choose ω hω using h1
  have h2 : ∀ a, ∀ η > 0, ∃ δ > 0, ∀ i, |s i - a| < δ → ‖W i - ω a‖ ≤ η := fun a η hη => by
    have := G.near_ne a
    obtain ⟨δ, hδ, h3⟩ := G.cauchy DM a hη
    refine ⟨δ, hδ, fun i hi => le_of_tendsto ((tendsto_const_nhds.sub (hω a)).norm) ?_⟩
    filter_upwards [preimage_mem_comap (ball_mem_nhds a hδ)] with j hj using h3 i j hi hj
  refine ⟨ω, continuous_iff_continuousAt.2 fun a => Metric.continuousAt_iff.2 fun η hη => ?_, fun a => ?_, fun i => ?_, h2⟩
  · obtain ⟨δ, hδ, h3⟩ := h2 a (η / 3) (by positivity)
    refine ⟨δ, hδ, fun {a'} ha' => ?_⟩
    obtain ⟨δ', hδ', h4⟩ := h2 a' (η / 3) (by positivity)
    obtain ⟨i, hi, hi'⟩ := G.dense.exists_mem_open (isOpen_ball.inter isOpen_ball) ⟨a', ha', mem_ball_self hδ'⟩
    have h5 := h3 i hi
    have h6 := h4 i hi'
    have h7 := norm_sub_le_norm_sub_add_norm_sub (ω a') (W i) (ω a)
    rw [norm_sub_rev (ω a') (W i)] at h7
    rw [dist_eq_norm]
    linarith
  · have := G.near_ne a
    exact tendsto_nhds_unique (hω a).norm (tendsto_const_nhds.congr fun i => (G.norm i).symm)
  · refine (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_))).symm
    obtain ⟨δ, hδ, h3⟩ := h2 (s i) η hη
    rw [zero_add]
    exact h3 i (by rwa [sub_self, abs_zero])

end IGBlueprint.Lib.N34_5Fin
