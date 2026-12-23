import IGBlueprint.Lib.N59_2FinStem
import IGBlueprint.S59SideData

/-!
# Node 59.2: a slit and its image under the cover share their last piece

The cover is locally injective off `0` (`loc_inj`), so it is not constant along a simple curve and
clocks are strictly increasing (`strict_clock`). `incoming`: if `A.map (coverOut u)` and `B` have a
common last piece, then near the tips the cover takes `A` into `B` and `B` is covered by `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N59_2Fin

variable {u : ℂ}

theorem wc_inj {x y : Sph} (hx : x ≠ pt 0) (hy : y ≠ pt 0) (h : wc x = wc y) : x = y := by
  rw [eq_exchange hx, eq_exchange hy, h]

theorem ex_inj {x y : Sph} (hx : x ≠ pt 0) (hy : y ≠ pt 0) (h : ex x = ex y)
    (hd : ‖wc x - wc y‖ < 2 * π) : x = y := by
  refine wc_inj hx hy ?_
  unfold ex at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : wc x - wc y = n * (2 * π) := by
    have hI := Complex.I_ne_zero
    have : Complex.I * (wc x - wc y) = Complex.I * (n * (2 * π)) := by linear_combination hn
    exact mul_left_cancel₀ hI this
  rw [h1, norm_mul] at hd
  have h2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2, Complex.norm_intCast] at hd
  have h3 : |(n:ℝ)| < 1 := by
    have hp : 0 < 2 * π := by positivity
    by_contra h4
    nlinarith [not_lt.1 h4]
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [h4] at h1
  simp at h1
  exact sub_eq_zero.1 h1

/-- The cover is injective near every point other than `0`. -/
theorem loc_inj (hu : u ∈ H) {x : Sph} (hx : x ≠ pt 0) : ∃ O ∈ 𝓝 x, InjOn (coverOut u) O := by
  refine ⟨{y | y ≠ pt 0} ∩ {y | wc y ∈ ball (wc x) π}, ?_, ?_⟩
  · exact Filter.inter_mem (isOpen_ne.mem_nhds hx)
      ((continuousAt_wc hx).eventually (ball_mem_nhds _ Real.pi_pos))
  · rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ h
    refine ex_inj hy hz ((coverOut_eq_iff hu hy hz).1 h) ?_
    rw [← dist_eq_norm]
    have h1 := dist_triangle_right (wc y) (wc z) (wc x)
    linarith [mem_ball.1 hy', mem_ball.1 hz']

/-- **Clocks of images under the cover are strictly increasing.** -/
theorem strict_clock (hu : u ∈ H) {D E : Curve} {κ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hκ : MonotoneOn κ (Icc c 1)) (hrun : ∀ r ∈ Icc c 1, E.run (κ r) = coverOut u (D.run r))
    (hinj : D.Simple) (h0 : ∀ r ∈ Icc c 1, D.run r ≠ pt 0) :
    StrictMonoOn κ (Icc c 1) := by
  intro s hs t ht hst
  refine lt_of_le_of_ne (hκ hs ht hst.le) fun he => ?_
  have hconst : ∀ r ∈ Icc s t, coverOut u (D.run r) = coverOut u (D.run s) := by
    intro r hr
    have hr' : r ∈ Icc c 1 := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    have : κ r = κ s := le_antisymm (he ▸ hκ hr' ht hr.2) (hκ hs hr' hr.1)
    rw [← hrun r hr', ← hrun s hs, this]
  obtain ⟨O, hO, hOi⟩ := loc_inj hu (h0 s hs)
  obtain ⟨η, hη, h1⟩ := Metric.mem_nhds_iff.1 ((continuous_run D).continuousAt.preimage_mem_nhds hO)
  set r := min t (s + η / 2) with hr
  have hsr : s < r := lt_min hst (by linarith)
  have hrt : r ≤ t := min_le_left _ _
  have hrs : r ≤ s + η / 2 := min_le_right _ _
  have h2 : D.run r ∈ O := h1 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h3 : D.run s ∈ O := mem_of_mem_nhds hO
  have h4 := hOi h2 h3 (hconst r ⟨hsr.le, hrt⟩)
  have h5 := hinj ⟨hc.trans (hs.1.trans hsr.le), hrt.trans ht.2⟩ ⟨hc.trans hs.1, hs.2⟩ h4
  linarith

/-- Near the end of a curve that passes its end point once, the times are close to `1`. -/
theorem near_tip {D : Curve} (h : D.times D.finish = {1}) {τ : ℝ} (hτ : τ < 1) :
    ∃ O ∈ 𝓝 D.finish, ∀ t ∈ Icc (0:ℝ) 1, D.run t ∈ O → τ < t := by
  have hK : IsCompact (D.run '' Icc 0 τ) := isCompact_Icc.image (continuous_run D)
  have hn : D.finish ∉ D.run '' Icc 0 τ := by
    rintro ⟨t, ht, he⟩
    have h1 : t ∈ D.times D.finish := ⟨⟨ht.1, ht.2.trans hτ.le⟩, he⟩
    rw [h, mem_singleton_iff] at h1
    linarith [ht.2]
  refine ⟨_, hK.isClosed.isOpen_compl.mem_nhds hn, fun t ht ht' => ?_⟩
  by_contra h1
  exact ht' ⟨t, ⟨ht.1, not_lt.1 h1⟩, rfl⟩

theorem times_of_simple {D : Curve} (h : D.Simple) : D.times D.finish = {1} := by
  ext t
  constructor
  · rintro ⟨ht, ht'⟩
    exact h ht ⟨zero_le_one, le_rfl⟩ ht'
  · intro ht
    rw [mem_singleton_iff] at ht
    subst ht
    exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩

/-- The clock of a last piece. -/
theorem part_clock (D : Curve) {c : ℝ} (hc : c < 1) :
    ∃ χ : ℝ → ℝ, MonotoneOn χ (Icc c 1) ∧ SurjOn χ (Icc c 1) (Icc 0 1) ∧ MapsTo χ (Icc c 1) (Icc 0 1) ∧
      χ 1 = 1 ∧ ∀ r ∈ Icc c 1, (D.part c 1).run (χ r) = D.run r := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_clock (F := fun s => D.run (c + (1 - c) * s))
    ((continuous_run D).comp (by fun_prop)).continuousOn
  have hc' : 0 < 1 - c := by linarith
  have hm : ∀ r ∈ Icc c 1, (r - c) / (1 - c) ∈ Icc (0:ℝ) 1 := fun r hr =>
    ⟨div_nonneg (by linarith [hr.1]) hc'.le, by rw [div_le_one hc']; linarith [hr.2]⟩
  refine ⟨fun r => φ ((r - c) / (1 - c)), ?_, ?_, fun r hr => h2 (hm r hr), ?_, fun r hr => ?_⟩
  · intro r hr r' hr' hrr
    exact h1 (hm r hr) (hm r' hr') (by gcongr)
  · intro y hy
    obtain ⟨s, hs, hs'⟩ := h3 hy
    refine ⟨c + (1 - c) * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
    show φ ((c + (1 - c) * s - c) / (1 - c)) = y
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc'.ne', hs']
  · show φ ((1 - c) / (1 - c)) = 1
    rw [div_self hc'.ne', h4]
  · have := h5 _ (hm r hr)
    rw [mul_div_cancel₀ _ hc'.ne', add_sub_cancel] at this
    exact this

/-- **The slit and its image near the tips.** -/
theorem incoming (hu : u ∈ H) {A B : Curve} (hA : A.Simple) (hA0 : A.start = pt 0)
    (hP : ContinuousOn (coverOut u) A.trace) (hB : B.times B.finish = {1})
    (h : (A.map (coverOut u)).commonIncoming B 1 1) :
    (∃ O ∈ 𝓝 A.finish, ∀ x ∈ O, x ∈ A.trace → coverOut u x ∈ B.trace) ∧
    ∀ O ∈ 𝓝 A.finish, ∃ O' ∈ 𝓝 B.finish, ∀ y ∈ O', y ∈ B.trace → ∃ x ∈ O, x ∈ A.trace ∧ coverOut u x = y := by
  obtain ⟨-, -, a₁, ha₁, b₁, hb₁, heq, -⟩ := h
  set c₀ := B.part b₁ 1 with hc₀
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨φ, p1, p2, p3, p4, p5⟩ := exists_clock (F := coverOut u ∘ A.run)
    (hP.comp (continuous_run A).continuousOn fun t ht => ⟨t, ht, rfl⟩)
  obtain ⟨ψ, q1, q2, q3, q4, q5⟩ := part_clock (A.map (coverOut u)) ha₁.2
  obtain ⟨χ, r1, r2, r3, r4, r5⟩ := part_clock B hb₁.2
  obtain ⟨u₁, hu₁, hu₁'⟩ := p3 (show a₁ ∈ Icc (0:ℝ) 1 from ⟨ha₁.1, ha₁.2.le⟩)
  have hu₁1 : u₁ < 1 := lt_of_le_of_ne hu₁.2 fun e => by
    rw [e, p4] at hu₁'; linarith [ha₁.2]
  -- the composed clock on `[u₁, 1]`
  have hφm : ∀ r ∈ Icc u₁ 1, φ r ∈ Icc a₁ 1 := fun r hr => by
    have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hu₁.1.trans hr.1, hr.2⟩
    exact ⟨hu₁' ▸ p1 hu₁ hr' hr.1, (p2 hr').2⟩
  set κ := fun r => ψ (φ r) with hκ
  have κm : MonotoneOn κ (Icc u₁ 1) := fun r hr r' hr' h =>
    q1 (hφm r hr) (hφm r' hr') (p1 ⟨hu₁.1.trans hr.1, hr.2⟩ ⟨hu₁.1.trans hr'.1, hr'.2⟩ h)
  have κr : ∀ r ∈ Icc u₁ 1, c₀.run (κ r) = coverOut u (A.run r) := fun r hr => by
    rw [← heq]
    show ((A.map (coverOut u)).part a₁ 1).run (ψ (φ r)) = _
    rw [q5 _ (hφm r hr)]
    exact p5 r ⟨hu₁.1.trans hr.1, hr.2⟩
  have κs : SurjOn κ (Icc u₁ 1) (Icc 0 1) := by
    intro y hy
    obtain ⟨s, hs, hs'⟩ := q2 hy
    obtain ⟨r, hr, hr'⟩ := p3 (show s ∈ Icc (0:ℝ) 1 from ⟨ha₁.1.trans hs.1, hs.2⟩)
    rcases le_total u₁ r with h1 | h1
    · exact ⟨r, ⟨h1, hr.2⟩, by show ψ (φ r) = y; rw [hr', hs']⟩
    · refine ⟨u₁, ⟨le_rfl, hu₁1.le⟩, ?_⟩
      have h2 : s = a₁ := le_antisymm (by rw [← hr', ← hu₁']; exact p1 hr hu₁ h1) hs.1
      show ψ (φ u₁) = y
      rw [hu₁', ← h2, hs']
  have hne0 : ∀ r ∈ Ioc (0:ℝ) 1, A.run r ≠ pt 0 := fun r hr e =>
    hr.1.ne' (hA ⟨hr.1.le, hr.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans hA0.symm))
  constructor
  · obtain ⟨O, hO, h1⟩ := near_tip (times_of_simple hA) hu₁1
    refine ⟨O, hO, ?_⟩
    rintro _ hx ⟨r, hr, rfl⟩
    have hr' : r ∈ Icc u₁ 1 := ⟨(h1 r hr hx).le, hr.2⟩
    have h2 : κ r ∈ Icc (0:ℝ) 1 := q3 (hφm r hr')
    obtain ⟨s, hs, hs'⟩ := r2 h2
    rw [← κr r hr', ← hs', r5 s hs]
    exact ⟨s, ⟨hb₁.1.trans hs.1, hs.2⟩, rfl⟩
  · intro O hO
    obtain ⟨η, hη, h1⟩ := Metric.mem_nhds_iff.1 ((continuous_run A).continuousAt.preimage_mem_nhds
      (show O ∈ 𝓝 (A.run 1) from hO))
    set r₀ := max ((u₁ + 1) / 2) (1 - η / 2) with hr₀
    have e1 : (u₁ + 1) / 2 ≤ r₀ := le_max_left _ _
    have e2 : 1 - η / 2 ≤ r₀ := le_max_right _ _
    have e3 : r₀ < 1 := max_lt (by linarith) (by linarith)
    have e4 : 0 < r₀ := by linarith [hu₁.1]
    have hstr : StrictMonoOn κ (Icc r₀ 1) := by
      refine strict_clock hu (E := c₀) e4.le (κm.mono (Icc_subset_Icc (by linarith) le_rfl))
        (fun r hr => κr r ⟨by linarith [hr.1], hr.2⟩) hA fun r hr => hne0 r ⟨e4.trans_le hr.1, hr.2⟩
    have hκ1 : κ 1 = 1 := by show ψ (φ 1) = 1; rw [p4, q4]
    have hy₀ : κ r₀ < 1 := by
      rw [← hκ1]; exact hstr ⟨le_rfl, e3.le⟩ ⟨e3.le, le_rfl⟩ e3
    have hr₀m : r₀ ∈ Icc u₁ 1 := ⟨by linarith, e3.le⟩
    have hκ0 : 0 ≤ κ r₀ := (q3 (hφm r₀ hr₀m)).1
    obtain ⟨σ₀, hσ₀, hσ₀'⟩ := r2 (show (κ r₀ + 1) / 2 ∈ Icc (0:ℝ) 1 from
      ⟨by linarith, by linarith⟩)
    have hσ₀1 : σ₀ < 1 := lt_of_le_of_ne hσ₀.2 fun e => by rw [e, r4] at hσ₀'; linarith
    obtain ⟨O', hO', h2⟩ := near_tip hB hσ₀1
    refine ⟨O', hO', ?_⟩
    rintro _ hy ⟨τ, hτ, rfl⟩
    have h3 := h2 τ hτ hy
    have hτ' : τ ∈ Icc b₁ 1 := ⟨hσ₀.1.trans h3.le, hτ.2⟩
    have h4 : κ r₀ < χ τ := by
      have := r1 hσ₀ hτ' h3.le
      rw [hσ₀'] at this; linarith
    obtain ⟨r, hr, hr'⟩ := κs (r3 hτ')
    have h5 : r₀ < r := by
      by_contra h6
      have := κm hr hr₀m (not_lt.1 h6)
      rw [hr'] at this; linarith
    have hr01 : r ∈ Icc (0:ℝ) 1 := ⟨hu₁.1.trans hr.1, hr.2⟩
    refine ⟨A.run r, h1 ?_, ⟨r, hr01, rfl⟩, ?_⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2]
    · rw [← κr r hr, hr', r5 τ hτ']

end IGBlueprint.Lib.N59_2Fin
