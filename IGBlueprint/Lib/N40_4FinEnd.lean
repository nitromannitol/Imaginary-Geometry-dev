import IGBlueprint.Lib.N40_4FinCon

/-!
# Node 40.4: contacts with arbitrarily small and arbitrarily large real part

`lens_left`, `lens_right`: a lens whose entry (exit) is far out on the left (right). `fibre_far`: the statement for a fixed
first ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_15Fin IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)

variable {p : Seed} {θ φ : ℝ} {a b : PlaneRay}

theorem re_lt_of {z : ℂ} {M : ℝ} (h : (pk z).re < squeeze M) : z.re < M := by
  rw [pk_re] at h; exact strictMono_squeeze.lt_iff_lt.1 h

theorem lt_re_of {z : ℂ} {M : ℝ} (h : squeeze M < (pk z).re) : M < z.re := by
  rw [pk_re] at h; exact strictMono_squeeze.lt_iff_lt.1 h

/-- The time of a lens which contains a point of the second line. -/
theorem time_in {l : Lens} {B : Passage} {t₀ t₁ : ℝ} {χ : ℝ → ℝ} {ρ : ℝ → ℂ} (T : Trip b l B t₀ t₁ χ ρ) {r : ℝ}
    (hr : b.tipLog r ∈ points l.dom) : il r ∈ Icc t₀ t₁ := by
  refine T.back _ (Ioo_subset_Icc_self (il_mem r)) (subset_closure ⟨b.tipLog r, hr, ?_⟩)
  rw [lineArc_mid (il_mem r), lt_il, T.pos]; rfl

/-- **There is a lens whose right wall is far out on the left near the entry.** -/
theorem lens_left (hP : Pair p θ φ a b) (M : ℝ) : ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧
    ∃ δ > 0, ∀ x ∈ Ioo (0 : ℝ) δ, (l.liftMap (x : ℂ)).re < M := by
  obtain ⟨T₀, hT⟩ := eventually_atBot.1 (hP.new.line.lo.eventually (eventually_lt_atBot M))
  obtain ⟨r, hr, hrg⟩ := N29_9Fin.dense_gap hP (sub_one_lt T₀)
  obtain ⟨l, hl, hs, hin⟩ := N29_9Fin.exists_lens_at hP hrg
  refine ⟨l, hl, hs, ?_⟩
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl.1
  obtain ⟨hL, -⟩ := exists_cellmap hP.old p θ hl.1
  have hE := exists_ends hl.1.1 hL T.en T.ex
  have h1 := time_in T hin
  have h2 : (lineArc (sheets p φ b.sequence 0).pos t₀).re < squeeze M := by
    rcases T.t0.eq_or_lt with h0 | h0
    · rw [← h0, lineArc_zero]
      exact (abs_lt.1 (abs_squeeze_lt M)).1
    · have h3 : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1.1.trans_lt (il_mem r).2⟩
      rw [lineArc_mid h3, T.pos, pk_re]
      refine strictMono_squeeze (hT _ ?_)
      have h4 := lt_strictMono.monotoneOn h3 (il_mem r) h1.1
      rw [lt_il] at h4
      exact h4.trans hr.2.le
  have h3 := (Complex.continuous_re.tendsto _).comp hE.start |>.eventually (gt_mem_nhds h2)
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  refine ⟨δ, hδ, fun x hx => re_lt_of (h4 ⟨?_, ?_⟩)⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2
  · exact ⟨mem_clH.2 (by simp), by simpa using hx.1.ne'⟩

/-- **There is a lens whose right wall is far out on the right near the exit.** -/
theorem lens_right (hP : Pair p θ φ a b) (M : ℝ) : ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧
    ∃ R > 0, ∀ x : ℝ, R < x → M < (l.liftMap (x : ℂ)).re := by
  obtain ⟨T₀, hT⟩ := eventually_atTop.1 (hP.new.line.hi.eventually (eventually_gt_atTop M))
  obtain ⟨r, hr, hrg⟩ := N29_9Fin.dense_gap hP (lt_add_one T₀)
  obtain ⟨l, hl, hs, hin⟩ := N29_9Fin.exists_lens_at hP hrg
  refine ⟨l, hl, hs, ?_⟩
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl.1
  obtain ⟨hL, -⟩ := exists_cellmap hP.old p θ hl.1
  have hE := exists_ends hl.1.1 hL T.en T.ex
  have h1 := time_in T hin
  have h2 : squeeze M < (lineArc (sheets p φ b.sequence 0).pos t₁).re := by
    rcases T.t1.eq_or_lt with h0 | h0
    · rw [h0, lineArc_one]
      exact (abs_lt.1 (abs_squeeze_lt M)).2
    · have h3 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨(il_mem r).1.trans_le h1.2, h0⟩
      rw [lineArc_mid h3, T.pos, pk_re]
      refine strictMono_squeeze (hT _ ?_)
      have h4 := lt_strictMono.monotoneOn (il_mem r) h3 h1.2
      rw [lt_il] at h4
      exact hr.1.le.trans h4
  have h3 := (Complex.continuous_re.tendsto _).comp hE.finish |>.eventually (lt_mem_nhds h2)
  rw [eventually_inf_principal, eventually_comap] at h3
  obtain ⟨R, h4⟩ := eventually_atTop.1 h3
  refine ⟨max R 1, by positivity, fun x hx => lt_re_of (h4 x ((le_max_left _ _).trans hx.le) (x : ℂ) ?_ ?_)⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg ((zero_lt_one.trans_le (le_max_right R 1)).trans hx).le]
  · have h0 : 0 < x := (zero_lt_one.trans_le (le_max_right R 1)).trans hx
    exact ⟨mem_clH.2 (by simp), by simpa using h0.ne'⟩

/-- The two lines meet on the ground sheet far out on both sides. -/
def Far (a b : PlaneRay) : Prop := ∀ n : ℕ, (∃ s u, b.tipLog u = a.tipLog s ∧ (a.tipLog s).re < -n) ∧
  ∃ s u, b.tipLog u = a.tipLog s ∧ (n : ℝ) < (a.tipLog s).re

variable {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {b : Ω → PlaneRay} {g : Ω → PlaneField}
  {D : ℚ → Ω → PlaneField}

/-- The crossing of each scaled lens is a chordal path with the weights of the cone. -/
theorem crossing (hp : p.good) (hk : p.q < 4) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ)) (F : FibreData κ p θ φ a b g D)
    {l : Lens} (hl : l.based p θ a.sequence) (hs : l.scaled) {Q : Curve → Prop}
    (hQ : ∀ᵐ c ∂chordal p.q (coneWord p ((φ - θ) * p.σ)), Q c) : ∀ᵐ x ∂κ, Q (l.transit p φ (b x).sequence) := by
  have h1 := N15_6.hasLawOn_graphPath hp.1 (cone_ordered p ((φ - θ) * p.σ))
  rw [cone_field hp] at h1
  rw [← h1.2] at hQ
  have h2 := ae_of_ae_map h1.1 hQ
  rw [← (F.law l hl).2] at h2
  filter_upwards [ae_of_ae_map (F.law l hl).1 h2, N29_8Fib.fibre_graph hp hk hd F l hl hs] with x h3 h4
  rw [h4]; exact h3

/-- **A small gap**: the lines meet far out on both sides. -/
theorem fibre_far (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ))
    (F : FibreData κ p θ φ a b g D) (hs : (φ - θ) * p.σ / lam p.q - 2 < avoid p.q) : ∀ᵐ x ∂κ, Far a (b x) := by
  have := F.prob
  obtain ⟨x₀, hx₀⟩ := F.pair.exists
  have hg := gap_mem hσ hd
  have hl0 := N29_8Fib.lam_pos hp
  have h1 : 0 < (p.r - (φ - θ) * p.σ) / lam p.q := div_pos (sub_pos.2 hg.2) hl0
  have h2 : 0 < (φ - θ) * p.σ / lam p.q := div_pos hg.1 hl0
  have h3 := touch_ae (k := p.q) ⟨hp.1, hk⟩ (l := (p.r - (φ - θ) * p.σ) / lam p.q - 2)
    (r := (φ - θ) * p.σ / lam p.q - 2) (by linarith) (by linarith) hs
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨l, hl, hsc, δ, hδ, hl'⟩ := lens_left hx₀ (-n)
  obtain ⟨j, hj, hsj, R, hR, hj'⟩ := lens_right hx₀ n
  filter_upwards [F.pair, crossing hp hk hd F hl hsc h3, crossing hp hk hd F hj hsj h3] with x hP h4 h5
  constructor
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    obtain ⟨t, ht, y, hy, e⟩ := (h4 m).1
    obtain ⟨s, u, h6, h7⟩ := touch_right hP hl.1 hy.1 ht e
    exact ⟨s, u, h6, h7 ▸ hl' y ⟨hy.1, hy.2.trans hm⟩⟩
  · obtain ⟨m, hm⟩ := exists_nat_gt R
    obtain ⟨t, ht, y, hy, e⟩ := (h5 m).2
    obtain ⟨s, u, h6, h7⟩ := touch_right hP hj.1 (by linarith) ht e
    exact ⟨s, u, h6, h7 ▸ hj' y (by linarith)⟩

/-- **A large gap**: the lines do not meet on the ground sheet, if the first ray is injective. -/
theorem fibre_none (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hd : φ - θ ∈ Ioo 0 (p.r / p.σ))
    (F : FibreData κ p θ φ a b g D) (hr : avoid p.q ≤ (φ - θ) * p.σ / lam p.q - 2) (ha : Function.Injective a.η) :
    ∀ᵐ x ∂κ, ∀ s u, (b x).tipLog u ≠ a.tipLog s := by
  have := F.prob
  obtain ⟨x₀, hx₀⟩ := F.pair.exists
  obtain ⟨l, hl, hs⟩ := exists_lens hx₀
  have h3 := N14_1.ae_avoid_full_of_threshold (k := p.q) ⟨hp.1, hk.le⟩ (N29_8Fib.cone_legal hp (gap_mem hσ hd)) .right
    fun r h0 => by rw [coneWord, N7_1.cum_adj_right _ _ h0]; exact hr
  filter_upwards [F.pair, crossing hp hk hd F hl hs h3] with x hP h4
  exact no_contact hP ha hl.1 h4

end IGBlueprint.Lib.N40_4Fin
