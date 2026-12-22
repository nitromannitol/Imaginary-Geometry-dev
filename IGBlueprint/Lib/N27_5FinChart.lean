import IGBlueprint.Lib.N27_5FinTipB
import IGBlueprint.Lib.N27_3FinRegs
import IGBlueprint.Lib.N27_3K7Chart
import IGBlueprint.Lib.N27_1FinOpn

/-!
# Node 27.5: the chart of a cut disc at a new tip

`exists_tipX`: for a stopped ray with a new tip in a disc which does not contain the start, the component of the
disc without the past at the tip has a conformal map from the half-plane which is a tip chart `TipX` at all
heights, with scale `1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im
open IGBlueprint.Lib.N30_2Fin (cell isOpen_cell isSimplyConnected_cell cell_subset)

/-! ### Rescaling -/

theorem scale_H {r : ℝ} (hr : 0 < r) {u : ℂ} : (r : ℂ) * u ∈ H ↔ u ∈ H := by
  show 0 < ((r : ℂ) * u).im ↔ 0 < u.im
  rw [Complex.im_ofReal_mul]
  exact mul_pos_iff_of_pos_left hr

theorem scale_ball {r δ : ℝ} (hr : 0 < r) {u : ℂ} : (r : ℂ) * u ∈ ball (0 : ℂ) δ ↔ u ∈ ball (0 : ℂ) (δ / r) := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    lt_div_iff₀ hr, mul_comm]

theorem flat_scale {k₀ : ℂ → ℂ} {r δ : ℝ} (hr : 0 < r) (h : FlatAt k₀ 0 δ) :
    FlatAt (fun u => k₀ (r * u)) 0 (δ / r) := by
  have hb : ∀ {u : ℂ}, u ∈ ball ((0 : ℝ) : ℂ) (δ / r) → (r : ℂ) * u ∈ ball ((0 : ℝ) : ℂ) δ := fun {u} hu => by
    rw [Complex.ofReal_zero] at hu ⊢; exact (scale_ball hr).2 hu
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have him : ∀ u : ℂ, ((r : ℂ) * u).im = r * u.im := fun u => by simp
  refine ⟨h.diff.comp (by fun_prop) fun u hu => hb hu, fun u hu v hv he => ?_, fun z hz h0 => ?_, fun z hz h0 => ?_,
    fun z hz h0 => ?_, fun t ht => ?_⟩
  · exact mul_left_cancel₀ hrc (h.inj (hb hu) (hb hv) he)
  · exact h.up _ (hb hz) (by rw [him]; positivity)
  · exact h.real _ (hb hz) (by rw [him, h0, mul_zero])
  · exact h.down _ (hb hz) (by rw [him]; exact mul_neg_of_pos_of_neg hr h0)
  · have h1 : (r : ℂ) * t = ((r * t : ℝ) : ℂ) := by push_cast; ring
    have h2 := h.pos (r * t) (h1 ▸ hb ht)
    have h3 : deriv (fun u => k₀ (r * u)) (t : ℂ) = r * deriv k₀ ((r * t : ℝ) : ℂ) := by
      have h4 : DifferentiableAt ℂ k₀ ((r : ℂ) * t) := h.diff.differentiableAt (isOpen_ball.mem_nhds (hb ht))
      have h5 : HasDerivAt (fun u : ℂ => (r : ℂ) * u) r (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul (r : ℂ)
      have h6 := h4.hasDerivAt.comp (t : ℂ) h5
      rw [← h1, mul_comm]; exact h6.deriv
    rw [h3]
    constructor
    · rw [Complex.im_ofReal_mul, h2.1, mul_zero]
    · rw [Complex.re_ofReal_mul]; exact mul_pos hr h2.2

theorem tip_scale {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ r : ℝ} (hr : 0 < r) (C : Tip K o G k₀ δ) :
    Tip K o (fun u => G (r * u)) (fun u => k₀ (r * u)) (δ / r) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨C.hull, C.hz, ⟨div_pos C.chart.pos hr, C.chart.diff.comp (by fun_prop) fun u hu => (scale_H hr).2 hu,
    fun u hu v hv h => mul_left_cancel₀ hrc (C.chart.inj ((scale_H hr).2 hu) ((scale_H hr).2 hv) h),
    fun u hu => C.chart.maps ((scale_H hr).2 hu), flat_scale hr C.chart.flat, by simp [C.chart.zero],
    fun u hu => C.chart.eq ⟨(scale_H hr).2 hu.1, (scale_ball hr).2 hu.2⟩⟩, fun u hu => C.ne _ ((scale_H hr).2 hu),
    fun u hu => C.small _ ((scale_ball hr).2 hu)⟩

/-! ### The outer cap -/

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ a D : ℝ}

theorem outer_pt (h : CapChart G δ k₀) (ha : 0 < a) (hD : 0 < D) (hδ : D < δ) {p : ℂ}
    (hp : p ∈ closure (points (inest G k₀ a D).outer.inside)) :
    ∃ v ∈ closure (kcap (a + 2) (D / 2)), v ∈ S0 δ ∧ 0 ≤ v.im ∧ p = hat G k₀ v := by
  have hr := kcap_region (h := a + 2) (d := D / 2) (by linarith) (by linarith)
  have h1 : points (inest G k₀ a D).outer.inside = G '' kcap (a + 2) (D / 2) :=
    points_win (h.icap_region (a := a + 2) (d := D / 2) (by linarith) (by linarith) (by linarith)).op
  rw [h1, h.closure_image hr (by linarith) (by linarith)] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  refine ⟨v, hv, h.dom' hr (by linarith) (by linarith) hv, ?_, rfl⟩
  rw [closure_kcap (by linarith) (by linarith)] at hv
  exact hv.1

theorem outer_out (C : Tip K o G k₀ δ) (ha : 0 < a) (hD : 0 < D) (hδ : D < δ) :
    o.z ∉ closure (points (inest G k₀ a D).outer.inside) := by
  intro h
  obtain ⟨v, -, hv, -, he⟩ := outer_pt C.chart ha hD hδ h
  have h0 : o.f o.z = 0 := by unfold Opening.f; rw [sub_self, mul_zero, zero_div]
  exact C.f_ne hv (he ▸ h0)

theorem outer_maps (C : Tip K o G k₀ δ) (ha : 0 < a) (hD : 0 < D) (hδ : D < δ) {S : Set ℂ} (hS : IsClosed S)
    (hm : ∀ u ∈ H, phys K o (G u) ∈ S) :
    MapsTo (phys K o) (closure (points (inest G k₀ a D).outer.inside)) S := by
  intro p hp
  obtain ⟨v, -, hv, hv0, rfl⟩ := outer_pt C.chart ha hD hδ hp
  have h1 := C.phys_hat_cont v ⟨hv, hv0⟩
  have hsub : H ⊆ S0 δ ∩ {u | 0 ≤ u.im} := fun u hu => ⟨Or.inl hu, (show 0 < u.im from hu).le⟩
  have hne : (𝓝[H] v).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : closure H = {z : ℂ | 0 ≤ z.im} := by
      show closure {z : ℂ | 0 < z.im} = _
      exact Complex.closure_setOfPred_lt_im 0
    rw [this]; exact hv0
  refine hS.mem_of_tendsto (h1.mono hsub) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Tip.phys_hat hu]; exact hm u hu

/-! ### The chart -/

variable {e : PlaneRay} {T τ : ℝ} {p : Seed} {V : Window}

/-- The image of the chart. -/
abbrev chartMap (e : PlaneRay) (τ : ℝ) (o : Opening) (G : ℂ → ℂ) (u : ℂ) : ℂ := phys (e.trace τ) o (G u)

/-- **A tip chart of a cut disc.** -/
theorem exists_tipX (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T) (hp : p.good) {c : ℂ} {ρ : ℝ}
    (hmem : e.η τ ∈ ball c ρ) (h0 : (0 : ℂ) ∉ ball c ρ) (hV : closure (ball c ρ) ⊆ points V) :
    ∃ (o : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (q : ℂ),
      (∀ a > 0, TipX e τ p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a 1) ∧ BijOn (chartMap e τ o G) H (cell c ρ q (e.trace τ)) ∧
      ∃ s > 0, ball (e.η τ) s \ e.trace τ ⊆ chartMap e τ o G '' H := by
  have hh := hull_trace hg hτ
  have hhul : hul 0 (N27_3K7.rcd e τ) = e.trace τ := by
    rw [N27_3K7.hul_eq]; simp
  have hcrv : N27_3K7.crv 0 e τ = e.η τ := by simp [N27_3K7.crv]
  obtain ⟨ψ, q, d1, d2, d3, d4, s, hs, d5⟩ := N27_3K7.common_chart (e := fun _ => e) (T := fun _ => T)
    (τ := fun _ => τ) (z := fun _ => 0) (fun _ => hN) (fun _ => hg) (fun _ => hτ) rfl (by rwa [hcrv]) (fun _ => h0)
    rfl
  rw [hhul] at d2 d5
  rw [hcrv] at d5
  obtain ⟨κ, δ₀, hδ₀, f1, f2, f3⟩ := d4 0
  have hbk : ∀ u, N27_3Fin.bank 0 (N27_3K7.rcd e τ) u = F (e.trace τ) (E (u - (e.U τ : ℂ))) := fun u => by
    rw [N27_3K7.bank_eq, add_zero]
  rw [Complex.ofReal_zero] at f2 f3
  have hb0 : ball ((0 : ℝ) : ℂ) δ₀ = ball (0 : ℂ) δ₀ := by rw [Complex.ofReal_zero]
  obtain ⟨G₁, k₁, δ₁, C₁, e₁⟩ := N27_3K4.exists_tip hg hτ d1 d2.injOn (fun u hu h => d3 0 hu (hhul ▸ h)) hδ₀
    (hb0 ▸ f1.diff.continuousOn) (fun u hu => f1.up u (hb0 ▸ hu.2) hu.1)
    (fun t ht => f1.real _ (hb0 ▸ ht) (by simp)) f2 (fun u hu => by rw [f3 hu, Function.comp_apply, hbk])
  -- the usable opening
  have hρ : -2 < p.ρ := hp.2
  obtain ⟨o, o1, o2, o3, c₀, hc₀, o4⟩ := exists_opening (w := -e.U τ) (x := e.X τ) (ρ := p.ρ) hN.X hρ
  have hoz : 0 < o.z.im := (N24_1Fin.geo_of_valid o2).z_pos
  have how : o.a = e.lifted p.ρ τ := by
    rw [o1]; show _ = CircleWord.reciprocal (-e.U τ) (-(e.U τ + e.X τ)) p.ρ
    congr 1; ring
  obtain ⟨G₂, k₂, δ₂, C₂, e₂⟩ := C₁.change hoz (by rw [o1]; rfl)
  -- the scale
  have hkc : ContinuousAt k₂ 0 := by
    have := C₂.chart.flat.diff.continuousOn
    rw [Complex.ofReal_zero] at this
    exact this.continuousAt (ball_mem_nhds _ C₂.chart.pos)
  obtain ⟨r₁, hr₁, hsm⟩ := Metric.eventually_nhds_iff_ball.1
    (hkc.norm.eventually_lt continuousAt_const (show ‖k₂ 0‖ < c₀ by rw [C₂.chart.zero, norm_zero]; exact hc₀))
  set r := min δ₂ r₁ / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min C₂.chart.pos hr₁)
  have hrd : r < δ₂ := by have := min_le_left δ₂ r₁; have := C₂.chart.pos; linarith
  have hrr : r < r₁ := by have := min_le_right δ₂ r₁; linarith
  have C := tip_scale hr0 C₂
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, a3, b3, c3⟩ := C.exists_logs
  have hval : ∀ u ∈ H, chartMap e τ o (fun u => G₂ (r * u)) u = ψ (r * u) := fun u hu => by
    have h1 := (scale_H hr0).2 hu
    show phys (e.trace τ) o (G₂ (r * u)) = _
    rw [e₂ _ h1, e₁ _ h1]
  have hbij : BijOn (fun u : ℂ => (r : ℂ) * u) H H := by
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    refine ⟨fun u hu => (scale_H hr0).2 hu, fun u _ v _ h => mul_left_cancel₀ hrc h, fun u hu =>
      ⟨(r : ℂ)⁻¹ * u, ?_, by simp only; rw [mul_inv_cancel_left₀ hrc]⟩⟩
    rw [← scale_H hr0, mul_inv_cancel_left₀ hrc]; exact hu
  have hB : BijOn (chartMap e τ o fun u => G₂ (r * u)) H (cell c ρ q (e.trace τ)) :=
    (d2.comp hbij).congr fun u hu => (hval u hu).symm
  refine ⟨o, fun u => G₂ (r * u), fun u => k₂ (r * u), δ₂ / r, ℓ₁, ℓ₂, ℓ₃, q, fun a ha => ?_, hB, s, hs, ?_⟩
  · have hδ : 1 < δ₂ / r := by rwa [one_lt_div hr0]
    refine ⟨C, ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩, ha, one_pos, hδ, how, o2, o3, outer_out C ha one_pos hδ,
      ⟨c₀, hc₀, o4, fun z hz => hsm _ ?_⟩, ?_⟩
    · rw [scale_ball hr0]
      exact ball_subset_ball ((one_lt_div hr0).2 hrr).le hz
    · refine (outer_maps C ha one_pos hδ isClosed_closure fun u hu => ?_).mono_right hV
      exact subset_closure (cell_subset _ _ _ _ (hB.mapsTo hu)).1
  · rw [hB.image_eq, ← d2.image_eq]; exact d5

end IGBlueprint.Lib.N27_5Fin
