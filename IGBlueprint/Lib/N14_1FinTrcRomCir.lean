import IGBlueprint.Lib.N14_1FinTrcFwdLen
import IGBlueprint.Lib.N14_1FinTrcFwdGat
import IGBlueprint.Lib.N10_7FinZp

/-!
# Node 14.1, room at a tip: circles around any centre

`Φ` is a chart into the half-plane, `u` a function on the plane with energy at most `E`.

* `arcs`: between two radii there is a circle around `c` on whose part in the closed half-plane the function `u ∘ Φ` varies little.
* **`order`**: a connected set with the point `0` on which `u ∘ Φ = c₀` and a connected set with the point `∞` on which it is `c₁`,
  `|c₀ - c₁| = 1`: if the energy is small, every point of the first set has a smaller modulus than every point of the second one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N10_7Fin (sq_diff_le meas_grad grad_le Zp)
open IGBlueprint.Lib.N9_3Fin (ext)
open QuantumZipper (H)

attribute [-instance] curveTopology

variable {Φ : SphereMap} {u : ℂ → ℝ} {E : ℝ} {c : ℂ} {a b : ℝ}

/-- The point of the circle around `c`. -/
def cc (c : ℂ) (t y : ℝ) : ℂ := c + Complex.exp ⟨t, y⟩

theorem cc_im (t y : ℝ) : (cc c t y).im = c.im + Real.exp t * Real.sin y := by simp [cc, Complex.exp_im]

theorem cc_norm (t y : ℝ) : ‖cc c t y - c‖ = Real.exp t := by simp [cc, Complex.norm_exp]

theorem cc_cont (t : ℝ) : Continuous fun y => cc c t y := by
  have : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
  exact continuous_const.add (Complex.continuous_exp.comp this)

/-- The angles are chosen between `-π / 2` and `3 π / 2`. -/
theorem exists_ang {w : ℂ} {t : ℝ} (h : ‖w - c‖ = Real.exp t) : ∃ y ∈ Icc (-(π / 2)) (3 * π / 2), cc c t y = w := by
  have hne : w - c ≠ 0 := fun e => by rw [e, norm_zero] at h; exact (Real.exp_pos t).ne h
  have h1 : cc c t (w - c).arg = w := by
    have h2 : (⟨t, (w - c).arg⟩ : ℂ) = Complex.log (w - c) := by
      apply Complex.ext
      · rw [Complex.log_re, h, Real.log_exp]
      · rw [Complex.log_im]
    unfold cc; rw [h2, Complex.exp_log hne]; ring
  have h3 := Complex.neg_pi_lt_arg (w - c)
  have h4 := Complex.arg_le_pi (w - c)
  have hπ := Real.pi_pos
  by_cases h5 : -(π / 2) ≤ (w - c).arg
  · exact ⟨_, ⟨h5, by linarith⟩, h1⟩
  · refine ⟨(w - c).arg + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
    unfold cc at h1 ⊢
    have : (⟨t, (w - c).arg + 2 * π⟩ : ℂ) = ⟨t, (w - c).arg⟩ + 2 * π * Complex.I := by apply Complex.ext <;> simp
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact h1

/-- The part of the strip which is mapped into the half-plane. -/
def pie (c : ℂ) (a b : ℝ) : Set ℂ := {s | (s.re ∈ Ioo a b ∧ s.im ∈ Ioo (-(π / 2)) (3 * π / 2)) ∧ 0 < (c + Complex.exp s).im}

theorem pie_open : IsOpen (pie c a b) := by
  refine ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)).inter ?_
  exact isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_const.add Complex.continuous_exp))

theorem sin_mid {y₁ y₂ y : ℝ} (h1 : -(π / 2) ≤ y₁) (h2 : y₂ ≤ 3 * π / 2) (hy : y ∈ Icc y₁ y₂) :
    min (Real.sin y₁) (Real.sin y₂) ≤ Real.sin y := by
  rcases le_total y (π / 2) with h | h
  · exact (min_le_left _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two h1 h hy.1)
  · refine (min_le_right _ _).trans ?_
    rw [← Real.sin_pi_sub y₂, ← Real.sin_pi_sub y]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hy.2])

theorem energy_pie (hΦ : Zp Φ) (hu : Tfn u E) : ContDiffOn ℝ 1 (u ∘ fun s => localCoord Φ (c + Complex.exp s)) (pie c a b) ∧
    ∫⁻ z in pie c a b, ENNReal.ofReal (‖fderiv ℝ (u ∘ fun s => localCoord Φ (c + Complex.exp s)) z‖ ^ 2) ≤ ENNReal.ofReal E := by
  set G : ℂ → ℂ := fun s => localCoord Φ (c + Complex.exp s) with hGd
  have hG : DifferentiableOn ℂ G (pie c a b) :=
    hΦ.diff.comp ((differentiable_const _).add Complex.differentiable_exp).differentiableOn fun s hs => hs.2
  have hi : InjOn G (pie c a b) := fun s hs s' hs' e => by
    have h1 := add_left_cancel (hΦ.injH hs.2 hs'.2 e)
    have h2 := Complex.exp_eq_exp_iff_exists_int.1 h1
    obtain ⟨n, hn⟩ := h2
    have h3 := congrArg Complex.im hn
    simp at h3
    have hπ := Real.pi_pos
    have h4 : n = 0 := by
      have h5 := hs.1.2; have h6 := hs'.1.2
      have h7 : (n : ℝ) < 1 := by by_contra h; nlinarith [not_lt.1 h, h5.1, h5.2, h6.1, h6.2]
      have h8 : (-1 : ℝ) < n := by by_contra h; nlinarith [not_lt.1 h, h5.1, h5.2, h6.1, h6.2]
      have h9 : n < 1 := by exact_mod_cast h7
      have h10 : -1 < n := by exact_mod_cast h8
      omega
    rw [hn, h4]; simp
  have hconf : QuantumZipper.K3.IsConformalOnto G (pie c a b) (G '' pie c a b) :=
    ⟨pie_open, hG, hi, rfl, fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn pie_open hG hi hz⟩
  have hu1 : ContDiff ℝ 1 u := hu.smooth.of_le (by exact_mod_cast le_top)
  have huc : Continuous fun z => ‖fderiv ℝ u z‖ ^ 2 := (hu1.continuous_fderiv one_ne_zero).norm.pow 2
  have hui : Integrable fun z => ‖fderiv ℝ u z‖ ^ 2 :=
    huc.integrable_of_hasCompactSupport (PlaneCover.hasCompactSupport_of_le (hu.supp.fderiv (𝕜 := ℝ)) fun z hz => by simp [hz])
  refine ⟨(hu.smooth.comp_contDiffOn hconf.contDiffOn).of_le (by exact_mod_cast le_top), ?_⟩
  calc _ = ∫⁻ w in G '' pie c a b, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) := QuantumZipper.K3.lintegral_norm_fderiv_sq_comp hconf hu.smooth
    _ ≤ ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ w, ‖fderiv ℝ u w‖ ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hui (.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hu.cost

/-- **A line with small gradient** in an open set. -/
theorem slice_on {f : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen S) (hab : a < b)
    (hE : ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ ENNReal.ofReal E) :
    ∃ t ∈ Ioo a b, ∫⁻ y in {y : ℝ | (⟨t, y⟩ : ℂ) ∈ S}, ENNReal.ofReal (‖fderiv ℝ f ⟨t, y⟩‖ ^ 2) ≤ ENNReal.ofReal (E / (b - a)) := by
  set F : ℂ → ℝ≥0∞ := S.indicator fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) with hF
  have hFm : Measurable F := (meas_grad f).indicator hS.measurableSet
  set J : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, F ⟨t, y⟩ with hJ
  have hm : Measurable fun p : ℝ × ℝ => F ⟨p.1, p.2⟩ := hFm.comp Complex.measurableEquivRealProd.symm.measurable
  have hJm : Measurable J := hm.lintegral_prod_right'
  have e1 : ∫⁻ t, J t = ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
    rw [← lintegral_indicator hS.measurableSet]
    have h1 := Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩)
    refine Eq.trans ?_ h1.symm
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hv : volume (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
  have h0 : 0 < b - a := by linarith
  obtain ⟨t, ht, h2⟩ := exists_le_setLAverage (μ := volume) (s := Ioo a b) (f := J)
    (by rw [hv]; exact (ENNReal.ofReal_pos.2 h0).ne') (by rw [hv]; exact ENNReal.ofReal_ne_top) hJm.aemeasurable
  refine ⟨t, ht, ?_⟩
  have h3 : J t ≤ ENNReal.ofReal (E / (b - a)) := by
    refine h2.trans ?_
    rw [setLAverage_eq, hv, ENNReal.ofReal_div_of_pos h0]
    exact ENNReal.div_le_div_right ((setLIntegral_le_lintegral _ _).trans (e1.trans_le hE)) _
  have hc : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
  refine le_trans (le_of_eq ?_) h3
  exact (lintegral_indicator (hS.preimage hc).measurableSet fun y : ℝ => ENNReal.ofReal (‖fderiv ℝ f ⟨t, y⟩‖ ^ 2)).symm

/-- **An arc on which the function varies little.** -/
theorem arcs (hΦ : Zp Φ) (hu : Tfn u E) (hc : 0 ≤ c.im) (hab : a < b) : ∃ t ∈ Ioo a b, ∀ w₁ w₂ : ℂ, 0 ≤ w₁.im → 0 ≤ w₂.im →
    ‖w₁ - c‖ = Real.exp t → ‖w₂ - c‖ = Real.exp t →
      (ext u (Φ (pt w₁)) - ext u (Φ (pt w₂))) ^ 2 ≤ 2 * π * (E / (b - a)) := by
  obtain ⟨hs, h1⟩ := energy_pie (c := c) (a := a) (b := b) hΦ hu
  have hE0 := hu.nonneg
  obtain ⟨t, ht, h2⟩ := slice_on pie_open hab h1
  refine ⟨t, ht, ?_⟩
  set f := u ∘ fun s => localCoord Φ (c + Complex.exp s) with hf
  have hπ := Real.pi_pos
  have h0 : 0 ≤ E / (b - a) := div_nonneg hE0 (by linarith)
  have het := Real.exp_pos t
  -- two points in the open half-plane
  have key : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → (⟨t, y₁⟩ : ℂ) ∈ pie c a b → (⟨t, y₂⟩ : ℂ) ∈ pie c a b →
      (f ⟨t, y₂⟩ - f ⟨t, y₁⟩) ^ 2 ≤ 2 * π * (E / (b - a)) := by
    intro y₁ y₂ h12 m1 m2
    have hsub : ∀ y ∈ Icc y₁ y₂, (⟨t, y⟩ : ℂ) ∈ pie c a b := fun y hy => by
      refine ⟨⟨ht, m1.1.2.1.trans_le hy.1, hy.2.trans_lt m2.1.2.2⟩, ?_⟩
      have g1 := m1.2; have g2 := m2.2
      rw [Complex.add_im, Complex.exp_im] at g1 g2 ⊢
      have g3 := sin_mid m1.1.2.1.le m2.1.2.2.le hy
      rcases min_choice (Real.sin y₁) (Real.sin y₂) with e | e <;> rw [e] at g3
      · nlinarith
      · nlinarith
    have hd : ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun y : ℝ => f ⟨t, y⟩) (fderiv ℝ f ⟨t, y⟩ Complex.I) y := fun y hy => by
      have h1 : DifferentiableAt ℝ f ⟨t, y⟩ := (hs.contDiffAt (pie_open.mem_nhds (hsub y hy))).differentiableAt one_ne_zero
      have h2 : HasDerivAt (fun y : ℝ => (⟨t, y⟩ : ℂ)) Complex.I y := by
        have h3 : HasDerivAt (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (1 * Complex.I) y :=
          ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add _
        rw [one_mul] at h3
        exact h3.congr_of_eventuallyEq (.of_forall fun w => Complex.mk_eq_add_mul_I t w)
      exact h1.hasFDerivAt.comp_hasDerivAt y h2
    have hcd : ContinuousOn (fun y : ℝ => fderiv ℝ f ⟨t, y⟩ Complex.I) (Icc y₁ y₂) := by
      have h1 : ContinuousOn (fun z => fderiv ℝ f z Complex.I) (pie c a b) :=
        (hs.continuousOn_fderiv_of_isOpen pie_open le_rfl).clm_apply continuousOn_const
      refine h1.comp ?_ hsub
      have : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
      exact this.continuousOn
    have h3 := sq_diff_le (g := fun y => f ⟨t, y⟩) (g' := fun y => fderiv ℝ f ⟨t, y⟩ Complex.I) h12 hd hcd
    have h5 : 0 ≤ y₂ - y₁ := by linarith
    have h6 : (f ⟨t, y₂⟩ - f ⟨t, y₁⟩) ^ 2 ≤ (y₂ - y₁) * (E / (b - a)) := by
      refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h5 h0)).1 (h3.trans ?_)
      rw [ENNReal.ofReal_mul h5]
      refine mul_le_mul' le_rfl (le_trans ?_ h2)
      refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (grad_le (f := f) ⟨t, y⟩ Complex.I Complex.norm_I)).trans ?_
      exact lintegral_mono_set hsub
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ h0)
    linarith [m1.1.2.1, m2.1.2.2]
  have key' : ∀ y₁ y₂ : ℝ, (⟨t, y₁⟩ : ℂ) ∈ pie c a b → (⟨t, y₂⟩ : ℂ) ∈ pie c a b →
      (ext u (Φ (pt (cc c t y₁))) - ext u (Φ (pt (cc c t y₂)))) ^ 2 ≤ 2 * π * (E / (b - a)) := by
    intro y₁ y₂ m1 m2
    have e1 : ∀ y : ℝ, (⟨t, y⟩ : ℂ) ∈ pie c a b → ext u (Φ (pt (cc c t y))) = f ⟨t, y⟩ := fun y hy => by
      show ext u (Φ (pt (c + Complex.exp ⟨t, y⟩))) = _
      rw [hΦ.pt_eq (show c + Complex.exp ⟨t, y⟩ ∈ H from hy.2)]; rfl
    rw [e1 y₁ m1, e1 y₂ m2]
    rcases le_total y₁ y₂ with h | h
    · rw [← neg_sq, neg_sub]; exact key y₁ y₂ h m1 m2
    · exact key y₂ y₁ h m2 m1
  intro w₁ w₂ i1 i2 n1 n2
  obtain ⟨y₁, hy1, rfl⟩ := exists_ang n1
  obtain ⟨y₂, hy2, rfl⟩ := exists_ang n2
  -- push the points inside
  have push : ∀ y ∈ Icc (-(π / 2)) (3 * π / 2), 0 ≤ (cc c t y).im → ∀ ε ∈ Ioo (0 : ℝ) 1,
      (⟨t, y + ε * (π / 2 - y)⟩ : ℂ) ∈ pie c a b := by
    intro y hy h ε hε
    rw [cc_im] at h
    have hr : -(π / 2) < y + ε * (π / 2 - y) ∧ y + ε * (π / 2 - y) < 3 * π / 2 := by
      constructor <;> nlinarith [hy.1, hy.2, hε.1, hε.2]
    refine ⟨⟨ht, hr⟩, ?_⟩
    rw [Complex.add_im, Complex.exp_im]
    show 0 < c.im + Real.exp t * Real.sin (y + ε * (π / 2 - y))
    rcases lt_trichotomy y (π / 2) with h3 | h3 | h3
    · have : Real.sin y < Real.sin (y + ε * (π / 2 - y)) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two hy.1 (by nlinarith [hε.2]) (by nlinarith [hε.1])
      nlinarith
    · rw [h3, sub_self, mul_zero, add_zero, Real.sin_pi_div_two]; linarith
    · have : Real.sin y < Real.sin (y + ε * (π / 2 - y)) := by
        rw [← Real.sin_pi_sub y, ← Real.sin_pi_sub (y + _)]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hy.2]) (by nlinarith [hε.2]) (by nlinarith [hε.1])
      nlinarith
  have lim : ∀ y ∈ Icc (-(π / 2)) (3 * π / 2), 0 ≤ (cc c t y).im →
      Tendsto (fun ε : ℝ => ext u (Φ (pt (cc c t (y + ε * (π / 2 - y)))))) (𝓝[>] 0) (𝓝 (ext u (Φ (pt (cc c t y))))) := by
    intro y hy h
    refine (hu.cont.tendsto _).comp ?_
    have h1 : ContinuousWithinAt Φ (closure half) (pt (cc c t y)) := hΦ.cont _ (closed_pt h)
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h2 : Continuous fun ε : ℝ => pt (cc c t (y + ε * (π / 2 - y))) :=
        OnePoint.continuous_coe.comp ((cc_cont t).comp (by fun_prop))
      have h3 := h2.tendsto 0
      simp only [zero_mul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      exact closed_pt (push y hy h ε hε).2.le
  refine le_of_tendsto (((lim y₁ hy1 i1).sub (lim y₂ hy2 i2)).pow 2) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact key' _ _ (push y₁ hy1 i1 ε hε) (push y₂ hy2 i2 ε hε)

/-- A connected set with a point in the disk and one outside meets the circle. -/
theorem hit {K : Set Sph} (hK : IsPreconnected K) (hKc : K ⊆ closure half) {r : ℝ} {z : ℂ} (hz : pt z ∈ K) (hd : ‖z - c‖ < r)
    (ho : pole ∈ K ∨ ∃ z', pt z' ∈ K ∧ r < ‖z' - c‖) : ∃ w : ℂ, pt w ∈ K ∧ 0 ≤ w.im ∧ ‖w - c‖ = r := by
  have h1 : IsOpen (pt '' ball c r) := OnePoint.isOpenMap_coe _ isOpen_ball
  have h2 : IsOpen (pt '' closedBall c r)ᶜ := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  by_contra hno
  push Not at hno
  have h3 : K ⊆ pt '' ball c r ∪ (pt '' closedBall c r)ᶜ := by
    intro p hpK
    by_cases h4 : p ∈ pt '' closedBall c r
    · obtain ⟨v, hv, rfl⟩ := h4
      refine Or.inl ⟨v, ?_, rfl⟩
      rw [mem_closedBall, dist_eq_norm] at hv
      rw [mem_ball, dist_eq_norm]
      exact hv.lt_of_ne (hno v hpK (N6_3Fin.closure_half_coe (hKc hpK)))
    · exact Or.inr h4
  have h5 : (K ∩ (pt '' closedBall c r)ᶜ).Nonempty := by
    rcases ho with h | ⟨z', h, h'⟩
    · exact ⟨pole, h, by rintro ⟨v, -, e⟩; exact OnePoint.coe_ne_infty v e⟩
    · refine ⟨pt z', h, ?_⟩
      rintro ⟨v, hv, e⟩
      rw [← OnePoint.coe_injective e] at h'
      rw [mem_closedBall, dist_eq_norm] at hv
      exact absurd h' (not_lt.2 hv)
  obtain ⟨p, -, h6, h7⟩ := hK _ _ h1 h2 h3 ⟨pt z, hz, z, by rwa [mem_ball, dist_eq_norm], rfl⟩ h5
  exact h7 (image_mono ball_subset_closedBall h6)

/-- Two sets with values which differ by `1` do not both meet all circles between two radii. -/
theorem ratio (hΦ : Zp Φ) (hu : Tfn u E) (hc : 0 ≤ c.im) {r₁ r₂ c₀ c₁ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) (hcc : (c₀ - c₁) ^ 2 = 1)
    (hI : ∀ r ∈ Ioo r₁ r₂, ∃ w : ℂ, ext u (Φ (pt w)) = c₀ ∧ 0 ≤ w.im ∧ ‖w - c‖ = r)
    (hO : ∀ r ∈ Ioo r₁ r₂, ∃ w : ℂ, ext u (Φ (pt w)) = c₁ ∧ 0 ≤ w.im ∧ ‖w - c‖ = r) :
    Real.log (r₂ / r₁) ≤ 2 * π * E := by
  have h2 := h1.trans h12
  have hl : Real.log r₁ < Real.log r₂ := Real.log_lt_log h1 h12
  obtain ⟨t, ht, h⟩ := arcs hΦ hu hc hl
  have hr : Real.exp t ∈ Ioo r₁ r₂ := ⟨(Real.log_lt_iff_lt_exp h1).1 ht.1, (Real.lt_log_iff_exp_lt h2).1 ht.2⟩
  obtain ⟨w, e, i, n⟩ := hI _ hr
  obtain ⟨w', e', i', n'⟩ := hO _ hr
  have h3 := h w w' i i' n n'
  rw [e, e', hcc, ← mul_div_assoc, le_div_iff₀ (by linarith), one_mul] at h3
  rwa [Real.log_div h2.ne' h1.ne']

/-- **The order of the moduli.** -/
theorem order (hΦ : Zp Φ) (hu : Tfn u E) (hE : E ≤ 1 / 100) {I O : Set Sph} {c₀ c₁ : ℝ} (hcc : (c₀ - c₁) ^ 2 = 1)
    (hI : IsPreconnected I) (hIc : I ⊆ closure half) (hI0 : pt 0 ∈ I) (hIu : ∀ p ∈ I, ext u (Φ p) = c₀)
    (hO : IsPreconnected O) (hOc : O ⊆ closure half) (hO1 : pole ∈ O) (hOu : ∀ p ∈ O, ext u (Φ p) = c₁)
    {x y : ℂ} (hx : pt x ∈ I) (hy : pt y ∈ O) : ‖x‖ < ‖y‖ := by
  by_contra hn
  rw [not_lt] at hn
  have hne : c₀ ≠ c₁ := fun e => by rw [e] at hcc; norm_num at hcc
  have y0 : y ≠ 0 := fun e => hne ((hIu _ hI0).symm.trans (by rw [← e]; exact hOu _ hy))
  have xy : x ≠ y := fun e => hne ((hIu _ hx).symm.trans (by rw [e]; exact hOu _ hy))
  have hyi : 0 ≤ y.im := N6_3Fin.closure_half_coe (hOc hy)
  set m := ‖y‖ with hm
  have m0 : 0 < m := norm_pos_iff.2 y0
  have hπ := Real.pi_lt_d2
  have hE0 := hu.nonneg
  have hk : 2 * π * E ≤ 63 / 1000 := by nlinarith
  have hd : 9 / 10 * m ≤ ‖x - y‖ := by
    by_contra h
    rw [not_le] at h
    have d0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 xy)
    have h1 := ratio hΦ hu (c := y) hyi d0 (show ‖x - y‖ < m by linarith) hcc
      (fun r hr => by
        obtain ⟨w, w1, w2, w3⟩ := hit (c := y) hI hIc hx hr.1 (Or.inr ⟨0, hI0, by rw [zero_sub, norm_neg]; exact hr.2⟩)
        exact ⟨w, hIu _ w1, w2, w3⟩)
      (fun r hr => by
        obtain ⟨w, w1, w2, w3⟩ := hit (c := y) hO hOc hy (by rw [sub_self, norm_zero]; exact d0.trans hr.1) (Or.inl hO1)
        exact ⟨w, hOu _ w1, w2, w3⟩)
    have h2 : 10 / 9 ≤ m / ‖x - y‖ := by rw [le_div_iff₀ d0]; linarith
    have h3 : 1 - (10 / 9 : ℝ)⁻¹ ≤ Real.log (10 / 9) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h4 := Real.log_le_log (by norm_num) h2
    norm_num at h3
    linarith
  have hd2 : 8 / 10 * m ≤ ‖x - y / 2‖ := by
    have h1 : ‖x - y / 2‖ ^ 2 = (‖x‖ ^ 2 + ‖x - y‖ ^ 2) / 2 - m ^ 2 / 4 := by
      rw [hm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]; ring
    by_contra h
    rw [not_le] at h
    have h2 : ‖x - y / 2‖ ^ 2 < (8 / 10 * m) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    have h3 : (9 / 10 * m) ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
    have h4 : m ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ m0.le hn 2
    have h5 : 0 < m ^ 2 := by positivity
    nlinarith
  have hy2 : ‖y - y / 2‖ = m / 2 := by
    rw [show y - y / 2 = y / 2 by ring, norm_div, Complex.norm_ofNat]
  have hy3 : ‖(0 : ℂ) - y / 2‖ = m / 2 := by rw [zero_sub, norm_neg, norm_div, Complex.norm_ofNat]
  have h1 := ratio hΦ hu (c := y / 2) (by simp; linarith) (r₁ := m / 2) (r₂ := 8 / 10 * m) (by linarith) (by linarith) hcc
    (fun r hr => by
      obtain ⟨w, w1, w2, w3⟩ := hit (c := y / 2) hI hIc hI0 (hy3.trans_lt hr.1) (Or.inr ⟨x, hx, hr.2.trans_le hd2⟩)
      exact ⟨w, hIu _ w1, w2, w3⟩)
    (fun r hr => by
      obtain ⟨w, w1, w2, w3⟩ := hit (c := y / 2) hO hOc hy (hy2.trans_lt hr.1) (Or.inl hO1)
      exact ⟨w, hOu _ w1, w2, w3⟩)
  have h2 : 8 / 10 * m / (m / 2) = 8 / 5 := by field_simp; norm_num
  rw [h2] at h1
  have h3 : 1 - (8 / 5 : ℝ)⁻¹ ≤ Real.log (8 / 5) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  norm_num at h3
  linarith

/-- **The angle of a point.** A connected set joins the point to the other side of the real line, `u ∘ Φ` is `c₀` on it and `c₁` on the
real interval between `0` and the point. -/
theorem angle (hΦ : Zp Φ) (hu : Tfn u E) {K : Set Sph} {c₀ c₁ : ℝ} (hcc : (c₀ - c₁) ^ 2 = 1) (hK : IsPreconnected K)
    (hKc : K ⊆ closure half) (hKu : ∀ p ∈ K, ext u (Φ p) = c₀) (s : Side) {z : ℂ} (hz : pt z ∈ K) (hy : 0 < z.im)
    {x : ℝ} (hx : pt x ∈ K) (hxs : s.sign * x ≤ 0) (h1 : ∀ x' : ℝ, 0 < s.sign * x' → s.sign * x' < s.sign * z.re →
      ext u (Φ (realPt x')) = c₁) : s.sign * z.re ≤ Real.exp (2 * π * E) * z.im := by
  by_contra hn
  rw [not_le] at hn
  have hE0 := hu.nonneg
  have hπ := Real.pi_pos
  have he : 1 ≤ Real.exp (2 * π * E) := Real.one_le_exp (by positivity)
  have hs : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hlt : z.im < s.sign * z.re := lt_of_le_of_lt (by nlinarith) hn
  have hzc : ‖z - (z.re : ℂ)‖ = z.im := by
    have : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have hxc : s.sign * z.re ≤ ‖(x : ℂ) - (z.re : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h5 : |x - z.re| = |s.sign * (x - z.re)| := by
      rw [abs_mul]; cases s <;> simp [Side.sign]
    rw [h5, abs_of_nonpos] <;> linarith [mul_sub s.sign x z.re]
  have h2 := ratio hΦ hu (c := (z.re : ℂ)) (by simp) hy hlt hcc
    (fun r hr => by
      obtain ⟨w, w1, w2, w3⟩ := hit (c := (z.re : ℂ)) hK hKc hz (hzc.trans_lt hr.1) (Or.inr ⟨x, hx, hr.2.trans_le hxc⟩)
      exact ⟨w, hKu _ w1, w2, w3⟩)
    (fun r hr => by
      have r0 : 0 < r := hy.trans hr.1
      refine ⟨((z.re - s.sign * r : ℝ) : ℂ), h1 _ ?_ ?_, by simp, ?_⟩
      · have : s.sign * (z.re - s.sign * r) = s.sign * z.re - r := by linear_combination (-r) * hs
        rw [this]; linarith [hr.2]
      · have : s.sign * (z.re - s.sign * r) = s.sign * z.re - r := by linear_combination (-r) * hs
        rw [this]; linarith
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, show z.re - s.sign * r - z.re = -(s.sign * r) by ring,
          abs_neg, abs_mul, abs_of_pos r0]
        cases s <;> simp [Side.sign])
  have h3 := (Real.log_le_iff_le_exp (div_pos (hy.trans hlt) hy)).1 h2
  rw [div_le_iff₀ hy] at h3
  linarith

end IGBlueprint.Lib.N14_1FinTrcRom
