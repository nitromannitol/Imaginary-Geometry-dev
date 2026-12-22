import IGBlueprint.Lib.N10_3FinLow

/-!
# Node 10.3: the means are continuous up to the axes

`cont_V`: the mean of a bounded uniformly continuous function over the chords with marks at `-y.1` and `y.2`
is a continuous function of `y` on the closed quadrant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k l r : ℝ} {y : ℝ × ℝ} {z : ℕ → ℝ × ℝ} {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞}

/-- The closed quadrant. -/
def Qd : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

theorem quad_sub : Quad ⊆ Qd := fun _ h => ⟨h.1.le, h.2.le⟩

theorem low_inner (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) (hy : y ∈ Qd)
    (hy0 : 0 < y.2) (hz : ∀ n, z n ∈ Quad) (hzt : Tendsto z atTop (𝓝 y)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, V k l r Φ y ≤ V k l r Φ (z n) + ε := by
  rcases hy.1.lt_or_eq with h | h
  · filter_upwards [hzt.eventually (move_unif hk hl hr T (p := y) ⟨h, hy0⟩ hε)] with n hn
    have := hn 1 one_pos
    simpa only [one_mul] using this
  · obtain ⟨a, b⟩ := y
    simp only at h hy0
    subst h
    exact low_of_est hk hl hr T le_rfl hy0.le (fun n => quad_sub (hz n)) (est_axis hk hl hr hy0 hz hzt) hε

theorem swap_quad {p : ℝ × ℝ} (h : p ∈ Quad) : (p.2, p.1) ∈ Quad := ⟨h.2, h.1⟩

theorem low_side (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) (hy : y ∈ Qd)
    (hy0 : 0 < y.1) (hz : ∀ n, z n ∈ Quad) (hzt : Tendsto z atTop (𝓝 y)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, V k l r Φ y ≤ V k l r Φ (z n) + ε := by
  have h1 := low_inner hk hr hl T.mir (y := (y.2, y.1)) ⟨hy.2, hy.1⟩ hy0 (fun n => swap_quad (hz n))
    (((continuous_snd.prodMk continuous_fst).tendsto y).comp hzt) hε
  filter_upwards [h1] with n hn
  rw [← mirrored hk hy.2 hy.1 T.meas, ← mirrored hk (hz n).2.le (hz n).1.le T.meas] at hn
  exact hn

theorem corner_dir (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) (hy : y ∈ Qd)
    (hy0 : 0 < y.2) (hz : ∀ n, z n ∈ Quad) (hzt : Tendsto z atTop (𝓝 y)) {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n)
    (hρ : Tendsto ρ atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, V k l r Φ (0, 0) ≤ V k l r Φ (ρ n * (z n).1, ρ n * (z n).2) + ε := by
  rcases hy.1.lt_or_eq with h | h
  · have h2 := ENNReal.half_pos hε.ne'
    filter_upwards [hzt.eventually (move_unif hk hl hr T (p := y) ⟨h, hy0⟩ h2),
      low_of_est hk hl hr T (y := (0, 0)) le_rfl le_rfl
        (fun n => ⟨(mul_pos (hρ0 n) h).le, (mul_pos (hρ0 n) hy0).le⟩)
        (est_ray hk hl hr h hy0 hρ0 hρ) h2] with n h3 h4
    refine h4.trans ((add_le_add (h3 _ (hρ0 n)) le_rfl).trans ?_)
    rw [add_assoc, ENNReal.add_halves]
  · obtain ⟨a, b⟩ := y
    simp only at h hy0
    subst h
    exact low_scaled hk hl hr T le_rfl hy0.le (fun n => quad_sub (hz n)) (est_axis hk hl hr hy0 hz hzt)
      hρ0 hρ hε

theorem corner_dir' (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) (hy : y ∈ Qd)
    (hy0 : 0 < y.1 ∨ 0 < y.2) (hz : ∀ n, z n ∈ Quad) (hzt : Tendsto z atTop (𝓝 y)) {ρ : ℕ → ℝ}
    (hρ0 : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, V k l r Φ (0, 0) ≤ V k l r Φ (ρ n * (z n).1, ρ n * (z n).2) + ε := by
  rcases hy0 with hy0 | hy0
  · have h1 := corner_dir hk hr hl T.mir (y := (y.2, y.1)) ⟨hy.2, hy.1⟩ hy0 (fun n => swap_quad (hz n))
      (((continuous_snd.prodMk continuous_fst).tendsto y).comp hzt) hρ0 hρ hε
    filter_upwards [h1] with n hn
    rw [← mirrored (y := (0, 0)) hk le_rfl le_rfl T.meas,
      ← mirrored (y := (ρ n * (z n).2, ρ n * (z n).1)) hk (mul_pos (hρ0 n) (hz n).2).le
        (mul_pos (hρ0 n) (hz n).1).le T.meas] at hn
    exact hn
  · exact corner_dir hk hl hr T hy hy0 hz hzt hρ0 hρ hε

theorem low_corner (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M)
    (hz : ∀ n, z n ∈ Quad) (hzt : Tendsto z atTop (𝓝 (0, 0))) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, V k l r Φ (0, 0) ≤ V k l r Φ (z n) + ε := by
  by_contra hn
  obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
  set ρ : ℕ → ℝ := fun n => max (z (ns n)).1 (z (ns n)).2 with hρ
  have hρ0 : ∀ n, 0 < ρ n := fun n => lt_max_of_lt_left (hz _).1
  have hzt' := hzt.comp hns.tendsto_atTop
  have hρt : Tendsto ρ atTop (𝓝 0) := by
    have : Tendsto ρ atTop (𝓝 (max (0 : ℝ) 0)) :=
      ((continuous_fst.max continuous_snd).tendsto ((0 : ℝ), (0 : ℝ))).comp hzt'
    rwa [max_self] at this
  set θ : ℕ → ℝ × ℝ := fun n => ((ρ n)⁻¹ * (z (ns n)).1, (ρ n)⁻¹ * (z (ns n)).2) with hθ
  have hθQ : ∀ n, θ n ∈ Quad := fun n =>
    ⟨mul_pos (inv_pos.2 (hρ0 n)) (hz _).1, mul_pos (inv_pos.2 (hρ0 n)) (hz _).2⟩
  have hθm : ∀ n, max (θ n).1 (θ n).2 = 1 := fun n => by
    rw [hθ]
    simp only
    rw [← mul_max_of_nonneg _ _ (inv_pos.2 (hρ0 n)).le]
    exact inv_mul_cancel₀ (hρ0 n).ne'
  have hK : IsCompact (Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) := isCompact_Icc
  obtain ⟨y, hyK, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := θ) fun n =>
    ⟨Prod.mk_le_mk.2 ⟨(hθQ n).1.le, (hθQ n).2.le⟩, Prod.mk_le_mk.2
      ⟨(le_max_left _ _).trans (hθm n).le, (le_max_right _ _).trans (hθm n).le⟩⟩
  have hy : y ∈ Qd := ⟨hyK.1.1, hyK.1.2⟩
  have hym : max y.1 y.2 = 1 := by
    have h1 := ((continuous_fst.max continuous_snd).tendsto y).comp hlim
    refine tendsto_nhds_unique h1 ?_
    refine tendsto_const_nhds.congr fun n => ?_
    exact (hθm _).symm
  have hy0 : 0 < y.1 ∨ 0 < y.2 := lt_max_iff.1 (by rw [hym]; exact one_pos)
  obtain ⟨n, hn⟩ := (corner_dir' hk hl hr T hy hy0 (z := θ ∘ φ) (fun n => hθQ _) hlim
    (ρ := ρ ∘ φ) (fun n => hρ0 _) (hρt.comp hφ.tendsto_atTop) hε).exists
  refine hbad (φ n) ?_
  have e : ∀ m, (ρ m * (θ m).1, ρ m * (θ m).2) = z (ns m) := fun m => by
    have := (hρ0 m).ne'
    refine Prod.ext ?_ ?_
    · show ρ m * ((ρ m)⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
    · show ρ m * ((ρ m)⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have e' := e (φ n)
  simp only [Function.comp_apply] at hn
  rwa [e'] at hn

theorem low_all (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) (hy : y ∈ Qd)
    (hz : ∀ n, z n ∈ Quad) (hzt : Tendsto z atTop (𝓝 y)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, V k l r Φ y ≤ V k l r Φ (z n) + ε := by
  rcases hy.2.lt_or_eq with h | h
  · exact low_inner hk hl hr T hy h hz hzt hε
  rcases hy.1.lt_or_eq with h' | h'
  · exact low_side hk hl hr T hy h' hz hzt hε
  · have e : y = (0, 0) := Prod.ext h'.symm h.symm
    subst e
    exact low_corner hk hl hr T hz hzt hε

/-- The complementary test. -/
theorem Test.compl (T : Test Φ M) : Test (fun c => M - Φ c) M where
  cont := (ENNReal.continuous_sub_left T.fin).comp T.cont
  uc := fun ε hε => by
    obtain ⟨δ, h1, h2⟩ := T.uc ε hε
    refine ⟨δ, h1, fun a b hab => ?_⟩
    have h3 := h2 b a (by rw [dist_comm]; exact hab)
    refine tsub_le_iff_right.2 ?_
    rw [add_assoc, add_comm ε, ]
    calc M ≤ M - Φ b + Φ b := le_tsub_add
      _ ≤ _ := add_le_add le_rfl h3
  bdd := fun c => tsub_le_self
  fin := T.fin

theorem V_compl (hk : ordinary k) (T : Test Φ M) (hy : y ∈ Qd) :
    V k l r (fun c => M - Φ c) y = M - V k l r Φ y := by
  have := prob_U (l := l) (r := r) hk hy.1 hy.2
  unfold V
  rw [lintegral_sub T.meas (ne_top_of_le_ne_top T.fin (V_le (l := l) (r := r) hk hy.1 hy.2 T.bdd))
    (ae_of_all _ T.bdd), lintegral_const, measure_univ, mul_one]

theorem lim_quad (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) (hy : y ∈ Qd) :
    Tendsto (V k l r Φ) (𝓝[Quad] y) (𝓝 (V k l r Φ y)) := by
  refine tendsto_of_seq_tendsto fun z hz => ?_
  obtain ⟨hz1, hz2⟩ := tendsto_nhdsWithin_iff.1 hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 hz2
  rw [← tendsto_add_atTop_iff_nat N]
  set w : ℕ → ℝ × ℝ := fun n => z (n + N) with hw
  have hwQ : ∀ n, w n ∈ Quad := fun n => hN _ (Nat.le_add_left _ _)
  have hwt : Tendsto w atTop (𝓝 y) := (tendsto_add_atTop_iff_nat N).2 hz1
  have hle : ∀ p ∈ Qd, V k l r Φ p ≤ M := fun p hp => V_le hk hp.1 hp.2 T.bdd
  refine (ENNReal.tendsto_nhds (ne_top_of_le_ne_top T.fin (hle y hy))).2 fun ε hε => ?_
  filter_upwards [low_all hk hl hr T hy hwQ hwt hε, low_all hk hl hr T.compl hy hwQ hwt hε] with n h1 h2
  refine ⟨tsub_le_iff_right.2 h1, ?_⟩
  rw [V_compl hk T hy, V_compl hk T (quad_sub (hwQ n))] at h2
  have h3 : V k l r Φ (w n) ≤ M := hle _ (quad_sub (hwQ n))
  have h4 : M ≤ M - V k l r Φ (w n) + ε + V k l r Φ y := tsub_le_iff_right.1 h2
  have h5 : M - V k l r Φ (w n) + V k l r Φ (w n) ≤ M - V k l r Φ (w n) + (V k l r Φ y + ε) := by
    rw [tsub_add_cancel_of_le h3, add_comm (V k l r Φ y), ← add_assoc]
    exact h4
  exact (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top T.fin tsub_le_self)).1 h5

theorem quad_dense : Qd ⊆ closure Quad := fun p hp => by
  refine mem_closure_of_tendsto (x := p) (f := fun n : ℕ => (p.1 + 1 / ((n : ℝ) + 1), p.2 + 1 / ((n : ℝ) + 1)))
    (b := atTop) ?_ (.of_forall fun n => ⟨?_, ?_⟩)
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using (h.const_add p.1).prodMk_nhds (h.const_add p.2)
  · exact add_pos_of_nonneg_of_pos hp.1 (by positivity)
  · exact add_pos_of_nonneg_of_pos hp.2 (by positivity)

/-- **Continuity up to the axes.** -/
theorem cont_V (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) :
    ContinuousOn (V k l r Φ) Qd := by
  have h1 : ContinuousOn (extendFrom Quad (V k l r Φ)) Qd :=
    continuousOn_extendFrom quad_dense fun y hy => ⟨_, lim_quad hk hl hr T hy⟩
  exact h1.congr fun y hy => (extendFrom_eq (quad_dense hy) (lim_quad hk hl hr T hy)).symm

end IGBlueprint.Lib.N10_3Fin
