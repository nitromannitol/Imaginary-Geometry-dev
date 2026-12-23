import IGBlueprint.Lib.N20_2GapB

/-!
# Node 35.2: a localized Ito inequality

`Y = y + ∫ f(S) + e B` with `S` continuous and adapted and `f` bounded and continuous. For `h ≥ 0`
of class `C³` on `(0, ∞)` whose generator along the path has integral at most `J` while `S` stays
in `[η, y₀]` and `Y` in `[lo, hi]`, the event that `S` reaches `y₀` by time `T`, before `η` and
while `|B| < n`, has probability at most `(h y + J)/a`, where `a` bounds `h(Y)` below at that time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N35_2Fin

open InteractingSLE IGBlueprint.Lib.N20_2 IGBlueprint.Lib.LbHit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- The drift part of `Y`. -/
def dr (f : ℝ → ℝ) (S : ℝ≥0 → Ω → ℝ) (y : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  y + ∫ u in (0 : ℝ)..t, f (S u.toNNReal ω)

/-- The process `Y`. -/
def Yp (f : ℝ → ℝ) (S B : ℝ≥0 → Ω → ℝ) (y e : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  dr f S y t ω + e * B t ω

/-- The localizing level. -/
def phI (f : ℝ → ℝ) (S B : ℝ≥0 → Ω → ℝ) (y e n η y₀ lo hi : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (|B t ω| - n) (max (max (η - S t ω) (S t ω - y₀))
    (max (lo - Yp f S B y e t ω) (Yp f S B y e t ω - hi)))

/-- The localizing time. -/
def sgI (f : ℝ → ℝ) (S B : ℝ≥0 → Ω → ℝ) (y e n η y₀ lo hi : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  hittingBtwn (phI f S B y e n η y₀ lo hi) (Ici 0) 0 T ω

/-- The generator along the path. -/
def gnI (f h1 h2 : ℝ → ℝ) (S B : ℝ≥0 → Ω → ℝ) (y e : ℝ) (u : ℝ) (ω : Ω) : ℝ :=
  h1 (Yp f S B y e u.toNNReal ω) * f (S u.toNNReal ω) +
    e ^ 2 / 2 * h2 (Yp f S B y e u.toNNReal ω)

section

variable {f : ℝ → ℝ} {S B : ℝ≥0 → Ω → ℝ} {y e n η y₀ lo hi : ℝ}

omit mΩ in
theorem continuous_dr (hf : Continuous f) (hSc : ∀ ω, Continuous (S · ω)) (ω : Ω) :
    Continuous (dr f S y · ω) :=
  continuous_const.add (continuous_prim fun _ _ =>
    (hf.comp ((hSc ω).comp continuous_real_toNNReal)).intervalIntegrable _ _)

theorem measurable_dr (hf : Continuous f) (hSm : ∀ t, Measurable[𝓕 t] (S t))
    (hSc : ∀ ω, Continuous (S · ω)) (t : ℝ≥0) : Measurable[𝓕 t] (dr f S y t) := by
  have hp : IsStronglyProgressive 𝓕 S :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hSm t).stronglyMeasurable) hSc
  have hq : IsStronglyProgressive 𝓕 fun t ω => f (S t ω) := fun i =>
    (hf.measurable.comp (hp i).measurable).stronglyMeasurable
  exact measurable_const.add
    (InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive hq t)

omit mΩ in
theorem continuous_Yp (hf : Continuous f) (hSc : ∀ ω, Continuous (S · ω))
    (hBc : ∀ ω, Continuous (B · ω)) (ω : Ω) : Continuous (Yp f S B y e · ω) :=
  (continuous_dr hf hSc ω).add (continuous_const.mul (hBc ω))

theorem continuous_phI (hf : Continuous f) (hSc : ∀ ω, Continuous (S · ω))
    (hBc : ∀ ω, Continuous (B · ω)) (ω : Ω) :
    Continuous (phI f S B y e n η y₀ lo hi · ω) := by
  have hY := continuous_Yp (y := y) (e := e) hf hSc hBc ω
  exact ((hBc ω).abs.sub continuous_const).max (((continuous_const.sub (hSc ω)).max
    ((hSc ω).sub continuous_const)).max ((continuous_const.sub hY).max (hY.sub continuous_const)))

theorem measurable_phI (hf : Continuous f) (hSm : ∀ t, Measurable[𝓕 t] (S t))
    (hSc : ∀ ω, Continuous (S · ω)) (hBm : ∀ t, Measurable[𝓕 t] (B t)) (t : ℝ≥0) :
    Measurable[𝓕 t] (phI f S B y e n η y₀ lo hi t) := by
  have hY : Measurable[𝓕 t] (Yp f S B y e t) :=
    (measurable_dr hf hSm hSc t).add (measurable_const.mul (hBm t))
  exact ((continuous_abs.measurable.comp (hBm t)).sub measurable_const).max
    (((measurable_const.sub (hSm t)).max ((hSm t).sub measurable_const)).max
      ((measurable_const.sub hY).max (hY.sub measurable_const)))

omit mΩ in
theorem sgI_le (T : ℝ≥0) (ω : Ω) : sgI f S B y e n η y₀ lo hi T ω ≤ T := hittingBtwn_le _

/-- Before the localizing time everything is in range. -/
theorem range_of_le (hf : Continuous f) (hSc : ∀ ω, Continuous (S · ω))
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {s : ℝ} (hS0 : ∀ ω, S 0 ω = s)
    (hs : s ∈ Icc η y₀) (hy : y ∈ Icc lo hi) (hn : 0 ≤ n) {T t : ℝ≥0} {ω : Ω}
    (ht : t ≤ sgI f S B y e n η y₀ lo hi T ω) :
    |B t ω| ≤ n ∧ S t ω ∈ Icc η y₀ ∧ Yp f S B y e t ω ∈ Icc lo hi := by
  have h0 : phI f S B y e n η y₀ lo hi 0 ω ≤ 0 := by
    simp only [phI, Yp, dr, hB0, hS0, NNReal.coe_zero, intervalIntegral.integral_same, abs_zero,
      mul_zero, add_zero, max_le_iff]
    exact ⟨by linarith, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hy.1],
      by linarith [hy.2]⟩
  have h1 := ChartIto.le_zero_of_le_hitting (continuous_phI hf hSc hBc ω) h0 ht
  simp only [phI, max_le_iff] at h1
  exact ⟨by linarith [h1.1], ⟨by linarith [h1.2.1.1], by linarith [h1.2.1.2]⟩,
    by linarith [h1.2.2.1], by linarith [h1.2.2.2]⟩

/-- The compact set of the localization. -/
def KI (e n lo hi : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | |p.1.1| ≤ |lo| + |hi| + |e| * n ∧ p.1.2 = 0 ∧ |p.2| ≤ n ∧ p.1.1 + e * p.2 ∈ Icc lo hi}

theorem isCompact_KI (e n lo hi : ℝ) : IsCompact (KI e n lo hi) := by
  have hcl : IsClosed (KI e n lo hi) := by
    have c1 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.1.1| ≤ |lo| + |hi| + |e| * n} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.2 = 0} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have c3 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.2| ≤ n} := isClosed_le (by fun_prop) (by fun_prop)
    have c4 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Icc lo hi} :=
      isClosed_Icc.preimage (by fun_prop)
    exact c1.inter (c2.inter (c3.inter c4))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_closedBall (x := (0 : (ℝ × ℝ) × ℝ))
    (r := |lo| + |hi| + |e| * n + n)).subset fun p hp => ?_
  obtain ⟨h1, h2, h3, -⟩ := hp
  have a1 := abs_nonneg p.1.1
  have a3 := abs_nonneg p.2
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, ?_⟩ <;> rw [Real.norm_eq_abs]
  · linarith
  · rw [h2, abs_zero]; linarith
  · linarith

/-- **The localized martingale.** -/
theorem martingale_ito [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P) (hf : Continuous f) {Cf : ℝ}
    (hCf : ∀ x, |f x| ≤ Cf) (hSm : ∀ t, Measurable[𝓕 t] (S t)) (hSc : ∀ ω, Continuous (S · ω))
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {s : ℝ} (hS0 : ∀ ω, S 0 ω = s)
    (hs : s ∈ Icc η y₀) (hy : y ∈ Icc lo hi) (hlo : 0 < lo) (hn : 0 ≤ n) {h h1 h2 : ℝ → ℝ}
    (hC : ContDiffOn ℝ 3 h (Ioi 0)) (hd1 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt h (h1 y) y)
    (hd2 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt h1 (h2 y) y) (T : ℝ≥0) :
    Integrable (fun ω => h (Yp f S B y e (sgI f S B y e n η y₀ lo hi T ω) ω) -
      ∫ u in (0 : ℝ)..(sgI f S B y e n η y₀ lo hi T ω), gnI f h1 h2 S B y e u ω) P ∧
    ∫ ω, (h (Yp f S B y e (sgI f S B y e n η y₀ lo hi T ω) ω) -
      ∫ u in (0 : ℝ)..(sgI f S B y e n η y₀ lo hi T ω), gnI f h1 h2 S B y e u ω) ∂P =
      h y := by
  set σ := sgI f S B y e n η y₀ lo hi T with hσdef
  have hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0) :=
    QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed
      (measurable_phI hf hSm hSc hB.2.1) (continuous_phI hf hSc hBc) (isClosed_Ici (a := (0 : ℝ))) T
  let Λ : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => (dr f S y t ω, 0)
  let lam : ℝ → Ω → ℝ × ℝ := fun u ω => (f (S u.toNNReal ω), 0)
  have hii : ∀ ω (a b : ℝ), IntervalIntegrable (fun u : ℝ => f (S u.toNNReal ω)) volume a b :=
    fun ω a b => (hf.comp ((hSc ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf 0)
  have hlam : ∀ ω (T' : ℝ), IntervalIntegrable (lam · ω) volume 0 T' := fun ω T' =>
    ⟨(hii ω 0 T').1.prodMk (intervalIntegrable_const (c := (0 : ℝ))).1,
      (hii ω 0 T').2.prodMk (intervalIntegrable_const (c := (0 : ℝ))).2⟩
  have hU : IsOpen {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Ioi (0 : ℝ)} :=
    isOpen_Ioi.preimage (by fun_prop)
  have hKU : KI e n lo hi ⊆ {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Ioi (0 : ℝ)} := fun p hp =>
    hlo.trans_le hp.2.2.2.1
  have hrg : ∀ ω (t : ℝ≥0), t ≤ σ ω → |B t ω| ≤ n ∧ S t ω ∈ Icc η y₀ ∧
      Yp f S B y e t ω ∈ Icc lo hi := fun ω t ht => range_of_le hf hSc hBc hB0 hS0 hs hy hn ht
  have hM := Ito.martingale_itoLocalized (E := ℝ × ℝ) hB hBc hU (contDiffOn_ΦA (ν := 0) (e := e) hC)
    (isCompact_KI e n lo hi) hKU hσ (Λ := Λ) (lam := lam) (Kb := Cf * T)
    (fun t => ChartIto.measurable_stopped (fun t => (measurable_dr hf hSm hSc t).prodMk
      measurable_const) (fun ω => (continuous_dr hf hSc ω).prodMk continuous_const) hσ t)
    (fun ω => hlam ω _) (fun ω t _ => ?_) (fun ω => ?_) (fun ω t ht => ?_)
  rotate_left
  · have : ∫ u in (0 : ℝ)..t, lam u ω = (∫ u in (0 : ℝ)..t, f (S u.toNNReal ω), 0) := by
      simp only [lam, intervalIntegral.integral_of_le t.coe_nonneg]
      rw [integral_pair (hii ω 0 t).1 (intervalIntegrable_const (c := (0 : ℝ))).1]
      simp
    rw [this]
    simp [Λ, dr]
  · have h1 := intervalIntegral.integral_mono_on (σ ω).coe_nonneg (hlam ω (σ ω)).norm
      (intervalIntegrable_const (c := Cf)) fun u _ => by
        show ‖(f (S u.toNNReal ω), (0 : ℝ))‖ ≤ Cf
        rw [Prod.norm_def]
        exact max_le (hCf _) (by simpa using hCf0)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (sgI_le T ω)) hCf0
  · obtain ⟨g1, -, g3⟩ := hrg ω t ht
    refine ⟨?_, rfl, g1, g3⟩
    have e1 : dr f S y t ω = Yp f S B y e t ω - e * B t ω := by unfold Yp; ring
    show |dr f S y t ω| ≤ _
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact abs_le.2 ⟨by linarith [neg_abs_le lo, abs_nonneg hi, g3.1],
        by linarith [le_abs_self hi, abs_nonneg lo, g3.2]⟩
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left g1 (abs_nonneg e)
  have hmin : ∀ ω, min T (σ ω) = σ ω := fun ω => min_eq_right (sgI_le T ω)
  have hval : ∀ ω, ΦA 0 e h (Λ (min T (σ ω)) ω, B (min T (σ ω)) ω) -
      ∫ u in (0 : ℝ)..(min T (σ ω) : ℝ≥0), Ito.itoGen (ΦA 0 e h) (Λ u.toNNReal ω, B u.toNNReal ω)
        (lam u ω) = h (Yp f S B y e (σ ω) ω) - ∫ u in (0 : ℝ)..(σ ω), gnI f h1 h2 S B y e u ω := by
    intro ω
    rw [hmin]
    congr 1
    · simp [ΦA, Λ, Yp]
    · refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (σ ω).coe_nonneg] at hu
      have g := (hrg ω u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)).2.2
      have hp : dr f S y u.toNNReal ω + e * B u.toNNReal ω ∈ Ioi (0 : ℝ) := hlo.trans_le g.1
      show Ito.itoGen (ΦA 0 e h) ((dr f S y u.toNNReal ω, 0), B u.toNNReal ω)
        (f (S u.toNNReal ω), 0) = _
      rw [itoGen_ΦA isOpen_Ioi hC hd1 hd2 hp]
      simp [gnI, Yp]
  have h0 : ∀ ω, ΦA 0 e h (Λ (min 0 (σ ω)) ω, B (min 0 (σ ω)) ω) -
      ∫ u in (0 : ℝ)..(min 0 (σ ω) : ℝ≥0), Ito.itoGen (ΦA 0 e h) (Λ u.toNNReal ω, B u.toNNReal ω)
        (lam u ω) = h y := by
    intro ω
    rw [min_eq_left (zero_le : 0 ≤ σ ω)]
    simp [ΦA, Λ, dr, hB0]
  have hint := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [setIntegral_univ] at hint
  have hi := hM.integrable T
  simp only [hval] at hint hi
  simp only [h0] at hint
  refine ⟨hi, hint.symm.trans ?_⟩
  rw [integral_const, probReal_univ, one_smul]

/-- **The localized supermartingale bound.** -/
theorem measure_reach_le [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P)
    (hf : Continuous f) {Cf : ℝ} (hCf : ∀ x, |f x| ≤ Cf) (hSm : ∀ t, Measurable[𝓕 t] (S t))
    (hSc : ∀ ω, Continuous (S · ω)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    {s : ℝ} (hS0 : ∀ ω, S 0 ω = s) (hs : s ∈ Icc η y₀) (hy : y ∈ Icc lo hi) (hlo : 0 < lo)
    (hn : 0 ≤ n) {h h1 h2 : ℝ → ℝ} (hC : ContDiffOn ℝ 3 h (Ioi 0))
    (hd1 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt h (h1 y) y)
    (hd2 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt h1 (h2 y) y) (hh0 : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ h y)
    (T : ℝ≥0) {J a : ℝ} (ha : 0 < a) {G E : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G)
    (hJ : ∀ ω ∈ G, ∀ t ≤ T, (∀ u ≤ t, S u ω ∈ Icc η y₀ ∧ Yp f S B y e u ω ∈ Icc lo hi) →
      ∫ u in (0 : ℝ)..t, gnI f h1 h2 S B y e u ω ≤ J)
    (hE : ∀ ω ∈ G, ω ∈ E → ∃ t ≤ T, y₀ ≤ S t ω ∧
      ∀ u ≤ t, |B u ω| < n ∧ η < S u ω ∧ lo < Yp f S B y e u ω ∧ Yp f S B y e u ω < hi)
    (hval : ∀ ω ∈ G, ∀ t, S t ω = y₀ →
      (∀ u ≤ t, S u ω ∈ Icc η y₀ ∧ Yp f S B y e u ω ∈ Icc lo hi) → a ≤ h (Yp f S B y e t ω)) :
    P E ≤ ENNReal.ofReal ((h y + J) / a) := by
  obtain ⟨hi1, hi2⟩ := martingale_ito (e := e) hB hf hCf hSm hSc hBc hB0 hS0 hs hy hlo hn hC hd1 hd2 T
  set σ := sgI f S B y e n η y₀ lo hi T with hσ
  have hrg : ∀ ω (t : ℝ≥0), t ≤ σ ω → |B t ω| ≤ n ∧ S t ω ∈ Icc η y₀ ∧
      Yp f S B y e t ω ∈ Icc lo hi := fun ω t ht => range_of_le hf hSc hBc hB0 hS0 hs hy hn ht
  set g : Ω → ℝ := fun ω => (h (Yp f S B y e (σ ω) ω) -
    ∫ u in (0 : ℝ)..(σ ω), gnI f h1 h2 S B y e u ω) + J with hg
  have hlow : ∀ ω ∈ G, h (Yp f S B y e (σ ω) ω) ≤ g ω := fun ω hω => by
    have := hJ ω hω (σ ω) (sgI_le T ω) fun u hu => (hrg ω u hu).2
    simp only [hg]; linarith
  have hg0 : ∀ᵐ ω ∂P, 0 ≤ g ω := by
    filter_upwards [hG] with ω hω
    exact (hh0 _ (hlo.trans_le (hrg ω _ le_rfl).2.2.1)).trans (hlow ω hω)
  have hgi : Integrable g P := hi1.add (integrable_const _)
  have hmk := mul_meas_ge_le_integral_of_nonneg hg0 hgi a
  have hgint : ∫ ω, g ω ∂P = h y + J := by
    simp only [hg]
    rw [integral_add hi1 (integrable_const _), hi2, integral_const, probReal_univ, one_smul]
  rw [hgint] at hmk
  have hsub : E ≤ᵐ[P] {ω | a ≤ g ω} := by
    filter_upwards [hG] with ω hω hωE
    obtain ⟨t, htT, hSt, hu⟩ := hE ω hω hωE
    have hφt : 0 ≤ phI f S B y e n η y₀ lo hi t ω := by
      simp only [phI, le_max_iff]; right; left; right; linarith
    have hc := continuous_phI (y := y) (e := e) (n := n) (η := η) (y₀ := y₀) (lo := lo) (hi := hi)
      hf hSc hBc ω
    have hφσ : 0 ≤ phI f S B y e n η y₀ lo hi (σ ω) ω := nonneg_at_hitting hc htT hφt
    have hσt : σ ω ≤ t := hittingBtwn_le_of_mem zero_le htT hφt
    obtain ⟨k1, k2, k3, k4⟩ := hu _ hσt
    have r := hrg ω _ le_rfl
    refine (hval ω hω _ ?_ fun u hu => (hrg ω u hu).2).trans (hlow ω hω)
    simp only [phI, le_max_iff] at hφσ
    rcases hφσ with h1 | (h1 | h1) | h1 | h1
    · linarith
    · linarith
    · exact le_antisymm r.2.1.2 (by linarith)
    · linarith
    · linarith
  have hreal : P.real E ≤ (h y + J) / a := by
    have h1 : P.real E ≤ P.real {ω | a ≤ g ω} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
    rw [le_div_iff₀ ha]
    nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
  exact ENNReal.ofReal_le_ofReal hreal

end

end IGBlueprint.Lib.N35_2Fin
