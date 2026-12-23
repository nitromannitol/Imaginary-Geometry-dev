import IGBlueprint.Lib.N59_1FinFld
import IGBlueprint.Lib.N59_1FinRay
import IGBlueprint.Lib.N4_2Core

/-!
# Node 59.1: turning between two real points

`read_iff`: a height near a real point as a `LocalRead`. `turn_back`: along a thin strip over an interval, a map which reverses the
order of the ends turns by a full turn. `Tip.back_surj`: the chart of what remains after a cut from `0` to `Y` reaches every real
point on the other side of `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH LocalRead isOpen_uh points_half)
open QuantumZipper (Hbar)

/-- A height near `x`. -/
theorem read_local {f : ℂ → ℂ} {θ : ℂ → ℝ} (hp : Plate f θ) {k : ℝ} {g : HField} {x v : ℝ} (h : ReadAt k g f θ x v) :
    ∃ ε > 0, LocalRead f θ x ε (chi k) g fun _ => v := by
  obtain ⟨J, hJ, hx, hb⟩ := h
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 hJ x hx
  have hUp := points_half x ε
  have hUH : points (win (ball (x : ℂ) ε ∩ H)) ⊆ H := by rw [hUp]; exact inter_subset_right
  refine ⟨ε, hε, hp.inj.mono hUH, hp.up.mono_left hUH, ⟨hp.lift.1.mono hUH, fun z hz => hp.lift.2 z (hUH hz)⟩, fun s => ?_⟩
  have h1 : ∀ y : ℝ, s.sign * (y - x) ∈ Ioo 0 ε → y ∈ Ioo (x - ε) (x + ε) := fun y hy => by
    cases s <;> simp only [Side.sign] at hy <;> constructor <;> linarith [hy.1, hy.2]
  have h2 := N62_8Fin.bv_restrict (N62_8Fin.win_le x ε) (I := {y | s.sign * (y - x) ∈ Ioo 0 ε}) hUp hb
    (fun y hy => hs (by rw [Real.ball_eq_Ioo]; exact h1 y hy)) h1
  have h3 : restrictField (win (ball (x : ℂ) ε ∩ H)) (coordField hWin f θ (chi k) g) =
      coordField (win (ball (x : ℂ) ε ∩ H)) f θ (chi k) g :=
    N21_2.restrictField_pullAdd (U := hWin) (N62_8Fin.win_le x ε) hp.hol hp.inj hp.up (continuousOn_const.mul hp.lift.1) g
  rw [← h3]; exact h2

/-- A continuous function on a path to two real points, with its limits at the ends. -/
theorem path_limits {b : ℂ → ℝ} {W : Set ℂ} (hW : IsOpen W) (hWH : W ⊆ H) (hb : ContinuousOn b W) {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hγW : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ W) {β₀ β₁ : ℝ} (h0 : Tendsto b (𝓝[H] (γ 0)) (𝓝 β₀)) (h1 : Tendsto b (𝓝[H] (γ 1)) (𝓝 β₁)) :
    ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧ a 0 = β₀ ∧ a 1 = β₁ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, a t = b (γ t) := by
  let a : ℝ → ℝ := fun t => if t ≤ 0 then β₀ else if 1 ≤ t then β₁ else b (γ t)
  have a0 : a 0 = β₀ := by simp [a]
  have a1 : a 1 = β₁ := by simp [a]
  have am : ∀ t ∈ Ioo (0 : ℝ) 1, a t = b (γ t) := fun t ht => by
    simp only [a, ite_eq_right (not_le.2 ht.1), ite_eq_right (not_le.2 ht.2)]
  refine ⟨a, fun t ht => ?_, a0, a1, am⟩
  have key : ∀ (t₀ β : ℝ), a t₀ = β → Tendsto b (𝓝[H] (γ t₀)) (𝓝 β) → Tendsto a (𝓝[Ioo (0 : ℝ) 1] t₀) (𝓝 (a t₀)) := fun t₀ β h2 h3 => by
    have h4 : Tendsto γ (𝓝[Ioo (0 : ℝ) 1] t₀) (𝓝[H] (γ t₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => hWH (hγW t ht)⟩
    rw [h2]
    exact (h3.comp h4).congr' (eventually_nhdsWithin_of_forall fun t ht => (am t ht).symm)
  rcases ht.1.eq_or_lt with h | h
  · subst h
    have h3 : ContinuousWithinAt a (insert 0 (Ioo (0 : ℝ) 1)) 0 := continuousWithinAt_insert_self.2 (key 0 β₀ a0 h0)
    refine h3.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with s hs hs1
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, hs1⟩
  rcases ht.2.eq_or_lt with h' | h'
  · subst h'
    have h3 : ContinuousWithinAt a (insert 1 (Ioo (0 : ℝ) 1)) 1 := continuousWithinAt_insert_self.2 (key 1 β₁ a1 h1)
    refine h3.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with s hs hs1
    rcases hs.2.eq_or_lt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hs1, h⟩
  · have h3 : ContinuousAt (fun s => b (γ s)) t :=
      ContinuousAt.comp (f := γ) (g := b) (hb.continuousAt (hW.mem_nhds (hγW t ⟨h, h'⟩))) hγ.continuousAt
    refine (h3.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h h'] with s hs using (am s hs).symm

/-- The thin strip over an interval. -/
def strip (p q η : ℝ) : Set ℂ := {z | z.re ∈ Ioo (p - η) (q + η) ∧ |z.im| < η}

theorem strip_open (p q η : ℝ) : IsOpen (strip p q η) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

variable {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} {U : Set ℂ}

/-- The coordinate change is increasing on the real line. -/
theorem trans_mono (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {x δ : ℝ} (h : ball (x : ℂ) δ ⊆ U) :
    StrictMonoOn (fun t : ℝ => (trans fA fB t).re) (Ioo (x - δ) (x + δ)) := by
  have hm : ∀ t ∈ Ioo (x - δ) (x + δ), (t : ℂ) ∈ U := fun t ht => h (by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  have hd : ∀ t ∈ Ioo (x - δ) (x + δ), HasDerivAt (fun t : ℝ => (trans fA fB t).re) (deriv (trans fA fB) t).re t := fun t ht =>
    (((trans_diff hA hB hU).differentiableAt (hU.isOpen.mem_nhds (hm t ht))).hasDerivAt).real_of_complex
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioo] at ht
  rw [(hd t ht).deriv]
  exact (Complex.lt_def.1 (trans_deriv hA hB hU (hm t ht))).1

/-- **A full turn.** -/
theorem turn_back (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {p q η : ℝ} (hpq : p < q) (hη : 0 < η)
    (hsU : strip p q η ∩ H ⊆ U) (hpU : (p : ℂ) ∈ U) (hqU : (q : ℂ) ∈ U)
    (hp : Tendsto (fun z => θA z - θB (trans fA fB z)) (𝓝[H] (p : ℂ)) (𝓝 0)) {β : ℝ}
    (hq : Tendsto (fun z => θA z - θB (trans fA fB z)) (𝓝[H] (q : ℂ)) (𝓝 β))
    (hord : (trans fA fB q).re < (trans fA fB p).re) : |β| = 2 * π := by
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1 hU.isOpen _ hpU
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.1 hU.isOpen _ hqU
  set δ := min (min δ₁ δ₂) (min η ((q - p) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hη (by linarith))
  have d1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ (q - p) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hbp : ball (p : ℂ) δ ⊆ U := (ball_subset_ball d1).trans hb₁
  have hbq : ball (q : ℂ) δ ⊆ U := (ball_subset_ball d2).trans hb₂
  set W := strip p q η ∩ H with hW
  have hWo : IsOpen W := (strip_open p q η).inter isOpen_uh
  have hWH : W ⊆ H := inter_subset_right
  have hball : ∀ x : ℝ, x ∈ Icc p q → ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → z ∈ W := by
    intro x hx z hz hz'
    rw [mem_ball, Complex.dist_eq] at hz
    have h1 := (Complex.abs_re_le_norm (z - x)).trans_lt hz
    have h2 := (Complex.abs_im_le_norm (z - x)).trans_lt hz
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    exact ⟨⟨⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩, h2.trans_le d3⟩, hz'⟩
  have hdiff := trans_diff hA hB hU
  have hl := trans_lift hA hB hU
  have hWU : W ⊆ U ∩ H := fun z hz => ⟨hsU hz, hz.2⟩
  have hball' : ∀ x t : ℝ, t ∈ Ioo (x - δ) (x + δ) → (t : ℂ) ∈ ball (x : ℂ) δ := fun x t ht => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  -- the path
  let γ : ℝ → ℂ := fun t => ((q + (p - q) * t : ℝ) : ℂ) + ((η * (t * (1 - t)) : ℝ) : ℂ) * Complex.I
  have hγc : Continuous γ := by fun_prop
  have hre : ∀ t, (γ t).re = q + (p - q) * t := fun t => by simp [γ]
  have him : ∀ t, (γ t).im = η * (t * (1 - t)) := fun t => by simp [γ]
  have hγ0 : γ 0 = q := by simp [γ]
  have hγ1 : γ 1 = p := by simp [γ]
  have hγW : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ W := fun t ht => by
    have h1 : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
    have h2 : t * (1 - t) < 1 := by nlinarith [ht.1, ht.2]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hre]; nlinarith [ht.1, ht.2]
    · rw [hre]; nlinarith [ht.1, ht.2]
    · rw [him, abs_of_pos (mul_pos hη h1)]; nlinarith
    · show 0 < (γ t).im
      rw [him]; exact mul_pos hη h1
  obtain ⟨a, ha, ha0, ha1, ham⟩ := path_limits (b := fun z => θA z - θB (trans fA fB z)) hWo hWH (hl.1.mono hWU) hγc hγW
    (β₀ := β) (β₁ := 0) (by rw [hγ0]; exact hq) (by rw [hγ1]; exact hp)
  have hcore := N4_2.core (trans fA fB) γ W q p δ a hWo (fun z hz => hz.2) (hdiff.mono fun z hz => hsU hz)
    ((trans_inj hA hB hU).mono fun z hz => hsU hz) (fun z hz => trans_mem hU (hsU hz) hz.2) hδ0
    (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith) (hball q ⟨hpq.le, le_rfl⟩) (hball p ⟨le_rfl, hpq.le⟩)
    (hdiff.continuousOn.mono fun z hz => hbq hz.1) (hdiff.continuousOn.mono fun z hz => hbp hz.1)
    (fun t ht => trans_real hA hB hU (hbq (hball' q t ht))) (fun t ht => trans_real hA hB hU (hbp (hball' p t ht)))
    (trans_mono hA hB hU hbq) (trans_mono hA hB hU hbp) hγc.continuousOn hγ0 hγ1 hγW
    (fun s _ t _ h => by
      have h1 := congrArg Complex.re h
      rw [hre, hre] at h1
      have h2 : (p - q) * (s - t) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith)
    ha ha1 fun t ht => by rw [ham t ht]; exact hl.2 _ (hWU (hγW t ht))
  rw [← ha0]
  exact hcore.2 (mul_neg_of_neg_of_pos (by linarith) (by linarith))

variable {σ : Side} {Z : Set ℂ} {Y : ℝ} {Φ : ℂ → ℂ} {ϕ : ℂ → ℝ}

/-- **The other side of a cut.** The chart of what remains after a cut from `0` to `Y` reaches the real points before `0`. -/
theorem Tip.back_surj (h : Tip 0 σ Z Y Φ ϕ) (hZ : IsCompact Z) (hr : ∀ x : ℝ, (x : ℂ) ∈ Z → x = 0 ∨ x = Y) {v : ℝ}
    (hv : σ.sign * v < 0) : ∃ x : ℝ, Φ x = v := by
  have hσ : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
  have hY : 0 < σ.sign * Y := by have := h.side; rwa [sub_zero] at this
  set F : ℝ → ℂ := fun s => Φ ((-(σ.sign * s) : ℝ) : ℂ) with hF
  have hFc : Continuous F := h.plate.cont.comp_continuous (by fun_prop) fun s => real_mem _
  have hF0 : F 0 = Y := by simp only [hF, mul_zero, neg_zero, Complex.ofReal_zero]; exact h.tip
  -- free points on this side
  have hfree : ∀ s, 0 < s → F s ∉ Z → (F s).im = 0 ∧ σ.sign * (F s).re < 0 := by
    intro s hs hn
    obtain ⟨h1, h2, h3⟩ := h.free_real hn
    refine ⟨h2, ?_⟩
    rcases side_cases σ h1 with h4 | ⟨s', h4, h5⟩
    · have h6 : 0 < σ.sign * -(σ.sign * s) := h4
      rw [mul_neg, of_ray] at h6; linarith
    · have h6 := h3 s' h4
      rw [h5, sub_zero] at h6; show σ.sign * (F s).re < 0; linarith
  have hinf : Tendsto (fun s => ‖F s‖) atTop atTop := by
    refine h.plate.far.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun s => real_mem _)⟩)
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _ ?_ tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul]
    exact le_abs_self s
  -- the last point in `Z`
  obtain ⟨R, hR⟩ := hZ.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hinf.eventually (eventually_gt_atTop (max R |v|)))
  have hMZ : ∀ s ≥ M, F s ∉ Z := fun s hs h1 => absurd (hR _ h1) (not_le.2 ((le_max_left _ _).trans_lt (hM s hs)))
  set P : Set ℝ := {s | s ∈ Icc 0 (max M 1) ∧ F s ∈ Z} with hP
  have hPc : IsCompact P := isCompact_Icc.inter_right (hZ.isClosed.preimage hFc)
  obtain ⟨s₀, hs₀, hmax⟩ := hPc.exists_isGreatest ⟨0, ⟨le_rfl, by positivity⟩, by show F 0 ∈ Z; rw [hF0]; exact h.mem⟩
  have hafter : ∀ s, s₀ < s → F s ∉ Z := fun s hs h1 => by
    rcases le_total s (max M 1) with h2 | h2
    · exact absurd (hmax ⟨⟨hs₀.1.1.trans hs.le, h2⟩, h1⟩) (not_le.2 hs)
    · exact hMZ s ((le_max_left _ _).trans h2) h1
  have hneg : ∀ s, s₀ < s → (F s).im = 0 ∧ σ.sign * (F s).re < 0 := fun s hs => hfree s (hs₀.1.1.trans_lt hs) (hafter s hs)
  have hF₀ : (F s₀).im = 0 ∧ σ.sign * (F s₀).re ≤ 0 := by
    have h1 : Tendsto F (𝓝[>] s₀) (𝓝 (F s₀)) := hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    constructor
    · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp h1) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs using (hneg s hs).1.symm
    · refine le_of_tendsto (((Complex.continuous_re.tendsto _).comp h1).const_mul σ.sign) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (hneg s hs).2.le
  have hzero : (F s₀).re = 0 := by
    have h1 : ((F s₀).re : ℂ) ∈ Z := by rw [← real_of hF₀.1]; exact hs₀.2
    rcases hr _ h1 with h2 | h2
    · exact h2
    · have := hF₀.2; rw [h2] at this; linarith
  -- the values
  have hG : Continuous fun s => -(σ.sign * (F s).re) := (continuous_const.mul (Complex.continuous_re.comp hFc)).neg
  set s₁ := max (max M 1) (s₀ + 1) with hs₁
  have h1 : s₀ < s₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h2 := hM s₁ ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨h3, h4⟩ := hneg s₁ h1
  have habs : ∀ x : ℝ, σ.sign * x < 0 → |x| = -(σ.sign * x) := fun x hx => by
    cases σ <;> simp only [Side.sign, neg_one_mul, one_mul] at hx ⊢
    · rw [abs_of_pos (by linarith), neg_neg]
    · exact abs_of_neg hx
  rw [real_of h3, Complex.norm_real, Real.norm_eq_abs, habs _ h4] at h2
  have h5 : -(σ.sign * v) ∈ Icc (-(σ.sign * (F s₀).re)) (-(σ.sign * (F s₁).re)) := by
    refine ⟨by rw [hzero, mul_zero]; linarith, ?_⟩
    have := (le_max_right R |v|).trans_lt h2
    rw [habs v hv] at this; exact this.le
  obtain ⟨s, hs, h6⟩ := intermediate_value_Icc h1.le hG.continuousOn h5
  refine ⟨-(σ.sign * s), ?_⟩
  have h7 : (F s).im = 0 := by
    rcases hs.1.eq_or_lt with e | e
    · rw [← e]; exact hF₀.1
    · exact (hneg s e).1
  show F s = v
  rw [real_of h7, mul_left_cancel₀ hσ (neg_injective h6)]

end IGBlueprint.Lib.N59_1Fin
