import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.N74_1Cross
import IGBlueprint.Lib.N29_5Jordan

/-! Planar step for `base_of_place` (78.1): three arms from one point, two of which make up (near the point) everything
removed from the plane and the third lies in one component of the rest. Then both of the first two are, near the point,
in the closure of that component. Proof: the arms up to a small circle, one circle arc and the Jordan curve theorem. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Tripod

open LQGMetric.JordanMap (IsJordanCurve)

lemma exp_inj {x y : ℝ} (h : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I))
    (h1 : |x - y| < 2 * Real.pi) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2 : x = y + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpi := Real.pi_pos
  have h3 : |(n : ℝ)| < 1 := by
    rw [h2, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    by_contra hc
    exact absurd h1 (not_lt.2 (le_mul_of_one_le_left (by positivity) (not_lt.1 hc)))
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [h2, h4]
  simp

/-- An arc of the circle of radius one half from `x` to `y` which misses `w`. -/
lemma circle_arc {x y w : ℂ} (hx : ‖x‖ = 1 / 2) (hy : ‖y‖ = 1 / 2) (hw : ‖w‖ = 1 / 2) (hxy : x ≠ y)
    (hxw : x ≠ w) (hyw : y ≠ w) :
    ∃ c : ℝ → ℂ, Continuous c ∧ InjOn c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧ (∀ s, ‖c s‖ = 1 / 2) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, c s ≠ w := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set c0 : ℝ → ℂ := fun θ => (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hc0
  have polar : ∀ z : ℂ, ‖z‖ = 1 / 2 → c0 z.arg = z := by
    intro z hz
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this
    simpa [hc0] using this
  have per : ∀ (θ : ℝ) (k : ℤ), c0 (θ + k • (2 * Real.pi)) = c0 θ := by
    intro θ k
    simp only [hc0]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul]
    push_cast
    ring
  have inj : ∀ θ θ' : ℝ, c0 θ = c0 θ' → |θ - θ'| < 2 * Real.pi → θ = θ' := by
    intro θ θ' h h1
    exact exp_inj (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) h) h1
  set δ := toIocMod h2pi 0 (y.arg - x.arg) with hδ
  set ε := toIocMod h2pi 0 (w.arg - x.arg) with hε
  have hδm : δ ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
    have := toIocMod_mem_Ioc h2pi 0 (y.arg - x.arg)
    rwa [zero_add] at this
  have hεm : ε ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
    have := toIocMod_mem_Ioc h2pi 0 (w.arg - x.arg)
    rwa [zero_add] at this
  have atd : ∀ z : ℂ, ‖z‖ = 1 / 2 → c0 (x.arg + toIocMod h2pi 0 (z.arg - x.arg)) = z := by
    intro z hz
    have e : x.arg + toIocMod h2pi 0 (z.arg - x.arg) =
        z.arg + (-(toIocDiv h2pi 0 (z.arg - x.arg))) • (2 * Real.pi) := by
      rw [← self_sub_toIocDiv_zsmul h2pi 0 (z.arg - x.arg), neg_zsmul]
      ring
    rw [e, per, polar z hz]
  have hyd : c0 (x.arg + δ) = y := atd y hy
  have hwe : c0 (x.arg + ε) = w := atd w hw
  have hδ2 : δ < 2 * Real.pi := by
    refine lt_of_le_of_ne hδm.2 fun h => hxy ?_
    have := per x.arg 1
    rw [one_zsmul, ← h, hyd, polar x hx] at this
    exact this.symm
  have hε2 : ε < 2 * Real.pi := by
    refine lt_of_le_of_ne hεm.2 fun h => hxw ?_
    have := per x.arg 1
    rw [one_zsmul, ← h, hwe, polar x hx] at this
    exact this.symm
  have hde : δ ≠ ε := fun h => hyw (by rw [← hyd, h, hwe])
  obtain ⟨Δ, hΔ0, hΔ2, hΔy, hΔw⟩ : ∃ Δ : ℝ, Δ ≠ 0 ∧ |Δ| < 2 * Real.pi ∧ c0 (x.arg + Δ) = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |s * Δ - ε| < 2 * Real.pi ∧ s * Δ ≠ ε := by
    rcases lt_or_gt_of_ne hde with h | h
    · refine ⟨δ, hδm.1.ne', by rwa [abs_of_pos hδm.1], hyd, fun s hs => ?_⟩
      have h1 : s * δ ≤ δ := mul_le_of_le_one_left hδm.1.le hs.2
      have h0 : 0 ≤ s * δ := mul_nonneg hs.1 hδm.1.le
      exact ⟨abs_lt.2 ⟨by linarith, by linarith [hεm.1]⟩, by linarith⟩
    · refine ⟨δ - 2 * Real.pi, by linarith, ?_, ?_, fun s hs => ?_⟩
      · rw [abs_of_neg (by linarith)]
        linarith [hδm.1]
      · have := per (x.arg + δ) (-1)
        rw [neg_one_zsmul] at this
        rw [show x.arg + (δ - 2 * Real.pi) = x.arg + δ + -(2 * Real.pi) by ring, this, hyd]
      · have h1 : δ - 2 * Real.pi ≤ s * (δ - 2 * Real.pi) := by
          have := mul_le_mul_of_nonpos_right hs.2 (show δ - 2 * Real.pi ≤ 0 by linarith)
          simpa using this
        have h0 : s * (δ - 2 * Real.pi) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 (by linarith)
        exact ⟨abs_lt.2 ⟨by linarith [hδm.1], by linarith [hεm.1]⟩, by linarith [hεm.1]⟩
  have hcont : Continuous fun s : ℝ => c0 (x.arg + s * Δ) := by
    simp only [hc0]
    fun_prop
  refine ⟨fun s => c0 (x.arg + s * Δ), hcont, ?_, ?_, ?_, fun s => ?_, fun s hs h => ?_⟩
  · intro s hs t ht h
    have h1 : |x.arg + s * Δ - (x.arg + t * Δ)| < 2 * Real.pi := by
      rw [show x.arg + s * Δ - (x.arg + t * Δ) = (s - t) * Δ by ring, abs_mul]
      have : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) this) hΔ2
    have := inj _ _ h h1
    exact mul_right_cancel₀ hΔ0 (by linarith)
  · simpa using polar x hx
  · simpa using hΔy
  · show ‖c0 (x.arg + s * Δ)‖ = 1 / 2
    simp only [hc0]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  · have h1 := (hΔw s hs)
    have h2 := inj _ _ (h.trans hwe.symm) (by
      rw [show x.arg + s * Δ - (x.arg + ε) = s * Δ - ε by ring]
      exact h1.1)
    exact h1.2 (by linarith)

/-- The centred form: three arms from `0` to the circle of radius one half. -/
theorem side (a b d : ℝ → ℂ) (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hd : ContinuousOn d (Icc 0 1)) (hai : InjOn a (Icc 0 1)) (hdi : InjOn d (Icc 0 1))
    (a0 : a 0 = 0) (b0 : b 0 = 0) (d0 : d 0 = 0)
    (a1 : ‖a 1‖ = 1 / 2) (b1 : ‖b 1‖ = 1 / 2) (d1 : ‖d 1‖ = 1 / 2)
    (ain : ∀ t ∈ Ico (0 : ℝ) 1, ‖a t‖ < 1 / 2) (bin : ∀ t ∈ Ico (0 : ℝ) 1, ‖b t‖ < 1 / 2)
    (din : ∀ t ∈ Ico (0 : ℝ) 1, ‖d t‖ < 1 / 2)
    (hab : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, a s = b t → s = 0 ∧ t = 0)
    (had : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, a s = d t → s = 0 ∧ t = 0)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, b s = d t → s = 0 ∧ t = 0)
    (Ω : Set ℂ) (p : ℂ) (hopen : IsOpen (connectedComponentIn Ω p))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hnear : ∀ z, ‖z‖ < ρ → z ∉ a '' Icc 0 1 → z ∉ b '' Icc 0 1 → z ∈ Ω)
    (hdU : ∀ t ∈ Ioc (0 : ℝ) 1, d t ∈ connectedComponentIn Ω p) :
    ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), a t ∈ closure (connectedComponentIn Ω p) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ne1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have h1ab : a 1 ≠ b 1 := fun h => ne1 (hab 1 h11 1 h11 h).1
  have h1ad : a 1 ≠ d 1 := fun h => ne1 (had 1 h11 1 h11 h).1
  have h1db : d 1 ≠ b 1 := fun h => ne1 (hbd 1 h11 1 h11 h.symm).1
  obtain ⟨c, hcc, hci, c0', c1', cn, cw⟩ := circle_arc a1 d1 b1 h1ad h1ab h1db
  set u : ℝ → ℂ := fun t => if t ≤ 1 / 3 then a (3 * t) else if t ≤ 2 / 3 then c (3 * t - 1)
    else d (3 - 3 * t) with hu
  have u1 : ∀ t ∈ Icc (0 : ℝ) (1 / 3), u t = a (3 * t) := fun t ht => by
    simp only [hu, if_pos ht.2]
  have u2 : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), u t = c (3 * t - 1) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [u1 t ⟨by linarith, h ▸ le_rfl⟩, ← h]
      norm_num [c0']
    · simp only [hu, if_neg (not_le.2 h), if_pos ht.2]
  have u3 : ∀ t ∈ Icc (2 / 3 : ℝ) 1, u t = d (3 - 3 * t) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [u2 t ⟨by linarith, h ▸ le_rfl⟩, ← h]
      norm_num [c1']
    · simp only [hu, if_neg (not_le.2 (show (1 : ℝ) / 3 < t by linarith)), if_neg (not_le.2 h)]
  have m1 : MapsTo (fun t : ℝ => 3 * t) (Icc 0 (1 / 3)) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m3 : MapsTo (fun t : ℝ => 3 - 3 * t) (Icc (2 / 3) 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have s1 : ContinuousOn u (Icc 0 (1 / 3)) :=
    (ha.comp (continuous_const.mul continuous_id).continuousOn m1).congr u1
  have s2 : ContinuousOn u (Icc (1 / 3) (2 / 3)) :=
    (hcc.comp ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn.congr u2
  have s3 : ContinuousOn u (Icc (2 / 3) 1) :=
    (hd.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn m3).congr u3
  have hucont : ContinuousOn u (Icc 0 1) := by
    have h := (s1.union_of_isClosed s2 isClosed_Icc isClosed_Icc).union_of_isClosed s3
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
  have cases3 : ∀ t ∈ Ico (0 : ℝ) 1,
      (t ∈ Icc 0 (1 / 3) ∧ u t = a (3 * t)) ∨ (t ∈ Ioc (1 / 3) (2 / 3) ∧ u t = c (3 * t - 1)) ∨
        (t ∈ Ioo (2 / 3) 1 ∧ u t = d (3 - 3 * t)) := by
    intro t ht
    rcases le_or_gt t (1 / 3) with h | h
    · exact Or.inl ⟨⟨ht.1, h⟩, u1 t ⟨ht.1, h⟩⟩
    rcases le_or_gt t (2 / 3) with h' | h'
    · exact Or.inr (Or.inl ⟨⟨h, h'⟩, u2 t ⟨h.le, h'⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨h', ht.2⟩, u3 t ⟨h'.le, ht.2.le⟩⟩)
  have m2 : ∀ t ∈ Ioc (1 / 3 : ℝ) (2 / 3), 3 * t - 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m3' : ∀ t ∈ Ioo (2 / 3 : ℝ) 1, 3 - 3 * t ∈ Ico (0 : ℝ) 1 ∧ 3 - 3 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have ac : ∀ s ∈ Icc (0 : ℝ) (1 / 3), ∀ t ∈ Ioc (1 / 3 : ℝ) (2 / 3), a (3 * s) ≠ c (3 * t - 1) := by
    intro s hs t ht h
    have hs' := m1 hs
    have h3 : 3 * s = 1 := by
      rcases hs'.2.eq_or_lt with h3 | h3
      · exact h3
      · have := ain _ ⟨hs'.1, h3⟩
        rw [h, cn] at this
        exact absurd this (lt_irrefl _)
    rw [h3, ← c0'] at h
    have := hci h01 (m2 t ht) h
    linarith [ht.1]
  have ad : ∀ s ∈ Icc (0 : ℝ) (1 / 3), ∀ t ∈ Ioo (2 / 3 : ℝ) 1, a (3 * s) ≠ d (3 - 3 * t) := by
    intro s hs t ht h
    have := (had _ (m1 hs) _ (m3' t ht).2 h).2
    linarith [ht.2]
  have cd : ∀ s ∈ Ioc (1 / 3 : ℝ) (2 / 3), ∀ t ∈ Ioo (2 / 3 : ℝ) 1, c (3 * s - 1) ≠ d (3 - 3 * t) := by
    intro s _ t ht h
    have := din _ (m3' t ht).1
    rw [← h, cn] at this
    exact lt_irrefl _ this
  have huinj : InjOn u (Ico 0 1) := by
    intro s hs t ht h
    rcases cases3 s hs with ⟨is, es⟩ | ⟨is, es⟩ | ⟨is, es⟩ <;>
      rcases cases3 t ht with ⟨it, et⟩ | ⟨it, et⟩ | ⟨it, et⟩ <;> rw [es, et] at h
    · have := hai (m1 is) (m1 it) h
      linarith
    · exact absurd h (ac s is t it)
    · exact absurd h (ad s is t it)
    · exact absurd h.symm (ac t it s is)
    · have := hci (m2 s is) (m2 t it) h
      linarith
    · exact absurd h (cd s is t it)
    · exact absurd h.symm (ad t it s is)
    · exact absurd h.symm (cd t it s is)
    · have := hdi (m3' s is).2 (m3' t it).2 h
      linarith
  have hu01 : u 0 = u 1 := by
    rw [u1 0 ⟨le_rfl, by norm_num⟩, u3 1 ⟨by norm_num, le_rfl⟩]
    norm_num [a0, d0]
  set J : Set ℂ := u '' Icc 0 1 with hJ
  have hJJ : IsJordanCurve J := IGBlueprint.Lib.N74_1Jordan.jordan_of_loop hucont huinj hu01
  have hJc : IsClosed J := (isCompact_Icc.image_of_continuousOn hucont).isClosed
  have aJ : ∀ s ∈ Icc (0 : ℝ) 1, a s ∈ J := fun s hs => by
    have h : s / 3 ∈ Icc (0 : ℝ) (1 / 3) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨s / 3, ⟨h.1, by linarith [h.2]⟩, ?_⟩
    rw [u1 _ h]
    congr 1
    ring
  have dJ : ∀ s ∈ Icc (0 : ℝ) 1, d s ∈ J := fun s hs => by
    have h : 1 - s / 3 ∈ Icc (2 / 3 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨1 - s / 3, ⟨by linarith [h.1], h.2⟩, ?_⟩
    rw [u3 _ h]
    congr 1
    ring
  have Jof : ∀ z ∈ J, (∃ s ∈ Icc (0 : ℝ) 1, z = a s) ∨ (∃ s ∈ Icc (0 : ℝ) 1, z = c s) ∨
      (∃ s ∈ Icc (0 : ℝ) 1, z = d s) := by
    rintro z ⟨t, ht, rfl⟩
    rcases le_or_gt t (1 / 3) with h | h
    · exact Or.inl ⟨_, m1 ⟨ht.1, h⟩, u1 t ⟨ht.1, h⟩⟩
    rcases le_or_gt t (2 / 3) with h' | h'
    · exact Or.inr (Or.inl ⟨_, m2 t ⟨h, h'⟩, u2 t ⟨h.le, h'⟩⟩)
    · exact Or.inr (Or.inr ⟨_, m3 ⟨h'.le, ht.2⟩, u3 t ⟨h'.le, ht.2⟩⟩)
  have le_half : ∀ (e : ℝ → ℂ), ‖e 1‖ = 1 / 2 → (∀ t ∈ Ico (0 : ℝ) 1, ‖e t‖ < 1 / 2) →
      ∀ s ∈ Icc (0 : ℝ) 1, ‖e s‖ ≤ 1 / 2 := by
    intro e h1 hin s hs
    rcases hs.2.eq_or_lt with h | h
    · rw [h, h1]
    · exact (hin s ⟨hs.1, h⟩).le
  have Jball : J ⊆ closedBall 0 (1 / 2) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    rcases Jof z hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact le_half a a1 ain s hs
    · exact (cn s).le
    · exact le_half d d1 din s hs
  have bJ : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∉ J := by
    intro t ht h
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rcases Jof _ h with ⟨s, hs, e⟩ | ⟨s, hs, e⟩ | ⟨s, hs, e⟩
    · exact ht.1.ne' (hab s hs t htI e.symm).2
    · rcases ht.2.eq_or_lt with h1 | h1
      · rw [h1] at e
        exact cw s hs e.symm
      · have := bin t ⟨ht.1.le, h1⟩
        rw [e, cn] at this
        exact lt_irrefl _ this
    · exact ht.1.ne' (hbd t htI s hs e).1
  obtain ⟨x₁, hx₁, x₀, hx₀, hbd1, hub, hdisj, hcov, hfr, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hJJ
  set W := connectedComponentIn Jᶜ x₁ with hW
  set E := connectedComponentIn Jᶜ x₀ with hE
  have hWo : IsOpen W := hJc.isOpen_compl.connectedComponentIn
  have hEo : IsOpen E := hJc.isOpen_compl.connectedComponentIn
  have hWJ : W ⊆ Jᶜ := connectedComponentIn_subset _ _
  have hWc : IsConnected W := isConnected_connectedComponentIn_iff.2 hx₁
  have hWcl : W ⊆ closedBall 0 (1 / 2) := by
    have hout : IsPreconnected (closedBall (0 : ℂ) (1 / 2))ᶜ :=
      IGBlueprint.Lib.N74_1Cross.isPreconnected_compl_closedBall 0 (by norm_num)
    have hsub : (closedBall (0 : ℂ) (1 / 2))ᶜ ⊆ Jᶜ := compl_subset_compl.2 Jball
    rcases hout.subset_or_subset hWo hEo hdisj (hcov ▸ hsub) with h | h
    · refine absurd (hbd1.subset h) fun hb' => ?_
      have : IsBounded (univ : Set ℂ) := by
        rw [← union_compl_self (closedBall (0 : ℂ) (1 / 2))]
        exact isBounded_closedBall.union hb'
      exact NormedSpace.unbounded_univ ℝ ℂ this
    · intro z hz
      by_contra hn
      exact hdisj.le_bot ⟨hz, h hn⟩
  have hWb : W ⊆ ball 0 (1 / 2) := by
    have := interior_maximal hWcl hWo
    rwa [interior_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at this
  have hbE : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ E := by
    have hpre : IsPreconnected (b '' Ioc 0 1) := isPreconnected_Ioc.image _ (hb.mono Ioc_subset_Icc_self)
    have hsub : b '' Ioc 0 1 ⊆ Jᶜ := by
      rintro z ⟨t, ht, rfl⟩
      exact bJ t ht
    rcases hpre.subset_or_subset hWo hEo hdisj (hcov ▸ hsub) with h | h
    · have := hWb (h (mem_image_of_mem b (right_mem_Ioc.2 zero_lt_one)))
      rw [mem_ball_zero_iff, b1] at this
      exact absurd this (lt_irrefl _)
    · exact fun t ht => h (mem_image_of_mem b ht)
  have h0J : (0 : ℂ) ∈ J := a0 ▸ aJ 0 h01
  obtain ⟨-, hloc⟩ := IGBlueprint.Lib.N29_5.jordan_domain hJJ hWo hWc
    (hWb.trans (ball_subset_ball (by norm_num))) hfr
  obtain ⟨M, hM, S, hS, hWS, hSW⟩ := hloc 0 h0J (ball 0 ρ) (ball_mem_nhds 0 hρ)
  have hSΩ : S ⊆ Ω := by
    intro z hz
    obtain ⟨hzW, hzρ⟩ := hSW hz
    refine hnear z (mem_ball_zero_iff.1 hzρ) ?_ ?_
    · rintro ⟨s, hs, rfl⟩
      exact hWJ hzW (aJ s hs)
    · rintro ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, b0] at hzW
        exact hWJ hzW h0J
      · exact hdisj.le_bot ⟨hzW, hbE t ⟨h, ht.2⟩⟩
  have hintM : (0 : ℂ) ∈ interior M := mem_interior_iff_mem_nhds.2 hM
  have near0 : ∀ (e : ℝ → ℂ), ContinuousOn e (Icc 0 1) → e 0 = 0 →
      ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), e t ∈ interior M := by
    intro e he e0
    have h := (he 0 h01).tendsto
    rw [e0] at h
    exact h.eventually (isOpen_interior.mem_nhds hintM)
  have frW : ∀ z ∈ J, z ∈ closure W := fun z hz => frontier_subset_closure (hfr.symm ▸ hz)
  have hSU : S ⊆ connectedComponentIn Ω p := by
    have h1 : ∀ᶠ t in 𝓝[Ioc 0 1] (0 : ℝ), d t ∈ interior M :=
      (near0 d hd d0).filter_mono (nhdsWithin_mono _ Ioc_subset_Icc_self)
    have : (𝓝[Ioc 0 1] (0 : ℝ)).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
      infer_instance
    obtain ⟨t, htM, ht⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨z, ⟨hzU, hzM⟩, hzW⟩ := mem_closure_iff.1 (frW _ (dJ t (Ioc_subset_Icc_self ht))) _
      (hopen.inter isOpen_interior) ⟨hdU t ht, htM⟩
    have hzS : z ∈ S := hWS ⟨hzW, interior_subset hzM⟩
    rw [connectedComponentIn_eq hzU]
    exact hS.subset_connectedComponentIn hzS hSΩ
  filter_upwards [near0 a ha a0, self_mem_nhdsWithin] with t htM ht
  have h1 : a t ∈ closure (interior M ∩ W) := isOpen_interior.inter_closure ⟨htM, frW _ (aJ t ht)⟩
  exact closure_mono (fun z hz => hSU (hWS ⟨hz.2, interior_subset hz.1⟩)) h1

end IGBlueprint.Tripod
