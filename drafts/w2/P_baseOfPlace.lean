import W78.E3Words
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.N74_1Cross
import IGBlueprint.Lib.N29_5Jordan

/-! `base_of_place` (node 78.1): an index placed at good times, with rays doing what the routes promise, gets receiver
arcs which make `Base` true. First a planar lemma (three arms from one point, two of which make up, near the point,
everything removed, the third in one component of the rest), then the choice of the arcs on the joined lines. -/

set_option autoImplicit false
noncomputable section

section Planar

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

end Planar

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### From the root of `opening`, word for word -/

/-- Open rational time intervals on the two paths: at any times in them the point is visited once, and no piece before
such a time meets a piece from such a time on, of the same path or of the other one. -/
def goodTimes (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  (∀ j, (0 : ℝ) < (I j).1 ∧ ((I j).1 : ℝ) < (I j).2 ∧ ((I j).2 : ℝ) < 1) ∧
  ∀ a : Bool → ℝ, (∀ j, a j ∈ Ioo ((I j).1 : ℝ) (I j).2) → ∀ j : Bool,
    (pr x j).times ((pr x j).run (a j)) = {a j} ∧
    ∀ i : Bool, Disjoint ((pr x j).run '' Ico 0 (a j)) ((pr x i).run '' Icc (a i) 1)

/-- The index `e` sits at the good times `I`: two different lenses, two disjoint disks, and in each chart a route from the
seed to a good point of the own line, inside the disk. The receiver arcs of `e` are not used. -/
def place (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  e.side false ≠ e.side true ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
    e.seed j ≠ 0 ∧ e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    ∃ y : ℝ, (if e.side j ≠ j then 0 < y else y < 0) ∧
      (∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
      ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = chartSeed e x j ∧ c 1 = (y : ℂ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, c t ∈ H) ∧
        ∀ t ∈ unitInterval, (lensOf e x j).project (c t) ∈ Metric.ball (e.seed j) (e.radius j)

/-- One ray does what the route promises. -/
def rayGood (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) (j : Bool) (γ : Ray) : Prop :=
  ∃ y : ℝ, landsAt e x j γ y ∧
    (∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
    (auxPath e x j γ).finish = pt ((lensOf e x j).project (y : ℂ)) ∧
    (∃ σ ∈ Ioo (0:ℝ) 1, InjOn (auxPath e x j γ).run (Icc σ 1) ∧
      Disjoint ((auxPath e x j γ).run '' Ico 0 σ) ((auxPath e x j γ).run '' Icc σ 1)) ∧ (auxPath e x j γ).start = pt (e.seed j) ∧
    (auxPath e x j γ).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
    Disjoint ((auxPath e x j γ).trace \ {(auxPath e x j γ).finish}) (x.1.trace ∪ x.2.trace)

/-- The same experiment with other receiver arcs. The auxiliaries and their law do not change. -/
def Exp.withArc (e : Exp) (A : Bool → ℚ × ℚ) : Exp := (e.1, e.2.1, e.2.2.1, e.2.2.2.1, A)

/-! ### Helpers -/

namespace Base78

open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N1_1J

lemma pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

lemma value_inj {p q : Sph} (hp : p ≠ pole) (hq : q ≠ pole) (h : value p = value q) : p = q := by
  rw [← pt_value hp, ← pt_value hq, h]

lemma continuousOn_value {f : ℝ → Sph} (hf : Continuous f) {s : Set ℝ} (h : ∀ t ∈ s, f t ≠ pole) :
    ContinuousOn (fun t => value (f t)) s := by
  intro t ht
  have h1 : ContinuousAt value (f t) := by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (h t ht)
    rw [← hz]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  exact h1.comp_continuousWithinAt hf.continuousAt.continuousWithinAt

lemma run_cont (c : Curve) : Continuous c.run := IGBlueprint.Lib.N17_2Window.continuous_run c

lemma isClosed_trace (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (run_cont c)).isClosed

/-- Three arms from one point, the first two making up what is removed near the point, the third in one component of the
rest: the first arm is, near the point, in the closure of that component. -/
theorem side' (c0 c1 c2 : ℝ → ℂ) (h0 : ContinuousOn c0 (Icc 0 1)) (h1 : ContinuousOn c1 (Icc 0 1))
    (h2 : ContinuousOn c2 (Icc 0 1)) (i0 : InjOn c0 (Icc 0 1)) (i1 : InjOn c1 (Icc 0 1))
    (i2 : InjOn c2 (Icc 0 1)) (z0 : ℂ) (e0 : c0 0 = z0) (e1 : c1 0 = z0) (e2 : c2 0 = z0)
    (h01 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c0 s = c1 t → s = 0 ∧ t = 0)
    (h02 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c0 s = c2 t → s = 0 ∧ t = 0)
    (h12 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c1 s = c2 t → s = 0 ∧ t = 0)
    (Ω : Set ℂ) (p : ℂ) (hΩ : IsOpen Ω) (hpΩ : p ∈ Ω) (ρ : ℝ) (hρ : 0 < ρ)
    (hnear : ∀ z, dist z z0 < ρ → z ∉ c0 '' Icc 0 1 → z ∉ c1 '' Icc 0 1 → z ∈ Ω)
    (hc2 : ∀ t ∈ Ioc (0 : ℝ) 1, c2 t ∈ connectedComponentIn Ω p) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Icc (0 : ℝ) η, c0 s ∈ closure (connectedComponentIn Ω p) := by
  have h01' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : ∀ c : ℝ → ℂ, InjOn c (Icc 0 1) → c 0 = z0 → 0 < ‖c 1 - z0‖ := by
    intro c hc h
    rw [norm_pos_iff, sub_ne_zero, ← h]
    exact fun he => one_ne_zero (hc h11 h01' he)
  obtain ⟨r, hr0, hrρ, hr_0, hr_1, hr_2⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ r < ‖c0 1 - z0‖ ∧ r < ‖c1 1 - z0‖ ∧ r < ‖c2 1 - z0‖ := by
    have p0 := hne c0 i0 e0
    have p1 := hne c1 i1 e1
    have p2 := hne c2 i2 e2
    refine ⟨min ρ (min (‖c0 1 - z0‖ / 2) (min (‖c1 1 - z0‖ / 2) (‖c2 1 - z0‖ / 2))),
      lt_min hρ (lt_min (by positivity) (lt_min (by positivity) (by positivity))), min_le_left _ _, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
  have hit : ∀ c : ℝ → ℂ, ContinuousOn c (Icc 0 1) → c 0 = z0 → r < ‖c 1 - z0‖ →
      ∃ T ∈ Ioc (0 : ℝ) 1, ‖c T - z0‖ = r ∧ ∀ t ∈ Ico (0 : ℝ) T, ‖c t - z0‖ < r := by
    intro c hc hc0 hc1
    set f : ℝ → ℝ := fun t => ‖c t - z0‖ with hf
    have hfc : ContinuousOn f (Icc 0 1) := (hc.sub continuousOn_const).norm
    set S := Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici r with hS
    have hSc : IsCompact S :=
      isCompact_Icc.of_isClosed_subset (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        inter_subset_left
    obtain ⟨T, hTS, hTl⟩ := hSc.exists_isLeast ⟨1, h11, hc1.le⟩
    have hf0 : f 0 = 0 := by simp [hf, hc0]
    have hlt : ∀ t ∈ Ico (0 : ℝ) T, f t < r := by
      intro t ht
      by_contra hn
      exact absurd (hTl ⟨⟨ht.1, ht.2.le.trans hTS.1.2⟩, not_lt.1 hn⟩) (not_le.2 ht.2)
    have hT0 : 0 < T := by
      refine lt_of_le_of_ne hTS.1.1 fun h => ?_
      have : r ≤ f 0 := h ▸ hTS.2
      linarith
    refine ⟨T, ⟨hT0, hTS.1.2⟩, ?_, hlt⟩
    have : r ∈ f '' Icc 0 T :=
      intermediate_value_Icc hT0.le (hfc.mono (Icc_subset_Icc_right hTS.1.2)) ⟨hf0.le.trans hr0.le, hTS.2⟩
    obtain ⟨t, ht, hft⟩ := this
    have hTt : T ≤ t := hTl ⟨⟨ht.1, ht.2.trans hTS.1.2⟩, hft.ge⟩
    rw [le_antisymm ht.2 hTt] at hft
    exact hft
  obtain ⟨T0, hT0, hn0, hin0⟩ := hit c0 h0 e0 hr_0
  obtain ⟨T1, hT1, hn1, hin1⟩ := hit c1 h1 e1 hr_1
  obtain ⟨T2, hT2, hn2, hin2⟩ := hit c2 h2 e2 hr_2
  have h2r : ((2 * r : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * r).ne'
  set g : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-z0)).trans (Homeomorph.mulLeft₀ _ (inv_ne_zero h2r)) with hg
  have gap : ∀ z, g z = (((2 * r : ℝ) : ℂ))⁻¹ * (z - z0) := by
    intro z
    rw [sub_eq_add_neg]
    rfl
  have gn : ∀ z, ‖g z‖ = ‖z - z0‖ / (2 * r) := by
    intro z
    rw [gap, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have gz0 : g z0 = 0 := by rw [gap, sub_self, mul_zero]
  have maps : ∀ T ∈ Ioc (0 : ℝ) 1, MapsTo (fun s => T * s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro T hT s hs
    exact ⟨mul_nonneg hT.1.le hs.1, (mul_le_of_le_one_right hT.1.le hs.2).trans hT.2⟩
  have acont : ∀ (c : ℝ → ℂ) (T : ℝ), ContinuousOn c (Icc 0 1) → T ∈ Ioc (0 : ℝ) 1 →
      ContinuousOn (fun s => g (c (T * s))) (Icc 0 1) := by
    intro c T hc hT
    exact g.continuous.comp_continuousOn (hc.comp (continuous_const.mul continuous_id).continuousOn (maps T hT))
  have ainj : ∀ (c : ℝ → ℂ) (T : ℝ), InjOn c (Icc 0 1) → T ∈ Ioc (0 : ℝ) 1 →
      InjOn (fun s => g (c (T * s))) (Icc 0 1) := by
    intro c T hc hT s hs t ht h
    exact mul_left_cancel₀ hT.1.ne' (hc (maps T hT hs) (maps T hT ht) (g.injective h))
  have a1 : ∀ (c : ℝ → ℂ) (T : ℝ), ‖c T - z0‖ = r → ‖g (c (T * 1))‖ = 1 / 2 := by
    intro c T h
    rw [mul_one, gn, h]
    field_simp
  have ain : ∀ (c : ℝ → ℂ) (T : ℝ), T ∈ Ioc (0 : ℝ) 1 → (∀ t ∈ Ico (0 : ℝ) T, ‖c t - z0‖ < r) →
      ∀ t ∈ Ico (0 : ℝ) 1, ‖g (c (T * t))‖ < 1 / 2 := by
    intro c T hT h t ht
    rw [gn, div_lt_iff₀ (by positivity)]
    have := h (T * t) ⟨mul_nonneg hT.1.le ht.1, mul_lt_of_lt_one_right hT.1 ht.2⟩
    linarith
  have pair : ∀ (c c' : ℝ → ℂ) (T T' : ℝ), T ∈ Ioc (0 : ℝ) 1 → T' ∈ Ioc (0 : ℝ) 1 →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c s = c' t → s = 0 ∧ t = 0) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g (c (T * s)) = g (c' (T' * t)) → s = 0 ∧ t = 0 := by
    intro c c' T T' hT hT' h s hs t ht he
    obtain ⟨u, v⟩ := h _ (maps T hT hs) _ (maps T' hT' ht) (g.injective he)
    exact ⟨(mul_eq_zero.1 u).resolve_left hT.1.ne', (mul_eq_zero.1 v).resolve_left hT'.1.ne'⟩
  -- the parts of the first two arms beyond the circle stay away from the point
  have far : ∀ (c : ℝ → ℂ) (T : ℝ), ContinuousOn c (Icc 0 1) → InjOn c (Icc 0 1) → c 0 = z0 →
      T ∈ Ioc (0 : ℝ) 1 → ∃ ε > 0, ∀ z, dist z z0 < ε → z ∉ c '' Icc T 1 := by
    intro c T hc hci hc0 hT
    have hcl : IsClosed (c '' Icc T 1) :=
      (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_left hT.1.le))).isClosed
    have hz : z0 ∈ (c '' Icc T 1)ᶜ := by
      rintro ⟨t, ht, h⟩
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le.trans ht.1, ht.2⟩
      have : t = 0 := hci htI h01' (h.trans hc0.symm)
      linarith [ht.1, hT.1]
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z0 hz
    exact ⟨ε, hε, fun z h => hb (Metric.mem_ball.2 h)⟩
  obtain ⟨ε0, hε0, far0⟩ := far c0 T0 h0 i0 e0 hT0
  obtain ⟨ε1, hε1, far1⟩ := far c1 T1 h1 i1 e1 hT1
  have himg : g '' connectedComponentIn Ω p = connectedComponentIn (g '' Ω) (g p) :=
    g.image_connectedComponentIn hpΩ
  have hopen : IsOpen (connectedComponentIn (g '' Ω) (g p)) :=
    himg ▸ g.isOpenMap _ hΩ.connectedComponentIn
  set ρ' := min ε0 (min ε1 r) / (2 * r) with hρ'
  have hρ'0 : 0 < ρ' := div_pos (lt_min hε0 (lt_min hε1 hr0)) (by positivity)
  have key := IGBlueprint.Tripod.side (fun s => g (c0 (T0 * s))) (fun s => g (c1 (T1 * s)))
    (fun s => g (c2 (T2 * s))) (acont c0 T0 h0 hT0) (acont c1 T1 h1 hT1) (acont c2 T2 h2 hT2)
    (ainj c0 T0 i0 hT0) (ainj c2 T2 i2 hT2)
    (by simp only [mul_zero, e0, gz0]) (by simp only [mul_zero, e1, gz0]) (by simp only [mul_zero, e2, gz0])
    (a1 c0 T0 hn0) (a1 c1 T1 hn1) (a1 c2 T2 hn2)
    (ain c0 T0 hT0 hin0) (ain c1 T1 hT1 hin1) (ain c2 T2 hT2 hin2)
    (pair c0 c1 T0 T1 hT0 hT1 h01) (pair c0 c2 T0 T2 hT0 hT2 h02) (pair c1 c2 T1 T2 hT1 hT2 h12)
    (g '' Ω) (g p) hopen ρ' hρ'0
    (by
      intro z hz hza hzb
      set w := g.symm z with hw
      have hgw : g w = z := g.apply_symm_apply z
      have hd : dist w z0 < min ε0 (min ε1 r) := by
        rw [← hgw, gn, hρ', div_lt_div_iff_of_pos_right (by positivity)] at hz
        rwa [dist_eq_norm]
      have hnot : ∀ (c : ℝ → ℂ) (T ε : ℝ), T ∈ Ioc (0 : ℝ) 1 → (∀ z, dist z z0 < ε → z ∉ c '' Icc T 1) →
          dist w z0 < ε → z ∉ (fun s => g (c (T * s))) '' Icc 0 1 → w ∉ c '' Icc 0 1 := by
        rintro c T ε hT hfar hdw hzc ⟨t, ht, htw⟩
        rcases le_or_gt t T with h | h
        · refine hzc ⟨t / T, ⟨div_nonneg ht.1 hT.1.le, (div_le_one hT.1).2 h⟩, ?_⟩
          show g (c (T * (t / T))) = z
          rw [mul_div_cancel₀ _ hT.1.ne', htw, hgw]
        · exact hfar w hdw ⟨t, ⟨h.le, ht.2⟩, htw⟩
      refine ⟨w, hnear w (hd.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans hrρ))
        (hnot c0 T0 ε0 hT0 far0 (hd.trans_le (min_le_left _ _)) hza)
        (hnot c1 T1 ε1 hT1 far1 (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hzb), hgw⟩)
    (by
      intro t ht
      rw [← himg]
      refine mem_image_of_mem g (hc2 _ ⟨mul_pos hT2.1 ht.1, ?_⟩)
      exact (mul_le_of_le_one_right hT2.1.le ht.2).trans hT2.2)
  rw [← himg, ← g.image_closure] at key
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 key
  have hm : 0 < min (ε / 2) 1 := lt_min (by positivity) one_pos
  refine ⟨T0 * min (ε / 2) 1, mul_pos hT0.1 hm, fun s hs => ?_⟩
  have ht : s / T0 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hT0.1.le, (div_le_iff₀' hT0.1).2 (hs.2.trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hT0.1.le))⟩
  have htε : s / T0 < ε := by
    have : s / T0 ≤ ε / 2 :=
      (div_le_iff₀' hT0.1).2 (hs.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hT0.1.le))
    linarith
  have := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact htε, ht⟩
  have h' : g (c0 (T0 * (s / T0))) ∈ g '' closure (connectedComponentIn Ω p) := this
  rw [mul_div_cancel₀ _ hT0.1.ne'] at h'
  exact (g.injective.mem_set_image).1 h'

end Base78

/-! ### The statement -/

open Base78 IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N1_1J

theorem base_of_place (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) (h1 : x.1 ∈ properCurves)
    (h2 : x.2 ∈ properCurves) (ho : orderedLifts (liftA x) (liftB x) x) (hI : goodTimes x I) (hpl : place e x I)
    (γ : Ray × Ray) (hγ : ∀ j : Bool, rayGood e x I j (rayOf γ j)) :
    ∃ A : Bool → ℚ × ℚ, Base (e.withArc A) x γ := by
  unfold rayGood at hγ
  choose y hl ha hfin hs hst hot hdis using hγ
  choose σ hσ hσi hσd using hs
  choose a haI hpa using ha
  have hfa : ∀ j, (aux e x γ j).finish = (pr x j).run (a j) := fun j => (hfin j).trans (hpa j)
  have hse : ∀ j, simpleFrom (aux e x γ j) (σ j) := fun j => ⟨hσ j, hσi j, hσd j⟩
  -- a time of the end is met by no other time
  have hsimple : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (aux e x γ j).run t = (aux e x γ j).run 1 → t = 1 :=
    fun j t ht h => (hse j).inj t ht 1 ⟨(hσ j).2.le, le_rfl⟩ h
  have hstart : ∀ j, (aux e x γ j).run 0 = pt (e.seed j) := hst
  have hfin1 : ∀ j, (aux e x γ j).run 1 = (pr x j).run (a j) := hfa
  have hprop : ∀ j, pr x j ∈ properCurves := by
    intro j
    cases j
    exacts [h1, h2]
  have ha0 : ∀ j, 0 < a j := fun j => (hI.1 j).1.trans (haI j).1
  have ha1 : ∀ j, a j < 1 := fun j => (haI j).2.trans (hI.1 j).2.2
  have haU : ∀ j, a j ∈ Icc (0 : ℝ) 1 := fun j => ⟨(ha0 j).le, (ha1 j).le⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the paths visit the pole at time one only
  have hpole : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (pr x j).run t = pole → t = 1 := by
    intro j t ht h
    obtain ⟨hs0, -, hd⟩ := hprop j
    by_contra hn
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0] at h
      exact OnePoint.coe_ne_infty 0 (hs0.symm.trans h)
    · exact disjoint_left.1 hd (mem_image_of_mem _ ⟨h0, lt_of_le_of_ne ht.2 hn⟩) (Or.inr h)
  have hne_pole : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t < 1 → (pr x j).run t ≠ pole :=
    fun j t ht h1 h => h1.ne (hpole j t ht h)
  -- good times are visited once
  have honce : ∀ j, ∀ b ∈ Ioo ((I j).1 : ℝ) (I j).2, ∀ t ∈ Icc (0 : ℝ) 1,
      (pr x j).run t = (pr x j).run b → t = b := by
    intro j b hb t ht h
    have hv : ∀ i, Function.update a j b i ∈ Ioo ((I i).1 : ℝ) (I i).2 := by
      intro i
      by_cases hij : i = j
      · subst hij
        rwa [Function.update_self]
      · rw [Function.update_of_ne hij]
        exact haI i
    have h2 := (hI.2 _ hv j).1
    rw [Function.update_self] at h2
    have : t ∈ (pr x j).times ((pr x j).run b) := ⟨ht, h⟩
    rw [h2] at this
    exact this
  have hD : ∀ j i : Bool, ∀ b ∈ Ioo ((I j).1 : ℝ) (I j).2, ∀ c ∈ Ioo ((I i).1 : ℝ) (I i).2, (i = j → b = c) →
      Disjoint ((pr x j).run '' Ico 0 b) ((pr x i).run '' Icc c 1) := by
    intro j i b hb c hc hbc
    set v := Function.update (Function.update a i c) j b with hv
    have hvj : v j = b := Function.update_self ..
    have hvi : v i = c := by
      by_cases hij : i = j
      · rw [hij, hvj]
        exact hbc hij
      · rw [hv, Function.update_of_ne hij, Function.update_self]
    have hvm : ∀ k, v k ∈ Ioo ((I k).1 : ℝ) (I k).2 := by
      intro k
      by_cases hkj : k = j
      · rw [hkj, hvj]
        exact hb
      by_cases hki : k = i
      · rw [hki, hvi]
        exact hc
      rw [hv, Function.update_of_ne hkj, Function.update_of_ne hki]
      exact haI k
    have := (hI.2 v hvm j).2 i
    rwa [hvj, hvi] at this
  have hpaths : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (pr x j).run t ∈ x.1.trace ∪ x.2.trace := by
    intro j t ht
    cases j
    exacts [Or.inl (mem_image_of_mem _ ht), Or.inr (mem_image_of_mem _ ht)]
  have hoff : ∀ j, ∀ z ∈ (aux e x γ j).trace, z ∈ x.1.trace ∪ x.2.trace → z = (aux e x γ j).finish := by
    intro j z hz hp
    by_contra hn
    exact disjoint_left.1 (hdis j) ⟨hz, hn⟩ hp
  have hin : ∀ j, ∀ z ∈ (aux e x γ j).trace, z ≠ (aux e x γ j).finish →
      z ∈ onSphere (win (Metric.ball (e.seed j) (e.radius j))) := by
    rintro j z ⟨t, ht, rfl⟩ hn
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, hstart]
      exact mem_image_of_mem pt (hpl.2.2 j).2.2.2.1
    rcases ht.2.eq_or_lt with h1' | h1'
    · exact absurd (by rw [h1']; rfl) hn
    exact hot j (mem_image_of_mem _ ⟨h0, h1'⟩)
  have haux_pole : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (aux e x γ j).run t ≠ pole := by
    intro j t ht h
    rcases ht.2.eq_or_lt with h1' | h1'
    · rw [h1', hfin1] at h
      exact hne_pole j _ (haU j) (ha1 j) h
    have hz : (aux e x γ j).run t ≠ (aux e x γ j).finish := fun hc =>
      h1'.ne (hsimple j t ht hc)
    obtain ⟨w, -, hw⟩ := hin j _ (mem_image_of_mem _ ht) hz
    exact OnePoint.coe_ne_infty w (hw.trans h)
  -- the meeting points of the two colours are apart
  have hfin_ne : ∀ j, (pr x j).run (a j) ∉ (pr x (!j)).run '' Icc (a (!j)) 1 := by
    intro j
    obtain ⟨b, hab, hb⟩ := exists_between (haI j).2
    have hd := hD j (!j) b ⟨(haI j).1.trans hab, hb⟩ (a (!j)) (haI _) (fun h => by cases j <;> cases h)
    exact disjoint_left.1 hd (mem_image_of_mem _ ⟨(ha0 j).le, hab⟩)
  have hauxd : ∀ j, Disjoint (aux e x γ j).trace (aux e x γ (!j)).trace := by
    intro j
    rw [disjoint_left]
    intro z hz hz'
    by_cases hp : z ∈ x.1.trace ∪ x.2.trace
    · have u := hoff j z hz hp
      have v := hoff (!j) z hz' hp
      refine hfin_ne j ⟨a (!j), ⟨le_rfl, (ha1 _).le⟩, ?_⟩
      rw [← hfa, ← hfa, ← u, ← v]
    · have u := hin j z hz (fun h => hp (by rw [h, hfa]; exact hpaths j _ (haU j)))
      have v := hin (!j) z hz' (fun h => hp (by rw [h, hfa]; exact hpaths _ _ (haU _)))
      obtain ⟨w, hw, rfl⟩ := u
      obtain ⟨w', hw', hww⟩ := v
      rw [OnePoint.coe_injective hww] at hw'
      cases j
      · exact disjoint_left.1 hpl.2.1 hw hw'
      · exact disjoint_left.1 hpl.2.1 hw' hw
  have harrive : ∀ j, arrive e x γ j = a j := by
    intro j
    have : {t | t ∈ unitInterval ∧ (pr x j).run t ∈ ({(aux e x γ j).finish} : Set Sph)} = {a j} := by
      ext t
      constructor
      · rintro ⟨ht, h⟩
        rw [mem_singleton_iff, hfa] at h
        exact honce j _ (haI j) t ht h
      · rintro rfl
        exact ⟨haU j, (hfa j).symm⟩
    unfold arrive Curve.firstTime
    rw [this, csInf_pair]
    exact min_eq_right (ha1 j).le
  -- the observed lines
  set f : Bool → ℝ → Sph := fun j s => (pr x j).run (a j + (1 - a j) * s) with hf
  set T : Bool → Curve := fun j => (pr x j).part (a j) 1 with hT
  have hfc : ∀ j, Continuous (f j) := fun j =>
    (run_cont _).comp (continuous_const.add (continuous_const.mul continuous_id))
  have hjoin : ∀ j, (aux e x γ j).finish = (T j).start := by
    intro j
    rw [hfa, hT]
    exact (part_start _ _ _).symm
  set F : Bool → ℝ → Sph := fun j => joinF (aux e x γ j) (T j) with hF
  have hFc : ∀ j, Continuous (F j) := fun j => continuous_joinF (hjoin j)
  have hline : ∀ j, line e x γ j = Curve.ofFun (F j) := by
    intro j
    unfold line
    rw [harrive]
    rfl
  have hψ : ∀ j, ∃ ψ, Clocked (f j) ψ := fun j => exists_clocked (hfc j).continuousOn
  choose ψ hψ using hψ
  have hφ : ∀ j, ∃ φ, Clocked (F j) φ := fun j => exists_clocked (hFc j).continuousOn
  choose φ hφ using hφ
  have hTrun : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (T j).run (ψ j s) = f j s := fun j s hs => (hψ j).run s hs
  have hrun : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, (line e x γ j).run (φ j u) = F j u := by
    intro j u hu
    rw [hline]
    exact (hφ j).run u hu
  have hF1 : ∀ j u, u ≤ 1 / 2 → F j u = (aux e x γ j).run (2 * u) := fun j u hu => if_pos hu
  have hF2 : ∀ j u, 1 / 2 < u → F j u = (T j).run (2 * u - 1) := fun j u hu => if_neg (not_le.2 hu)
  have htr : ∀ j, (line e x γ j).trace = (aux e x γ j).trace ∪ (pr x j).run '' Icc (a j) 1 := by
    intro j
    unfold line
    rw [harrive, IGBlueprint.Lib.N42_1JoinGeometry.trace_join (hjoin j),
      IGBlueprint.Lib.N15_1.trace_part _ (ha0 j).le (ha1 j).le le_rfl]
  have hfmem : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j + (1 - a j) * s ∈ Icc (0 : ℝ) 1 := by
    intro j s hs
    have h1' := ha1 j
    have h0' := ha0 j
    constructor
    · nlinarith [hs.1]
    · nlinarith [hs.2]
  have hψs : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ψ j s = r := fun j r hr => (hψ j).surj hr
  -- the region
  set K : Set Sph := (line e x γ false).trace ∪ (line e x γ true).trace with hK
  set U : Set Sph := connectedComponentIn Kᶜ (pt 0) with hU
  have hKj : ∀ j z, z ∈ K ↔ z ∈ (line e x γ j).trace ∨ z ∈ (line e x γ (!j)).trace := by
    intro j z
    cases j
    · exact Iff.rfl
    · exact Or.comm
  have hKc : IsClosed K := (isClosed_trace _).union (isClosed_trace _)
  have hbefore : ∀ j, (pr x j).run '' Ico 0 (a j) ⊆ Kᶜ := by
    rintro j z ⟨b, hb, rfl⟩ hz
    have hbU : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.le.trans (ha1 j).le⟩
    have hz' : (pr x j).run b ∈ (pr x j).run '' Ico 0 (a j) := mem_image_of_mem _ hb
    have nown : (pr x j).run b ∉ (pr x j).run '' Icc (a j) 1 :=
      disjoint_left.1 (hD j j _ (haI j) _ (haI j) fun _ => rfl) hz'
    have noth : (pr x j).run b ∉ (pr x (!j)).run '' Icc (a (!j)) 1 :=
      disjoint_left.1 (hD j (!j) _ (haI j) _ (haI _) (fun h => by cases j <;> cases h)) hz'
    rcases (hKj j _).1 hz with h | h
    · rw [htr] at h
      rcases h with h | h
      · have e1 := hoff j _ h (hpaths j b hbU)
        rw [hfa] at e1
        exact hb.2.ne (honce j _ (haI j) b hbU e1)
      · exact nown h
    · rw [htr] at h
      rcases h with h | h
      · have e1 := hoff (!j) _ h (hpaths j b hbU)
        rw [hfa] at e1
        exact noth ⟨a (!j), ⟨le_rfl, (ha1 _).le⟩, e1.symm⟩
      · exact noth h
  have hstart0 : ∀ j, (pr x j).run 0 = pt 0 := fun j => (hprop j).1
  have hbeforeU : ∀ j, (pr x j).run '' Ico 0 (a j) ⊆ U := by
    intro j
    exact (isPreconnected_Ico.image _ (run_cont _).continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, ha0 j⟩, hstart0 j⟩ (hbefore j)
  have hfinish : ∀ j, (line e x γ j).finish = pole := by
    intro j
    rw [hline, (hφ j).finish, hF2 j 1 (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact (part_finish _ _ _).trans (hprop j).2.1
  have htimes_pole : ∀ j, (line e x γ j).times pole = {1} := by
    intro j
    ext t
    constructor
    · rintro ⟨ht, h⟩
      obtain ⟨u, hu, rfl⟩ := (hφ j).surj ht
      rw [hrun j u hu] at h
      rcases le_or_gt u (1 / 2) with hu2 | hu2
      · rw [hF1 j u hu2] at h
        exact absurd h (haux_pole j _ ⟨by linarith [hu.1], by linarith⟩)
      · rw [hF2 j u hu2] at h
        obtain ⟨s, hs', hsu⟩ := hψs j (2 * u - 1) ⟨by linarith, by linarith [hu.2]⟩
        rw [← hsu, hTrun j s hs'] at h
        have h1' := hpole j _ (hfmem j s hs') h
        have hs1 : s = 1 := by
          have : (1 - a j) * (s - 1) = 0 := by linear_combination h1'
          rcases mul_eq_zero.1 this with h | h
          · linarith [ha1 j]
          · linarith
        rw [hs1, (hψ j).toClk.one] at hsu
        have : u = 1 := by linarith
        rw [this, (hφ j).toClk.one]
        rfl
    · rintro rfl
      exact ⟨h11, hfinish j⟩
  -- the receiver arcs
  have harc : ∀ j, ∃ q : ℚ × ℚ,
      (aux e x γ j).finish ∈ (line e x γ j).run '' Ioo (q.1 : ℝ) q.2 ∧
      Icc (q.1 : ℝ) q.2 ⊆ Ioo 0 1 ∧
      Disjoint ((line e x γ j).run '' Ioo (q.1 : ℝ) q.2) (line e x γ (!j)).trace ∧
      (∀ τ ∈ Ioo (q.1 : ℝ) q.2, (line e x γ j).times ((line e x γ j).run τ) = {τ}) ∧
      (line e x γ j).run '' Ioo (q.1 : ℝ) q.2 ⊆ frontier U := by
    intro j
    set b := a j with hb
    have hbI : b ∈ Ioo ((I j).1 : ℝ) (I j).2 := haI j
    have hbI1 := hbI.1
    have hbI2 := hbI.2
    have hI1 := (hI.1 j).1
    have hI2 := (hI.1 j).2.2
    set δ := ((I j).2 - b) / 2 with hδ
    set δ' := (b - (I j).1) / 2 with hδ'
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hδ'0 : 0 < δ' := by rw [hδ']; linarith
    have hb1 : b < 1 := ha1 j
    have hb0 : 0 < b := ha0 j
    set κ : ℝ := 1 - σ j with hκ
    have hσ0 : 0 < σ j := (hσ j).1
    have hκ0 : 0 < κ := by rw [hκ]; linarith [(hσ j).2]
    have hκ1 : κ < 1 := by rw [hκ]; linarith
    set c0 : ℝ → ℂ := fun s => value ((aux e x γ j).run (1 - κ * s)) with hc0
    set c1 : ℝ → ℂ := fun s => value ((pr x j).run (b + δ * s)) with hc1
    set c2 : ℝ → ℂ := fun s => value ((pr x j).run (b - δ' * s)) with hc2
    have m0' : ∀ s ∈ Icc (0 : ℝ) 1, 1 - κ * s ∈ Icc (σ j) 1 := by
      intro s hs
      have u : κ * s ≤ κ := mul_le_of_le_one_right hκ0.le hs.2
      have v : 0 ≤ κ * s := mul_nonneg hκ0.le hs.1
      exact ⟨by rw [hκ] at u ⊢; linarith, by linarith⟩
    have m0 : ∀ s ∈ Icc (0 : ℝ) 1, 1 - κ * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨hσ0.le.trans (m0' s hs).1, (m0' s hs).2⟩
    have m1 : ∀ s ∈ Icc (0 : ℝ) 1, b + δ * s ∈ Ioo ((I j).1 : ℝ) (I j).2 := by
      intro s hs
      have u : δ * s ≤ δ := mul_le_of_le_one_right hδ0.le hs.2
      have v : 0 ≤ δ * s := mul_nonneg hδ0.le hs.1
      exact ⟨by linarith, by rw [hδ] at u ⊢; linarith⟩
    have m2 : ∀ s ∈ Icc (0 : ℝ) 1, b - δ' * s ∈ Ioo ((I j).1 : ℝ) (I j).2 := by
      intro s hs
      have u : δ' * s ≤ δ' := mul_le_of_le_one_right hδ'0.le hs.2
      have v : 0 ≤ δ' * s := mul_nonneg hδ'0.le hs.1
      exact ⟨by rw [hδ'] at u ⊢; linarith, by linarith⟩
    have mU : ∀ t ∈ Ioo ((I j).1 : ℝ) (I j).2, t ∈ Icc (0 : ℝ) 1 ∧ t < 1 := fun t ht =>
      ⟨⟨(hI1.trans ht.1).le, (ht.2.trans hI2).le⟩, ht.2.trans hI2⟩
    have n0 : ∀ s ∈ Icc (0 : ℝ) 1, (aux e x γ j).run (1 - κ * s) ≠ pole := fun s hs => haux_pole j _ (m0 s hs)
    have n1 : ∀ s ∈ Icc (0 : ℝ) 1, (pr x j).run (b + δ * s) ≠ pole := fun s hs =>
      hne_pole j _ (mU _ (m1 s hs)).1 (mU _ (m1 s hs)).2
    have n2 : ∀ s ∈ Icc (0 : ℝ) 1, (pr x j).run (b - δ' * s) ≠ pole := fun s hs =>
      hne_pole j _ (mU _ (m2 s hs)).1 (mU _ (m2 s hs)).2
    have nb : (pr x j).run b ≠ pole := hne_pole j _ (haU j) hb1
    set z0 := value ((pr x j).run b) with hz0
    have pz0 : pt z0 = (pr x j).run b := pt_value nb
    have cc0 : ContinuousOn c0 (Icc 0 1) :=
      continuousOn_value ((run_cont _).comp (continuous_const.sub (continuous_const.mul continuous_id))) n0
    have cc1 : ContinuousOn c1 (Icc 0 1) :=
      continuousOn_value ((run_cont _).comp (continuous_const.add (continuous_const.mul continuous_id))) n1
    have cc2 : ContinuousOn c2 (Icc 0 1) :=
      continuousOn_value ((run_cont _).comp (continuous_const.sub (continuous_const.mul continuous_id))) n2
    have i0 : InjOn c0 (Icc 0 1) := by
      intro s hs t ht h
      have := (hse j).inj _ (m0 s hs) _ (m0' t ht) (value_inj (n0 s hs) (n0 t ht) h)
      exact mul_left_cancel₀ hκ0.ne' (by linarith)
    have i1 : InjOn c1 (Icc 0 1) := by
      intro s hs t ht h
      have := honce j _ (m1 t ht) _ (mU _ (m1 s hs)).1 (value_inj (n1 s hs) (n1 t ht) h)
      exact mul_left_cancel₀ hδ0.ne' (by linarith)
    have i2 : InjOn c2 (Icc 0 1) := by
      intro s hs t ht h
      have := honce j _ (m2 t ht) _ (mU _ (m2 s hs)).1 (value_inj (n2 s hs) (n2 t ht) h)
      exact mul_left_cancel₀ hδ'0.ne' (by linarith)
    have e0 : c0 0 = z0 := by
      show value ((aux e x γ j).run (1 - κ * 0)) = z0
      rw [mul_zero, sub_zero, hfin1]
    have e1 : c1 0 = z0 := by
      show value ((pr x j).run (b + δ * 0)) = z0
      rw [mul_zero, add_zero]
    have e2 : c2 0 = z0 := by
      show value ((pr x j).run (b - δ' * 0)) = z0
      rw [mul_zero, sub_zero]
    -- the auxiliary meets its path only at its end
    have haux_path : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo ((I j).1 : ℝ) (I j).2,
        (aux e x γ j).run (1 - κ * s) = (pr x j).run t → s = 0 ∧ t = b := by
      intro s hs t ht h
      have h3 := hoff j ((aux e x γ j).run (1 - κ * s)) (mem_image_of_mem _ (m0 s hs))
        (h ▸ hpaths j _ (mU t ht).1)
      have h4 := hsimple j _ (m0 s hs) h3
      refine ⟨(mul_eq_zero.1 (show κ * s = 0 by linarith)).resolve_left hκ0.ne', ?_⟩
      rw [h3, hfa] at h
      exact honce j b hbI t (mU t ht).1 h.symm
    have p01 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c0 s = c1 t → s = 0 ∧ t = 0 := by
      intro s hs t ht h
      obtain ⟨u, v⟩ := haux_path s hs _ (m1 t ht) (value_inj (n0 s hs) (n1 t ht) h)
      exact ⟨u, (mul_eq_zero.1 (show δ * t = 0 by linarith)).resolve_left hδ0.ne'⟩
    have p02 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c0 s = c2 t → s = 0 ∧ t = 0 := by
      intro s hs t ht h
      obtain ⟨u, v⟩ := haux_path s hs _ (m2 t ht) (value_inj (n0 s hs) (n2 t ht) h)
      exact ⟨u, (mul_eq_zero.1 (show δ' * t = 0 by linarith)).resolve_left hδ'0.ne'⟩
    have p12 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c1 s = c2 t → s = 0 ∧ t = 0 := by
      intro s hs t ht h
      have := honce j _ (m1 s hs) _ (mU _ (m2 t ht)).1 (value_inj (n1 s hs) (n2 t ht) h).symm
      have u : 0 ≤ δ * s := mul_nonneg hδ0.le hs.1
      have v : 0 ≤ δ' * t := mul_nonneg hδ'0.le ht.1
      exact ⟨(mul_eq_zero.1 (show δ * s = 0 by linarith)).resolve_left hδ0.ne',
        (mul_eq_zero.1 (show δ' * t = 0 by linarith)).resolve_left hδ'0.ne'⟩
    -- the finite complement of the two lines
    set Ω : Set ℂ := pt ⁻¹' Kᶜ with hΩ
    have hΩo : IsOpen Ω := hKc.isOpen_compl.preimage OnePoint.continuous_coe
    have pc2 : ∀ t ∈ Icc (0 : ℝ) 1, pt (c2 t) = (pr x j).run (b - δ' * t) := fun t ht => pt_value (n2 t ht)
    have c2U : ∀ t ∈ Ioc (0 : ℝ) 1, pt (c2 t) ∈ U := by
      intro t ht
      have htI := Ioc_subset_Icc_self ht
      rw [pc2 t htI]
      refine hbeforeU j (mem_image_of_mem _ ⟨(mU _ (m2 t htI)).1.1, ?_⟩)
      rw [← hb]
      linarith [mul_pos hδ'0 ht.1]
    have c2Ω : ∀ t ∈ Ioc (0 : ℝ) 1, c2 t ∈ Ω := fun t ht =>
      show pt (c2 t) ∈ Kᶜ from connectedComponentIn_subset _ _ (c2U t ht)
    have h1m : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
    set p := c2 1 with hp
    have c2comp : ∀ t ∈ Ioc (0 : ℝ) 1, c2 t ∈ connectedComponentIn Ω p := by
      intro t ht
      refine (isPreconnected_Ioc.image c2 (cc2.mono Ioc_subset_Icc_self)).subset_connectedComponentIn
        (mem_image_of_mem c2 h1m) ?_ (mem_image_of_mem c2 ht)
      rintro z ⟨s, hs, rfl⟩
      exact c2Ω s hs
    have compU : ∀ z ∈ closure (connectedComponentIn Ω p), pt z ∈ closure U := by
      intro z hz
      have hsub : pt '' connectedComponentIn Ω p ⊆ U := by
        have h3 : pt '' connectedComponentIn Ω p ⊆ connectedComponentIn Kᶜ (pt p) := by
          refine (isPreconnected_connectedComponentIn.image pt
            OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
            (mem_image_of_mem pt (mem_connectedComponentIn (c2Ω 1 h1m))) ?_
          rintro w ⟨v, hv, rfl⟩
          exact (connectedComponentIn_subset _ _ hv : v ∈ Ω)
        rwa [← connectedComponentIn_eq (c2U 1 h1m)] at h3
      exact closure_mono hsub (image_closure_subset_closure_image OnePoint.continuous_coe
        (mem_image_of_mem pt hz))
    -- away from the two first arms nothing of the lines is near the point
    set K' : Set Sph := (line e x γ (!j)).trace ∪ (pr x j).run '' Icc (b + δ) 1 ∪
      (aux e x γ j).run '' Icc 0 (σ j) with hK'
    have hK'c : IsClosed K' := ((isClosed_trace _).union (isCompact_Icc.image (run_cont _)).isClosed).union
      (isCompact_Icc.image (run_cont _)).isClosed
    have hbδ : b + δ ∈ Ioo ((I j).1 : ℝ) (I j).2 := by
      have := m1 1 h11
      rwa [mul_one] at this
    have hother : (pr x j).run b ∉ (line e x γ (!j)).trace := by
      intro h
      rw [htr] at h
      rcases h with h | h
      · have e3 := hoff (!j) _ h (hpaths j b (haU j))
        rw [hfa] at e3
        exact hfin_ne j ⟨a (!j), ⟨le_rfl, (ha1 _).le⟩, e3.symm⟩
      · exact hfin_ne j h
    have hz0K' : pt z0 ∉ K' := by
      rw [pz0]
      rintro ((h | ⟨t, ht, h⟩) | ⟨t, ht, h⟩)
      · exact hother h
      · have htU : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
        have := honce j b hbI t htU h
        linarith [ht.1]
      · have htU : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hσ j).2.le⟩
        have := hsimple j t htU (h.trans (hfin1 j).symm)
        linarith [ht.2, (hσ j).2]
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hK'c.isOpen_compl.preimage OnePoint.continuous_coe) z0 hz0K'
    have hnear : ∀ z, dist z z0 < ρ → z ∉ c0 '' Icc 0 1 → z ∉ c1 '' Icc 0 1 → z ∈ Ω := by
      intro z hz hz0' hz1' hzK
      have hz' : pt z ∉ K' := hball (Metric.mem_ball.2 hz)
      rcases (hKj j _).1 hzK with h | h
      · rw [htr] at h
        rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
        · rcases le_or_gt t (σ j) with h' | h'
          · exact hz' (Or.inr ⟨t, ⟨ht.1, h'⟩, h⟩)
          refine hz0' ⟨(1 - t) / κ, ⟨div_nonneg (by linarith [ht.2]) hκ0.le,
            (div_le_one hκ0).2 (by rw [hκ]; linarith)⟩, ?_⟩
          show value ((aux e x γ j).run (1 - κ * ((1 - t) / κ))) = z
          rw [mul_div_cancel₀ _ hκ0.ne', sub_sub_cancel, h]
          rfl
        · rcases le_or_gt t (b + δ) with h' | h'
          · have htb : b ≤ t := ht.1
            refine hz1' ⟨(t - b) / δ, ⟨div_nonneg (by linarith) hδ0.le, (div_le_one hδ0).2 (by linarith)⟩, ?_⟩
            show value ((pr x j).run (b + δ * ((t - b) / δ))) = z
            rw [mul_div_cancel₀ _ hδ0.ne', add_sub_cancel, h]
            rfl
          · exact hz' (Or.inl (Or.inr ⟨t, ⟨h'.le, ht.2⟩, h⟩))
      · exact hz' (Or.inl (Or.inl h))
    have hpΩ : p ∈ Ω := c2Ω 1 h1m
    obtain ⟨η0, hη0, near0⟩ := side' c0 c1 c2 cc0 cc1 cc2 i0 i1 i2 z0 e0 e1 e2 p01 p02 p12 Ω p hΩo hpΩ ρ hρ
      hnear c2comp
    obtain ⟨η1, hη1, near1⟩ := side' c1 c0 c2 cc1 cc0 cc2 i1 i0 i2 z0 e1 e0 e2
      (fun s hs t ht h => (p01 t ht s hs h.symm).symm) p12 p02 Ω p hΩo hpΩ ρ hρ
      (fun z hz u v => hnear z hz v u) c2comp
    -- the window of the clock of the join
    have h1b : 0 < 1 - b := by linarith
    set s1 := min (η1 * δ / (1 - b)) (min (δ / (1 - b)) (1 / 2)) with hs1
    have hs10 : 0 < s1 := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hs1h : s1 ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hs1U : s1 ∈ Icc (0 : ℝ) 1 := ⟨hs10.le, hs1h.trans (by norm_num)⟩
    have hs1a : (1 - b) * s1 ≤ η1 * δ := (le_div_iff₀' h1b).1 (min_le_left _ _)
    have hs1b : (1 - b) * s1 ≤ δ := (le_div_iff₀' h1b).1 ((min_le_right _ _).trans (min_le_left _ _))
    have hψ0 : ψ j 0 = 0 := (hψ j).toClk.zero
    have hψ1 : ψ j s1 ∈ Icc (0 : ℝ) 1 := (hψ j).maps hs1U
    have hf0 : f j 0 = (pr x j).run b := by
      show (pr x j).run (a j + (1 - a j) * 0) = _
      rw [mul_zero, add_zero]
    have hfs : ∀ s, f j s = (pr x j).run (b + (1 - b) * s) := fun s => rfl
    have hfb : ∀ s ∈ Icc (0 : ℝ) 1, f j s = (pr x j).run b → s = 0 := by
      intro s hs h
      have := honce j b hbI _ (hfmem j s hs) h
      exact (mul_eq_zero.1 (show (1 - b) * s = 0 by rw [hb] at this ⊢; linarith)).resolve_left h1b.ne'
    have hψpos : 0 < ψ j s1 := by
      refine lt_of_le_of_ne hψ1.1 fun h => hs10.ne' (hfb s1 hs1U ?_)
      rw [← hTrun j s1 hs1U, ← h, ← hψ0, hTrun j 0 h01, hf0]
    set um := max (max (1 / 4) (σ j / 2)) (1 / 2 - η0 * κ / 2) with hum
    set up := 1 / 2 + ψ j s1 / 2 with hup
    have um4 : 1 / 4 ≤ um := (le_max_left _ _).trans (le_max_left _ _)
    have umσ : σ j / 2 ≤ um := (le_max_right _ _).trans (le_max_left _ _)
    have umη : 1 / 2 - η0 * κ / 2 ≤ um := le_max_right _ _
    have um2 : um < 1 / 2 := max_lt (max_lt (by norm_num) (by linarith [(hσ j).2]))
      (by linarith [mul_pos hη0 hκ0])
    have up2 : 1 / 2 < up := by rw [hup]; linarith
    have up1 : up ≤ 1 := by rw [hup]; linarith [hψ1.2]
    have umU : um ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have upU : up ∈ Icc (0 : ℝ) 1 := ⟨by linarith, up1⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have JU : ∀ u ∈ Icc um up, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨umU.1.trans hu.1, hu.2.trans up1⟩
    -- beyond the junction
    have beyond : ∀ u ∈ Icc um up, 1 / 2 < u → ∃ s ∈ Icc (0 : ℝ) s1, ψ j s = 2 * u - 1 ∧ 0 < s ∧
        F j u = (pr x j).run (b + (1 - b) * s) ∧ b + (1 - b) * s ∈ Ioo ((I j).1 : ℝ) (I j).2 := by
      intro u hu hu2
      have h3 : 2 * u - 1 ∈ Icc (ψ j 0) (ψ j s1) := by
        rw [hψ0]
        have := hu.2
        rw [hup] at this
        exact ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc hs10.le
        ((hψ j).toClk.cont.mono (Icc_subset_Icc_right hs1U.2)) h3
      have hsU : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hs1U.2⟩
      have hs0 : 0 < s := by
        refine lt_of_le_of_ne hs.1 fun h => ?_
        rw [← h, hψ0] at hsu
        linarith
      refine ⟨s, hs, hsu, hs0, ?_, ?_⟩
      · rw [hF2 j u hu2, ← hsu, hTrun j s hsU, hfs]
      · have u1 : (1 - b) * s ≤ δ := (mul_le_mul_of_nonneg_left hs.2 h1b.le).trans hs1b
        have u0 : 0 ≤ (1 - b) * s := mul_nonneg h1b.le hs.1
        exact ⟨by linarith, by rw [hδ] at u1; linarith⟩
    -- the clock of the join is injective on the window
    have inj : ∀ u ∈ Icc um up, ∀ u' ∈ Icc (0 : ℝ) 1, F j u' = F j u → u' = u := by
      intro u hu u' hu' h
      have past : 1 / 2 < u' → ∃ s ∈ Icc (0 : ℝ) 1, ψ j s = 2 * u' - 1 ∧ F j u' = f j s := by
        intro h2'
        obtain ⟨s, hs, hsu⟩ := hψs j (2 * u' - 1) ⟨by linarith, by linarith [hu'.2]⟩
        exact ⟨s, hs, hsu, by rw [hF2 j u' h2', ← hsu, hTrun j s hs]⟩
      rcases le_or_gt u (1 / 2) with hu2 | hu2
      · have h2u : 2 * u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
        rcases le_or_gt u' (1 / 2) with hv | hv
        · rw [hF1 j u hu2, hF1 j u' hv] at h
          have := (hse j).inj (2 * u') ⟨by linarith [hu'.1], by linarith⟩ (2 * u)
            ⟨by linarith [hu.1], h2u.2⟩ h
          linarith
        · obtain ⟨s, hs, hsu, e3⟩ := past hv
          rw [e3, hF1 j u hu2, hfs] at h
          have h3 := hoff j ((aux e x γ j).run (2 * u)) (mem_image_of_mem _ h2u)
            (h ▸ hpaths j _ (hfmem j s hs))
          rw [h3, hfa, ← hb, ← hfs] at h
          have hs0 := hfb s hs h
          rw [hs0, hψ0] at hsu
          linarith
      · obtain ⟨s, hs, hsu, hs0, e3, hI3⟩ := beyond u hu hu2
        have hsU : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hs1U.2⟩
        rcases le_or_gt u' (1 / 2) with hv | hv
        · have h2u : 2 * u' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu'.1], by linarith⟩
          rw [e3, hF1 j u' hv] at h
          have h3 := hoff j ((aux e x γ j).run (2 * u')) (mem_image_of_mem _ h2u)
            (h ▸ hpaths j _ (mU _ hI3).1)
          rw [h3, hfa, ← hb] at h
          have := honce j _ hI3 b (haU j) h
          have : (1 - b) * s = 0 := by linarith
          exact absurd ((mul_eq_zero.1 this).resolve_left h1b.ne') hs0.ne'
        · obtain ⟨s', hs', hsu', e4⟩ := past hv
          rw [e4, e3, hfs] at h
          have := honce j _ hI3 _ (hfmem j s' hs') h
          have hss : s' = s := mul_left_cancel₀ h1b.ne' (by rw [← hb] at this; linarith)
          rw [hss, hsu] at hsu'
          linarith
    have hcl : ∀ u ∈ Icc um up, F j u ∈ closure U := by
      intro u hu
      rcases le_or_gt u (1 / 2) with hu2 | hu2
      · have hw : (1 - 2 * u) / κ ∈ Icc (0 : ℝ) η0 :=
          ⟨div_nonneg (by linarith) hκ0.le, (div_le_iff₀ hκ0).2 (by linarith [hu.1])⟩
        have h3 := compU _ (near0 _ hw)
        have h4 : pt (c0 ((1 - 2 * u) / κ)) = F j u := by
          rw [hF1 j u hu2]
          show pt (value ((aux e x γ j).run (1 - κ * ((1 - 2 * u) / κ)))) = _
          rw [mul_div_cancel₀ _ hκ0.ne', sub_sub_cancel]
          exact pt_value (haux_pole j _ ⟨by linarith [hu.1], by linarith⟩)
        rwa [h4] at h3
      · obtain ⟨s, hs, -, -, e3, hI3⟩ := beyond u hu hu2
        have hw : (1 - b) * s / δ ∈ Icc (0 : ℝ) η1 :=
          ⟨div_nonneg (mul_nonneg h1b.le hs.1) hδ0.le,
            (div_le_iff₀ hδ0).2 ((mul_le_mul_of_nonneg_left hs.2 h1b.le).trans hs1a)⟩
        have h3 := compU _ (near1 _ hw)
        have h4 : pt (c1 ((1 - b) * s / δ)) = F j u := by
          rw [e3]
          show pt (value ((pr x j).run (b + δ * ((1 - b) * s / δ)))) = _
          rw [mul_div_cancel₀ _ hδ0.ne']
          exact pt_value (hne_pole j _ (mU _ hI3).1 (mU _ hI3).2)
        rwa [h4] at h3
    -- the rational arc
    have hφc := (hφ j).toClk.cont
    have hφm := (hφ j).toClk.mono
    set θ := φ j (1 / 2) with hθ
    have JmU : um ∈ Icc um up := ⟨le_rfl, (um2.trans up2).le⟩
    have JpU : up ∈ Icc um up := ⟨(um2.trans up2).le, le_rfl⟩
    have lt1 : φ j um < θ := by
      refine lt_of_le_of_ne (hφm umU hhalf um2.le) fun h => um2.ne' ?_
      refine inj um JmU _ hhalf ?_
      rw [← hrun j _ hhalf, ← hrun j _ umU, ← hθ, ← h]
    have lt2 : θ < φ j up := by
      refine lt_of_le_of_ne (hφm hhalf upU up2.le) fun h => up2.ne ?_
      refine inj up JpU _ hhalf ?_
      rw [← hrun j _ hhalf, ← hrun j _ upU, ← hθ, h]
    have hθrun : (line e x γ j).run θ = (aux e x γ j).finish := by
      rw [hθ, hrun j _ hhalf, hF1 j _ le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      rfl
    set O : Set ℝ := Ioo (φ j um) (φ j up) ∩ (line e x γ j).run ⁻¹' (line e x γ (!j)).traceᶜ with hO
    have hOo : IsOpen O := isOpen_Ioo.inter ((isClosed_trace _).isOpen_compl.preimage (run_cont _))
    have hθO : θ ∈ O := by
      refine ⟨⟨lt1, lt2⟩, ?_⟩
      show (line e x γ j).run θ ∉ _
      rw [hθrun, hfa, ← hb]
      exact hother
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hOo θ hθO
    obtain ⟨q1, q1a, q1b⟩ := exists_rat_btwn (show θ - ε < θ by linarith)
    obtain ⟨q2, q2a, q2b⟩ := exists_rat_btwn (show θ < θ + ε by linarith)
    have qO : Icc (q1 : ℝ) q2 ⊆ O := by
      intro τ hτ
      refine hεO ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have pre : ∀ τ ∈ O, ∃ u ∈ Icc um up, φ j u = τ := by
      intro τ hτ
      exact intermediate_value_Icc (um2.trans up2).le (hφc.mono (fun u hu => JU u hu))
        (Ioo_subset_Icc_self hτ.1)
    refine ⟨(q1, q2), ⟨θ, ⟨q1b, q2a⟩, hθrun⟩, ?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have h3 := (qO hτ).1
      exact ⟨((hφ j).maps umU).1.trans_lt h3.1, h3.2.trans_le ((hφ j).maps upU).2⟩
    · rw [disjoint_left]
      rintro z ⟨τ, hτ, rfl⟩
      exact (qO (Ioo_subset_Icc_self hτ)).2
    · intro τ hτ
      have hτO := qO (Ioo_subset_Icc_self hτ)
      obtain ⟨u, hu, rfl⟩ := pre τ hτO
      ext t
      constructor
      · rintro ⟨ht, h⟩
        obtain ⟨u', hu', rfl⟩ := (hφ j).surj ht
        rw [hrun j u' hu', hrun j u (JU u hu)] at h
        rw [inj u hu u' hu' h]
        rfl
      · intro h
        rw [mem_singleton_iff] at h
        subst h
        exact ⟨(hφ j).maps (JU u hu), rfl⟩
    · rintro z ⟨τ, hτ, rfl⟩
      have hτO := qO (Ioo_subset_Icc_self hτ)
      have hmemK : (line e x γ j).run τ ∈ K := by
        refine (hKj j _).2 (Or.inl (mem_image_of_mem _ ?_))
        exact ⟨(((hφ j).maps umU).1.trans_lt hτO.1.1).le, (hτO.1.2.trans_le ((hφ j).maps upU).2).le⟩
      obtain ⟨u, hu, rfl⟩ := pre τ hτO
      refine ⟨?_, fun h => ?_⟩
      · rw [hrun j u (JU u hu)]
        exact hcl u hu
      · exact connectedComponentIn_subset _ _ (interior_subset h : _ ∈ U) hmemK
  choose A hAmem hAsub hAdis hAtimes hAfr using harc
  refine ⟨A, ?_⟩
  have key : x.1 ∈ properCurves ∧ x.2 ∈ properCurves ∧ orderedLifts (liftA x) (liftB x) x ∧
      e.side false ≠ e.side true ∧
      Disjoint (aux e x γ false).trace (aux e x γ true).trace ∧
      Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
        (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
      ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
        (∃ y, landsAt e x j (rayOf γ j) y ∧ (aux e x γ j).finish = pt ((lensOf e x j).project (y : ℂ))) ∧
        simpleEnd (aux e x γ j) ∧ (aux e x γ j).start = pt (e.seed j) ∧
        (aux e x γ j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
        e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
        (aux e x γ j).finish ∈ (pr x j).trace ∧
        Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) (x.1.trace ∪ x.2.trace) ∧
        (line e x γ j).finish = pole ∧ (line e x γ j).times pole = {1} ∧
        (pr x j).run '' Ico 0 (arrive e x γ j) ⊆ U ∧
        (aux e x γ j).finish ∈ (line e x γ j).run '' Ioo ((A j).1 : ℝ) (A j).2 ∧
        (∀ τ ∈ unitInterval, (pr x j).run τ ∈ (line e x γ j).run '' Ioo ((A j).1 : ℝ) (A j).2 → ∀ i : Bool,
          ((pr x j).part τ 1).trace ∩ (aux e x γ i).trace ⊆ {(aux e x γ i).finish}) ∧
        Icc ((A j).1 : ℝ) ((A j).2 : ℝ) ⊆ Ioo 0 1 ∧
        Disjoint ((line e x γ j).run '' Ioo ((A j).1 : ℝ) (A j).2) (line e x γ (!j)).trace ∧
        (∀ τ ∈ Ioo ((A j).1 : ℝ) (A j).2, (line e x γ j).times ((line e x γ j).run τ) = {τ}) ∧
        (line e x γ j).run '' Ioo ((A j).1 : ℝ) (A j).2 ⊆ frontier U := by
    refine ⟨h1, h2, ho, hpl.1, hauxd false, hpl.2.1, fun j => ?_⟩
    refine ⟨(hpl.2.2 j).1, (hpl.2.2 j).2.1, ⟨y j, hl j, hfin j⟩, ⟨σ j, hse j⟩, hst j, hot j, (hpl.2.2 j).2.2.2.1,
      ?_, hdis j, hfinish j, htimes_pole j, ?_, hAmem j, ?_, hAsub j, hAdis j, hAtimes j, hAfr j⟩
    · rw [hfa]
      exact mem_image_of_mem _ (haU j)
    · rw [harrive]
      exact hbeforeU j
    · intro τ hτ _ i z ⟨hz, hzi⟩
      refine hoff i z hzi ?_
      have hsub : ((pr x j).part τ 1).trace ⊆ (pr x j).trace := by
        rw [IGBlueprint.Lib.N15_1.trace_part _ hτ.1 hτ.2 le_rfl]
        exact image_mono (Icc_subset_Icc_left hτ.1)
      have h3 := hsub hz
      cases j
      exacts [Or.inl h3, Or.inr h3]
  exact key

#print axioms base_of_place

end IGBlueprint.E3
