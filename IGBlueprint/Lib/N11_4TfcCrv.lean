import IGBlueprint.Lib.N11_4TfcPla

/-! # Node 11.4, the third gate: a flank with its arc of the circle

`kk c R s`: the path `c s` on `[0, 1]`, then the arc of the circle of radius `R` from its end to the point `± R`. Two such paths fit into `Pla` (`kk_pla`).
`arc_img`: the points of the arc. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.SphereRiemann (LocConn)

def arcx (a R : ℝ) (s : Side) (u : ℝ) : ℝ := (2 - u) * a + (u - 1) * (s.sign * R)
def arc (a R : ℝ) (s : Side) (u : ℝ) : ℂ := ⟨arcx a R s u, Real.sqrt (R ^ 2 - arcx a R s u ^ 2)⟩

def kk (c : Side → ℝ → ℂ) (R : ℝ) (s : Side) (u : ℝ) : ℂ := if u ≤ 1 then c s u else arc (c s 1).re R s u

/-- Two flanks in the plane. -/
structure Two (c : Side → ℝ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  cont : ∀ s, ContinuousOn (c s) (Icc 0 1)
  inj : ∀ s, InjOn (c s) (Icc 0 1)
  im : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (c s u).im
  zero : ∀ s, c s 0 = 0
  one : ∀ s, ‖c s 1‖ = R
  lt : ∀ s, ∀ u ∈ Ico (0 : ℝ) 1, ‖c s u‖ < R
  only : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, c .left u = c .right v → c .left u = 0
  order : (c .left 1).re < (c .right 1).re

section
variable {a R : ℝ} {s : Side}

theorem arcx_abs (ha : |a| ≤ R) {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 2) : |arcx a R s u| ≤ R := by
  have h := abs_le.1 ha
  have hR : 0 ≤ R := (abs_nonneg _).trans ha
  have h1 := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h.2)
  have h2 := mul_nonneg (sub_nonneg.2 hu.2) (by linarith [h.1] : 0 ≤ a + R)
  have h3 := mul_nonneg (sub_nonneg.2 hu.1) hR
  rw [abs_le]
  unfold arcx
  cases s <;> simp only [Side.sign] <;> constructor <;> nlinarith

theorem arcx_side (ha : |a| ≤ R) {u : ℝ} (hu : 1 ≤ u) : s.sign * a ≤ s.sign * arcx a R s u := by
  have h := abs_le.1 ha
  have h2 := mul_nonneg (sub_nonneg.2 hu) (by linarith [h.1] : 0 ≤ a + R)
  have h3 := mul_nonneg (sub_nonneg.2 hu) (by linarith [h.2] : 0 ≤ R - a)
  unfold arcx
  cases s <;> simp only [Side.sign] <;> nlinarith

theorem arc_norm (ha : |a| ≤ R) {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 2) : ‖arc a R s u‖ = R := by
  have hR : 0 ≤ R := (abs_nonneg _).trans ha
  have h := arcx_abs (s := s) ha hu
  have h1 : arcx a R s u ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : ‖arc a R s u‖ ^ 2 = R ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [arc]
    rw [Real.mul_self_sqrt (by linarith)]; ring
  exact (pow_left_inj₀ (norm_nonneg _) hR two_ne_zero).1 h2

theorem of_circle {z : ℂ} (hz : ‖z‖ = R) (hi : 0 ≤ z.im) : z.im = Real.sqrt (R ^ 2 - z.re ^ 2) := by
  have h : R ^ 2 = z.re * z.re + z.im * z.im := by rw [← hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [show R ^ 2 - z.re ^ 2 = z.im ^ 2 by rw [h]; ring, Real.sqrt_sq hi]

/-- **The points of the arc.** -/
theorem arc_img (ha : |a| ≤ R) : arc a R s '' Icc 1 2 = {z : ℂ | 0 ≤ z.im ∧ ‖z‖ = R ∧ s.sign * a ≤ s.sign * z.re} := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.sqrt_nonneg _, arc_norm ha hu, arcx_side ha hu.1⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 : |z.re| ≤ R := h2 ▸ Complex.abs_re_le_norm z
    have key : ∃ u ∈ Icc (1 : ℝ) 2, arcx a R s u = z.re := by
      have h5 := abs_le.1 h4
      have hc : ContinuousOn (arcx a R s) (Icc 1 2) := by unfold arcx; fun_prop
      have e1 : arcx a R s 1 = a := by unfold arcx; ring
      have e2 : arcx a R s 2 = s.sign * R := by unfold arcx; ring
      cases s
      · simp only [Side.sign] at h3 e2
        exact intermediate_value_Icc' one_le_two hc ⟨by rw [e2]; linarith, by rw [e1]; linarith⟩
      · simp only [Side.sign] at h3 e2
        exact intermediate_value_Icc one_le_two hc ⟨by rw [e1]; linarith, by rw [e2]; linarith⟩
    obtain ⟨u, hu, e⟩ := key
    refine ⟨u, hu, Complex.ext e ?_⟩
    show Real.sqrt (R ^ 2 - arcx a R s u ^ 2) = _
    rw [e]; exact (of_circle h2 h1).symm
end

namespace Two
variable {c : Side → ℝ → ℂ} {R : ℝ} (T : Two c R)
include T

theorem re_le (s : Side) : |(c s 1).re| ≤ R := T.one s ▸ Complex.abs_re_le_norm _

omit T in
theorem kk_low (s : Side) {u : ℝ} (hu : u ≤ 1) : kk c R s u = c s u := ite_eq_left hu

theorem arc_one (s : Side) : arc (c s 1).re R s 1 = c s 1 := by
  have h : arcx (c s 1).re R s 1 = (c s 1).re := by unfold arcx; ring
  refine Complex.ext h ?_
  show Real.sqrt (R ^ 2 - arcx (c s 1).re R s 1 ^ 2) = _
  rw [h]; exact (of_circle (T.one s) (T.im s 1 ⟨zero_le_one, le_rfl⟩)).symm

theorem kk_up (s : Side) {u : ℝ} (hu : 1 ≤ u) : kk c R s u = arc (c s 1).re R s u := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, kk_low s le_rfl, T.arc_one]
  · exact ite_eq_right (not_le.2 h)

theorem kk_img (s : Side) : kk c R s '' Icc 0 2 = c s '' Icc 0 1 ∪ arc (c s 1).re R s '' Icc 1 2 := by
  rw [← Icc_union_Icc_eq_Icc (zero_le_one' ℝ) one_le_two, image_union, image_congr fun u hu => kk_low s hu.2, image_congr fun u hu => T.kk_up s hu.1]

theorem kk_cont (s : Side) : ContinuousOn (kk c R s) (Icc 0 2) := by
  have h1 : ContinuousOn (kk c R s) (Icc 0 1) := (T.cont s).congr fun u hu => kk_low s hu.2
  have h2 : ContinuousOn (kk c R s) (Icc 1 2) := by
    refine ContinuousOn.congr (f := arc (c s 1).re R s) (Continuous.continuousOn ?_) fun u hu => T.kk_up s hu.1
    have : arc (c s 1).re R s = fun u => ((arcx (c s 1).re R s u : ℝ) : ℂ) + ((Real.sqrt (R ^ 2 - arcx (c s 1).re R s u ^ 2) : ℝ) : ℂ) * Complex.I := by
      funext u; exact (Complex.re_add_im (arc (c s 1).re R s u)).symm
    rw [this]; unfold arcx; fun_prop
  rw [← Icc_union_Icc_eq_Icc (zero_le_one' ℝ) one_le_two]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

theorem kk_norm (s : Side) {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 2) : ‖kk c R s u‖ = R := by rw [T.kk_up s hu.1]; exact arc_norm (T.re_le s) hu

theorem kk_lt (s : Side) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : ‖kk c R s u‖ < R := by rw [kk_low s hu.2.le]; exact T.lt s u hu

theorem kk_inj (s : Side) : ∀ u ∈ Icc (0 : ℝ) 2, ∀ v ∈ Icc (0 : ℝ) 2, ∀ w ∈ Icc u v, kk c R s u = kk c R s v → kk c R s w = kk c R s u := by
  intro u hu v hv w hw e
  rcases le_or_gt v 1 with h | h
  · have hu1 := hw.1.trans (hw.2.trans h)
    rw [kk_low s hu1, kk_low s h] at e
    have := T.inj s ⟨hu.1, hu1⟩ ⟨hv.1, h⟩ e
    subst this
    rw [le_antisymm hw.2 hw.1]
  · rcases lt_or_ge u 1 with h1 | h1
    · exact absurd (T.kk_norm s ⟨h.le, hv.2⟩) (e ▸ T.kk_lt s ⟨hu.1, h1⟩).ne
    · rw [T.kk_up s h1, T.kk_up s h.le] at e
      rw [T.kk_up s h1, T.kk_up s (h1.trans hw.1)]
      have e1 : arcx (c s 1).re R s u = arcx (c s 1).re R s v := congrArg Complex.re e
      have e2 : arcx (c s 1).re R s w = arcx (c s 1).re R s u := by
        unfold arcx at e1 ⊢
        have e3 : (u - v) * (s.sign * R - (c s 1).re) = 0 := by linear_combination e1
        rcases mul_eq_zero.1 e3 with h | h
        · have : w = u := by linarith [hw.1, hw.2]
          rw [this]
        · have : s.sign * R = (c s 1).re := by linarith
          rw [this]; ring
      unfold arc; rw [e2]

theorem kk_only : ∀ u ∈ Icc (0 : ℝ) 2, ∀ v ∈ Icc (0 : ℝ) 2, kk c R .left u = kk c R .right v → kk c R .left u = 0 := by
  intro u hu v hv e
  rcases lt_or_ge u 1 with h | h <;> rcases lt_or_ge v 1 with h' | h'
  · rw [kk_low _ h.le, kk_low _ h'.le] at e
    rw [kk_low _ h.le]
    exact T.only u ⟨hu.1, h.le⟩ v ⟨hv.1, h'.le⟩ e
  · exact absurd (T.kk_norm .right ⟨h', hv.2⟩) (e ▸ T.kk_lt .left ⟨hu.1, h⟩).ne
  · exact absurd (T.kk_norm .left ⟨h, hu.2⟩) (e ▸ T.kk_lt .right ⟨hv.1, h'⟩).ne
  · exfalso
    rw [T.kk_up _ h, T.kk_up _ h'] at e
    have e1 : arcx (c .left 1).re R .left u = arcx (c .right 1).re R .right v := congrArg Complex.re e
    have h1 := arcx_side (s := .left) (T.re_le .left) h
    have h2 := arcx_side (s := .right) (T.re_le .right) h'
    simp only [Side.sign] at h1 h2
    linarith [T.order]

/-- **The plane domain of two flanks.** -/
theorem kk_pla {N : Set ℂ} {τ : Side → ℝ} {b : ℂ} (closed : IsClosed N) (conn : IsPreconnected N) (loc : LocConn (pt '' N)) (im : ∀ z ∈ N, 0 ≤ z.im)
    (near : ∀ z ∈ N, ‖z‖ < R) (zero : (0 : ℂ) ∈ N) (τm : ∀ s, τ s ∈ Ioo (0 : ℝ) 1) (off : ∀ s, ∀ u ∈ Icc (τ s) 1, c s u ∉ N) (bim : 0 < b.im)
    (bn : R < ‖b‖) : Pla N (kk c R) τ R b where
  pos := T.pos
  closed := closed
  conn := conn
  loc := loc
  im := im
  near := near
  zero := zero
  kc := T.kk_cont
  ki := T.kk_inj
  kim s u hu := by
    rcases le_total u 1 with h | h
    · rw [kk_low s h]; exact T.im s u ⟨hu.1, h⟩
    · rw [T.kk_up s h]; exact Real.sqrt_nonneg _
  k0 s := by rw [kk_low s zero_le_one, T.zero]
  k2 s := by
    have h : arcx (c s 1).re R s 2 = s.sign * R := by unfold arcx; ring
    rw [T.kk_up s one_le_two]
    refine Complex.ext (h.trans (Complex.ofReal_re _).symm) ?_
    show Real.sqrt (R ^ 2 - arcx (c s 1).re R s 2 ^ 2) = _
    have : (s.sign * R) ^ 2 = R ^ 2 := by cases s <;> simp [Side.sign]
    rw [h, this, sub_self, Real.sqrt_zero, Complex.ofReal_im]
  kn s u hu := by
    rcases lt_or_ge u 1 with h | h
    · exact (T.kk_lt s ⟨hu.1, h⟩).le
    · exact (T.kk_norm s ⟨h, hu.2⟩).le
  ke s u hu := T.kk_norm s hu
  only := T.kk_only
  τm := τm
  off s u hu := by
    rcases le_total u 1 with h | h
    · rw [kk_low s h]; exact off s u ⟨hu.1, h⟩
    · exact fun k => absurd (near _ k) (T.kk_norm s ⟨h, hu.2⟩).not_lt
  bim := bim
  bn := bn

end Two
end IGBlueprint.Lib.N11_4Tfc
