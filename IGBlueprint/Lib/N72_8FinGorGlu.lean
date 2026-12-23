import IGBlueprint.Lib.N72_8FinGorDefs
import IGBlueprint.Lib.N59_1FinTrkLin
import IGBlueprint.Lib.N59_1FinAsm

/-!
# Node 72.8, `GoReal`: a walk and the curve which follows it

For a `Look` of the curve `X`: the landings of the walk are those of the curve (`Look.lands`), the readings of the walk are readings of the heights in the plane of the curve
(`Look.near`), and where the walk goes on along the line the curve does so too (`Look.line`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

/-- A piece of a simple curve on the real line is a line piece. -/
theorem line_part {X : Curve} (hX : X.Simple) {t p z z' : ℝ} (h0 : 0 ≤ t) (htp : t < p) (hp : p ≤ 1) (h : ∀ u ∈ Icc t p, ∃ y, X.run u = realPt y)
    (hz : X.run t = realPt z) (hz' : X.run p = realPt z') : X.part t p = linePiece z z' := by
  have hc : ContinuousOn (realAt X) (Icc t p) := realAt_cont h
  have hi : InjOn (realAt X) (Icc t p) := fun u hu u' hu' e => by
    obtain ⟨y, hy⟩ := h u hu
    obtain ⟨y', hy'⟩ := h u' hu'
    rw [realAt_of hy, realAt_of hy'] at e
    exact hX ⟨h0.trans hu.1, hu.2.trans hp⟩ ⟨h0.trans hu'.1, hu'.2.trans hp⟩ (by rw [hy, hy', e])
  rcases hc.strictMonoOn_of_injOn_Icc' htp.le hi with hm | hm
  · have := real_line (s := .right) hX h0 htp hp h fun u hu u' hu' e => by
      have := hm hu hu' e
      show (1 : ℝ) * _ < 1 * _
      linarith
    rwa [realAt_of hz, realAt_of hz'] at this
  · have := real_line (s := .left) hX h0 htp hp h fun u hu u' hu' e => by
      have := hm hu hu' e
      show (-1 : ℝ) * _ < -1 * _
      linarith
    rwa [realAt_of hz, realAt_of hz'] at this

variable {C : Set Sample} {k θ : ℝ} {ht : ℝ → ℝ} {W : Window} {g : Fld W} {X : Curve} {σ : Side} {t z : ℝ} {A : Curve} {b : Steps} {G : HField}
  {φ : ℂ → ℂ} {a : ℂ → ℝ} {o y ρ ε : ℝ} {κ : ℝ → ℝ}

namespace Look

variable (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ)
include L

omit L in
theorem mem_ball {w : ℝ} (hw : w ∈ Ioo (y - ρ) (y + ρ)) : (w : ℂ) ∈ ball (y : ℂ) ρ := by
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [hw.1, hw.2]

omit L in
theorem of_ball {w : ℝ} (hw : (w : ℂ) ∈ ball (y : ℂ) ρ) : w ∈ Ioo (y - ρ) (y + ρ) := by
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hw
  constructor <;> linarith [hw.1, hw.2]

/-- The map is real on the line. -/
theorem rl {w : ℝ} (hw : w ∈ Ioo (y - ρ) (y + ρ)) : φ w = ((φ w).re : ℂ) := by
  have h1 := L.cj w (mem_ball hw)
  rw [Complex.conj_ofReal] at h1
  exact (Complex.conj_eq_iff_re.1 h1.symm).symm

/-- The walk is on the line when the curve is. -/
theorem real_iff {s : ℝ} (hs : s ∈ Icc (o - ε) (o + ε)) : (A.run s ∈ half ↔ X.run (κ s) ∈ half) ∧
    ∀ w : ℝ, A.run s = realPt w → w ∈ Ioo (y - ρ) (y + ρ) ∧ X.run (κ s) = realPt (φ w).re := by
  obtain ⟨w, hw, h1, h2⟩ := L.run s hs
  have hre : ∀ w' : ℝ, A.run s = realPt w' → w' ∈ Ioo (y - ρ) (y + ρ) ∧ X.run (κ s) = realPt (φ w').re := fun w' h => by
    obtain rfl : w = w' := OnePoint.coe_injective (h1.symm.trans h)
    have h3 := of_ball hw
    exact ⟨h3, by rw [h2, L.rl h3]; rfl⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hre⟩
  · rw [h1] at h
    obtain ⟨w', hw', e⟩ := h
    obtain rfl : w' = w := OnePoint.coe_injective e
    rw [h2]; exact ⟨_, (L.up _ hw hw').1, rfl⟩
  · have h3 : A.run s ∈ closure half := L.sub ⟨s, Ioo_subset_Icc_self (L.time hs), rfl⟩
    rcases N7_3Fin.closed_cases h3 with h4 | h4 | ⟨w', h4⟩
    · exact h4
    · rw [h1] at h4; exact absurd h4 (OnePoint.coe_ne_infty _)
    · rw [(hre w' h4).2] at h; exact absurd h (N7_3Fin.realPt_not_half _)

theorem mo : o ∈ Icc (o - ε) (o + ε) := ⟨by linarith [L.tpos], by linarith [L.tpos]⟩

theorem oI : o ∈ Ioo (0 : ℝ) 1 := L.time L.mo

theorem tt : t ∈ Ioo (0 : ℝ) 1 := L.mid ▸ L.maps L.mo

/-- The clock takes all values between two of its values. -/
theorem surj {s s' τ : ℝ} (hs : s ∈ Icc (o - ε) (o + ε)) (hs' : s' ∈ Icc (o - ε) (o + ε)) (hss : s ≤ s') (h : τ ∈ Ioo (κ s) (κ s')) : ∃ r ∈ Ioo s s', κ r = τ := by
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc hss (L.clk.mono (Icc_subset_Icc hs.1 hs'.2)) ⟨h.1.le, h.2.le⟩
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun e' => ?_, lt_of_le_of_ne hr.2 fun e' => ?_⟩, e⟩
  · rw [← e, ← e'] at h; exact lt_irrefl _ h.1
  · rw [← e, e'] at h; exact lt_irrefl _ h.2

/-- **The landings of the walk are the landings of the curve.** -/
theorem lands (hX : X.Simple) {s : ℝ} (hs : s ∈ Ioc (o - ε) (o + ε)) : LandsAt A s ↔ LandsAt X (κ s) := by
  have hs' : s ∈ Icc (o - ε) (o + ε) := ⟨hs.1.le, hs.2⟩
  have hl : o - ε ∈ Icc (o - ε) (o + ε) := ⟨le_rfl, by linarith [L.tpos]⟩
  have h0 := L.time hs'
  have h1 := L.maps hs'
  rw [landsAt_iff L.simple h0.2.le, landsAt_iff hX h1.2.le]
  constructor
  · rintro ⟨c, hc, h⟩
    have hm : max c (o - ε) ∈ Icc (o - ε) (o + ε) := ⟨le_max_right _ _, (max_lt hc.2 hs.1).le.trans hs.2⟩
    refine ⟨κ (max c (o - ε)), ⟨(L.maps hm).1.le, L.incr hm hs' (max_lt hc.2 hs.1)⟩, fun τ hτ => ?_⟩
    obtain ⟨r, hr, rfl⟩ := L.surj hm hs' (max_lt hc.2 hs.1).le hτ
    exact (L.real_iff ⟨(le_max_right _ _).trans hr.1.le, hr.2.le.trans hs.2⟩).1.1 (h r ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩)
  · rintro ⟨c, hc, h⟩
    obtain ⟨τ, h3, h4⟩ := exists_between (max_lt hc.2 (L.incr hl hs' hs.1))
    obtain ⟨r, hr, rfl⟩ := L.surj hl hs' hs.1.le ⟨(le_max_right _ _).trans_lt h3, h4⟩
    have hrI : r ∈ Icc (o - ε) (o + ε) := ⟨hr.1.le, hr.2.le.trans hs.2⟩
    refine ⟨r, ⟨(L.time hrI).1.le, hr.2⟩, fun u hu => ?_⟩
    have huI : u ∈ Icc (o - ε) (o + ε) := ⟨hrI.1.trans hu.1.le, hu.2.le.trans hs.2⟩
    exact (L.real_iff huI).1.2 (h _ ⟨((le_max_left _ _).trans_lt h3).trans (L.incr hrI huI hu.1), L.incr huI hs' hu.2⟩)

/-- Real points of the curve are real points of the walk. -/
theorem back {s x : ℝ} (hs : s ∈ Icc (o - ε) (o + ε)) (h : X.run (κ s) = realPt x) : ∃ w : ℝ, A.run s = realPt w := by
  have h3 : A.run s ∈ closure half := L.sub ⟨s, Ioo_subset_Icc_self (L.time hs), rfl⟩
  rcases N7_3Fin.closed_cases h3 with h4 | h4 | ⟨w', h4⟩
  · have := (L.real_iff hs).1.1 h4; rw [h] at this; exact absurd this (N7_3Fin.realPt_not_half _)
  · obtain ⟨w, -, h1, -⟩ := L.run s hs
    rw [h1] at h4; exact absurd h4 (OnePoint.coe_ne_infty _)
  · exact ⟨w', h4⟩

/-- **Limits of landings.** -/
theorem acc (hX : X.Simple) : AccAt A o ↔ AccAt X t := by
  have hl : o - ε ∈ Icc (o - ε) (o + ε) := ⟨le_rfl, by linarith [L.tpos]⟩
  have hlo : o - ε < o := by linarith [L.tpos]
  constructor
  · intro h c hc
    obtain ⟨τ, h3, h4⟩ := exists_between (max_lt hc (L.mid ▸ L.incr hl L.mo hlo))
    obtain ⟨r, hr, rfl⟩ := L.surj hl L.mo hlo.le ⟨(le_max_right _ _).trans_lt h3, by rwa [L.mid]⟩
    obtain ⟨u, hu, h5, x, h6⟩ := h r hr.2
    have hrI : r ∈ Icc (o - ε) (o + ε) := ⟨hr.1.le, hr.2.le.trans L.mo.2⟩
    have huI : u ∈ Icc (o - ε) (o + ε) := ⟨hrI.1.trans hu.1.le, hu.2.le.trans L.mo.2⟩
    exact ⟨κ u, ⟨((le_max_left _ _).trans_lt h3).trans (L.incr hrI huI hu.1), L.mid ▸ L.incr huI L.mo hu.2⟩, (L.lands hX ⟨hr.1.trans hu.1, huI.2⟩).1 h5, _,
      ((L.real_iff huI).2 x h6).2⟩
  · intro h c hc
    have hm : max c (o - ε) ∈ Icc (o - ε) (o + ε) := ⟨le_max_right _ _, (max_lt hc hlo).le.trans L.mo.2⟩
    obtain ⟨τ, hτ, h5, x, h6⟩ := h (κ (max c (o - ε))) (L.mid ▸ L.incr hm L.mo (max_lt hc hlo))
    obtain ⟨r, hr, rfl⟩ := L.surj hm L.mo (max_lt hc hlo).le ⟨hτ.1, by rw [L.mid]; exact hτ.2⟩
    have hrI : r ∈ Icc (o - ε) (o + ε) := ⟨(le_max_right _ _).trans hr.1.le, hr.2.le.trans L.mo.2⟩
    exact ⟨r, ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩, (L.lands hX ⟨(le_max_right _ _).trans_lt hr.1, hrI.2⟩).2 h5, L.back hrI h6⟩

theorem my : y ∈ Ioo (y - ρ) (y + ρ) := ⟨by linarith [L.pos], by linarith [L.pos]⟩

theorem yz : (φ y).re = z := by rw [L.at_, Complex.ofReal_re]

/-- The map keeps the side. -/
theorem sd {w w' : ℝ} (hw : w ∈ Ioo (y - ρ) (y + ρ)) (hw' : w' ∈ Ioo (y - ρ) (y + ρ)) : 0 < σ.sign * (w - w') ↔ 0 < σ.sign * ((φ w).re - (φ w').re) := by
  have h1 := L.mono.lt_iff_lt hw hw'
  have h2 := L.mono.lt_iff_lt hw' hw
  cases σ <;> simp only [Side.sign]
  · constructor <;> intro h
    · have := h1.2 (by linarith); linarith
    · have := h1.1 (by linarith); linarith
  · constructor <;> intro h
    · have := h2.2 (by linarith); linarith
    · have := h2.1 (by linarith); linarith

theorem re_cont : ContinuousOn (fun w : ℝ => (φ w).re) (Ioo (y - ρ) (y + ρ)) :=
  Complex.continuous_re.comp_continuousOn (L.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ hw => mem_ball hw)

/-- **The readings in the plane of the curve.** -/
theorem near {P : ℝ → Prop} (h : Near b k θ σ y P) : ∀ᶠ x in 𝓝[{x : ℝ | 0 < σ.sign * (x - z)}] z, P (-1 + σ.sign * (ht x + θ * chi k) / lam k) := by
  have h1 : ∀ᶠ w : ℝ in 𝓝[{x : ℝ | 0 < σ.sign * (x - y)}] y, P (-1 + σ.sign * (ht (φ w).re + θ * chi k) / lam k) := by
    have h2 : ∀ᶠ w : ℝ in 𝓝[{x : ℝ | 0 < σ.sign * (x - y)}] y, b.value w = ht (φ w).re := by
      refine L.val.filter_mono (nhdsWithin_mono _ fun w hw e => ?_)
      rw [mem_singleton_iff.1 e] at hw
      have : (0 : ℝ) < σ.sign * (y - y) := hw
      rw [sub_self, mul_zero] at this; exact lt_irrefl _ this
    have h' : ∀ᶠ w : ℝ in 𝓝[{x : ℝ | 0 < σ.sign * (x - y)}] y, P (b.reading k θ σ w) := h
    filter_upwards [h', h2] with w h3 h4
    unfold Steps.reading at h3
    rwa [h4] at h3
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set d := min ε ρ / 2 with hd
  have hd0 : 0 < d := half_pos (lt_min hε L.pos)
  have hdε : d < ε := by have := min_le_left ε ρ; have := lt_min hε L.pos; linarith
  have hdρ : d < ρ := by have := min_le_right ε ρ; have := lt_min hε L.pos; linarith
  have hs2 : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]
  have hs1 : |σ.sign| = 1 := by cases σ <;> simp [Side.sign]
  set w₁ : ℝ := y + σ.sign * d with hw₁
  have hw₁I : w₁ ∈ Ioo (y - ρ) (y + ρ) := by
    have h3 : |σ.sign * d| < ρ := by rw [abs_mul, hs1, one_mul, abs_of_pos hd0]; exact hdρ
    rw [abs_lt] at h3
    constructor <;> linarith [h3.1, h3.2]
  have h3 : 0 < σ.sign * (w₁ - y) := by rw [hw₁, add_sub_cancel_left, ← mul_assoc, hs2, one_mul]; exact hd0
  have h4 := (L.sd hw₁I L.my).1 h3
  rw [L.yz] at h4
  have e1 : ∀ᶠ x in 𝓝 z, σ.sign * (x - z) < σ.sign * ((φ w₁).re - z) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.eventually (gt_mem_nhds (by simpa using h4))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e1] with x h5 h6
  have h5 : 0 < σ.sign * (x - z) := h5
  have hsub : uIcc y w₁ ⊆ Ioo (y - ρ) (y + ρ) := (convex_Ioo _ _).ordConnected.uIcc_subset L.my hw₁I
  obtain ⟨w, hw, e⟩ := intermediate_value_uIcc (L.re_cont.mono hsub) (show x ∈ uIcc ((φ y).re) ((φ w₁).re) by
    rw [L.yz, mem_uIcc]
    cases σ <;> simp only [Side.sign] at h5 h6
    · right; constructor <;> linarith
    · left; constructor <;> linarith)
  dsimp only at e
  have h7 : 0 < σ.sign * (w - y) := (L.sd (hsub hw) L.my).2 (by rw [e, L.yz]; exact h5)
  have h8 : dist w y < ε := by
    rw [Real.dist_eq]
    have h9 : |w - y| ≤ |w₁ - y| := by
      have := abs_sub_left_of_mem_uIcc hw
      rwa [abs_sub_comm, abs_sub_comm y] at this ⊢
    refine h9.trans_lt ?_
    rw [hw₁, add_sub_cancel_left, abs_mul, hs1, one_mul, abs_of_pos hd0]; exact hdε
  have := h2 ⟨h8, h7⟩
  dsimp only [mem_ofPred_eq] at this
  rwa [e] at this

/-- **Where the walk goes on along the line, the curve does so too.** -/
theorem line (hX : X.Simple) {y' : ℝ} (hy' : 0 < σ.sign * (y' - y)) {q : ℝ} (hq : q ∈ Ioc o 1) (h : A.part o q = linePiece y y') :
    ∃ x₀ : ℝ, 0 < σ.sign * (x₀ - z) ∧ ∀ x : ℝ, 0 < σ.sign * (x - z) → 0 ≤ σ.sign * (x₀ - x) → ∃ p ∈ Ioc t 1, X.part t p = linePiece z x := by
  obtain ⟨s₁, hs₁, hs₁'⟩ := exists_between (lt_min hq.1 (show o < o + ε by linarith [L.tpos]))
  have hreal : ∀ s ∈ Icc o q, ∃ w ∈ uIcc y y', A.run s = realPt w := fun s hs => by
    have h1 : A.run s ∈ (linePiece y y').trace := by
      rw [← h, N47_3Fin.trace_part A L.oI.1.le hq.1.le hq.2]; exact ⟨s, hs, rfl⟩
    rw [N62_7Fin.Slit.line_trace] at h1
    obtain ⟨w, hw, e⟩ := h1
    exact ⟨w, hw, e.symm⟩
  have hs₁q : s₁ < q := hs₁'.trans_le (min_le_left _ _)
  have hs₁ρ : s₁ < o + ε := hs₁'.trans_le (min_le_right _ _)
  have hI : ∀ s ∈ Icc o s₁, s ∈ Icc (o - ε) (o + ε) := fun s hs => ⟨L.mo.1.trans hs.1, hs.2.trans hs₁ρ.le⟩
  have hs₁I := hI s₁ ⟨hs₁.le, le_rfl⟩
  obtain ⟨w₁, hw₁, h1⟩ := hreal s₁ ⟨hs₁.le, hs₁q.le⟩
  obtain ⟨h2, h3⟩ := (L.real_iff hs₁I).2 w₁ h1
  have hne : w₁ ≠ y := fun e => hs₁.ne' (L.simple (Ioo_subset_Icc_self (L.time hs₁I)) (Ioo_subset_Icc_self L.oI) (by rw [h1, e, L.real]))
  have h4 : 0 < σ.sign * (w₁ - y) := by
    rw [mem_uIcc] at hw₁
    cases σ <;> simp only [Side.sign] at hy' ⊢
    · rcases hw₁ with h5 | h5
      · linarith [h5.1, h5.2]
      · have := lt_of_le_of_ne h5.2 hne; linarith
    · rcases hw₁ with h5 | h5
      · have := lt_of_le_of_ne h5.1 hne.symm; linarith
      · linarith [h5.1, h5.2]
  have h5 := (L.sd h2 L.my).1 h4
  rw [L.yz] at h5
  have hts : t < κ s₁ := L.mid ▸ L.incr L.mo hs₁I hs₁
  have hXr : ∀ τ ∈ Icc t (κ s₁), ∃ x, X.run τ = realPt x := fun τ hτ => by
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hs₁.le (L.clk.mono hI) (show τ ∈ Icc (κ o) (κ s₁) by rwa [L.mid])
    obtain ⟨w, -, h6⟩ := hreal r ⟨hr.1, hr.2.trans hs₁q.le⟩
    exact ⟨_, ((L.real_iff (hI r hr)).2 w h6).2⟩
  have hXt : X.run t = realPt z := by rw [← L.mid, ((L.real_iff L.mo).2 y L.real).2, L.yz]
  refine ⟨(φ w₁).re, h5, fun x hx hx' => ?_⟩
  have h6 := intermediate_value_uIcc (a := t) (b := κ s₁) (f := realAt X) (by rw [uIcc_of_le hts.le]; exact realAt_cont hXr)
  rw [uIcc_of_le hts.le, realAt_of hXt, realAt_of h3] at h6
  obtain ⟨p, hp, e⟩ := h6 (show x ∈ uIcc z (φ w₁).re by
    rw [mem_uIcc]
    cases σ <;> simp only [Side.sign] at hx hx'
    · right; constructor <;> linarith
    · left; constructor <;> linarith)
  have h7 : X.run p = realPt x := by obtain ⟨x', h8⟩ := hXr p hp; rw [h8, ← e, realAt_of h8]
  have h8 : t < p := lt_of_le_of_ne hp.1 fun e' => by
    have := N7_3Fin.realPt_inj (hXt.symm.trans (e' ▸ h7))
    rw [this, sub_self, mul_zero] at hx; exact lt_irrefl _ hx
  have hp1 : p ≤ 1 := hp.2.trans (L.maps hs₁I).2.le
  exact ⟨p, ⟨h8, hp1⟩, line_part hX L.tt.1.le h8 hp1 (fun u hu => hXr u ⟨hu.1, hu.2.trans hp.2⟩) hXt h7⟩

end Look

end IGBlueprint.Lib.N72_8Fin
