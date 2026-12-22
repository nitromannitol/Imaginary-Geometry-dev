import IGBlueprint.Lib.N28_2P8c
import IGBlueprint.Lib.N28_2P8a

/-!
# Node 40.3: the arc ahead of a contact, without later contacts

`ahead_det`: like `N28_2P8.ahead_of`, but nothing is assumed about later contacts. Instead the closed curve between the contact
time `y` and the time `τ` separates the past from the future, as it does for every ray in the plane.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P8c
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N28_2P7 (Kd Seat lands_seat cont_lift cell_off isCompact_Kd zero_mem_Kd Kd_subset_closure)

/-- The closed curve of the passage from `y` to `τ` separates the past from the future. -/
def Sep (a : Passage) (y τ : ℝ) : Prop :=
  Disjoint (a.earlier τ) (outer (a.pos '' Icc y τ)) ∧ ∀ s, τ < s → a.pos s ∈ closure (outer (a.pos '' Icc y τ))

/-- **The arc ahead of a contact.** -/
theorem ahead_det {a : Passage} {u t S τ y : ℝ} (pa : IsPath a) (hP : PastLoop a u t S) (hτ : τ ∈ Ico t S)
    (hy : y ∈ Ico u t) (hyτ : a.pos y = a.pos τ)
    (hgap : t < τ → (∃ m ∈ Ico t τ, ∀ v ∈ Ioo m τ, a.pos v ∉ a.pos '' Icc u t) ∧ Sep a y τ)
    {D : Set ℂ} {u₀ : ℂ} {N : Nest} (hN : N.valid) {e : Side}
    {χ : ℂ → ℂ} (hL : Lands D (a.earlier τ) u₀ N e a.pos τ χ) :
    Ahead D (a.earlier τ) u₀ N e a.pos τ χ a.pos y := by
  have hut := hP.loop.lt
  refine ⟨hL.holo, hL.bij, hL.base, hL.cont, hL.inj, hL.maps, hL.wall, hL.back, ?_⟩
  obtain ⟨m, hum, hmτ⟩ : ∃ m, u ≤ m ∧ m < τ := ⟨u, le_rfl, hut.trans_le hτ.1⟩
  obtain ⟨R, hR, hseat⟩ := lands_seat hN hL (loop_contAt pa hP hτ)
  have hs := hseat R hR le_rfl
  obtain ⟨m₀, hm₀, hread, δ, hδ, hopp⟩ := seat_own pa hP hτ hs hum hmτ
  obtain ⟨d, hyd, hdt⟩ := exists_between hy.2
  -- a small half-disc, on which the base is near the contact
  have hnear := loop_near pa hP hτ hy hyτ hyd hm₀.2
  have hcont : Tendsto χ (𝓝[Kd R] 0) (𝓝 (a.pos τ)) := by
    have := hs.cont 0 (zero_mem_Kd hR)
    rw [ContinuousWithinAt, hs.zero] at this; exact this
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.eventually hnear)
  set r := min (min R δ) (ρ / 2) with hr'
  have r0 : 0 < r := lt_min (lt_min hR hδ) (by positivity)
  have rR : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have rδ : r ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have rρ : r < ρ := (min_le_right _ _).trans_lt (by linarith)
  -- the side `e` of the base is on the loop, at times up to `d`
  have hside : ∀ x ∈ Icc (0 : ℝ) r, χ ((e.sign * x : ℝ) : ℂ) ∈ a.pos '' Icc u d := fun x hx => by
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Complex.ofReal_zero, hs.zero, ← hyτ]
      exact ⟨y, ⟨hy.1, hyd.le⟩, rfl⟩
    have h1 : |e.sign * x| ≤ r := by rw [sign_abs, abs_of_pos h0]; exact hx.2
    have h2 : ((e.sign * x : ℝ) : ℂ) ∈ Kd R := Seat.real_mem (h1.trans rR)
    have h3 : ((e.sign * x : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact h1.trans_lt rρ
    rcases hball ⟨h3, h2⟩ (seat_base pa hP hτ hL.enters hs (h1.trans rR)) with h4 | ⟨s, hs1, h4⟩
    · exact h4
    · exfalso
      have h5 : ∃ x' : ℝ, |x'| ≤ R ∧ 0 ≤ e.opp.sign * x' ∧ χ x' = a.pos s := by
        rcases hs1.2.eq_or_lt with h6 | h6
        · exact ⟨0, by rw [abs_zero]; exact hR.le, by rw [mul_zero], by rw [h6, Complex.ofReal_zero, hs.zero]⟩
        · obtain ⟨x', h7, h8, h9⟩ := hread s ⟨hs1.1, h6⟩
          exact ⟨x', h7, h8.le, h9⟩
      obtain ⟨x', h6, h7, h8⟩ := h5
      have h9 := Complex.ofReal_injective (hs.inj (Seat.real_mem h6) h2 (h8.trans h4))
      rw [h9, opp_sign, neg_mul, sign_sign] at h7
      linarith
  -- the loop time along the side `e`
  have hid : InjOn a.pos (Icc u d) := hP.loop.inj.mono (Icc_subset_Ico_right hdt)
  have hcd : ContinuousOn a.pos (Icc u d) :=
    (loop_cont pa hP).mono (Icc_subset_Icc_right (hdt.le.trans hP.lt.le))
  have hside' := hside
  choose! T hT hTe using hside
  have hTc : ContinuousOn T (Icc 0 r) := by
    refine read_cont isCompact_Icc hcd hid (fun x hx => hT x hx) ?_
    have h2 : ContinuousOn (fun x : ℝ => χ ((e.sign * x : ℝ) : ℂ)) (Icc 0 r) :=
      hs.cont.comp (by fun_prop) fun x hx => Seat.real_mem (by
        rw [sign_abs, abs_of_nonneg hx.1]; exact hx.2.trans rR)
    exact h2.congr fun x hx => hTe x hx
  have hT0 : T 0 = y := by
    refine hid (hT 0 ⟨le_rfl, r0.le⟩) ⟨hy.1, hyd.le⟩ ?_
    rw [hTe 0 ⟨le_rfl, r0.le⟩, mul_zero, Complex.ofReal_zero, hs.zero, hyτ]
  have hTi : ∀ x ∈ Icc (0 : ℝ) r, T x = y → x = 0 := fun x hx h => by
    have h2 := hTe x hx
    rw [h, hyτ, ← hs.zero] at h2
    have h3 := hs.inj (zero_mem_Kd hR) (Seat.real_mem (by rw [sign_abs, abs_of_nonneg hx.1]; exact hx.2.trans rR)) h2
    have h4 : e.sign * x = 0 := by exact_mod_cast h3.symm
    have := sign_sign e x
    rw [h4, mul_zero] at this; exact this.symm
  have hrI : r ∈ Icc (0 : ℝ) r := ⟨r0.le, le_rfl⟩
  have hyy : y < T r := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun h => r0.ne' (hTi r hrI h.symm)
    have hTlt : ∀ x ∈ Ioc (0 : ℝ) r, T x < y := fun x hx => by
      by_contra h1
      obtain ⟨x', hx', h2⟩ := intermediate_value_Icc' hx.2 (hTc.mono (Icc_subset_Icc_left hx.1.le)) ⟨hlt.le, not_lt.1 h1⟩
      have := hTi x' ⟨hx.1.le.trans hx'.1, hx'.2⟩ h2
      linarith [hx.1, hx'.1]
    have hτt : t < τ := by
      refine lt_of_le_of_ne hτ.1 fun h => ?_
      have h1 : y = u := hP.loop.inj hy ⟨le_rfl, hut⟩ (hyτ.trans (h ▸ hP.loop.base.symm))
      linarith [hTlt r ⟨r0, le_rfl⟩, (hT r hrI).1]
    obtain ⟨⟨m', hm', hoff⟩, hd1, hd2⟩ := hgap hτt
    have huy : u < y := (hP.order τ ⟨hτt, hτ.2.le⟩ τ ⟨hτt, hτ.2.le⟩ y (Ico_subset_Icc_self hy) y
      (Ico_subset_Icc_self hy) hyτ.symm hyτ.symm).1
    have hJc : IsClosed (a.pos '' Icc y τ) := (isCompact_Icc.image_of_continuousOn
      ((loop_cont pa hP).mono (Icc_subset_Icc hy.1 hτ.2.le))).isClosed
    -- the cell is outside the closed curve
    have hsub : a.pos '' Icc y τ ⊆ a.earlier τ :=
      (image_mono (show Icc y τ ⊆ a.I ∩ Iic τ from fun s hs =>
        ⟨loop_memI pa hP ⟨hy.1.trans hs.1, hs.2.trans hτ.2.le⟩, hs.2⟩)).trans subset_closure
    have hcell : cellOf D (a.earlier τ) u₀ ⊆ outer (a.pos '' Icc y τ) := by
      obtain ⟨v, h1, h2⟩ := (hL.enters.and_eventually (Ioc_mem_nhdsGT hτ.2)).exists
      have hoff : cellOf D (a.earlier τ) u₀ ⊆ (a.pos '' Icc y τ)ᶜ := fun z hz h => cell_off hz (hsub h)
      exact sub_outer isPreconnected_connectedComponentIn hoff h1 (mem_outer hJc (hd2 v h2.1) (hoff h1))
    have hbase : ∀ x ∈ Icc (0 : ℝ) r, a.pos (T x) ∈ closure (outer (a.pos '' Icc y τ)) := fun x hx => by
      rw [hTe x hx]
      have h0 : |e.sign * x| ≤ R := by rw [sign_abs, abs_of_nonneg hx.1]; exact hx.2.trans rR
      have h1 : ball (0 : ℂ) R ∩ {z : ℂ | 0 < z.im} ⊆ Kd R := fun z hz => ⟨(mem_ball_zero_iff.1 hz.1).le, hz.2.le⟩
      have h2 : ((e.sign * x : ℝ) : ℂ) ∈ Kd R := Seat.real_mem h0
      have h3 := (hs.cont _ h2).mono h1
      refine closure_mono ?_ (h3.mem_closure_image (Kd_subset_closure hR h2))
      rintro _ ⟨z, hz, rfl⟩
      exact hcell (hs.cell z (h1 hz) hz.2)
    -- a point of the base near the contact is off the closed curve
    have hfar : a.pos τ ∉ a.pos '' Icc t m' := by
      rintro ⟨s, hs1, hs2⟩
      have := hP.inj ⟨hs1.1, hs1.2.trans (hm'.2.le.trans hτ.2.le)⟩ ⟨hτ.1, hτ.2.le⟩ hs2
      exact absurd (this ▸ hs1.2) (not_le.2 hm'.2)
    have hfc : IsClosed (a.pos '' Icc t m') := (isCompact_Icc.image_of_continuousOn
      ((loop_cont pa hP).mono (Icc_subset_Icc hut.le (hm'.2.le.trans hτ.2.le)))).isClosed
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), (u < T x ∧ a.pos (T x) ∉ a.pos '' Icc t m') ∧ x ∈ Ioc 0 r := by
      have h1 : Tendsto T (𝓝[>] 0) (𝓝 y) := by
        have := (hTc 0 ⟨le_rfl, r0.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT r0))
        rwa [hT0] at this
      have h2 : Tendsto (fun x => a.pos (T x)) (𝓝[>] 0) (𝓝 (a.pos τ)) := by
        rw [← hyτ]
        exact (N28_2Fin.localArc_cont (pa.arc y (loop_memI pa hP ⟨hy.1, hy.2.le.trans hP.lt.le⟩))).tendsto.comp h1
      exact ((h1.eventually (eventually_gt_nhds huy)).and (h2.eventually (hfc.isOpen_compl.mem_nhds hfar))).and
        (Ioc_mem_nhdsGT r0)
    obtain ⟨x, ⟨h1, h2⟩, hx⟩ := hev.exists
    have hx' : x ∈ Icc (0 : ℝ) r := Ioc_subset_Icc_self hx
    have hTy := hTlt x hx
    have hTt : T x ∈ Ico u t := ⟨h1.le, hTy.trans hy.2⟩
    have h3 : a.pos (T x) ∉ a.pos '' Icc y τ := by
      rintro ⟨s, hs1, hs2⟩
      rcases lt_or_ge s t with h4 | h4
      · have := hP.loop.inj ⟨hy.1.trans hs1.1, h4⟩ hTt hs2
        linarith [hs1.1]
      rcases le_or_gt s m' with h5 | h5
      · exact h2 ⟨s, ⟨h4, h5⟩, hs2⟩
      rcases hs1.2.eq_or_lt with h6 | h6
      · have := hP.loop.inj hy hTt (hyτ.trans (h6 ▸ hs2))
        linarith
      · exact hoff s ⟨h5, h6⟩ (hs2 ▸ ⟨T x, Ico_subset_Icc_self hTt, rfl⟩)
    refine disjoint_left.1 hd1 ?_ (mem_outer hJc (hbase x hx') h3)
    exact subset_closure ⟨T x, ⟨loop_memI pa hP ⟨h1.le, by linarith [hTt.2, hP.lt]⟩, by
      show T x ≤ τ; linarith [hTt.2, hτ.1]⟩, rfl⟩
  set y' := T r with hy'd
  have hy' : y' ∈ Icc u t := ⟨(hT r hrI).1, (hT r hrI).2.trans hdt.le⟩
  have hT1 : T r = y' := rfl
  have hx1 : r ∈ Ioc (0 : ℝ) r := ⟨r0, le_rfl⟩
  have hsub : Icc (0 : ℝ) r ⊆ Icc 0 r := subset_rfl
  -- the inverse
  have hinv : ∀ q ∈ Icc y y', ∃ x ∈ Icc (0 : ℝ) r, T x = q := fun q hq =>
    intermediate_value_Icc hx1.1.le hTc (by rw [hT0, hT1]; exact hq)
  choose! g hg hgT using hinv
  have hval : ∀ q ∈ Icc y y', χ ((e.sign * g q : ℝ) : ℂ) = a.pos q := fun q hq => by
    rw [← hTe _ (hsub (hg q hq)), hgT q hq]
  have hmem : ∀ q ∈ Icc y y', ((e.sign * g q : ℝ) : ℂ) ∈ Kd R := fun q hq => Seat.real_mem (by
    rw [sign_abs, abs_of_nonneg (hg q hq).1]; exact (hsub (hg q hq)).2.trans rR)
  have hgc : ContinuousOn (fun q => ((e.sign * g q : ℝ) : ℂ)) (Icc y y') := by
    refine cont_lift (isCompact_Kd R) hs.cont hs.inj hmem ?_
    refine ((loop_cont pa hP).mono (Icc_subset_Icc hy.1 (hy'.2.trans hP.lt.le))).congr fun q hq => hval q hq
  have hyI : y ∈ Icc y y' := ⟨le_rfl, hyy.le⟩
  have hg0 : ((e.sign * g y : ℝ) : ℂ) = 0 := by
    refine hs.inj (hmem y hyI) (zero_mem_Kd hR) ?_
    rw [hval y hyI, hyτ, hs.zero]
  refine ⟨fun q => e.sign * g q, ?_, ?_⟩
  · have h2 : Tendsto (fun q => ((e.sign * g q : ℝ) : ℂ)) (𝓝[>] y) (𝓝 0) := by
      have := (hgc y hyI).tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hyy))
      rwa [hg0] at this
    have h3 := (Complex.continuous_re.tendsto 0).comp h2
    simpa [Function.comp_def] using h3
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hyy hy.2)] with q hq
    have hq' : q ∈ Icc y y' := ⟨hq.1.le, hq.2.le.trans (min_le_left _ _)⟩
    refine ⟨?_, hval q hq'⟩
    show 0 < e.sign * (e.sign * g q)
    rw [sign_sign]
    refine (hg q hq').1.lt_of_ne fun h2 => ?_
    have h3 := hval q hq'
    rw [← h2, mul_zero, Complex.ofReal_zero, hs.zero, ← hyτ] at h3
    have := hP.loop.inj hy ⟨hy.1.trans hq.1.le, hq.2.trans_le (min_le_right _ _)⟩ h3
    exact absurd this hq.1.ne


end IGBlueprint.Lib.N40_3Fin
