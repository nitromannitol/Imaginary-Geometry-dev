import IGBlueprint.Lib.PrintedP5CanonArc
import IGBlueprint.Lib.N28_1_NextExterior
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.PrintedRayArcInteger
import IGBlueprint.Lib.PrintedTwoRaysNamed
import IGBlueprint.Lib.PrintedTipLogTo
import IGBlueprint.Lib.PrintedLineLogAlong
import IGBlueprint.Lib.PrintedFreshTimes

/-!
# One integer for the line and the ray of a simple stretch

The line is simple on `[s, r]` and `E` is the canonical ray of that piece. Near every fresh tip arc of the stretch the
means of the two differ by a multiple of the period, and the multiple is the same for all of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

/-- The logarithm of `(z - 0) / z` is zero. -/
theorem lineLog_zero {e : PlaneRay} {T u : ℝ} (hg : e.geometricTo T) (hu : u ≤ T) :
    ∀ w ∈ e.exterior u, lineLog (e.trace u) 0 w = 0 := by
  have hK := N24_3Fin.hull_trace hg hu
  obtain ⟨d, l, x⟩ := lineLog_spec hg hu (b := 0) hK.zero
  have h1 : ∀ w ∈ e.exterior u, Complex.exp (lineLog (e.trace u) 0 w) = 1 := by
    intro w hw
    have hw0 : w ≠ 0 := fun h => IGBlueprint.Lib.N24_3Fin.Hull.ext_disjoint hw (h ▸ hK.zero)
    rw [x w hw, sub_zero, div_self hw0]
  intro w hw
  have h2 : lineLog (e.trace u) 0 =ᶠ[cocompact ℂ] fun _ => lineLog (e.trace u) 0 w := by
    filter_upwards [ext_mem_cocompact hK] with y hy
    exact const_of_exp_eq_one (isPreconnected_ext hK) d.continuousOn h1 hy hw
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' h2.symm) l

/-- At a later time the logarithm of a point of the earlier trace is the same. -/
theorem lineLog_later {e : PlaneRay} {T s u : ℝ} (hg : e.geometricTo T) (hsu : s ≤ u) (hu : u ≤ T) {b : ℂ}
    (hb : b ∈ e.trace s) : ∀ w ∈ e.exterior u, lineLog (e.trace u) b w = lineLog (e.trace s) b w := by
  have hmono : e.trace s ⊆ e.trace u := insert_subset_insert (image_mono (Iic_subset_Iic.2 hsu))
  intro w hw
  have h := (line_log_add (E := e) (T' := T) (u' := s) (b := b) (c := 0) hg hu hg (hsu.trans hu) (hmono hb)
    (mem_insert _ _) (fun k hk => by rw [add_zero]; exact hmono hk) (by rwa [sub_zero]) w hw).2
  rw [h, lineLog_zero hg hu w hw, zero_add, sub_zero, sub_zero]

/-- **The change of clock** from the arc to its canonical ray. -/
theorem along_clock {E : PlaneRay} {T s r : ℝ} {α : ℝ → ℂ} (H : Along E T α s r) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Ioc s r) ∧ StrictMonoOn σ (Ioc s r) ∧
      (∀ m ∈ Ioc s r, σ m ≤ T ∧ E.η (σ m) = α m ∧ E.trace (σ m) = α '' Icc s m) ∧
      ∀ c ≤ T, ∃ m ∈ Ioc s r, σ m = c := by
  have h : ∀ m : Ioc s r, ∃ c ≤ T, E.η c = α m ∧ E.trace c = α '' Icc s m := fun m => H.at_point m.2
  choose f hf1 hf2 hf3 using h
  have hmono : StrictMono (fun m : Ioc s r => (⟨f m, hf1 m⟩ : Iic T)) := by
    intro a b hab
    show f a < f b
    have hab' : (a : ℝ) < b := hab
    refine lt_of_le_of_ne (H.time_le (hf1 a) (hf1 b) (by
      rw [hf3, hf3]
      exact image_mono (Icc_subset_Icc_right hab'.le))) fun he => ?_
    have h1 : α a = α b := by rw [← hf2, ← hf2, he]
    exact hab'.ne (H.inj (Ioc_subset_Icc_self a.2) (Ioc_subset_Icc_self b.2) h1)
  have hsurj : Function.Surjective (fun m : Ioc s r => (⟨f m, hf1 m⟩ : Iic T)) := by
    rintro ⟨c, hc⟩
    obtain ⟨m, hm, h1, h2⟩ := H.at_time hc
    have hms : s < m := by
      refine lt_of_le_of_ne hm.1 fun he => ?_
      have HT : N24_3Fin.Hull (E.trace c) := N24_3Fin.hull_trace H.geo hc
      rw [h2, ← he, Icc_self, image_singleton] at HT
      exact HT.nontriv.not_subsingleton subsingleton_singleton
    refine ⟨⟨m, hms, hm.2⟩, Subtype.ext ?_⟩
    show f ⟨m, hms, hm.2⟩ = c
    exact H.ray_inj (hf1 _) hc (by rw [hf2]; exact h1)
  set iso := hmono.orderIsoOfSurjective _ hsurj with hiso
  set σ : ℝ → ℝ := fun m => if h : m ∈ Ioc s r then f ⟨m, h⟩ else 0 with hσ
  have hv : ∀ m (hm : m ∈ Ioc s r), σ m = f ⟨m, hm⟩ := fun m hm => dif_pos hm
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtype_val.comp iso.continuous).congr fun m => ?_
    show f m = σ m
    rw [hv m m.2]
  · intro a ha b hb hab
    rw [hv a ha, hv b hb]
    exact hmono (show (⟨a, ha⟩ : Ioc s r) < ⟨b, hb⟩ from hab)
  · intro m hm
    rw [hv m hm]
    exact ⟨hf1 _, hf2 _, hf3 _⟩
  · intro c hc
    obtain ⟨m, hm⟩ := hsurj ⟨c, hc⟩
    exact ⟨m, m.2, by
      rw [hv m m.2]
      exact congrArg Subtype.val hm⟩

/-- **One integer for the whole stretch.** -/
theorem ray_arc_integer (hN : RaySidesNamedStmt) {k : ℝ} (hk : 0 < k) {e E : PlaneRay} {T' s r : ℝ}
    {Tm : ℝ} (hg : e.geometricTo Tm) (hp : e.canonicalTo Tm) (hrT : r ≤ Tm) (hE : E.canonicalTo T') (hsr : s < r)
    (hinj : InjOn e.η (Icc s r)) (hne : ∀ t ≤ r, e.η t ≠ 0)
    (hpre : E.prefixTo T' = arc (fun m => e.η m + -(e.η s)) s r) :
    ∃ n : ℤ, ∀ u t₀ t₁ : ℝ, s < u → u < t₀ → t₀ < t₁ → t₁ < r → InjOn e.η (Icc u t₁) →
      Disjoint (e.η '' Ioc u t₁) (e.trace u) →
      ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∃ δ ∈ Ioc 0 ρ,
        ∀ y ∈ freshArc e 0 u t₁ '' Icc 0 1 ∩ ball (e.η t₀) δ,
          Tendsto (fun z => e.mean (Seed.flow k 0 0) t₁ z - E.mean (Seed.flow k 0 0) T' (z - e.η s))
            (𝓝[ball (e.η t₀) δ \ freshArc e 0 u t₁ '' Icc 0 1] y) (𝓝 (n * period k)) := by
  have H : Along E T' (fun m => e.η m + -(e.η s)) s r :=
    ⟨hE.1, hsr, (hg.2.2.1.mono fun t ht => mem_Iic.2 (ht.2.trans hrT)).add continuousOn_const,
      fun m hm n hn h => hinj hm hn (add_right_cancel h), hpre⟩
  obtain ⟨σ, hσc, hσm, hσ, hσs⟩ := along_clock H
  have hE0 : ∀ c ≤ T', E.η c ≠ 0 := by
    intro c hc h0
    obtain ⟨m, hm, rfl⟩ := hσs c hc
    have h0' : e.η m + -(e.η s) = 0 := (hσ m hm).2.1.symm.trans h0
    have h1 : e.η m = e.η s := by linear_combination h0'
    exact hm.1.ne' (hinj (Ioc_subset_Icc_self hm) ⟨le_rfl, hsr.le⟩ h1)
  have hlE : ContinuousOn E.tipLog (Iic T') := tipLog_continuousOn_Iic H.geo hE0
  have hle : ContinuousOn e.tipLog (Iic r) := tipLog_continuousOn_Iic (IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hg hrT) hne
  obtain ⟨ψ, hψc, -, hψ⟩ := line_log_along e r s r (IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hg hrT) hsr le_rfl hinj hne
  set Φ : ℝ → ℝ := fun m => (e.tipLog m).im + (ψ m).im - (E.tipLog (σ m)).im with hΦ
  have win : ∀ u t₀ t₁ : ℝ, s < u → u < t₀ → t₀ < t₁ → t₁ < r → InjOn e.η (Icc u t₁) →
      Disjoint (e.η '' Ioc u t₁) (e.trace u) →
      ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∃ n : ℤ, Φ t₀ = 2 * π * n ∧ ∃ δ ∈ Ioc 0 ρ,
        ∀ y ∈ freshArc e 0 u t₁ '' Icc 0 1 ∩ ball (e.η t₀) δ,
          Tendsto (fun z => e.mean (Seed.flow k 0 0) t₁ z - E.mean (Seed.flow k 0 0) T' (z - e.η s))
            (𝓝[ball (e.η t₀) δ \ freshArc e 0 u t₁ '' Icc 0 1] y) (𝓝 (n * period k)) := by
    intro u t₀ t₁ hsu hut htt htr hi hfr
    have m0 : u ∈ Ioc s r := ⟨hsu, by linarith⟩
    have m1 : t₀ ∈ Ioc s r := ⟨hsu.trans hut, by linarith⟩
    have m2 : t₁ ∈ Ioc s r := ⟨by linarith, htr.le⟩
    obtain ⟨hcA, hiA, hτ, hxA, ρ₁, hρ₁, hA⟩ := fresh_arcRay hg hut htt (htr.le.trans hrT) (canonicalTo_to hp (htr.le.trans hrT)) hi hfr 0
    set A : ℝ → ℂ := freshArc e 0 u t₁ with hAd
    set τ₀ : ℝ := (t₀ - u) / (t₁ - u) with hτd
    have hxA' : A τ₀ = e.η t₀ := by rw [hxA, add_zero]
    have hA0 : A 0 = e.η u := by
      show e.η (u + (t₁ - u) * 0) + 0 = e.η u
      rw [mul_zero, add_zero, add_zero]
    have hA1 : A 1 = e.η t₁ := by
      show e.η (u + (t₁ - u) * 1) + 0 = e.η t₁
      rw [mul_one, add_sub_cancel, add_zero]
    have himg : (fun m => e.η m + 0) '' Icc u t₁ = A '' Icc 0 1 := by
      have hd : 0 < t₁ - u := by linarith
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨m, hm, rfl⟩
        refine ⟨(m - u) / (t₁ - u), ⟨div_nonneg (by linarith [hm.1]) hd.le,
          (div_le_one hd).2 (by linarith [hm.2])⟩, ?_⟩
        show e.η (u + (t₁ - u) * ((m - u) / (t₁ - u))) + 0 = e.η m + 0
        rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
      · rintro _ ⟨τ, hτ', rfl⟩
        exact ⟨u + (t₁ - u) * τ, ⟨by nlinarith [hτ'.1], by nlinarith [hτ'.2]⟩, rfl⟩
    have hIVT : Icc (σ u) (σ t₁) ⊆ σ '' Icc u t₁ :=
      intermediate_value_Icc (by linarith) (hσc.mono fun m hm => ⟨hsu.trans_le hm.1, hm.2.trans htr.le⟩)
    have hsm : ∀ a ∈ Ioc s r, ∀ b ∈ Ioc s r, a ≤ b → σ a ≤ σ b := fun a ha b hb hab =>
      hσm.monotoneOn ha hb hab
    have hsub : Icc u t₁ ⊆ Ioc s r := fun m hm => ⟨hsu.trans_le hm.1, hm.2.trans htr.le⟩
    have hpt : ∀ m ∈ Ioc s r, E.η (σ m) + e.η s = e.η m := fun m hm => by
      have h : E.η (σ m) = e.η m + -(e.η s) := (hσ m hm).2.1
      rw [h, neg_add_cancel_right]
    have himgE : (fun c => E.η c + e.η s) '' Icc (σ u) (σ t₁) = A '' Icc 0 1 := by
      rw [← himg]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨c, hc, rfl⟩
        obtain ⟨m, hm, rfl⟩ := hIVT hc
        exact ⟨m, hm, by
          show e.η m + 0 = E.η (σ m) + e.η s
          rw [hpt m (hsub hm), add_zero]⟩
      · rintro _ ⟨m, hm, rfl⟩
        exact ⟨σ m, ⟨hsm u m0 m (hsub hm) hm.1, hsm m (hsub hm) t₁ m2 hm.2⟩, by
          show E.η (σ m) + e.η s = e.η m + 0
          rw [hpt m (hsub hm), add_zero]⟩
    have hK0 : IsCompact (e.η '' (Icc s u ∪ Icc t₁ r)) :=
      (isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hg.2.2.1.mono (union_subset
        (fun t ht => mem_Iic.2 (by linarith [ht.2])) (fun t ht => mem_Iic.2 (ht.2.trans hrT))))
    have hxK : e.η t₀ ∉ e.η '' (Icc s u ∪ Icc t₁ r) := by
      rintro ⟨m, hm | hm, h⟩
      · have := hinj ⟨hm.1, by linarith [hm.2]⟩ (Ioc_subset_Icc_self m1) h
        linarith [hm.2]
      · have := hinj ⟨by linarith [hm.1], hm.2⟩ (Ioc_subset_Icc_self m1) h
        linarith [hm.1]
    obtain ⟨r₃, hr₃, hb3⟩ := Metric.isOpen_iff.1 hK0.isClosed.isOpen_compl _ hxK
    refine ⟨min ρ₁ (r₃ / 2), lt_min hρ₁ (half_pos hr₃), fun ρ hρ => ?_⟩
    have hρ1 : ρ ≤ ρ₁ := hρ.2.trans (min_le_left _ _)
    have hρ3 : ρ < r₃ := lt_of_le_of_lt (hρ.2.trans (min_le_right _ _)) (half_lt_self hr₃)
    obtain ⟨h0', h1', hR⟩ := hA ρ ⟨hρ.1, hρ1⟩
    rw [add_zero] at h0' h1' hR
    have htr1 : E.trace (σ u) = (fun m => e.η m + -(e.η s)) '' Icc s u := (hσ u m0).2.2
    have harcZ : ∀ z ∈ closedBall (e.η t₀) ρ, ∀ m ∈ Icc s r, e.η m = z → z ∈ A '' Icc 0 1 := by
      intro z hz m hm hmz
      rw [← himg]
      have hzb : z ∈ ball (e.η t₀) r₃ := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) hρ3)
      have a1 : u ≤ m := by
        by_contra h
        exact hb3 hzb ⟨m, Or.inl ⟨hm.1, (not_le.1 h).le⟩, hmz⟩
      have a2 : m ≤ t₁ := by
        by_contra h
        exact hb3 hzb ⟨m, Or.inr ⟨(not_le.1 h).le, hm.2⟩, hmz⟩
      exact ⟨m, ⟨a1, a2⟩, by
        show e.η m + 0 = z
        rw [add_zero, hmz]⟩
    have hclos : ∀ z ∈ closedBall (e.η t₀) ρ, z - e.η s ∈ E.trace T' → z ∈ A '' Icc 0 1 := by
      intro z hz hzt
      rw [H.trace_eq] at hzt
      obtain ⟨m, hm, he⟩ := hzt
      have he' : e.η m + -(e.η s) = z - e.η s := he
      exact harcZ z hz m hm (by linear_combination he')
    have hRE : ArcRay E T' (e.η s) A (e.η t₀) ρ := by
      refine ⟨hE, ⟨σ u, σ t₁, hσm m0 m2 (by linarith), (hσ t₁ m2).1,
        H.ray_inj.mono fun c hc => hc.2.trans (hσ t₁ m2).1, ?_, ?_, himgE⟩, hclos, ?_⟩
      · rw [hpt u m0, hA0]
      · rw [hpt t₁ m2, hA1]
      · intro z hz
        refine H.exterior fun hm => ?_
        obtain ⟨m, hm, he⟩ := hm
        have he' : e.η m + -(e.η s) = z - e.η s := he
        exact hz.2 (harcZ z (ball_subset_closedBall hz.1) m hm (by linear_combination he'))
    have hfrE : Disjoint (E.η '' Ioc (σ u) T') (E.trace (σ u)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨c, hc, rfl⟩ hmem
      rcases mem_insert_iff.1 hmem with h | ⟨c', hc', h⟩
      · exact hE0 c hc.2 h
      have hcu : c' ≤ σ u := hc'
      have : c' = c := H.ray_inj (hcu.trans (hσ u m0).1) hc.2 h
      linarith [hc.1]
    have hx1 : e.η t₀ ∈ e.exterior u :=
      fresh_mem_exterior hg hut.le (htt.le.trans (htr.le.trans hrT)) (Set.disjoint_left.1 hfr ⟨t₀, ⟨hut, htt.le⟩, rfl⟩)
    have hηu : e.η u ∈ e.trace u := mem_insert_of_mem _ ⟨u, mem_Iic.2 le_rfl, rfl⟩
    have hηs : e.η s ∈ e.trace u := mem_insert_of_mem _ ⟨s, mem_Iic.2 hsu.le, rfl⟩
    have hsubE : ∀ k ∈ E.trace (σ u), k + e.η s ∈ e.trace u := by
      intro k hk
      rw [htr1] at hk
      obtain ⟨m, hm, rfl⟩ := hk
      show e.η m + -(e.η s) + e.η s ∈ e.trace u
      rw [neg_add_cancel_right]
      exact mem_insert_of_mem _ ⟨m, hm.2, rfl⟩
    have hbE : e.η u - e.η s ∈ E.trace (σ u) := by
      rw [htr1]
      exact ⟨u, ⟨hsu.le, le_rfl⟩, (sub_eq_add_neg _ _).symm⟩
    have hadd := line_log_add (E := E) (T' := T') (u' := σ u) (b := e.η u) (c := e.η s) (IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hg (htr.le.trans hrT))
      (show u ≤ t₁ by linarith) H.geo (hσ u m0).1 hηu hηs hsubE hbE _ hx1
    have hw : e.η t₀ - e.η s = E.η (σ t₀) := by rw [← hpt t₀ m1, add_sub_cancel_right]
    have hbu : e.η u - e.η s = E.η (σ u) := by rw [← hpt u m0, add_sub_cancel_right]
    have hx2 : E.η (σ t₀) ∈ E.exterior (σ u) := hw ▸ hadd.1
    obtain ⟨n, hn, hlim⟩ := two_rays_named hN k hk A hcA hiA τ₀ hτ ρ hρ.1
      (by rw [hxA']; exact h0') (by rw [hxA']; exact h1') e E t₁ T' 0 (e.η s) (by rw [hxA']; exact hR)
      (by rw [hxA']; exact hRE)
      u t₁ t₀ hut htt le_rfl hi hfr (fun m hm => hne m (hm.trans htr.le))
      (tipLog_continuousOn_Iic (IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hg (htr.le.trans hrT)) fun m hm =>
        hne m (hm.trans htr.le)) (IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hg (htr.le.trans hrT))
      (by rw [add_zero, hA0]) (by rw [add_zero, hA1]) himg (by rw [add_zero, hxA']) hx1
      (σ u) (σ t₁) (σ t₀) (hσm m0 m1 hut) (hσm m1 m2 htt) (hσ t₁ m2).1
      (H.ray_inj.mono fun c hc => hc.2) hfrE hE0 hlE H.geo (by rw [hpt u m0, hA0]) (by rw [hpt t₁ m2, hA1])
      himgE (by rw [hpt t₀ m1, hxA']) hx2
    refine ⟨n, ?_, ?_⟩
    · rw [← hn]
      have hsx : e.η t₀ ∈ e.exterior s := exterior_of_later e hsu.le hx1
      have hl1 := lineLog_later (IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hg (htr.le.trans hrT)) hsu.le (show u ≤ t₁ by linarith) (b := e.η s)
        (mem_insert_of_mem _ ⟨s, mem_Iic.2 le_rfl, rfl⟩) _ hx1
      rw [hadd.2, hl1, hw, hbu, ← hψ t₀ m1 hsx]
      simp only [hΦ, Complex.add_im]
      ring
    · rw [hxA'] at hlim
      simpa only [sub_zero] using hlim
  have hΦc : ContinuousOn Φ (Ioo s r) := by
    refine ((Complex.continuous_im.comp_continuousOn (hle.mono fun m hm => hm.2.le)).add
      (Complex.continuous_im.comp_continuousOn (hψc.mono Ioo_subset_Ioc_self))).sub
      (Complex.continuous_im.comp_continuousOn (hlE.comp (hσc.mono Ioo_subset_Ioc_self) fun m hm => ?_))
    exact (hσ m (Ioo_subset_Ioc_self hm)).1
  obtain ⟨n, hn⟩ := one_integer hΦc (S := {t | t ∈ Ioo s r ∧ e.η t ∉ e.trace s}) (fun t ht => ht.1)
    (fresh_closure hg s r hrT) (by
      rintro t ⟨ht, hf⟩
      obtain ⟨u, t₁, h1, h2, h3, h4, h5, h6⟩ := fresh_window hg hrT ht hf hinj
      obtain ⟨ρ₀, hρ₀, hw⟩ := win u t t₁ h1 h2 h3 h4 h5 h6
      obtain ⟨m, hm, -⟩ := hw ρ₀ ⟨hρ₀, le_rfl⟩
      exact ⟨m, hm⟩)
  refine ⟨n, fun u t₀ t₁ hsu hut htt htr hi hfr => ?_⟩
  obtain ⟨ρ₀, hρ₀, hw⟩ := win u t₀ t₁ hsu hut htt htr hi hfr
  refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
  obtain ⟨m, hm, hlim⟩ := hw ρ hρ
  have hS : t₀ ∈ {t | t ∈ Ioo s r ∧ e.η t ∉ e.trace s} := by
    refine ⟨⟨hsu.trans hut, htt.trans htr⟩, fun h => ?_⟩
    exact Set.disjoint_left.1 hfr ⟨t₀, ⟨hut, htt.le⟩, rfl⟩
      (insert_subset_insert (image_mono (Iic_subset_Iic.2 hsu.le)) h)
  have h1 := hn t₀ hS
  rw [hm] at h1
  have h2 : (m : ℝ) = n := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h1
  have h3 : m = n := by exact_mod_cast h2
  rw [h3] at hlim
  exact hlim

end IGBlueprint.PrintedP5
