import IGBlueprint.Lib.N27_3GeoDefs
import IGBlueprint.Lib.N27_4RationalCorridors

/-! Part G2 of the shore geometry of node 27.3: one countable list of rational
corridors, one of which contains the image of the incoming line with collars at
both of its ends and carries the one-force reference. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open InteractingSLE IGBlueprint.Lib.N27_4

/-- Heights of the one-force word strictly inside the force point. -/
private theorem one_heights_near (s : Side) (k m x τ : ℝ) (hx : 0 < s.sign * x)
    (hτ : |τ| < s.sign * x) :
    (Word.one s x m).heights k τ = if τ < 0 then -lam k else lam k := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hτ
  cases s
  · have hτx : ¬ τ < x := by
      change -(-1 * x) < τ at h1
      intro h
      linarith
    unfold Word.heights InteractingSLE.forceBoundaryData
    split_ifs with h0
    · have e : (Finset.univ.filter fun i => τ < (Word.one .left x m).xL i) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
        have : (Word.one .left x m).xL i = x := by
          obtain ⟨j, hj⟩ := i
          change j < 1 at hj
          obtain rfl : j = 0 := by omega
          rfl
        rw [this]
        exact hτx
      rw [e, Finset.sum_empty, add_zero, mul_one]
      rfl
    · have e : (Finset.univ.filter fun i => (Word.one .left x m).xR i ≤ τ) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
        exact absurd i.2 (Nat.not_lt_zero _)
      rw [e, Finset.sum_empty, add_zero, mul_one]
      rfl
  · have hτx : ¬ x ≤ τ := by
      change τ < 1 * x at h2
      intro h
      linarith
    unfold Word.heights InteractingSLE.forceBoundaryData
    split_ifs with h0
    · have e : (Finset.univ.filter fun i => τ < (Word.one .right x m).xL i) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
        exact absurd i.2 (Nat.not_lt_zero _)
      rw [e, Finset.sum_empty, add_zero, mul_one]
      rfl
    · have e : (Finset.univ.filter fun i => (Word.one .right x m).xR i ≤ τ) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
        have : (Word.one .right x m).xR i = x := by
          obtain ⟨j, hj⟩ := i
          change j < 1 at hj
          obtain rfl : j = 0 := by omega
          rfl
        rw [this]
        exact hτx
      rw [e, Finset.sum_empty, add_zero, mul_one]
      rfl

/-- Heights of the one-force word beyond the force point. -/
private theorem one_heights_far (s : Side) (k m x τ : ℝ) (hx : 0 < s.sign * x)
    (hτ : s.sign * x < s.sign * τ) :
    (Word.one s x m).heights k τ = s.sign * lam k * (1 + m) := by
  cases s
  · change 0 < -1 * x at hx
    change -1 * x < -1 * τ at hτ
    have h0 : τ < 0 := by linarith
    have hτx : τ < x := by linarith
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_pos h0]
    have e : (Finset.univ.filter fun i => τ < (Word.one .left x m).xL i) = Finset.univ := by
      refine Finset.filter_eq_self.2 fun i _ => ?_
      have : (Word.one .left x m).xL i = x := by
        obtain ⟨j, hj⟩ := i
        change j < 1 at hj
        obtain rfl : j = 0 := by omega
        rfl
      rw [this]
      exact hτx
    have es : ∑ i, (Word.one .left x m).ρL i = m := by
      change ∑ _i : Fin 1, m = m
      simp
    rw [e, es]
    change -lam k * (1 + m) = -1 * lam k * (1 + m)
    ring
  · change 0 < 1 * x at hx
    change 1 * x < 1 * τ at hτ
    have h0 : ¬ τ < 0 := by
      intro h
      linarith
    have hτx : x ≤ τ := by linarith
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_neg h0]
    have e : (Finset.univ.filter fun i => (Word.one .right x m).xR i ≤ τ) = Finset.univ := by
      refine Finset.filter_eq_self.2 fun i _ => ?_
      have : (Word.one .right x m).xR i = x := by
        obtain ⟨j, hj⟩ := i
        change j < 1 at hj
        obtain rfl : j = 0 := by omega
        rfl
      rw [this]
      exact hτx
    have es : ∑ i, (Word.one .right x m).ρR i = m := by
      change ∑ _i : Fin 1, m = m
      simp
    rw [e, es]
    change lam k * (1 + m) = 1 * lam k * (1 + m)
    ring

/-- A family of connected pieces which all meet one connected set inside their union. -/
private theorem preconnected_star {ι : Type} (S : Finset ι) (F : ι → Set ℂ) {M A B : Set ℂ}
    (hM : IsPreconnected M) (hne : M.Nonempty) (hsub : M ⊆ A ∪ B ∪ ⋃ i ∈ S, F i)
    (hA : IsPreconnected A) (hAM : (M ∩ A).Nonempty) (hB : IsPreconnected B)
    (hBM : (M ∩ B).Nonempty) (hF : ∀ i ∈ S, IsPreconnected (F i) ∧ (M ∩ F i).Nonempty) :
    IsPreconnected (A ∪ B ∪ ⋃ i ∈ S, F i) := by
  obtain ⟨p, hp⟩ := hne
  refine isPreconnected_of_forall p fun z hz => ?_
  have key : ∀ T : Set ℂ, T ⊆ A ∪ B ∪ ⋃ i ∈ S, F i → IsPreconnected T → (M ∩ T).Nonempty →
      z ∈ T → ∃ t ⊆ A ∪ B ∪ ⋃ i ∈ S, F i, p ∈ t ∧ z ∈ t ∧ IsPreconnected t :=
    fun T hT hTc hMT hzT =>
      ⟨M ∪ T, union_subset hsub hT, Or.inl hp, Or.inr hzT, IsPreconnected.union' hMT hM hTc⟩
  rcases hz with (hz | hz) | hz
  · exact key A (subset_union_of_subset_left subset_union_left _) hA hAM hz
  · exact key B (subset_union_of_subset_left subset_union_right _) hB hBM hz
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
    exact key (F i) (fun w hw => Or.inr (mem_biUnion hi hw)) (hF i hi).1 (hF i hi).2 hzi

/-- A rational corridor code around an arc from `0` to a real point `y₀ ≠ 0`, with
collar radius below `r`. -/
private theorem exists_code {γ : ℝ → ℂ} {t y₀ r : ℝ} (ha : HitArc γ t y₀) (hr : 0 < r) :
    ∃ (y : ℚ) (c : CorridorCode), |(y : ℝ) - y₀| < r / 4 ∧ (c.ρx : ℝ) < r ∧ (c.ρy : ℝ) < r ∧
      c.valid 0 y ((c.ρx : ℝ) + c.ρy + 2 * c.ε + 1) ∧
      (Metric.ball (0 : ℂ) c.ρx ∩ H) ∪ γ '' Ioo 0 t ⊆ c.obsSet 0 y := by
  have ht := ha.pos
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show r / 2 < r by linarith)
  have hρ : (0 : ℝ) < ρ := by linarith
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show y₀ - r / 4 < y₀ + r / 4 by linarith)
  have hy : |(y : ℝ) - y₀| < r / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
  -- the two ends of the arc
  have h0 : {u | ‖γ u‖ < (ρ : ℝ) / 2} ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [ha.start (Metric.ball_mem_nhds (0 : ℂ) (half_pos hρ))] with u hu
    exact mem_ball_zero_iff.1 hu
  obtain ⟨a', ha', haS⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h0
  have h1 : {u | ‖γ u - (y₀ : ℂ)‖ < r / 4} ∈ 𝓝[<] t := by
    filter_upwards [ha.finish (Metric.ball_mem_nhds (y₀ : ℂ) (show 0 < r / 4 by linarith))]
      with u hu
    exact mem_ball_iff_norm.1 hu
  obtain ⟨b', hb', hbS⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 h1
  set a := min a' (t / 2) with hadef
  set b := max b' (t / 2) with hbdef
  have ha0 : 0 < a := lt_min ha' (half_pos ht)
  have hbt : b < t := max_lt hb' (half_lt_self ht)
  have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
  have hIcc : Icc a b ⊆ Ioo 0 t := fun u hu => ⟨ha0.trans_le hu.1, hu.2.trans_lt hbt⟩
  set M : Set ℂ := γ '' Icc a b with hMdef
  have hMc : IsCompact M := isCompact_Icc.image_of_continuousOn (ha.cont.mono hIcc)
  have hMp : IsPreconnected M := isPreconnected_Icc.image _ (ha.cont.mono hIcc)
  have hMne : M.Nonempty := (nonempty_Icc.2 hab).image γ
  have hMH : M ⊆ H := by
    rintro z ⟨u, hu, rfl⟩
    exact ha.mapsH (hIcc hu)
  obtain ⟨p₀, hp₀, hmin⟩ := hMc.exists_isMinOn hMne Complex.continuous_im.continuousOn
  set μ := p₀.im with hμdef
  have hμ : 0 < μ := hMH hp₀
  obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn (show (0 : ℝ) < min (r / 4) (μ / 8) from
    lt_min (by linarith) (by linarith))
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show μ / 8 < μ / 4 by linarith)
  have hβ : (0 : ℝ) < β := by linarith
  -- the balls covering the middle of the arc
  let ι := {q : RatBall // q.rad = β ∧ (M ∩ q.set).Nonempty ∧ q.valid ε}
  have hcov : M ⊆ ⋃ q : ι, q.1.set := by
    intro p hp
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show p.re - μ / 16 < p.re + μ / 16 by linarith)
    obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show p.im - μ / 16 < p.im + μ / 16 by linarith)
    let q : RatBall := ⟨u, v, β⟩
    have hre : |(p - q.center).re| < μ / 16 := by
      change |p.re - (u : ℝ)| < μ / 16
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have him : |(p - q.center).im| < μ / 16 := by
      change |p.im - (v : ℝ)| < μ / 16
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hd : ‖p - q.center‖ < μ / 8 := by
      have := Complex.norm_le_abs_re_add_abs_im (p - q.center)
      linarith
    have hpq : p ∈ q.set := by
      change p ∈ Metric.ball q.center (β : ℝ)
      exact mem_ball_iff_norm.2 (hd.trans hβ1)
    have hpim : μ ≤ p.im := hmin hp
    have hqv : q.valid ε := by
      refine ⟨hβ, hε1, ?_⟩
      change (β : ℝ) + 2 * (ε : ℝ) < (v : ℝ)
      have := min_le_right (r / 4) (μ / 8)
      linarith
    exact mem_iUnion.2 ⟨⟨q, rfl, ⟨p, hp, hpq⟩, hqv⟩, hpq⟩
  obtain ⟨S, hS⟩ := hMc.elim_finite_subcover (fun q : ι => q.1.set)
    (fun _ => Metric.isOpen_ball) hcov
  set balls : Finset RatBall := S.image Subtype.val with hballs
  have hmem : ∀ q ∈ balls, (M ∩ q.set).Nonempty ∧ q.valid ε := by
    intro q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨i.2.2.1, i.2.2.2⟩
  have hMballs : M ⊆ ⋃ q ∈ balls, q.set := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (hS hp)
    exact mem_biUnion (Finset.mem_image_of_mem _ hi) hpi
  -- the two ends lie in the half discs
  have hεr : (ε : ℝ) < r / 4 := hε2.trans_le (min_le_left _ _)
  have hstart : ∀ u ∈ Ioc 0 a, γ u ∈ Metric.ball ((0 : ℝ) : ℂ) (ρ : ℝ) ∩ H := by
    intro u hu
    have h : ‖γ u‖ < (ρ : ℝ) / 2 := haS ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
    refine ⟨?_, ha.mapsH ⟨hu.1, lt_of_le_of_lt (hu.2.trans (min_le_right _ _))
      (half_lt_self ht)⟩⟩
    rw [Complex.ofReal_zero, mem_ball_zero_iff]
    linarith
  have hfin : ∀ u ∈ Ico b t, γ u ∈ Metric.ball (((y : ℝ)) : ℂ) (ρ : ℝ) ∩ H := by
    intro u hu
    have h : ‖γ u - (y₀ : ℂ)‖ < r / 4 := hbS ⟨(le_max_left _ _).trans hu.1, hu.2⟩
    refine ⟨?_, ha.mapsH ⟨lt_of_lt_of_le (half_pos ht) ((le_max_right _ _).trans hu.1), hu.2⟩⟩
    have h2 : ‖(y₀ : ℂ) - ((y : ℝ) : ℂ)‖ < r / 4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hy
    have h3 := norm_sub_le_norm_sub_add_norm_sub (γ u) (y₀ : ℂ) ((y : ℝ) : ℂ)
    exact mem_ball_iff_norm.2 (by linarith)
  have haA : (M ∩ (Metric.ball ((0 : ℝ) : ℂ) (ρ : ℝ) ∩ H)).Nonempty :=
    ⟨γ a, ⟨a, left_mem_Icc.2 hab, rfl⟩, hstart a ⟨ha0, le_rfl⟩⟩
  have hbB : (M ∩ (Metric.ball ((y : ℝ) : ℂ) (ρ : ℝ) ∩ H)).Nonempty :=
    ⟨γ b, ⟨b, right_mem_Icc.2 hab, rfl⟩, hfin b ⟨le_rfl, hbt⟩⟩
  have hconv : ∀ (z : ℂ) (R : ℝ), IsPreconnected (Metric.ball z R ∩ H) := fun z R =>
    ((convex_ball z R).inter (convex_halfSpace_im_gt 0)).isPreconnected
  let c : CorridorCode := ⟨balls, ρ, ρ, ε⟩
  have hobs : IsPreconnected (c.obsSet ((0 : ℝ)) (y : ℝ)) :=
    preconnected_star balls (fun q => q.set) hMp hMne
      (hMballs.trans subset_union_right) (hconv _ _) haA (hconv _ _) hbB
      fun q hq => ⟨(convex_ball _ _).isPreconnected, (hmem q hq).1⟩
  have hwide : ∀ z : ℂ, Metric.ball z (ρ : ℝ) ∩ H ⊆ Metric.ball z ((ρ : ℝ) + ε) ∩ H :=
    fun z => inter_subset_inter_left _ (Metric.ball_subset_ball (by linarith))
  have hbuf : ∀ q : RatBall, q.set ⊆ q.buffered ε :=
    fun q => Metric.ball_subset_ball (by linarith)
  have hout : IsPreconnected (c.outerSet ((0 : ℝ)) (y : ℝ)) :=
    preconnected_star balls (fun q => q.buffered ε) hMp hMne
      ((hMballs.trans (iUnion₂_mono fun q _ => hbuf q)).trans subset_union_right)
      (hconv _ _) (haA.mono (inter_subset_inter_right _ (hwide _)))
      (hconv _ _) (hbB.mono (inter_subset_inter_right _ (hwide _)))
      fun q hq => ⟨(convex_ball _ _).isPreconnected,
        (hmem q hq).1.mono (inter_subset_inter_right _ (hbuf q))⟩
  refine ⟨y, c, hy, hρ2, hρ2, ⟨hρ, hρ, hε1, ?_, ?_, fun q hq => (hmem q hq).2, ?_, ?_⟩, ?_⟩
  · change (ρ : ℝ) + 2 * (ε : ℝ) < (ρ : ℝ) + ρ + 2 * ε + 1
    linarith
  · change (ρ : ℝ) + 2 * (ε : ℝ) < (ρ : ℝ) + ρ + 2 * ε + 1
    linarith
  · simpa only [Rat.cast_zero] using hobs
  · simpa only [Rat.cast_zero] using hout
  · rintro z (hz | ⟨u, hu, rfl⟩)
    · refine Or.inl (Or.inl ?_)
      change z ∈ Metric.ball ((0 : ℝ) : ℂ) (ρ : ℝ) ∩ H
      rw [Complex.ofReal_zero]
      exact hz
    · rcases le_total u a with hua | hua
      · refine Or.inl (Or.inl ?_)
        change γ u ∈ Metric.ball ((0 : ℝ) : ℂ) (ρ : ℝ) ∩ H
        rw [Complex.ofReal_zero]
        exact hstart u ⟨hu.1, hua⟩
      · rcases le_total b u with hbu | hbu
        · exact Or.inl (Or.inr (hfin u ⟨hbu, hu.2⟩))
        · exact Or.inr (hMballs ⟨u, ⟨hua, hbu⟩, rfl⟩)

/-- The corridor of a valid rational code around `(x, y)` fits the half plane. -/
private theorem code_fits {x y δ : ℝ} {c : CorridorCode} (hxy : x ≠ y) (hv : c.valid x y δ) :
    (c.toCorridor x y id 0).fits hWin := by
  have hI : (Complex.I : ℂ) ∈ points hWin := by
    change 0 < Complex.I.im
    simp
  have hG : Greenian hWin := ⟨⟨Complex.I, hI⟩, LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩
  refine CorridorCode.toCorridor_fits hxy hv hG differentiableOn_id (injOn_id _)
    (fun z hz => CorridorCode.outerSet_subset_H hv hz) ⟨continuousOn_const, fun z _ => ?_⟩ ?_
  · rw [deriv_id]
    exact ⟨one_ne_zero, by simp [cis]⟩
  · intro u _ K hK hKc
    have hu : (u : ℂ) ∉ K := by
      intro h
      have : 0 < (u : ℂ).im := hK h
      simp at this
    exact nhdsWithin_le_nhds (hKc.isClosed.isOpen_compl.mem_nhds hu)

/-- G2: the corridor. -/
theorem geo_corridor (k : ℝ) (g : GatePair) :
    ∃ CC : Set Corridor, CC.Countable ∧ (∀ C ∈ CC, C.fits hWin ∧ C.f = id ∧ C.a = 0) ∧
      ∀ (K : ShoreKey k g) (s : Side) (m yhit t : ℝ) (γ : ℝ → ℂ),
        HitArc γ t yhit → ChartHeights K s m yhit →
        ∃ (x : ℚ) (ρ : ℝ), ∃ C ∈ CC, 0 < ρ ∧ (x : ℝ) ∈ s.ray ∧
          s.sign * x < s.sign * yhit ∧ Agree k g K s x m C ∧
          (Metric.ball (0 : ℂ) ρ ∩ H) ∪ γ '' Ioo 0 t ⊆ points C.obs := by
  refine ⟨{C | ∃ (x y : ℚ) (c : CorridorCode), (x : ℝ) ≠ y ∧ (∃ δ : ℝ, c.valid x y δ) ∧
    C = c.toCorridor x y id 0}, ?_, ?_, ?_⟩
  · refine (countable_range fun p : ℚ × ℚ × CorridorCode =>
      p.2.2.toCorridor p.1 p.2.1 id 0).mono ?_
    rintro C ⟨x, y, c, -, -, rfl⟩
    exact ⟨(x, y, c), rfl⟩
  · rintro C ⟨x, y, c, hxy, ⟨δ, hv⟩, rfl⟩
    exact ⟨code_fits hxy hv, rfl, rfl⟩
  intro K s m yhit t γ ha hh
  have hss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have habs : ∀ z : ℝ, |s.sign * z| = |z| := fun z => by
    cases s <;> simp [Side.sign]
  set Y := s.sign * yhit with hYdef
  have hY : 0 < Y := hh.side
  obtain ⟨δ0, hδ0, h0⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 hh.nearStart)
  obtain ⟨δ1, hδ1, h1⟩ := Metric.eventually_nhds_iff.1 hh.nearHit
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show Y / 4 < Y / 2 by linarith)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℚ, (σ : ℝ) = s.sign := by
    cases s
    · exact ⟨-1, by norm_num [Side.sign]⟩
    · exact ⟨1, by norm_num [Side.sign]⟩
  have hsx : s.sign * ((σ * q : ℚ) : ℝ) = q := by
    rw [Rat.cast_mul, hσ, ← mul_assoc, hss, one_mul]
  set r := min (Y / 8) (min (δ0 / 4) (δ1 / 4)) with hrdef
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hrY : r ≤ Y / 8 := min_le_left _ _
  have hr0 : r ≤ δ0 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ δ1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨y, c, hy, hρx, hρy, hv, hsub⟩ := exists_code ha hr
  have hyhit : |yhit| = Y := by
    rw [← habs yhit, ← hYdef, abs_of_pos hY]
  have hxy : ((0 : ℚ) : ℝ) ≠ (y : ℝ) := by
    intro h
    rw [Rat.cast_zero] at h
    rw [← h, zero_sub, abs_neg, hyhit] at hy
    linarith
  have hobs : points (c.toCorridor ((0 : ℚ) : ℝ) y id 0).obs = c.obsSet ((0 : ℚ) : ℝ) y :=
    (CorridorCode.isOpen_obsSet _ _ c).interior_eq
  refine ⟨σ * q, c.ρx, c.toCorridor ((0 : ℚ) : ℝ) y id 0,
    ⟨0, y, c, hxy, ⟨_, by simpa only [Rat.cast_zero] using hv⟩, rfl⟩, hv.1, ?_, ?_, ?_, ?_⟩
  · change 0 < s.sign * ((σ * q : ℚ) : ℝ)
    rw [hsx]
    linarith
  · rw [hsx]
    linarith
  · intro u hu
    change (u : ℂ) ∈ closure (points (c.toCorridor ((0 : ℚ) : ℝ) y id 0).obs) at hu
    rw [hobs, Rat.cast_zero] at hu
    have hcol := (CorridorCode.contacts_collar hv).2.2 hu
    have hx : 0 < s.sign * ((σ * q : ℚ) : ℝ) := by
      rw [hsx]
      linarith
    rcases hcol with hu0 | hu1
    · have hu' : |u| < min δ0 (Y / 4) := by
        have h := abs_le.2 (show -(c.ρx : ℝ) ≤ u ∧ u ≤ c.ρx from
          ⟨by linarith [hu0.1], by linarith [hu0.2]⟩)
        exact lt_min (by linarith) (by linarith)
      have hne : ∀ᶠ τ in 𝓝[≠] u, τ ≠ 0 := by
        by_cases h : u = 0
        · subst h
          exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
      have hnear : ∀ᶠ τ in 𝓝[≠] u, |τ| < min δ0 (Y / 4) :=
        nhdsWithin_le_nhds (continuous_abs.continuousAt.eventually_lt_const hu')
      filter_upwards [hne, hnear] with τ hτ0 hτ
      have hk0 := h0 (y := τ) (by
        rw [Real.dist_0_eq_abs]
        exact hτ.trans_le (min_le_left _ _)) hτ0
      rw [hk0]
      refine one_heights_near s k m _ τ hx ?_
      rw [hsx]
      have := hτ.trans_le (min_le_right _ _)
      linarith
    · have hu' : |u - yhit| < min δ1 (Y / 4) := by
        have h := abs_le.2 (show -(c.ρy : ℝ) ≤ u - y ∧ u - y ≤ c.ρy from
          ⟨by linarith [hu1.1], by linarith [hu1.2]⟩)
        have h2 := abs_sub_le u (y : ℝ) yhit
        exact lt_min (by linarith) (by linarith)
      have hnear : ∀ᶠ τ in 𝓝[≠] u, |τ - yhit| < min δ1 (Y / 4) :=
        nhdsWithin_le_nhds
          ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt_const
            hu')
      filter_upwards [hnear] with τ hτ
      have hk1 := h1 (y := τ) (by
        rw [Real.dist_eq]
        exact hτ.trans_le (min_le_left _ _))
      rw [hk1]
      refine one_heights_far s k m _ τ hx ?_
      rw [hsx]
      have h3 : |s.sign * τ - Y| < Y / 4 := by
        rw [hYdef, ← mul_sub, habs, ← hYdef]
        exact hτ.trans_le (min_le_right _ _)
      have h4 := (abs_lt.1 h3).1
      linarith
  · rw [hobs, Rat.cast_zero]
    exact hsub

end IGBlueprint.Lib.N27_3
