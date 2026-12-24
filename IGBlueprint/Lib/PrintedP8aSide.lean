import IGBlueprint.Lib.PrintedP8aCross
import InteractingSLE.Foundations.Loewner.ConformalImageFullRate
import InteractingSLE.Foundations.Loewner.ConformalImageLoewner
import InteractingSLE.Foundations.Loewner.YuanCharacterisationLimit
import InteractingSLE.Spec.Restart.ChartDataChart
import InteractingSLE.Spec.Sec7.Lemma71EPath
import InteractingSLE.Spec.Supplement.S9BOrder
import InteractingSLE.Spec.Supplement.S9BTransfer

/-!
# After the contact a line stays on one side of the other

A deterministic statement about two lines `M` and `N` with a first contact.  In a chart of the
domain left of the two initial pieces, the images of `N` lie in the closure of one side of the
images of `M`.  Then, after the contact and away from `M`, the line `N` stays in one side of the
whole trace of `M`, provided that `N` does not pass through the end point of `M`.
-/

open Set Filter Topology Metric Complex Bornology Function
open scoped NNReal ENNReal
open QuantumZipper renaming H → uhp
open InteractingSLE InteractingSLE.Supp9B
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.PrintedIV

namespace P8a

/-! ## The chart near a point of the real line -/

/-- Two maps of the complement of a hull onto the upper half plane: the active chart is a positive
affine image of the mapping-out function. -/
theorem chart_affine {E : Set ℂ} {g φ : ℂ → ℂ} {p : ℂ} (hE : IsHPHull E) (hg : IsMapOut E g)
    (hφ : IsActiveChart (uhp \ E) p φ) (hpc : p ∈ closure (uhp \ E)) (hpn : p ∉ uhp \ E) :
    ∃ a x₀ : ℝ, 0 < a ∧ EqOn φ (fun w => (a : ℂ) * (g w - x₀)) (uhp \ E) := by
  have hDo : IsOpen (uhp \ E) := hE.2.2.1
  have hHo : IsOpen uhp := isOpen_lt continuous_const continuous_im
  obtain ⟨z, hz, hzp⟩ := mem_closure_iff_seq_limit.1 hpc
  obtain ⟨C, hC⟩ := hg.exists_norm_le hE
  obtain ⟨B, hB⟩ : ∃ B, ∀ m, ‖z m‖ ≤ B := by
    obtain ⟨B, hB⟩ := hzp.norm.bddAbove_range
    exact ⟨B, fun m => hB ⟨m, rfl⟩⟩
  have hgB : ∀ m, g (z m) ∈ closedBall (0 : ℂ) (B + C) := fun m => by
    rw [mem_closedBall_zero_iff]
    exact (hC _ (hz m)).trans (by linarith [hB m])
  obtain ⟨q, -, k, hk, hq⟩ := tendsto_subseq_of_bounded isBounded_closedBall hgB
  have hmaps : MapsTo g (uhp \ E) uhp := hg.1.2.mapsTo
  have hinv := isConformalBijection_invFunOn hDo hg.1
  have hqim : q.im = 0 := by
    have h0 : 0 ≤ q.im := ge_of_tendsto' ((continuous_im.tendsto q).comp hq) fun m =>
      le_of_lt (hmaps (hz (k m)))
    refine le_antisymm (not_lt.1 fun hpos => hpn ?_) h0
    have hqH : q ∈ uhp := hpos
    have h1 : Tendsto (fun m => invFunOn g (uhp \ E) (g (z (k m)))) atTop
        (𝓝 (invFunOn g (uhp \ E) q)) :=
      (hinv.1.continuousOn.continuousAt (hHo.mem_nhds hqH)).tendsto.comp hq
    have h2 : Tendsto (fun m => z (k m)) atTop (𝓝 (invFunOn g (uhp \ E) q)) :=
      h1.congr fun m => hg.1.2.injOn.leftInvOn_invFunOn (hz (k m))
    rw [tendsto_nhds_unique (hzp.comp hk.tendsto_atTop) h2]
    exact hinv.2.mapsTo hqH
  have hqr : ((q.re : ℝ) : ℂ) = q := Complex.ext (by simp) (by simp [hqim])
  have h1 : IsConformalBijection (fun w => g w - (q.re : ℂ)) (uhp \ E) uhp := by
    refine ⟨hg.1.1.sub_const _, ?_⟩
    have ht : BijOn (fun w : ℂ => w - (q.re : ℂ)) uhp uhp := by
      refine ⟨fun w hw => ?_, fun a _ b _ h => sub_left_injective h,
        fun w hw => ⟨w + q.re, ?_, by simp⟩⟩
      · show 0 < (w - (q.re : ℂ)).im
        simpa using (show 0 < w.im from hw)
      · show 0 < (w + (q.re : ℂ)).im
        simpa using (show 0 < w.im from hw)
    exact ht.comp hg.1.2
  obtain ⟨R, -, hER⟩ := hE.exists_subset_ball
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max R 0)
  set w : ℕ → ℂ := fun m => (((n₀ : ℝ) + 1 + m : ℝ) : ℂ) * I with hw
  have hwn : ∀ m, ‖w m‖ = (n₀ : ℝ) + 1 + m := fun m => by
    simp only [hw, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have hwD : ∀ m, w m ∈ uhp \ E := fun m => by
    refine ⟨?_, fun h => ?_⟩
    · show 0 < (w m).im
      have : (w m).im = (n₀ : ℝ) + 1 + m := by simp [hw]
      rw [this]
      positivity
    · have h' := mem_ball_zero_iff.1 (hER h)
      rw [hwn] at h'
      have h1 := (le_max_left R 0).trans hn₀
      have h2 : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
  have htop : Tendsto (fun m : ℕ => (n₀ : ℝ) + 1 + m) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hwc : Tendsto w atTop (cobounded ℂ ⊓ 𝓟 (uhp \ E)) := by
    refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_,
      tendsto_principal.2 (Eventually.of_forall hwD)⟩
    simp only [hwn]
    exact htop
  have hφw : Tendsto (fun m => ‖φ (w m)‖) atTop atTop :=
    tendsto_norm_atTop_iff_cobounded.2 (hφ.2.2.2.comp hwc)
  have hgw : Tendsto (fun m => ‖g (w m) - q.re‖) atTop atTop := by
    have h2 := hg.2.comp hwc
    have h3 : ∀ᶠ m : ℕ in atTop,
        ((n₀ : ℝ) + 1 + m) + (-(1 + |q.re|)) ≤ ‖g (w m) - q.re‖ := by
      filter_upwards [h2.eventually (Metric.ball_mem_nhds 0 one_pos)] with m hm
      simp only [comp_apply, dist_zero_right] at hm
      have h4 : ‖w m - (g (w m) - q.re)‖ ≤ 1 + |q.re| := by
        have e : w m - (g (w m) - q.re) = (q.re : ℂ) - (g (w m) - w m) := by ring
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith
      have h5 := norm_sub_norm_le (w m) (g (w m) - q.re)
      rw [hwn] at h5
      linarith
    exact tendsto_atTop_mono' atTop h3 (tendsto_atTop_add_const_right _ _ htop)
  have hz0 : Tendsto (fun m => g (z (k m)) - q.re) atTop (𝓝 0) := by
    have e : q - (q.re : ℂ) = 0 := by rw [hqr, sub_self]
    exact e ▸ hq.sub_const (q.re : ℂ)
  have hφz : Tendsto (fun m => φ (z (k m))) atTop (𝓝 0) :=
    hφ.2.2.1.comp (tendsto_nhdsWithin_iff.2
      ⟨hzp.comp hk.tendsto_atTop, Eventually.of_forall fun m => hz (k m)⟩)
  obtain ⟨a, ha, hEq⟩ := InteractingSLE.Sec7.Lemma71E.exists_pos_eqOn_mul_of_tendsto hDo h1
    ⟨hφ.2.1, hφ.1⟩ (z := fun m => z (k m)) (w := w) (fun m => hz _) hwD hz0 hφz hgw hφw
  exact ⟨a, q.re, ha, hEq⟩

/-- A half disc centred at a point of the closure of the domain and free of the hull lies in it. -/
theorem ball_inter_subset_domain {K : Set ℂ} (hK : IsClosed K) {z : ℂ} {ρ : ℝ}
    (hz : z ∈ closure (uhp \ fillH K)) (hρ : 0 < ρ) (hd : Disjoint (ball z ρ) K) :
    ball z ρ ∩ uhp ⊆ uhp \ fillH K := by
  intro w hw
  obtain ⟨d, hdb, hdD⟩ := mem_closure_iff_nhds.1 hz _ (ball_mem_nhds z hρ)
  have hC : IsPreconnected (ball z ρ ∩ uhp) :=
    ((convex_ball z ρ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hsub : ball z ρ ∩ uhp ⊆ uhp \ closure K := fun v hv =>
    ⟨hv.2, by rw [hK.closure_eq]; exact fun h => disjoint_left.1 hd hv.1 h⟩
  refine ⟨hw.2, fun h => hdD.2 ⟨hdD.1, Or.inr ?_⟩⟩
  rcases h.2 with h' | h'
  · exact absurd h' (hsub hw).2
  · have hwd : d ∈ connectedComponentIn (uhp \ closure K) w :=
      hC.subset_connectedComponentIn hw hsub ⟨hdb, hdD.1⟩
    rw [← connectedComponentIn_eq hwd]
    exact h'

/-- Near a point of the closure of the domain and off the initial pieces, the chart extends to an
injective holomorphic function on a disc. -/
theorem exists_chart_extension {K : Set ℂ} (hK : IsClosed K) (hE : IsHPHull (fillH K))
    {φ : ℂ → ℂ} {p z : ℂ} {ρ : ℝ} (hφ : IsActiveChart (uhp \ fillH K) p φ)
    (hpc : p ∈ closure (uhp \ fillH K)) (hpn : p ∉ uhp \ fillH K)
    (hz : z ∈ closure (uhp \ fillH K)) (hρ : 0 < ρ) (hd : Disjoint (ball z ρ) K) :
    ∃ (r : ℝ) (G : ℂ → ℂ), 0 < r ∧ r ≤ ρ ∧ ball z r ∩ uhp ⊆ uhp \ fillH K ∧
      DifferentiableOn ℂ G (ball z r) ∧ InjOn G (ball z r) ∧ EqOn G φ (ball z r ∩ uhp) := by
  have hsub := ball_inter_subset_domain hK hz hρ hd
  have him : 0 ≤ z.im := by
    have : closure (uhp \ fillH K) ⊆ {w : ℂ | 0 ≤ w.im} :=
      closure_minimal (fun w hw => (le_of_lt hw.1 : 0 ≤ w.im))
        (isClosed_le continuous_const continuous_im)
    exact this hz
  rcases him.lt_or_eq with h | h
  · have hb : ball z (min ρ z.im) ⊆ uhp := fun w hw => by
      have h1 : |w.im - z.im| < z.im := by
        rw [← sub_im]
        exact (abs_im_le_norm _).trans_lt ((mem_ball_iff_norm.1 hw).trans_le (min_le_right _ _))
      show 0 < w.im
      linarith [(abs_lt.1 h1).1]
    have hbD : ball z (min ρ z.im) ⊆ uhp \ fillH K := fun w hw =>
      hsub ⟨ball_subset_ball (min_le_left _ _) hw, hb hw⟩
    exact ⟨_, φ, lt_min hρ h, min_le_left _ _, inter_subset_left.trans hbD, hφ.2.1.mono hbD,
      hφ.1.injOn.mono hbD, fun _ _ => rfl⟩
  · have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [← h])
    have hdE : Disjoint (ball (z.re : ℂ) ρ) (fillH K) := by
      rw [hzr]
      exact disjoint_left.2 fun w hw hE' => (hsub ⟨hw, hE'.1⟩).2 hE'
    have hg := InteractingSLE.ConformalImage.isMapOut_mapOut hE
    obtain ⟨G, hG, hGg, -, -, -, hGi, -⟩ := InteractingSLE.ConformalImageFull.IsMapOut.exists_reflection_full hE hg hρ hdE
    rw [hzr] at hG hGg hGi
    obtain ⟨a, x₀, ha, hEq⟩ := chart_affine hE hg hφ hpc hpn
    have hbD : ball z (ρ / 2) ∩ uhp ⊆ uhp \ fillH K := fun w hw =>
      hsub ⟨ball_subset_ball (by linarith) hw.1, hw.2⟩
    refine ⟨ρ / 2, fun w => (a : ℂ) * (G w - x₀), by positivity, by linarith, hbD,
      (hG.sub_const _).const_mul _, ?_, ?_⟩
    · intro u hu v hv huv
      exact hGi hu hv (sub_left_injective (mul_left_cancel₀ (ofReal_ne_zero.2 ha.ne') huv))
    · intro w hw
      rw [hEq (hbD hw)]
      show (a : ℂ) * (G w - x₀) = (a : ℂ) * (InteractingSLE.ConformalImage.mapOut (fillH K) w - x₀)
      rw [← hGg hw]

/-! ## Sides -/

/-- What is used about one side of a proper curve. -/
theorem side_facts {S : (ℝ≥0 → ℂ) → Set ℂ} (hS : S = leftSide ∨ S = rightSide) {γ : ℝ≥0 → ℂ}
    (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) (t : ℝ≥0) {V : Set ℂ} (hV : V ∈ 𝓝 (γ t)) :
    ∃ Q, IsPreconnected Q ∧ Q ⊆ S γ ∩ V ∧ Q ⊆ (seedRayClosure γ)ᶜ ∧
      ∀ᶠ w in 𝓝 (γ t), w ∈ S γ → w ∈ Q := by
  obtain ⟨PL, PR, hL, hR, hLs, hRs, hev⟩ :=
    exists_local_sides hγ h0 (t : ℝ) (N := V) (by rwa [seedLine_coe])
  rw [seedLine_coe] at hev
  rcases hS with rfl | rfl
  · exact ⟨PL, hL, hLs, fun w hw => connectedComponentIn_subset _ _ (hLs hw).1,
      hev.mono fun w hw => hw.1⟩
  · exact ⟨PR, hR, hRs, fun w hw => connectedComponentIn_subset _ _ (hRs hw).1,
      hev.mono fun w hw => hw.2⟩

/-- A connected set whose points are all approached by `Ω`, with `Ω` near each of them in one of the
two sides, meets only one of the sides. -/
theorem same_side {A L R Ω C : Set ℂ} (hS : Sides A L R) (hC : IsPreconnected C)
    (h1 : C ⊆ closure Ω)
    (h2 : ∀ z ∈ C, ∃ ρ > 0, (Ω ∩ ball z ρ ⊆ L ∧ (z ∈ uhp → z ∉ A → z ∈ L)) ∨
      (Ω ∩ ball z ρ ⊆ R ∧ (z ∈ uhp → z ∉ A → z ∈ R)))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C) (h₁ : z₁ ∈ L) (h₂ : z₂ ∈ uhp \ A) : z₂ ∈ L := by
  by_contra hc
  have hu : L ∪ R = uhp \ A := hS.union
  have h₂R : z₂ ∈ R := ((hu.symm ▸ h₂ : z₂ ∈ L ∪ R)).resolve_left hc
  have h₁u : z₁ ∈ uhp \ A := hu ▸ Or.inl h₁
  set O : Set ℂ → Set ℂ := fun T => ⋃ (z : ℂ) (ρ : ℝ) (_ : Ω ∩ ball z ρ ⊆ T), ball z ρ with hO
  have hOo : ∀ T, IsOpen (O T) := fun T =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hmem : ∀ (T : Set ℂ) (z : ℂ) (ρ : ℝ), 0 < ρ → Ω ∩ ball z ρ ⊆ T → z ∈ O T :=
    fun T z ρ hρ h => mem_iUnion.2 ⟨z, mem_iUnion.2 ⟨ρ, mem_iUnion.2 ⟨h, mem_ball_self hρ⟩⟩⟩
  have hcov : C ⊆ O L ∪ O R := fun z hz => by
    obtain ⟨ρ, hρ, h | h⟩ := h2 z hz
    · exact Or.inl (hmem L z ρ hρ h.1)
    · exact Or.inr (hmem R z ρ hρ h.1)
  have hz₁O : z₁ ∈ O L := by
    obtain ⟨ρ, hρ, h | h⟩ := h2 z₁ hz₁
    · exact hmem L z₁ ρ hρ h.1
    · exact absurd (h.2 h₁u.1 h₁u.2) (disjoint_left.1 hS.disj h₁)
  have hz₂O : z₂ ∈ O R := by
    obtain ⟨ρ, hρ, h | h⟩ := h2 z₂ hz₂
    · exact absurd (h.2 h₂.1 h₂.2) hc
    · exact hmem R z₂ ρ hρ h.1
  obtain ⟨w, hwC, hwL, hwR⟩ :=
    hC (O L) (O R) (hOo L) (hOo R) hcov ⟨z₁, hz₁, hz₁O⟩ ⟨z₂, hz₂, hz₂O⟩
  simp only [hO, mem_iUnion] at hwL hwR
  obtain ⟨a, ra, ha, hwa⟩ := hwL
  obtain ⟨b, rb, hb, hwb⟩ := hwR
  obtain ⟨v, ⟨hva, hvb⟩, hvΩ⟩ := mem_closure_iff_nhds.1 (h1 hwC) _
    ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hwa, hwb⟩)
  exact disjoint_left.1 hS.disj (ha ⟨hvΩ, hva⟩) (hb ⟨hvΩ, hvb⟩)

/-- At a point off the set, a whole half disc is on one side. -/
theorem far_side {A L R Ω : Set ℂ} (hS : Sides A L R) (hA : IsClosed A) (hΩ : Ω ⊆ uhp) {z : ℂ}
    (hzA : z ∉ A) :
    ∃ ρ > 0, (Ω ∩ ball z ρ ⊆ L ∧ (z ∈ uhp → z ∉ A → z ∈ L)) ∨
      (Ω ∩ ball z ρ ⊆ R ∧ (z ∈ uhp → z ∉ A → z ∈ R)) := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hA.isOpen_compl z hzA
  have hC : IsPreconnected (ball z ρ ∩ uhp) :=
    ((convex_ball z ρ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hCH : ball z ρ ∩ uhp ⊆ uhp \ A := fun w hw => ⟨hw.2, hb hw.1⟩
  refine ⟨ρ, hρ, ?_⟩
  rcases hS.subset_or_subset hC hCH with h | h
  · exact Or.inl ⟨fun w hw => h ⟨hw.2, hΩ hw.1⟩, fun hzH _ => h ⟨mem_ball_self hρ, hzH⟩⟩
  · exact Or.inr ⟨fun w hw => h ⟨hw.2, hΩ hw.1⟩, fun hzH _ => h ⟨mem_ball_self hρ, hzH⟩⟩

/-- A proper curve maps closed sets of times to closed sets. -/
theorem isClosed_image_of_proper {E : ℝ≥0 → ℂ} (hE : IsProperCurve E) {s : Set ℝ≥0}
    (hs : IsClosed s) : IsClosed (E '' s) := by
  refine isClosed_image_of_isCompact_norm_le hE.1 (fun R => ?_) hs
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hE.2.2.2.eventually_gt_atTop R)
  refine (isCompact_Icc (a := 0) (b := T)).of_isClosed_subset
    (isClosed_le (continuous_norm.comp hE.1) continuous_const) fun t ht => ⟨zero_le, ?_⟩
  by_contra hc'
  exact absurd (hT t (le_of_not_ge hc')) (not_lt.2 ht)

/-- At a point of `M` after the contact, the part of the chart side near it is on one side of the
whole line. -/
theorem near_side {S : (ℝ≥0 → ℂ) → Set ℂ} (hS : S = leftSide ∨ S = rightSide)
    {M E α' : ℝ≥0 → ℂ} {ζM : ℝ≥0∞} {xM : ℝ} (hM : GoodLine M ζM xM) (hE : IsProperCurve E)
    (hEM : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζM → E s = M s) (hα' : IsProperCurve α')
    (hα'0 : (α' 0).im = 0) {K : Set ℂ} (hK : IsCompact K) (hKh : IsHPHull (fillH K))
    {φ : ℂ → ℂ} {p : ℂ} (hφ : IsActiveChart (uhp \ fillH K) p φ)
    (hpc : p ∈ closure (uhp \ fillH K)) (hpn : p ∉ uhp \ fillH K) {s₀ u : ℝ≥0}
    (hu : ((s₀ + u : ℝ≥0) : ℝ≥0∞) < ζM) (hMK : M '' Icc 0 s₀ ⊆ K)
    (hα : ∀ w ≤ u, M (s₀ + w) ∈ closure (uhp \ fillH K) ∧
      Tendsto φ (𝓝[uhp \ fillH K] (M (s₀ + w))) (𝓝 (α' w)))
    {r : ℝ≥0} (hs₀r : s₀ < r) (hru : r < s₀ + u) (hzK : M r ∉ K) :
    ∃ ρ > 0,
      {w | w ∈ uhp \ fillH K ∧ φ w ∈ S α' ∧ w ∉ E '' Ici (s₀ + u)} ∩ ball (M r) ρ
          ⊆ leftSide E ∩ uhp ∨
        {w | w ∈ uhp \ fillH K ∧ φ w ∈ S α' ∧ w ∉ E '' Ici (s₀ + u)} ∩ ball (M r) ρ
          ⊆ rightSide E ∩ uhp := by
  have hrζ : (r : ℝ≥0∞) ≤ ζM := le_life hru.le hu.le
  have hEr : E r = M r := hEM r hrζ
  have hE00 : E 0 = M 0 := hEM 0 (by simp)
  have h0E : (E 0).im = 0 := by rw [hE00, hM.zero]; simp
  set F0 : Set ℂ := K ∪ E '' Ici (s₀ + u) ∪ {w | w.re = (E 0).re ∧ w.im ≤ (E 0).im} with hF0
  have hF0c : IsClosed F0 :=
    (hK.isClosed.union (isClosed_image_of_proper hE isClosed_Ici)).union
      ((isClosed_eq continuous_re continuous_const).inter
        (isClosed_le continuous_im continuous_const))
  have hzF : M r ∉ F0 := by
    rintro ((h | ⟨s, hs, hsz⟩) | ⟨hre, him⟩)
    · exact hzK h
    · have : s = r := hE.2.1 (hsz.trans hEr.symm)
      exact absurd (this ▸ hs : s₀ + u ≤ r) (not_le.2 hru)
    · rw [h0E] at him
      have h1 : (M r).im = (E 0).im := by
        rw [h0E]
        exact le_antisymm him (hM.im_nonneg hrζ)
      have : r = 0 := hE.2.1 (hEr.trans (Complex.ext hre h1))
      exact absurd (this ▸ hs₀r) not_lt_zero
  obtain ⟨ρ0, hρ0, hb0⟩ := Metric.isOpen_iff.1 hF0c.isOpen_compl (M r) hzF
  set w₀ := r - s₀ with hw₀
  have hsw : s₀ + w₀ = r := add_tsub_cancel_of_le hs₀r.le
  have hwu : w₀ ≤ u := tsub_le_iff_left.2 hru.le
  have hzc : M r ∈ closure (uhp \ fillH K) := hsw ▸ (hα w₀ hwu).1
  obtain ⟨r1, G, hr1, hr1ρ, hbD, hGd, hGi, hGφ⟩ := exists_chart_extension hK.isClosed hKh hφ hpc
    hpn hzc hρ0 (disjoint_left.2 fun x hx hxK => hb0 hx (Or.inl (Or.inl hxK)))
  have hGc : ∀ x ∈ ball (M r) r1, ContinuousAt G x := fun x hx =>
    hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
  have hGα : ∀ x ∈ ball (M r) r1, 0 ≤ x.im → ∀ w' ≤ u, x = M (s₀ + w') → G x = α' w' := by
    intro x hx hxim w' hw' hxw
    have hxc : x ∈ closure (ball (M r) r1 ∩ uhp) := by
      refine isOpen_ball.inter_closure ⟨hx, ?_⟩
      have e : closure uhp = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [e]
      exact hxim
    have : (𝓝[ball (M r) r1 ∩ uhp] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxc
    have h1 : Tendsto φ (𝓝[ball (M r) r1 ∩ uhp] x) (𝓝 (α' w')) := by
      rw [hxw]
      exact (hα w' hw').2.mono_left (nhdsWithin_mono _ hbD)
    have h2 : Tendsto G (𝓝[ball (M r) r1 ∩ uhp] x) (𝓝 (G x)) :=
      (hGc x hx).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (h2.congr' (eventually_mem_nhdsWithin.mono fun y hy => hGφ hy)) h1
  have hq : G (M r) = α' w₀ :=
    hGα _ (mem_ball_self hr1) (hM.im_nonneg hrζ) w₀ hwu (by rw [hsw])
  have hVo : IsOpen (G '' ball (M r) r1) := by
    have h := (QuantumZipper.CA.univalentOPH isOpen_ball hGd hGi).open_target
    rwa [QuantumZipper.CA.univalentOPH_target] at h
  obtain ⟨Q, hQc, hQs, hQσ, hQev⟩ := side_facts hS hα' hα'0 w₀ (V := G '' ball (M r) r1)
    (hVo.mem_nhds (hq ▸ mem_image_of_mem G (mem_ball_self hr1)))
  have hinv := isConformalBijection_invFunOn (g := G) (D := ball (M r) r1)
    (V := G '' ball (M r) r1) isOpen_ball ⟨hGd, hGi.bijOn_image⟩
  set P := invFunOn G (ball (M r) r1) '' Q with hP
  have hPc : IsPreconnected P :=
    hQc.image _ (hinv.1.continuousOn.mono fun y hy => (hQs hy).2)
  have hPm : ∀ x ∈ P, x ∈ ball (M r) r1 ∧ G x ∈ Q := by
    rintro _ ⟨y, hy, rfl⟩
    have hyV := (hQs hy).2
    refine ⟨hinv.2.mapsTo hyV, ?_⟩
    rwa [invFunOn_eq (show ∃ a ∈ ball (M r) r1, G a = y from hyV)]
  have hPE : P ⊆ (seedRayClosure E)ᶜ := by
    intro x hx hxs
    obtain ⟨hxb, hGx⟩ := hPm x hx
    have hxF : x ∉ F0 := hb0 (ball_subset_ball hr1ρ hxb)
    rcases hxs with ⟨s, rfl⟩ | hray
    · have hs1 : s < s₀ + u := lt_of_not_ge fun h => hxF (Or.inl (Or.inr ⟨s, h, rfl⟩))
      have hEs := hEM s (le_life hs1.le hu.le)
      have hs0 : s₀ < s := lt_of_not_ge fun h =>
        hxF (Or.inl (Or.inl (hMK ⟨s, ⟨zero_le, h⟩, hEs.symm⟩)))
      have h := hGα (E s) hxb (hE.2.2.1 s) (s - s₀) (tsub_le_iff_left.2 hs1.le)
        (by rw [add_tsub_cancel_of_le hs0.le, hEs])
      exact hQσ hGx (h ▸ Or.inl ⟨_, rfl⟩)
    · exact hxF (Or.inr hray)
  have hside : P ⊆ leftSide E ∨ P ⊆ rightSide E :=
    hPc.subset_or_subset (isOpen_left hE) (isOpen_right hE) (disjoint_leftSide_rightSide hE h0E)
      (compl_seedRayClosure_eq hE h0E ▸ hPE)
  have hev : ∀ᶠ x in 𝓝 (M r), x ∈ ball (M r) r1 ∧ (G x ∈ S α' → G x ∈ Q) :=
    (isOpen_ball.eventually_mem (mem_ball_self hr1)).and
      ((hGc _ (mem_ball_self hr1)).tendsto.eventually (hq ▸ hQev))
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hΩP : {w | w ∈ uhp \ fillH K ∧ φ w ∈ S α' ∧ w ∉ E '' Ici (s₀ + u)} ∩ ball (M r) ρ
      ⊆ P ∩ uhp := by
    rintro x ⟨⟨hxD, hxS, -⟩, hxb⟩
    obtain ⟨hx1, hx2⟩ := h x hxb
    have hG : G x = φ x := hGφ ⟨hx1, hxD.1⟩
    exact ⟨⟨G x, hx2 (hG.symm ▸ hxS), hGi.leftInvOn_invFunOn hx1⟩, hxD.1⟩
  refine ⟨ρ, hρ, ?_⟩
  rcases hside with h' | h'
  · exact Or.inl fun x hx => ⟨h' (hΩP hx).1, (hΩP hx).2⟩
  · exact Or.inr fun x hx => ⟨h' (hΩP hx).1, (hΩP hx).2⟩

/-- A time after which the line no longer visits a compact set that misses its end point. -/
theorem exists_time_bound {M : ℝ≥0 → ℂ} {ζM : ℝ≥0∞} {xM : ℝ} (hM : GoodLine M ζM xM) {C : Set ℂ}
    (hC : IsCompact C) {s₀ : ℝ≥0} (hs : (s₀ : ℝ≥0∞) < ζM)
    (hend : ∀ T : ℝ≥0, (T : ℝ≥0∞) = ζM → M T ∉ C) :
    ∃ r₁ : ℝ≥0, s₀ < r₁ ∧ (r₁ : ℝ≥0∞) < ζM ∧
      ∀ r : ℝ≥0, (r : ℝ≥0∞) ≤ ζM → M r ∈ C → r < r₁ := by
  by_cases hζ : ζM = ⊤
  · obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hM.trans hζ).eventually_gt_atTop R)
    refine ⟨max T s₀ + 1, (le_max_right _ _).trans_lt (lt_add_one _), hζ ▸ ENNReal.coe_lt_top,
      fun r _ hr => ?_⟩
    by_contra h
    exact absurd (hR _ hr) (not_le.2 (hT r
      ((le_max_left _ _).trans (le_self_add.trans (not_lt.1 h)))))
  · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hζ
    have hT' : (T : ℝ≥0∞) = ζM := hT
    have hcl : IsClosed (Icc 0 T ∩ M ⁻¹' C) :=
      (hM.cont.mono (GoodLine.Icc_subset hT'.le)).preimage_isClosed_of_isClosed isClosed_Icc
        hC.isClosed
    have hDc : IsCompact (insert s₀ (Icc 0 T ∩ M ⁻¹' C)) :=
      (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).insert s₀
    obtain ⟨m, hm, hmax⟩ := hDc.exists_isGreatest (insert_nonempty _ _)
    have hmT : m < T := by
      rcases hm with rfl | ⟨hm, hmC⟩
      · exact ENNReal.coe_lt_coe.1 (hT'.symm ▸ hs)
      · exact lt_of_le_of_ne hm.2 fun e => hend T hT' (e ▸ hmC)
    obtain ⟨r₁, h1, h2⟩ := exists_between hmT
    refine ⟨r₁, (hmax (mem_insert _ _)).trans_lt h1, hT' ▸ ENNReal.coe_lt_coe.2 h2,
      fun r hr hrC => (hmax (mem_insert_of_mem _ ⟨⟨zero_le, ?_⟩, hrC⟩)).trans_lt h1⟩
    exact ENNReal.coe_le_coe.1 (hT'.symm ▸ hr)

/-! ## One side -/

/-- **After the contact the second line stays on one side.**  `hchart` gives, in a chart of the
domain left of the two initial pieces, the order of the images; `hend` says that `N` does not pass
through the end point of `M`. -/
theorem lines_one_side {M N : ℝ≥0 → ℂ} {ζM ζN : ℝ≥0∞} {xM xN : ℝ} (hM : GoodLine M ζM xM)
    (hN : GoodLine N ζN xN) {s₀ t₀ : ℝ≥0} (hs₀ : (s₀ : ℝ≥0∞) ≤ ζM) (ht₀ : (t₀ : ℝ≥0∞) ≤ ζN)
    (hc : M s₀ = N t₀)
    (hfirst : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζM → (t : ℝ≥0∞) ≤ ζN → M s = N t → s₀ ≤ s ∧ t₀ ≤ t)
    (hend : (s₀ : ℝ≥0∞) < ζM → ∀ T : ℝ≥0, (T : ℝ≥0∞) = ζM →
      ∀ t : ℝ≥0, t₀ < t → (t : ℝ≥0∞) < ζN → N t ≠ M T)
    (hchart : (s₀ : ℝ≥0∞) < ζM → (t₀ : ℝ≥0∞) < ζN →
      ∃ S : (ℝ≥0 → ℂ) → Set ℂ, (S = leftSide ∨ S = rightSide) ∧ ∃ φ : ℂ → ℂ,
        IsActiveChart (uhp \ fillH (M '' Icc 0 s₀ ∪ N '' Icc 0 t₀)) (M s₀) φ ∧
        ∃ α β : ℝ≥0 → ℂ,
          (∀ u : ℝ≥0, ((s₀ + u : ℝ≥0) : ℝ≥0∞) < ζM →
            M (s₀ + u) ∈ closure (uhp \ fillH (M '' Icc 0 s₀ ∪ N '' Icc 0 t₀)) ∧
              Tendsto φ (𝓝[uhp \ fillH (M '' Icc 0 s₀ ∪ N '' Icc 0 t₀)] (M (s₀ + u)))
                (𝓝 (α u))) ∧
          (∀ v : ℝ≥0, ((t₀ + v : ℝ≥0) : ℝ≥0∞) < ζN →
            N (t₀ + v) ∈ closure (uhp \ fillH (M '' Icc 0 s₀ ∪ N '' Icc 0 t₀)) ∧
              Tendsto φ (𝓝[uhp \ fillH (M '' Icc 0 s₀ ∪ N '' Icc 0 t₀)] (N (t₀ + v)))
                (𝓝 (β v))) ∧
          ∀ u v : ℝ≥0, ((s₀ + u : ℝ≥0) : ℝ≥0∞) < ζM → ((t₀ + v : ℝ≥0) : ℝ≥0∞) < ζN →
            ∃ α' : ℝ≥0 → ℂ, IsProperCompletion α u α' ∧ ∀ w ≤ v, β w ∈ closure (S α')) :
    ∃ L R, Sides (trace M ζM) L R ∧ trace N ζN ∩ L ⊆ N '' Iic t₀ := by
  obtain ⟨E, hE, hEM, hEt, -⟩ := hM.exists_proper
  have hEr : ∀ s : ℝ≥0, ¬ (s : ℝ≥0∞) ≤ ζM → (E s).im = 0 := fun s hs => by
    obtain ⟨-, -, h, -⟩ := hEt s hs
    exact h
  have hSides := sides_of_proper hM hE hEM hEr
  have hnK : ∀ t : ℝ≥0, t₀ < t → (t : ℝ≥0∞) ≤ ζN → N t ∉ M '' Icc 0 s₀ ∪ N '' Icc 0 t₀ := by
    rintro t htt htζ (⟨s, hs, he⟩ | ⟨t', ht', he⟩)
    · have h := hfirst s t (le_life hs.2 hs₀) htζ he
      rw [le_antisymm hs.2 h.1, hc] at he
      exact htt.ne (hN.inj ht₀ htζ he)
    · have := hN.inj (le_life ht'.2 ht₀) htζ he
      exact absurd ht'.2 (not_le.2 (this.symm ▸ htt))
  have hlow : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζN → N t ∈ uhp → (t : ℝ≥0∞) < ζN := fun t ht h =>
    lt_of_le_of_ne ht fun e => (ne_of_gt (show 0 < (N t).im from h)) (hN.endReal t e)
  have key : ∀ t₁ t₂ : ℝ≥0, t₀ < t₁ → t₀ < t₂ → (t₁ : ℝ≥0∞) < ζN → (t₂ : ℝ≥0∞) < ζN →
      N t₁ ∈ leftSide E ∩ uhp → N t₂ ∈ uhp \ trace M ζM → N t₂ ∈ leftSide E ∩ uhp := by
    intro t₁ t₂ h1 h2 h1ζ h2ζ hL hU
    have hlo : t₀ < min t₁ t₂ := lt_min h1 h2
    have hhi : ((max t₁ t₂ : ℝ≥0) : ℝ≥0∞) < ζN := by
      rcases max_choice t₁ t₂ with h | h <;> rw [h] <;> assumption
    obtain ⟨a, ha0, halo⟩ := exists_between hlo
    obtain ⟨b, hib, hbζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hhi
    rw [ENNReal.coe_lt_coe] at hib
    have hJζ : ∀ t ∈ Icc a b, (t : ℝ≥0∞) < ζN := fun t ht =>
      (ENNReal.coe_le_coe.2 ht.2).trans_lt hbζ
    have hsubJ : Icc (min t₁ t₂) (max t₁ t₂) ⊆ Icc a b := Icc_subset_Icc halo.le hib.le
    have hC : IsPreconnected (N '' Icc (min t₁ t₂) (max t₁ t₂)) :=
      isPreconnected_Icc.image _ (hN.cont.mono fun t ht => (hJζ t (hsubJ ht)).le)
    have hz₁ : N t₁ ∈ N '' Icc (min t₁ t₂) (max t₁ t₂) :=
      ⟨t₁, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
    have hz₂ : N t₂ ∈ N '' Icc (min t₁ t₂) (max t₁ t₂) :=
      ⟨t₂, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
    have hCim : ∀ z ∈ N '' Icc (min t₁ t₂) (max t₁ t₂), 0 ≤ z.im := by
      rintro _ ⟨t, ht, rfl⟩
      exact hN.im_nonneg (hJζ t (hsubJ ht)).le
    have hclH : closure uhp = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    refine ⟨?_, hU.1⟩
    by_cases hs : (s₀ : ℝ≥0∞) < ζM
    swap
    · have hsζ : (s₀ : ℝ≥0∞) = ζM := le_antisymm hs₀ (not_lt.1 hs)
      have hfar : ∀ z ∈ N '' Icc (min t₁ t₂) (max t₁ t₂), z ∉ trace M ζM := by
        rintro _ ⟨t, ht, rfl⟩ ⟨s, hsm, he⟩
        have htt : t₀ < t := hlo.trans_le ht.1
        refine hnK t htt (hJζ t (hsubJ ht)).le (Or.inl ⟨s, ⟨zero_le, ?_⟩, he⟩)
        exact ENNReal.coe_le_coe.1 (hsζ.symm ▸ hsm)
      have := same_side (Ω := uhp) hSides hC (fun z hz => hclH.symm ▸ hCim z hz)
        (fun z hz => far_side hSides hM.isClosed_trace subset_rfl (hfar z hz))
        hz₁ hz₂ hL hU
      exact this.1
    have ht₀ζ : (t₀ : ℝ≥0∞) < ζN := (ENNReal.coe_le_coe.2 h1.le).trans_lt h1ζ
    obtain ⟨r₁, hs₀r, hrζ, hr⟩ := exists_time_bound hM
      (isCompact_Icc.image_of_continuousOn (hN.cont.mono fun t ht => (hJζ t ht).le)
        : IsCompact (N '' Icc a b)) hs fun T hT => by
        rintro ⟨t, ht, he⟩
        exact hend hs T hT t (ha0.trans_le ht.1) (hJζ t ht) he
    set u := r₁ - s₀ with hu
    have hsu : s₀ + u = r₁ := add_tsub_cancel_of_le hs₀r.le
    have htb : t₀ < b := hlo.trans_le ((min_le_left _ _).trans ((le_max_left _ _).trans hib.le))
    have htv : t₀ + (b - t₀) = b := add_tsub_cancel_of_le htb.le
    obtain ⟨S, hS, φ, hφ, α, β, hα, hβ, hord⟩ := hchart hs ht₀ζ
    obtain ⟨α', hα', hβα⟩ := hord u (b - t₀) (hsu.symm ▸ hrζ) (htv.symm ▸ hbζ)
    set K := M '' Icc 0 s₀ ∪ N '' Icc 0 t₀ with hKdef
    have hK : IsCompact K := (hM.compact_Icc hs₀).union (hN.compact_Icc ht₀)
    have hKh : IsHPHull (fillH K) := by
      have e : InteractingSLE.Restart.joinPath M s₀ N t₀ '' Icc 0 ((s₀ : ℝ) + t₀) = K :=
        InteractingSLE.Restart.image_joinPath hc
      rw [← e]
      refine InteractingSLE.YuanCharacterisation.isHPHull_fillH_image_of_im
        (InteractingSLE.Restart.continuousOn_joinPath
          (hM.cont.mono (GoodLine.Icc_subset hs₀)) (hN.cont.mono (GoodLine.Icc_subset ht₀)) hc)
        (by positivity) ?_
      rw [InteractingSLE.Restart.joinPath_zero, hM.zero]
      simp
    have hDo : IsOpen (uhp \ fillH K) := hKh.2.2.1
    have hpc : M s₀ ∈ closure (uhp \ fillH K) := by
      have h := (hα 0 (by rwa [add_zero])).1
      rwa [add_zero] at h
    have hpn : M s₀ ∉ uhp \ fillH K := fun h =>
      h.2 ⟨h.1, Or.inl (subset_closure (Or.inl ⟨s₀, ⟨zero_le, le_rfl⟩, rfl⟩))⟩
    have hα0 : α 0 = 0 := by
      have : (𝓝[uhp \ fillH K] (M s₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpc
      have h := (hα 0 (by rwa [add_zero])).2
      rw [add_zero] at h
      exact tendsto_nhds_unique h hφ.2.2.1
    have hα'0 : (α' 0).im = 0 := by rw [hα'.2.2.2.2 0 zero_le, hα0, zero_im]
    have hα'P := isProperCurve_of_isProperCompletion hα'
    have hαα' : ∀ w ≤ u, M (s₀ + w) ∈ closure (uhp \ fillH K) ∧
        Tendsto φ (𝓝[uhp \ fillH K] (M (s₀ + w))) (𝓝 (α' w)) := by
      intro w hw
      rw [hα'.2.2.2.2 w hw]
      refine hα w ((ENNReal.coe_le_coe.2 ?_).trans_lt (hsu.symm ▸ hrζ : ((s₀ + u : ℝ≥0) : ℝ≥0∞) < ζM))
      exact add_le_add le_rfl hw
    set Ω := {w | w ∈ uhp \ fillH K ∧ φ w ∈ S α' ∧ w ∉ E '' Ici (s₀ + u)} with hΩ
    have hF : IsClosed (E '' Ici (s₀ + u)) := isClosed_image_of_proper hE isClosed_Ici
    have hinv := isConformalBijection_invFunOn (g := φ) (D := uhp \ fillH K) (V := uhp) hDo
      ⟨hφ.2.1, hφ.1⟩
    have h1' : ∀ t ∈ Icc a b, N t ∈ uhp → N t ∈ closure Ω := by
      intro t ht htH
      have htt : t₀ < t := ha0.trans_le ht.1
      have htv' : t₀ + (t - t₀) = t := add_tsub_cancel_of_le htt.le
      have hb' := hβ (t - t₀) (htv'.symm ▸ hJζ t ht)
      rw [htv'] at hb'
      have htD : N t ∈ uhp \ fillH K := by
        obtain ⟨ρ, hρ, hbK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl (N t)
          (hnK t htt (hJζ t ht).le)
        exact ball_inter_subset_domain hK.isClosed hb'.1 hρ
          (disjoint_left.2 fun x hx hxK => hbK hx hxK) ⟨mem_ball_self hρ, htH⟩
      have hφt : φ (N t) = β (t - t₀) := by
        have : (𝓝[uhp \ fillH K] (N t)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.1 (subset_closure htD)
        exact tendsto_nhds_unique
          ((hφ.2.1.continuousOn.continuousAt (hDo.mem_nhds htD)).tendsto.mono_left
            nhdsWithin_le_nhds) hb'.2
      have hqH : φ (N t) ∈ uhp := hφ.1.mapsTo htD
      have hqc : φ (N t) ∈ closure (S α') := hφt.symm ▸ hβα _ (tsub_le_tsub_right ht.2 _)
      have hNF : N t ∉ E '' Ici (s₀ + u) := by
        rintro ⟨s, hsm, he⟩
        by_cases hsζ : (s : ℝ≥0∞) ≤ ζM
        · have h := hr s hsζ ⟨t, ht, (hEM s hsζ ▸ he.symm : N t = M s)⟩
          exact absurd (hsu ▸ hsm : r₁ ≤ s) (not_le.2 h)
        · have h := hEr s hsζ
          rw [he] at h
          exact (ne_of_gt (show 0 < (N t).im from htH)) h
      have : (𝓝[S α'] (φ (N t))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqc
      have hHo : IsOpen uhp := isOpen_lt continuous_const continuous_im
      have hg : invFunOn φ (uhp \ fillH K) (φ (N t)) = N t := hφ.1.injOn.leftInvOn_invFunOn htD
      have htend : Tendsto (invFunOn φ (uhp \ fillH K)) (𝓝[S α'] (φ (N t))) (𝓝 (N t)) := by
        have h := (hinv.1.continuousOn.continuousAt (hHo.mem_nhds hqH)).tendsto
        rw [hg] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hHo.mem_nhds hqH),
        htend.eventually (hF.isOpen_compl.mem_nhds hNF)] with w hw1 hw2 hw3
      refine ⟨hinv.2.mapsTo hw2, ?_, hw3⟩
      rwa [invFunOn_eq (hφ.1.surjOn hw2)]
    have h1 : N '' Icc (min t₁ t₂) (max t₁ t₂) ⊆ closure Ω := by
      rintro _ ⟨t, ht, rfl⟩
      rw [← closure_closure]
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      set δ := min (min t₁ t₂ - a) (b - max t₁ t₂) with hδ
      have hδ0 : 0 < δ := lt_min (tsub_pos_of_lt halo) (tsub_pos_of_lt hib)
      obtain ⟨t', -, h3, h4, h5, h6⟩ := hN.exists_mem_H (hJζ t (hsubJ ht)).le
        (ball_mem_nhds (N t) hε) hδ0
      have hat : a ≤ t - δ := by
        refine le_tsub_of_add_le_right ?_
        calc a + δ ≤ a + (min t₁ t₂ - a) := add_le_add le_rfl (min_le_left _ _)
          _ = min t₁ t₂ := add_tsub_cancel_of_le halo.le
          _ ≤ t := ht.1
      have htb' : t + δ ≤ b := by
        calc t + δ ≤ max t₁ t₂ + (b - max t₁ t₂) := add_le_add ht.2 (min_le_right _ _)
          _ = b := add_tsub_cancel_of_le hib.le
      refine ⟨N t', h1' t' ⟨hat.trans h3, h4.trans htb'⟩ h6, ?_⟩
      rw [dist_comm]
      exact h5
    have h2' : ∀ z ∈ N '' Icc (min t₁ t₂) (max t₁ t₂), ∃ ρ > 0,
        (Ω ∩ ball z ρ ⊆ leftSide E ∩ uhp ∧
            (z ∈ uhp → z ∉ trace M ζM → z ∈ leftSide E ∩ uhp)) ∨
          (Ω ∩ ball z ρ ⊆ rightSide E ∩ uhp ∧
            (z ∈ uhp → z ∉ trace M ζM → z ∈ rightSide E ∩ uhp)) := by
      rintro _ ⟨t, ht, rfl⟩
      have htt : t₀ < t := hlo.trans_le ht.1
      have htζ : (t : ℝ≥0∞) ≤ ζN := (hJζ t (hsubJ ht)).le
      by_cases hA : N t ∈ trace M ζM
      swap
      · exact far_side hSides hM.isClosed_trace (fun w hw => hw.1.1) hA
      obtain ⟨r, hrm, he⟩ := hA
      have hsr : s₀ < r := by
        refine lt_of_le_of_ne (hfirst r t hrm htζ he).1 fun e => ?_
        rw [← e, hc] at he
        exact htt.ne (hN.inj ht₀ htζ he)
      have hrr : r < s₀ + u := hsu.symm ▸ hr r hrm ⟨t, hsubJ ht, he.symm⟩
      have hzK : M r ∉ K := he.symm ▸ hnK t htt htζ
      obtain ⟨ρ, hρ, h⟩ := near_side hS hM hE hEM hα'P hα'0 hK hKh hφ hpc hpn
        (hsu.symm ▸ hrζ) subset_union_left hαα' hsr hrr hzK
      rw [he] at h
      have hA' : N t ∈ trace M ζM := ⟨r, hrm, he⟩
      refine ⟨ρ, hρ, ?_⟩
      rcases h with h | h
      · exact Or.inl ⟨h, fun _ hn => absurd hA' hn⟩
      · exact Or.inr ⟨h, fun _ hn => absurd hA' hn⟩
    exact (same_side hSides hC h1 h2' hz₁ hz₂ hL hU).1
  by_cases h : ∃ t : ℝ≥0, t₀ < t ∧ (t : ℝ≥0∞) < ζN ∧ N t ∈ leftSide E ∩ uhp
  · refine ⟨_, _, hSides.symm, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, hR⟩
    refine ⟨t, show t ≤ t₀ from le_of_not_gt fun htt => ?_, rfl⟩
    obtain ⟨t₁, h1, h2, h3⟩ := h
    have hu : (leftSide E ∩ uhp) ∪ (rightSide E ∩ uhp) = uhp \ trace M ζM := hSides.union
    have hRu : N t ∈ uhp \ trace M ζM := hu ▸ Or.inr hR
    exact disjoint_left.1 hSides.disj (key t₁ t h1 htt h2 (hlow t ht hR.2) h3 hRu) hR
  · refine ⟨_, _, hSides, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, hL⟩
    exact ⟨t, show t ≤ t₀ from le_of_not_gt fun htt => h ⟨t, htt, hlow t ht hL.2, hL⟩, rfl⟩

end P8a

end IGBlueprint.PrintedIV
