import IGBlueprint.Lib.N4_1ChainBd
import IGBlueprint.Lib.N4_1ChainTopo
import InteractingSLE.Foundations.Loewner.ConformalImage

/-!
# Uniform clearance for the hulls inside one core

For the image chain (`N4_1Chain`). For the picture `Side Ω C p L R q` of one launch, `Side.clear` gives one compact
`Q ⊆ Ω` and one radius `ρ` that work for every hull `K ⊆ C`: a point off `K` that `g_K` sends within `ρ` of the
interval `[bv K L, bv K R]` lies in `Q`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N4_1Chain

theorem norm_mapOut_sub_le {K : Set ℂ} (hK : IsHPHull K) {r : ℝ} (hr : 0 < r)
    (hKr : K ⊆ closedBall ((0 : ℝ) : ℂ) r) {z : ℂ} (hz : z ∈ H \ K) : ‖mapOut K z - z‖ ≤ 13 * r := by
  have hg := isMapOut_mapOut hK
  rcases le_or_gt (4 * r) ‖z - ((0 : ℝ) : ℂ)‖ with h | h
  · exact (hg.norm_sub_le_of_four_mul_le hK hr hKr hz.1 h).trans (by linarith)
  · have h1 := hg.norm_sub_center_le hK hr hKr hz
    calc ‖mapOut K z - z‖ ≤ ‖mapOut K z - ((0 : ℝ) : ℂ)‖ + ‖((0 : ℝ) : ℂ) - z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 13 * r := by rw [norm_sub_rev ((0 : ℝ) : ℂ) z]; linarith

/-- The mapping-out function is `48`-Lipschitz towards a free real point. -/
theorem norm_mapOut_sub_bv_le {K : Set ℂ} (hK : IsHPHull K) {x r : ℝ} (hd : Disjoint (ball (x : ℂ) r) K)
    {z : ℂ} (hz : z ∈ ball (x : ℂ) (r / 2) ∩ H) : ‖mapOut K z - ((bv K x : ℝ) : ℂ)‖ ≤ 48 * ‖z - x‖ := by
  have hr : 0 < r := by
    have := dist_nonneg.trans_lt hz.1
    linarith
  have hne := InteractingSLE.Theorem14.SB.Fm.neBot_nhdsWithin_H_real x
  have h1 := (tendsto_const_nhds (x := mapOut K z)).sub (tendsto_bv hK ⟨r, hr, hd⟩)
  have h2 : Tendsto (fun w : ℂ => 48 * ‖z - w‖) (𝓝[H] (x : ℂ)) (𝓝 (48 * ‖z - x‖)) := by
    have : Continuous fun w : ℂ => 48 * ‖z - w‖ := by fun_prop
    exact (this.tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1.norm h2 ?_
  filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (x : ℂ) (half_pos hr))] with w hw
  exact (isMapOut_mapOut hK).norm_sub_le_of_disjoint hK hd ⟨hw.2, hw.1⟩ hz

theorem isFree_of_notMem {C : Set ℂ} (hC : IsClosed C) {x : ℝ} (hx : (x : ℂ) ∉ C) : IsFree C x := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 hC.isOpen_compl _ hx
  exact ⟨r, hr, Set.disjoint_left.2 fun z hz => hs hz⟩

namespace Side

variable {Ω C : Set ℂ} {p L R q : ℝ}

theorem free_left (h : Side Ω C p L R q) {x : ℝ} (hx : x ≤ L) : IsFree C x :=
  isFree_of_notMem h.comp.isClosed fun hxC => absurd (h.flat x hxC).1 (not_lt.2 hx)

theorem free_right (h : Side Ω C p L R q) {x : ℝ} (hx : R ≤ x) : IsFree C x :=
  isFree_of_notMem h.comp.isClosed fun hxC => absurd (h.flat x hxC).2 (not_lt.2 hx)

/-- **Uniform clearance.** -/
theorem clear (h : Side Ω C p L R q) : ∃ (ρ m : ℝ) (Q : Set ℂ), 0 < ρ ∧ 0 < m ∧ IsCompact Q ∧ Q ⊆ Ω ∧
    ∀ K, IsHPHull K → K ⊆ C → bv K L < bv K R ∧ (∀ z ∈ H \ K, ‖mapOut K z - z‖ ≤ m) ∧
      |bv K L| ≤ m ∧ |bv K R| ≤ m ∧
      ∀ z ∈ H \ K, ∀ y ∈ Icc (bv K L) (bv K R), ‖mapOut K z - y‖ < ρ → z ∈ Q := by
  obtain ⟨r₀, hr₀⟩ := h.bdd.subset_closedBall ((0 : ℝ) : ℂ)
  set r : ℝ := max r₀ (max 1 (max |L| |R|)) with hr
  have hrpos : 0 < r := lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_right _ _))
  have hLr : |L| ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hRr : |R| ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hΩr : Ω ⊆ closedBall ((0 : ℝ) : ℂ) r := hr₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  set M := C ∩ H with hM
  have hMh : IsHPHull M := h.hullC
  -- the closed set outside `Ω`
  set T : Set ℂ := {z | 0 ≤ z.im} \ Ω with hT
  have hTc : IsClosed T := by
    refine isOpen_compl_iff.1 (Metric.isOpen_iff.2 fun z hz => ?_)
    rcases lt_or_ge z.im 0 with h0 | h0
    · obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 (isOpen_lt Complex.continuous_im continuous_const) z h0
      exact ⟨ε, hε, fun w hw hwT =>
        absurd (show 0 ≤ w.im from hwT.1) (not_le.2 (show w.im < 0 from hs hw))⟩
    · have hzΩ : z ∈ Ω := by
        by_contra hzΩ
        exact hz ⟨h0, hzΩ⟩
      obtain ⟨ε, hε, hs⟩ := h.rel z hzΩ
      exact ⟨ε, hε, fun w hw hwT => hwT.2 (hs w hw hwT.1)⟩
  set S : Set ℂ := C ∪ (fun x : ℝ => (x : ℂ)) '' Icc L R with hS
  have hSc : IsCompact S := h.comp.union (isCompact_Icc.image Complex.continuous_ofReal)
  have hSΩ : S ⊆ Ω := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact h.sub hz
    · exact h.seg hx.1 hx.2
  have hST : Disjoint S T := Set.disjoint_left.2 fun z hz hzT => hzT.2 (hSΩ hz)
  obtain ⟨δ, hδ, hδd⟩ := hST.exists_cthickenings hSc hTc
  set η : ℝ := δ / 4 with hη
  have hηpos : 0 < η := by positivity
  -- points near `T` are far from `S`
  have hfar : ∀ z ∈ thickening η T, ∀ s ∈ S, 3 * η ≤ dist z s := by
    intro z hz s hs
    by_contra hcon
    rw [not_le] at hcon
    refine Set.disjoint_left.1 hδd (?_ : z ∈ cthickening δ S) ?_
    · exact mem_cthickening_of_dist_le z s δ S hs (by linarith)
    · exact thickening_subset_cthickening _ _ (thickening_mono (by linarith) _ hz)
  -- the uniform lower bound for the boundary values
  have hLη : L - η ≤ L := by linarith
  have hRη : R ≤ R + η := by linarith
  have hc₁ : 0 < bv M L - bv M (L - η) := sub_pos.2
    (strictMonoOn_bv hMh (convex_Iic L) (fun x hx => (h.free_left hx).mono inter_subset_left)
      (show L - η ∈ Iic L from hLη) (show L ∈ Iic L from le_refl L) (by linarith))
  have hc₂ : 0 < bv M (R + η) - bv M R := sub_pos.2
    (strictMonoOn_bv hMh (convex_Ici R) (fun x hx => (h.free_right hx).mono inter_subset_left)
      (show R ∈ Ici R from le_refl R) (show R + η ∈ Ici R from hRη) (by linarith))
  set c : ℝ := min (bv M L - bv M (L - η)) (bv M (R + η) - bv M R) with hc
  have hcpos : 0 < c := lt_min hc₁ hc₂
  set η' : ℝ := min (η / 2) (c / 96) with hη'
  have hη'pos : 0 < η' := lt_min (by positivity) (by positivity)
  -- the compact set of high points near `T`
  set Z : Set ℂ := (closedBall ((0 : ℝ) : ℂ) (30 * r) ∩ {z | η' ≤ z.im}) \ thickening (3 * η) S with hZ
  have hZc : IsCompact Z := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)).diff isOpen_thickening
  have hZM : Z ⊆ H \ M := fun z hz => ⟨lt_of_lt_of_le hη'pos hz.1.2, fun hzM => hz.2
    (self_subset_thickening (by positivity) _ (Or.inl hzM.1))⟩
  have hcont : ContinuousOn (fun z => (mapOut M z).im) Z :=
    Complex.continuous_im.comp_continuousOn ((isMapOut_mapOut hMh).1.1.continuousOn.mono hZM)
  obtain ⟨ε₂, hε₂, hε₂Z⟩ : ∃ ε₂ > 0, ∀ z ∈ Z, ε₂ ≤ (mapOut M z).im := by
    rcases Z.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by rw [he] at hz; exact absurd hz (notMem_empty _)⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hZc.exists_isMinOn hne hcont
      exact ⟨_, mapOut_mem hMh (hZM hz₀), fun z hz => hmin hz⟩
  refine ⟨min (3 * r) (min ε₂ (c / 2)), 14 * r,
    (closedBall ((0 : ℝ) : ℂ) (30 * r) ∩ {z | 0 ≤ z.im}) \ thickening η T,
    lt_min (by positivity) (lt_min hε₂ (by positivity)), by positivity,
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).diff
      isOpen_thickening, ?_, ?_⟩
  · intro z hz
    by_contra hzΩ
    exact hz.2 (self_subset_thickening hηpos _ ⟨hz.1.2, hzΩ⟩)
  intro K hK hKC
  have hKM : K ⊆ M := fun z hz => ⟨hKC hz, hK.1 hz⟩
  have hKr : K ⊆ closedBall ((0 : ℝ) : ℂ) r := hKC.trans (h.sub.trans hΩr)
  have hmove : ∀ z ∈ H \ K, ‖mapOut K z - z‖ ≤ 13 * r := fun z hz => norm_mapOut_sub_le hK hrpos hKr hz
  have hfl : ∀ x ≤ L, IsFree K x := fun x hx => (h.free_left hx).mono hKC
  have hfr : ∀ x, R ≤ x → IsFree K x := fun x hx => (h.free_right hx).mono hKC
  have hbv : ∀ x, IsFree K x → |bv K x - x| ≤ 13 * r := fun x hx => by
    obtain ⟨s, hs, hd⟩ := hx
    exact InteractingSLE.Theorem14.SB.Fm.abs_bdryVal_sub_le hK hmove hs hd
  have hbL : |bv K L| ≤ 14 * r := by
    have h1 := hbv L (hfl L le_rfl)
    rw [abs_le] at h1 hLr ⊢
    constructor <;> linarith [h1.1, h1.2, hLr.1, hLr.2]
  have hbR : |bv K R| ≤ 14 * r := by
    have h1 := hbv R (hfr R le_rfl)
    rw [abs_le] at h1 hRr ⊢
    constructor <;> linarith [h1.1, h1.2, hRr.1, hRr.2]
  refine ⟨bv_lt_bv hK h.LR hfl (hfr R le_rfl) hmove, fun z hz => (hmove z hz).trans (by linarith), hbL, hbR, ?_⟩
  intro z hz y hy hzy
  have hzi : 0 < z.im := hz.1
  have hy14 : |y| ≤ 14 * r := by
    rw [abs_le] at hbL hbR ⊢
    exact ⟨hbL.1.trans hy.1, hy.2.trans hbR.2⟩
  have hz30 : z ∈ closedBall ((0 : ℝ) : ℂ) (30 * r) := by
    rw [mem_closedBall, Complex.ofReal_zero, dist_zero_right]
    have h1 := hmove z hz
    have h2 : ‖mapOut K z - y‖ < 3 * r := hzy.trans_le (min_le_left _ _)
    have h3 : ‖(y : ℂ)‖ ≤ 14 * r := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have h4 : z = (y : ℂ) + ((mapOut K z - y) - (mapOut K z - z)) := by ring
    rw [h4]
    calc _ ≤ ‖(y : ℂ)‖ + ‖(mapOut K z - y) - (mapOut K z - z)‖ := norm_add_le _ _
      _ ≤ ‖(y : ℂ)‖ + (‖mapOut K z - y‖ + ‖mapOut K z - z‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ 30 * r := by linarith
  refine ⟨⟨hz30, hzi.le⟩, fun hzT => ?_⟩
  have hfz := hfar z hzT
  rcases le_or_gt η' z.im with hhigh | hlow
  · -- a high point
    have hzZ : z ∈ Z := ⟨⟨hz30, hhigh⟩, fun hzS => by
      obtain ⟨s, hs, hzs⟩ := mem_thickening_iff.1 hzS
      exact absurd hzs (not_lt.2 (hfz s hs))⟩
    have h1 := (hε₂Z z hzZ).trans (im_mapOut_le hK hMh hKM (hZM hzZ))
    have h2 := Complex.abs_im_le_norm (mapOut K z - y)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    have h3 : ‖mapOut K z - y‖ < ε₂ := hzy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith [le_abs_self (mapOut K z).im]
  · -- a low point
    have hzre : ‖z - (z.re : ℂ)‖ = z.im := by
      have : z - (z.re : ℂ) = ((z.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzi]
    have hη2 : η' ≤ η / 2 := min_le_left _ _
    have hfx : ∀ s ∈ S, 2 * η ≤ dist (z.re : ℂ) s := by
      intro s hs
      have h1 := hfz s hs
      have h2 := dist_triangle z (z.re : ℂ) s
      rw [dist_eq_norm z (z.re : ℂ), hzre] at h2
      linarith
    have hd : Disjoint (ball (z.re : ℂ) (2 * η)) K := Set.disjoint_left.2 fun w hw hwK => by
      have := hfx w (Or.inl (hKC hwK))
      rw [mem_ball, dist_comm] at hw
      linarith
    have hlip := norm_mapOut_sub_bv_le hK hd (z := z)
      ⟨by rw [mem_ball, dist_eq_norm, hzre]; linarith, hzi⟩
    rw [hzre] at hlip
    have hre : |bv K z.re - y| ≤ ‖mapOut K z - y‖ + ‖mapOut K z - ((bv K z.re : ℝ) : ℂ)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
        show ((bv K z.re : ℝ) : ℂ) - y = (mapOut K z - y) - (mapOut K z - ((bv K z.re : ℝ) : ℂ)) by ring]
      exact norm_sub_le _ _
    have hb1 : ‖mapOut K z - y‖ < c / 2 := hzy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hb2 : 48 * z.im ≤ c / 2 := by
      have : z.im ≤ c / 96 := hlow.le.trans (min_le_right _ _)
      linarith
    have hlt : |bv K z.re - y| < c := by linarith
    have hdre : ∀ x : ℝ, dist (z.re : ℂ) (x : ℂ) = |z.re - x| := fun x => by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_ge z.re L with hzL | hzL
    · have h1 := hfx L (Or.inr ⟨L, ⟨le_rfl, h.LR.le⟩, rfl⟩)
      rw [hdre, abs_of_neg (by linarith)] at h1
      have h2 : bv K z.re ≤ bv K (L - η) := (strictMonoOn_bv hK (convex_Iic L) hfl).monotoneOn
        (show z.re ∈ Iic L from hzL.le) (show L - η ∈ Iic L from hLη) (by linarith)
      have h3 := sub_le_sub_bv hK hMh hKM hLη fun u hu => (h.free_left hu.2).mono inter_subset_left
      have h4 : c ≤ bv M L - bv M (L - η) := min_le_left _ _
      rw [abs_lt] at hlt
      linarith [hy.1, hlt.1]
    · rcases lt_or_ge R z.re with hzR | hzR
      · have h1 := hfx R (Or.inr ⟨R, ⟨h.LR.le, le_rfl⟩, rfl⟩)
        rw [hdre, abs_of_pos (by linarith)] at h1
        have h2 : bv K (R + η) ≤ bv K z.re := (strictMonoOn_bv hK (convex_Ici R) hfr).monotoneOn
          (show R + η ∈ Ici R from hRη) (show z.re ∈ Ici R from hzR.le) (by linarith)
        have h3 := sub_le_sub_bv hK hMh hKM hRη fun u hu => (h.free_right hu.1).mono inter_subset_left
        have h4 : c ≤ bv M (R + η) - bv M R := min_le_right _ _
        rw [abs_lt] at hlt
        linarith [hy.2, hlt.2]
      · have h1 := hfx z.re (Or.inr ⟨z.re, ⟨hzL, hzR⟩, rfl⟩)
        rw [dist_self] at h1
        linarith

end Side

end IGBlueprint.Lib.N4_1Chain
