import InteractingSLE.Spec.ZhanGT4.DualSeedUniformGeometry
import InteractingSLE.Spec.ZhanGT4.DualSeedUniformBound

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- No alive real point maps to any point of the interval from the
actual driver to its one integrated seed coordinate. This avoids
adding an artificial second seed to the one-force law. -/
theorem one_seed_interval_ne_gmap {W V : ℝ→ℝ} {T t x y : ℝ}
    (hW : Continuous W) (hV : IsSeedCoordinate W V T)
    (ht : t∈Icc 0 T) (hx : x∈uIcc (W t) (V t)) (hy : y≠W 0)
    {u : ℝ→ℂ} (hu : IsForwardSol W (y:ℂ) t u) :
    u t+(W t:ℂ)≠(x:ℂ) := by
  intro he
  have hre : (u t).re+W t=x := by simpa only [Complex.add_re,Complex.ofReal_re] using congrArg Complex.re he
  have ht' : t∈Icc (0:ℝ) t := ⟨ht.1,le_rfl⟩
  rcases lt_or_gt_of_ne hy with hl|hr
  · have hdriver : (u t).re+W t<W t := by linarith [QuantumZipper.re_neg_isForwardSol_real hW ht.1 hu hl t ht']
    have hseed := (hV.restrict ht.2).gmap_lt hW hl hu ht'
    exact (not_lt_of_ge hx.1) (hre ▸ lt_min hdriver hseed)
  · have hdriver : W t<(u t).re+W t := by linarith [QuantumZipper.re_pos_isForwardSol_real hW ht.1 hu hr t ht']
    have hseed := (hV.restrict ht.2).lt_gmap hW hr hu ht'
    exact (not_lt_of_ge hx.2) (hre ▸ max_lt hdriver hseed)

/-- Uniform analytic clearance of that whole interval from an
independently protected second hull. -/
theorem exists_one_seed_interval_clearance {H₁ S₂ : Set ℂ} (hH₁ : IsHPHull H₁)
    (hS₂ : Bornology.IsBounded S₂) (hS₂H : S₂⊆H) {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ a∈S₂,∀ z∈H₁,2*δ≤‖a-z‖) :
    ∃ r>0,∀ (W V : ℝ→ℝ) (T : ℝ),Continuous W→((W 0:ℝ):ℂ)∈closure H₁→
      fwdHull W T⊆H₁→IsSeedCoordinate W V T→
      ∀ t∈Icc (0:ℝ) T,∀ a∈S₂,∀ x∈uIcc (W t) (V t),r≤‖fwdMap W t a+W t-x‖ := by
  obtain ⟨r,hr,hmain⟩ := exists_le_norm_fwdMap_sub_uniform hH₁ hS₂ hS₂H hδ hsep
  refine ⟨r,hr,fun W V T hW hW0 hKH hV t ht a ha x hx=>?_⟩
  exact hmain W hW hW0 T hKH t ht a ha x fun y u hy hu=>one_seed_interval_ne_gmap hW hV ht hx hy hu

/-- Uniform lower derivative bounds throughout the interval from the driver to its one seed, with the
other curve's source to the right of a protected point. Both constants are
chosen before the drivers, coordinates, times, and image chains. -/
theorem exists_one_seed_interval_deriv_lower_right {H₁ H₂ : Set ℂ}
    (hH₁ : IsHPHull H₁) (hH₂ : IsHPHull H₂) {δ : ℝ} (hδ : 0 < δ)
    (hsepδ : ∀ a ∈ H₂, ∀ z ∈ H₁, 2 * δ ≤ ‖a - z‖)
    {q d : ℝ} (hd : 0 < d)
    (hqH : Disjoint (ball (q : ℂ) (2 * d)) (H₁ ∪ H₂)) :
    ∃ r γ : ℝ, 0 < r ∧ 0 < γ ∧
      ∀ (W₁ W₂ V : ℝ → ℝ) (s t₂ : ℝ) (a₂ W₂' : ℝ → ℝ),
        Continuous W₁ → 0 ≤ s → ((W₁ 0 : ℝ) : ℂ) ∈ closure H₁ →
        ((W₂ 0 : ℝ) : ℂ) ∈ closure H₂ → W₁ 0 < q → q < W₂ 0 →
        fwdHull W₁ s ⊆ H₁ → fwdHull W₂ t₂ ⊆ H₂ →
        IsSeedCoordinate W₁ V s →
        ImgData W₂ (fwdHull W₁ s) (fun z => fwdMap W₁ s z + W₁ s) t₂ a₂ W₂' →
        ∀ x ∈ uIcc (W₁ s) (V s),
          Disjoint (ball (x : ℂ) r)
            ((fun z => fwdMap W₁ s z + W₁ s) '' fwdHull W₂ t₂) ∧
          ∀ (R G : ℂ → ℂ) (ρ : ℝ),
            IsMapOut ((fun z => fwdMap W₁ s z + W₁ s) '' fwdHull W₂ t₂) R →
            0 < ρ → DifferentiableOn ℂ G (ball (x : ℂ) ρ) →
            EqOn G R (ball (x : ℂ) ρ ∩ H) →
            Real.exp (-(2 / γ ^ 2 * t₂)) ≤ ‖deriv G x‖ := by
  have hsepδ' : ∀ a ∈ H₁, ∀ z ∈ H₂, 2 * δ ≤ ‖a - z‖ := by
    intro a ha z hz
    rw [norm_sub_rev]
    exact hsepδ z hz a ha
  have hsep := disjoint_closure_of_le_norm_sub hδ hsepδ
  have hqH' : Disjoint (ball (q : ℂ) (2 * d)) (H₂ ∪ H₁) := by
    rwa [union_comm]
  obtain ⟨r, hr, hclear⟩ := exists_one_seed_interval_clearance
    hH₁ hH₂.2.1 hH₂.1 hδ hsepδ
  obtain ⟨r₂, hr₂, hclear₂⟩ := exists_le_norm_fwdMap_uniform
    hH₂ hH₁.2.1 hH₁.1 hδ hsepδ'
  obtain ⟨γ, hγ, hprot⟩ := exists_le_norm_fwdMap_protected hH₂ hH₁ hsep.symm hd hqH'
  refine ⟨r, γ, hr, hγ, ?_⟩
  intro W₁ W₂ V s t₂ a₂ W₂' hW₁ hs hW₁H hW₂H hWq hqW hK₁ hK₂ hV h x hx
  have ht₂ : 0 ≤ t₂ := h.pos.le
  have hsI : s ∈ Icc (0 : ℝ) s := ⟨hs, le_rfl⟩
  have ht₂I : t₂ ∈ Icc (0 : ℝ) t₂ := ⟨ht₂, le_rfl⟩
  have hclx : Disjoint (ball (x : ℂ) r)
      ((fun z => fwdMap W₁ s z + W₁ s) '' fwdHull W₂ t₂) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨w, hw, rfl⟩
    have hb := hclear W₁ V s hW₁ hW₁H hK₁ hV s hsI w (hK₂ hw) x hx
    rw [mem_ball, dist_eq_norm] at hz
    exact not_lt_of_ge hb hz
  refine ⟨hclx, ?_⟩
  have h2d : 0 < 2 * d := by positivity
  obtain ⟨uq, huq⟩ := exists_isForwardSol_of_disjoint_ball_gen hW₁ hWq.ne' hs h2d
    (hqH.mono_right (hK₁.trans subset_union_left))
  let p : ℝ := (uq s).re + W₁ s
  have hdriver : W₁ s < p := by
    dsimp [p]
    exact lt_add_of_pos_left _ (QuantumZipper.re_pos_isForwardSol_real hW₁ hs huq hWq s hsI)
  have hxp : x < p := hx.2.trans_lt (max_lt hdriver (hV.lt_gmap hW₁ hWq huq hsI))
  obtain ⟨u0, hu0, hW₂'0⟩ := h.exists_start_alive hW₁ hs (by linarith)
  have hqp := QuantumZipper.F1.isForwardSol_lt_of_lt hs hqW huq hu0 s hsI
  have hpW : p < W₂' 0 := by
    rw [hW₂'0]
    dsimp only [p]
    linarith only [hqp]
  have hτ0 : 0 ≤ a₂ t₂ := (h.mapsTo_clock_Icc ht₂I).1
  have hclx' : Disjoint (ball (x : ℂ) r) (fwdHull W₂' (a₂ t₂)) := by
    rwa [h.img t₂ ht₂I]
  obtain ⟨vx, hvx⟩ := exists_isForwardSol_of_disjoint_ball_gen h.contW'
    (hxp.trans hpW).ne hτ0 hr hclx'
  have hgap : ∀ u ∈ Icc (0 : ℝ) t₂, γ ≤ ‖fwdMap W₂' (a₂ u) x‖ := by
    intro u hu
    obtain ⟨⟨vp, hvp⟩, hpγ⟩ := hprot W₂ W₁ s t₂ a₂ W₂' h hW₁ hs hW₁H hK₂ hK₁ u hu
    rw [fwdMap_eq_of_isForwardSol hW₁ huq hsI] at hvp hpγ
    have hat := h.mapsTo_clock_Icc hu
    have hau : a₂ u ∈ Icc (0 : ℝ) (a₂ u) := ⟨hat.1, le_rfl⟩
    have hvx' := isForwardSol_restrict hvx hat.2
    have hord := QuantumZipper.F1.isForwardSol_lt_of_lt hat.1 hxp hvx' hvp (a₂ u) hau
    have hneg := QuantumZipper.re_neg_isForwardSol_real h.contW' hat.1 hvp hpW (a₂ u) hau
    have him := im_eq_zero_of_isForwardSol_real h.contW' hvp hau
    have hvpnorm : ‖vp (a₂ u)‖ = -(vp (a₂ u)).re := by
      have he : vp (a₂ u) = (((vp (a₂ u)).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simpa only [Complex.ofReal_im] using him)
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg]
      rfl
    rw [fwdMap_eq_of_isForwardSol h.contW' hvp hau, hvpnorm] at hpγ
    rw [fwdMap_eq_of_isForwardSol h.contW' hvx hat]
    exact hpγ.trans ((neg_le_neg hord.le).trans
      ((neg_le_abs _).trans (Complex.abs_re_le_norm _)))
  have hclr : ∀ u ∈ Icc (0 : ℝ) t₂,
      Disjoint (ball (W₂ u : ℂ) r₂)
        ((fun z => fwdMap W₂ u z + W₂ u) '' fwdHull W₁ s) := by
    intro u hu
    exact OwnData.disjoint_ball_of_le_norm fun z hz =>
      hclear₂ W₂ h.cont hW₂H t₂ hK₂ u hu z (hK₁ hz)
  intro R G ρ hR hρ hGd hGR
  have hmin : 0 < min ρ r := lt_min hρ hr
  exact h.exp_le_norm_deriv_reflection_at hr₂ hclr hvx hγ hgap ht₂I hR hmin
    (hclx.mono_left (ball_subset_ball (min_le_right _ _)))
    (hGd.mono (ball_subset_ball (min_le_left _ _)))
    (fun z hz => hGR ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩)


/-- Convert the enclosure estimate into uniform real derivative scales for
the reflected own-time map. The transposed image data are constructed from
the two disjoint hulls by the existing image-chain existence theorem. -/
theorem exists_one_seed_interval_own_bounds_right {H₁ H₂ : Set ℂ}
    (hH₁ : IsHPHull H₁) (hH₂ : IsHPHull H₂) {δ : ℝ} (hδ : 0 < δ)
    (hsepδ : ∀ a ∈ H₂, ∀ z ∈ H₁, 2 * δ ≤ ‖a - z‖)
    {q d : ℝ} (hd : 0 < d)
    (hqH : Disjoint (ball (q : ℂ) (2 * d)) (H₁ ∪ H₂)) (Tm : ℝ) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧
      ∀ (W₁ W₂ V : ℝ → ℝ) (T t₂ : ℝ) (a W' : ℝ → ℝ),
        OwnData W₁ (fwdHull W₂ t₂) (fun z => fwdMap W₂ t₂ z + W₂ t₂) T a W' →
        Continuous W₂ → 0 < t₂ →
        ((W₁ 0 : ℝ) : ℂ) ∈ closure H₁ → ((W₂ 0 : ℝ) : ℂ) ∈ closure H₂ →
        W₁ 0 < q → q < W₂ 0 → t₂ ≤ Tm →
        fwdHull W₁ T ⊆ H₁ → fwdHull W₂ t₂ ⊆ H₂ →
        IsSeedCoordinate W₁ V T →
        ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ uIcc (W₁ t) (V t),
          Disjoint (ball (x : ℂ) r)
            ((fun z => fwdMap W₁ t z + W₁ t) '' fwdHull W₂ t₂) ∧
          deriv (fun y : ℝ => (ownExt W₁ W' a
            (fun z => fwdMap W₂ t₂ z + W₂ t₂) t y).re) x ∈
              Icc (Real.exp (-L)) (Real.exp L) := by
  obtain ⟨r, γ, hr, hγ, hgeo⟩ :=
    exists_one_seed_interval_deriv_lower_right hH₁ hH₂ hδ hsepδ hd hqH
  let L : ℝ := 2 / γ ^ 2 * |Tm|
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨r, L, hr, hL, ?_⟩
  intro W₁ W₂ V T t₂ a W' h hW₂ ht₂ hW₁H hW₂H hWq hqW ht₂m hK₁ hK₂ hV t ht x hx
  obtain ⟨a₂, W₂', h₂⟩ := exists_imgData hW₂ ht₂
    (isHPHull_fwdHull h.cont ht.1) (isMapOut_fwdMap_gen h.cont ht.1)
    (h.disj.symm.mono (closure_mono ((QuantumZipper.fwdHull_mono).1 ht.2)) Subset.rfl)
  have hKt : fwdHull W₁ t ⊆ H₁ :=
    ((QuantumZipper.fwdHull_mono).1 ht.2).trans hK₁
  obtain ⟨hclear, hlower⟩ := hgeo W₁ W₂ V t t₂ a₂ W₂'
    h.cont ht.1 hW₁H hW₂H hWq hqW hKt hK₂
    (hV.restrict ht.2) h₂ x hx
  obtain ⟨R, hR⟩ := (h.isHPHull_E ht).exists_isMapOut
  obtain ⟨hGd, -, -, -, -, hGR⟩ := h.ownExt_props ht hclear
  have hrl : 0 < r / 2 := by positivity
  have hb := hlower R _ (r / 2) hR hrl hGd (hGR R hR)
  have hd' := h.deriv_ownExt_real ht hr hclear
  have hnorm : ‖deriv (ownExt W₁ W' a
      (fun z => fwdMap W₂ t₂ z + W₂ t₂) t) x‖ =
      (deriv (ownExt W₁ W' a (fun z => fwdMap W₂ t₂ z + W₂ t₂) t) x).re := by
    have he : deriv (ownExt W₁ W' a (fun z => fwdMap W₂ t₂ z + W₂ t₂) t) x =
        (((deriv (ownExt W₁ W' a (fun z => fwdMap W₂ t₂ z + W₂ t₂) t) x).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hd'.1)
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd'.2.1]
    rfl
  have hdx := hGd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hrl))
  have hder := hdx.hasDerivAt.real_of_complex.deriv
  refine ⟨hclear, ?_⟩
  rw [hder]
  constructor
  · apply (Real.exp_le_exp.2 ?_).trans (hnorm ▸ hb)
    dsimp only [L]
    have hh : t₂ ≤ |Tm| := ht₂m.trans (le_abs_self Tm)
    exact neg_le_neg (mul_le_mul_of_nonneg_left hh (by positivity))
  · exact hd'.2.2.trans (Real.one_le_exp hL)



/-- Uniform lower derivative bounds throughout the interval from the driver to its one seed, with the
other curve's source to the right of a protected point. Both constants are
chosen before the drivers, coordinates, times, and image chains. -/
theorem exists_one_seed_interval_deriv_lower_left {H₁ H₂ : Set ℂ}
    (hH₁ : IsHPHull H₁) (hH₂ : IsHPHull H₂) {δ : ℝ} (hδ : 0 < δ)
    (hsepδ : ∀ a ∈ H₂, ∀ z ∈ H₁, 2 * δ ≤ ‖a - z‖)
    {q d : ℝ} (hd : 0 < d)
    (hqH : Disjoint (ball (q : ℂ) (2 * d)) (H₁ ∪ H₂)) :
    ∃ r γ : ℝ, 0 < r ∧ 0 < γ ∧
      ∀ (W₁ W₂ V : ℝ → ℝ) (s t₂ : ℝ) (a₂ W₂' : ℝ → ℝ),
        Continuous W₁ → 0 ≤ s → ((W₁ 0 : ℝ) : ℂ) ∈ closure H₁ →
        ((W₂ 0 : ℝ) : ℂ) ∈ closure H₂ → W₂ 0 < q → q < W₁ 0 →
        fwdHull W₁ s ⊆ H₁ → fwdHull W₂ t₂ ⊆ H₂ →
        IsSeedCoordinate W₁ V s →
        ImgData W₂ (fwdHull W₁ s) (fun z => fwdMap W₁ s z + W₁ s) t₂ a₂ W₂' →
        ∀ x ∈ uIcc (W₁ s) (V s),
          Disjoint (ball (x : ℂ) r)
            ((fun z => fwdMap W₁ s z + W₁ s) '' fwdHull W₂ t₂) ∧
          ∀ (R G : ℂ → ℂ) (ρ : ℝ),
            IsMapOut ((fun z => fwdMap W₁ s z + W₁ s) '' fwdHull W₂ t₂) R →
            0 < ρ → DifferentiableOn ℂ G (ball (x : ℂ) ρ) →
            EqOn G R (ball (x : ℂ) ρ ∩ H) →
            Real.exp (-(2 / γ ^ 2 * t₂)) ≤ ‖deriv G x‖ := by
  have hsepδ' : ∀ a ∈ H₁, ∀ z ∈ H₂, 2 * δ ≤ ‖a - z‖ := by
    intro a ha z hz
    rw [norm_sub_rev]
    exact hsepδ z hz a ha
  have hsep := disjoint_closure_of_le_norm_sub hδ hsepδ
  have hqH' : Disjoint (ball (q : ℂ) (2 * d)) (H₂ ∪ H₁) := by
    rwa [union_comm]
  obtain ⟨r, hr, hclear⟩ := exists_one_seed_interval_clearance
    hH₁ hH₂.2.1 hH₂.1 hδ hsepδ
  obtain ⟨r₂, hr₂, hclear₂⟩ := exists_le_norm_fwdMap_uniform
    hH₂ hH₁.2.1 hH₁.1 hδ hsepδ'
  obtain ⟨γ, hγ, hprot⟩ := exists_le_norm_fwdMap_protected hH₂ hH₁ hsep.symm hd hqH'
  refine ⟨r, γ, hr, hγ, ?_⟩
  intro W₁ W₂ V s t₂ a₂ W₂' hW₁ hs hW₁H hW₂H hWq hqW hK₁ hK₂ hV h x hx
  have ht₂ : 0 ≤ t₂ := h.pos.le
  have hsI : s ∈ Icc (0 : ℝ) s := ⟨hs, le_rfl⟩
  have ht₂I : t₂ ∈ Icc (0 : ℝ) t₂ := ⟨ht₂, le_rfl⟩
  have hclx : Disjoint (ball (x : ℂ) r)
      ((fun z => fwdMap W₁ s z + W₁ s) '' fwdHull W₂ t₂) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨w, hw, rfl⟩
    have hb := hclear W₁ V s hW₁ hW₁H hK₁ hV s hsI w (hK₂ hw) x hx
    rw [mem_ball, dist_eq_norm] at hz
    exact not_lt_of_ge hb hz
  refine ⟨hclx, ?_⟩
  have h2d : 0 < 2 * d := by positivity
  obtain ⟨uq, huq⟩ := exists_isForwardSol_of_disjoint_ball_gen hW₁ hqW.ne hs h2d
    (hqH.mono_right (hK₁.trans subset_union_left))
  let p : ℝ := (uq s).re + W₁ s
  have hdriver : p < W₁ s := by
    dsimp [p]
    linarith [QuantumZipper.re_neg_isForwardSol_real hW₁ hs huq hqW s hsI]
  have hxp : p < x := (lt_min hdriver (hV.gmap_lt hW₁ hqW huq hsI)).trans_le hx.1
  obtain ⟨u0, hu0, hW₂'0⟩ := h.exists_start_alive hW₁ hs (by linarith)
  have hqp := QuantumZipper.F1.isForwardSol_lt_of_lt hs hWq hu0 huq s hsI
  have hpW : W₂' 0 < p := by
    rw [hW₂'0]
    dsimp only [p]
    linarith only [hqp]
  have hτ0 : 0 ≤ a₂ t₂ := (h.mapsTo_clock_Icc ht₂I).1
  have hclx' : Disjoint (ball (x : ℂ) r) (fwdHull W₂' (a₂ t₂)) := by
    rwa [h.img t₂ ht₂I]
  obtain ⟨vx, hvx⟩ := exists_isForwardSol_of_disjoint_ball_gen h.contW'
    (hpW.trans hxp).ne' hτ0 hr hclx'
  have hgap : ∀ u ∈ Icc (0 : ℝ) t₂, γ ≤ ‖fwdMap W₂' (a₂ u) x‖ := by
    intro u hu
    obtain ⟨⟨vp, hvp⟩, hpγ⟩ := hprot W₂ W₁ s t₂ a₂ W₂' h hW₁ hs hW₁H hK₂ hK₁ u hu
    rw [fwdMap_eq_of_isForwardSol hW₁ huq hsI] at hvp hpγ
    have hat := h.mapsTo_clock_Icc hu
    have hau : a₂ u ∈ Icc (0 : ℝ) (a₂ u) := ⟨hat.1, le_rfl⟩
    have hvx' := isForwardSol_restrict hvx hat.2
    have hord := QuantumZipper.F1.isForwardSol_lt_of_lt hat.1 hxp hvp hvx' (a₂ u) hau
    have hpos := QuantumZipper.re_pos_isForwardSol_real h.contW' hat.1 hvp hpW (a₂ u) hau
    have him := im_eq_zero_of_isForwardSol_real h.contW' hvp hau
    have hvpnorm : ‖vp (a₂ u)‖ = (vp (a₂ u)).re := by
      have he : vp (a₂ u) = (((vp (a₂ u)).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simpa only [Complex.ofReal_im] using him)
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      rfl
    rw [fwdMap_eq_of_isForwardSol h.contW' hvp hau, hvpnorm] at hpγ
    rw [fwdMap_eq_of_isForwardSol h.contW' hvx hat]
    exact hpγ.trans (hord.le.trans (Complex.re_le_norm _))
  have hclr : ∀ u ∈ Icc (0 : ℝ) t₂,
      Disjoint (ball (W₂ u : ℂ) r₂)
        ((fun z => fwdMap W₂ u z + W₂ u) '' fwdHull W₁ s) := by
    intro u hu
    exact OwnData.disjoint_ball_of_le_norm fun z hz =>
      hclear₂ W₂ h.cont hW₂H t₂ hK₂ u hu z (hK₁ hz)
  intro R G ρ hR hρ hGd hGR
  have hmin : 0 < min ρ r := lt_min hρ hr
  exact h.exp_le_norm_deriv_reflection_at hr₂ hclr hvx hγ hgap ht₂I hR hmin
    (hclx.mono_left (ball_subset_ball (min_le_right _ _)))
    (hGd.mono (ball_subset_ball (min_le_left _ _)))
    (fun z hz => hGR ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩)


/-- Convert the enclosure estimate into uniform real derivative scales for
the reflected own-time map. The transposed image data are constructed from
the two disjoint hulls by the existing image-chain existence theorem. -/
theorem exists_one_seed_interval_own_bounds_left {H₁ H₂ : Set ℂ}
    (hH₁ : IsHPHull H₁) (hH₂ : IsHPHull H₂) {δ : ℝ} (hδ : 0 < δ)
    (hsepδ : ∀ a ∈ H₂, ∀ z ∈ H₁, 2 * δ ≤ ‖a - z‖)
    {q d : ℝ} (hd : 0 < d)
    (hqH : Disjoint (ball (q : ℂ) (2 * d)) (H₁ ∪ H₂)) (Tm : ℝ) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧
      ∀ (W₁ W₂ V : ℝ → ℝ) (T t₂ : ℝ) (a W' : ℝ → ℝ),
        OwnData W₁ (fwdHull W₂ t₂) (fun z => fwdMap W₂ t₂ z + W₂ t₂) T a W' →
        Continuous W₂ → 0 < t₂ →
        ((W₁ 0 : ℝ) : ℂ) ∈ closure H₁ → ((W₂ 0 : ℝ) : ℂ) ∈ closure H₂ →
        W₂ 0 < q → q < W₁ 0 → t₂ ≤ Tm →
        fwdHull W₁ T ⊆ H₁ → fwdHull W₂ t₂ ⊆ H₂ →
        IsSeedCoordinate W₁ V T →
        ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ uIcc (W₁ t) (V t),
          Disjoint (ball (x : ℂ) r)
            ((fun z => fwdMap W₁ t z + W₁ t) '' fwdHull W₂ t₂) ∧
          deriv (fun y : ℝ => (ownExt W₁ W' a
            (fun z => fwdMap W₂ t₂ z + W₂ t₂) t y).re) x ∈
              Icc (Real.exp (-L)) (Real.exp L) := by
  obtain ⟨r, γ, hr, hγ, hgeo⟩ :=
    exists_one_seed_interval_deriv_lower_left hH₁ hH₂ hδ hsepδ hd hqH
  let L : ℝ := 2 / γ ^ 2 * |Tm|
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨r, L, hr, hL, ?_⟩
  intro W₁ W₂ V T t₂ a W' h hW₂ ht₂ hW₁H hW₂H hWq hqW ht₂m hK₁ hK₂ hV t ht x hx
  obtain ⟨a₂, W₂', h₂⟩ := exists_imgData hW₂ ht₂
    (isHPHull_fwdHull h.cont ht.1) (isMapOut_fwdMap_gen h.cont ht.1)
    (h.disj.symm.mono (closure_mono ((QuantumZipper.fwdHull_mono).1 ht.2)) Subset.rfl)
  have hKt : fwdHull W₁ t ⊆ H₁ :=
    ((QuantumZipper.fwdHull_mono).1 ht.2).trans hK₁
  obtain ⟨hclear, hlower⟩ := hgeo W₁ W₂ V t t₂ a₂ W₂'
    h.cont ht.1 hW₁H hW₂H hWq hqW hKt hK₂
    (hV.restrict ht.2) h₂ x hx
  obtain ⟨R, hR⟩ := (h.isHPHull_E ht).exists_isMapOut
  obtain ⟨hGd, -, -, -, -, hGR⟩ := h.ownExt_props ht hclear
  have hrl : 0 < r / 2 := by positivity
  have hb := hlower R _ (r / 2) hR hrl hGd (hGR R hR)
  have hd' := h.deriv_ownExt_real ht hr hclear
  have hnorm : ‖deriv (ownExt W₁ W' a
      (fun z => fwdMap W₂ t₂ z + W₂ t₂) t) x‖ =
      (deriv (ownExt W₁ W' a (fun z => fwdMap W₂ t₂ z + W₂ t₂) t) x).re := by
    have he : deriv (ownExt W₁ W' a (fun z => fwdMap W₂ t₂ z + W₂ t₂) t) x =
        (((deriv (ownExt W₁ W' a (fun z => fwdMap W₂ t₂ z + W₂ t₂) t) x).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hd'.1)
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd'.2.1]
    rfl
  have hdx := hGd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hrl))
  have hder := hdx.hasDerivAt.real_of_complex.deriv
  refine ⟨hclear, ?_⟩
  rw [hder]
  constructor
  · apply (Real.exp_le_exp.2 ?_).trans (hnorm ▸ hb)
    dsimp only [L]
    have hh : t₂ ≤ |Tm| := ht₂m.trans (le_abs_self Tm)
    exact neg_le_neg (mul_le_mul_of_nonneg_left hh (by positivity))
  · exact hd'.2.2.trans (Real.one_le_exp hL)



end IGBlueprint.Lib.N3_2
