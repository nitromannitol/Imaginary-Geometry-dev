import IGBlueprint.Lib.N27_3FinArg
import IGBlueprint.Lib.N30_1FinPairLift
import IGBlueprint.Lib.HydroBdry
import InteractingSLE.Spec.Supplement.S9BSide

/-!
# Node 27.4: straightening a proper curve together with its seed ray

A proper curve from a real seed to infinity, closed by the downward vertical ray at the seed, is a
line in the plane. There is a homeomorphism of the plane carrying it to the real line, increasing
along the curve, with a divided-difference lift; the left side goes to the upper half plane and the
right side to the lower half plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N27_4Fin

open InteractingSLE InteractingSLE.Supp9B IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.HydroBdry IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

/-! ### Homeomorphisms of the sphere fixing the pole -/

/-- A sphere homeomorphism fixing the pole, read on the plane. -/
theorem exists_plane {G : Sph ≃ₜ Sph} (hG : G pole = pole) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ z, G (pt z) = pt (F z) := by
  have hne : ∀ z : ℂ, G (pt z) ≠ pole := fun z h => by
    have := G.injective (h.trans hG.symm)
    exact OnePoint.coe_ne_infty z this
  have hG' : G.symm pole = pole := by rw [Homeomorph.symm_apply_eq, hG]
  have hne' : ∀ z : ℂ, G.symm (pt z) ≠ pole := fun z h => by
    have := G.symm.injective (h.trans hG'.symm)
    exact OnePoint.coe_ne_infty z this
  have hv : ∀ x : Sph, x ≠ pole → pt (value x) = x := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z => rw [show value ((z : ℂ) : Sph) = z from value_pt z]; rfl
  have hem : Topology.IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  have key : ∀ z, pt (value (G (pt z))) = G (pt z) := fun z => hv _ (hne z)
  have key' : ∀ z, pt (value (G.symm (pt z))) = G.symm (pt z) := fun z => hv _ (hne' z)
  refine ⟨{ toFun := fun z => value (G (pt z))
            invFun := fun z => value (G.symm (pt z))
            left_inv := fun z => hem.injective (by rw [key', key, G.symm_apply_apply])
            right_inv := fun z => hem.injective (by rw [key, key', G.apply_symm_apply])
            continuous_toFun := hem.toIsInducing.continuous_iff.2 ?_
            continuous_invFun := hem.toIsInducing.continuous_iff.2 ?_ }, fun z => (key z).symm⟩
  · exact (G.continuous.comp hem.continuous).congr fun z => (key z).symm
  · exact (G.symm.continuous.comp hem.continuous).congr fun z => (key' z).symm

/-! ### The seed line on the real axis -/

theorem mob_im {b w : ℂ} (hb : ‖b‖ = 1) (hw : w ≠ b) :
    (Complex.I * b * (w - b)⁻¹ + Complex.I / 2).im = (‖w‖ ^ 2 - 1) / (2 * ‖w - b‖ ^ 2) := by
  have hne : w - b ≠ 0 := sub_ne_zero.2 hw
  have hN : Complex.normSq (w - b) ≠ 0 := (Complex.normSq_pos.2 hne).ne'
  have h1 : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq, hb]; norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have e1 : (Complex.I * b * (w - b)⁻¹ + Complex.I / 2).im = (b * (w - b)⁻¹).re + 1 / 2 := by
    rw [mul_assoc]; simp
  rw [e1, Complex.inv_def, Complex.mul_re, Complex.mul_re, Complex.mul_im]
  simp only [Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    zero_add, Complex.sub_re, Complex.sub_im]
  rw [Complex.normSq_apply] at h1
  have h2 : Complex.normSq (w - b) = (w.re - b.re) * (w.re - b.re) + (w.im - b.im) * (w.im - b.im) := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have h3 : Complex.normSq w = w.re * w.re + w.im * w.im := Complex.normSq_apply w
  rw [h2] at hN ⊢
  rw [h3]
  have hN' : (w.re - b.re) ^ 2 + (w.im - b.im) ^ 2 ≠ 0 := by rwa [pow_two, pow_two]
  field_simp
  linear_combination -h1

/-- The seed line becomes the real axis. -/
theorem exists_flat_raw {γ : ℝ≥0 → ℂ} (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z ∈ seedRayClosure γ, (F z).im = 0) ∧ (∀ z ∈ leftSide γ, (F z).im < 0) ∧
      ∀ z ∈ rightSide γ, 0 < (F z).im := by
  obtain ⟨h, h1, h2, h3⟩ := exists_straightening hγ h0
  set p := rightRef γ with hp
  set b := h.symm 0 with hb
  have hpn : p ∉ seedRayClosure γ := rightRef_notMem hγ.2.2.1 h0
  have hb1 : ‖b‖ = 1 := by
    have : (0 : ℂ) ∈ h '' Metric.sphere 0 1 := by rw [h1]; exact Or.inr rfl
    obtain ⟨u, hu, hu0⟩ := this
    have : b = u := by rw [hb, ← hu0, h.symm_apply_apply]
    rw [this]; simpa using hu
  have hb0 : Complex.I * b ≠ 0 := mul_ne_zero Complex.I_ne_zero (norm_pos_iff.1 (by rw [hb1]; norm_num))
  let G : Sph ≃ₜ Sph := ((toPole p).trans (h.symm.onePointCongr)).trans
    ((toPole b).trans ((mulH _ hb0).trans (shiftH (Complex.I / 2))))
  have hGpole : G pole = pole := by
    show shiftH _ (mulH _ hb0 (toPole b (h.symm.onePointCongr (toPole p pole)))) = pole
    rw [toPole_pole]
    show shiftH _ (mulH _ hb0 (toPole b (pt b))) = pole
    rw [toPole_self]; rfl
  obtain ⟨F, hF⟩ := exists_plane hGpole
  have hFz : ∀ z, z ≠ p → F z = Complex.I * b * (h.symm (inv p z) - b)⁻¹ + Complex.I / 2 := by
    intro z hz
    have hz' : z - p ≠ 0 := sub_ne_zero.2 hz
    have hw : h.symm (inv p z) - b ≠ 0 := by
      rw [sub_ne_zero, hb]
      exact fun he => inv_apply_ne_zero hz (h.symm.injective he)
    have : pt (F z) = pt (Complex.I * b * (h.symm (inv p z) - b)⁻¹ + Complex.I / 2) := by
      rw [← hF]
      show shiftH _ (mulH _ hb0 (toPole b (h.symm.onePointCongr (toPole p (pt z))))) = _
      rw [toPole_pt hz']
      show shiftH _ (mulH _ hb0 (toPole b (pt (h.symm (inv p z))))) = _
      rw [toPole_pt hw]; rfl
    exact OnePoint.coe_injective this
  have hsym : ∀ z, z ≠ p → (F z).im = (‖h.symm (inv p z)‖ ^ 2 - 1) / (2 * ‖h.symm (inv p z) - b‖ ^ 2) := by
    intro z hz
    rw [hFz z hz, mob_im hb1]
    exact fun he => inv_apply_ne_zero hz (h.symm.injective (he.trans hb))
  have hpos : ∀ z, z ≠ p → 0 < 2 * ‖h.symm (inv p z) - b‖ ^ 2 := by
    intro z hz
    have : h.symm (inv p z) - b ≠ 0 := by
      rw [sub_ne_zero, hb]
      exact fun he => inv_apply_ne_zero hz (h.symm.injective he)
    positivity
  have hline : ∀ z ∈ seedRayClosure γ, (F z).im = 0 := by
    intro z hz
    have hzp : z ≠ p := fun he => hpn (he ▸ hz)
    have : inv p z ∈ h '' Metric.sphere 0 1 := by rw [h1]; exact inv_mem_invCurve hz rfl
    obtain ⟨u, hu, hu'⟩ := this
    rw [hsym z hzp, ← hu', h.symm_apply_apply, show ‖u‖ = 1 by simpa using hu]
    norm_num
  have hleft : ∀ z ∈ leftSide γ, (F z).im < 0 := by
    intro z hz
    have hzp : z ≠ p := by
      rintro rfl
      exact Set.disjoint_left.1 (disjoint_leftSide_rightSide hγ h0) hz (rightRef_mem_rightSide hγ.2.2.1 h0)
    obtain ⟨u, hu, hu'⟩ := h3 ⟨z, hz, rfl⟩
    rw [hsym z hzp, ← hu', h.symm_apply_apply]
    have hu1 : ‖u‖ < 1 := by simpa using hu
    refine div_neg_of_neg_of_pos (by nlinarith [norm_nonneg u]) ?_
    have := hpos z hzp
    rwa [← hu', h.symm_apply_apply] at this
  refine ⟨F, hline, hleft, ?_⟩
  -- the other side is connected and the map is onto
  have hnz : ∀ z ∉ seedRayClosure γ, (F z).im ≠ 0 := by
    intro z hz h0'
    by_cases hzp : z = p
    · subst hzp
      have : pt (F p) = pt (Complex.I / 2) := by
        rw [← hF]
        show shiftH _ (mulH _ hb0 (toPole b (h.symm.onePointCongr (toPole p (pt p))))) = _
        rw [toPole_self]
        show shiftH _ (mulH _ hb0 (toPole b pole)) = _
        rw [toPole_pole, mulH_pt, shiftH_pt, mul_zero, zero_add]
      have : F p = Complex.I / 2 := OnePoint.coe_injective this
      rw [this] at h0'
      norm_num at h0'
    · rw [hsym z hzp, div_eq_zero_iff] at h0'
      rcases h0' with h' | h'
      · have h4 : ‖h.symm (inv p z)‖ = 1 := by
          have := norm_nonneg (h.symm (inv p z))
          nlinarith
        have : inv p z ∈ invCurve γ := by
          rw [← h1]
          exact ⟨h.symm (inv p z), by simpa using h4, h.apply_symm_apply _⟩
        exact inv_notMem_invCurve hz hzp this
      · exact (hpos z hzp).ne' h'
  have hsub : rightSide γ ⊆ (seedRayClosure γ)ᶜ := connectedComponentIn_subset _ _
  have hpre : IsPreconnected ((fun z => (F z).im) '' rightSide γ) :=
    isPreconnected_connectedComponentIn.image _ (Complex.continuous_im.comp F.continuous).continuousOn
  by_contra! hcon
  obtain ⟨z₁, hz₁, hz₁'⟩ := hcon
  have hall : ∀ z ∈ rightSide γ, (F z).im < 0 := by
    intro z hz
    by_contra! hz'
    have : (0 : ℝ) ∈ (fun z => (F z).im) '' rightSide γ :=
      hpre.ordConnected.out ⟨z₁, hz₁, rfl⟩ ⟨z, hz, rfl⟩ ⟨hz₁', hz'⟩
    obtain ⟨y, hy, hy0⟩ := this
    exact hnz y (hsub hy) hy0
  have h5 : (F (F.symm Complex.I)).im = 1 := by rw [F.apply_symm_apply]; simp
  by_cases hc : F.symm Complex.I ∈ seedRayClosure γ
  · rw [hline _ hc] at h5; norm_num at h5
  · have : F.symm Complex.I ∈ leftSide γ ∪ rightSide γ := by
      rw [← compl_seedRayClosure_eq hγ h0]; exact hc
    rcases this with h6 | h6
    · linarith [hleft _ h6]
    · linarith [hall _ h6]

/-! ### Orientation -/

/-- A continuous argument of a path in a closed half plane differs from the principal one by a
constant multiple of the full turn; upper half plane. -/
theorem upper_arg {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsPreconnected U) {A : X → ℝ}
    {G : X → ℂ} (hA : ContinuousOn A U) (hG : ∀ u ∈ U, ArgOf (A u) (G u)) (him : ∀ u ∈ U, 0 ≤ (G u).im)
    {u v : X} (hu : u ∈ U) (hv : v ∈ U) : A u - (G u).arg = A v - (G v).arg := by
  have h1 : ∀ w ∈ U, ∃ j : ℤ, A w - j * fullTurn ∈ Icc (0 : ℝ) (0 + π) := fun w hw => winP (hG w hw) (him w hw)
  obtain ⟨j, hj⟩ := h1 u hu
  have h2 := window_const hU hA h1 hu hj
  have h3 : ∀ w ∈ U, A w - j * fullTurn = (G w).arg := by
    intro w hw
    have h4 : ArgOf (A w - j * fullTurn) (G w) := by
      have := argOf_add_turn (hG w hw) (-j)
      rwa [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this
    refine eq_of_window h4 (argOf_arg (hG w hw).1) (h2 w hw) ?_
    rw [zero_add]
    exact ⟨Complex.arg_nonneg_iff.2 (him w hw), Complex.arg_le_pi _⟩
  linarith [h3 u hu, h3 v hv]

/-- The same in the lower half plane. -/
theorem lower_arg {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsPreconnected U) {A : X → ℝ}
    {G : X → ℂ} (hA : ContinuousOn A U) (hG : ∀ u ∈ U, ArgOf (A u) (G u)) (him : ∀ u ∈ U, (G u).im ≤ 0)
    {u v : X} (hu : u ∈ U) (hv : v ∈ U) :
    A u + (star (G u)).arg = A v + (star (G v)).arg := by
  have := upper_arg (A := fun w => -A w) (G := fun w => star (G w)) hU hA.neg
    (fun w hw => argOf_star (hG w hw)) (fun w hw => by
      show 0 ≤ ((starRingEnd ℂ) (G w)).im
      rw [Complex.conj_im]; linarith [him w hw]) hu hv
  linarith

theorem arg_star_pos {z : ℂ} (h0 : z.im = 0) (h : 0 < z.re) : (star z).arg = 0 := by
  have : star z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
  rw [this, Complex.arg_ofReal_of_nonneg h.le]

theorem arg_star_neg {z : ℂ} (h0 : z.im = 0) (h : z.re < 0) : (star z).arg = π := by
  have : star z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
  rw [this, Complex.arg_ofReal_of_neg h]

theorem arg_pos' {z : ℂ} (h0 : z.im = 0) (h : 0 < z.re) : z.arg = 0 := by
  have : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
  rw [this, Complex.arg_ofReal_of_nonneg h.le]

theorem arg_neg' {z : ℂ} (h0 : z.im = 0) (h : z.re < 0) : z.arg = π := by
  have : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
  rw [this, Complex.arg_ofReal_of_neg h]

/-- **The flattening of a proper curve with its seed ray.** -/
theorem exists_flat {γ : ℝ≥0 → ℂ} (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) :
    ∃ f : Flattening, PairLift univ f.F f.L ∧ (∀ t : ℝ, (f.F (seedLine γ t)).im = 0) ∧
      StrictMono (fun t : ℝ => (f.F (seedLine γ t)).re) ∧ (∀ z ∈ leftSide γ, 0 < (f.F z).im) ∧
      ∀ z ∈ rightSide γ, (f.F z).im < 0 := by
  obtain ⟨F₀, hl, hL, hR⟩ := exists_flat_raw hγ h0
  -- a version with a lift, both sides kept apart
  have step1 : ∃ (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ), PairLift univ F L ∧ (∀ t : ℝ, (F (seedLine γ t)).im = 0) ∧
      (((∀ z ∈ leftSide γ, (F z).im < 0) ∧ ∀ z ∈ rightSide γ, 0 < (F z).im) ∨
        ((∀ z ∈ leftSide γ, 0 < (F z).im) ∧ ∀ z ∈ rightSide γ, (F z).im < 0)) := by
    rcases IGBlueprint.Lib.N30_1Fin.pairLift_or_conj F₀ with ⟨L, h⟩ | ⟨L, h⟩
    · exact ⟨F₀, L, h, fun t => hl _ (seedLine_mem h0 t), Or.inl ⟨hL, hR⟩⟩
    · have e : ∀ z, ((F₀.trans Complex.conjCLE.toHomeomorph) z).im = -(F₀ z).im := fun z =>
        Complex.conj_im _
      exact ⟨F₀.trans Complex.conjCLE.toHomeomorph, L, h,
        fun t => by rw [e, hl _ (seedLine_mem h0 t), neg_zero],
        Or.inr ⟨fun z hz => by rw [e]; linarith [hL z hz], fun z hz => by rw [e]; linarith [hR z hz]⟩⟩
  -- increasing along the line
  have step2 : ∃ (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ), PairLift univ F L ∧ (∀ t : ℝ, (F (seedLine γ t)).im = 0) ∧
      StrictMono (fun t : ℝ => (F (seedLine γ t)).re) ∧
      (((∀ z ∈ leftSide γ, (F z).im < 0) ∧ ∀ z ∈ rightSide γ, 0 < (F z).im) ∨
        ((∀ z ∈ leftSide γ, 0 < (F z).im) ∧ ∀ z ∈ rightSide γ, (F z).im < 0)) := by
    obtain ⟨F, L, h1, h2, h3⟩ := step1
    have hc : Continuous fun t : ℝ => (F (seedLine γ t)).re :=
      Complex.continuous_re.comp (F.continuous.comp (continuous_seedLine hγ.1))
    have hi : Function.Injective fun t : ℝ => (F (seedLine γ t)).re := fun s t hst =>
      seedLine_injective hγ h0 (F.injective (Complex.ext hst (by rw [h2, h2])))
    rcases hc.strictMono_of_inj hi with hm | hm
    · exact ⟨F, L, h1, h2, hm, h3⟩
    · have e : ∀ z, (F.trans (Homeomorph.neg ℂ)) z = -F z := fun z => rfl
      refine ⟨F.trans (Homeomorph.neg ℂ), fun z w => L z w + π, ⟨h1.1.add continuousOn_const, ?_⟩, ?_, ?_, ?_⟩
      · intro z hz w hw hzw
        obtain ⟨h4, h5⟩ := h1.2 z hz w hw hzw
        refine ⟨?_, by simp only [h5]⟩
        have := argOf_neg h4
        rwa [show (F.trans (Homeomorph.neg ℂ)) w - (F.trans (Homeomorph.neg ℂ)) z = -(F w - F z) by
          rw [e, e]; ring, neg_div]
      · intro t; rw [e, Complex.neg_im, h2, neg_zero]
      · intro s t hst
        have := hm hst
        simp only [e, Complex.neg_re] at this ⊢
        linarith
      · rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · exact Or.inr ⟨fun z hz => by rw [e, Complex.neg_im]; linarith [h4 z hz],
            fun z hz => by rw [e, Complex.neg_im]; linarith [h5 z hz]⟩
        · exact Or.inl ⟨fun z hz => by rw [e, Complex.neg_im]; linarith [h4 z hz],
            fun z hz => by rw [e, Complex.neg_im]; linarith [h5 z hz]⟩
  obtain ⟨F, L, h1, h2, hm, h3⟩ := step2
  rcases h3 with ⟨hneg, hpos⟩ | ⟨h4, h5⟩
  swap
  · exact ⟨⟨F, L⟩, h1, h2, hm, h4, h5⟩
  exfalso
  -- one turn around a point of the seed ray
  set p := seedLine γ (-1) with hp
  have hpv : p = γ 0 - Complex.I := by
    rw [hp, seedLine_of_neg γ (by norm_num)]; push_cast; ring
  set w : ℝ → ℂ := fun φ => p + (1 / 2 : ℝ) * cis φ with hw
  have hcis0 : ∀ φ, cis φ ≠ 0 := fun φ => Complex.exp_ne_zero _
  have hwp : ∀ φ, w φ ≠ p := fun φ h => by
    have : ((1 / 2 : ℝ) : ℂ) * cis φ = 0 := by simpa [hw] using h
    rcases mul_eq_zero.1 this with h' | h'
    · norm_num at h'
    · exact hcis0 _ h'
  have hcc : Continuous cis := by unfold cis; fun_prop
  have hwc : Continuous w := by rw [hw]; fun_prop
  set A : ℝ → ℝ := fun φ => L p (w φ) + φ with hA
  have hAc : Continuous A := by
    refine Continuous.add ?_ continuous_id
    refine h1.1.comp_continuous (f := fun φ => (p, w φ)) (by fun_prop) fun φ => ?_
    exact ⟨mem_univ _, mem_univ _, (hwp φ).symm⟩
  have hAarg : ∀ φ, ArgOf (A φ) (F (w φ) - F p) := by
    intro φ
    have h6 : ArgOf φ (w φ - p) := by
      refine ⟨sub_ne_zero.2 (hwp φ), ?_⟩
      have : w φ - p = ((1 / 2 : ℝ) : ℂ) * cis φ := by simp [hw]
      rw [this, norm_mul]
      have : ‖cis φ‖ = 1 := by unfold cis; rw [Complex.norm_exp]; simp
      rw [this, mul_one]; norm_num
    have := pairLift_add h1 (mem_univ p) (mem_univ (w φ)) h6
    rwa [add_comm] at this
  have hAper : A (3 * π / 2) = A (-(π / 2)) + 2 * π := by
    have : w (3 * π / 2) = w (-(π / 2)) := by
      have : cis (3 * π / 2) = cis (-(π / 2)) := by
        refine Complex.ext ?_ ?_
        · rw [cis_re, cis_re, show 3 * π / 2 = -(π / 2) + 2 * π by ring, Real.cos_add_two_pi]
        · rw [cis_im, cis_im, show 3 * π / 2 = -(π / 2) + 2 * π by ring, Real.sin_add_two_pi]
      simp only [hw, this]
    simp only [hA, this]; ring
  have hre : ∀ φ, (w φ).re = (γ 0).re + 1 / 2 * Real.cos φ := by
    intro φ; simp [hw, hpv, cis_re, -one_div]
  have him : ∀ φ, (w φ).im = -1 + 1 / 2 * Real.sin φ := by
    intro φ; simp [hw, hpv, cis_im, h0, -one_div]
  have hup : w (π / 2) = seedLine γ (-(1 / 2)) := by
    refine Complex.ext ?_ ?_
    · rw [hre, seedLine_of_neg γ (by norm_num)]; simp
    · rw [him, seedLine_of_neg γ (by norm_num)]; simp [h0]; norm_num
  have hdown : w (-(π / 2)) = seedLine γ (-(3 / 2)) := by
    refine Complex.ext ?_ ?_
    · rw [hre, seedLine_of_neg γ (by norm_num)]; simp
    · rw [him, seedLine_of_neg γ (by norm_num)]; simp [h0]; norm_num
  have hdown' : w (3 * π / 2) = seedLine γ (-(3 / 2)) := by
    rw [← hdown]
    refine Complex.ext ?_ ?_
    · rw [hre, hre, show 3 * π / 2 = -(π / 2) + 2 * π by ring, Real.cos_add_two_pi]
    · rw [him, him, show 3 * π / 2 = -(π / 2) + 2 * π by ring, Real.sin_add_two_pi]
  have hzero : ∀ t : ℝ, (F (seedLine γ t) - F p).im = 0 := fun t => by
    rw [Complex.sub_im, h2, hp, h2, sub_zero]
  have hupre : 0 < (F (w (π / 2)) - F p).re := by
    rw [hup, Complex.sub_re, sub_pos]; exact hm (by norm_num)
  have hdnre : (F (w (-(π / 2))) - F p).re < 0 := by
    rw [hdown, Complex.sub_re, sub_neg]; exact hm (by norm_num)
  have hdnre' : (F (w (3 * π / 2)) - F p).re < 0 := by
    rw [hdown', Complex.sub_re, sub_neg]; exact hm (by norm_num)
  have hpim : (F p).im = 0 := h2 _
  have hsinlt : ∀ φ, (w φ).im < 0 := fun φ => by rw [him]; linarith [Real.sin_le_one φ]
  -- the left half
  have hl1 : ∀ φ ∈ Icc (π / 2) (3 * π / 2), (F (w φ) - F p).im ≤ 0 := by
    intro φ hφ
    rw [Complex.sub_im, hpim, sub_zero]
    rcases eq_or_lt_of_le hφ.1 with h | h
    · rw [← h, hup, h2]
    rcases eq_or_lt_of_le hφ.2 with h' | h'
    · rw [h', hdown', h2]
    · refine (hneg _ (lowerLeft_subset_leftSide hγ.2.2.1 h0 ⟨?_, hsinlt φ⟩)).le
      rw [hre]
      have : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith)
      linarith
  have hr1 : ∀ φ ∈ Icc (-(π / 2)) (π / 2), 0 ≤ (F (w φ) - F p).im := by
    intro φ hφ
    rw [Complex.sub_im, hpim, sub_zero]
    rcases eq_or_lt_of_le hφ.1 with h | h
    · rw [← h, hdown, h2]
    rcases eq_or_lt_of_le hφ.2 with h' | h'
    · rw [h', hup, h2]
    · refine (hpos _ (lowerRight_subset_rightSide hγ.2.2.1 h0 ⟨?_, hsinlt φ⟩)).le
      rw [hre]
      have : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨h, h'⟩
      linarith
  have e1 := lower_arg isPreconnected_Icc hAc.continuousOn (fun φ _ => hAarg φ) hl1
    (u := π / 2) (v := 3 * π / 2) ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
  have e2 := upper_arg isPreconnected_Icc hAc.continuousOn (fun φ _ => hAarg φ) hr1
    (u := -(π / 2)) (v := π / 2) ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [arg_star_pos (by rw [hup]; exact hzero _) hupre, arg_star_neg (by rw [hdown']; exact hzero _) hdnre'] at e1
  rw [arg_neg' (by rw [hdown]; exact hzero _) hdnre, arg_pos' (by rw [hup]; exact hzero _) hupre] at e2
  linarith [Real.pi_pos]

end IGBlueprint.Lib.N27_4Fin
