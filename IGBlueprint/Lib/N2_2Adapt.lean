import IGBlueprint.Lib.N2_2Green5
import IGBlueprint.Lib.N2_2Ito3
import InteractingSLE.WangWu.CouplingVersion
import InteractingSLE.Foundations.Loewner.YuanCorollary13Slit

/-!
# Node 2.2, item 3: the tested Poisson factor is adapted

For a driver `W` adapted before a lifetime `ζ` to a filtration `𝓖`, continuous before `ζ` on a
good event `G ∈ 𝓖₀`, the Poisson factor `P_u(z)` at time `u ≤ t` is jointly measurable in the
point and the sample for `Borel(ℂ) ⊗ 𝓖_t` (`measurable_pkW`), right continuous in time
(`rightCont_pkW`), hence jointly measurable in time, point and sample (`measurable_pkW_clamp`).
Tested against an integrable `φ` and averaged over the previous block of a grid, it gives the
adapted coefficients of the predictable sums (`stronglyMeasurable_avgB_testPk`).
The driver need not be continuous after `ζ`: it is continued from a path on `[0, d']`, `d' < ζ`
(Leo's `drvPathMap`), using that hulls up to `d` only see the driver on `[0, d']`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N2_2Adapt

open QuantumZipper InteractingSLE IGBlueprint.Lib.N2_2Green

/-! ### Congruence of the Poisson factor -/

theorem pk_congr {W W' : ℝ → ℝ} {T' s : ℝ} (hs : 0 ≤ s) (hsT : s < T') (h : EqOn W W' (Icc 0 T'))
    (z : ℂ) : pk W s z = pk W' s z := by
  have e1 : ENNReal.ofReal s < swallowTime W z ↔ ENNReal.ofReal s < swallowTime W' z := by
    rw [← not_le, ← not_le]
    exact not_congr ⟨swallowTime_le_congr hs hsT h z, swallowTime_le_congr hs hsT h.symm z⟩
  have e2 : fwdMap W s z = fwdMap W' s z := Ito.fwdMap_congr_of_eqOn_of_le h hsT.le
  unfold pk
  by_cases h1 : ENNReal.ofReal s < swallowTime W z
  · rw [if_pos h1, if_pos (e1.1 h1), e2]
  · rw [if_neg h1, if_neg (fun h' => h1 (e1.2 h'))]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {G : Set Ω}

/-- The Poisson factor of the process: on good samples, before the lifetime and in `ℍ`. -/
def pkW (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (u : ℝ) (p : ℂ × Ω) : ℝ :=
  if p.2 ∈ G ∧ ENNReal.ofReal u < ζ p.2 ∧ p.1 ∈ H then pk (Ito.rpath (W · p.2)) (max u 0) p.1 else 0

theorem exists_between_life {d : ℝ≥0} {T : ℝ≥0∞} (h : (d : ℝ≥0∞) < T) :
    ∃ d' : ℝ≥0, d < d' ∧ (d' : ℝ≥0∞) < T := by
  obtain ⟨x, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  exact ⟨x, by exact_mod_cast h1, h2⟩

variable (hGc : ∀ ω ∈ G, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω})
include hGc

/-- The continued path on `[0, d']`. -/
theorem continued {ω : Ω} (hω : ω ∈ G) {d' : ℝ≥0} (hd' : (d' : ℝ≥0∞) < ζ ω) :
    Continuous (extIccPath d'.coe_nonneg (Ito.drvPathMap W ζ G hGc d' ω)) ∧
      EqOn (Ito.rpath (W · ω)) (extIccPath d'.coe_nonneg (Ito.drvPathMap W ζ G hGc d' ω))
        (Icc 0 (d' : ℝ)) :=
  ⟨continuous_extIccPath _ _, (Ito.extIccPath_drvPathMap_eqOn hGc ⟨hω, hd'⟩).symm⟩

/-- On good samples before the lifetime, the Poisson factor read through the path on `[0, d]`. -/
theorem pk_eq_path {ω : Ω} (hω : ω ∈ G) {d : ℝ≥0} (hd : (d : ℝ≥0∞) < ζ ω) {z : ℂ} (hz : z ∈ H) :
    pk (Ito.rpath (W · ω)) d z =
      if (z, Ito.drvPathMap W ζ G hGc d ω) ∈ WangWu.alivePath d.coe_nonneg then
        (2 / (WangWu.alivePath d.coe_nonneg).indicator
          (fun q => fwdMap (extIccPath d.coe_nonneg q.2) d q.1) (z, Ito.drvPathMap W ζ G hGc d ω)).im
      else 0 := by
  obtain ⟨d', hdd', hd'⟩ := exists_between_life hd
  obtain ⟨hc', he'⟩ := continued hGc hω hd'
  obtain ⟨hc, he⟩ := continued hGc hω hd
  set V := extIccPath d.coe_nonneg (Ito.drvPathMap W ζ G hGc d ω) with hV
  set V' := extIccPath d'.coe_nonneg (Ito.drvPathMap W ζ G hGc d' ω) with hV'
  have hdd'r : (d : ℝ) < d' := by exact_mod_cast hdd'
  have hhull : fwdHull (Ito.rpath (W · ω)) d = fwdHull V d := by
    rw [fwdHull_congr d.coe_nonneg hdd'r he']
    exact YuanCorollary13.fwdHull_eq_of_eqOn_Icc hc' hc d.coe_nonneg
      fun r hr => (he' ⟨hr.1, hr.2.trans hdd'r.le⟩).symm.trans (he hr)
  have hmap : fwdMap (Ito.rpath (W · ω)) d z = fwdMap V d z := Ito.fwdMap_congr_of_eqOn he
  have hiff : ENNReal.ofReal d < swallowTime (Ito.rpath (W · ω)) z ↔
      (z, Ito.drvPathMap W ζ G hGc d ω) ∈ WangWu.alivePath d.coe_nonneg := by
    show _ ↔ z ∈ H \ fwdHull V d
    rw [← hhull]
    constructor
    · intro h; exact mem_compl_hull hz h
    · intro h; exact not_le.1 fun h' => h.2 ⟨hz, h'⟩
  unfold pk
  by_cases h : ENNReal.ofReal d < swallowTime (Ito.rpath (W · ω)) z
  · rw [if_pos h, if_pos (hiff.1 h), indicator_of_mem (hiff.1 h), hmap]
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

omit hGc in
theorem measurableSet_live (hW : AdaptedBefore 𝓖 ζ W) (hG : MeasurableSet[𝓖 0] G) (d : ℝ≥0) :
    MeasurableSet[𝓖 d] {ω | ω ∈ G ∧ (d : ℝ≥0∞) < ζ ω} := by
  have h1 := hW d univ MeasurableSet.univ
  simp only [mem_univ, and_true] at h1
  exact (𝓖.mono (bot_le : (0 : ℝ≥0) ≤ d) _ hG).inter h1

/-- **Joint measurability at a fixed time.** -/
theorem measurable_pkW (hW : AdaptedBefore 𝓖 ζ W) (hG : MeasurableSet[𝓖 0] G) (d : ℝ≥0) :
    Measurable[(borel ℂ).prod (𝓖 d)] (pkW W ζ G d) := by
  let _ : MeasurableSpace C(Icc (0 : ℝ) d, ℝ) := borel _
  have _ : BorelSpace C(Icc (0 : ℝ) d, ℝ) := ⟨rfl⟩
  set m : MeasurableSpace (ℂ × Ω) := (borel ℂ).prod (𝓖 d) with hm
  have hpair := WangWu.measurable_pair_drvPathMap hW hGc hG d
  have hf : Measurable[m] fun p : ℂ × Ω => (WangWu.alivePath d.coe_nonneg).indicator
      (fun q => fwdMap (extIccPath d.coe_nonneg q.2) d q.1) (p.1, Ito.drvPathMap W ζ G hGc d p.2) :=
    (WangWu.measurable_fwdMap_alivePath d.coe_nonneg).comp hpair
  have hA : MeasurableSet[m] ((fun p : ℂ × Ω => (p.1, Ito.drvPathMap W ζ G hGc d p.2)) ⁻¹'
      WangWu.alivePath d.coe_nonneg) := hpair (WangWu.measurableSet_alivePath d.coe_nonneg)
  have hev : MeasurableSet[m] {p : ℂ × Ω | (p.2 ∈ G ∧ (d : ℝ≥0∞) < ζ p.2) ∧ p.1 ∈ H} := by
    refine MeasurableSet.inter ?_ ?_
    · exact (measurableSet_live hW hG d).preimage (@measurable_snd ℂ Ω (borel ℂ) (𝓖 d))
    · exact (measurableSet_lt measurable_const Complex.measurable_im).preimage
        (@measurable_fst ℂ Ω (borel ℂ) (𝓖 d))
  have e : pkW W ζ G d = fun p : ℂ × Ω =>
      if (p.2 ∈ G ∧ (d : ℝ≥0∞) < ζ p.2) ∧ p.1 ∈ H then
        (if (p.1, Ito.drvPathMap W ζ G hGc d p.2) ∈ WangWu.alivePath d.coe_nonneg then
          (2 / (WangWu.alivePath d.coe_nonneg).indicator
            (fun q => fwdMap (extIccPath d.coe_nonneg q.2) d q.1)
              (p.1, Ito.drvPathMap W ζ G hGc d p.2)).im else 0) else 0 := by
    funext ⟨z, ω⟩
    have e1 : ENNReal.ofReal (d : ℝ) = (d : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    have e2 : max (d : ℝ) 0 = d := max_eq_left d.coe_nonneg
    simp only [pkW, e1, e2, and_assoc]
    by_cases h : ω ∈ G ∧ (d : ℝ≥0∞) < ζ ω ∧ z ∈ H
    · rw [if_pos h, if_pos h, pk_eq_path hGc h.1 h.2.1 h.2.2]
    · rw [if_neg h, if_neg h]
  rw [e]
  refine Measurable.ite hev (Measurable.ite hA ?_ measurable_const) measurable_const
  exact Complex.measurable_im.comp (measurable_const.div hf)

omit hGc in
theorem prod_mono_right {α : Type*} (m₁ : MeasurableSpace α) {m m' : MeasurableSpace Ω}
    (h : m ≤ m') : m₁.prod m ≤ m₁.prod m' :=
  sup_le_sup le_rfl (MeasurableSpace.comap_mono h)

theorem pkW_of_nonpos {u : ℝ} (hu : u ≤ 0) : pkW W ζ G u = pkW W ζ G 0 := by
  funext p
  simp only [pkW, ENNReal.ofReal_of_nonpos hu, ENNReal.ofReal_zero, max_eq_right hu, le_refl,
    max_eq_left]

/-- Joint measurability at any time `u ≤ t`, for `Borel(ℂ) ⊗ 𝓖_t`. -/
theorem measurable_pkW_le (hW : AdaptedBefore 𝓖 ζ W) (hG : MeasurableSet[𝓖 0] G) {t : ℝ≥0}
    {u : ℝ} (hut : u ≤ t) : Measurable[(borel ℂ).prod (𝓖 t)] (pkW W ζ G u) := by
  rcases le_or_gt u 0 with hu | hu
  · rw [pkW_of_nonpos hGc hu]
    have := measurable_pkW hGc hW hG 0
    simp only [NNReal.coe_zero] at this
    exact this.mono (prod_mono_right _ (𝓖.mono (bot_le : (0 : ℝ≥0) ≤ t))) le_rfl
  · have e : u = ((u.toNNReal : ℝ≥0) : ℝ) := (Real.coe_toNNReal u hu.le).symm
    have hle : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hut
    rw [e]
    exact (measurable_pkW hGc hW hG _).mono (prod_mono_right _ (𝓖.mono hle)) le_rfl

/-- **Right continuity in time.** -/
theorem rightCont_pkW (p : ℂ × Ω) (u : ℝ) :
    ContinuousWithinAt (fun v => pkW W ζ G v p) (Ici u) u := by
  obtain ⟨z, ω⟩ := p
  by_cases hgood : ω ∈ G ∧ z ∈ H
  swap
  · have : (fun v => pkW W ζ G v (z, ω)) = fun _ => 0 := by
      funext v
      simp only [pkW]
      split_ifs with h
      · exact absurd ⟨h.1, h.2.2⟩ hgood
      · rfl
    rw [this]; exact continuousWithinAt_const
  by_cases hlive : ENNReal.ofReal u < ζ ω
  · -- before the lifetime: the factor is that of a continuous continuation near `u`
    have hu0 : ((max u 0).toNNReal : ℝ≥0∞) < ζ ω := by
      have e : (max u 0).toNNReal = u.toNNReal := by
        rcases le_total u 0 with h | h
        · rw [max_eq_right h, Real.toNNReal_zero, Real.toNNReal_of_nonpos h]
        · rw [max_eq_left h]
      rw [e]; exact hlive
    obtain ⟨d', hdd', hd'⟩ := exists_between_life hu0
    obtain ⟨hc', he'⟩ := continued hGc hgood.1 hd'
    set V' := extIccPath d'.coe_nonneg (Ito.drvPathMap W ζ G hGc d' ω)
    have hud' : max u 0 < d' := by
      have := (Real.toNNReal_lt_iff_lt_coe (le_max_right u 0)).1 hdd'
      exact this
    have hev : ∀ᶠ v in 𝓝[Ici u] u, pkW W ζ G v (z, ω) = pkP V' v z := by
      have hcont : Continuous fun v : ℝ => max v 0 := continuous_id.max continuous_const
      have hlt : ∀ᶠ v in 𝓝 u, max v 0 < (d' : ℝ) :=
        hcont.continuousAt.eventually_lt (continuousAt_const (y := (d' : ℝ))) hud'
      filter_upwards [nhdsWithin_le_nhds hlt] with v hv
      have hvζ : ENNReal.ofReal v < ζ ω := by
        calc ENNReal.ofReal v ≤ ENNReal.ofReal (max v 0) := ENNReal.ofReal_le_ofReal (le_max_left v 0)
          _ ≤ ENNReal.ofReal d' := ENNReal.ofReal_le_ofReal hv.le
          _ = (d' : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
          _ < ζ ω := hd'
      show (if _ then _ else _) = H.indicator _ z
      rw [indicator_of_mem hgood.2,
        if_pos (show ω ∈ G ∧ ENNReal.ofReal v < ζ ω ∧ z ∈ H from ⟨hgood.1, hvζ, hgood.2⟩)]
      exact pk_congr (le_max_right v 0) hv he' z
    have hval : pkW W ζ G u (z, ω) = pkP V' u z := by
      have hu' : max u 0 < d' := hud'
      show (if _ then _ else _) = H.indicator _ z
      rw [indicator_of_mem hgood.2,
        if_pos (show ω ∈ G ∧ ENNReal.ofReal u < ζ ω ∧ z ∈ H from ⟨hgood.1, hlive, hgood.2⟩)]
      exact pk_congr (le_max_right u 0) hu' he' z
    exact (rightCont_pkP hc' z u).congr_of_eventuallyEq hev hval
  · -- after the lifetime: zero to the right
    have h0 : ∀ v, u ≤ v → pkW W ζ G v (z, ω) = 0 := fun v hv => by
      simp only [pkW]
      split_ifs with h
      · exact absurd (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hv) h.2.1) hlive
      · rfl
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun v hv => h0 v hv) (h0 u le_rfl)

/-- The factor clamped at the horizon `t`. -/
def pkClamp (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (t : ℝ≥0) (u : ℝ) (p : ℂ × Ω) : ℝ :=
  pkW W ζ G (min u t) p

/-- **Joint measurability in time, point and sample** (up to the horizon `t`). -/
theorem measurable_pkW_clamp (hW : AdaptedBefore 𝓖 ζ W) (hG : MeasurableSet[𝓖 0] G) (t : ℝ≥0) :
    @Measurable (ℝ × (ℂ × Ω)) ℝ (@Prod.instMeasurableSpace ℝ (ℂ × Ω) _ ((borel ℂ).prod (𝓖 t))) _
      (fun q => pkClamp W ζ G t q.1 q.2) := by
  refine @measurable_uncurry_of_rightCont (ℂ × Ω) ((borel ℂ).prod (𝓖 t)) (pkClamp W ζ G t)
    (fun s => measurable_pkW_le hGc hW hG (min_le_right s t)) (fun p s => ?_)
  rcases lt_or_ge s t with hs | hs
  · have hev : ∀ᶠ v in 𝓝[Ici s] s, pkClamp W ζ G t v p = pkW W ζ G v p := by
      have : ∀ᶠ v in 𝓝 s, v < (t : ℝ) := eventually_lt_nhds (a := s) (b := (t : ℝ)) hs
      filter_upwards [nhdsWithin_le_nhds this] with v hv
      simp only [pkClamp, min_eq_left hv.le]
    exact (rightCont_pkW hGc p s).congr_of_eventuallyEq hev (by simp only [pkClamp, min_eq_left hs.le])
  · have h0 : ∀ v, s ≤ v → pkClamp W ζ G t v p = pkClamp W ζ G t s p := fun v hv => by
      simp only [pkClamp, min_eq_right hs, min_eq_right (hs.trans hv)]
    exact (continuousWithinAt_const).congr (fun v hv => h0 v hv) rfl

/-- The tested factor `∫ φ(z) P_u(z) dz`. -/
def testPk (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (φ : ℂ → ℝ) (ω : Ω) (u : ℝ) : ℝ :=
  ∫ z, φ z * pkW W ζ G u (z, ω)

/-- **The block averages of the tested factor are adapted.** -/
theorem stronglyMeasurable_avgB_testPk (hW : AdaptedBefore 𝓖 ζ W) (hG : MeasurableSet[𝓖 0] G)
    {φ : ℂ → ℝ} (hφ : Measurable φ) (n i : ℕ) :
    StronglyMeasurable[𝓖 (N2_2Ito.gridT n i)]
      fun ω => N2_2Avg.avgB n (testPk W ζ G φ ω) i := by
  set t := N2_2Ito.gridT n i with ht
  letI mt : MeasurableSpace Ω := 𝓖 t
  -- the clamped tested factor is jointly measurable in time and sample
  have hF := measurable_pkW_clamp hGc hW hG t
  have hJ : Measurable fun q : (ℝ × Ω) × ℂ => φ q.2 * pkClamp W ζ G t q.1.1 (q.2, q.1.2) := by
    refine (hφ.comp measurable_snd).mul (Measurable.comp
      (g := fun q : ℝ × (ℂ × Ω) => pkClamp W ζ G t q.1 q.2)
      (f := fun q : (ℝ × Ω) × ℂ => (q.1.1, (q.2, q.1.2))) hF ?_)
    exact (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hT : StronglyMeasurable fun q : ℝ × Ω => ∫ z, φ z * pkClamp W ζ G t q.1 (z, q.2) :=
    hJ.stronglyMeasurable.integral_prod_right'
  -- the previous block lies before the horizon
  have hblk : ∀ u ∈ uIoc (N2_2Avg.grid n (i - 1)) (N2_2Avg.grid n i), ∀ ω,
      testPk W ζ G φ ω u = ∫ z, φ z * pkClamp W ζ G t u (z, ω) := by
    intro u hu ω
    have hle : N2_2Avg.grid n (i - 1) ≤ N2_2Avg.grid n i := by
      unfold N2_2Avg.grid
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le i 1)
        (inv_nonneg.2 (by positivity))
    rw [uIoc_of_le hle] at hu
    have hut : u ≤ t := by rw [ht, N2_2Ito.coe_gridT]; exact hu.2
    simp only [testPk, pkClamp, min_eq_left hut]
  have e : (fun ω => N2_2Avg.avgB n (testPk W ζ G φ ω) i) = fun ω =>
      (∫ u in N2_2Avg.grid n (i - 1)..N2_2Avg.grid n i,
        ∫ z, φ z * pkClamp W ζ G t u (z, ω)) / N2_2Avg.mesh n := by
    funext ω
    unfold N2_2Avg.avgB
    congr 1
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => hblk u hu ω)
  rw [e]
  refine (StronglyMeasurable.measurable ?_ |>.div_const _).stronglyMeasurable
  simp only [intervalIntegral]
  refine StronglyMeasurable.sub ?_ ?_
  · exact hT.integral_prod_left' (μ := volume.restrict _)
  · exact hT.integral_prod_left' (μ := volume.restrict _)

end IGBlueprint.Lib.N2_2Adapt
