import IGBlueprint.Lib.PrintedR4ATilt
import IGBlueprint.Lib.PrintedR4AHeight
import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.RS.KoebeLoewnerTime
import QuantumZipper.Proofs.Thm18.LWFarPocketFar

/-!
# The window identity for the singular line

With `ψ = testOf K`, `N_r = exp (∫ m_r ψ + E_r(ψ,ψ) / 2)` and
`u'_r = u_r + (flowShift_r + mirrorPart) ∘ f_r⁻¹`, the functional `N_r * cfAt u' φ θ r` has equal
integrals at two stopping times of the window. The mean of `u'` is `singularMean`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology Metric Complex InnerProductSpace
open QuantumZipper InteractingSLE InteractingSLE.GB7a InteractingSLE.Coupling LQGMetric GFF
open scoped NNReal ENNReal ComplexConjugate Real ContDiff Laplacian

namespace IGBlueprint.PrintedIV.R4A

variable {κ α β : ℝ} {W : ℝ → ℝ} {t : ℝ} {z : ℂ} {u : ℂ → ℝ} {p : ℕ → ℂ} {n : ℕ} {K : ℂ → ℝ}
  {C : Set ℂ}

/-! ### The harmonic function -/

/-- The harmonic function of the singular line: `u + (flowShift + mirrorPart) ∘ f_t⁻¹`. -/
def singU (α β : ℝ) (W : ℝ → ℝ) (t : ℝ) (z : ℂ) (u : ℂ → ℝ) (v : ℂ) : ℝ :=
  u v + (flowShift α β W t z (fwdMapInv W t v) + mirrorPart α β z (fwdMapInv W t v))

theorem couplingMean_singU (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {y : ℂ}
    (hy : y ∈ H \ fwdHull W t) :
    couplingMean κ W t (singU α β W t z u) y = singularMean κ α β W t u z y := by
  rw [singularMean_eq_flowShift]
  simp only [couplingMean, singU, QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 ht hy]
  ring

theorem harmonicOnNhd_singU (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hz : z ∈ H \ fwdHull W t) (hu : HarmonicOnNhd u H) :
    HarmonicOnNhd (singU α β W t z u) H := by
  intro v hv
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  have han : AnalyticAt ℂ (fwdMapInv W t) v :=
    (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).analyticAt (hHo.mem_nhds hv)
  have hw := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hv
  have h1 := harmonicOnNhd_flowShift (α := α) (β := β) hW hW0 ht hz _ hw
  obtain ⟨ha, hl⟩ := harmonicAt_plain (z := z) (w := fwdMapInv W t v) hz.1 hw.1
  have h2 : HarmonicAt (mirrorPart α β z) (fwdMapInv W t v) := by
    have h := (ha.const_smul (c := -α)).add (hl.const_smul (c := β))
    refine (harmonicAt_congr_nhds (Eventually.of_forall fun x => ?_)).1 h
    simp only [mirrorPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h3 := QuantumZipper.Thm18Asm.LWFar.pocket_harmonicAt_comp han (h1.add h2)
  exact (hu v hv).add h3

theorem _root_.IGBlueprint.PrintedIV.FlowTest.mono_radius {a : ℂ → ℝ} {M R R' : ℝ}
    (h : FlowTest W t a M R) (hR : R ≤ R') : FlowTest W t a M R' :=
  { h with
    supp := fun y hy => (h.supp y hy).trans hR
    R0 := h.R0.trans hR }

/-! ### The window near the hull -/

theorem _root_.IGBlueprint.PrintedIV.CutWindow.disjoint_tsupport_testOf
    (hw : CutWindow α β z p n K C) {S : Set ℂ} (hS : S ⊆ C) (hSH : S ⊆ H) :
    Disjoint (tsupport (testOf K)) S := by
  refine Set.disjoint_right.2 fun v hv => ?_
  rw [notMem_tsupport_iff_eventuallyEq]
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  have hvC := hS hv
  have hvp : v ∉ cutSet p n := Set.disjoint_left.1 hw.disj hvC
  filter_upwards [(hw.eventuallyEq hvC).eventually_nhds, isClosed_cutSet.isOpen_compl.mem_nhds hvp,
    hHo.mem_nhds (hSH hv)] with x h1 h2 h3
  have him : -(p 0).im < x.im := by
    have h4 := hw.pos 0 (Nat.zero_le n)
    have h5 : 0 < x.im := h3
    linarith
  have h0 := (harmonicAt_lineK α β h2 him).2.eq_of_nhds
  rw [testOf, (laplacian_congr_nhds h1).eq_of_nhds, h0]
  simp

theorem _root_.IGBlueprint.PrintedIV.CutWindow.mem_compl_hull
    (hw : CutWindow α β z p n K C) {S : Set ℂ} (hS : S ⊆ C) : z ∈ H \ S := by
  have h : z ∈ cutSet p n := hw.start ▸ mem_cutSet_of_le (Nat.zero_le n)
  refine ⟨?_, fun hz => Set.disjoint_left.1 hw.disj (hS hz) h⟩
  exact hw.start ▸ hw.pos 0 (Nat.zero_le n)

/-! ### The identity -/

section Window

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {U : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ}

/-- The density of the window at the time `r`. -/
def densN (κ : ℝ) (X : ℝ≥0 → Ω → ℝ) (U : Ω → ℝ≥0 → ℂ → ℝ) (ψ : ℂ → ℝ) (r : Ω → ℝ≥0) (o : Ω) : ℝ :=
  let w : ℝ → ℝ := fun s => X s.toNNReal o
  Real.exp (flowMean (couplingMean κ w (r o) (U o (r o))) ψ + flowPair w (r o) ψ ψ / 2)

/-- The harmonic function of the singular line along the driving process. -/
def singUPath (α β : ℝ) (z : ℂ) (X : ℝ≥0 → Ω → ℝ) (U : Ω → ℝ≥0 → ℂ → ℝ) (o : Ω) (s : ℝ≥0) :
    ℂ → ℝ :=
  singU α β (fun x : ℝ => X x.toNNReal o) s z (U o s)

/-- Path by path, the window exponential of the singular line is the density of the window times
the exponential of the singular field, up to a constant phase. -/
theorem windowExp_singular (hF : CfFacts κ P 𝓕 X ζ U u₀) {B : ℝ}
    (hU : ∀ o s, ∀ y ∈ H, |U o s y| ≤ B) (hw : CutWindow α β z p n K C)
    (φ : TestOn upperHalfPlaneOpens) {N : ℝ} (θ : ℝ) (r : Ω → ℝ≥0) (o : Ω)
    (hpath : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ X 0 o = 0)
    (hs : SafeAt X ζ (testOf K) φ N o (r o) ∧
      fwdHull (fun s : ℝ => X s.toNNReal o) (r o) ⊆ C) :
    windowExp κ X U (testOf K) (θ • φ : TestOn upperHalfPlaneOpens) r o =
      (densN κ X U (testOf K) r o : ℂ) * cfAt κ X (singUPath α β z X U) φ θ r o *
        cexp (I * θ * ((∫ y in H, φ y * (K y - mirrorPart α β z y) : ℝ) : ℂ)) := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  have hcoe : ⇑(θ • φ : TestOn upperHalfPlaneOpens) = fun y => θ * φ y := rfl
  set c : ℝ := ∫ y in H, φ y * (K y - mirrorPart α β z y) with hc
  obtain ⟨v, hv, hv0, hK1, hK2, hK3⟩ := exists_continuous_drive hpath.1 hpath.2 hs.1.life
  set w : ℝ → ℝ := fun s => X s.toNNReal o with hwdef
  set t : ℝ := (r o : ℝ) with htdef
  have ht : 0 ≤ t := (r o).coe_nonneg
  replace hK1 : fwdHull v t = fwdHull w t := hK1
  replace hK2 : fwdMap v t = fwdMap w t := hK2
  replace hK3 : logDerivFwd v t = logDerivFwd w t := hK3
  have hvC : fwdHull v t ⊆ C := by rw [hK1]; exact hs.2
  have hvH : fwdHull v t ⊆ H := fun y hy => hy.1
  have hz : z ∈ H \ fwdHull v t := hw.mem_compl_hull hvC
  have hull : ∀ y ∈ H, y ∉ H \ fwdHull v t → y ∈ C := fun y hyH hy =>
    hvC (by_contra fun hc' => hy ⟨hyH, hc'⟩)
  have h0 : ∀ y ∉ H, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h' =>
    hy (φ.tsupport_subset h')
  have hφhull : ∀ y ∈ H, y ∉ H \ fwdHull v t → φ y = 0 := fun y hy hy' =>
    image_eq_zero_of_notMem_tsupport fun h' => by
      refine Set.disjoint_left.1 hs.1.disjφ h' ?_
      show y ∈ fwdHull w t
      rw [← hK1]
      exact by_contra fun hc' => hy' ⟨hy, hc'⟩
  obtain ⟨M, R, hFψ⟩ := exists_flowTest_testOf α β hw.pos hw.disj hull hw.smooth hw.supp hw.eq
  obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  obtain ⟨Rφ, hRφ⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
  have hFφ : FlowTest v t φ Mφ (max Rφ 0) :=
    { cont := φ.contDiff.continuous
      bound := fun y => hMφ y
      supp := fun y hy => (hRφ y (subset_closure hy)).trans (le_max_left _ _)
      hull := hφhull
      R0 := le_max_right _ _ }
  have hPv : ∀ a b : ℂ → ℝ, flowPair w t a b = flowPair v t a b :=
    fun a b => (flowPair_congr hK1 hK2 a b).symm
  have hmv : couplingMean κ w t (U o (r o)) = couplingMean κ v t (U o (r o)) := by
    funext y; simp only [couplingMean, hK2, hK3]
  have hm'v : couplingMean κ w t (singU α β w t z (U o (r o))) =
      couplingMean κ v t (singU α β v t z (U o (r o))) := by
    have hinv : fwdMapInv v t = fwdMapInv w t := by
      funext y; unfold fwdMapInv; rw [hK1, hK2]
    have hfs : flowShift α β v t z = flowShift α β w t z := by
      funext y; simp only [flowShift, quotLog, hK1, hK2]
    have hU' : singU α β v t z (U o (r o)) = singU α β w t z (U o (r o)) := by
      funext y; simp only [singU, hinv, hfs]
    rw [hU']
    funext y; simp only [couplingMean, hK2, hK3]
  set m := couplingMean κ v t (U o (r o)) with hm
  have hmc : ContinuousOn m (H \ fwdHull v t) :=
    continuousOn_couplingMean hv ht (hF.harm o (r o))
  -- integrability
  have hφi : IntegrableOn (fun y => |φ y|) H :=
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs.integrableOn
  have hmb : ∀ y ∈ H \ fwdHull v t, φ y ≠ 0 → |m y| ≤ |B| + |chiC κ| * |N| := by
    intro y hy hne
    have h1 : |U o (r o) (fwdMap v t y)| ≤ |B| :=
      (hU o (r o) _ (FwdHolo.mapsTo_fwdMap hv ht hy)).trans (le_abs_self _)
    have h2 : |(logDerivFwd v t y).im| ≤ |N| := by
      rw [hK3]
      exact (hs.1.arg y (by rwa [← hK1]) (Or.inr hne)).trans (le_abs_self _)
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hi1 : IntegrableOn (fun y => m y * φ y) H :=
    (integrableOn_mean hFφ hv ht hmc hmb hφi (fun _ => le_rfl)
      (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))).1
  have hi2 : IntegrableOn (fun y => φ y * flowPot v t (testOf K) y) H :=
    integrableOn_pair (hFφ.mono_radius (le_max_right R (max Rφ 0)))
      (hFψ.mono_radius (le_max_left R (max Rφ 0))) hv ht
  have hi3 : IntegrableOn (fun y => φ y * (K y - mirrorPart α β z y)) H := by
    have hcont : ContinuousOn (fun y => φ y * (K y - mirrorPart α β z y)) H := by
      refine φ.contDiff.continuous.continuousOn.mul (hw.smooth.continuous.continuousOn.sub ?_)
      intro y hy
      obtain ⟨ha, hl⟩ := harmonicAt_plain (z := z) (w := y) hz.1 hy
      refine (((continuousAt_const (y := -α)).mul ha.1.continuousAt).add
        ((continuousAt_const (y := β)).mul hl.1.continuousAt)).continuousWithinAt
    have h1 : Continuous fun y => φ y * (K y - mirrorPart α β z y) := by
      refine continuous_iff_continuousAt.2 fun y => ?_
      by_cases hy : y ∈ tsupport φ
      · exact hcont.continuousAt ((isOpen_lt continuous_const continuous_im).mem_nhds
          (φ.tsupport_subset hy))
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
    exact (h1.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right).integrableOn
  -- the three integrals
  have hcross : flowPair v t (testOf K) (θ • φ : TestOn upperHalfPlaneOpens) =
      θ * ∫ y in H, φ y * flowPot v t (testOf K) y := by
    have hFθ : FlowTest v t (fun y => θ * φ y) (|θ| * Mφ) (max Rφ 0) := by
      refine
        { cont := continuous_const.mul hFφ.cont
          bound := fun y => ?_
          supp := fun y hy => hFφ.supp y (right_ne_zero_of_mul hy)
          hull := fun y hy hy' => by rw [hFφ.hull y hy hy', mul_zero]
          R0 := hFφ.R0 }
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hFφ.bound y) (abs_nonneg _)
    rw [hcoe, flowPair_comm (hFψ.mono_radius (le_max_left R (max Rφ 0)))
      (hFθ.mono_radius (le_max_right R (max Rφ 0))) hv ht, flowPair, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  have hself : flowPair v t (θ • φ : TestOn upperHalfPlaneOpens)
      (θ • φ : TestOn upperHalfPlaneOpens) = θ ^ 2 * loewnerGreenEnergy w t φ := by
    have hE : loewnerGreenEnergy w t φ = flowPair v t φ φ := by
      rw [← loewnerGreenEnergy_eq_flowPair φ hFφ]
      simp only [loewnerGreenEnergy, hK2]
    rw [hE, hcoe]
    simp only [flowPair, flowPot]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h1 : ∀ x, greenH (flowExt v t y) (flowExt v t x) * (θ * φ x) =
        θ * (greenH (flowExt v t y) (flowExt v t x) * φ x) := fun x => by ring
    simp only [h1, integral_const_mul]
    ring
  have hmθ : flowMean m (θ • φ : TestOn upperHalfPlaneOpens) = θ * ∫ y in H, m y * φ y := by
    rw [hcoe, flowMean, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  have hsing : ∫ y, couplingMean κ w t (singU α β w t z (U o (r o))) y * φ y =
      (∫ y in H, m y * φ y) + (∫ y in H, φ y * flowPot v t (testOf K) y) - c := by
    rw [hm'v, setIntegral_mean_eq, flowMean, hc, ← integral_add hi1 hi2,
      ← integral_sub (show Integrable (fun y => m y * φ y + φ y * flowPot v t (testOf K) y)
        (volume.restrict H) from hi1.add hi2) hi3]
    refine setIntegral_congr_fun hHm fun y hy => ?_
    rcases eq_or_ne (φ y) 0 with h | h
    · simp [h]
    have hyU : y ∈ H \ fwdHull v t := by
      by_contra hc'; exact h (hφhull y hy hc')
    rw [couplingMean_singU hv hv0 ht hyU, singularMean_eq_flowShift,
      flowPot_testOf α β hv hv0 ht hw.pos hw.disj hull hw.smooth hw.supp hw.odd hw.eq hyU,
      hw.start]
    simp only [hm]
    ring
  have hmw : couplingMean κ (fun s : ℝ => X s.toNNReal o) (r o) (U o (r o)) = m := hmv
  have hPw : ∀ a b : ℂ → ℝ, flowPair (fun s : ℝ => X s.toNNReal o) (r o) a b =
      flowPair v t a b := hPv
  simp only [windowExp, densN, cfAt, singUPath, hmw, hPw]
  change _ = _ * cexp (I * θ * ((∫ y, couplingMean κ w t (singU α β w t z (U o (r o))) y * φ y :
    ℝ) : ℂ) - θ ^ 2 * ((loewnerGreenEnergy w t φ : ℝ) : ℂ) / 2) * cexp (I * θ * c)
  rw [hsing, hcross, hself, hmθ, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The window identity of the singular line.** -/
theorem setIntegral_densN_cfAt_eq (hF : CfFacts κ P 𝓕 X ζ U u₀) {B : ℝ}
    (hU : ∀ o s, ∀ y ∈ H, |U o s y| ≤ B) (hw : CutWindow α β z p n K C)
    (φ : TestOn upperHalfPlaneOpens) {N : ℝ} {σ τ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (usualAugmentation 𝓕 P) fun o => (σ o : WithTop ℝ≥0))
    (hτ : IsStoppingTime (usualAugmentation 𝓕 P) fun o => (τ o : WithTop ℝ≥0))
    (hστ : ∀ o, σ o ≤ τ o)
    (hsσ : ∀ᵐ o ∂P, SafeAt X ζ (testOf K) φ N o (σ o) ∧
      fwdHull (fun s : ℝ => X s.toNNReal o) (σ o) ⊆ C)
    (hsτ : ∀ᵐ o ∂P, SafeAt X ζ (testOf K) φ N o (τ o) ∧
      fwdHull (fun s : ℝ => X s.toNNReal o) (τ o) ⊆ C)
    {S : Set Ω} (hS : MeasurableSet[hσ.measurableSpace] S) (θ : ℝ) :
    ∫ o in S, (densN κ X U (testOf K) τ o : ℂ) * cfAt κ X (singUPath α β z X U) φ θ τ o ∂P =
      ∫ o in S, (densN κ X U (testOf K) σ o : ℂ) * cfAt κ X (singUPath α β z X U) φ θ σ o ∂P := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  have hcoe : ⇑(θ • φ : TestOn upperHalfPlaneOpens) = fun y => θ * φ y := rfl
  set c : ℝ := ∫ y in H, φ y * (K y - mirrorPart α β z y) with hc
  -- the pathwise identity
  have key := fun (r : Ω → ℝ≥0) (o : Ω) hpath hs =>
    windowExp_singular (α := α) (β := β) (z := z) hF hU hw φ (N := N) θ r o hpath hs
  rw [show (∫ y in H, φ y * (K y - mirrorPart α β z y)) = c from hc.symm] at key
  -- safety for `θ • φ`
  have hsafe : ∀ (r : Ω → ℝ≥0) (o : Ω), SafeAt X ζ (testOf K) φ N o (r o) →
      SafeAt X ζ (testOf K) (θ • φ : TestOn upperHalfPlaneOpens) N o (r o) := by
    intro r o h
    refine ⟨h.life, h.disjψ, h.disjφ.mono_left ?_,
      fun y hy hne => h.arg y hy (hne.imp_right fun h1 h0 => h1 ?_)⟩
    · rw [hcoe]; exact tsupport_mul_subset_right
    · rw [hcoe]; simp [h0]
  have h := setIntegral_windowExp_eq hF hU (contDiff_testOf hw.smooth)
    (hasCompactSupport_testOf hw.supp) (θ • φ) hσ hτ hστ
    (hsσ.mono fun o h => hsafe σ o h.1) (hsτ.mono fun o h => hsafe τ o h.1) hS
  have hform : ∀ (r : Ω → ℝ≥0), (∀ᵐ o ∂P, SafeAt X ζ (testOf K) φ N o (r o) ∧
      fwdHull (fun s : ℝ => X s.toNNReal o) (r o) ⊆ C) →
      ∫ o in S, windowExp κ X U (testOf K) (θ • φ : TestOn upperHalfPlaneOpens) r o ∂P =
        (∫ o in S, (densN κ X U (testOf K) r o : ℂ) *
          cfAt κ X (singUPath α β z X U) φ θ r o ∂P) * cexp (I * θ * c) := by
    intro r hr
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hF.path, hr] with o h1 h2
    exact key r o h1 h2
  rw [hform τ hsτ, hform σ hsσ] at h
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) h

end Window

end IGBlueprint.PrintedIV.R4A
