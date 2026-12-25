import IGBlueprint.Lib.PrintedR4APaste
import InteractingSLE.Spec.Sec7.SideHeightHull
import InteractingSLE.Spec.Sec5.GlueCondUnionImgLim

/-!
# The harmonic function of the singular line

With `m_t = 𝔥_t` the mean of the ordinary line, the density of the singular line against the
ordinary one is `exp (∫ h_t ψ)` with `h_t = m_t - u₀ + flowShift_t / 2`. Here: `h_t` is harmonic off
the hull, and tends to zero at the real points far from the driving function and the force points.
These are the two hypotheses of `integral_testOf_window_eq`, so `∫ h_t ψ` does not depend on the
window.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology Metric Complex InnerProductSpace
open QuantumZipper InteractingSLE InteractingSLE.ConformalImage InteractingSLE.ConformalImageFull
open scoped ComplexConjugate Real

namespace IGBlueprint.PrintedIV.R4A

/-! ### Real points far from the driving function -/

/-- While the driving function stays on one side, a point beyond it moves away from it. -/
theorem re_le_re_gmap {W : ℝ → ℝ} (hW : Continuous W) {t R ε : ℝ} (ht : 0 ≤ t)
    (hWR : ∀ s ∈ Icc (0 : ℝ) t, ε * W s ≤ R) {z : ℂ}
    (hz : z ∈ H \ fwdHull W t) (hzR : R < ε * z.re) :
    ε * z.re ≤ ε * ((fwdMap W t z).re + W t) := by
  set f : ℝ → ℂ := fun s => fwdMap W s z with hf
  have hfc : ContinuousOn f (Icc 0 t) := Ito.continuousOn_fwdMap_time' hW ht hz
  have hne : ∀ s ∈ Icc (0 : ℝ) t, f s ≠ 0 := fun s hs h0 => by
    have hsU : z ∈ H \ fwdHull W s := ⟨hz.1, fun h => hz.2 (fwdHull_mono.1 hs.2 h)⟩
    have := FwdHolo.mapsTo_fwdMap hW hs.1 hsU
    rw [show fwdMap W s z = f s from rfl, h0] at this
    exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (0 : ℂ).im from this)
  -- the displacement is nonnegative as long as `ε Re f` stays positive before the time
  have key : ∀ s ∈ Icc (0 : ℝ) t, (∀ r ∈ Ioo (0 : ℝ) s, 0 < ε * (f r).re) →
      ε * z.re ≤ ε * ((f s).re + W s) := by
    intro s hs hpos
    have hsub : Icc (0 : ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hint : IntervalIntegrable (fun r => 2 / f r) volume 0 s := by
      refine ContinuousOn.intervalIntegrable_of_Icc hs.1 ?_
      exact continuousOn_const.div (hfc.mono hsub) fun r hr => hne r (hsub hr)
    have heq := Ito.fwdMap_eq_sub_add_integral hW ht hz hs
    have hre : (f s).re + W s = z.re + ∫ r in (0 : ℝ)..s, (2 / f r).re := by
      have h1 : f s = z - W s + ∫ r in (0 : ℝ)..s, 2 / f r := heq
      have h2 : (∫ r in (0 : ℝ)..s, 2 / f r).re = ∫ r in (0 : ℝ)..s, (2 / f r).re :=
        (Complex.reCLM.intervalIntegral_comp_comm hint).symm
      rw [h1, add_re, sub_re, ofReal_re, h2]
      ring
    have hnn : 0 ≤ ε * ∫ r in (0 : ℝ)..s, (2 / f r).re := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hs.1,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun r hr => ?_
      have h1 : (2 / f r).re = 2 * (f r).re / normSq (f r) := by
        rw [div_re]; simp
      rw [h1, mul_div_assoc', mul_left_comm]
      exact div_nonneg (mul_nonneg zero_le_two (hpos r hr).le) (normSq_nonneg _)
    rw [hre, mul_add]
    linarith
  have hS : ∀ s ∈ Icc (0 : ℝ) t, 0 < ε * (f s).re := by
    by_contra hcon
    push Not at hcon
    set S : Set ℝ := Icc 0 t ∩ {s | ε * (f s).re ≤ 0} with hSd
    have hSne : S.Nonempty := by
      obtain ⟨s, hs, h⟩ := hcon
      exact ⟨s, hs, h⟩
    have hScl : IsClosed S :=
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hfc)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    have hτ : sInf S ∈ S := hScl.csInf_mem hSne hbdd
    set τ := sInf S with hτd
    have hpos : ∀ r ∈ Ioo (0 : ℝ) τ, 0 < ε * (f r).re := fun r hr => by
      by_contra h
      have : r ∈ S := ⟨⟨hr.1.le, hr.2.le.trans hτ.1.2⟩, not_lt.1 h⟩
      exact not_lt.2 (csInf_le hbdd this) hr.2
    have h1 := key τ hτ.1 hpos
    have h2 := hWR τ hτ.1
    have h3 : ε * (f τ).re ≤ 0 := hτ.2
    rw [mul_add] at h1
    linarith
  exact key t (right_mem_Icc.2 ht) fun r hr => hS r ⟨hr.1.le, hr.2.le⟩

/-- The image of a far real point stays at least as far. -/
theorem le_re_bdryVal {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t R ε x ρ : ℝ} (ht : 0 ≤ t)
    (hWR : ∀ s ∈ Icc (0 : ℝ) t, ε * W s ≤ R) (hρ : 0 < ρ)
    (hd : Disjoint (ball (x : ℂ) ρ) (fwdHull W t)) (hx : R < ε * x) :
    ε * x ≤ ε * (bdryVal W x t).re := by
  have hlim := (bdryVal_spec hW hW0 ht hρ hd).2
  have : (𝓝[H] (x : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]
    simp
  have h1 : Tendsto (fun z : ℂ => ε * z.re) (𝓝[H] (x : ℂ)) (𝓝 (ε * x)) := by
    have : Tendsto (fun z : ℂ => ε * z.re) (𝓝 (x : ℂ)) (𝓝 (ε * (x : ℂ).re)) :=
      (continuous_const.mul Complex.continuous_re).tendsto _
    rw [ofReal_re] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z => ε * (gmap W t z).re) (𝓝[H] (x : ℂ))
      (𝓝 (ε * (bdryVal W x t).re)) :=
    (((continuous_const.mul Complex.continuous_re).tendsto _).comp hlim)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  have h3 : ∀ᶠ z in 𝓝[H] (x : ℂ), R < ε * z.re := h1.eventually (eventually_gt_nhds hx)
  filter_upwards [h3, nhdsWithin_le_nhds (ball_mem_nhds (x : ℂ) hρ), self_mem_nhdsWithin] with
    z hz hzb hzH
  have hzU : z ∈ H \ fwdHull W t := ⟨hzH, fun h => Set.disjoint_left.1 hd hzb h⟩
  have := re_le_re_gmap hW ht hWR hzU hz
  simpa only [gmap, add_re, ofReal_re] using this

/-! ### The boundary data far away do not change -/

theorem forceBoundaryData_far (κ : ℝ) {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    {vL vL' : Fin nL → ℝ} {vR vR' : Fin nR → ℝ} {x y w R : ℝ} (hR : 0 ≤ R) (hx : R < |x|)
    (hxy : 0 < x → x ≤ y + w) (hxy' : x < 0 → y + w ≤ x) (hw : |w| ≤ R)
    (hL : ∀ i, |vL i| ≤ R) (hRr : ∀ i, |vR i| ≤ R)
    (hL' : ∀ i, |vL' i + w| ≤ R) (hR' : ∀ i, |vR' i + w| ≤ R) :
    forceBoundaryData κ ρL ρR vL' vR' y = forceBoundaryData κ ρL ρR vL vR x ∧
      y ∉ forceJumpSet vL' vR' ∧ x ∉ forceJumpSet vL vR := by
  have hxj : x ∉ forceJumpSet vL vR := by
    rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
    · rw [h, abs_zero] at hx; exact absurd hx (not_lt.2 hR)
    · rw [← h] at hx; exact absurd hx (not_lt.2 (hL i))
    · rw [← h] at hx; exact absurd hx (not_lt.2 (hRr i))
  have hwb := abs_le.1 hw
  rcases lt_abs.1 hx with h | h
  · have hx0 : 0 < x := hR.trans_lt h
    have hy := hxy hx0
    have hy0 : 0 < y := by linarith
    have hyL : ∀ i, vL' i < y := fun i => by
      have := (abs_le.1 (hL' i)).2; linarith
    have hyR : ∀ i, vR' i < y := fun i => by
      have := (abs_le.1 (hR' i)).2; linarith
    refine ⟨?_, ?_, hxj⟩
    · rw [forceBoundaryData, forceBoundaryData, ite_eq_right (not_lt.2 hy0.le),
        ite_eq_right (not_lt.2 hx0.le)]
      congr 2
      refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
      exact iff_of_true (hyR i).le (((le_abs_self _).trans (hRr i)).trans h.le)
    · rintro (h0 | ⟨i, h0⟩ | ⟨i, h0⟩)
      · exact hy0.ne' h0
      · exact (hyL i).ne h0
      · exact (hyR i).ne h0
  · have hx0 : x < 0 := by linarith
    have hy := hxy' hx0
    have hy0 : y < 0 := by linarith
    have hyL : ∀ i, y < vL' i := fun i => by
      have := (abs_le.1 (hL' i)).1; linarith
    have hyR : ∀ i, y < vR' i := fun i => by
      have := (abs_le.1 (hR' i)).1; linarith
    refine ⟨?_, ?_, hxj⟩
    · rw [forceBoundaryData, forceBoundaryData, ite_eq_left hy0, ite_eq_left hx0]
      congr 2
      refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
      refine iff_of_true (hyL i) ?_
      have := (abs_le.1 (hL i)).1; linarith
    · rintro (h0 | ⟨i, h0⟩ | ⟨i, h0⟩)
      · exact hy0.ne h0
      · exact (hyL i).ne' h0
      · exact (hyR i).ne' h0

/-! ### The harmonic function -/

/-- `h_t = 𝔥_t - u₀ + flowShift_t / 2`. -/
def driveH (κ α β : ℝ) (W : ℝ → ℝ) (t : ℝ) (z : ℂ) (ut u₀ : ℂ → ℝ) (w : ℂ) : ℝ :=
  couplingMean κ W t ut w - u₀ w + flowShift α β W t z w / 2

theorem harmonicOnNhd_driveH {κ α β t : ℝ} {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ H \ fwdHull W t) {ut u₀ : ℂ → ℝ} (hut : HarmonicOnNhd ut H)
    (hu₀ : HarmonicOnNhd u₀ H) :
    HarmonicOnNhd (driveH κ α β W t z ut u₀) (H \ fwdHull W t) := by
  intro w hw
  have h1 := Sec7.SideHeight.harmonicOnNhd_couplingMean (κ := κ) hW ht hut w hw
  have h2 := harmonicOnNhd_flowShift (α := α) (β := β) hW hW0 ht hz w hw
  have h3 := (h1.sub (hu₀ w hw.1)).add (h2.const_smul (c := (2 : ℝ)⁻¹))
  have e : (couplingMean κ W t ut - u₀ + (2 : ℝ)⁻¹ • flowShift α β W t z) =
      driveH κ α β W t z ut u₀ := by
    funext v
    simp only [driveH, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rwa [e] at h3

/-- The shift of the mean vanishes on the real line off the closure of the hull. -/
theorem tendsto_flowShift {α β t : ℝ} {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    {z : ℂ} {p : ℕ → ℂ} {n : ℕ} {K : ℂ → ℝ} {C : Set ℂ} (hw : CutWindow α β z p n K C)
    (hC : fwdHull W t ⊆ C) {x : ℝ} (hx : (x : ℂ) ∉ closure (fwdHull W t)) :
    Tendsto (flowShift α β W t z) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hull : ∀ w ∈ H, w ∉ H \ fwdHull W t → w ∈ C := fun w hwH h =>
    hC (by_contra fun hc => h ⟨hwH, hc⟩)
  obtain ⟨M, R, hF⟩ := exists_flowTest_testOf α β hw.pos hw.disj hull hw.smooth hw.supp hw.eq
  obtain ⟨ρ, hρ, hρd⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hx
  have hd : Disjoint (ball (x : ℂ) ρ) (fwdHull W t) :=
    Set.disjoint_left.2 fun v hv h => hρd hv (subset_closure h)
  have hev : ∀ᶠ v in 𝓝[H] (x : ℂ), v ∈ H \ fwdHull W t := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (x : ℂ) hρ), self_mem_nhdsWithin] with v hv hvH
    exact ⟨hvH, fun h => Set.disjoint_left.1 hd hv h⟩
  have hle : 𝓝[H] (x : ℂ) ≤ 𝓝[H \ fwdHull W t] (x : ℂ) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.2 hev)
  have hle' : 𝓝[H \ fwdHull W t] (x : ℂ) ≤ 𝓝[H] (x : ℂ) := nhdsWithin_mono _ sdiff_subset
  have him : Tendsto (fun v => (fwdMap W t v).im) (𝓝[H \ fwdHull W t] (x : ℂ)) (𝓝 0) := by
    obtain ⟨him0, hlim⟩ := bdryVal_spec hW hW0 ht hρ hd
    have h1 := ((Complex.continuous_im.tendsto _).comp hlim).mono_left hle'
    rw [him0] at h1
    refine h1.congr fun v => ?_
    simp only [Function.comp_apply, gmap, add_im, ofReal_im, add_zero]
  have h1 := (tendsto_flowPot_boundary hF hW ht him).mono_left hle
  have hK0 : K (x : ℂ) = 0 := by
    have := hw.odd (x : ℂ)
    rw [conj_ofReal] at this
    linarith
  have h2 : Tendsto K (𝓝[H] (x : ℂ)) (𝓝 0) := by
    rw [← hK0]
    exact hw.smooth.continuous.continuousAt.mono_left nhdsWithin_le_nhds
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hev] with v hv
  rw [flowPot_testOf α β hW hW0 ht hw.pos hw.disj hull hw.smooth hw.supp hw.odd hw.eq hv,
    hw.start]
  ring

/-- The pathwise data at time `t` under which `h_t` vanishes beyond `R`. -/
structure FarData (κ : ℝ) {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (W : ℝ → ℝ) (t R : ℝ)
    (vL vL₀ : Fin nL → ℝ) (vR vR₀ : Fin nR → ℝ) (ut u₀ : ℂ → ℝ) : Prop where
  drive : ∀ s ∈ Icc (0 : ℝ) t, |W s| ≤ R
  left₀ : ∀ i, |vL₀ i| ≤ R
  right₀ : ∀ i, |vR₀ i| ≤ R
  left : ∀ i, |vL i| ≤ R
  right : ∀ i, |vR i| ≤ R
  ext₀ : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR vL₀ vR₀)
    (forceJumpSet vL₀ vR₀) u₀
  ext : IsBoundedHarmonicExtension
    (forceBoundaryData κ ρL ρR (fun i => vL i - W t) (fun i => vR i - W t))
    (forceJumpSet (fun i => vL i - W t) (fun i => vR i - W t)) ut

theorem tendsto_driveH {κ α β t R : ℝ} {nL nR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {vL vL₀ : Fin nL → ℝ}
    {vR vR₀ : Fin nR → ℝ} {ut u₀ : ℂ → ℝ} (h : FarData κ ρL ρR W t R vL vL₀ vR vR₀ ut u₀)
    {z : ℂ} {p : ℕ → ℂ} {n : ℕ} {K : ℂ → ℝ} {C : Set ℂ} (hw : CutWindow α β z p n K C)
    (hC : fwdHull W t ⊆ C) {x : ℝ} (hxR : R < |x|) (hx : (x : ℂ) ∉ closure (fwdHull W t)) :
    Tendsto (driveH κ α β W t z ut u₀) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (h.drive 0 (left_mem_Icc.2 ht))
  obtain ⟨ρ, hρ, hρd⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hx
  have hd : Disjoint (ball (x : ℂ) ρ) (fwdHull W t) :=
    Set.disjoint_left.2 fun v hv hv' => hρd hv (subset_closure hv')
  set y : ℝ := (bdryVal W x t - W t).re with hy
  have hyw : y + W t = (bdryVal W x t).re := by simp [hy]
  have hfar : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → R < ε * x → ε * x ≤ ε * (y + W t) := by
    intro ε hε hεx
    rw [hyw]
    refine le_re_bdryVal hW hW0 ht (fun s hs => ?_) hρ hd hεx
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    rcases hε with rfl | rfl <;> simpa using h.drive s hs
  have hxy : 0 < x → x ≤ y + W t := fun h0 => by
    have := hfar 1 (Or.inl rfl) (by rwa [one_mul, ← abs_of_pos h0])
    simpa using this
  have hxy' : x < 0 → y + W t ≤ x := fun h0 => by
    have := hfar (-1) (Or.inr rfl) (by rwa [neg_one_mul, ← abs_of_neg h0])
    linarith
  obtain ⟨heq, hyj, hxj⟩ := forceBoundaryData_far κ ρL ρR (vL := vL₀) (vR := vR₀)
    (vL' := fun i => vL i - W t) (vR' := fun i => vR i - W t) (w := W t) (x := x) (y := y) hR hxR
    hxy hxy' (h.drive t (right_mem_Icc.2 ht)) h.left₀ h.right₀
    (fun i => by simpa using h.left i) (fun i => by simpa using h.right i)
  have h1 := Sec5.GlueImg.tendsto_couplingMean_of_real hW hW0 ht hρ hd κ h.ext hyj
  rw [← hy, heq] at h1
  have h2 := h.ext₀.2.2 x hxj
  have h3 := (tendsto_flowShift (α := α) (β := β) hW hW0 ht hw hC hx).div_const 2
  have h4 := (h1.sub h2).add h3
  rw [sub_self, zero_div, add_zero] at h4
  exact h4

/-- **The density does not depend on the window.** -/
theorem integral_driveH_window_eq {κ α β t R : ℝ} {nL nR : ℕ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    {vL vL₀ : Fin nL → ℝ} {vR vR₀ : Fin nR → ℝ} {ut u₀ : ℂ → ℝ}
    (h : FarData κ ρL ρR W t R vL vL₀ vR vR₀ ut u₀) {z : ℂ} (hz : z ∈ H \ fwdHull W t)
    {p p' : ℕ → ℂ} {n n' : ℕ} {K1 K2 : ℂ → ℝ} {C1 C2 : Set ℂ}
    (w1 : CutWindow α β z p n K1 C1) (w2 : CutWindow α β z p' n' K2 C2)
    (h1 : fwdHull W t ⊆ C1) (h2 : fwdHull W t ⊆ C2)
    (r1 : ∀ x : ℝ, |x| ≤ R → (x : ℂ) ∈ C1) (r2 : ∀ x : ℝ, |x| ≤ R → (x : ℂ) ∈ C2) :
    IntegrableOn (fun v => driveH κ α β W t z ut u₀ v * testOf K1 v) H ∧
      IntegrableOn (fun v => driveH κ α β W t z ut u₀ v * testOf K2 v) H ∧
      ∫ v in H, driveH κ α β W t z ut u₀ v * testOf K1 v =
        ∫ v in H, driveH κ α β W t z ut u₀ v * testOf K2 v :=
  integral_testOf_window_eq hW ht w1 w2 h1 h2 r1 r2
    (harmonicOnNhd_driveH hW hW0 ht hz h.ext.1 h.ext₀.1)
    fun _ hxR hx => tendsto_driveH hW hW0 ht h w1 h1 hxR hx

end IGBlueprint.PrintedIV.R4A
