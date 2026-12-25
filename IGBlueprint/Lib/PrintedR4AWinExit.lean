import IGBlueprint.Lib.PrintedR4ADens
import IGBlueprint.Lib.PrintedR4AGauge
import IGBlueprint.Lib.PrintedR4AChain5

/-!
# The exit times of the windows, and the density up to them

The paths of the ordinary line are stopped at an announcing time and made continuous off a null
set. The exit time of a window is then a stopping time of the usual augmentation. Up to it the
window is open and safe, so the density process has the optional sampling property there, and hence
up to the maximum of finitely many exit times.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Topology Metric Complex InnerProductSpace
open QuantumZipper InteractingSLE InteractingSLE.GB7a InteractingSLE.Coupling InteractingSLE.Ito
  LQGMetric GFF
open scoped NNReal ENNReal ComplexConjugate Real ContDiff Laplacian

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {U : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ} {κ α β : ℝ} {z : ℂ} {a : ℝ≥0}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {B : ℝ}
  {T : Ω → ℝ≥0}

/-- A time before the lifetime, and the positions of the force points at time zero. -/
structure ExitData (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ) (a : ℝ≥0) (T : Ω → ℝ≥0) : Prop where
  time : IsST (usualAugmentation 𝓕 P) T
  before : ∀ᵐ o ∂P, (T o : ℝ≥0∞) < ζ o
  startL : ∀ᵐ o ∂P, ∀ i, VL i 0 o = vL₀ i
  startR : ∀ᵐ o ∂P, ∀ i, VR i 0 o = vR₀ i
  gauge : (∑ i, |vL₀ i|) + ∑ i, |vR₀ i| ≤ (a : ℝ)

/-- What the good paths satisfy. -/
def GoodPath (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ) (T : Ω → ℝ≥0) (o : Ω) : Prop :=
  CfPath (fun t => X t o) (fun i t => VL i t o) (fun i t => VR i t o) (ζ o) ∧
    (∀ i, VL i 0 o = vL₀ i) ∧ (∀ i, VR i 0 o = vR₀ i) ∧ (T o : ℝ≥0∞) < ζ o

/-- A measurable set of full measure of good paths. -/
def goodSet (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ)
    (T : Ω → ℝ≥0) : Set Ω :=
  (toMeasurable P {o | ¬GoodPath X VL VR ζ vL₀ vR₀ T o})ᶜ

theorem goodPath_of_mem {o : Ω} (ho : o ∈ goodSet P X VL VR ζ vL₀ vR₀ T) :
    GoodPath X VL VR ζ vL₀ vR₀ T o :=
  by_contra fun h => ho (subset_toMeasurable P _ h)

theorem goodSet_null (hD : CfDrive P 𝓕 X VL VR ζ) (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T) :
    P (goodSet P X VL VR ζ vL₀ vR₀ T)ᶜ = 0 := by
  have h : ∀ᵐ o ∂P, GoodPath X VL VR ζ vL₀ vR₀ T o := by
    filter_upwards [hD.path, hX.startL, hX.startR, hX.before] with o h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [goodSet, compl_compl, measure_toMeasurable]
  exact ae_iff.1 h

theorem goodSet_ae (hD : CfDrive P 𝓕 X VL VR ζ) (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T) :
    ∀ᵐ o ∂P, o ∈ goodSet P X VL VR ζ vL₀ vR₀ T :=
  ae_iff.2 (goodSet_null hD hX)

theorem measurableSet_goodSet (hD : CfDrive P 𝓕 X VL VR ζ)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T) (t : ℝ≥0) :
    MeasurableSet[usualAugmentation 𝓕 P t] (goodSet P X VL VR ζ vL₀ vR₀ T) := by
  have h := measurableSet_usualAugmentation_of_null (𝓕 := 𝓕) (P := P)
    (measurableSet_toMeasurable P {o | ¬GoodPath X VL VR ζ vL₀ vR₀ T o})
    (by simpa [goodSet] using goodSet_null hD hX) t
  exact h.compl

/-- A path stopped at `T` on the set `G`, and zero off it. -/
def stp (G : Set Ω) (T : Ω → ℝ≥0) (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (o : Ω) : ℝ :=
  G.indicator (fun o => Y (min t (T o)) o) o

/-- The size of the stopped driver and force points. -/
def gpath (G : Set Ω) (T : Ω → ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (o : Ω) : ℝ :=
  |stp G T X t o| + (∑ i, |stp G T (VL i) t o|) + ∑ i, |stp G T (VR i) t o|

/-- The exit time of a window. -/
def winExit (G : Set Ω) (T : Ω → ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (q : Win z a) (o : Ω) : ℝ≥0 :=
  min (exitT (fun t => stp G T X t o) (fun t => gpath G T X VL VR t o) (winS z q.1.1 q.1.2)
    (winc q.1.2) q.1.2) (T o)

theorem stp_of_le {G : Set Ω} {Y : ℝ≥0 → Ω → ℝ} {o : Ω} (ho : o ∈ G) {t : ℝ≥0} (ht : t ≤ T o) :
    stp G T Y t o = Y t o := by
  rw [stp, indicator_of_mem ho, min_eq_left ht]

theorem stp_facts (hD : CfDrive P 𝓕 X VL VR ζ) (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T)
    {Y : ℝ≥0 → Ω → ℝ} (hY : AdaptedBefore 𝓕 ζ Y)
    (hYc : ∀ o ∈ goodSet P X VL VR ζ vL₀ vR₀ T,
      ContinuousOn (fun t => Y t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o}) :
    (∀ t, Measurable[usualAugmentation 𝓕 P t]
        (stp (goodSet P X VL VR ζ vL₀ vR₀ T) T Y t)) ∧
      ∀ o, Continuous fun t => stp (goodSet P X VL VR ζ vL₀ vR₀ T) T Y t o := by
  have : (usualAugmentation 𝓕 P).IsRightContinuous := isRightContinuous_usualAugmentation _ _
  exact stopped_before (X := Y) (ζ := ζ) (𝓖 := usualAugmentation 𝓕 P)
    (fun t A hA => le_usualAugmentation 𝓕 P t _ (hY t A hA)) hX.time
    (measurableSet_goodSet hD hX) hYc (fun o ho => (goodPath_of_mem ho).2.2.2)

theorem path_facts (hD : CfDrive P 𝓕 X VL VR ζ) (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T)
    (L : ℝ≥0) (haq : (a : ℝ) ≤ L) :
    (∀ t, Measurable[usualAugmentation 𝓕 P t]
        (stp (goodSet P X VL VR ζ vL₀ vR₀ T) T X t)) ∧
    (∀ t, Measurable[usualAugmentation 𝓕 P t]
        (gpath (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR t)) ∧
    (∀ o, Continuous fun t => stp (goodSet P X VL VR ζ vL₀ vR₀ T) T X t o) ∧
    (∀ o, Continuous fun t => gpath (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR t o) ∧
    (∀ o, stp (goodSet P X VL VR ζ vL₀ vR₀ T) T X 0 o = 0) ∧
    (∀ o, gpath (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR 0 o ≤ (L : ℝ)) := by
  set G := goodSet P X VL VR ζ vL₀ vR₀ T with hG
  have hW := stp_facts hD hX hD.adW fun o ho => (goodPath_of_mem ho).1.2.1
  have hL := fun i => stp_facts hD hX (hD.adL i) fun o ho => (goodPath_of_mem ho).1.2.2.1 i
  have hR := fun i => stp_facts hD hX (hD.adR i) fun o ho => (goodPath_of_mem ho).1.2.2.2.1 i
  rw [← hG] at hW hL hR
  have h00 : ∀ o ∈ G, ∀ Y : ℝ≥0 → Ω → ℝ, stp G T Y 0 o = Y 0 o := fun o ho Y =>
    stp_of_le ho zero_le
  have hoff : ∀ o ∉ G, ∀ (Y : ℝ≥0 → Ω → ℝ) t, stp G T Y t o = 0 := fun o ho Y t =>
    indicator_of_notMem ho _
  have h0 : ∀ o, stp G T X 0 o = 0 := by
    intro o
    by_cases ho : o ∈ G
    · rw [h00 o ho]
      exact (goodPath_of_mem ho).1.1
    · exact hoff o ho _ _
  refine ⟨hW.1, fun t => ?_, hW.2, fun o => ?_, h0, fun o => ?_⟩
  · letI : MeasurableSpace Ω := usualAugmentation 𝓕 P t
    refine (((hW.1 t).norm).add ?_).add ?_
    · exact Finset.measurable_sum _ fun i _ => ((hL i).1 t).norm
    · exact Finset.measurable_sum _ fun i _ => ((hR i).1 t).norm
  · refine (((hW.2 o).abs).add ?_).add ?_
    · exact continuous_finsetSum _ fun i _ => ((hL i).2 o).abs
    · exact continuous_finsetSum _ fun i _ => ((hR i).2 o).abs
  · refine le_trans ?_ haq
    rw [gpath, h0, abs_zero, zero_add]
    by_cases ho : o ∈ G
    · have h1 : ∀ i, stp G T (VL i) 0 o = vL₀ i := fun i =>
        (h00 o ho _).trans ((goodPath_of_mem ho).2.1 i)
      have h2 : ∀ i, stp G T (VR i) 0 o = vR₀ i := fun i =>
        (h00 o ho _).trans ((goodPath_of_mem ho).2.2.1 i)
      simp only [h1, h2]
      exact hX.gauge
    · simp only [hoff o ho, abs_zero, Finset.sum_const_zero, add_zero]
      exact a.coe_nonneg

theorem isST_winExit (hD : CfDrive P 𝓕 X VL VR ζ) (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T)
    (q : Win z a) :
    IsST (usualAugmentation 𝓕 P)
      (winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q) := by
  have : (usualAugmentation 𝓕 P).IsRightContinuous := isRightContinuous_usualAugmentation _ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := path_facts hD hX (q.1.2 : ℝ≥0) (by simpa using q.2.2)
  exact IsST.min (isStoppingTime_exitT (𝓖 := usualAugmentation 𝓕 P) h1 h2 h3 h4 h5 h6
    winS_subset winc_pos winc_le_one) hX.time

/-- Up to its exit time a window is open. -/
theorem atWin_of_le (hD : CfDrive P 𝓕 X VL VR ζ) (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T)
    (q : Win z a) {o : Ω} (ho : o ∈ goodSet P X VL VR ζ vL₀ vR₀ T) {r : ℝ≥0}
    (hr : r ≤ winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q o) :
    AtWin X VL VR ζ q o r := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := path_facts hD hX (q.1.2 : ℝ≥0) (by simpa using q.2.2)
  have hrT : r ≤ T o := hr.trans (min_le_right _ _)
  have hg := (le_exitT_iff (h3 o) (h4 o) (h5 o) (h6 o) winS_subset winc_pos
    winc_le_one).1 (hr.trans (min_le_left _ _))
  have hb : ∀ s ≤ r, |X s o| + (∑ i, |VL i s o|) + (∑ i, |VR i s o|) ≤ (q.1.2 : ℝ) := by
    intro s hs
    have h := hg.2.2 s hs
    simp only [gpath, stp_of_le ho (hs.trans hrT)] at h
    simpa using h
  have hsumL : ∀ s : ℝ≥0, 0 ≤ ∑ i, |VL i s o| := fun s =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsumR : ∀ s : ℝ≥0, 0 ≤ ∑ i, |VR i s o| := fun s =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨?_, ?_, ?_, fun s hs => ?_, fun s hs i => ?_, fun s hs i => ?_⟩
  · exact lt_of_le_of_lt (by exact_mod_cast hrT) (goodPath_of_mem ho).2.2.2
  · exact_mod_cast hg.1
  · refine clear_congr_eqOn (fun s hs => ?_) r.coe_nonneg hg.2.1
    exact stp_of_le ho ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans hrT)
  · have := hb s hs
    have := hsumL s
    have := hsumR s
    linarith
  · have := hb s hs
    have := Finset.single_le_sum (f := fun i => |VL i s o|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have := abs_nonneg (X s o)
    have := hsumR s
    linarith
  · have := hb s hs
    have := Finset.single_le_sum (f := fun i => |VR i s o|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have := abs_nonneg (X s o)
    have := hsumL s
    linarith

/-- In an open window the test function of the window is safe. -/
theorem AtWin.safeAt (α β : ℝ) {q : Win z a} {o : Ω} {r : ℝ≥0} (h : AtWin X VL VR ζ q o r)
    (hpath : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ X 0 o = 0) :
    SafeAt X ζ (testOf (winK α β q)) (0 : TestOn upperHalfPlaneOpens) (winN q.1.2) o r := by
  obtain ⟨v, hv, hv0, hb, -, hC, hK1, -, hK3, hsub⟩ := h.drive_facts hpath
  refine safeAt_zero h.life ?_ fun y hy hne => ?_
  · rw [← hK1]
    exact disjoint_tsupport_hull (cutWindow_winK α β q) hsub
  · rw [← hK3]
    rw [← hK1] at hy
    exact abs_im_logDerivFwd_window (cutWindow_winK α β q) q.2.1 hv hv0 r.coe_nonneg h.level hb hC
      hy hne

/-- **The density has the optional sampling property up to the exit time of a window.** -/
theorem opt_dens_win (hF : CfFacts κ P 𝓕 X ζ U u₀)
    (hD : CfDrive P 𝓕 X VL VR ζ) (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T) (ha₀L : ∀ i, |vL₀ i| ≤ a)
    (ha₀R : ∀ i, |vR₀ i| ≤ a) (hz : 0 < z.im) (q : Win z a) :
    Opt P (usualAugmentation 𝓕 P) (dens κ α β z a u₀ X VL VR ζ U)
      (winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q) := by
  obtain ⟨B₀, hB₀⟩ := hE.ext₀.2.1
  set C := Real.exp (winConst α β u₀ q) with hC
  have hC0 : C ≠ 0 := (Real.exp_pos _).ne'
  have hw := cutWindow_winK α β q
  have hψ : ContDiff ℝ ∞ (testOf (winK α β q)) := contDiff_testOf hw.smooth
  have hψc : HasCompactSupport (testOf (winK α β q)) := hasCompactSupport_testOf hw.supp
  have hsafe : ∀ b : Ω → ℝ≥0,
      (∀ o, b o ≤ winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q o) →
      ∀ᵐ o ∂P, SafeAt X ζ (testOf (winK α β q)) (0 : TestOn upperHalfPlaneOpens)
        (winN q.1.2) o (b o) := by
    intro b hb
    filter_upwards [goodSet_ae hD hX, hF.path] with o ho hp
    exact (atWin_of_le hD hX q ho (hb o)).safeAt α β hp
  have hval : ∀ b : Ω → ℝ≥0,
      (∀ o, b o ≤ winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q o) →
      (fun o => dens κ α β z a u₀ X VL VR ζ U (b o) o) =ᵐ[P]
        fun o => densN κ X U (testOf (winK α β q)) b o / C := by
    intro b hb
    filter_upwards [goodSet_ae hD hX, hF.path,
      dens_eq_ae (α := α) (β := β) (z := z) (a := a) hF hE ha₀L ha₀R hz] with o ho hp hd
    have hat := atWin_of_le hD hX q ho (hb o)
    rw [hd q (b o) hat, densN_eq_exp hat hp (hF.harm o (b o)) (hE.bdd o (b o)) hF.harm₀ hB₀ hz,
      ← hC, mul_div_cancel_left₀ _ hC0]
  constructor
  · intro b hb hle
    refine Integrable.congr ?_ (hval b hle).symm
    exact (integrable_densN hF hE.bdd hψ hψc hb (hsafe b hle)).div_const C
  · intro b c hc hb hcb hle S hS
    have hle' : ∀ o, c o ≤ winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q o :=
      fun o => (hcb o).trans (hle o)
    rw [integral_congr_ae (ae_restrict_of_ae (hval b hle)),
      integral_congr_ae (ae_restrict_of_ae (hval c hle')), integral_div, integral_div,
      densN_identity hF hE.bdd hψ hψc hc hb hcb (hsafe c hle') (hsafe b hle) hS]

/-! ### Time zero -/

theorem mem_compl_fwdHull_zero {W : ℝ → ℝ} (hW : Continuous W) {v : ℂ} (hv : 0 < v.im) :
    v ∈ QuantumZipper.H \ fwdHull W 0 :=
  ⟨hv, fun h => absurd h.2 (by
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    exact (FwdHolo.mem_compl_fwdHull_iff le_rfl |>.2 ⟨hv, by
      obtain ⟨T, hT, y, hy⟩ := exists_isForwardSol_small hW hv
      exact ⟨T, hT, y, hy⟩⟩).elim fun _ hn h' => hn ⟨hv, by rw [h', ENNReal.ofReal_zero]⟩)⟩

/-- At time zero the logarithm of the density vanishes. -/
theorem drvL_zero {q : Win z a} {o : Ω} (h : AtWin X VL VR ζ q o 0)
    (hpath : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ X 0 o = 0)
    (hU : ∀ y ∈ H, U o 0 y = u₀ y) (hz : 0 < z.im) : drvL κ α β z u₀ X U q o 0 = 0 := by
  obtain ⟨v, hv, hv0, -, -, -, hK1, hK2, hK3, -⟩ := h.drive_facts hpath
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  rw [drvL]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have e : driveH κ α β (fun s : ℝ => X s.toNNReal o) ((0 : ℝ≥0) : ℝ) z (U o 0) u₀ y =
      driveH κ α β v ((0 : ℝ≥0) : ℝ) z (U o 0) u₀ y := by
    simp only [driveH, couplingMean, flowShift, quotLog, hK1, hK2, hK3]
  have h0 : ((0 : ℝ≥0) : ℝ) = 0 := rfl
  have hym := mem_compl_fwdHull_zero hv (v := y) hy
  have hzm := mem_compl_fwdHull_zero hv (v := z) hz
  have hfy := fwdMap_zero_of_mem hv hv0 hym le_rfl
  have hfz := fwdMap_zero_of_mem hv hv0 hzm le_rfl
  have hq : quotLog v 0 z y = 0 := by
    rw [quotLog_eq hv hv0 le_rfl hzm hym, intervalIntegral.integral_same, neg_zero]
  have hd : driveH κ α β v 0 z (U o 0) u₀ y = 0 := by
    simp only [driveH, InteractingSLE.couplingMean, logDerivFwd, flowShift, hq, hfy, hfz, hU y hy,
      intervalIntegral.integral_same, neg_zero, Complex.zero_im, Complex.zero_re, mul_zero,
      sub_zero]
    ring
  rw [e, h0, hd, zero_mul]

/-- The density starts at one. -/
theorem dens_zero_ae (hF : CfFacts κ P 𝓕 X ζ U u₀)
    (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B) (hz : 0 < z.im) :
    ∀ᵐ o ∂P, dens κ α β z a u₀ X VL VR ζ U 0 o = 1 := by
  filter_upwards [hF.path, hE.start] with o hp hs
  rw [dens]
  split
  next h => rw [drvL_zero h.choose_spec hp hs hz, Real.exp_zero]
  next => rfl

/-! ### Finitely many windows -/

/-- The maximum of the exit times of finitely many windows. -/
def winSup (G : Set Ω) (T : Ω → ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (s : Finset (Win z a)) (o : Ω) : ℝ≥0 :=
  s.sup fun q => winExit G T X VL VR q o

/-- **The density has the optional sampling property up to the maximum of finitely many exit
times.** -/
theorem opt_dens_sup (hF : CfFacts κ P 𝓕 X ζ U u₀)
    (hD : CfDrive P 𝓕 X VL VR ζ) (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T) (ha₀L : ∀ i, |vL₀ i| ≤ a)
    (ha₀R : ∀ i, |vR₀ i| ≤ a) (hz : 0 < z.im) (s : Finset (Win z a)) :
    IsST (usualAugmentation 𝓕 P) (winSup (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR s) ∧
      Opt P (usualAugmentation 𝓕 P) (dens κ α β z a u₀ X VL VR ζ U)
        (winSup (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR s) := by
  classical
  have := hF.prob
  induction s using Finset.induction with
  | empty =>
    have e : winSup (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR (∅ : Finset (Win z a)) =
        fun _ => 0 := funext fun o => by simp [winSup]
    rw [e]
    refine ⟨isStoppingTime_const _ 0, ⟨fun b _ hle => ?_, fun b c _ _ hcb hle S _ => ?_⟩⟩
    · have hb : b = fun _ => 0 := funext fun o => le_antisymm (hle o) zero_le
      subst hb
      exact (integrable_const (1 : ℝ)).congr
        ((dens_zero_ae hF hE hz).mono fun o h => h.symm)
    · have hb : b = c := funext fun o =>
        le_antisymm ((hle o).trans zero_le) (hcb o)
      rw [hb]
  | insert q s _ ih =>
    have e : winSup (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR (insert q s) = fun o =>
        max (winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q o)
          (winSup (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR s o) :=
      funext fun o => by simp [winSup, Finset.sup_insert]
    rw [e]
    have hq := isST_winExit hD hX q
    exact ⟨IsST.max hq ih.1,
      Opt.max (opt_dens_win hF hD hE hX ha₀L ha₀R hz q) ih.2 hq ih.1⟩

end IGBlueprint.PrintedIV.R4A
