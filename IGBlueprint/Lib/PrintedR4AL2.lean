import IGBlueprint.Lib.PrintedR4ASquare
import IGBlueprint.Lib.PrintedR4AMart

/-!
# The second moment of the density

The square of the density of the line with strength `(α, β)` is at most the density with strength
`(2α, 2β)` times a power of the loss of height of the target point. Hence the density has a second
moment at every stopping time below the pasted time at which the target keeps a positive height,
with a bound which depends only on that height.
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
  {T : Ω → ℝ≥0} {K : ℂ → ℝ} {l : List (ℚ × ℚ)} {m : ℕ} {t : ℝ} {v : ℝ → ℝ}

theorem lineK_two_mul (α β : ℝ) (p : ℕ → ℂ) (n : ℕ) (w : ℂ) :
    lineK (2 * α) (2 * β) p n w = 2 * lineK α β p n w := by
  unfold lineK; ring

theorem flowShift_two_mul (α β : ℝ) (W : ℝ → ℝ) (t : ℝ) (z w : ℂ) :
    flowShift (2 * α) (2 * β) W t z w = 2 * flowShift α β W t z w := by
  unfold flowShift; ring

/-- Twice a cutoff is a cutoff for the line with twice the strength. -/
theorem CutWindow.two_mul {p : ℕ → ℂ} {n : ℕ} {C : Set ℂ} (w : CutWindow α β z p n K C) :
    CutWindow (2 * α) (2 * β) z p n (fun y => 2 * K y) C where
  start := w.start
  pos := w.pos
  compact := w.compact
  up := w.up
  disj := w.disj
  smooth := contDiff_const.mul w.smooth
  supp := w.supp.mul_left
  odd y := by rw [w.odd y]; ring
  eq y hy := (w.eq y hy).mono fun u hu hu0 => by rw [hu hu0, lineK_two_mul]

theorem testOf_two_mul (hK : ContDiff ℝ ∞ K) (w : ℂ) :
    testOf (fun y => 2 * K y) w = 2 * testOf K w := by
  have h := InnerProductSpace.laplacian_smul (2 : ℝ) (contDiff_infty.1 hK 2).contDiffAt (x := w)
  have e : (fun y => 2 * K y) = (2 : ℝ) • K := rfl
  rw [e, testOf, testOf, h, smul_eq_mul]
  ring

/-- Where the test function of a window does not vanish the flow stays away from the driver. -/
theorem window_flow_low (hok : WinOK z l m)
    (hK : CutWindow α β z (polyV z l) l.length K (winC z l m)) (hv : Continuous v) (hv0 : v 0 = 0)
    (ht : 0 ≤ t) (htm : t ≤ m) (hb : ∀ s ∈ Icc (0 : ℝ) t, |v s| ≤ m)
    (hC : Clear v (winS z l m) (winc m) t) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ y ∈ QuantumZipper.H, testOf K y ≠ 0 → ∀ s ∈ Icc 0 t,
      μ ≤ ‖fwdMap v s y‖ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hok.one
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hok.one
  have hsub : fwdHull v t ⊆ winC z l m :=
    hull_subset_winC hv hv0 ht htm hok.one hb winc_pos hC
  refine ⟨min (winc m / m) 1, lt_min (div_pos winc_pos hm0) one_pos, fun y hy hne s hs => ?_⟩
  have hy0 : (0 : ℝ) < y.im := hy
  have hyC : y ∉ winC z l m := fun h => hne (hK.testOf_eventuallyEq_zero h).self_of_nhds
  by_cases hfar : ‖y‖ ≤ winR m
  · have hyS : y ∈ winS z l m := by
      refine ⟨hy, hfar, le_of_lt (not_le.1 fun h => hyC ⟨le_of_lt hy0, hfar, h⟩)⟩
    have h1 := (hC.anti hv winS_subset hs.1 hs.2 y hyS).2
    have h2 : winc m / m ≤ winc m * y.im := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (winS_im hok hyS) winc_pos.le
    exact (min_le_left _ _).trans ((h2.trans h1).trans (im_le_norm _))
  · have hfar' : 100 * (m : ℝ) + 100 < ‖y‖ := by
      rw [winR] at hfar; exact not_le.1 hfar
    have hyU : y ∈ QuantumZipper.H \ fwdHull v t := ⟨hy, fun h => hyC (hsub h)⟩
    have h := norm_fwdMap_ge_far hv ht hyU hb (by linarith) s hs
    refine (min_le_right _ _).trans (le_trans ?_ h)
    have := hs.2
    linarith

/-- **The shift of the singular mean against the test function of a window** is at least minus
the loss of height of the target. -/
theorem window_shift_ge (hok : WinOK z l m)
    (hK : CutWindow α β z (polyV z l) l.length K (winC z l m)) (hv : Continuous v) (hv0 : v 0 = 0)
    (ht : 0 ≤ t) (htm : t ≤ m) (hb : ∀ s ∈ Icc (0 : ℝ) t, |v s| ≤ m)
    (hC : Clear v (winS z l m) (winc m) t) :
    IntegrableOn (fun y => testOf K y * flowShift α β v t z y) QuantumZipper.H ∧
      -(2 * (α ^ 2 + β ^ 2) * (Real.log z.im - Real.log (fwdMap v t z).im))
        ≤ ∫ y in QuantumZipper.H, testOf K y * flowShift α β v t z y := by
  have hsub : fwdHull v t ⊆ winC z l m :=
    hull_subset_winC hv hv0 ht htm hok.one hb winc_pos hC
  have hull : ∀ u ∈ QuantumZipper.H, u ∉ QuantumZipper.H \ fwdHull v t → u ∈ winC z l m :=
    fun u hu h => hsub (by_contra fun h' => h ⟨hu, h'⟩)
  have hull0 : ∀ u ∈ QuantumZipper.H, u ∉ QuantumZipper.H \ fwdHull v 0 → u ∈ winC z l m :=
    fun u hu h => hull u hu fun h' => h (mem_compl_fwdHull_mono ht h')
  have hHm : MeasurableSet QuantumZipper.H :=
    (isOpen_lt continuous_const continuous_im).measurableSet
  obtain ⟨hz, hloss⟩ := flowPair_window_loss hK hv hv0 ht hull
    (window_flow_low hok hK hv hv0 ht htm hb hC)
  set ψ := testOf K with hψ
  have hpot : ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ y ∈ QuantumZipper.H \ fwdHull v t,
      flowPot v s ψ y = K y + flowShift α β v s z y := by
    intro s hs0 hst y hy
    have hull' : ∀ u ∈ QuantumZipper.H, u ∉ QuantumZipper.H \ fwdHull v s → u ∈ winC z l m :=
      fun u hu h => hull u hu fun h' => h (mem_compl_fwdHull_mono hst h')
    have h := flowPot_testOf α β hv hv0 hs0 hK.pos hK.disj hull' hK.smooth hK.supp hK.odd hK.eq
      (mem_compl_fwdHull_mono hst hy)
    rwa [hK.start] at h
  obtain ⟨M, R, hft⟩ := exists_flowTest_testOf α β hK.pos hK.disj hull hK.smooth hK.supp hK.eq
  obtain ⟨M', R', hf0⟩ := exists_flowTest_testOf α β hK.pos hK.disj hull0 hK.smooth hK.supp hK.eq
  have i1 := integrableOn_pair hft hft hv ht
  have i0 := integrableOn_pair hf0 hf0 hv le_rfl
  have e : ∀ y ∈ QuantumZipper.H, ψ y * flowPot v t ψ y - ψ y * flowPot v 0 ψ y
      = ψ y * flowShift α β v t z y := by
    intro y hy
    by_cases h0 : ψ y = 0
    · simp [h0]
    have hyU : y ∈ QuantumZipper.H \ fwdHull v t :=
      ⟨hy, fun h => h0 (hK.testOf_eventuallyEq_zero (hsub h)).self_of_nhds⟩
    have hS0 : flowShift α β v 0 z y = 0 := by
      rw [flowShift_eq_integral α β hv hv0 le_rfl (mem_compl_fwdHull_mono ht hz)
        (mem_compl_fwdHull_mono ht hyU), intervalIntegral.integral_same]
    rw [hpot t ht le_rfl y hyU, hpot 0 le_rfl ht y hyU, hS0]
    ring
  refine ⟨(i1.sub i0).congr_fun e hHm, ?_⟩
  have h2 : flowPair v t ψ ψ - flowPair v 0 ψ ψ
      = ∫ y in QuantumZipper.H, ψ y * flowShift α β v t z y := by
    rw [flowPair, flowPair, ← integral_sub i1 i0]
    exact setIntegral_congr_fun hHm e
  linarith

/-- The logarithm of the density, twice, against the logarithm for twice the strength. -/
theorem two_drvL_le {q : Win z a} {o : Ω} {r : ℝ≥0} (h : AtWin X VL VR ζ q o r)
    (hpath : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ X 0 o = 0)
    (ha₀L : ∀ i, |vL₀ i| ≤ a) (ha₀R : ∀ i, |vR₀ i| ≤ a)
    (hext₀ : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR vL₀ vR₀)
      (forceJumpSet vL₀ vR₀) u₀)
    (hext : IsBoundedHarmonicExtension
      (forceBoundaryData κ ρL ρR (fun i => VL i r o - X r o) (fun i => VR i r o - X r o))
      (forceJumpSet (fun i => VL i r o - X r o) (fun i => VR i r o - X r o)) (U o r))
    (hz : 0 < z.im) :
    2 * drvL κ α β z u₀ X U q o r ≤ drvL κ (2 * α) (2 * β) z u₀ X U q o r +
      2 * (α ^ 2 + β ^ 2) *
        (Real.log z.im - Real.log (fwdMap (fun s : ℝ => X s.toNNReal o) r z).im) := by
  obtain ⟨v, hv, hv0, hb, heq, hC, hK1, hK2, hK3, hsub⟩ := h.drive_facts hpath
  have ht : (0 : ℝ) ≤ r := r.coe_nonneg
  have ham : (a : ℝ) ≤ q.1.2 := q.2.2
  have hvr : v r = X r o :=
    (heq (right_mem_Icc.2 ht)).trans (congrArg (fun t => X t o) Real.toNNReal_coe)
  have hfar : FarData κ ρL ρR v r q.1.2 (fun i => VL i r o) vL₀ (fun i => VR i r o) vR₀ (U o r)
      u₀ :=
    { drive := hb
      left₀ := fun i => (ha₀L i).trans ham
      right₀ := fun i => (ha₀R i).trans ham
      left := fun i => h.left r le_rfl i
      right := fun i => h.right r le_rfl i
      ext₀ := hext₀
      ext := by rw [hvr]; exact hext }
  have hw := cutWindow_winK α β q
  have hw' := cutWindow_winK (2 * α) (2 * β) q
  have hzU : z ∈ QuantumZipper.H \ fwdHull v r := hw.mem_compl_hull hsub
  have r1 : ∀ x : ℝ, |x| ≤ q.1.2 → (x : ℂ) ∈ winC z q.1.1 q.1.2 := fun x hx =>
    ofReal_mem_winC q.2.1 hx
  have e : ∀ α' β' : ℝ, driveH κ α' β' (fun s : ℝ => X s.toNNReal o) r z (U o r) u₀ =
      driveH κ α' β' v r z (U o r) u₀ := by
    intro α' β'
    funext y
    simp only [driveH, couplingMean, flowShift, quotLog, hK1, hK2, hK3]
  have hS := window_shift_ge q.2.1 hw hv hv0 ht h.level hb hC
  rw [hK2] at hS
  have hI1 := (integral_driveH_window_eq hv hv0 ht hfar hzU hw hw hsub hsub r1 r1
    (κ := κ)).1
  have h2 := (integral_driveH_window_eq hv hv0 ht hfar hzU hw' (CutWindow.two_mul hw) hsub hsub r1 r1
    (κ := κ)).2.2
  set ψ := testOf (winK α β q) with hψ
  have e2 : ∀ y, driveH κ (2 * α) (2 * β) v r z (U o r) u₀ y *
        testOf (fun u => 2 * winK α β q u) y
      = 2 * (driveH κ α β v r z (U o r) u₀ y * ψ y) + ψ y * flowShift α β v r z y := by
    intro y
    rw [testOf_two_mul hw.smooth]
    simp only [driveH, flowShift_two_mul, ← hψ]
    ring
  have h3 : drvL κ (2 * α) (2 * β) z u₀ X U q o r = 2 * drvL κ α β z u₀ X U q o r +
      ∫ y in QuantumZipper.H, ψ y * flowShift α β v r z y := by
    unfold drvL
    rw [e, e, h2, integral_congr_ae (Eventually.of_forall e2),
      integral_add (hI1.const_mul 2) hS.1, integral_const_mul]
    rfl
  have := hS.2
  linarith

/-- **The square of the density** is at most the density for twice the strength times a power of
the loss of height. -/
theorem dens_sq_ae (hF : CfFacts κ P 𝓕 X ζ U u₀)
    (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B)
    (ha₀L : ∀ i, |vL₀ i| ≤ a) (ha₀R : ∀ i, |vR₀ i| ≤ a) (hz : 0 < z.im) :
    ∀ᵐ o ∂P, ∀ (q : Win z a) (r : ℝ≥0), AtWin X VL VR ζ q o r →
      dens κ α β z a u₀ X VL VR ζ U r o ^ 2 ≤ dens κ (2 * α) (2 * β) z a u₀ X VL VR ζ U r o *
        Real.exp (2 * (α ^ 2 + β ^ 2) *
          (Real.log z.im - Real.log (fwdMap (fun s : ℝ => X s.toNNReal o) r z).im)) := by
  filter_upwards [hF.path, hE.ext, dens_eq_ae (α := α) (β := β) (z := z) hF hE ha₀L ha₀R hz,
    dens_eq_ae (α := 2 * α) (β := 2 * β) (z := z) hF hE ha₀L ha₀R hz] with o hpath hext e1 e2 q r hq
  rw [e1 q r hq, e2 q r hq, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_ofNat]
  exact two_drvL_le hq hpath ha₀L ha₀R hE.ext₀ (hext r hq.life) hz

/-- The second moment of the density at a stopping time, from optional sampling up to a later
time and a window at the stopping time. -/
theorem integral_dens_sq_le_of (hF : CfFacts κ P 𝓕 X ζ U u₀)
    (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B) (ha₀L : ∀ i, |vL₀ i| ≤ a)
    (ha₀R : ∀ i, |vR₀ i| ≤ a) (hz : 0 < z.im) {σ b : Ω → ℝ≥0}
    (h1 : Opt P (usualAugmentation 𝓕 P) (dens κ α β z a u₀ X VL VR ζ U) σ)
    (h2 : Opt P (usualAugmentation 𝓕 P) (dens κ (2 * α) (2 * β) z a u₀ X VL VR ζ U) σ)
    (hb : IsST (usualAugmentation 𝓕 P) b) (hbs : ∀ o, b o ≤ σ o)
    (hat : ∀ᵐ o ∂P, ∃ q : Win z a, AtWin X VL VR ζ q o (b o))
    {δ : ℝ} (hδ : 0 < δ) {S : Set Ω} (hS : MeasurableSet S)
    (hSδ : ∀ᵐ o ∂P, o ∈ S → δ ≤ (fwdMap (fun s : ℝ => X s.toNNReal o) (b o) z).im) :
    IntegrableOn (fun o => dens κ α β z a u₀ X VL VR ζ U (b o) o ^ 2) S P ∧
      ∫ o in S, dens κ α β z a u₀ X VL VR ζ U (b o) o ^ 2 ∂P
        ≤ Real.exp (2 * (α ^ 2 + β ^ 2) * (Real.log z.im - Real.log δ)) := by
  have := hF.prob
  set D := dens κ α β z a u₀ X VL VR ζ U with hD1
  set D2 := dens κ (2 * α) (2 * β) z a u₀ X VL VR ζ U with hD2
  set C := Real.exp (2 * (α ^ 2 + β ^ 2) * (Real.log z.im - Real.log δ)) with hC
  change Opt P (usualAugmentation 𝓕 P) D σ at h1
  change Opt P (usualAugmentation 𝓕 P) D2 σ at h2
  have hi2 := h2.int b hb hbs
  have hE2 : ∫ o, D2 (b o) o ∂P = 1 := by
    have h := h2.eq b (fun _ => 0) (isStoppingTime_const _ 0) hb (fun _ => zero_le) hbs univ
      MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    rw [h, integral_congr_ae (dens_zero_ae (α := 2 * α) (β := 2 * β) (z := z) hF hE hz)]
    simp
  have hle : ∀ᵐ o ∂P, o ∈ S → D (b o) o ^ 2 ≤ C * D2 (b o) o := by
    filter_upwards [hat, hSδ,
      dens_sq_ae (α := α) (β := β) (z := z) hF hE ha₀L ha₀R hz] with o ho hδo hsq hoS
    obtain ⟨q, hq⟩ := ho
    refine (hsq q (b o) hq).trans ?_
    rw [mul_comm C]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (dens_nonneg _ _)
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hδ (hδo hoS)) _) ?_
    positivity
  have hle' : ∀ᵐ o ∂P.restrict S, D (b o) o ^ 2 ≤ C * D2 (b o) o := (ae_restrict_iff' hS).2 hle
  have hiC : Integrable (fun o => C * D2 (b o) o) P := hi2.const_mul C
  have hi : IntegrableOn (fun o => D (b o) o ^ 2) S P := by
    refine hiC.restrict.mono' ?_ (hle'.mono fun o h => ?_)
    · exact ((h1.int b hb hbs).aestronglyMeasurable.restrict).pow 2
    · rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hi, (integral_mono_ae hi hiC.restrict hle').trans ?_⟩
  refine (setIntegral_le_integral hiC (Eventually.of_forall fun o =>
    mul_nonneg (Real.exp_pos _).le (dens_nonneg _ _))).trans ?_
  rw [integral_const_mul, hE2, mul_one]

/-- **The second moment of the density** at a stopping time below the pasted time, on the event
that the target keeps a height `δ`. -/
theorem integral_dens_sq_le (hF : CfFacts κ P 𝓕 X ζ U u₀)
    (hD : CfDrive P 𝓕 X VL VR ζ) (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T) (ha₀L : ∀ i, |vL₀ i| ≤ a)
    (ha₀R : ∀ i, |vR₀ i| ≤ a) (hz : 0 < z.im) {s : Finset (Win z a)} (hs : s.Nonempty)
    {b : Ω → ℝ≥0} (hb : IsST (usualAugmentation 𝓕 P) b)
    (hbs : ∀ o, b o ≤ winSup (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR s o)
    {δ : ℝ} (hδ : 0 < δ) {S : Set Ω} (hS : MeasurableSet S)
    (hSδ : ∀ᵐ o ∂P, o ∈ S → δ ≤ (fwdMap (fun s : ℝ => X s.toNNReal o) (b o) z).im) :
    IntegrableOn (fun o => dens κ α β z a u₀ X VL VR ζ U (b o) o ^ 2) S P ∧
      ∫ o in S, dens κ α β z a u₀ X VL VR ζ U (b o) o ^ 2 ∂P
        ≤ Real.exp (2 * (α ^ 2 + β ^ 2) * (Real.log z.im - Real.log δ)) := by
  refine integral_dens_sq_le_of hF hE ha₀L ha₀R hz
    (opt_dens_sup (α := α) (β := β) (z := z) hF hD hE hX ha₀L ha₀R hz s).2
    (opt_dens_sup (α := 2 * α) (β := 2 * β) (z := z) hF hD hE hX ha₀L ha₀R hz s).2 hb hbs ?_ hδ
    hS hSδ
  filter_upwards [goodSet_ae hD hX] with o ho
  obtain ⟨q, -, eq⟩ := Finset.exists_mem_eq_sup s hs fun q =>
    winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q o
  exact ⟨q, atWin_of_le hD hX q ho ((hbs o).trans_eq eq)⟩

end IGBlueprint.PrintedIV.R4A
