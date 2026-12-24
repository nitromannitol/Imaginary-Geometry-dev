import IGBlueprint.S29Off
import IGBlueprint.S27Common
import IGBlueprint.Lib.PrintedP8dZeroGlue
import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N22_1SeamPlateau
import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N25_3_BothDirections
import IGBlueprint.Lib.N27_4SingleSlitSplit
import IGBlueprint.Lib.N27_6FinFbA
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N30_4FinEne
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N79_1FieldCode
import InteractingSLE.GFF.Markov

/-!
# IG IV, Theorem 1.7: the splitting at the stopped line from `0`

In a proper domain the line from `0` stopped at a stopping time of its own is a local set; the mean is a
function of the stopped line and has the outer boundary values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N26_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open N30_2MultiplierRiesz N30_2CountableCutoffs N30_4FinEne InteractingSLE.Sobolev

/-! ### What is read of a record -/

section Read
variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {H : Ω → X}

theorem version_read (hH : AEMeasurable H P) : Measurable[readSigma P H] (hH.mk H) := fun C hC => by
  refine MeasurableSpace.measurableSet_generateFrom ⟨hH.measurable_mk hC, H ⁻¹' C,
    MeasurableSpace.measurableSet_comap.2 ⟨C, hC, rfl⟩, ?_⟩
  filter_upwards [hH.ae_eq_mk] with x hx
  change hH.mk H x ∈ C ↔ H x ∈ C
  rw [hx]

theorem recorded_comp {Y : Type} [MeasurableSpace Y] (hH : AEMeasurable H P) {a : X → Y} (ha : Measurable a) :
    Recorded P (readSigma P H) (fun x => a (H x)) := by
  refine ⟨ha.comp_aemeasurable hH, fun B hB => ?_⟩
  refine ⟨hH.mk H ⁻¹' (a ⁻¹' B), version_read hH (ha hB), ?_⟩
  filter_upwards [hH.ae_eq_mk] with x hx
  change a (H x) ∈ B ↔ a (hH.mk H x) ∈ B
  rw [hx]

theorem read_comp_le {Y : Type} [MeasurableSpace Y] {Φ : X → Y} (hΦ : Measurable Φ) :
    readSigma P (fun x => Φ (H x)) ≤ readSigma P H := by
  refine MeasurableSpace.generateFrom_le fun A hA => ?_
  obtain ⟨hAm, B, hB, hAB⟩ := hA
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨hAm, _, MeasurableSpace.measurableSet_comap.2 ⟨Φ ⁻¹' C, hΦ hC, rfl⟩, hAB⟩

end Read

/-- A field with no mean off the set stays so for a smaller σ-algebra which reads the set. -/
theorem green_coarsen {Ω : Type} {G G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Window} {h : Ω → Fld U} {A : Ω → Window} (hle : G' ≤ G) (hG : G ≤ mΩ)
    (hA : ∃ A' : Ω → Window, Measurable[G'] A' ∧ A =ᵐ[P] A')
    (hGG : GreenGiven P G h (fun _ => 0) (fun x => points (A x))) :
    GreenGiven P G' h (fun _ => 0) (fun x => points (A x)) := by
  refine ⟨aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : Fld U) ∈ B
    · exact ⟨univ, @MeasurableSet.univ Ω G', ae_of_all _ fun _ => by simp [h0]⟩
    · exact ⟨∅, @MeasurableSet.empty Ω G', ae_of_all _ fun _ => by simp [h0]⟩
  obtain ⟨A', hA', hAA⟩ := hA
  set F : Ω → ℂ := fun x => cis (h x φ) with hF
  set f : Ω → ℂ := fun x => charGaussian ((0 : Fld U) φ) (greenCov (points (A x)) φ φ) with hf
  set f' : Ω → ℂ := fun x => charGaussian ((0 : Fld U) φ) (greenCov (points (A' x)) φ φ) with hf'
  have hgc : Measurable (fun W : Window => greenCov (points W) φ φ) :=
    Lib.N21_2Fin.measurable_greenCov_open (fun W : Window => W.isOpen)
      (fun K hK => Lib.N79_1Field.measurableSet_subset_window hK) φ φ
  have hff : f =ᵐ[P] f' := hAA.mono fun x hx => by simp only [hf, hf', hx]
  have h1 : condExp G P F =ᵐ[P] f := hGG.2.2 φ
  have hfm : Measurable[G'] f' := by
    have h2 : Measurable[G'] fun x => greenCov (points (A' x)) φ φ := hgc.comp hA'
    simp only [hf']
    unfold charGaussian
    exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp measurable_const).const_mul _).sub
      ((Complex.measurable_ofReal.comp h2).div_const _))
  have hfint : Integrable f' P := integrable_condExp.congr (h1.trans hff)
  have hsm : StronglyMeasurable[G'] f' := hfm.stronglyMeasurable
  have h3 : condExp G' P f' = f' := condExp_of_stronglyMeasurable (hle.trans hG) hsm hfint
  have h4 : condExp G' P F =ᵐ[P] condExp G' P f' :=
    (condExp_condExp_of_le hle hG).symm.trans (condExp_congr_ae (h1.trans hff))
  rw [h3] at h4
  exact h4.trans hff.symm

/-! ### The outer boundary values -/

/-- From the cutoffs with compact support to all cutoffs which are `1` near the set. -/
theorem outer_member {U A : Window} (hG : Greenian U) (hAU : A ≤ U) {m b : ℂ → ℝ} {c : ℝ}
    (hm : Harmonic (points U) m) (hmb : ∀ z, m z = b z + c) {M M' : Fld U} (hM : HarmonicDist M (points A))
    (hM' : ∀ φ : Test U, M' φ = M φ + (-c) * mass φ) {f : ℕ × ℕ → ℕ → zsSub (U : Set ℂ)}
    (hf : ∀ j n, ‖testVector (distGen U j - cmTestOn (f j n))‖ ≤ (1 / 2 : ℝ) ^ n)
    (hlim : ∀ i : CutoffIdx, ∀ j, Tendsto (fun n => (M - regular U m)
      (cutoffTest (fixedCutoff i).ψ (fixedCutoff i).smooth (distGen U j - cmTestOn (f j n)))) atTop (𝓝 0))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) (hpts : points A = points U \ K)
    (hne : (points A).Nonempty) {g : ℂ → ℝ} (hg : smooth g)
    (hcs : HasCompactSupport g ∨ HasCompactSupport (fun z => 1 - g z))
    (hV : ∃ V : Set ℂ, IsOpen V ∧ closure K ⊆ V ∧ EqOn g (fun _ => 1) V) :
    dirichletMember A (fun z => (1 - g z) * (hvalue M' z - b z)) := by
  obtain ⟨V, hVo, hKV, hgV⟩ := hV
  rw [hK.isClosed.closure_eq] at hKV
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open (hVo.inter U.isOpen) (subset_inter hKV hKU)
  obtain ⟨g₀, hg0, -, hg00⟩ := Lib.N22_1.exists_seam_plateau (K := K) (L := K) hK subset_rfl (U := U)
    (a := δ / 2) (b := δ) (half_pos hδ) (half_lt_self hδ)
    ((thickening_subset_cthickening δ K).trans (hδV.trans inter_subset_right))
  have hpl : plateau (points U \ points A) U g₀ 1 := by
    rw [hpts, diff_diff_cancel_left hKU]; exact hg0
  obtain ⟨C, hC, hCb⟩ := Lib.N30_4Fin.member_of_limits hG.1 hG.2 hAU hm hM hf hlim hpl
  have hmul (z : ℂ) : (1 - g₀ z) * (1 - g z) = 1 - g z := by
    by_cases hz : g₀ z = 0
    · rw [hz, sub_zero, one_mul]
    · have h1 : z ∈ cthickening δ K := by
        by_contra h2
        exact hz (hg00 h2)
      rw [show g z = 1 from hgV (hδV h1).1, sub_self, mul_zero]
  set ψ : ℂ → ℝ := fun z => 1 - g z with hψdef
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := hg
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := contDiff_const.sub hgs
  have hψc : HasCompactSupport (fderiv ℝ ψ) := by
    rcases hcs with h | h
    · have e : fderiv ℝ ψ = fun z => -fderiv ℝ g z := funext fun z => fderiv_const_sub 1
      rw [e]
      exact HasCompactSupport.comp_left (g := Neg.neg) (h.fderiv ℝ) neg_zero
    · exact h.fderiv ℝ
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z, |ψ z| ≤ B := by
    rcases hcs with h | h
    · obtain ⟨B, hB⟩ := hgs.continuous.bounded_above_of_compact_support h
      refine ⟨1 + B, fun z => ?_⟩
      have h1 := hB z
      rw [Real.norm_eq_abs] at h1
      calc |1 - g z| ≤ |(1 : ℝ)| + |g z| := abs_sub _ _
        _ ≤ 1 + B := by rw [abs_one]; linarith
    · obtain ⟨B, hB⟩ := hψ.continuous.bounded_above_of_compact_support h
      exact ⟨B, fun z => by rw [← Real.norm_eq_abs]; exact hB z⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hAadm : ZBAdmissible A := InteractingSLE.GFF.zbAdmissible_mono hAU hG.2
  obtain ⟨D, hD0, hD⟩ := Lib.N30_4FinEne.tv_cut (U := A) hne hAadm hψ hψc hB0 hB
  refine ⟨C * D ^ 2, mul_nonneg hC (sq_nonneg _), fun φ => ?_⟩
  have h1 := hCb (cutoffTest ψ hψ φ)
  have hgreen : greenCov (points A) (cutoffTest ψ hψ φ) (cutoffTest ψ hψ φ) ≤ D ^ 2 * greenCov (points A) φ φ := by
    rw [← Lib.N30_4FinEne.tv_sq hAadm, ← Lib.N30_4FinEne.tv_sq hAadm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hD φ) 2
  obtain ⟨k, hk, hkM⟩ := hM
  have hk' : Harmonic (points A) (fun z => k z - c) := hk.sub (InnerProductSpace.harmonicOnNhd_const c)
  have hk'M : Represents M' (points A) (fun z => k z - c) := fun χ hχ => by
    rw [hM', hkM χ hχ]
    have i1 : Integrable fun z => k z * χ z := N30_2EnergyLocalRep.integrable_mul_test (U := A)
      (fun z hz => (hk z hz).1.continuousAt.continuousWithinAt) ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ⟩
    have i2 : Integrable fun z => c * χ z :=
      (χ.contDiff.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).const_mul c
    have e : (fun z => (k z - c) * χ z) = fun z => k z * χ z - c * χ z := funext fun z => by ring
    rw [e, integral_sub i1 i2, integral_const_mul]
    unfold mass
    ring
  have hint : (∫ z, (1 - g z) * (hvalue M' z - b z) * φ z)
      = ∫ z, (1 - g₀ z) * (hvalue M z - m z) * cutoffTest ψ hψ φ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (1 - g z) * (hvalue M' z - b z) * φ z = (1 - g₀ z) * (hvalue M z - m z) * ((1 - g z) * φ z)
    by_cases hz : z ∈ points A
    · rw [N26_2.hvalue_eq A.isOpen hAU hk' hk'M hz, N26_2.hvalue_eq A.isOpen hAU hk hkM hz, hmb z]
      conv_lhs => rw [← hmul z]
      ring
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero, mul_zero]
  rw [hint]
  refine h1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hgreen hC

/-! ### The theorem -/

theorem zero_split (b : Background) (p : Seed) (θ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (hU : b.U ≠ ⊤) (h₀ : 0 ∈ points b.U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ)
    (τ : Ω → ℝ)
    (hτ : RecordStop P
      (fun x s => (Ray.front b.U 0 (γ x) s, Ray.logPath (around b.U 0) (γ x) s)) τ)
    (hlive : ∀ᵐ x ∂P, Ray.live (around b.U 0) (γ x) (τ x)) :
    let H := fun x => (Ray.front b.U 0 (γ x) (τ x), Ray.logPath (around b.U 0) (γ x) (τ x))
    let K := fun x => (H x).1.finiteTrace
    let A := fun x => win (points b.U \ K x)
    AEMeasurable H P ∧
    (∀ᵐ x ∂P, IsCompact (K x) ∧ IsConnected (K x) ∧ (K x).Nontrivial ∧ 0 ∈ K x ∧
      K x ⊆ points b.U ∧ b.allowed (A x) ∧ b.wall (A x) = K x) ∧
    Containment b P h A ∧
    ∃ M : Curve × ℂ → Fld b.U, Measurable M ∧
      SplitMean b P (readSigma P H) h A (fun x => M (H x)) ∧
      (∀ᵐ x ∂P, offOuter b.U b.m (K x) (M (H x))) ∧
      ∀ᵐ x ∂P, ∃ (n : ℕ) (N0 : Fld b.U), τ x < Ray.endTime b.U (γ x) n ∧
        (γ x n).grounded p (fun w => b.m (w + 0) + θ * p.σ) (τ x) N0 ∧ K x = (γ x n).trace (τ x) ∧
        M (H x) = shift N0 (-(θ * p.σ)) := by
  intro H K A
  have hV : around b.U 0 = b.U := Lib.N25_6Fin.around_zero _
  obtain ⟨hG, -, hm, hga⟩ | ⟨h1, -⟩ := hb.1
  swap
  · exact absurd h1 hU
  have hr' := hr.2.2
  dsimp only at hr'
  rw [ite_eq_right hU, hV] at hr'
  set c : ℝ := θ * p.σ with hc
  set h' : Ω → Fld b.U := fun x => moveField b.U 0 c (h x) with hh'def
  set m' : ℂ → ℝ := fun w => b.m (w + 0) + c with hm'def
  have hmm (z : ℂ) : m' z = b.m z + c := by simp only [hm'def, add_zero]
  have hm' : Harmonic (points b.U) m' := by
    rw [show m' = fun w => b.m w + c from funext hmm]
    exact hm.add (InnerProductSpace.harmonicOnNhd_const c)
  have hprop : properData b.U m' := ⟨hG, hb.2.1, h₀, hU, hm'⟩
  have hh' : AEMeasurable h' P := hr'.1.snd
  have hh'φ (x : Ω) (φ : Test b.U) : h' x φ = h x φ + c * mass φ := by
    have hVU : ∀ w ∈ points b.U, w + 0 ∈ points b.U := fun w hw => by rwa [add_zero]
    have e : Lib.N28_2Fin.bk 0 hVU φ = φ := by
      ext w
      show φ (w - 0) = φ w
      rw [sub_zero]
    have h1 := Lib.N28_2Fin.moveField_apply (c := c) hVU (h x) φ
    rw [e] at h1
    exact h1
  have hpast (x : Ω) (s : ℝ) :
      (Ray.front b.U 0 (γ x) s, Ray.logPath (around b.U 0) (γ x) s) = pastAt b.U (γ x) s := by
    unfold Ray.front pastAt
    rw [hV, translate_zero_id, Lib.N1_1.map_id]
  have d : LineData p b.U m' P γ h' τ := by
    refine ⟨hp, hk, hprop, hr', ?_, ?_⟩
    · have e : (fun x s => pastAt b.U (γ x) s)
          = fun x s => (Ray.front b.U 0 (γ x) s, Ray.logPath (around b.U 0) (γ x) s) :=
        funext fun x => funext fun s => (hpast x s).symm
      rw [e]; exact hτ
    · rw [hV] at hlive; exact hlive
  obtain ⟨hHae, hfacts, M, hMm, hHarm, hGreen, hAt⟩ := glue d hh'
  have hHr : H = recordOf b.U γ τ := funext fun x => hpast x (τ x)
  rw [← hHr] at hHae hfacts hHarm hGreen
  have hAt' : ∀ᵐ x ∂P, ∃ (n : ℕ) (N0 : Fld b.U), τ x < Ray.endTime b.U (γ x) n ∧
      (γ x n).grounded p m' (τ x) N0 ∧ K x = (γ x n).trace (τ x) ∧ shift (M (H x)) (-c) = shift N0 (-c) := by
    filter_upwards [hAt] with x h
    have e : recordOf b.U γ τ x = H x := (congrFun hHr x).symm
    rw [e] at h
    exact ⟨_, M (H x), h.1, h.2.1, h.2.2, rfl⟩
  have hApts (x : Ω) : points (A x) = points b.U \ pts (H x) := points_restOf _ _
  have hAle (x : Ω) : A x ≤ b.U := fun z hz => by
    have h1 : z ∈ points (A x) := hz
    rw [hApts] at h1
    exact h1.1
  -- the mean of the field itself
  set Mh : Curve × ℂ → Fld b.U := fun w => shift (M w) (-c) with hMhdef
  have hMhm : Measurable Mh := Lib.N25_1Fin.measurable_shift.comp (hMm.prodMk measurable_const)
  have happ (w : Curve × ℂ) (φ : Test b.U) : Mh w φ = M w φ + (-c) * mass φ :=
    Lib.N25_2Pin.shift_apply (M w) (-c) φ
  have hharm : ∀ᵐ x ∂P, HarmonicDist (Mh (H x)) (points (A x)) := by
    filter_upwards [hHarm] with x hx
    obtain ⟨g, hg, hrep⟩ := hx
    rw [← hApts] at hg hrep
    refine ⟨fun z => g z - c, hg.sub (InnerProductSpace.harmonicOnNhd_const c), fun φ hφ => ?_⟩
    rw [happ, hrep φ hφ]
    have i1 : Integrable fun z => g z * φ z := N30_2EnergyLocalRep.integrable_mul_test (U := A x)
      (fun z hz => (hg z hz).1.continuousAt.continuousWithinAt) ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have i2 : Integrable fun z => c * φ z :=
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
    have e : (fun z => (g z - c) * φ z) = fun z => g z * φ z - c * φ z := funext fun z => by ring
    rw [e, integral_sub i1 i2, integral_const_mul]
    unfold mass
    ring
  -- the field minus the mean
  set H' := hHae.mk H with hH'
  have hHH : H =ᵐ[P] H' := hHae.ae_eq_mk
  have hG' : Measurable[readSigma P H] H' := version_read hHae
  have hle : readSigma P H ≤ (inferInstance : MeasurableSpace Ω) := N42_1Fin.readSigma_le _
  have hGreen' : GreenGiven P (readSigma P H) h' (fun x => M (H' x)) (fun x => points (A x)) := by
    refine ⟨(hMm.comp_aemeasurable hHae).congr (hHH.mono fun x hx => congrArg M hx), fun B hB => ?_,
      fun φ => ?_⟩
    · exact ⟨(fun x => M (H' x)) ⁻¹' B, (hMm.comp hG') hB, ae_of_all _ fun _ => Iff.rfl⟩
    · refine (hGreen.2.2 φ).trans (hHH.mono fun x hx => ?_)
      show charGaussian (M (H x) φ) (greenCov (points b.U \ pts (H x)) φ φ)
        = charGaussian (M (H' x) φ) (greenCov (points (A x)) φ φ)
      rw [hApts, hx]
  have hres : GreenGiven P (readSigma P H) (fun x => h x - Mh (H x)) (fun _ => 0) (fun x => points (A x)) := by
    have h2 := Lib.N27_4.greenGiven_sub_self (readSigma P H) hle hh' (M := fun x => M (H' x))
      (hMm.comp hG') hGreen'
    have hae : (fun x => h' x - M (H' x)) =ᵐ[P] fun x => h x - Mh (H x) := hHH.mono fun x hx => by
      refine N25_2.fld_ext fun φ => ?_
      show h' x φ - M (H' x) φ = h x φ - Mh (H x) φ
      rw [happ, hh'φ, hx]
      ring
    refine ⟨h2.1, h2.2.1, fun φ => (condExp_congr_ae (hae.mono fun x hx => ?_)).symm.trans (h2.2.2 φ)⟩
    simp only [hx]
  have hpin (N : Ω → Fld b.U) : (b.gauge.pin ∘ N) = N := by
    funext x
    rw [Function.comp_apply, hga]
    rfl
  have hrest : Measurable (restOf b.U) := measurable_restOf _
  have hsplit : SplitMean b P (readSigma P H) h A (fun x => Mh (H x)) := by
    refine ⟨recorded_comp hHae hrest, hMhm.comp_aemeasurable hHae, ?_, hharm, hres⟩
    rw [hpin]
    exact recorded_comp hHae hMhm
  have hhae : AEMeasurable h P := hl.1
  have hAae : AEMeasurable A P := hrest.comp_aemeasurable hHae
  have hlocal : LocalExperiment b P h A := by
    refine ⟨⟨Ω, inferInstance, P⟩, h, fun x => Mh (H x), A, ⟨hhae.prodMk hAae, rfl⟩, ?_⟩
    show SplitMean b P (readSigma P (fun x => (A x, b.gauge.pin (Mh (H x))))) h A (fun x => Mh (H x))
    have hp' : (fun x => (A x, b.gauge.pin (Mh (H x)))) = fun x => (restOf b.U (H x), Mh (H x)) := by
      funext x
      rw [hga]
      rfl
    rw [hp']
    have hΦ : Measurable fun w => (restOf b.U w, Mh w) := hrest.prodMk hMhm
    have hΦae : AEMeasurable (fun x => (restOf b.U (H x), Mh (H x))) P := hΦ.comp_aemeasurable hHae
    refine ⟨recorded_comp hΦae measurable_fst, hMhm.comp_aemeasurable hHae, ?_, hharm, ?_⟩
    · rw [hpin]
      exact recorded_comp hΦae measurable_snd
    · refine green_coarsen (read_comp_le (H := H) hΦ) hle ?_ hres
      refine ⟨fun x => (hΦae.mk _ x).1, measurable_fst.comp (version_read hΦae), ?_⟩
      filter_upwards [hΦae.ae_eq_mk] with x hx
      exact congrArg Prod.fst hx
  have hfactsA : ∀ᵐ x ∂P, IsCompact (K x) ∧ IsConnected (K x) ∧ (K x).Nontrivial ∧ 0 ∈ K x ∧
      K x ⊆ points b.U ∧ b.allowed (A x) ∧ b.wall (A x) = K x := by
    filter_upwards [hfacts] with x hx
    refine ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, ⟨hAle x, fun h1 => absurd h1 hU⟩, ?_⟩
    show points b.U \ points (A x) = pts (H x)
    rw [hApts, diff_diff_cancel_left hx.2.2.2.2]
  refine ⟨hHae, hfactsA, ?_, Mh, hMhm, hsplit, ?_, hAt'⟩
  · exact (Lib.N25_3.BothDirections b h hb.1 hl A hAae (hfactsA.mono fun x hx => hx.2.2.2.2.2.1)).1 hlocal
  -- the outer boundary values
  choose f hf using fun j => exists_approx (U := b.U) hG.1 hG.2 (distGen b.U j)
  have hmi : LocallyIntegrableOn m' (points b.U) :=
    (N25_2.continuousOn_of_harmonic hm').locallyIntegrableOn b.U.isOpen.measurableSet
  have hlaw : HasLawOn P h' (gffLaw b.U m') := by
    refine ⟨hh', ?_⟩
    rw [← Lib.N27_6Fin.max_snd hp hprop, ← hr'.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hr'.1]
    rfl
  have hGreenH : GreenGiven P (readSigma P H) h' (fun x => M (H x)) (fun x => points (A x)) := by
    have e : (fun x => points (A x)) = fun x => points b.U \ pts (H x) := funext hApts
    rw [e]; exact hGreen
  have hlim : ∀ᵐ x ∂P, ∀ i : CutoffIdx, ∀ j, Tendsto (fun n => (M (H x) - regular b.U m')
      (cutoffTest (fixedCutoff i).ψ (fixedCutoff i).smooth (distGen b.U j - cmTestOn (f j n)))) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    obtain ⟨D, hD0, hD⟩ := Lib.N30_4FinEne.tv_cut (U := b.U) hG.1 hG.2 (fixedCutoff i).smooth
      (fixedCutoff i).gradCompact zero_le_one
      fun z => by rw [abs_of_nonneg ((fixedCutoff i).bounds z).1]; exact ((fixedCutoff i).bounds z).2
    have h1 := Lib.N30_4FinEne.ae_tendsto_mean (P := P) (E := univ) (G := readSigma P H) hG.2 hmi hlaw hle
      (C := A) hAle (M := fun x => M (H x)) (by rw [Measure.restrict_univ]; exact hGreenH) (D := D)
      (φ := fun n => cutoffTest (fixedCutoff i).ψ (fixedCutoff i).smooth (distGen b.U j - cmTestOn (f j n)))
      fun n => (hD _).trans (mul_le_mul_of_nonneg_left (hf j n) hD0)
    rwa [Measure.restrict_univ] at h1
  filter_upwards [hlim, hHarm, hfactsA, hharm] with x h1 h2 h3 h4
  obtain ⟨hKc, -, -, -, hKU, -, -⟩ := h3
  have hpts : points (A x) = points b.U \ K x := hApts x
  refine ⟨hpts ▸ h4, fun _ g hg hcs hVg => ?_⟩
  have hne : (points (A x)).Nonempty := by
    rw [hpts, nonempty_iff_ne_empty]
    intro h5
    have h6 : points b.U = K x := Subset.antisymm (diff_eq_empty.1 h5) hKU
    have h7 : IsClopen (points b.U) := ⟨h6 ▸ hKc.isClosed, b.U.isOpen⟩
    rcases isClopen_iff.1 h7 with h8 | h8
    · rw [h8] at h₀; exact h₀
    · exact hU (TopologicalSpace.Opens.ext h8)
  have h2' : HarmonicDist (M (H x)) (points (A x)) := by rw [hApts]; exact h2
  exact outer_member hG (hAle x) hm' hmm h2' (happ (H x)) hf h1 hKc hKU hpts hne hg hcs hVg

end IGBlueprint.PrintedIV.P8d
