import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N25_5BankWeak
import IGBlueprint.Lib.N25_5BankMoments
import IGBlueprint.Lib.N25_5BankKernelBound
import IGBlueprint.Lib.N25_5BankRead
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N22_1AmbientCollarEquiv
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N22_1MarkovCore

/-! The collar test of node 27.3: two residual readings in a set of full reference measure differ by
a harmonic function which is odd across the real segment. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical N25Bank

namespace IGBlueprint.Lib.N27_3

/-- Increasing sets of full `ν`-measure on which `μ` has a bounded density. -/
theorem density_cuts {Y : Type} [MeasurableSpace Y] (μ ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ S : ℕ → Set Y, (∀ n, MeasurableSet (S n)) ∧ Monotone S ∧
      (∀ᵐ y ∂ν, ∃ n, y ∈ S n) ∧ ∀ n, μ.restrict (S n) ≤ (n : ℝ≥0∞) • ν := by
  obtain ⟨N, hN, h1, h2⟩ := Measure.mutuallySingular_singularPart μ ν
  have hSm : ∀ n : ℕ, MeasurableSet (N ∩ {y | μ.rnDeriv ν y ≤ n}) := fun n =>
    hN.inter (measurableSet_le (Measure.measurable_rnDeriv μ ν) measurable_const)
  refine ⟨fun n => N ∩ {y | μ.rnDeriv ν y ≤ n}, hSm, fun n m h y hy => ?_, ?_, fun n => ?_⟩
  · exact ⟨hy.1, le_trans (show μ.rnDeriv ν y ≤ (n : ℝ≥0∞) from hy.2) (by exact_mod_cast h)⟩
  · have hmem : ∀ᵐ y ∂ν, y ∈ N := mem_ae_iff.2 h2
    filter_upwards [hmem, Measure.rnDeriv_lt_top μ ν] with y hy hlt
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
    exact ⟨n, hy, hn.le⟩
  · refine Measure.le_iff.2 fun T hT => ?_
    set Q : Set Y := T ∩ (N ∩ {y | μ.rnDeriv ν y ≤ n}) with hQ
    have hQm : MeasurableSet Q := hT.inter (hSm n)
    rw [Measure.restrict_apply hT, Measure.smul_apply, smul_eq_mul, ← hQ]
    calc μ Q = (μ.singularPart ν + ν.withDensity (μ.rnDeriv ν)) Q := by
          rw [Measure.singularPart_add_rnDeriv]
      _ = ν.withDensity (μ.rnDeriv ν) Q := by
          rw [Measure.add_apply, measure_mono_null (fun y (hy : y ∈ Q) => hy.2.1) h1, zero_add]
      _ = ∫⁻ y in Q, μ.rnDeriv ν y ∂ν := withDensity_apply _ hQm
      _ ≤ ∫⁻ _ in Q, (n : ℝ≥0∞) ∂ν := setLIntegral_mono measurable_const fun y hy => hy.2.2
      _ = (n : ℝ≥0∞) * ν Q := setLIntegral_const _ _
      _ ≤ (n : ℝ≥0∞) * ν T := mul_le_mul' le_rfl (measure_mono inter_subset_left)

/-- A moment bound passes to a reading masked by a set of bounded density. -/
theorem masked_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r C : ℝ}
    {ν : Measure (Fld (hCap r))} (hm : N25_5BankMoments.CollarMoment ν id C)
    {A : Ω → Fld (hCap r)} (ha : Measurable A) {S : Set (Fld (hCap r))}
    (hs : MeasurableSet S) {n : ℕ} (hle : (P.map A).restrict S ≤ (n : ℝ≥0∞) • ν)
    (B : Set Ω) (hb : B ⊆ A ⁻¹' S) :
    N25_5BankMoments.CollarMoment P (B.indicator A) ((n : ℝ) * C) := by
  intro a b e s hab he hsr hRect O hO hOV hOR ψ hψ
  have h0 := hm hab he hsr hRect hO hOV hOR ψ hψ
  set F : Fld (hCap r) → ℝ≥0∞ := fun T => ENNReal.ofReal ((T ψ) ^ 2) with hF
  have hFm : Measurable F := ((LQGMetric.measurable_distOn_apply ψ).pow_const 2).ennreal_ofReal
  have hF0 : F 0 = 0 := by simp [hF]
  have hpt : ∀ ω, F (B.indicator A ω) ≤ S.indicator F (A ω) := by
    intro ω
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω, indicator_of_mem (show A ω ∈ S from hb hω)]
    · rw [indicator_of_notMem hω, hF0]; exact zero_le
  calc ∫⁻ ω, F (B.indicator A ω) ∂P ≤ ∫⁻ ω, S.indicator F (A ω) ∂P := lintegral_mono hpt
    _ = ∫⁻ T, S.indicator F T ∂P.map A := (lintegral_map (hFm.indicator hs) ha).symm
    _ = ∫⁻ T, F T ∂(P.map A).restrict S := lintegral_indicator hs _
    _ ≤ ∫⁻ T, F T ∂((n : ℝ≥0∞) • ν) := lintegral_mono' hle le_rfl
    _ = (n : ℝ≥0∞) * ∫⁻ T, F T ∂ν := by rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (C * e ^ 2 * ∫ z, (ψ z) ^ 2) := mul_le_mul' le_rfl h0
    _ = ENNReal.ofReal ((n : ℝ) * C * e ^ 2 * ∫ z, (ψ z) ^ 2) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      ring

/-- Two readings lie almost surely in one set of full reference measure whose members differ only
by odd harmonic functions. -/
theorem odd_from_readings {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r C : ℝ} (hr : 0 < r) (hc : 0 ≤ C)
    {ν : Measure (Fld (hCap r))} [IsFiniteMeasure ν]
    (hm : N25_5BankMoments.CollarMoment ν id C)
    {A B : Ω → Fld (hCap r)} (ha : Measurable A) (hb : Measurable B)
    (g : Ω → ℂ → ℝ) :
    ∃ S : Set (Fld (hCap r)), MeasurableSet S ∧ (∀ᵐ y ∂ν, y ∈ S) ∧
      ∀ᵐ ω ∂P, A ω ∈ S → B ω ∈ S → Harmonic (halfDisk r) (g ω) →
        (∀ ψ : Test (hCap r), (A ω - B ω) ψ = ∫ z, g ω z * ψ z) →
        oddAcross r (g ω) := by
  obtain ⟨S, hS, hmono, hfull, hle⟩ := density_cuts (P.map A + P.map B) ν
  refine ⟨⋃ n, S n, MeasurableSet.iUnion hS, ?_, ?_⟩
  · filter_upwards [hfull] with y hy
    exact mem_iUnion.2 hy
  set E : ℕ → Set Ω := fun n => A ⁻¹' S n ∩ B ⁻¹' S n with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n => (ha (hS n)).inter (hb (hS n))
  have hodd : ∀ n, ∀ᵐ ω ∂P, Harmonic (halfDisk r) (g ω) →
      (∀ ψ : Test (hCap r), ((E n).indicator A ω - (E n).indicator B ω) ψ
        = ∫ z, g ω z * ψ z) → oddAcross r (g ω) := by
    intro n
    have hA : (P.map A).restrict (S n) ≤ (n : ℝ≥0∞) • ν :=
      le_trans (Measure.restrict_mono subset_rfl (Measure.le_add_right le_rfl)) (hle n)
    have hB : (P.map B).restrict (S n) ≤ (n : ℝ≥0∞) • ν :=
      le_trans (Measure.restrict_mono subset_rfl (Measure.le_add_left le_rfl)) (hle n)
    have mA : N25_5BankMoments.CollarMoment P ((E n).indicator A) ((n : ℝ) * C) :=
      masked_moment (hm := @hm) ha (hS n) hA (E n) inter_subset_left
    have mB : N25_5BankMoments.CollarMoment P ((E n).indicator B) ((n : ℝ) * C) :=
      masked_moment (hm := @hm) hb (hS n) hB (E n) inter_subset_right
    have hAm : AEMeasurable ((E n).indicator A) P := (ha.indicator (hEm n)).aemeasurable
    have hBm : AEMeasurable ((E n).indicator B) P := (hb.indicator (hEm n)).aemeasurable
    have hnC : 0 ≤ (n : ℝ) * C := mul_nonneg (Nat.cast_nonneg n) hc
    exact N25_5BankWeak.ae_oddAcross_of_collarMoment hr (mul_nonneg (by norm_num) hnC)
      (N25_5BankMoments.aemeasurable_sub_field hAm hBm)
      (N25_5BankMoments.collarMoment_sub hAm hBm hnC mA mB) g
  filter_upwards [ae_all_iff.2 hodd] with ω hω hAω hBω hg hrep
  obtain ⟨n₁, h₁⟩ := mem_iUnion.1 hAω
  obtain ⟨n₂, h₂⟩ := mem_iUnion.1 hBω
  have hmem : ω ∈ E (max n₁ n₂) :=
    ⟨hmono (le_max_left _ _) h₁, hmono (le_max_right _ _) h₂⟩
  refine hω (max n₁ n₂) hg fun ψ => ?_
  rw [indicator_of_mem hmem, indicator_of_mem hmem]
  exact hrep ψ

/-- The zero-boundary half-plane law is a probability measure with the Green characters. -/
theorem collar_reference :
    IsProbabilityMeasure (gffLaw hWin (fun _ => 0)) ∧
      N25_5BankKernelBound.BankChars (gffLaw hWin (fun _ => 0)) hWin := by
  have hHp : points hWin = H := rfl
  have hZ : LQGMetric.ZBAdmissible hWin := by
    refine N22_1.zbAdmissible_of_disjoint_ball (c := -Complex.I) (R := 1/2) (by norm_num) ?_
    rw [hHp]
    refine Set.disjoint_left.2 fun z hz hb => ?_
    have h1 : (0 : ℝ) < z.im := hz
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm (z - -Complex.I))
      (show ‖z - -Complex.I‖ < 1/2 from by rw [← dist_eq_norm]; exact hb)
    simp only [Complex.sub_im, Complex.neg_im, Complex.I_im, sub_neg_eq_add, Complex.add_im, Complex.I_im] at h2
    have h3 := le_abs_self (z.im + 1)
    linarith
  obtain ⟨μ, hμ, hz, hchar⟩ := N22_1.exists_ambient_zb_law (U := hWin) (A := hWin) hZ le_rfl
  have hlaw := N22_1.ambient_restrict_gffLaw (P := μ) (U := hWin) (D := hWin) le_rfl hZ
    (h := id) hz (M := 0) (m := fun _ => 0)
    (by exact InnerProductSpace.harmonicOnNhd_const (0 : ℝ))
    (fun ψ _ => by simp)
  have he : (fun x : Fld hWin => InteractingSLE.GFF.restrictDist hWin (id x + 0)) = id := by
    funext x
    rw [add_zero, ← N25_2.restrictField_eq le_rfl, N21_2.restrictField_self]
    rfl
  rw [he, Measure.map_id] at hlaw
  rw [← hlaw]
  refine ⟨hμ, fun s n q => hchar _⟩

/-- The reference reading on a half disk has the collar moment bound. -/
theorem half_moment {r : ℝ} (hr : 0 < r) :
    N25_5BankMoments.CollarMoment
      ((gffLaw hWin (fun _ => 0)).map (restrictField (hCap r))) id (2 * Real.pi) := by
  obtain ⟨hμ, hchar⟩ := collar_reference
  have hle : hCap r ≤ hWin := by
    intro z hz
    exact (interior_subset (show z ∈ interior (halfDisk r) from hz)).1
  have hHp : points hWin = H := rfl
  have hHr : points (hCap r) = halfDisk r := by
    change interior (halfDisk r) = halfDisk r
    exact (QuantumZipper.isOpen_H.inter isOpen_ball).interior_eq
  have hf : BankChartHyp[points hWin, r, id] := by
    refine ⟨hr, differentiableOn_id, injOn_id _, ?_, fun x _ L hL hLc => ?_⟩
    · intro z hz
      rw [hHp]
      exact hz.1
    · have hx : (x : ℂ) ∉ L := fun h => by
        have h1 := hL h
        rw [hHp] at h1
        have h2 : 0 < (x : ℂ).im := h1
        simp at h2
      exact mem_nhdsWithin_of_mem_nhds (hLc.isClosed.isOpen_compl.mem_nhds hx)
  intro a b e s hab he hsr hRect O hO hOV hOR ψ hψ
  have h0 := N25_5BankKernelBound.bankKernel_sq_le hf (U := hWin) le_rfl (B := hWin) le_rfl
    (gffLaw hWin (fun _ => 0)) hchar hab he hsr hRect hO hOV hOR ψ hψ
  have hFm : Measurable (fun T : Fld (hCap r) => ENNReal.ofReal ((id T ψ) ^ 2)) :=
    ((LQGMetric.measurable_distOn_apply ψ).pow_const 2).ennreal_ofReal
  rw [lintegral_map hFm (N25_2.measurable_restrictField hle)]
  refine le_trans (le_of_eq (lintegral_congr fun T => ?_)) h0
  simp only [id_eq]
  rw [← N21_2.pullAdd_id_restrict hle T, N25_5BankRead.pullAdd_zero_bank hf le_rfl T ψ]

theorem collarTest : CollarTest := by
  intro Ω' _ P _ r hr A B hA hB g
  haveI : IsProbabilityMeasure (gffLaw hWin (fun _ => 0)) := collar_reference.1
  exact odd_from_readings hr (by positivity) (half_moment hr) hA hB g

end IGBlueprint.Lib.N27_3
