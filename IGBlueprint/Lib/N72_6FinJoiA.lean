import IGBlueprint.Lib.N72_6FinGraG
import IGBlueprint.Lib.N43_5FinJoi
import IGBlueprint.Lib.N43_5FinGro

/-!
# Node 72.6, `JoinStep`: records of a free field on any probability space

`KernO` is `N43_5Fin.Kern` for a field `h` on a space `Ω`. This file has the general forms of the lemmas of `N43_5FinOddP`, `N43_5FinJoi` and `N43_5FinGro` on one
record: the window (`KernO.dom`), the removed set (`KernO.rem`), the mean as conditional expectation (`KernO.cond`), locality (`KernO.local`) and growth (`growO`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function TopologicalSpace
open scoped Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N72_6Fin.Gra

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin
open InteractingSLE.LocalSets InteractingSLE.WholeField

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {Y : Type} [MeasurableSpace Y] {F : Ω → Y} {S : Y → Set ℂ} {T : Ω → HField}

/-- The window as a map which is measurable for the completed record. -/
def KernO.dom (k : KernO P h F S T) (ω : Ω) : Window := wdw (S (k.meas.mk F ω))

theorem KernO.measurable_dom (k : KernO P h F S T) : Measurable[readSigma P F] k.dom :=
  (measurable_wdw k.sets).comp (N30_2Ker.measurable_mk_readSigma k.meas)

theorem KernO.points_dom (k : KernO P h F S T) : ∀ᵐ ω ∂P, points (k.dom ω) = H \ S (F ω) := by
  filter_upwards [k.isOpen, k.meas.ae_eq_mk] with ω h1 h2
  show points (wdw (S (k.meas.mk F ω))) = _
  rw [← h2]
  exact points_wdw h1

theorem KernO.recorded (k : KernO P h F S T) : Recorded P (readSigma P F) k.dom :=
  ⟨(k.measurable_dom.mono (N30_2Ker.readSigma_le F) le_rfl).aemeasurable,
    fun _ hB => ⟨_, k.measurable_dom hB, ae_of_all _ fun _ => Iff.rfl⟩⟩

theorem KernO.split [IsProbabilityMeasure P] (hhm : Measurable h) (k : KernO P h F S T) (m : ℂ → ℝ) :
    SplitMean (.proper hWin m) P (readSigma P F) h k.dom T := by
  refine N27_3K1.split_of_green (N30_2Ker.readSigma_le F) hhm.aemeasurable k.recorded ?_ ?_
  · filter_upwards [k.harm, k.points_dom] with ω h1 h2
    rw [h2]; exact h1
  · exact N26_1Fin.greenGiven_congr k.green (ae_of_all _ fun _ => rfl) (k.points_dom.mono fun ω hh => hh.symm)

/-- Almost sure properties hold on an event of the completed record. -/
theorem exists_event {p : Ω → Prop} (h : ∀ᵐ x ∂P, p x) :
    ∃ E : Set Ω, MeasurableSet[readSigma P F] E ∧ (∀ᵐ x ∂P, x ∈ E) ∧ ∀ x ∈ E, p x := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Nᶜ, (N42_1Fin.readSigma_null N h2 h3).compl, measure_eq_zero_iff_ae_notMem.1 h3, fun x hx => ?_⟩
  by_contra hcon
  exact hx (h1 hcon)

/-- The removed set in the half-plane, as a function of the completed record. -/
def KernO.rem (k : KernO P h F S T) (ω : Ω) : Set ℂ := H ∩ S (k.meas.mk F ω)

theorem KernO.measurable_rem (k : KernO P h F S T) : Measurable[readSigma P F, InteractingSLE.hittingSigma] k.rem := by
  refine @measurable_generateFrom _ _ (readSigma P F) _ _ ?_
  rintro _ ⟨U, hU, hUH, rfl⟩
  have h1 := N30_2Ker.measurable_mk_readSigma k.meas (k.sets U hU hUH).compl
  convert h1 using 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, not_disjoint_iff_nonempty_inter, KernO.rem]
  constructor
  · rintro ⟨z, ⟨-, h2⟩, h3⟩; exact ⟨z, h2, h3⟩
  · rintro ⟨z, h2, h3⟩; exact ⟨z, ⟨hUH h3, h2⟩, h3⟩

theorem KernO.rem_eq (k : KernO P h F S T) : ∀ᵐ ω ∂P, k.rem ω = H ∩ S (F ω) := by
  filter_upwards [k.meas.ae_eq_mk] with ω hh
  rw [KernO.rem, ← hh]

theorem KernO.off_rem (k : KernO P h F S T) : ∀ᵐ ω ∂P, H \ k.rem ω = H \ S (F ω) := by
  filter_upwards [k.rem_eq] with ω hh
  rw [hh, sdiff_rem]

/-- **A record with a kernel marks its removed set.** -/
theorem KernO.local [IsProbabilityMeasure P] (hhm : Measurable h) (k : KernO P h F S T) {m : ℂ → ℝ} (hm : Mean m) :
    IsHistoryAvoidanceLocal (readSigma P F) k.rem (fun ω => ctr m (h ω)) P := by
  have hle := N30_2Ker.readSigma_le (P := P) F
  refine InteractingSLE.WFS.isHistoryAvoidanceLocal_of_retainedKernel (M := fun ω => ctr m (T ω)) hle ((measurable_ctr m).comp hhm)
    k.measurable_rem ?_ ?_ fun φ => ?_
  · filter_upwards [k.off_rem, k.isOpen] with ω h1 h2
    exact ⟨inter_subset_left, h1.symm ▸ h2⟩
  · filter_upwards [k.off_rem, k.harm] with ω h1 h2
    have h3 := harmonicDist_ctr hm sdiff_subset h2
    rw [← h1] at h3
    exact h3
  · set c : ℂ := Complex.exp (-(Complex.I * (regular hWin m φ : ℂ))) with hc
    have e1 : (fun ω : Ω => Complex.exp (Complex.I * (ctr m (h ω) φ : ℂ))) = c • fun ω : Ω => cis (h ω φ) := by
      funext ω
      rw [Pi.smul_apply, smul_eq_mul, hc, cis_eq, ← Complex.exp_add, ctr_apply]
      congr 1; push_cast; ring
    rw [e1]
    refine (condExp_smul c (fun ω : Ω => cis (h ω φ)) (readSigma P F)).trans ?_
    filter_upwards [k.green.2.2 φ, k.off_rem] with ω h2 h3
    rw [Pi.smul_apply, smul_eq_mul, h2, show rangeKerCF (ctr m (T ω)) (QuantumZipper.H \ k.rem ω) φ =
      rangeKerCF (ctr m (T ω)) (H \ S (F ω)) φ from congrArg (fun V => rangeKerCF (ctr m (T ω)) V φ) h3, charGaussian, rangeKerCF, hc, ← Complex.exp_add, ctr_apply]
    congr 1; push_cast; ring

/-- The mean of a kernel is the conditional expectation. -/
theorem KernO.cond (k : KernO P h F S T) {m : ℂ → ℝ} (hfd : GFF P h m) :
    N26_2.ConditionalField (readSigma P F) P h T := by
  have hP : IsProbabilityMeasure P := hfd.1
  refine ⟨N30_2Ker.readSigma_le F, ⟨k.green.1, k.green.2.1⟩, fun φ => ?_⟩
  exact N4_5M.condExp_of_greenGiven k.green (k.isOpen.mono fun ω hh => ⟨hh, sdiff_subset⟩) φ (N26_1Fin.gff_integrable hfd φ)

/-- **Growth, as `N43_5Fin.growStep`.** -/
theorem growO {m : ℂ → ℝ} (hm : Mean m) (hfd : GFF P h m) (k : KernO P h F S T) : ∀ᵐ ω ∂P, Grows (S (F ω)) (T ω) := by
  have h1 := N29_8Fin.disk_log (readSigma P F) (K := fun ω => (H \ S (F ω))ᶜ) N6_4Fin.greenian_hWin hm.1 hfd (k.cond hfd) (by
    filter_upwards [k.isOpen, k.harm] with ω h1 h2
    refine ⟨h1.isClosed_compl, ?_⟩
    have e : points hWin \ (H \ S (F ω))ᶜ = H \ S (F ω) := by
      rw [sdiff_compl]; exact inter_eq_self_of_subset_right sdiff_subset
    rw [e]; exact h2)
  filter_upwards [h1] with ω hh
  obtain ⟨C, hC, hb⟩ := hh rfl hm.2
  refine ⟨C, hC, fun z hz => ?_⟩
  set K₁ : Set ℂ := N26_2.invCayley ⁻¹' ((H \ S (F ω))ᶜ ∩ H) ∪ circle with hK₁
  set K₂ : Set ℂ := invCayley ⁻¹' S (F ω) ∪ circle with hK₂
  have hzD : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
  have hc : circle.Nonempty := ⟨1, by simp [circle]⟩
  have h12 : K₁ ⊆ K₂ := by
    rintro w (hw | hw)
    · left
      have hw : invCayley w ∈ (H \ S (F ω))ᶜ ∩ H := hw
      by_contra hcon
      exact hw.1 ⟨hw.2, hcon⟩
    · exact Or.inr hw
  -- a point of the larger set outside the disk is no closer than the circle
  have he : Metric.infDist z K₁ = Metric.infDist z K₂ := by
    refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset h12 (hc.mono subset_union_right))
    refine (Metric.le_infDist (hc.mono subset_union_right)).2 fun y hy => ?_
    by_cases hyD : ‖y‖ < 1
    · refine Metric.infDist_le_dist_of_mem ?_
      rcases hy with hy | hy
      · exact Or.inl ⟨fun ω => ω.2 hy, im_pos_invCayley hyD⟩
      · exact Or.inr hy
    · -- the segment from `z` to `y` meets the circle
      have hcont : ContinuousOn (fun t : ℝ => ‖z + t * (y - z)‖) (Icc 0 1) := by fun_prop
      obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc zero_le_one hcont (show (1 : ℝ) ∈ Icc _ _ from
        ⟨by simpa using hzD.le, by simpa using not_lt.1 hyD⟩)
      have hm : z + t * (y - z) ∈ K₁ := Or.inr (mem_sphere_zero_iff_norm.2 ht1)
      refine (Metric.infDist_le_dist_of_mem hm).trans ?_
      rw [dist_eq_norm, dist_eq_norm, show z - (z + t * (y - z)) = -(t * (y - z)) by ring, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev z y]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have := hb z ⟨hz.1, fun ω => hz.2 (h12 ω)⟩
  rw [he] at this
  exact this

end IGBlueprint.Lib.N72_6Fin.Gra
