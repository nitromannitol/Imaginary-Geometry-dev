import IGBlueprint.Lib.N33_1FinILaw
import IGBlueprint.Lib.N24_3FinSrc

/-!
# Node 33.1: the conditional field in the disk

`dtf_apply`: the disk field at a test is the field at the pushed test plus a number. `Rig.char_disk`: given the stopped
filtration the disk field has the characters `psi` of the disk kernel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_2Fin

/-- The chart as it stands in the disk field. -/
abbrev lch (u : ℂ) : ℂ → ℂ := localCoord (diskToHalf u)

/-- The turn of the disk field. -/
def trn (z : ℂ) : ℝ := π / 2 - 2 * (1 - z).arg

section Chart
variable {u : ℂ} (hu : u ∈ H)
include hu

omit hu in
theorem lch_diff : DifferentiableOn ℂ (lch u) (points dWin) := by
  rw [points_dWin]
  exact fun z hz => ((hasDerivAt_dh (one_sub_ne hz)).congr_of_eventuallyEq
    (eventuallyEq_dh hz)).differentiableAt.differentiableWithinAt

theorem lch_inj : InjOn (lch u) (points dWin) := by
  rw [points_dWin]
  exact fun a ha b hb h => injOn_dh hu ha hb (((localCoord_diskToHalf ha).symm.trans h).trans (localCoord_diskToHalf hb))

theorem lch_maps : MapsTo (lch u) (points dWin) (points hWin) := by
  rw [points_dWin]
  intro z hz
  show localCoord (diskToHalf u) z ∈ H
  rw [localCoord_diskToHalf hz]; exact dh_mem hu hz

theorem hd_mem {y : ℂ} (hy : y ∈ H) : hd u y ∈ D := by
  have hu' : 0 < u.im := hu
  have hy' : 0 < y.im := hy
  have h0 := sub_star_ne' hu (subset_closure hy)
  rw [mem_D, hd, norm_div, div_lt_one (norm_pos_iff.2 h0), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith [mul_pos hu' hy']

theorem lch_bij : BijOn (lch u) (points dWin) (points hWin) := by
  refine ⟨lch_maps hu, lch_inj hu, fun y hy => ?_⟩
  have h1 : hd u y ∈ D := hd_mem hu hy
  refine ⟨hd u y, by rw [points_dWin]; exact h1, ?_⟩
  show localCoord (diskToHalf u) (hd u y) = y
  rw [localCoord_diskToHalf h1]
  exact dh_hd hu (sub_star_ne' hu (subset_closure hy))

omit hu in
theorem trn_cont (K : ℝ) : ContinuousOn (fun z => -chi K * trn z) (points dWin) := by
  rw [points_dWin]; exact continuousOn_const.mul continuousOn_turn

theorem push_ex (φ : DiskTest) : ∃ ψ : HTest, IsPush (lch u) dWin φ ψ ∧ tsupport (ψ : ℂ → ℝ) ⊆ lch u '' tsupport (φ : ℂ → ℝ) :=
  exists_push lch_diff (lch_inj hu) (lch_maps hu) φ

theorem dtf_apply (K : ℝ) {φ : DiskTest} {ψ : HTest} (hp : IsPush (lch u) dWin φ ψ) (k : HField) :
    diskTargetField K u k φ = k ψ + ∫ z, -chi K * trn z * φ z :=
  hp.apply lch_diff (lch_inj hu) (lch_maps hu) (trn_cont K) k

end Chart

/-- A closed set and its trace in the chart. -/
theorem green_hull {u : ℂ} {W : ℝ → ℝ} {τ : ℝ} (h : Blow W u τ) (t : ℝ≥0) {φ₁ φ₂ : DiskTest} {ψ₁ ψ₂ : HTest}
    (h₁ : IsPush (lch u) dWin φ₁ ψ₁) (h₂ : IsPush (lch u) dWin φ₂ ψ₂) :
    greenCov (H \ fwdHull W (tm W u t)) ψ₁ ψ₂ = greenCov (radialDomain (rW W u) t) φ₁ φ₂ := by
  have hu : u ∈ H := h.mem
  have hO : IsOpen (H \ fwdHull W (tm W u t)) :=
    QuantumZipper.FwdHolo.isOpen_compl_fwdHull h.cont (h.tm_nonneg t.coe_nonneg)
  have hO' : IsOpen (radialDomain (rW W u) t) :=
    RadGen.isOpen_radialDomain (h.rW_cont.comp continuous_real_toNNReal).continuousOn
  have key := N24_3Fin.green_push (U := hWin) (V := dWin) lch_diff (lch_bij hu) hO.isClosed_compl hO'.isClosed_compl
    (fun z hz => ?_) h₁ h₂
  · have e1 : points hWin \ (H \ fwdHull W (tm W u t))ᶜ = H \ fwdHull W (tm W u t) := by
      rw [sdiff_compl]; exact inter_eq_right.2 sdiff_subset
    have e2 : points dWin \ (radialDomain (rW W u) t)ᶜ = radialDomain (rW W u) t := by
      rw [sdiff_compl, points_dWin]; exact inter_eq_right.2 fun z hz => Blow.dom_sub t hz
    rwa [e1, e2] at key
  · rw [points_dWin] at hz
    have h3 : lch u z = dh u z := localCoord_diskToHalf hz
    rw [mem_compl_iff, mem_compl_iff, h.dom_iff t hz, h3]
    refine not_congr ⟨fun h' => h'.2, fun h' => ⟨dh_mem hu hz, h'⟩⟩

variable {K : ℝ} {w : Word} {u : ℂ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {G : Filtration ℝ≥0 mΩ} {a : Ω → Stage} {b : Ω → ℝ≥0 → ℝ} {τ : Ω → ℝ} {h : Ω → HField}

theorem dom_test {W : ℝ → ℝ} {τ : ℝ} (h : Blow W u τ) (t : ℝ≥0) {φ : DiskTest} {ψ : HTest}
    (hs : tsupport (ψ : ℂ → ℝ) ⊆ lch u '' tsupport (φ : ℂ → ℝ)) (hφ : tsupport (φ : ℂ → ℝ) ⊆ radialDomain (rW W u) t) :
    tsupport (ψ : ℂ → ℝ) ⊆ H \ fwdHull W (tm W u t) := fun y hy => by
  obtain ⟨z, hz, rfl⟩ := hs hy
  have hD := Blow.dom_sub t (hφ hz)
  rw [show lch u z = dh u z from localCoord_diskToHalf hD]
  exact ⟨dh_mem h.mem hD, (h.dom_iff t hD).1 (hφ hz)⟩

namespace Rig

variable (R : Rig K w u P G a b τ h) (hK : 0 < K) (hstr : (w.circular K u).strength K = 0)
include R hK hstr

/-- **The characters of the disk field given the stopped past.** -/
theorem char_disk (t : ℝ≥0) (φ : DiskTest) : ∀ᵐ ω ∂P, tsupport φ ⊆ (rad (a ω).toDrive w u).dom t →
    P[fun ω => cis (diskTargetField K u (h ω) φ) | R.Fil t] ω =
      psi K 0 (w.diskConstant K u) (w.circular K u) (fun _ => t) φ (rad (a ω).toDrive w u) := by
  have := R.prob
  have hu : u ∈ H := R.imu
  obtain ⟨ψ, hp, hs⟩ := push_ex hu φ
  set c := ∫ z, -chi K * trn z * φ z with hc
  have e : (fun ω => cis (diskTargetField K u (h ω) φ)) = fun ω => cis (h ω ψ) * cis c := by
    funext ω; rw [dtf_apply hu K hp, cis_add']
  have hci : Integrable (fun ω => cis (h ω ψ)) P := integrable_cisf ((N25_2.measurable_eval ψ).comp R.meas)
  rw [e]
  have h2 : P[fun ω => cis (h ω ψ) * cis c | R.Fil t] =ᵐ[P] fun ω => P[fun ω => cis (h ω ψ) | R.Fil t] ω * cis c := by
    have h3 := condExp_bilin_of_aestronglyMeasurable_right (m := R.Fil t) (μ := P) (.mul ℝ ℂ) (g := fun _ => cis c)
      (f := fun ω => cis (h ω ψ)) aestronglyMeasurable_const (hci.mul_const _) hci
    exact h3
  filter_upwards [R.char (sg a u t) (R.sg_stop t) ψ, h2] with ω h1 h2 hφ
  have hb := R.blow ω
  have ht := dom_test hb t hs hφ
  rw [R.sg_coe] at h1
  rw [h2]
  refine (congrArg (· * cis c) (h1 (disjoint_left.2 fun z hz => (ht hz).2))).trans ?_
  have h4 : ∫ z, chMean K w (a ω).toDrive (tm (a ω).realDriver u t) z * ψ z =
      ∫ z, chMean K w (a ω).toDrive (tm (a ω).realDriver u t) (lch u z) * φ z :=
    hp.integral lch_diff (lch_inj hu) (lch_maps hu) _
  have h5 : against ((rad (a ω).toDrive w u).survivorMean (w.circular K u) K 0 (w.diskConstant K u) t) φ =
      (∫ z, chMean K w (a ω).toDrive (tm (a ω).realDriver u t) z * ψ z) + c := by
    have hcm : ContinuousOn (fun z => chMean K w (a ω).toDrive (tm (a ω).realDriver u t) (lch u z))
        (tsupport (φ : ℂ → ℝ)) := by
      have h6 := Coupling.MartMeans.harmonicOnNhd_meanHarmonic_fwdMap K (N6_3.seeded w).ρL (N6_3.seeded w).ρR
          (fun i => (a ω).V .left i (tm (a ω).realDriver u t).toNNReal - (a ω).W (tm (a ω).realDriver u t).toNNReal)
          (fun i => (a ω).V .right i (tm (a ω).realDriver u t).toNNReal - (a ω).W (tm (a ω).realDriver u t).toNNReal)
          hb.cont (hb.tm_nonneg t.coe_nonneg)
      intro z hz
      have hD := Blow.dom_sub t (hφ hz)
      have h7 : lch u z = dh u z := localCoord_diskToHalf hD
      refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := chMean K w (a ω).toDrive (tm (a ω).realDriver u t))
        (HarmonicAt.analyticAt (h6 (lch u z) ?_)).continuousAt ?_)
      · rw [h7]; exact ⟨dh_mem hu hD, (hb.dom_iff t hD).1 (hφ hz)⟩
      · exact lch_diff.continuousOn.continuousAt (dWin.isOpen.mem_nhds (by
          show z ∈ points dWin; rw [points_dWin]; exact hD))
    have hint : ∀ {f : ℂ → ℝ}, ContinuousOn f (tsupport (φ : ℂ → ℝ)) → Integrable fun z => f z * φ z := fun {f} hf => by
      have hon : IntegrableOn (fun z => f z * φ z) (tsupport (φ : ℂ → ℝ)) :=
        (hf.mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport
      exact (integrableOn_iff_integrable_of_support_subset fun z hz => by
        by_contra h0
        exact hz (by show f z * φ z = 0; rw [image_eq_zero_of_notMem_tsupport h0, mul_zero])).1 hon
    rw [h4, hc, ← integral_add (hint hcm) (hint ((trn_cont K).mono φ.tsupport_subset))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ * φ z = chMean K w (a ω).toDrive (tm (a ω).realDriver u t) (lch u z) * φ z + -chi K * trn z * φ z
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · have hD := Blow.dom_sub t (hφ hz)
      rw [mean_chart (R.chord ω) R.ord hb hK hstr t (hφ hz), show lch u z = dh u z from localCoord_diskToHalf hD, trn]
      ring
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, add_zero]
  rw [green_hull hb t hp hp]
  show _ = charGaussian (against ((rad (a ω).toDrive w u).survivorMean (w.circular K u) K 0 (w.diskConstant K u) t) φ)
    (greenCov (radialDomain (rW (a ω).realDriver u) t) φ φ)
  rw [h5]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

end Rig

end IGBlueprint.Lib.N33_1Fin
