import IGBlueprint.Lib.N80_3FinCfdVan
import IGBlueprint.Lib.N80_3FinCfdLaw
import IGBlueprint.Lib.N80_3FinCfdCmp

/-!
# Node 80.3: `FieldStep`

The field of the cut, read in the collar of the disk, is the restriction of the field of the image window with the mean `diskMean`
(`collar_law`). Its mean differs from the reference mean by a harmonic function which vanishes at the circle and is bounded by a constant of
the parameters; `disk_compare` gives one `ε` for all cuts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open N77_4Cht (openStrip)
open Edg Clk Col
open N4_1 (imgWin)

variable {I : AnnularCut} {e : PlaneRay} {A L : ℂ → ℂ} {p : PairParameters}

theorem window_eq (hI : I.marked) : points I.window = Pl I '' openStrip I.modulus := N79_1PosSta.points_window hI

theorem disk_dif (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) :
    DifferentiableOn ℂ (gq e I.time) (points I.window) := by
  rw [window_eq hI]
  exact (dif_gq he _).mono (by rintro _ ⟨w, hw, rfl⟩; exact Pl_ext hI he hst hw)

theorem disk_inj (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) : InjOn (gq e I.time) (points I.window) := by
  rw [window_eq hI]
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
  have h1 := (gq_spec he _ (Pl_ext hI he hst hw)).2.1
  have h2 := (gq_spec he _ (Pl_ext hI he hst hw')).2.1
  exact OnePoint.coe_injective (h1.symm.trans ((congrArg (fun v => e.inv I.time (pt v)) h).trans h2))

theorem image_eq (hI : I.marked) : gq e I.time '' points I.window = armDisk I e '' openStrip I.modulus := by
  rw [window_eq hI, image_image]; rfl

/-- The mean in the outer chart and the correction give the mean in the disk of the ray. -/
theorem mean_id (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) {z : ℂ} (hz : z ∈ armDisk I e '' openStrip I.modulus) :
    I.physicalMean p (localCoord (e.inv I.time) z) + corr p I e (stripPoint I e z) = diskMean p I e z := by
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨h1, h2, h3⟩ := strip_spec hI he hst hw
  have h4 := N79_1PosSta.read_mean p hI (w := stripPoint I e (armDisk I e w)) h1
  have h5 : localCoord (I.logPoint ∘ value) (stripPoint I e (armDisk I e w)) = localCoord (e.inv I.time) (armDisk I e w) := by
    rw [h3, ← h2]; rfl
  rw [h5] at h4
  unfold diskMean stripMean corr
  linear_combination h4

/-- **The law of the field in the collar.** -/
theorem collar_law (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hm : 1 ≤ I.modulus) (hw : Wide I e)
    (a : Arm I e A L) : Measurable (collarRead p I e) ∧
      (I.gaussian p).map (collarRead p I e) =
        (gffLaw (imgWin I.window (gq e I.time) (disk_dif hI he hst) (disk_inj hI he hst)) (diskMean p I e)).map (restrictField collar) := by
  have hcol : points collar = ring hole := points_ringW hole
  have hsub : points collar ⊆ armDisk I e '' openStrip I.modulus := by
    rw [hcol]; exact (ring_mono rad_bounds.2.2.le).trans (ring_sub hI he hst hw)
  have hcm : ContinuousOn (diskMean p I e) (armDisk I e '' openStrip I.modulus) := fun z hz =>
    (disk_harm hI he hst hm a z hz).1.continuousAt.continuousWithinAt
  have hcP : ContinuousOn (I.physicalMean p) (points I.window) := fun z hz =>
    (N79_1PosSta.harmonic_mean p hI z hz).1.continuousAt.continuousWithinAt
  have hfm : MapsTo (localCoord (e.inv I.time)) (points collar) (points I.window) := fun z hz => by
    obtain ⟨w, hw', rfl⟩ := hsub hz
    rw [(strip_spec hI he hst hw').2.2, window_eq hI]; exact mem_image_of_mem _ hw'
  have hfd : DifferentiableOn ℂ (localCoord (e.inv I.time)) (points collar) := fun z hz => by
    obtain ⟨w, hw', rfl⟩ := hsub hz
    have h1 := gq_spec he _ (Pl_ext hI he hst hw')
    refine ((rec_disk he I.time).1.1.2.2.2.2 _ (N77_4Cht.mem_disc.2 h1.1) ?_).differentiableWithinAt
    show e.inv I.time (pt (gq e I.time (Pl I w))) ≠ pole
    rw [h1.2.1]; exact OnePoint.coe_ne_infty _
  refine read_law (disk_dif hI he hst) (disk_inj hI he hst) ?_ hfd hfm (fun z hz => ?_) hcP ?_ (by rw [image_eq hI]; exact hcm)
    fun z hz => mean_id hI he hst (hsub hz)
  · rw [window_eq hI]
    rintro _ ⟨w, hw', rfl⟩; exact (gq_spec he _ (Pl_ext hI he hst hw')).1
  · obtain ⟨w, hw', rfl⟩ := hsub hz
    rw [(strip_spec hI he hst hw').2.2]; rfl
  · refine ((hcm.mono hsub).sub (hcP.comp hfd.continuousOn hfm)).congr fun z hz => ?_
    show _ = diskMean p I e z - I.physicalMean p (localCoord (e.inv I.time) z)
    rw [← mean_id hI he hst (hsub hz)]; ring

/-- **Part 2 of `CollarStep`**: the field of the cut in the collar and the reference field compare in both directions, uniformly. -/
theorem fieldStep : FieldStep := by
  intro p hp M _ _
  refine ⟨1, fun a b C ha _ hC θ hθ => ?_⟩
  obtain ⟨K, hK⟩ := driver_bound hp M b C hC
  obtain ⟨h0, -, h01⟩ := rad_bounds
  have h1 : hole < 1 := by
    unfold hole; linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]
  obtain ⟨ε, hε, H⟩ := disk_compare h0 h01 h1 (max (diffC p M K) 1) (lt_max_of_lt_right one_pos) hθ
  refine ⟨ε, hε, fun I e x hI hs hM hmod hsl hR hw => ?_⟩
  obtain ⟨he, hst, ht, hx, hf⟩ := hR
  have hm : 1 ≤ I.modulus := ha.trans hmod.1
  obtain ⟨A, L, ar⟩ := arm_data hI he hst ht hm
  obtain ⟨hme, hlaw⟩ := collar_law (p := p) hI he hst hm hw ar
  refine ⟨hme.aemeasurable, fun B hB => ?_⟩
  have hd := hK I hM (by linarith) hmod.2 hsl
  have hb := diff_bound hp hI he hst hm hw ar hx hd
  rw [hM] at hb
  have hWe : points (imgWin I.window (gq e I.time) (disk_dif hI he hst) (disk_inj hI he hst)) = armDisk I e '' openStrip I.modulus :=
    image_eq hI
  have hWb : armDisk I e '' openStrip I.modulus ⊆ ball 0 1 := by
    rintro _ ⟨w, hw', rfl⟩; exact (gq_spec he _ (Pl_ext hI he hst hw')).1
  have hdW : points dWin = ball (0 : ℂ) 1 := N21_1Pair.points_diskWin
  have hcR : ContinuousOn (refMean p I e x) (ball 0 1) := fun z hz =>
    (N21_3.harmonicOnNhd_harmonic _ _ _ z hz).1.continuousAt.continuousWithinAt
  have := H (imgWin I.window (gq e I.time) (disk_dif hI he hst) (disk_inj hI he hst)) (by rw [hWe]; exact hWb)
    (by rw [hWe]; exact ring_sub hI he hst hw) (refMean p I e x) (diskMean p I e)
    (by rw [hdW]; exact hcR.locallyIntegrableOn isOpen_ball.measurableSet) (by rw [hWe]; exact hcR.mono hWb)
    (by rw [hWe]; exact fun z hz => (disk_harm hI he hst hm ar z hz).1.continuousAt.continuousWithinAt)
    (diff_harm hI he hst hm hw ar) (diff_zero hp hI hs he hst hm hw ar hx hf) (fun z hz => (hb z hz).trans (le_max_left _ _)) B hB
  rw [hlaw]
  exact ⟨this.2, this.1⟩

end IGBlueprint.Lib.N80_3Fin.Cfd

#print axioms IGBlueprint.Lib.N80_3Fin.Cfd.fieldStep
