import IGBlueprint.Lib.N35_2FusedConvergence
import IGBlueprint.Lib.N20_1Rotate
import IGBlueprint.Lib.N35_3TurnPath
import IGBlueprint.Lib.RadGen
import IGBlueprint.Lib.N21_1DiskKernelsAll

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

/-- Generation is invariant under a rotation of the driver. -/
theorem diskGenerated_add_const {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    (hg : ∀ s ≤ t, diskGenerated W s) (c : ℝ) : diskGenerated (fun s => W s + c) t := by
  rw [show (fun s => W s + c) = fun s => c + W s from funext fun s => add_comm _ _]
  set V : Angle := fun s => c + W s with hV
  obtain ⟨hcf, hdf, hbij, hinv, hder, hcomp⟩ := hg t le_rfl
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hcc : cis c * cis (-c) = 1 := by
    rw [← N21_1.cis_add, add_neg_cancel]
    simp [cis]
  have hfwd (z : ℂ) : cis c * (cis (-c) * z) = z := by rw [← mul_assoc, hcc, one_mul]
  have hbwd (z : ℂ) : cis (-c) * (cis c * z) = z := by
    rw [← mul_assoc, mul_comm (cis (-c)), hcc, one_mul]
  have hmem (d : ℝ) {z : ℂ} (hz : z ∈ D) : cis d * z ∈ D := N20_1.mem_D_rotate d hz
  have hmemc (d : ℝ) : MapsTo (fun z => cis d * z) (closure D) (closure D) := by
    intro z hz
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz ⊢
    simpa [norm_mul, norm_cis] using hz
  have hD : EqOn (radialInv V t) (fun z => cis c * radialInv W t (cis (-c) * z)) D := by
    intro z hz
    have h := N20_1.radialInv_rotate hW (t := t) (hmem (-c) hz) c
    rw [hfwd] at h
    exact h
  have hcl : EqOn (radialInv V t) (fun z => cis c * radialInv W t (cis (-c) * z)) (closure D) := by
    intro v hv
    by_cases hvD : v ∈ D
    · exact hD hvD
    haveI : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
    have hGc : ContinuousOn (fun z => cis c * radialInv W t (cis (-c) * z)) (closure D) :=
      continuousOn_const.mul
        (hcf.comp (continuous_const.mul continuous_id).continuousOn (hmemc (-c)))
    have hlim : Tendsto (radialInv V t) (𝓝[D] v)
        (𝓝 (cis c * radialInv W t (cis (-c) * v))) := by
      refine ((hGc v hv).mono_left (nhdsWithin_mono _ subset_closure)).congr' ?_
      exact eventually_nhdsWithin_of_forall fun y hy => (hD hy).symm
    have hdef : radialInv V t v = limUnder (𝓝[D] v) (fun y => Classical.epsilon fun z =>
        z ∈ radialDomain V t ∧ radialMap V t z = y) := by
      unfold radialInv
      simp only [if_neg hvD]
    rw [hdef]
    refine (hlim.congr' ?_).limUnder_eq
    refine eventually_nhdsWithin_of_forall fun y hy => ?_
    unfold radialInv
    simp only [if_pos hy]
  have hU : radialDomain V t = (fun z => cis c * z) '' radialDomain W t :=
    N20_1.radialDomain_rotate W t c
  have hU0 : radialDomain W t ⊆ D := by
    rw [← hbij.image_eq]
    rintro z ⟨y, hy, rfl⟩
    exact RadSew.radialDomain_subset_D (hbij.image_eq ▸ mem_image_of_mem _ hy)
  have hmap : EqOn (radialMap V t) (fun z => cis c * radialMap W t (cis (-c) * z))
      (radialDomain V t) := by
    intro z hz
    rw [hU] at hz
    obtain ⟨u, ⟨y, hy⟩, rfl⟩ := hz
    have h := radialMap_eq (N20_1.DiskSol.rotate hy c)
    change radialMap V t (cis c * u) = cis c * y t at h
    show radialMap V t (cis c * u) = cis c * radialMap W t (cis (-c) * (cis c * u))
    rw [h, hbwd, radialMap_eq hy]
  have hbij' : BijOn (radialInv V t) D (radialDomain V t) := by
    have h1 : BijOn (fun z => cis (-c) * z) D D :=
      ⟨fun z hz => hmem (-c) hz, fun a _ b _ h => by rw [← hfwd a, ← hfwd b]; exact congrArg _ h,
        fun z hz => ⟨cis c * z, hmem c hz, hbwd z⟩⟩
    have h2 : BijOn (fun z => cis c * z) (radialDomain W t) (radialDomain V t) := by
      rw [hU]
      exact InjOn.bijOn_image fun a _ b _ h => by
        rw [← hbwd a, ← hbwd b]
        exact congrArg _ h
    exact (h2.comp (hbij.comp h1)).congr hD.symm
  refine ⟨?_, ?_, hbij', ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (continuousOn_const.mul
      (hcf.comp (continuous_const.mul continuous_id).continuousOn (hmemc (-c)))).congr hcl
  · refine DifferentiableOn.congr ?_ hD
    refine (hdf.comp (differentiableOn_id.const_mul _) fun z hz => hmem (-c) hz).const_mul _
  · intro z hz
    have h1 := hbij'.mapsTo hz
    rw [hmap h1]
    show cis c * radialMap W t (cis (-c) * radialInv V t z) = z
    rw [hD hz, hbwd, hinv.1 (hmem (-c) hz), hfwd]
  · intro z hz
    have h1 := hz
    rw [hU] at h1
    obtain ⟨u, hu, rfl⟩ := h1
    rw [hmap hz]
    show radialInv V t (cis c * radialMap W t (cis (-c) * (cis c * u))) = cis c * u
    rw [hbwd]
    have hm : radialMap W t u ∈ D := by
      obtain ⟨v, hv, hvu⟩ := hbij.surjOn hu
      rw [← hvu, hinv.1 hv]
      exact hv
    rw [hD (hmem c hm)]
    dsimp only
    rw [hbwd, hinv.2 hu]
  · have h0 : (0 : ℂ) ∈ radialDomain V t :=
      RadGen.zero_mem_radialDomain (hW := ((continuous_const.add hW).comp
        continuous_real_toNNReal).continuousOn)
    have hopen : IsOpen (radialDomain V t) :=
      RadGen.isOpen_radialDomain ((continuous_const.add hW).comp
        continuous_real_toNNReal).continuousOn
    have hev : radialMap V t =ᶠ[𝓝 0] fun z => cis c * radialMap W t (cis (-c) * z) :=
      eventually_of_mem (hopen.mem_nhds h0) hmap
    rw [hev.deriv_eq, deriv_const_mul_field, deriv_comp_mul_left, mul_zero, hder, smul_eq_mul,
      ← mul_assoc, hcc, one_mul]
  · have htip : radialTip V '' Icc 0 t = (fun z => cis c * z) '' (radialTip W '' Icc 0 t) := by
      rw [image_image]
      refine image_congr fun s hs => ?_
      have h := N35_3.tip_turn hW (hg s hs.2) c
      rw [show (fun s => W s + c) = V from funext fun s => add_comm _ _] at h
      exact h
    have hrot : cis c ≠ 0 := norm_pos_iff.1 (by rw [norm_cis]; exact zero_lt_one)
    have hDD : (fun z => cis c * z) '' D = D := by
      refine Subset.antisymm (image_subset_iff.2 fun z hz => hmem c hz) fun z hz => ?_
      exact ⟨cis (-c) * z, hmem (-c) hz, hfwd z⟩
    have hset : D \ radialTip V '' Icc 0 t =
        Homeomorph.mulLeft₀ (cis c) hrot '' (D \ radialTip W '' Icc 0 t) := by
      rw [htip]
      show _ = (fun z => cis c * z) '' _
      rw [image_sdiff (f := fun z => cis c * z) (mul_right_injective₀ hrot), hDD]
    have h0 : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by
      have h1 : (0 : ℂ) ∈ radialDomain W t := RadGen.zero_mem_radialDomain hWc
      rw [hcomp] at h1
      exact connectedComponentIn_nonempty_iff.1 ⟨0, h1⟩
    rw [hU, hcomp, hset]
    have h := (Homeomorph.mulLeft₀ (cis c) hrot).image_connectedComponentIn h0
    have e0 : Homeomorph.mulLeft₀ (cis c) hrot 0 = 0 := mul_zero _
    rw [e0] at h
    exact h

/-- A chain whose driver is a rotated copy of a valid immortal chain is valid. -/
theorem valid_add_const {r rb : Radial} (hW : Continuous r.W) (hl : r.life = ⊤) (hv : r.valid)
    (c : ℝ) (hrb : ∀ t, rb.W t = r.W t + c) : rb.valid := by
  have hlt (t : ℝ≥0) : (t : ℝ≥0∞) < r.life := by
    rw [hl]
    exact ENNReal.coe_lt_top
  have hg (s : ℝ≥0) : diskGenerated r.W s := hv.2 s (hlt s)
  have e : rb.W = fun t => r.W t + c := funext hrb
  have htip : rb.tip = fun t => cis c * r.tip t := by
    funext t
    show radialTip rb.W t = cis c * radialTip r.W t
    rw [e]
    exact N35_3.tip_turn hW (hg t) c
  refine ⟨?_, fun t _ => ?_⟩
  · rw [htip]
    have h : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := eq_univ_of_forall hlt
    have h1 := hv.1
    rw [h] at h1
    exact (continuousOn_const.mul h1).mono (subset_univ _)
  · rw [e]
    exact diskGenerated_add_const hW (fun s _ => hg s) c

/-- The chain after a record stop of a disk sample is valid almost surely. -/
theorem ae_rest_valid {K C0 : ℝ} (hK : 4 < K) {a : CircleWord} (ha : a.legal)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (radial K 0 a) Radial.past τ) :
    ∀ᵐ x ∂diskK K 0 C0 a, (x.1.rest (τ x.1)).valid := by
  have hK0 : 0 < K := by linarith
  have h : ∀ᵐ r ∂radial K 0 a, (r.rest (τ r)).valid :=
    N35_2.legal_restart_valid hK0 ha hτ
  have hL : DiskKernels K 0 C0 (diskK K 0 C0) :=
    Classical.epsilon_spec (N21_1Pair.exists_diskKernels_all K 0 C0 hK0)
  obtain ⟨hcoup, -⟩ := hL.2 a ha.1
  rw [zero_div] at hcoup
  rw [← hcoup.1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

end IGBlueprint.Lib.N36_3
