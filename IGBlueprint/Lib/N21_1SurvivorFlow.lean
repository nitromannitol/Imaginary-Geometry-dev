import IGBlueprint.Lib.N21_1DiskMeanExpr
import IGBlueprint.Lib.N21_1DiskLogFlow
import IGBlueprint.Lib.N21_1SurvivorLocal

/-!
# Node 21.1, survivor mean: the angular terms along the radial flow

For a compact set `K` of points surviving to time `T`, the angular term of a force label, evaluated
at the moving point `g_u z` and a free angle `w`, satisfies the hypotheses of `local_ito` with
`z ∈ K` as the parameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Survivor

open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_3 (radialMap_toNNReal continuousOn_radialMap2 diskSol_restrict)

variable {W : Angle} {T : ℝ≥0} {K : Set ℂ}

/-- The moving point. -/
def gz (W : Angle) (z : ℂ) (u : ℝ) : ℂ := radialMap W u.toNNReal z

theorem gz_mem (hK : K ⊆ radialDomain W T) {z : ℂ} (hz : z ∈ K) {u : ℝ} (hu : u ∈ Icc 0 (T:ℝ)) :
    ‖gz W z u‖ < 1 := by
  obtain ⟨y, hy⟩ := hK hz
  exact mem_ball_zero_iff.1 (radialMap_mem
    ⟨y, diskSol_restrict hy (Real.toNNReal_le_iff_le_coe.2 hu.2)⟩)

theorem norm_mul_cis (x : ℂ) (w : ℝ) : ‖x * cis w‖ = ‖x‖ := by
  rw [norm_mul, norm_cis, mul_one]

theorem one_sub_ne {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h
  rw [← sub_eq_zero.1 h, norm_one] at hx
  exact lt_irrefl _ hx

theorem mem_D_iff {x : ℂ} : x ∈ D ↔ ‖x‖ < 1 := mem_ball_zero_iff

theorem gz_continuousOn (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ)))
    (hK : K ⊆ radialDomain W T) :
    ContinuousOn (fun p : K × ℝ => gz W p.1 p.2) (univ ×ˢ Icc 0 (T:ℝ)) :=
  (continuousOn_radialMap2 (RadGen.isOpen_radialDomain hW) (RadGen.continuousOn_radialMap hW)).comp
    (f := fun p : K × ℝ => (p.2, (p.1:ℂ)))
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).continuousOn
    fun p hp => ⟨hp.2, hK p.1.2⟩

theorem gz_hasDerivAt {z : ℂ} (hz : z ∈ radialDomain W T) {u : ℝ} (hu : u ∈ Ioo 0 (T:ℝ)) :
    HasDerivAt (gz W z) (gz W z u * radQ (gz W z u * cis (-W u.toNNReal))) u := by
  obtain ⟨y, hy⟩ := hz
  have hI : Icc 0 (T:ℝ) ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
  have h := (hy.2.2 u (Ioo_subset_Icc_self hu)).hasDerivAt hI
  have he : ∀ v ∈ Icc 0 (T:ℝ), gz W z v = y v := fun v hv => radialMap_toNNReal hy hv
  rw [he u (Ioo_subset_Icc_self hu)]
  exact h.congr_of_eventuallyEq (Filter.eventually_of_mem hI he)

/-- The angular term, and its derivatives in time and in the angle. -/
def angF (W : Angle) (q ρ : ℝ) (z : K) (u w : ℝ) : ℝ := (diskAngleTerm q ρ w (gz W z u)).im
def angT (W : Angle) (q ρ : ℝ) (z : K) (u w : ℝ) : ℝ :=
  (((ρ/Real.sqrt q:ℝ):ℂ) * cis (-w) / (1 - gz W z u * cis (-w)) *
    (gz W z u * radQ (gz W z u * cis (-W u.toNNReal)))).im
def angW (W : Angle) (q ρ : ℝ) (z : K) (u w : ℝ) : ℝ :=
  (-I * ((ρ/(2*Real.sqrt q):ℝ):ℂ) * radQ (gz W z u * cis (-w))).im
def angWW (W : Angle) (q ρ : ℝ) (z : K) (u w : ℝ) : ℝ :=
  (-((ρ/Real.sqrt q:ℝ):ℂ) * (gz W z u * cis (-w)) / (1 - gz W z u * cis (-w))^2).im

theorem continuous_cis' : Continuous cis := by unfold cis; fun_prop

section Cont

variable (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ))) (hK : K ⊆ radialDomain W T)
include hW hK

theorem gz3 : ContinuousOn (fun p : K × ℝ × ℝ => gz W p.1 p.2.1) (univ ×ˢ Icc 0 (T:ℝ) ×ˢ univ) :=
  (gz_continuousOn hW hK).comp (f := fun p : K × ℝ × ℝ => (p.1, p.2.1))
    (continuous_fst.prodMk continuous_snd.fst).continuousOn fun _ hp => ⟨mem_univ _, hp.2.1⟩

theorem x3 : ContinuousOn (fun p : K × ℝ × ℝ => gz W p.1 p.2.1 * cis (-p.2.2))
    (univ ×ˢ Icc 0 (T:ℝ) ×ˢ univ) :=
  (gz3 hW hK).mul (continuous_cis'.comp continuous_snd.snd.neg).continuousOn

theorem xW3 : ContinuousOn (fun p : K × ℝ × ℝ => gz W p.1 p.2.1 * cis (-W p.2.1.toNNReal))
    (univ ×ˢ Icc 0 (T:ℝ) ×ˢ univ) :=
  (gz3 hW hK).mul (continuous_cis'.comp_continuousOn
    (hW.comp continuous_snd.fst.continuousOn fun _ hp => hp.2.1).neg)

theorem jcont_angW (q ρ : ℝ) : JCont (T:ℝ) (angW (K := K) W q ρ) := by
  refine Complex.continuous_im.comp_continuousOn (continuousOn_const.mul
    (continuousOn_radialQ.comp (x3 hW hK) fun p hp => ?_))
  rw [mem_D_iff, norm_mul_cis]
  exact gz_mem hK p.1.2 hp.2.1

theorem jcont_angWW (q ρ : ℝ) : JCont (T:ℝ) (angWW (K := K) W q ρ) := by
  refine Complex.continuous_im.comp_continuousOn ((continuousOn_const.mul (x3 hW hK)).div
    ((continuousOn_const.sub (x3 hW hK)).pow 2) fun p hp => pow_ne_zero _ (one_sub_ne ?_))
  rw [norm_mul_cis]
  exact gz_mem hK p.1.2 hp.2.1

theorem jcont_angT (q ρ : ℝ) : JCont (T:ℝ) (angT (K := K) W q ρ) := by
  refine Complex.continuous_im.comp_continuousOn (((continuousOn_const.mul
    (continuous_cis'.comp continuous_snd.snd.neg).continuousOn).div
    (continuousOn_const.sub (x3 hW hK)) fun p hp => one_sub_ne ?_).mul ((gz3 hW hK).mul
      (continuousOn_radialQ.comp (xW3 hW hK) fun p hp => ?_)))
  · rw [norm_mul_cis]
    exact gz_mem hK p.1.2 hp.2.1
  · rw [mem_D_iff, norm_mul_cis]
    exact gz_mem hK p.1.2 hp.2.1

end Cont

theorem hasDerivAt_angF (hK : K ⊆ radialDomain W T) {q ρ : ℝ} (hq : 0 < q) (z : K) {u : ℝ}
    (hu : u ∈ Icc 0 (T:ℝ)) (w : ℝ) : HasDerivAt (angF W q ρ z u) (angW W q ρ z u w) w :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt w
    (diskAngleTerm_hasDerivAt_angle (ρ := ρ) (w := w) hq (gz_mem hK z.2 hu))

theorem hasDerivAt_angW (hK : K ⊆ radialDomain W T) {q ρ : ℝ} (hq : 0 < q) (z : K) {u : ℝ}
    (hu : u ∈ Icc 0 (T:ℝ)) (w : ℝ) : HasDerivAt (angW W q ρ z u) (angWW W q ρ z u w) w :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt w
    (diskAngleTerm_hasDerivAt_second (ρ := ρ) (w := w) hq (gz_mem hK z.2 hu))

theorem angF_sub (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ)))
    (hK : K ⊆ radialDomain W T) (q ρ : ℝ) (z : K) (w u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ T) : angF W q ρ z v w - angF W q ρ z u w = ∫ r in u..v, angT W q ρ z r w := by
  have hsub : Icc u v ⊆ Icc 0 (T:ℝ) := Icc_subset_Icc hu hv
  have hg : ContinuousOn (gz W z) (Icc 0 (T:ℝ)) :=
    (gz_continuousOn hW hK).comp (f := fun u : ℝ => (z, u)) (by fun_prop) fun r hr => ⟨mem_univ _, hr⟩
  have hd : ∀ x : ℂ, ‖x‖ < 1 → HasDerivAt (diskAngleTerm q ρ w)
      (((ρ/Real.sqrt q:ℝ):ℂ)*cis (-w)/(1-x*cis (-w))) x :=
    fun x hx => diskAngleTerm_hasDerivAt_space q ρ w hx
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => angF W q ρ z r w)
    (f' := fun r => angT W q ρ z r w) huv ?_ (fun r hr => ?_) ?_
  · refine Complex.continuous_im.comp_continuousOn fun r hr => ?_
    exact ((hd _ (gz_mem hK z.2 (hsub hr))).continuousAt).comp_continuousWithinAt
      ((hg.mono hsub) r hr)
  · have hr' : r ∈ Ioo 0 (T:ℝ) := ⟨hu.trans_lt hr.1, hr.2.trans_le hv⟩
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
      ((hd _ (gz_mem hK z.2 (Ioo_subset_Icc_self hr'))).comp r (gz_hasDerivAt (hK z.2) hr'))
  · exact (((jcont_angT hW hK q ρ).along (W := fun _ => w) continuousOn_const z).mono
      hsub).intervalIntegrable_of_Icc huv

end IGBlueprint.Lib.N21_1Survivor
