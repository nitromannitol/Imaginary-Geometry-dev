import IGBlueprint.Lib.N3_2CornerWidth
import IGBlueprint.Lib.N3_2ActualCornerDerivatives
import InteractingSLE.Spec.ZhanGT4.A1EightSeedCongr

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The scalar corner reads precisely its two driver prefixes,
independently of all path continuation and chosen image horizon. -/
theorem intermediate_corner_prefix {W₁ W₂ : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ}
    {S T U : ℝ} {a I b J : ℝ→ℝ}
    (h₁ : OwnData W₁ K φ S a I) (h₂ : OwnData W₂ K φ T b J)
    (hW : EqOn W₁ W₂ (Icc 0 U))
    {s : ℝ} (hs : s∈Icc 0 (min (min S T) U)) (V : ℝ→ℝ) (ζ ζ₀ : ℝ) :
    intermediateCornerAt W₁ I a V φ ζ ζ₀ s=intermediateCornerAt W₂ J b V φ ζ ζ₀ s := by
  have hext := OwnData.ownExt_congr_of_eqOn h₁ h₂ hW hs
  have hfwd := OwnData.fwdMap_img_eq_of_eqOn h₁ h₂ hW hs
  have hdrv := OwnData.imgDrv_clock_eq_of_eqOn h₁ h₂ hW hs
  have himg (c : ℝ) : frzImg I a c s=frzImg J b c s := by unfold frzImg;rw [hfwd,hdrv]
  have himgD (c : ℝ) : frzImgD I a c s=frzImgD J b c s := by unfold frzImgD;rw [hfwd]
  have hlog : frzLogF W₁ I a φ s=frzLogF W₂ J b φ s := by
    unfold frzLogF
    refine intervalIntegral.integral_congr fun u hu=>?_
    rw [uIcc_of_le hs.1] at hu
    have hU : u∈Icc 0 (min (min S T) U) := ⟨hu.1,hu.2.trans hs.2⟩
    unfold frzRate frzA
    rw [OwnData.ownExt_congr_of_eqOn h₁ h₂ hW hU,hW ⟨hu.1,hU.2.trans (min_le_right _ _)⟩]
  unfold intermediateCornerAt frzA
  simp only [hext,himg,himgD,hlog,hW ⟨hs.1,hs.2.trans (min_le_right _ _)⟩]

/-- A single positive global version of the two-time density, read
only from the stopped prefixes at the queried times. On every valid
protected rectangle its value is the genuine scalar density. -/
def canonicalPrefixDensity (k ρ p : ℝ)
    (W₁ W₂ V₁ V₂ P₁ P₂ : ℝ→ℝ) (s t : ℝ) : ℝ :=
  let M := intermediateTwoTimeDensity k ρ p
    (A1Ref.stopDrv W₁ s) (A1Ref.stopDrv W₂ t) V₁ V₂ P₁ P₂ s t
  if 0<M then M else 1

theorem canonicalPrefixDensity_pos (k ρ p : ℝ)
    (W₁ W₂ V₁ V₂ P₁ P₂ : ℝ→ℝ) (s t : ℝ) :
    0<canonicalPrefixDensity k ρ p W₁ W₂ V₁ V₂ P₁ P₂ s t := by
  unfold canonicalPrefixDensity
  split_ifs <;> positivity

theorem canonicalPrefixDensity_axes (k ρ p : ℝ)
    (W₁ W₂ V₁ V₂ P₁ P₂ : ℝ→ℝ) :
    (∀ t,canonicalPrefixDensity k ρ p W₁ W₂ V₁ V₂ P₁ P₂ 0 t=1) ∧
      (∀ s,canonicalPrefixDensity k ρ p W₁ W₂ V₁ V₂ P₁ P₂ s 0=1) := by
  constructor <;> intro t <;> simp [canonicalPrefixDensity,intermediateTwoTimeDensity]

/-- The cross-ratio is strictly in the positive unit interval at a
strictly positive corner, and all physical density factors are positive. -/
theorem corner_cross_pos {c : IntermediateCorner}
    (hAB : c.A<c.B) (hBC : c.B<c.C) (hCO : c.C<c.O) :
    c.cross∈Ioo (0:ℝ) 1 := by
  have h := intermediate_crossRatio_bounds hAB.le hBC hCO.le
  have he : c.cross=((c.B-c.A)*(c.O-c.C))/((c.C-c.A)*(c.O-c.B)) := by
    unfold IntermediateCorner.cross intermediateCross
    rw [show c.A-c.B= -(c.B-c.A) by ring,show c.A-c.C= -(c.C-c.A) by ring]
    ring
  rw [he]
  exact ⟨div_pos (mul_pos (sub_pos.2 hAB) (sub_pos.2 hCO))
    (mul_pos (sub_pos.2 (hAB.trans hBC)) (sub_pos.2 (hBC.trans hCO))),h.2⟩

theorem corner_density_pos {k ρ p r₁ r₂ : ℝ} {c : IntermediateCorner}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hp : 0<p) (hr₁ : 0<r₁) (hr₂ : 0<r₂)
    (hAB : c.A<c.B) (hBC : c.B<c.C) (hCO : c.C<c.O)
    (hA : 0<c.A1) (hB : 0<c.B1) (hC : 0<c.C1) (hO : 0<c.O1) :
    0<cornerDensity k ρ p r₁ r₂ c := by
  have hcross := corner_cross_pos hAB hBC hCO
  have hD : 0<c.det := by unfold IntermediateCorner.det;positivity
  have hN : 0<c.noise := by unfold IntermediateCorner.noise;positivity
  have hV : 0<intermediateV k ρ c.cross :=
    mul_pos (Real.rpow_pos_of_pos hcross.1 _) (intermediateU_pos hk hk4 hρ ⟨hcross.1.le,hcross.2.le⟩)
  unfold cornerDensity intermediateDensity
  positivity

/-- The global prefix read equals the original density on every
strictly positive actual protected rectangle. -/
theorem canonicalPrefixDensity_eq_corner {H₁ H₂ : Set ℂ} {δ p q d Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ P₁ P₂ : ℝ→ℝ}
    (h : OneSeedViewSetup H₁ H₂ δ p q d Tm W₁ W₂ S T)
    {s t k ρ : ℝ} (hs : s∈Ioc 0 S) (ht : t∈Ioc 0 T)
    {w₁ w₂ : ℝ→ℝ} (hw₁ : EqOn w₁ W₁ (Icc 0 s)) (hw₂ : EqOn w₂ W₂ (Icc 0 t))
    (hpos : 0 <
      cornerDensity k ρ p
        (intermediateOneFactor k ρ |W₁ s-V₁ s| |W₁ s-P₁ s| |V₁ s-P₁ s| (deriv (fwdMap W₁ s) p).re)
        (intermediateOneFactor k ρ |W₂ t-V₂ t| |W₂ t-P₂ t| |V₂ t-P₂ t| (deriv (fwdMap W₂ t) 0).re)
        (intermediateCornerAt W₁
          (sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) t)
          (sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) t) V₁ (frzChart W₂ t) (V₂ t) (W₂ t) s)) :
    canonicalPrefixDensity k ρ p w₁ w₂ V₁ V₂ P₁ P₂ s t =
      cornerDensity k ρ p
        (intermediateOneFactor k ρ |W₁ s-V₁ s| |W₁ s-P₁ s| |V₁ s-P₁ s| (deriv (fwdMap W₁ s) p).re)
        (intermediateOneFactor k ρ |W₂ t-V₂ t| |W₂ t-P₂ t| |V₂ t-P₂ t| (deriv (fwdMap W₂ t) 0).re)
        (intermediateCornerAt W₁
          (sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) t)
          (sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) t) V₁ (frzChart W₂ t) (V₂ t) (W₂ t) s) := by
  let w := A1Ref.stopDrv w₁ s
  let v := A1Ref.stopDrv w₂ t
  have he₁ : EqOn w W₁ (Icc 0 s) := (A1Ref.stopDrv_eqOn w₁ s).trans hw₁
  have he₂ : EqOn v W₂ (Icc 0 t) := (A1Ref.stopDrv_eqOn w₂ t).trans hw₂
  have hwc := A1Ref.continuous_stopDrv (h.cont₁.continuousOn.congr hw₁) hs.1.le
  have hvc := A1Ref.continuous_stopDrv (h.cont₂.continuousOn.congr hw₂) ht.1.le
  have hk₁ := QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hwc h.cont₁ hs.1.le he₁
  have hk₂ := QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hvc h.cont₂ ht.1.le he₂
  have hf₁ := fwdMap_eq_of_eqOn_Icc he₁ le_rfl
  have hf₂ := fwdMap_eq_of_eqOn_Icc he₂ le_rfl
  have hφ : frzChart v t=frzChart W₂ t := by
    unfold frzChart;rw [hf₂,he₂ ⟨ht.1.le,le_rfl⟩]
  have hd : Disjoint (closure (fwdHull v t)) (closure (fwdHull w s)) := by
    rw [hk₁,hk₂]
    exact (disjoint_closure_of_le_norm_sub h.pp.sep_pos h.pp.sep).symm.mono
      (closure_mono (((fwdHull_mono).1 ht.2).trans h.K₂))
      (closure_mono (((fwdHull_mono).1 hs.2).trans h.K₁))
  have hown := imgSelD_spec (exists_ownData hwc (by rw [he₁ ⟨le_rfl,hs.1.le⟩];exact h.zero₁)
    hs.1 (isHPHull_fwdHull hvc ht.1.le) (isMapOut_fwdMap_gen hvc ht.1.le) hd)
  rw [hk₂,hφ] at hown
  have hrect := (h.sOwn (Ioc_subset_Icc_self ht)).1
  have hcorner := intermediate_corner_prefix hown hrect he₁
    (show s∈Icc 0 (min (min s S) s) by simp [hs.1.le,hs.2]) V₁ (V₂ t) (W₂ t)
  unfold canonicalPrefixDensity intermediateTwoTimeDensity
  rw [if_neg (not_or.2 ⟨not_le.2 hs.1,not_le.2 ht.1⟩)]
  change (if 0<_ then _ else 1)=_
  rw [hf₁,hf₂,hφ,he₁ ⟨hs.1.le,le_rfl⟩,he₂ ⟨ht.1.le,le_rfl⟩,hcorner,if_pos hpos]

end IGBlueprint.Lib.N3_2
