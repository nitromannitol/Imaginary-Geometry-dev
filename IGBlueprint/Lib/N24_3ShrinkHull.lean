import IGBlueprint.Lib.N23_1SmallCaps

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A radial segment to the centre cannot approach a circle
point by more than a factor two in distance from its endpoint. -/
theorem radial_segment_clear {c z : ℂ} (hc : ‖c‖=1) (hz : ‖z‖≤1)
    {a : ℝ} (ha : a∈Icc (0:ℝ) 1) :
    ‖c-z‖≤2*‖c-(a:ℂ)*z‖ := by
  have htriangle := norm_sub_le_norm_sub_add_norm_sub c ((a:ℂ)*z) z
  have hnorm : ‖(a:ℂ)*z-z‖=(1-a)*‖z‖ := by
    rw [show (a:ℂ)*z-z=((a:ℂ)-1)*z by ring,norm_mul,←Complex.ofReal_one,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.2 ha.2),neg_sub]
  have hlow := norm_sub_norm_le c ((a:ℂ)*z)
  rw [hc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1] at hlow
  rw [hnorm] at htriangle
  linarith

/-- A sufficiently short genuine radial Loewner window removes
points only in a shrinking cap around its driving access. The
filled hull is handled by an actual connected radial segment,
not merely by a bound for the tip. -/
theorem radial_hull_small_cap {W : Angle} {t : ℝ≥0}
    (hgen : ∀ u≤t,diskGenerated W u) {δ : ℝ}
    (hδ : 0<δ) (hδ1 : δ<1) (ht : (t:ℝ)<δ^2/64)
    (hw : ∀ u∈Icc (0:ℝ) t,dist (cis (W u.toNNReal)) (cis (W 0))≤δ/4) :
    D\radialDomain W t⊆ball (cis (W 0)) (2*δ) := by
  let c := cis (W 0)
  have hc : ‖c‖=1 := norm_cis _
  have htip (u : ℝ≥0) (hu : u∈Icc 0 t) :
      dist (radialTip W u) c<δ :=
    N23_1.radialTip_small_cap (hgen u hu.2) hδ
      ((NNReal.coe_le_coe.2 hu.2).trans_lt ht)
      (fun v hv=>hw v ⟨hv.1,hv.2.trans (NNReal.coe_le_coe.2 hu.2)⟩)
  intro z hz
  by_contra hnot
  have hzd : 2*δ≤‖c-z‖ := by
    simpa [c,mem_ball,dist_eq_norm,norm_sub_rev] using hnot
  let path : ℝ→ℂ := fun a=>(a:ℂ)*z
  have hpc : Continuous path := Complex.continuous_ofReal.mul continuous_const
  have hpD : path '' Icc (0:ℝ) 1⊆D\radialTip W '' Icc 0 t := by
    rintro _ ⟨a,ha,rfl⟩
    have hzn : ‖z‖<1 := mem_ball_zero_iff.1 hz.1
    refine ⟨?_,?_⟩
    · apply mem_ball_zero_iff.2
      rw [show path a=(a:ℂ)*z from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans_lt hzn
    · rintro ⟨u,hu,he⟩
      have hdist := htip u hu
      rw [he,dist_eq_norm,norm_sub_rev] at hdist
      have hseg := radial_segment_clear hc hzn.le ha
      change ‖c-z‖≤2*‖c-path a‖ at hseg
      linarith
  have hpre := (convex_Icc (0:ℝ) 1).isPreconnected.image path hpc.continuousOn
  have h0 : (0:ℂ)∈path '' Icc (0:ℝ) 1 := ⟨0,⟨le_rfl,zero_le_one⟩,by simp [path]⟩
  have hsub := hpre.subset_connectedComponentIn h0 hpD
  have hz' : z∈path '' Icc (0:ℝ) 1 := ⟨1,⟨zero_le_one,le_rfl⟩,by simp [path]⟩
  apply hz.2
  rw [(hgen t le_rfl).2.2.2.2.2]
  exact hsub hz'

end IGBlueprint.Lib.N24_3
