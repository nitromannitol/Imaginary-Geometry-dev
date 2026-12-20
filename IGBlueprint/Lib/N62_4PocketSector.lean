import IGBlueprint.Lib.N62_4Sector
import IGBlueprint.Lib.N62_4LatePocket

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N62_4
open N4_5B N4_5D InteractingSLE.WangWu

/-- The actual compact chart image at the terminal pole contains every
sufficiently far physical point of the closed half-plane. -/
theorem sector_contains_far {E : Set Sph} (hE : E∈𝓝[closure half] pole) :
    ∃ R>0,∀ z : ℂ,0≤z.im → R<‖z‖ → pt z∈E := by
  obtain ⟨V,hV,hVE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hE
  have hpt : Tendsto pt (cocompact ℂ) (𝓝 pole) := by
    have ht := OnePoint.tendsto_coe_infty (X:=ℂ)
    rwa [Filter.coclosedCompact_eq_cocompact] at ht
  obtain ⟨R,hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact (hpt.eventually hV) (0:ℂ)
  refine ⟨max R 1,zero_lt_one.trans_le (le_max_right _ _),fun z hz hfar => hVE ⟨?_,N4_5.pt_mem_closure_half hz⟩⟩
  exact hR (by rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le]; exact (le_max_left _ _).trans_lt hfar)

/-- A finite excursion lying entirely beyond radius R, with both real
ends beyond R on the same ray, has its entire bounded pocket beyond R.
This uses the actual Jordan component, not merely its boundary arc. -/
theorem excursion_pocket_far {c : Curve} {u v a b R : ℝ} (h : Exc c u v a b)
    (hR : 0<R) (s : Side) (ha : R<s.sign*a) (hb : R<s.sign*b)
    (hfar : ∀ t∈Icc u v,R<‖value (c.run t)‖)
    {p : Pocket} (hp : p.ofChord c) (hpdom : points p.dom=jordanIn (J c u v a b)) :
    ∀ z∈points p.dom,R<‖z‖ := by
  have hJfar : Disjoint (J c u v a b) (closedBall (0:ℂ) R) := by
    apply disjoint_left.2
    intro z hz hzB
    rw [mem_closedBall,dist_zero_right] at hzB
    rcases hz with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact (hfar _ (aff_mem h ht)).not_ge hzB
    · have hsig : s.sign*(a+(b-a)*t)>R := by
        rcases le_total (s.sign*a) (s.sign*b) with hle|hle
        · nlinarith [mul_nonneg (sub_nonneg.2 hle) ht.1]
        · nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 ht.2)]
      change ‖((a+(b-a)*t:ℝ):ℂ)‖≤R at hzB
      rw [Complex.norm_real,Real.norm_eq_abs] at hzB
      cases s <;> simp [Side.sign] at hsig <;> linarith [abs_le.1 hzB]
  have hdis := jordan_pocket_outside_ball h hR.le hJfar
  intro z hz
  by_contra! hnorm
  exact disjoint_left.1 hdis (hpdom ▸ hz) (by simpa [mem_closedBall,dist_zero_right] using hnorm)

/-- When its physical interior lies beyond the sector's finite cutoff,
the whole closed actual pocket belongs to the compact chart sector. -/
theorem closed_far_pocket_in_sector {F : SphereMap} {r R : ℝ} {p : Pocket} {c : Curve}
    (hF : ContinuousOn F (pt '' closure (halfDisk r))) (hp : p.ofChord c)
    (hsector : ∀ z : ℂ,0≤z.im → R<‖z‖ → pt z∈F '' (pt '' closure (halfDisk r)))
    (hfar : ∀ z∈points p.dom,R<‖z‖) :
    closure (onSphere p.dom)⊆F '' (pt '' closure (halfDisk r)) := by
  have hc : IsClosed (F '' (pt '' closure (halfDisk r))) := ((compact_base r).image_of_continuousOn hF).isClosed
  apply closure_minimal _ hc
  rintro _ ⟨z,hz,rfl⟩
  have hdom : points p.dom⊆H := by obtain ⟨x,hx,he⟩ := hp.2.2.2.1; rw [he]; exact (connectedComponentIn_subset _ _).trans diff_subset
  exact hsector z (show 0<z.im from hdom hz).le (hfar z hz)

end IGBlueprint.Lib.N62_4
