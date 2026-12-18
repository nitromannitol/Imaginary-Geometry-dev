import IGBlueprint.Lib.N30_1ChartLift
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N30_1ShrinkAccess

/-! Removing finitely many compact blocks preserves a retained old
bank at points with positive clearance from the removed set. The
new circular-chart approach first lifts to the unique old access. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve (arcInt)

namespace IGBlueprint.Lib.N30_1RetainedBank

/-- If a small incident physical side is still available after a cut,
the new approach gives a retained access even when other parts of
the cut visit the same physical value on a different side. -/
theorem oneSidedAccess_of_available_subside {c : Curve} {A B P K : Set ℂ}
    {v : ℂ → ℂ} {x : ℂ} (hB : IsComp (A \ K) B)
    (hx : x ∈ frontier P) (hvc : ContinuousWithinAt v P x) (hvB : MapsTo v P B)
    (hfin : c.trace ⊆ pt '' (univ : Set ℂ)) (E : ℂ ≃ₜ ℂ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hsimple : (c.part s t).Simple)
    (hE0 : E 0 = v x)
    (hEbank : E '' (Complex.ofReal '' Ioo (-1) 1) = pt ⁻¹' (c.part s t).openTrace)
    (hEapp : ∀ᶠ z in 𝓝[P] x, v z ∈ E '' (H ∩ D))
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hsmall : E '' (H ∩ ball (0 : ℂ) r) ⊆ A \ K) :
    oneSidedAccess c B P v x := by
  let d := c.part s t
  have hdFin : d.trace ⊆ pt '' (univ : Set ℂ) :=
    (N30_1Subparts.trace_part_subset hs hst.le ht).trans hfin
  obtain ⟨-,hwc,hwi,-,-,hrecord⟩ := N30_1DiskExceptions.planar_record_data hsimple hdFin
  let w := value ∘ d.run
  have hbank : pt ⁻¹' d.openTrace = arcInt w := by
    ext z
    constructor
    · rintro ⟨u,hu,he⟩
      exact ⟨u,hu,by change value (d.run u) = z; rw [he]; rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨u,hu,?_⟩
      obtain ⟨p,-,he⟩ := hdFin (mem_image_of_mem d.run (Ioo_subset_Icc_self hu))
      change d.run u = pt (value (d.run u))
      rw [← he]
      rfl
  have hEbank' := hEbank.trans hbank
  let F := (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).trans E
  have hF0 : F 0 = v x := by change E ((r : ℂ)*0) = _; rw [mul_zero,hE0]
  have hFside : F '' (H ∩ D) = E '' (H ∩ ball (0 : ℂ) r) := by
    calc
      _ = E '' ((fun z : ℂ => (r : ℂ)*z) '' (H ∩ D)) := (image_image E _ _).symm
      _ = _ := by rw [N30_1ShrinkAccess.image_halfDisk_mul hr]
  have hFdiam : MapsTo (F ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) := by
    intro u hu
    rw [← hEbank']
    refine ⟨(r*u : ℝ),⟨r*u,?_,rfl⟩,?_⟩
    · have h := mul_le_mul_of_nonneg_left hu.1 hr.le
      have h' := mul_le_mul_of_nonneg_left hu.2 hr.le
      constructor <;> linarith
    · change E ((r*u : ℝ) : ℂ) = E ((r : ℂ)*(u : ℂ))
      simp
  have hFsub : F '' (H ∩ D) ⊆ A \ K := hFside.symm ▸ hsmall
  have hnear : ∀ᶠ z in 𝓝[P] x, E.symm (v z) ∈ ball (0 : ℂ) r := by
    have hlim := E.symm.continuous.continuousAt.tendsto.comp hvc.tendsto
    rw [← hE0,E.symm_apply_apply] at hlim
    exact hlim.eventually (ball_mem_nhds _ hr)
  have happ : ∀ᶠ z in 𝓝[P] x, v z ∈ F '' (H ∩ D) := by
    rw [hFside]
    filter_upwards [hEapp,hnear] with z hz hz'
    obtain ⟨u,hu,he⟩ := hz
    refine ⟨u,⟨hu.1,?_⟩,he⟩
    rwa [← he,E.symm_apply_apply] at hz'
  have : NeBot (𝓝[P] x) := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hx)
  obtain ⟨z,hz,hzP⟩ := (happ.and self_mem_nhdsWithin).exists
  obtain ⟨q,hq,rfl⟩ := hB
  have hFpre : IsPreconnected (F '' (H ∩ D)) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image F F.continuous.continuousOn
  have hFB : F '' (H ∩ D) ⊆ connectedComponentIn (A \ K) q := by
    rw [connectedComponentIn_eq (hvB hzP)]
    exact hFpre.subset_connectedComponentIn hz hFsub
  have hpart := N30_1ShrinkAccess.oneSidedAccess_of_restricted_bank
    hwc hwi one_pos le_rfl hF0 hFdiam hFB hvc happ hrecord
  exact N30_1Subparts.oneSidedAccess_of_part hs hst ht hsimple hpart


/-- An old one-sided access with positive clearance can be shrunk to a
side contained wholly in the new face, retaining an actual part of the
same original record. The new approach may have a different chart. -/
theorem oneSidedAccess_of_clearance {c : Curve} {A B P O K : Set ℂ}
    {f g v : ℂ → ℂ} {x y : ℂ} (hB : IsComp (A \ K) B)
    (hK : IsClosed K) (hx : x ∈ frontier P) (hvc : ContinuousWithinAt v P x)
    (hvB : MapsTo v P B) (hgO : MapsTo g P O)
    (hEq : EqOn (f ∘ g) v P) (hg : Tendsto g (𝓝[P] x) (𝓝 y))
    (hxy : f y = v x) (hclear : v x ∉ K)
    (hfin : c.trace ⊆ pt '' (univ : Set ℂ)) (hold : oneSidedAccess c A O f y) :
    oneSidedAccess c B P v x := by
  obtain ⟨E,s,t,hs,hst,ht,hsimple,hE0,hEbank,hEside,hEapp⟩ := hold
  have hE0' : E 0 = v x := hE0.trans hxy
  have hEclear : (0 : ℂ) ∈ E ⁻¹' Kᶜ := by
    change E 0 ∉ K
    rwa [hE0']
  obtain ⟨ρ,hρ,hρK⟩ := Metric.isOpen_iff.1
    (hK.isOpen_compl.preimage E.continuous) 0 hEclear
  let r := min ρ 1 / 2
  have hr : 0 < r := div_pos (lt_min hρ one_pos) (by norm_num)
  have hrρ : r ≤ ρ := by dsimp [r]; linarith [min_le_left ρ (1 : ℝ)]
  have hr1 : r < 1 := by dsimp [r]; linarith [min_le_right ρ (1 : ℝ)]
  have hsmall : E '' (H ∩ ball (0 : ℂ) r) ⊆ A \ K := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨hEside (mem_image_of_mem E ⟨hu.1,ball_subset_ball hr1.le hu.2⟩),
      hρK (ball_subset_ball hrρ hu.2)⟩
  have hg' : Tendsto g (𝓝[P] x) (𝓝[O] y) := by
    rw [nhdsWithin]
    exact le_inf hg (le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin hgO)))
  have hEapp' : ∀ᶠ z in 𝓝[P] x, v z ∈ E '' (H ∩ D) := by
    filter_upwards [hg' hEapp,self_mem_nhdsWithin] with z hz hzP
    exact hEq hzP ▸ hz
  exact oneSidedAccess_of_available_subside hB hx hvc hvB hfin E hs hst ht hsimple
    hE0' hEbank hEapp' hr hr1 hsmall

end IGBlueprint.Lib.N30_1RetainedBank
