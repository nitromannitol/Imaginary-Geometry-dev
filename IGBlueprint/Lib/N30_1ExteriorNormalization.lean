import IGBlueprint.Lib.N30_1AffineDiskEmbedding
import InteractingSLE.Foundations.Topology.Schoenflies.Exterior

/-! Normalize the exterior of an arbitrary closed circle to the
punctured unit disk. The missing pole is added to the other closed
cuts, and the inverse agrees locally with a plane homeomorphism. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric

namespace IGBlueprint.Lib.N30_1ExteriorNormalization

open InteractingSLE.Foundations.Schoenflies (invAt)

/-- The scaled inversion, using the total plane equivalence at the
two exchanged exceptional coordinates. -/
def normal (a : ℂ) {R : ℝ} (hR : 0 < R) : ℂ ≃ ℂ :=
  (invAt a).symm.trans (Equiv.mulLeft₀ (R : ℂ) (Complex.ofReal_ne_zero.2 hR.ne'))

theorem normal_apply (a : ℂ) {R : ℝ} (hR : 0 < R) (z : ℂ) :
    normal a hR z = (R : ℂ)*(z-a)⁻¹ := rfl

theorem normal_symm_apply (a : ℂ) {R : ℝ} (hR : 0 < R) (z : ℂ) :
    (normal a hR).symm z = a+(R : ℂ)*z⁻¹ := by
  change a+(((R : ℂ)⁻¹)*z)⁻¹ = _
  simp [mul_comm]

theorem continuousOn_normal (a : ℂ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (normal a hR) {a}ᶜ := by
  have h := InteractingSLE.Foundations.Schoenflies.continuousOn_inv_sub
    (p := a) (S := ({a} : Set ℂ)ᶜ) (by simp)
  exact continuousOn_const.mul h

theorem continuousOn_normal_symm (a : ℂ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (normal a hR).symm {0}ᶜ := by
  simp only [show (⇑(normal a hR).symm) = (fun z : ℂ => a+(R : ℂ)*z⁻¹) from
    funext (normal_symm_apply a hR)]
  exact continuousOn_const.add (continuousOn_const.mul continuousOn_inv₀)

/-- The open exterior of the circle maps precisely onto the disk
with its central pole deleted. -/
theorem image_exterior (a : ℂ) {R : ℝ} (hR : 0 < R) :
    normal a hR '' (closedBall a R)ᶜ = D \ {0} := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    have hzR : R < ‖z-a‖ := by
      simpa only [mem_compl_iff,mem_closedBall,dist_eq_norm,not_le] using hz
    have hz0 : z-a ≠ 0 := norm_pos_iff.1 (hR.trans hzR)
    rw [normal_apply]
    refine ⟨?_ ,?_⟩
    · change (R : ℂ)*(z-a)⁻¹ ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,norm_inv,← div_eq_mul_inv]
      exact (div_lt_one (hR.trans hzR)).2 hzR
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (inv_ne_zero hz0)
  · rintro z ⟨hz,hz0⟩
    refine ⟨(normal a hR).symm z,?_ ,(normal a hR).apply_symm_apply z⟩
    rw [mem_compl_iff,mem_closedBall,dist_eq_norm,normal_symm_apply,add_sub_cancel_left,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,norm_inv,← div_eq_mul_inv,not_le]
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    exact (lt_div_iff₀ hzn).2 (by
      have h := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hR
      rwa [mul_one] at h)

/-- A finite point in the closed exterior maps to a nonzero point of
the closed disk. -/
theorem mapsTo_closed_exterior (a : ℂ) {R : ℝ} (hR : 0 < R) :
    MapsTo (normal a hR) (ball a R)ᶜ (closedBall 0 1 \ {0}) := by
  intro z hz
  have hzR : R ≤ ‖z-a‖ := by simpa only [mem_compl_iff,mem_ball,dist_eq_norm,not_lt] using hz
  have hz0 : z-a ≠ 0 := norm_pos_iff.1 (hR.trans_le hzR)
  rw [normal_apply]
  refine ⟨?_ ,?_⟩
  · rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,norm_inv,← div_eq_mul_inv]
    exact (div_le_one (hR.trans_le hzR)).2 hzR
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (inv_ne_zero hz0)

/-- Adding the inverse pole makes the image of any closed obstacle
closed, even if it is unbounded in the physical plane. -/
theorem isClosed_pole_union_image (a : ℂ) {R : ℝ} (hR : 0 < R)
    {T : Set ℂ} (hT : IsClosed T) : IsClosed ({0} ∪ normal a hR '' T) := by
  rw [← isOpen_compl_iff]
  have he : ({0} ∪ normal a hR '' T)ᶜ = {0}ᶜ ∩ (normal a hR).symm ⁻¹' Tᶜ := by
    ext z
    simp only [compl_union,mem_inter_iff,mem_compl_iff,mem_preimage]
    constructor
    · rintro ⟨hz,h⟩
      exact ⟨hz,fun ht => h ⟨_,ht,(normal a hR).apply_symm_apply z⟩⟩
    · rintro ⟨hz,h⟩
      refine ⟨hz,?_⟩
      rintro ⟨u,hu,he⟩
      have he' := congrArg (normal a hR).symm he
      rw [(normal a hR).symm_apply_apply] at he'
      exact h (he' ▸ hu)
  rw [he]
  exact (continuousOn_normal_symm a hR).isOpen_inter_preimage isOpen_compl_singleton hT.isOpen_compl

/-- The inverse normalization extends ambiently on a small disk
around every nonzero normalized coordinate. -/
theorem exists_local_inverse_extension (a : ℂ) {R : ℝ} (hR : 0 < R)
    {q : ℂ} (hq : q ≠ 0) :
    ∃ W : ℂ ≃ₜ ℂ, ∃ r > 0, EqOn W (normal a hR).symm (ball q r) ∧
      W q = (normal a hR).symm q := by
  let r := ‖q‖/2
  have hr : 0 < r := div_pos (norm_pos_iff.2 hq) (by norm_num)
  have hne (z : ℂ) (hz : z ∈ closedBall q r) : z ≠ 0 := by
    rintro rfl
    have h := mem_closedBall.1 hz
    rw [dist_zero_left] at h
    dsimp [r] at h
    linarith [norm_pos_iff.2 hq]
  have hc := (continuousOn_normal_symm a hR).mono hne
  have hi : InjOn (normal a hR).symm (closedBall q r) := (normal a hR).symm.injective.injOn
  have hd : DifferentiableOn ℂ (normal a hR).symm (ball q r) := by
    intro z hz
    rw [show (⇑(normal a hR).symm) = (fun z : ℂ => a+(R : ℂ)*z⁻¹) from
      funext (normal_symm_apply a hR)]
    exact ((differentiableAt_const a).add ((differentiableAt_const (R : ℂ)).mul
      (differentiableAt_inv (𝕜 := ℂ) (hne z (ball_subset_closedBall hz))))).differentiableWithinAt
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hd (hi.mono ball_subset_closedBall)
  obtain ⟨W,hW⟩ := N30_1AffineDiskEmbedding.exists_homeo_extending_ball hr hc hi ho
  exact ⟨W,r,hr,hW.mono ball_subset_closedBall,hW (mem_closedBall_self hr.le)⟩

/-- A continuous equivalence between two allowed regions transports
their connected components. Continuity is required only on the two
regions, so the exchanged inverse poles do not enter the argument. -/
theorem isComp_image_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S A : Set X} (hA : IsComp S A) (e : X ≃ Y)
    (he : ContinuousOn e S) (hg : ContinuousOn e.symm (e '' S)) :
    IsComp (e '' S) (e '' A) := by
  obtain ⟨z,hz,rfl⟩ := hA
  let A := connectedComponentIn S z
  let B := connectedComponentIn (e '' S) (e z)
  have hA : A ⊆ S := connectedComponentIn_subset _ _
  have hB : B ⊆ e '' S := connectedComponentIn_subset _ _
  have hzB : e z ∈ B := mem_connectedComponentIn (mem_image_of_mem e hz)
  refine ⟨e z,mem_image_of_mem e hz,subset_antisymm ?_ ?_⟩
  · exact (isPreconnected_connectedComponentIn.image e (he.mono hA)).subset_connectedComponentIn
      (mem_image_of_mem e (mem_connectedComponentIn hz)) (image_mono hA)
  · have hback : e.symm '' B ⊆ S := by
      rintro _ ⟨p,hp,rfl⟩
      obtain ⟨q,hq,rfl⟩ := hB hp
      rwa [e.symm_apply_apply]
    have hz' : z ∈ e.symm '' B := ⟨e z,hzB,e.symm_apply_apply z⟩
    have hsub := (isPreconnected_connectedComponentIn.image e.symm (hg.mono hB)).subset_connectedComponentIn hz' hback
    intro p hp
    exact ⟨e.symm p,hsub (mem_image_of_mem e.symm hp),e.apply_symm_apply p⟩

end IGBlueprint.Lib.N30_1ExteriorNormalization
