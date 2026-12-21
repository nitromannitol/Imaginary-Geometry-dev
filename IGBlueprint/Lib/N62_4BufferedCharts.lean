import IGBlueprint.Lib.N62_4BufferedDomain
import IGBlueprint.Lib.N62_4SymmetricDisk
import IGBlueprint.Lib.N62_4NormalizedLog
import IGBlueprint.Lib.N4_6ReceivingPiece
import IGBlueprint.Lib.N4_1Mean

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open InteractingSLE SupercriticalConformalCovariance

/-- A symmetric full retained compact piece has two normalized
mark-free disk parametrizations inside an actual reflected transition.
The piece is enclosed by a strictly smaller disk in the first chart. -/
theorem exists_buffered_charts {K U : Set ℂ}
    (hK : IsCompact K) (hKc : IsPreconnected K) (hK0 : (0:ℂ)∈K)
    (hKfull : IsPreconnected Kᶜ) (hKs : MapsTo conj K K)
    (hU : IsOpen U) (hKU : K⊆U)
    {G : ℂ→ℂ} (hGd : DifferentiableOn ℂ G U) (hGi : InjOn G U)
    (hG0 : G 0=0) (hGp : 0<deriv G 0) (hGs : ∀ z∈U,G (conj z)=conj (G z))
    {w₁ w₂ : Word}
    (hm₁ : ∀ y∈w₁.marks,(y:ℂ)∈K → y=0)
    (hm₂ : ∀ y∈w₂.marks,(y:ℂ)∈G '' K → y=0) :
    ∃ L₁ L₂ : ℂ→ℂ,∃ r : ℝ,0≤r ∧ r<1 ∧ K⊆L₁ '' closedBall 0 r ∧
      MapsTo L₁ (ball 0 1) U ∧ EqOn L₂ (G ∘ L₁) (ball 0 1) ∧
      DifferentiableOn ℂ L₁ (ball 0 1) ∧ DifferentiableOn ℂ L₂ (ball 0 1) ∧
      InjOn L₁ (ball 0 1) ∧ InjOn L₂ (ball 0 1) ∧
      L₁ 0=0 ∧ L₂ 0=0 ∧ 0<deriv L₁ 0 ∧ 0<deriv L₂ 0 ∧
      (∀ z∈ball (0:ℂ) 1,L₁ (conj z)=conj (L₁ z)) ∧
      (∀ z∈ball (0:ℂ) 1,L₂ (conj z)=conj (L₂ z)) ∧
      (∀ s,∀ y∈w₁.sites s,∀ u∈Ioo (-1:ℝ) 1,y=(L₁ u).re → y=0) ∧
      (∀ s,∀ y∈w₂.sites s,∀ u∈Ioo (-1:ℝ) 1,y=(L₂ u).re → y=0) := by
  let M₁ := ofReal '' (w₁.marks\{0})
  let M₂ := ofReal '' (w₂.marks\{0})
  have hM₁ : IsClosed M₁ := (((N4_1.marks_finite w₁).sdiff).image _).isClosed
  have hM₂ : IsClosed M₂ := (((N4_1.marks_finite w₂).sdiff).image _).isClosed
  let O := (U∩G⁻¹' M₂ᶜ)∩M₁ᶜ
  have hO : IsOpen O := (hGd.continuousOn.isOpen_inter_preimage hU hM₂.isOpen_compl).inter hM₁.isOpen_compl
  have hKO : K⊆O := by
    intro z hz
    refine ⟨⟨hKU hz,?_⟩,?_⟩
    · rintro ⟨y,hy,he⟩
      exact hy.2 (hm₂ y hy.1 ⟨z,hz,he.symm⟩)
    · rintro ⟨y,hy,rfl⟩
      exact hy.2 (hm₁ y hy.1 hz)
  obtain ⟨V,hVo,hVc,hVsc,hVne,hKV,hVO,hVs⟩ :=
    exists_buffered_domain hK hKc hK0 hKfull hKs hO hKO
  obtain ⟨L,hLb,hLd,hL0,hLp,hLs⟩ := symmetric_disk hVo hVc.isPreconnected hVsc hVne (hKV hK0) hVs
  have hLU : MapsTo L (ball 0 1) U := hLb.1.mono_right (hVO.trans (inter_subset_left.trans inter_subset_left))
  let B := G ∘ L
  have hBd : DifferentiableOn ℂ B (ball 0 1) := hGd.comp hLd hLU
  have hBi : InjOn B (ball 0 1) := hGi.comp hLb.2.1 hLU
  have hB0 : B 0=0 := by change G (L 0)=0; rw [hL0,hG0]
  have hBp : 0<deriv B 0 := by
    have hG := (hGd.differentiableAt (hU.mem_nhds (hKU hK0))).hasDerivAt
    have hL := (hLd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hh := ((hL0.symm ▸ hG).comp 0 hL).deriv
    rw [hL0] at hh
    change 0<deriv (G ∘ L) 0
    rw [hh]
    exact mul_pos hGp hLp
  have hBs (z : ℂ) (hz : z∈ball (0:ℂ) 1) : B (conj z)=conj (B z) := by
    change G (L (conj z))=conj (G (L z))
    rw [hLs z hz,hGs _ (hLU hz)]
  let I := Function.invFunOn L (ball 0 1)
  have hI := isConformalBijection_invFunOn isOpen_ball
    (show IsConformalBijection L (ball 0 1) V from ⟨hLd,hLb⟩)
  have hIK : IsCompact (I '' K) := hK.image_of_continuousOn (hI.1.continuousOn.mono hKV)
  have hIKB : I '' K⊆ball (0:ℂ) 1 := fun z ⟨y,hy,he⟩=>he ▸ hI.2.1 (hKV hy)
  obtain ⟨p,hp,hmax⟩ := hIK.exists_isMaxOn ⟨I 0,⟨0,hK0,rfl⟩⟩ continuous_norm.continuousOn
  let r := ‖p‖
  have hr : r<1 := mem_ball_zero_iff.mp (hIKB hp)
  have hcover : K⊆L '' closedBall (0:ℂ) r := by
    intro z hz
    refine ⟨I z,mem_closedBall_zero_iff.mpr (hmax (mem_image_of_mem I hz)),?_⟩
    exact hLb.2.2.rightInvOn_invFunOn (hKV hz)
  refine ⟨L,B,r,norm_nonneg _,hr,hcover,hLU,fun _ _=>rfl,hLd,hBd,hLb.2.1,hBi,hL0,hB0,hLp,hBp,hLs,hBs,?_,?_⟩
  · intro s y hy u hu he
    have huB : (u:ℂ)∈ball 0 1 := by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt]; exact hu
    have hreal : L u=(y:ℂ) := Complex.ext he.symm (by
      have hh := hLs u huB
      rw [conj_ofReal] at hh
      simp [conj_eq_iff_im.mp hh.symm])
    have hClear := (hVO (hLb.1 huB)).2
    by_contra hn
    exact hClear ⟨y,⟨N4_6ReceivingPiece.site_mem_marks hy,hn⟩,hreal.symm⟩
  · intro s y hy u hu he
    have huB : (u:ℂ)∈ball 0 1 := by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt]; exact hu
    have hreal : B u=(y:ℂ) := Complex.ext he.symm (by
      have hh := hBs u huB
      rw [conj_ofReal] at hh
      simp [conj_eq_iff_im.mp hh.symm])
    have hClear := (hVO (hLb.1 huB)).1.2
    by_contra hn
    exact hClear ⟨y,⟨N4_6ReceivingPiece.site_mem_marks hy,hn⟩,hreal.symm⟩

end IGBlueprint.Lib.N62_4
