import IGBlueprint.Lib.N30_1BankChartExtension
import IGBlueprint.Lib.N30_1ShrinkAccess

/-! Transport a regular lifted bank back to the physical plane.
The old chart has an ambient local extension on the closed domain;
its composition with a sufficiently small bank straightening gives
the exact one-sided access of the original recorded traversal. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1ChartBankTransport

/-- A lifted simple bank and its incident side transport through a
local closed-domain extension of the old chart. The physical
parametrization identifies the actual recorded subarc. -/
theorem exists_transported_bank {u w : ℝ → ℂ}
    {O B' B P : Set ℂ} {f g v : ℂ → ℂ} {x y : ℂ}
    (hB'O : B' ⊆ O) (hBmap : MapsTo f B' B)
    (huO : arc u ⊆ closure O) (hw : EqOn (f ∘ u) w (Icc 0 1))
    {W : ℂ ≃ₜ ℂ} {r : ℝ} (hr : 0 < r)
    (hW : EqOn W f (ball y r ∩ closure O)) (hW0 : W y = v x)
    (E : ℂ ≃ₜ ℂ) (hE0 : E 0 = y)
    (hEbank : E '' (Complex.ofReal '' Ioo (-1) 1) ⊆ arcInt u)
    (hEside : E '' (H ∩ D) ⊆ B')
    (hg : Tendsto g (𝓝[P] x) (𝓝 y)) (hEq : EqOn (f ∘ g) v P)
    (hEapp : ∀ᶠ z in 𝓝[P] x, g z ∈ E '' (H ∩ D)) :
    ∃ G : ℂ ≃ₜ ℂ, G 0 = v x ∧
      MapsTo (G ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) ∧
      G '' (H ∩ D) ⊆ B ∧ ∀ᶠ z in 𝓝[P] x, v z ∈ G '' (H ∩ D) := by
  have heBall : (0 : ℂ) ∈ E ⁻¹' ball y r := by
    change E 0 ∈ ball y r
    rw [hE0]
    exact mem_ball_self hr
  obtain ⟨ρ,hρ,hρE⟩ := Metric.isOpen_iff.1
    (isOpen_ball.preimage E.continuous) 0 heBall
  let a := min ρ 1 / 2
  have ha : 0 < a := div_pos (lt_min hρ one_pos) (by norm_num)
  have haρ : a ≤ ρ := by dsimp [a]; linarith [min_le_left ρ (1 : ℝ)]
  have ha1 : a < 1 := by dsimp [a]; linarith [min_le_right ρ (1 : ℝ)]
  let Q := (Homeomorph.mulLeft₀ (a : ℂ) (Complex.ofReal_ne_zero.2 ha.ne')).trans E
  let Z := Q.trans W
  have hQside : Q '' (H ∩ D) = E '' (H ∩ ball (0 : ℂ) a) := by
    calc
      _ = E '' ((fun z : ℂ => (a : ℂ)*z) '' (H ∩ D)) := (image_image E _ _).symm
      _ = _ := by rw [N30_1ShrinkAccess.image_halfDisk_mul ha]
  have hZ0 : Z 0 = v x := by
    change W (E ((a : ℂ)*0)) = _
    rw [mul_zero,hE0,hW0]
  have hZside : Z '' (H ∩ D) ⊆ B := by
    rw [show (Z '' (H ∩ D)) = W '' (Q '' (H ∩ D)) from (image_image W Q _).symm,hQside]
    rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    have hqB := hEside (mem_image_of_mem E ⟨hq.1,ball_subset_ball ha1.le hq.2⟩)
    rw [hW ⟨hρE (ball_subset_ball haρ hq.2),subset_closure (hB'O hqB)⟩]
    exact hBmap hqB
  have hZdiam : MapsTo (Z ∘ Complex.ofReal) (Icc (-1) 1) (arcInt w) := by
    intro t ht
    have hta : a*t ∈ Ioo (-1 : ℝ) 1 := by
      have hl := mul_le_mul_of_nonneg_left ht.1 ha.le
      have hh := mul_le_mul_of_nonneg_left ht.2 ha.le
      constructor <;> linarith
    have htaρ : ((a*t : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      have hl := mul_le_mul_of_nonneg_left ht.1 ha.le
      have hh := mul_le_mul_of_nonneg_left ht.2 ha.le
      have hlt : a < ρ := by dsimp [a]; linarith [min_le_left ρ (1 : ℝ)]
      constructor <;> linarith
    obtain ⟨s,hs,he⟩ := hEbank (mem_image_of_mem E (mem_image_of_mem Complex.ofReal hta))
    have hu := huO (arcInt_subset_arc (show E ((a*t : ℝ) : ℂ) ∈ arcInt u from
      ⟨s,hs,he⟩))
    refine ⟨s,hs,?_⟩
    change w s = W (E ((a : ℂ)*(t : ℂ)))
    rw [← Complex.ofReal_mul,hW ⟨hρE htaρ,hu⟩,← he]
    exact (hw (Ioo_subset_Icc_self hs)).symm
  have hnear : ∀ᶠ z in 𝓝[P] x, E.symm (g z) ∈ ball (0 : ℂ) a := by
    have hlim := E.symm.continuous.continuousAt.tendsto.comp hg
    rw [← hE0,E.symm_apply_apply] at hlim
    exact hlim.eventually (ball_mem_nhds _ ha)
  have happ : ∀ᶠ z in 𝓝[P] x, v z ∈ Z '' (H ∩ D) := by
    rw [show Z '' (H ∩ D) = W '' (Q '' (H ∩ D)) from (image_image W Q _).symm,hQside]
    filter_upwards [hEapp,hnear,self_mem_nhdsWithin] with z hz hz' hzP
    obtain ⟨q,hq,he⟩ := hz
    have hqa : q ∈ ball (0 : ℂ) a := by rwa [← he,E.symm_apply_apply] at hz'
    have hqB := hEside (mem_image_of_mem E hq)
    refine ⟨E q,mem_image_of_mem E ⟨hq.1,hqa⟩,?_⟩
    rw [hW ⟨hρE (ball_subset_ball haρ hqa),subset_closure (hB'O hqB)⟩,he]
    exact hEq hzP
  exact ⟨Z,hZ0,hZdiam,hZside,happ⟩


/-- A lifted simple bank and its incident side transport through a
local closed-domain extension of the old chart. The physical
parametrization identifies the actual recorded subarc. -/
theorem oneSidedAccess_of_lifted_bank {c : Curve} {u w : ℝ → ℂ}
    {O B' B P : Set ℂ} {f g v : ℂ → ℂ} {x y : ℂ}
    (hB'O : B' ⊆ O) (hBmap : MapsTo f B' B)
    (huO : arc u ⊆ closure O) (hw : EqOn (f ∘ u) w (Icc 0 1))
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hrecord : ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
      (c.part s t).Simple ∧ pt ⁻¹' (c.part s t).openTrace = arcInt (N30_1Disk.sub w s t))
    {W : ℂ ≃ₜ ℂ} {r : ℝ} (hr : 0 < r)
    (hW : EqOn W f (ball y r ∩ closure O)) (hW0 : W y = v x)
    (E : ℂ ≃ₜ ℂ) (hE0 : E 0 = y)
    (hEbank : E '' (Complex.ofReal '' Ioo (-1) 1) ⊆ arcInt u)
    (hEside : E '' (H ∩ D) ⊆ B')
    (hg : Tendsto g (𝓝[P] x) (𝓝 y)) (hEq : EqOn (f ∘ g) v P)
    (hEapp : ∀ᶠ z in 𝓝[P] x, g z ∈ E '' (H ∩ D))
    (hvc : ContinuousWithinAt v P x) :
    oneSidedAccess c B P v x := by
  obtain ⟨G,hG0,hGd,hGs,hGapp⟩ := exists_transported_bank hB'O hBmap huO hw hr hW hW0
    E hE0 hEbank hEside hg hEq hEapp
  exact N30_1ShrinkAccess.oneSidedAccess_of_restricted_bank hwc hwi one_pos le_rfl
    hG0 hGd hGs hvc hGapp hrecord

end IGBlueprint.Lib.N30_1ChartBankTransport
