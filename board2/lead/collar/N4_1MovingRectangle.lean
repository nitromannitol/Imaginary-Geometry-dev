import IGBlueprint.Lib.N4_1MovingReflection
import IGBlueprint.Lib.N4_1ReflectionRectangle

/-! The actual moving map-out reflects over an entire common convex
rectangle, locally in time, with joint derivatives. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem realRectangle_convex (l r δ : ℝ) : Convex ℝ (realRectangle l r δ) := by
  have he : realRectangle l r δ = reLm ⁻¹' Ioo l r ∩ imLm ⁻¹' Ioo (-δ) δ := by
    ext z
    change (z.re ∈ Ioo l r ∧ |z.im| < δ) ↔ (z.re ∈ Ioo l r ∧ z.im ∈ Ioo (-δ) δ)
    simp only [abs_lt,mem_Ioo]
  rw [he]
  exact ((convex_Ioo l r).linear_preimage reLm).inter ((convex_Ioo (-δ) δ).linear_preimage imLm)

theorem moving_reflection_rectangle {W V : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hV : Continuous V) {T : ℝ} {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint (closure K) (closure (fwdHull W T))) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 T))
    (hspos : ∀ t ∈ Icc 0 T, 0 ≤ s t)
    (hhull : ∀ t ∈ Icc 0 T, fwdHull V (s t) = φ '' fwdHull W t)
    (heq : ∀ t ∈ Icc 0 T, ∀ z ∈ H \ (K ∪ fwdHull W t),
      gmap V (s t) (φ z) = mapOut (obstacle W K t) (gmap W t z))
    {J : Set ℝ} (hJ : J ⊆ Icc 0 T) (hJc : IsCompact J) {l r δ : ℝ} (hδ : 0 < δ)
    (hO : ∀ x ∈ Ioo l r, ∀ t ∈ J, Disjoint (ball (x : ℂ) (2*δ)) (obstacle W K t)) :
    let O := realRectangle l r δ
    let F := fun t => reflectMapOut (mapOut (obstacle W K t))
    (∀ t ∈ J, DifferentiableOn ℂ (F t) O ∧ InjOn (F t) O) ∧
      ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (F p.1)) p.2) (J ×ˢ O) := by
  intro O F
  have hE : ∀ t ∈ J, IsHPHull (obstacle W K t) := by
    intro t ht
    have ht' := hJ ht
    exact (ConformalImageFull.gmap_isMapOut hW hW0 ht'.1).isHPHull_image_of_disjoint_closure
      (isHPHull_fwdHull hW ht'.1) hK (hd.mono_right (closure_mono (QuantumZipper.fwdHull_mono.1 ht'.2))).symm
  have hF : ∀ t ∈ J, DifferentiableOn ℂ (F t) O ∧ InjOn (F t) O := fun t ht => by
    obtain ⟨hhol,hinj,-⟩ := reflectMapOut_rectangle (hE t ht) (isMapOut_mapOut (hE t ht)) hδ (fun x hx => hO x hx t ht)
    exact ⟨hhol,hinj⟩
  have hcont : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have hb : z ∈ ball (z.re : ℂ) ((2*δ)/2) := by
      rw [mem_ball,dist_eq_norm,show z-(z.re : ℂ) = (z.im : ℂ)*I by apply Complex.ext <;> simp,
        norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      linarith [hz.2]
    have h := moving_reflection_on_disc hW hW0 hV hK hφ hd hs hspos hhull heq hJ hJc
      (show 0 < 2*δ by positivity) (hO z.re hz.1)
    refine (h.2.2.1 (t,z) ⟨ht,hb⟩).mono_of_mem_nhdsWithin ?_
    have hb' : ∀ᶠ q : ℝ × ℂ in 𝓝[J ×ˢ O] (t,z), q.2 ∈ ball (z.re : ℂ) ((2*δ)/2) :=
      ((continuous_snd.tendsto (t,z)).eventually (isOpen_ball.mem_nhds hb)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hb',self_mem_nhdsWithin] with q hq hq'
    exact ⟨hq'.1,hq⟩
  exact ⟨hF,hcont,continuousOn_deriv_family hJc (realRectangle_isOpen _ _ _) (fun t ht => (hF t ht).1) hcont,
    continuousOn_second_deriv_family hJc (realRectangle_isOpen _ _ _) (fun t ht => (hF t ht).1) hcont⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.realRectangle_convex
#print axioms IGBlueprint.Lib.N4_1.moving_reflection_rectangle
