import IGBlueprint.Lib.KoebeAreaBound
import InteractingSLE.Spec.Sec5.Aux61TwoSReflect
import MoT.S11JDef

/-! # 11-J, reflection in the imaginary axis: the right side from the left side -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology Metric QuantumZipper QuantumZipper.CA QuantumZipper.CA.Uniformizer
open IGBlueprint (Side)
open scoped ComplexConjugate

namespace MoT.S11J

variable {η : ℝ → ℂ}

theorem tendsto_refl_H (z : ℂ) : Tendsto refl (𝓝[H] z) (𝓝[H] (refl z)) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_refl.tendsto z).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ hz => refl_mem_H_iff.2 hz⟩

/-- Limits of the reflected map `refl ∘ f ∘ refl`. -/
theorem tendsto_reflMap {f : ℂ → ℂ} {z w : ℂ} (h : Tendsto f (𝓝[H] (refl z)) (𝓝 (refl w))) :
    Tendsto (fun v => refl (f (refl v))) (𝓝[H] z) (𝓝 w) := by
  have := (continuous_refl.tendsto _).comp (h.comp (tendsto_refl_H z))
  rwa [refl_refl] at this

theorem refl_zero : refl 0 = 0 := by simp [Uniformizer.refl]

theorem refl_real (x : ℝ) : refl (x : ℂ) = ((-x : ℝ) : ℂ) := refl_ofReal x

theorem refl_mem_Hbar' {z : ℂ} (hz : z ∈ Hbar) : refl z ∈ Hbar := by
  show 0 ≤ (refl z).im
  rw [refl_im]; exact hz

theorem continuousOn_reflMap {f : ℂ → ℂ} (h : ContinuousOn f Hbar) : ContinuousOn (fun v => refl (f (refl v))) Hbar :=
  continuous_refl.comp_continuousOn (h.comp continuous_refl.continuousOn fun _ hz => refl_mem_Hbar' hz)

/-- The reflected chart. -/
theorem Chart.refl {D : Set ℂ} {a b : ℝ} {F : ℂ → ℂ} (h : Chart D a b F) :
    Chart (Uniformizer.refl ⁻¹' D) (-a) (-b) (fun v => Uniformizer.refl (F (Uniformizer.refl v))) where
  diff := fun z hz => (differentiableAt_refl_comp_refl
    (h.diff.differentiableAt (isOpen_H.mem_nhds (refl_mem_H_iff.2 hz)))).differentiableWithinAt
  bij := by
    have h1 : BijOn Uniformizer.refl D (Uniformizer.refl ⁻¹' D) :=
      ⟨fun z hz => by rw [mem_preimage, refl_refl]; exact hz, refl_injective.injOn, fun z hz => ⟨_, hz, refl_refl z⟩⟩
    exact h1.comp (h.bij.comp bijOn_refl_H)
  zero := tendsto_reflMap (by rw [refl_zero]; exact h.zero)
  infty := by
    have h1 : Tendsto Uniformizer.refl (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_norm_cobounded_atTop (E := ℂ)
    refine h1.comp (h.infty.comp (tendsto_inf.2 ⟨h1.mono_left inf_le_left, tendsto_principal.2 ?_⟩))
    exact eventually_inf_principal.2 (Eventually.of_forall fun z hz => refl_mem_H_iff.2 hz)
  unit := tendsto_reflMap (by rw [refl_real, refl_real, neg_neg, neg_neg]; exact h.unit)

theorem preimage_right (η : ℝ → ℂ) : refl ⁻¹' rightComponent η = leftComponent (refl ∘ η) := by
  ext z
  rw [mem_preimage, mem_rightComponent_iff, refl_refl]

theorem preimage_slit (η : ℝ → ℂ) (t : ℝ) : refl ⁻¹' (H \ η '' Icc 0 t) = H \ (refl ∘ η) '' Icc 0 t := by
  ext z
  rw [mem_preimage, Set.mem_sdiff, Set.mem_sdiff, refl_mem_H_iff, image_comp]
  refine and_congr Iff.rfl (not_congr ⟨fun h => ⟨_, h, refl_refl z⟩, ?_⟩)
  rintro ⟨w, hw, rfl⟩; rwa [refl_refl]

theorem SlitChart.refl {t p : ℝ} {F : ℂ → ℂ} (h : SlitChart η t .right p F) :
    SlitChart (Uniformizer.refl ∘ η) t .left p (fun v => Uniformizer.refl (F (Uniformizer.refl v))) where
  toChart := by
    have h1 := h.toChart.refl
    rw [preimage_slit] at h1
    simpa [Side.sign] using h1
  ray := fun x hx => by
    obtain ⟨y, hy, h1⟩ := h.ray (-x) (by simpa [Side.sign] using hx)
    refine ⟨-y, by simpa [Side.sign] using hy, tendsto_reflMap ?_⟩
    rw [refl_real, refl_real, neg_neg]; exact h1

theorem extendFrom_refl {F : ℂ → ℂ} {G : ℂ → ℂ} (h : ∀ z ∈ Hbar, Tendsto F (𝓝[H] z) (𝓝 (G z))) :
    EqOn (extendFrom H (fun v => refl (F (refl v)))) (fun v => refl (G (refl v))) Hbar := fun z hz =>
  extendFrom_eq (by rw [Car.closure_H_eq_Hbar]; exact hz)
    (tendsto_reflMap (by rw [refl_refl]; exact h _ (refl_mem_Hbar' hz)))

theorem extendFrom_eqOn {F G : ℂ → ℂ} (h : ∀ z ∈ Hbar, Tendsto F (𝓝[H] z) (𝓝 (G z))) : EqOn (extendFrom H F) G Hbar := fun z hz =>
  extendFrom_eq (by rw [Car.closure_H_eq_Hbar]; exact hz) (h z hz)

theorem refl_mem_cut {U : ℝ} {z : ℂ} : refl z ∈ cutPlane .left U ↔ z ∈ cutPlane .right U := by
  simp only [cutPlane, Side.sign, Uniformizer.refl, mem_ofPred_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg]
  exact or_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

theorem conj_refl (z : ℂ) : conj (refl z) = refl (conj z) := by simp [Uniformizer.refl]

/-- The transition on the right side is the reflected transition of the reflected charts. -/
theorem Transition.refl {U : ℝ} {F Ft ψ G : ℂ → ℂ} (hG : ∀ z ∈ Hbar, Tendsto F (𝓝[H] z) (𝓝 (G z)))
    (h : Transition .left U (fun v => Uniformizer.refl (F (Uniformizer.refl v)))
      (fun v => Uniformizer.refl (Ft (Uniformizer.refl v))) ψ) :
    Transition .right U F Ft (fun v => Uniformizer.refl (ψ (Uniformizer.refl v))) := by
  have hopen : IsOpen (cutPlane .left U) := (isOpen_ne.preimage Complex.continuous_im).union
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))
  have hs : ∀ x : ℝ, -U < Side.right.sign * x → -U < Side.left.sign * (-x) := fun x hx => by
    simp only [Side.sign] at *; linarith
  have hre : ∀ z : ℂ, (Uniformizer.refl z).re = -z.re := fun z => by simp [Uniformizer.refl]
  refine ⟨fun z hz => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (differentiableAt_refl_comp_refl (h.diff.differentiableAt
      (hopen.mem_nhds (refl_mem_cut.2 hz)))).differentiableWithinAt
  · intro a ha b hb hab
    exact refl_injective (h.inj (refl_mem_cut.2 ha) (refl_mem_cut.2 hb) (refl_injective hab))
  · exact fun z hz => refl_mem_H_iff.2 (h.mem _ (refl_mem_H_iff.2 hz))
  · intro z hz
    have h1 := h.comp _ (refl_mem_H_iff.2 hz)
    simp only [refl_refl] at h1
    exact refl_injective h1
  · intro z hz
    show Uniformizer.refl (ψ (Uniformizer.refl (conj z))) = conj (Uniformizer.refl (ψ (Uniformizer.refl z)))
    rw [← conj_refl, h.conj _ (refl_mem_cut.2 hz), conj_refl]
  · intro x hx
    rw [refl_im, refl_real]; exact h.real _ (hs x hx)
  · intro x hx y hy hxy
    show (Uniformizer.refl (ψ (Uniformizer.refl (x : ℂ)))).re < (Uniformizer.refl (ψ (Uniformizer.refl (y : ℂ)))).re
    rw [hre, hre, refl_real, refl_real]
    exact neg_lt_neg (h.mono (hs y hy) (hs x hx) (neg_lt_neg hxy))
  · simp only [refl_zero, h.zero]
  · have h1 := h.unit
    simp only [Side.sign] at h1 ⊢
    rw [refl_real, h1, refl_real, neg_neg]
  · intro x hx
    have h1 := h.bdry (-x) (hs x hx)
    rw [extendFrom_refl hG (Car.ofReal_mem_Hbar _)] at h1
    simp only [refl_real, neg_neg] at h1
    rw [extendFrom_eqOn hG (Car.ofReal_mem_Hbar _)]
    have h2 := tendsto_reflMap (f := fun v => Uniformizer.refl (Ft (Uniformizer.refl v)))
      (z := Uniformizer.refl (ψ ((-x : ℝ) : ℂ))) (w := G x) (by rw [refl_refl]; exact h1)
    simp only [refl_refl] at h2
    rw [refl_real]; exact h2
  · intro h32 z hz
    have h1 := h.bound h32 (Uniformizer.refl z) (by rwa [norm_refl])
    rw [norm_refl] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [← norm_refl (ψ (Uniformizer.refl z) - Uniformizer.refl z)]
    congr 1
    simp only [Uniformizer.refl, map_sub, map_neg, Complex.conj_conj]; ring

end MoT.S11J
