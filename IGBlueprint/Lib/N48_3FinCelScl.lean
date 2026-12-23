import IGBlueprint.Lib.N48_3FinCelGlu
import IGBlueprint.Lib.ExtWangWuLevelEqui
import IGBlueprint.Lib.N36_2FinScl
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 48.3, the last clause: the scale

`scl`: the chart is composed with a dilation, which depends on the piece only, such that the point `w` has a preimage of modulus one.
`cell_of`: hence `Chd K G ℓ w` gives the last clause `cellG K G ℓ w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical ENNReal

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N36_2Fin.Scl (smul_H)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The data of the chart which depend on the piece only. -/
structure Cht (T : SphereMap) (α : ℂ → ℝ) (U : Set Sph) (w : ℂ) : Prop where
  ext : Extended T half U
  lift : Lift H (localCoord T) α
  off : ∀ p ∉ closure half, T p = lim (⊥ : Filter Sph)
  offα : ∀ z ∉ H, α z = 0
  sub : U ⊆ half
  mem : pt w ∈ U

namespace Cht
variable {T : SphereMap} {α : ℂ → ℝ} {U : Set Sph} {w : ℂ} (h : Cht T α U w)
include h

theorem conf : IsConformalBijection (localCoord T) H (pt ⁻¹' U) := by
  refine N43_5Fin.conf_of_ext ?_
  rw [image_preimage_eq_of_subset fun p hp => by obtain ⟨v, -, e⟩ := h.sub hp; exact ⟨v, e⟩]
  exact h.ext

theorem at_pt {z : ℂ} (hz : z ∈ H) : T (pt z) = pt (localCoord T z) := by
  obtain ⟨v, -, e⟩ := h.sub (h.ext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  show _ = pt (value (T (pt z)))
  rw [← e]; rfl

/-- The preimage of `w`. -/
theorem root : invFunOn (localCoord T) H w ∈ H ∧ localCoord T (invFunOn (localCoord T) H w) = w :=
  ⟨invFunOn_mem (h.conf.2.surjOn h.mem), invFunOn_eq (h.conf.2.surjOn h.mem)⟩

theorem pos : 0 < ‖invFunOn (localCoord T) H w‖ := norm_pos_iff.2 (N43_5Fin.ne_zero_of_H h.root.1)

/-- The chart in another scale. -/
theorem dil {s : ℝ} (hs : 0 < s) : Cht (T ∘ dilation s) (fun z => α (s * z)) U w := by
  have hb := N36_2Fin.Scl.bij_scale hs
  have h1 : BijOn (dilation s) half half := by
    refine ⟨?_, fun p hp q hq e => ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hb.2.mapsTo hz, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := hp
      obtain ⟨v, hv, rfl⟩ := hq
      exact congrArg pt (hb.2.injOn hz hv (OnePoint.coe_injective e))
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v, hv, e⟩ := hb.2.surjOn hz
      exact ⟨pt v, ⟨v, hv, rfl⟩, congrArg pt e⟩
  have hc : Continuous (dilation s) := ExtWangWuLevel.continuous_dilation' hs
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := h.ext
  refine ⟨⟨⟨a1, a2, a3.comp h1, a4.comp hc.continuousOn h1.mapsTo, fun z hz hp => ?_⟩, a6.comp hc.continuousOn (N47_2FinLaw.dil_half hs)⟩, ⟨?_, fun z hz => ?_⟩,
    fun p hp => h.off _ fun h2 => hp ?_, fun z hz => h.offα _ fun h2 => hz ?_, h.sub, h.mem⟩
  · have h2 := a5 (s * z) (h1.mapsTo hz) hp
    exact DifferentiableAt.comp z (f := fun z : ℂ => (s : ℂ) * z) (g := localCoord T) h2 ((differentiableAt_const _).mul differentiableAt_id)
  · exact h.lift.1.comp hb.1.continuousOn hb.2.mapsTo
  · obtain ⟨b1, b2⟩ := h.lift.2 _ (hb.2.mapsTo hz)
    have e : deriv (localCoord (T ∘ dilation s)) z = (s : ℂ) * deriv (localCoord T) (s * z) := deriv_comp_mul_left (s : ℂ) (localCoord T) z
    refine ⟨?_, ?_⟩
    · rw [e]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') b1
    · rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      push_cast
      rw [mul_assoc, ← b2]
  · have h3 := N47_2FinLaw.dil_half (inv_pos.2 hs) h2
    induction p using OnePoint.rec with
    | infty => exact h3
    | coe v =>
      have : dilation s⁻¹ (dilation s (pt v)) = pt v := by
        show pt (((s⁻¹ : ℝ) : ℂ) * ((s : ℂ) * v)) = pt v
        push_cast; rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hs.ne')]
      have h4 : dilation s⁻¹ (dilation s (pt v)) ∈ closure half := h3
      rw [this] at h4; exact h4
  · have h3 := smul_H (inv_pos.2 hs) h2
    push_cast at h3
    rwa [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hs.ne')] at h3

/-- The preimage of modulus one. -/
theorem unit {s : ℝ} (hs : s = ‖invFunOn (localCoord T) H w‖) : ∃ t ∈ H, ‖t‖ = 1 ∧ (T ∘ dilation s) (pt t) = pt w := by
  have h0 := h.pos
  rw [← hs] at h0
  refine ⟨((s⁻¹ : ℝ) : ℂ) * invFunOn (localCoord T) H w, smul_H (inv_pos.2 h0) h.root.1, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h0).le, ← hs, inv_mul_cancel₀ h0.ne']
  · show T (pt ((s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * _))) = _
    push_cast
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 h0.ne'), h.at_pt h.root.1, h.root.2]

end Cht

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
/-- **The scale is a function of the piece, and so is the chart in this scale.** -/
theorem scl {ν : Measure Curve} [IsFiniteMeasure ν] {f : Curve → SphereMap} {α : Curve → ℂ → ℝ} (hf : Measurable f) (hα : Measurable α) {U : Curve → Set Sph}
    {w : ℂ} (h : ∀ᵐ c ∂ν, Cht (f c) (α c) (U c) w) : ∃ (σ : Curve → ℝ) (φ : Curve → SphereMap) (χ : Curve → ℂ → ℝ), Measurable σ ∧ (∀ c, 0 < σ c) ∧
      Measurable φ ∧ Measurable χ ∧ ∀ᵐ c ∂ν, σ c = ‖invFunOn (localCoord (f c)) H w‖ ∧ φ c = f c ∘ dilation (σ c) ∧ χ c = fun z => α c (σ c * z) := by
  have mv : Measurable value := N1_1.measurable_value
  have hl : ∀ z, Measurable fun c => localCoord (f c) z := fun z => mv.comp (measurable_pi_iff.1 hf (pt z))
  have hs := (rnd_inv (F := fun c => localCoord (f c)) (V := fun c => pt ⁻¹' U c) (y := fun _ => w) (fun z _ => (hl z).aemeasurable) aemeasurable_const
    (h.mono fun c h => h.mem) (h.mono fun c h => h.conf)).norm
  let σ : Curve → ℝ := fun c => if 0 < hs.mk _ c then hs.mk _ c else 1
  have σm : Measurable σ := Measurable.ite (measurableSet_lt measurable_const hs.measurable_mk) hs.measurable_mk measurable_const
  have σp : ∀ c, 0 < σ c := fun c => by
    by_cases h1 : 0 < hs.mk _ c
    · show 0 < ite _ _ _; rwa [ite_eq_left h1]
    · show 0 < ite _ _ _; rw [ite_eq_right h1]; exact one_pos
  have σe : ∀ᵐ c ∂ν, σ c = ‖invFunOn (localCoord (f c)) H w‖ := by
    filter_upwards [h, hs.ae_eq_mk] with c h1 h2
    have h3 : 0 < hs.mk _ c := by rw [← h2]; exact h1.pos
    show ite _ _ _ = _
    rw [ite_eq_left h3, ← h2]
  have hd := h.mono fun c h1 => h1.dil (σp c)
  have σz : ∀ z ∈ H, AEMeasurable (fun c => (σ c : ℂ) * z) ν := fun z _ => ((Complex.measurable_ofReal.comp σm).mul_const z).aemeasurable
  obtain ⟨Z, z1, z2, z3⟩ := (TopologicalSpace.IsSeparable.of_separableSpace H).exists_countable_dense_subset
  have i2 : PolishSpace Sph := inferInstance
  have hrec : ∀ {X : Type} [MeasurableSpace X] {g : Curve → X}, AEMeasurable g ν → Recovers ν id g := fun hg =>
    ⟨aemeasurable_id, hg.mk _, hg.measurable_mk, hg.ae_eq_mk.mono fun c h => h.symm⟩
  obtain ⟨φ, p1, p2, p3⟩ := rec_fun (P := ν) (ψ := fun c => f c ∘ dilation (σ c)) (S := closure half) (D := pt '' Z) (f := id)
    ((image_mono z1).trans subset_closure) (z2.image _) (closure_minimal (by
      rintro _ ⟨w, hw, rfl⟩
      exact map_mem_closure OnePoint.continuous_coe (z3 hw) fun v hv => ⟨v, hv, rfl⟩) isClosed_closure)
    (hd.mono fun c h => h.ext.2) (by
      rintro _ ⟨z, hz, rfl⟩
      refine hrec ((OnePoint.continuous_coe.measurable.comp_aemeasurable (rnd_val (F := fun c => localCoord (f c)) (p := fun c => (σ c : ℂ) * z)
        (fun v _ => (hl v).aemeasurable) (σz z (z1 hz)) (ae_of_all _ fun c => smul_H (σp c) (z1 hz)) (h.mono fun c h => h.conf.1.continuousOn))).congr
        (h.mono fun c h => (h.at_pt (smul_H (σp c) (z1 hz))).symm))) (lim (⊥ : Filter Sph))
  obtain ⟨χ, s1, s2, s3⟩ := rec_fun (P := ν) (ψ := fun c z => α c (σ c * z)) (S := H) (D := Z) (f := id) z1 z2 z3 (hd.mono fun c h => h.lift.1)
    (fun z hz => hrec (rnd_val (F := α) (p := fun c => (σ c : ℂ) * z) (fun v _ => (measurable_pi_iff.1 hα v).aemeasurable) (σz z (z1 hz))
      (ae_of_all _ fun c => smul_H (σp c) (z1 hz)) (h.mono fun c h => h.lift.1))) 0
  refine ⟨σ, φ, χ, σm, σp, measurable_pi_iff.2 p1, measurable_pi_iff.2 s1, ?_⟩
  filter_upwards [σe, p3, s3, hd] with c h1 h2 h3 h4
  refine ⟨h1, funext fun p => ?_, funext fun z => ?_⟩
  · by_cases hp : p ∈ closure half
    · exact h2 p hp
    · rw [p2 _ p hp]; exact (h4.off p hp).symm
  · by_cases hz : z ∈ H
    · exact h3 z hz
    · rw [s2 _ z hz]; exact (h4.offα z hz).symm

end IGBlueprint.Lib.N48_3Fin
