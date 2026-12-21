import IGBlueprint.Lib.N4_1SlabControlBounds
import IGBlueprint.Lib.N4_1SlabRestrict
import IGBlueprint.Lib.N4_1BoundedStops
import IGBlueprint.Lib.N4_1SlabLaw

/-! Increasing adapted threshold stops suffice for the quantitative
local comparison. Each stopped image evolution has Brownian driving
noise under an equivalent probability. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
open InteractingSLE InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

structure ControlAt (q : ℝ) (b : ι → ℝ) (R : ℝ → ℝ) (β : ℝ≥0 → ℝ)
    (t : ℝ≥0) (M : ℝ) : Prop where
  driver : |p.w t / Real.sqrt q| ≤ M
  brownian : |β t| ≤ M
  velocity : ∀ x ∈ Icc p.left p.right,
    |(chartVelocity (p.f t) (p.w t) x).re / Real.sqrt q| ≤ M
  third : ∀ x ∈ Icc p.left p.right,
    |q * (deriv (deriv (deriv (p.f t))) (x : ℂ)).re / 2| ≤ M
  speed : p.a t^2 ≤ M
  invSpeed : (p.a t^2)⁻¹ ≤ M
  curvature : |p.curvature q t| ≤ M
  innovation : |p.innovation q b t| ≤ M
  capacity : p.s t ≤ M
  remote : |R t| ≤ M
  correction : |p.correction q b R t| ≤ M

variable {p}

theorem ControlAt.mono {q : ℝ} {b : ι → ℝ} {R : ℝ → ℝ} {β : ℝ≥0 → ℝ}
    {t : ℝ≥0} {M N : ℝ} (h : p.ControlAt q b R β t M) (hMN : M ≤ N) :
    p.ControlAt q b R β t N :=
  ⟨h.driver.trans hMN,h.brownian.trans hMN,fun x hx => (h.velocity x hx).trans hMN,
   fun x hx => (h.third x hx).trans hMN,h.speed.trans hMN,h.invSpeed.trans hMN,
   h.curvature.trans hMN,h.innovation.trans hMN,h.capacity.trans hMN,h.remote.trans hMN,h.correction.trans hMN⟩

section
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)} {R : Ω → ℝ → ℝ} {β : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 500000 in
theorem local_system_exhaustion {q : ℝ} (hq : 0 < q) (b : ι → ℝ)
    (hβ : IsFilteredBrownianReal 𝓕 β P) (hβc : ∀ ω, Continuous (β · ω))
    (ha : Observed 𝓕 p R) (hR : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ)))
    {D : ℝ} (hD : 0 ≤ D) (hwidth : ∀ ω, (p ω).right-(p ω).left ≤ D)
    (hside : ∀ ω i, (p ω).sided i)
    (hw : ∀ᵐ ω ∂P, ∀ t ≤ σ ω, (p ω).w t = Real.sqrt q * β t ω +
      ∫ u in (0 : ℝ)..t, (∑ i, b i / ((p ω).w u - (p ω).v u i)) + R ω u)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hXc : ∀ ω, Continuous (X · ω))
    (hXstop : ∀ t ω, X t ω = X (min t (σ ω)) ω)
    {B : ℝ} (hB : ∀ ω, X 0 ω ≤ B)
    (hctrl : ∀ ω t, t ≤ σ ω → (p ω).ControlAt q b (R ω) (β · ω) t (X t ω)) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime 𝓕 fun ω => (τ n ω : WithTop ℝ≥0)) ∧ Monotone τ ∧
      (∀ n ω, τ n ω ≤ σ ω) ∧ (∀ ω, ∀ᶠ n in atTop, τ n ω = σ ω) ∧
      ∀ n, let J := fun ω (t : ℝ≥0) => (p ω).s (cut (τ n ω) t) + ((t : ℝ)-cut (τ n ω) t)
        ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
          ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock J u))
            (hmono : ∀ u v, u ≤ v → ∀ ω, invClock J u ω ≤ invClock J v ω)
            (B : ℝ≥0 → Ω → ℝ),
            IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) B Q ∧
            (∀ ω, Continuous (B · ω)) ∧
            (∀ ω, ∀ u ∈ Icc 0 ((p ω).s (τ n ω)), (p ω).W u =
              (p ω).W 0 + Real.sqrt q * B u.toNNReal ω +
                ∫ v in (0 : ℝ)..u, ∑ i, b i / ((p ω).W v - (p ω).V v i)) ∧
            ∀ ω i, let s := (p ω).s (τ n ω)
                   let V := fun u => (p ω).V u i
                   let W := (p ω).W
                   IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 s ∧
                   (∀ u ∈ Icc 0 s, V u = V 0 + ∫ y in (0 : ℝ)..u, 2/(V y-W y)) ∧
                   ∀ᵐ u : ℝ, u ∈ Icc 0 s → W u ≠ V u := by
  obtain ⟨τ,hτ,hτmono,hτle,hτX,hτend⟩ := exists_exhausting_threshold_stops ha.stop hX hXc hXstop hB
  have hle (n : ℕ) (ω : Ω) := (hτle n ω).1
  refine ⟨τ,hτ,hτmono,hle,hτend,?_⟩
  intro n J
  let M := max 1 (B+(n : ℝ)+1)
  let L := (n : ℝ)+1
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let a := fun ω => (p ω).restrict (hle n ω)
  have ha' : Observed 𝓕 a R := ha.restrict (hτ n) (hle n) hR
  have hR' (ω : Ω) : ContinuousOn (R ω) (Icc 0 (τ n ω : ℝ)) :=
    (hR ω).mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 (hle n ω)))
  have hctrlN (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ n ω) :
      (p ω).ControlAt q b (R ω) (β · ω) t M :=
    (hctrl ω t (ht.trans (hle n ω))).mono ((hτX n ω t ht).trans (le_max_right _ _))
  have hctrlR (ω : Ω) (u : ℝ) (hu : u ∈ Icc 0 (τ n ω : ℝ)) :
      (p ω).ControlAt q b (R ω) (β · ω) u.toNNReal M :=
    hctrlN ω u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
  have hsub (ω : Ω) : Icc 0 (τ n ω : ℝ) ⊆ Icc 0 (σ ω : ℝ) := Icc_subset_Icc_right (NNReal.coe_le_coe.2 (hle n ω))
  obtain ⟨K,hK,hcap,hbounds⟩ := exists_uniform_control_bounds hq hM hL hD b
  have hbound (ω : Ω) : (a ω).Bounds q b (R ω) K M (1/M) := by
    apply hbounds (τ n ω) (a ω) (R ω)
    · dsimp [L]; exact_mod_cast (hτle n ω).2
    · exact hwidth ω
    · exact hR' ω
    · intro i
      rcases hside ω i with e|e
      · exact Or.inl fun u hu => e u (hsub ω hu)
      · exact Or.inr fun u hu => e u (hsub ω hu)
    · intro u hu
      have h := (hctrlR ω u hu).driver
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
    · intro u hu v hv
      have h := (hctrlR ω u hu).velocity ((p ω).w v) ((p ω).driver (hsub ω hv))
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
    · intro u hu x hx
      have h := (hctrlR ω u hu).third x hx
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
    · intro u hu
      have hc := hctrlR ω u hu
      have hp := (p ω).positive u (hsub ω hu)
      have hi : ((p ω).a u^2)⁻¹ ≤ M := by simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using hc.invSpeed
      have hl : 1/M ≤ (p ω).a u^2 := by
        rw [one_div,inv_le_comm₀ hM0 (sq_pos_of_pos hp)]
        exact hi
      exact ⟨hl,by simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using hc.speed⟩
    · intro u hu
      have h := (hctrlR ω u hu).curvature
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
    · intro t ht
      have h := (hctrlN ω t ht).innovation
      unfold innovation at h ⊢
      rw [cut_eq ht]
      rw [cut_eq (ht.trans (hle n ω))] at h
      simpa only [a,restrict,compensator] using h
    · exact (hctrlN ω (τ n ω) le_rfl).capacity
    · intro u hu
      have h := (hctrlR ω u hu).remote
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
    · intro u hu
      have h := (hctrlR ω u hu).correction
      simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
  have hc (ω : Ω) (u : ℝ) (hu : u ∈ Icc 0 (τ n ω : ℝ)) : |(a ω).correction q b (R ω) u| ≤ M := by
    have h := (hctrlR ω u hu).correction
    simpa only [a,restrict,sliceSpeed,curvature,correction,Real.coe_toNNReal _ hu.1] using h
  have hb (t : ℝ≥0) (ω : Ω) : |β (min t (τ n ω)) ω| ≤ M :=
    (hctrlN ω _ (min_le_right _ _)).brownian
  have hcap' (ω : Ω) : M + M*(τ n ω : ℝ) ≤ K := by
    have hT : (τ n ω : ℝ) ≤ L := by dsimp [L]; exact_mod_cast (hτle n ω).2
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hT hM0.le)).trans hcap
  have hw' : ∀ᵐ ω ∂P, ∀ t ≤ τ n ω, (a ω).w t = Real.sqrt q * β t ω +
      ∫ u in (0 : ℝ)..t, (∑ i, b i / ((a ω).w u - (a ω).v u i)) + R ω u :=
    hw.mono fun ω hω t ht => hω t (ht.trans (hle n ω))
  exact local_system hq hK hM0.le (one_div_pos.2 hM0)
    (by rw [div_le_iff₀ hM0,one_mul]; exact hM) hβ hβc ha' hbound hR'
    hM0.le hc hb hcap' hw'

end
end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.local_system_exhaustion
