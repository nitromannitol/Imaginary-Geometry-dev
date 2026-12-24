import IGBlueprint.Lib.N69_3FinJge

/-!
# Node 69.3, `JunctStep`: the mirror image of a chart near infinity

`mrF f`, `mrA θ`: a coordinate map and its argument, reflected. **`FarC.mir`**: the reflected chart is a chart near infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame Tame)
open IGBlueprint.Lib.N43_3Fin (mirror_realPt sigma sigma_H)
open IGBlueprint.Lib.N1_1 (mirror_pt mirror_mirror mirror_pole)
open QuantumZipper (Hbar)

/-- The reflected map. -/
def mrF (f : ℂ → ℂ) (z : ℂ) : ℂ := -star (f (-star z))

/-- The reflected argument. -/
def mrA (θ : ℂ → ℝ) (z : ℂ) : ℝ := -θ (-star z)

theorem sg_sg (z : ℂ) : -star (-star z) = z := by rw [star_neg, star_star, neg_neg]

theorem sg_bar {z : ℂ} (hz : z ∈ Hbar) : -star z ∈ Hbar := by
  have h : 0 ≤ z.im := hz
  show 0 ≤ (-star z).im; simpa using h

theorem sg_norm (z : ℂ) : ‖-star z‖ = ‖z‖ := by rw [norm_neg, norm_star]

theorem sg_real (x : ℝ) : -star (x : ℂ) = ((-x : ℝ) : ℂ) := by
  rw [show star (x : ℂ) = conj (x : ℂ) from rfl, Complex.conj_ofReal]; push_cast; rfl

theorem sg_cont : Continuous fun z : ℂ => -star z := continuous_star.neg

variable {C : SphereMap} {f : ℂ → ℂ} {θ : ℂ → ℝ}

theorem mrF_hol (h : DifferentiableOn ℂ f QuantumZipper.H) : DifferentiableOn ℂ (mrF f) QuantumZipper.H := fun z hz => by
  have h1 : DifferentiableAt ℂ f (-star z) := h.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (sigma_H hz))
  have h2 : DifferentiableAt ℂ (fun w => f (-w)) (conj z) := DifferentiableAt.comp (conj z) (g := f) (f := fun w => -w) h1 differentiableAt_id.neg
  have h3 := h2.conj_conj
  rw [Complex.conj_conj] at h3
  exact h3.neg.differentiableWithinAt

theorem plate_mir (h : Plate f θ) : Plate (mrF f) (mrA θ) where
  cont := (continuous_star.comp_continuousOn (h.cont.comp sg_cont.continuousOn fun _ hz => sg_bar hz)).neg
  hol := mrF_hol h.hol
  inj a ha b hb e := by
    have h1 : f (-star a) = f (-star b) := by
      have := congrArg (fun w => -star w) e
      simpa only [mrF, sg_sg] using this
    have h2 := h.inj (sigma_H ha) (sigma_H hb) h1
    have := congrArg (fun w => -star w) h2
    simpa only [sg_sg] using this
  up z hz := sigma_H (h.up (sigma_H hz))
  far := by
    have h1 : Tendsto (fun z : ℂ => -star z) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ((mem_inf_of_right (mem_principal_self _) : Hbar ∈ _) |> fun h => by filter_upwards [h] with z hz using sg_bar hz)⟩
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp only [sg_norm]
      exact tendsto_norm_cobounded_atTop.mono_left inf_le_left
    refine (h.far.comp h1).congr fun z => ?_
    show ‖f (-star z)‖ = ‖-star (f (-star z))‖
    rw [sg_norm]
  lift := N44_2Fin.lift_mir h.lift

theorem tame_mir {x δ : ℝ} (h : Tame f θ (-x) δ) : Tame (mrF f) (mrA θ) x δ := by
  constructor
  · filter_upwards [(continuous_neg.tendsto x).eventually h.1] with t ht
    show (-star (f (-star (t:ℂ)))).im = 0
    rw [sg_real]; simpa using ht
  · have h1 : Tendsto (fun z : ℂ => -star z) (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝[QuantumZipper.H] ((-x : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using sigma_H hz⟩
      rw [← sg_real]; exact (sg_cont.tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually h.2] with z hz
    show |-θ (-star z)| < δ
    rwa [abs_neg]

theorem farTame_mir {e : Side} (h : FarTame e.opp f θ) : FarTame e (mrF f) (mrA θ) := fun δ hδ => by
  obtain ⟨R, hR⟩ := h δ hδ
  refine ⟨R, fun t ht => tame_mir ?_⟩
  convert hR t ht using 1
  cases e <;> simp [Side.sign, Side.opp]

theorem out_mir {R : ℝ} {p : Sph} (h : p ∈ Out R) : mirror p ∈ Out R := by
  rcases h with rfl | ⟨z, hz, rfl, h1⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, sg_bar hz, mirror_pt z, by rw [show -(star z) = -star z from rfl, sg_norm]; exact h1⟩

/-- **The mirror image of a chart near infinity.** -/
theorem FarC.mir (h : FarC C f θ) : FarC (mirror ∘ C ∘ mirror) (mrF f) (mrA θ) where
  cont := N3_2.continuous_mirror.comp_continuousOn (h.cont.comp N3_2.continuous_mirror.continuousOn N3_2.mapsTo_mirror)
  inf := by show mirror (C (mirror pole)) = pole; rw [mirror_pole, h.inf, mirror_pole]
  eq z hz := by show mirror (C (pt (-star z))) = _; rw [h.eq _ (sg_bar hz)]; rfl
  plate := plate_mir h.plate
  tame e := farTame_mir (h.tame e.opp)
  far := by
    obtain ⟨R, h0, h1, h2⟩ := h.far
    refine ⟨R, h0, fun p hp q hq e => ?_, fun s v hv => ?_⟩
    · have h3 := h1 (out_mir hp) (out_mir hq) (by have := congrArg mirror e; simpa only [Function.comp, mirror_mirror] using this)
      have := congrArg mirror h3
      rwa [mirror_mirror, mirror_mirror] at this
    · have h3 : s.opp.sign * -v = s.sign * v := by cases s <;> simp [Side.sign, Side.opp]
      obtain ⟨y, hy, h4⟩ := h2 s.opp (-v) (by rw [h3]; exact hv)
      refine ⟨-y, ?_, ?_⟩
      · have h5 : 0 < s.opp.sign * y := hy
        show 0 < s.sign * -y
        cases s <;> simpa [Side.sign, Side.opp] using h5
      · show realPt (-y) = mirror (C (mirror (realPt v)))
        rw [mirror_realPt, ← h4, mirror_realPt]
  onto := by
    obtain ⟨M, hM⟩ := h.onto
    refine ⟨M, fun z hz h1 => ?_⟩
    obtain ⟨p, hp, h2⟩ := hM (-star z) (sg_bar hz) (by rw [sg_norm]; exact h1)
    refine ⟨mirror p, N3_2.mapsTo_mirror hp, ?_⟩
    show mirror (C (mirror (mirror p))) = _
    rw [mirror_mirror, h2]
    show pt (-star (-star z)) = _
    rw [sg_sg]

end IGBlueprint.Lib.N69_3Fin
