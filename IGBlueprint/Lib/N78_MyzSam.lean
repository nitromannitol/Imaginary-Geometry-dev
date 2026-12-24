import IGBlueprint.Lib.N78_MyzTxt
import IGBlueprint.Lib.N43_3FinRstMap
import IGBlueprint.Lib.N79_1RulGro
import IGBlueprint.Lib.N78_MygVal

/-!
# Node 78.1, `WordStepT`: two harmonic functions with the same limits

`coord_facts`: the coordinate of a chart of a component. `same_mean`: if `g ∘ F - χ a` has the limits of the heights of `v` at all real points except finitely many and grows
slowly, then it is the mean of `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myz
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N26_2 (chartBound)
open IGBlueprint.Lib.N43_5Fin (ivt ivt_mem)

variable {T : Set ℂ} {F : SphereMap} {z₀ : ℂ}

/-- The coordinate of a chart of a component is a univalent map onto it. -/
theorem coord_facts (hF : Extended F half (pt '' connectedComponentIn (H \ T) z₀)) :
    DifferentiableOn ℂ (localCoord F) H ∧ InjOn (localCoord F) H ∧ localCoord F '' H = connectedComponentIn (H \ T) z₀ := by
  obtain ⟨⟨-, -, hb, -, hd⟩, -⟩ := hF
  have hv : ∀ z ∈ H, ∃ w ∈ connectedComponentIn (H \ T) z₀, F (pt z) = pt w := fun z hz => by
    obtain ⟨w, hw, e⟩ := hb.mapsTo (⟨z, hz, rfl⟩ : pt z ∈ half); exact ⟨w, hw, e.symm⟩
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, ?_⟩
  · obtain ⟨w, -, e⟩ := hv z hz
    exact (hd z ⟨z, hz, rfl⟩ (by rw [e]; exact OnePoint.coe_ne_infty w)).differentiableWithinAt
  · obtain ⟨a, -, ea⟩ := hv z hz
    obtain ⟨b, -, eb⟩ := hv w hw
    have h1 : a = b := by
      have : value (F (pt z)) = value (F (pt w)) := e
      rw [ea, eb] at this; exact this
    exact OnePoint.coe_injective (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (ea.trans ((congrArg pt h1).trans eb.symm)))
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨a, ha, ea⟩ := hv z hz
      rwa [show localCoord F z = a by show value (F (pt z)) = a; rw [ea]; rfl]
    · intro hw
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (mem_image_of_mem pt hw)
      exact ⟨z, hz, by show value (F (pt z)) = w; rw [e]; rfl⟩

/-- A bound in all half discs about 0 is a bound about every real point. -/
theorem bound_shift {f : ℂ → ℝ} (h : ∀ s, chartBound f s) (x : ℝ) : chartBound (fun w => f (w + x)) 1 := fun u hu => by
  obtain ⟨C, hC, h1⟩ := h (|x| + 2) (|x| + 1) ⟨by positivity, by linarith⟩
  refine ⟨C, hC, fun z hz => ?_⟩
  have h2 : (z + x : ℂ).im = z.im := by simp
  have h3 := h1 (z + x) ⟨show 0 < (z + x : ℂ).im by rw [h2]; exact hz.1, by
    rw [mem_ball_zero_iff]
    have h4 : ‖z‖ < u := mem_ball_zero_iff.1 hz.2
    have h5 := norm_add_le z (x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h5
    linarith [hu.2]⟩
  rwa [h2] at h3

/-- **Equality from the limits.** -/
theorem same_mean {q : ℝ} {v : Word} {g a : ℂ → ℝ} (hF : Extended F half (pt '' connectedComponentIn (H \ T) z₀)) (ha : Lift H (localCoord F) a)
    (hg : Harmonic (H \ T) g) (h1 : ∀ s, chartBound (fun z => g (localCoord F z)) s) (h2 : ∀ s, chartBound (fun z => g (localCoord F (ivt z))) s)
    {E : Finset ℝ} (hl : ∀ x : ℝ, x ∉ E → Reach q g F a x (v.heights q x)) : ∀ z ∈ H, v.mean q z = g (localCoord F z) - chi q * a z := by
  obtain ⟨hd, hi, him⟩ := coord_facts hF
  obtain ⟨mh, ⟨C, hC⟩, ml⟩ := N37_3.mean_spec q v
  have hs : N79_1Rul.Gro.Slow fun z => (v.mean q z + (-1) * g (localCoord F z)) + chi q * a z :=
    ((N79_1Rul.Gro.slow_bdd hC).add (N79_1Rul.Gro.Slow.smul (fun r => ⟨h1 r, h2 r⟩) (-1))).add ((N79_1Rul.Gro.slow_turn hd hi ha).smul (chi q))
  have hh : Harmonic H fun z => (v.mean q z + (-1) * g (localCoord F z)) + chi q * a z := by
    have e1 : Harmonic H fun z => g (localCoord F z) := fun z hz => by
      have : localCoord F z ∈ connectedComponentIn (H \ T) z₀ := him ▸ mem_image_of_mem _ hz
      exact N4_1.harmonicAt_comp (hg _ (connectedComponentIn_subset _ _ this)) (hd.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
    exact fun z hz => ((mh z hz).add ((e1 z hz).const_smul (c := (-1 : ℝ)))).add ((N43_3Fin.Rst.lift_harm hd ha z hz).const_smul (c := chi q))
  have key := N43_5Fin.vanish hh ((E ∪ v.breaks).finite_toSet) (fun x hx => ?_) (fun x => ⟨1, one_pos, bound_shift (fun s => (hs s).1) x⟩)
    ⟨1, one_pos, (hs 1).2⟩
  · intro z hz
    have := key z hz
    linarith
  · simp only [Finset.coe_union, mem_union, Finset.mem_coe, not_or] at hx
    have e1 := ml x fun h => hx.2 (N78_Myg.marks_iff.2 h)
    have e2 := (e1.sub (hl x hx.1))
    rw [sub_self] at e2
    exact e2.congr fun z => by ring

end IGBlueprint.Lib.N78_Myz
