import IGBlueprint.Lib.PrintedP11BounceMeet
import IGBlueprint.Lib.PrintedP11BounceDet
import IGBlueprint.Lib.PrintedP11BounceLog
import IGBlueprint.Lib.PrintedP11Transfer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_1Fin IGBlueprint.Lib.P11Bounce

/-- **Two lines from the singularity bounce at every contact**, given the facts at the contacts of
two such lines in the plane. No crossing, no common incoming and no common outgoing piece. -/
theorem singular_start_bounce_of_plane (b : Background) (p : Seed) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (h₀ : 0 ∈ points b.U) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray)
    (hl : HasLawOn P h b.law) (hr : ∀ i, RaySample b p P 0 (θ i) h (fun x => γ x i))
    (hθ : ∀ n : ℤ, θ 1 - θ 0 ≠ n * (p.r / p.σ)) (hplane : PlaneFacts p) :
    ∀ᵐ x ∂P, ∀ m : ℤ,
      let a := Passage.fromRay b.U 0 (γ x 0) p (θ 0) m
      let c := Passage.fromRay b.U 0 (γ x 1) p (θ 1)
      ∀ s ∈ a.I, ∀ t ∈ c.I,
        deck m (Ray.logPath (around b.U 0) (γ x 0) s) = Ray.logPath (around b.U 0) (γ x 1) t →
          a.rule c p.q s t ∧ ¬ a.sameIn c s t ∧ (∀ e, ¬ a.crossesAt c s t e) ∧
            ¬ a.sameOut c s t := by
  have h22 : IGBlueprint.Lib.N25_6Fin.Frozen22_1 := @IGBlueprint.Lib.N22_1Fin.n22_1_of
  have h23 : IGBlueprint.Lib.N28_2Fin.Frozen23_1 := @IGBlueprint.Lib.N23_1Fin.n23_1
  filter_upwards [ae_fine h22 h23 hp hk hb (hr 0), ae_fine h22 h23 hp hk hb (hr 1),
    two_lines_rule_log hp hk hb hl (θ 0) (θ 1) (fun x => γ x 0) (fun x => γ x 1) (hr 0) (hr 1),
    singular_transfer b p hp hk hb h₀ P θ h γ hl hr hθ hplane] with x f0 f1 meet sheet m
  intro a c s hs t ht hlog
  set v : ℝ → ℂ := deck m ∘ Ray.logPath (around b.U 0) (γ x 0) with hv
  set w : ℝ → ℂ := deck 0 ∘ Ray.logPath (around b.U 0) (γ x 1) with hw
  set I : Set ℝ := {t | Ray.live (around b.U 0) (γ x 0) t} with hI
  set J : Set ℝ := {t | Ray.live (around b.U 0) (γ x 1) t} with hJ
  set oa : ℝ := -(θ 0) * p.σ - m * p.r with hoa
  set oc : ℝ := -(θ 1) * p.σ - (0 : ℤ) * p.r with hoc
  have La0 : LogArc I v := f0.logArc m
  have Lc0 : LogArc J w := f1.logArc 0
  have ea : a = shade I v oa 0 := rfl
  have ec : c = shade J w oc 0 := rfl
  have ha : IsPath a := f0.isPath
  have hc : IsPath c := f1.isPath
  have hD : oc - oa ≠ 0 := by
    intro h0
    refine hθ m ?_
    have hσ : p.σ ≠ 0 := (IGBlueprint.Lib.N29_12Fin.σ_pos hp hk).ne'
    rw [mul_div_assoc', eq_div_iff hσ]
    simp only [hoa, hoc, Int.cast_zero, zero_mul, sub_zero] at h0
    linear_combination -h0
  have contact : ∀ s ∈ I, ∀ t ∈ J, v s = w t →
      deck m (Ray.logPath (around b.U 0) (γ x 0) s) =
        deck 0 (Ray.logPath (around b.U 0) (γ x 1) t) := fun _ _ _ _ h => h
  have M : ∀ s ∈ I, ∀ t ∈ J, v s = w t →
      ((shade I v oa 0).sameIn (shade J w oc 0) s t →
          (shade I v oa 0).matchedIn (shade J w oc 0) p.q s t) ∧
      (¬ (shade I v oa 0).sameIn (shade J w oc 0) s t →
          (shade I v oa 0).rule (shade J w oc 0) p.q s t) := by
    intro s hs t ht h
    have k := (meet f0 f1 m 0 s t (ha.arc s hs) (hc.arc t ht) (contact s hs t ht h)).1
    exact ⟨fun h => (k.1 h).1, k.2⟩
  have S : ∀ s ∈ I, ∀ t ∈ J, v s = w t →
      (∀ e, ¬ (shade I v oa 0).crossesAt (shade J w oc 0) s t e) ∧
      (∀ e d, (shade I v oa 0).signed (shade J w oc 0) p.q s t e d → d = oc - oa) := by
    intro s hs t ht h
    have F := sheet m s hs t ht h
    have T := log_of_project (k := p.q) La0 Lc0 (oa := oa) (oc := oc) (0 : ℂ) hs ht h
    exact ⟨fun e he => F.1 e (T.1 e he), fun e d hd => F.2 e d (T.2 e d hd)⟩
  have h0 : v s = w t := by
    show deck m (Ray.logPath (around b.U 0) (γ x 0) s) =
      deck 0 (Ray.logPath (around b.U 0) (γ x 1) t)
    rw [hlog]
    simp [deck]
  have nin : ¬ a.sameIn c s t :=
    not_sameIn La0 Lc0 (fun s hs => ha.arc s hs) (fun t ht => hc.arc t ht) hD M S hs ht h0
  have rule : a.rule c p.q s t := (M s hs t ht h0).2 nin
  have F := S s hs t ht h0
  exact ⟨rule, nin, F.1, not_sameOut_of_rule hD rule F.1 F.2⟩

end IGBlueprint.PrintedIV
