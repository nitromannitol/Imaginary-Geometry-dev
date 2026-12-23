import IGBlueprint.Lib.N79_1RulCalRay
import IGBlueprint.Lib.N79_1RulStyCal

/-!
# Node 79.1, `CalStep`: the heights along the local rays, almost surely

`ae_ray_hold`: for a plane field beside the strip field on one disc. `ae_local_hold`: for the field of the strip alone: where a stopped line runs along a
local ray, near each time the angular field has the flow line heights of the stopped line, up to one whole number of turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulCal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulMet
open IGBlueprint.Lib.N79_1Plane
open IGBlueprint.Lib.N79_1RulSty (Strand)
open IGBlueprint.Lib.N79_1Pos (subarc_eq part_time)
open IGBlueprint.Lib.N66_1Fin (Sided)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {c z : ℂ} {δ η ε : ℝ} {F : WPField (sd p.q).r → PlaneRay}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld I.window} {G : Ω → PlaneField}

/-- **Along a local ray, with the plane field beside the strip field.** -/
theorem ae_ray_hold (hp : p.good) (hI : I.marked) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip)
    (hF : PlaneVersion (sd p.q) F) (b : Beside p I (win (ball c η)) P h G) :
    ∀ᵐ ω ∂P, ∀ A : Curve, Strand p I (h ω) s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) →
        (∃ i f, Turned F (AnnularCut.pathAngle p s) z (G ω) i ∧ ContinuousOn f (Ioo a b) ∧ StrictMonoOn f (Ioo a b) ∧
          ∀ u ∈ Ioo a b, N79_1Cross.ext A u = ln F (AnnularCut.pathAngle p s) z (G ω) (f u)) ∧
        ∀ i : ℤ, Turned F (AnnularCut.pathAngle p s) z (G ω) i → ∀ f : ℝ → ℝ, ContinuousOn f (Ioo a b) → StrictMonoOn f (Ioo a b) →
          (∀ u ∈ Ioo a b, N79_1Cross.ext A u = ln F (AnnularCut.pathAngle p s) z (G ω) (f u)) → ∀ t ∈ Ioo a b, ∃ m : ℤ,
            (∀ᶠ q : ℝ × ℝ in 𝓝 (t, t), q.1 < q.2 →
              (full p s 0 A).arg q.1 q.2 = (lay F (AnnularCut.pathAngle p s) z (G ω) i).arg (f q.1) (f q.2) + fullTurn * m) ∧
            ∀ᶠ u in 𝓝 t, Hold p I s A (h ω) u m ∧ Sided univ (full p s 0 A) u := by
  have hq : flowing p.q := hp.1
  have hz0 : (0 : ℂ) ∈ ball (c - z) δ := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  filter_upwards [ae_seen (s := s) hp hI hz h1 h2 h3 hU hF b, ae_of_class hq (ae_sees hq hF (AnnularCut.pathAngle p s) z)
    (fun g n hg => hg.shift hq n) b.meas b.ac, ae_good_of_ac hq hF (AnnularCut.pathAngle p s) (AnnularCut.pathAngle p s) z z b.meas b.ac, b.eq]
    with ω e S hG he A hA a' b' ha hab hb hs
  rw [e] at hs
  obtain ⟨M, -, g⟩ := hA.2
  have near : ∀ u ∈ Ioo a' b', N79_1Cross.ext A u ∈ ball c η := fun u hu => by
    obtain ⟨x, y, x1, x2, x3, x4⟩ := subarc_eq hA.1.1 ha.le hab hb.le hs
    obtain ⟨k, k0, k1, -, km, kr, -⟩ := part_time hA.1.1 ha.le hab hb.le
    have hu' := Ioo_subset_Icc_self hu
    have hk : k u ∈ Icc (0:ℝ) 1 := ⟨k0 ▸ km.monotoneOn ⟨le_rfl, hab.le⟩ hu' hu.1.le, k1 ▸ km.monotoneOn hu' ⟨hab.le, le_rfl⟩ hu.2.le⟩
    rw [N79_1.around_disc] at x4
    obtain ⟨w, hw, hw'⟩ := N79_1Angle.seen_mem (S.1.ridge z) hz0 x1 x2 x3 (k u) hk
    rw [x4, kr u hu', ← g.pt_ext ⟨(ha.trans hu.1).le, (hu.2.trans hb).le⟩] at hw'
    rw [← OnePoint.coe_injective hw']
    exact closedBall_subset_ball h1 hw
  refine ⟨?_, fun i hi f f1 f2 f3 t ht => ray_hold hp g ((ball_subset_ball h2.le).trans hU) (by linarith) S he hi f1 f2 f3 near ht⟩
  obtain ⟨i, hi⟩ := hG.has₁
  obtain ⟨f, f1, f2, f3⟩ := exists_clock (z := z) g hA.1.1 S.1 ha hab hb hs
  exact ⟨i, f, hi, f1, f2, fun u hu => (f3 u hu).1⟩

/-- **Along a local ray, for the field of the strip.** -/
theorem ae_local_hold (hp : p.good) (hI : I.marked) (s : Bool) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π)
    (hU : ball c ε ⊆ I.openStrip) :
    ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, Strand p I h s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h) →
        ∀ t ∈ Ioo a b, ∃ m : ℤ, ∀ᶠ u in 𝓝 t, Hold p I s A h u m ∧ Sided univ (full p s 0 A) u := by
  have hq : flowing p.q := hp.1
  obtain ⟨F, hF⟩ := (IGBlueprint.n28_3 p.q 0 0 hq (N79_1.flow_zero hq)).2.2.2.1
  have hη : 0 < η := (pos_of_mem_ball hz).trans h1
  obtain ⟨ρ, G, hρ, b, -⟩ := exists_beside hp hI hη h2 h3 hU hη h2 h3 hU ⟨c, mem_ball_self (hη.trans h2), mem_ball_self (hη.trans h2)⟩
  have hs1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hs2 : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty PlaneField := ⟨0⟩
  have : Nonempty (Fld I.window) := ⟨0⟩
  rw [← b.law.2]
  refine N79_1Angle.ae_map_of_ae measurable_fst ?_
  filter_upwards [ae_ray_hold (s := s) hp hI hz h1 h2 h3 hU hF b] with ω r A hA a' b' ha hab hb hs t ht
  obtain ⟨⟨i, f, hi, f1, f2, f3⟩, r2⟩ := r A hA a' b' ha hab hb hs
  obtain ⟨m, -, h4⟩ := r2 i hi f f1 f2 f3 t ht
  exact ⟨m, h4⟩

end IGBlueprint.Lib.N79_1RulCal
