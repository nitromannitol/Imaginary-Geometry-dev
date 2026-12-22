import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PinCharacter
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N22_1PlaneModel
import IGBlueprint.Lib.N25_3Forward
import LQGMetric.Field.GFFInvariance

/-! 25.3: the characteristic function of a plane field in a pinned gauge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PlaneChar {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F) (hl : P.map F = g.planeLaw ⊤) :
    (∀ᵐ x ∂P, g.pin (F x) = F x) ∧
      ∀ φ : PlaneTest, g.frequencies φ →
        (∫ x, IGBlueprint.cis (F x φ) ∂P) =
          (if IGBlueprint.mass φ = 0 then charGaussian 0 (planeCov φ φ) else 0) := by
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨Ω₀, _, Q, f, hQ, hf⟩ := GFFExist.exists_wholePlaneGFF
  letI := hQ
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hν
  haveI : IsProbabilityMeasure ν := N25_2.isProb_unif
  have hpin : Measurable (g.pin : Fld ⊤ → Fld ⊤) := N25_2Pin.measurable_pin htop hg
  set M : Ω₀ × ℝ → Fld ⊤ := fun p => g.pin (shift (f p.1) (N25_2.period g * p.2)) with hM
  have hMm : Measurable M :=
    hpin.comp (N25_2.measurable_shiftMap.comp ((hf.measurable.comp measurable_fst).prodMk
      (measurable_const.mul measurable_snd)))
  have hlaw : g.planeLaw ⊤ = (Q.prod ν).map M := by
    have hres : (fun ω => InteractingSLE.GFF.restrictDist (D := ⊤) ⊤ (f ω)) = f := by
      funext ω
      exact N25_2Pin.fld_ext fun φ => by
        rw [InteractingSLE.GFF.restrictDist_apply]
        congr 1; ext z; exact congrFun (InteractingSLE.GFF.coe_testIncl le_rfl φ) z
    have hpe := N25_2.planeLaw_eq (V := ⊤) htop (g := g) hg hf
    rw [hres] at hpe
    have hmap : (Q.map f).prod ν = (Q.prod ν).map (Prod.map f id) := by
      rw [← Measure.map_prod_map _ _ hf.measurable measurable_id, Measure.map_id]
    have hst : Measurable fun p : Fld ⊤ × ℝ => g.pin (shift p.1 (N25_2.period g * p.2)) :=
      hpin.comp (N25_2.measurable_shiftMap.comp
        (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
    rw [hpe, ← hν, hmap, Measure.map_map hst (hf.measurable.prodMap measurable_id)]
    rfl
  have hshape : ∀ T : Fld ⊤, ∃ c : ℝ, g.pin T = shift T c := by
    intro T
    cases g with
    | absolute => exact absurd hg id
    | constants => exact ⟨_, rfl⟩
    | turns r => exact ⟨_, by rw [N25_2Pin.pin_turns htop hg]; rfl⟩
  have hidem : ∀ T : Fld ⊤, g.pin (g.pin T) = g.pin T := by
    intro T
    cases g with
    | absolute => exact absurd hg id
    | constants => exact N25_2Pin.pin_constants_shift htop T _
    | turns r =>
      have hr : 0 < r := hg
      rw [N25_2Pin.pin_turns htop hr T]
      unfold N25_2Pin.canon
      rw [N25_2Pin.pin_turns_shift htop hr, N25_2Pin.pin_turns htop hr]
      rfl
  have hfix : ∀ᵐ x ∂P, g.pin (F x) = F x := by
    have hset : {T : Fld ⊤ | g.pin T = T} =
        {T : Fld ⊤ | g.pin T (IGBlueprint.unitTest ⊤) = T (IGBlueprint.unitTest ⊤)} := by
      ext T
      refine ⟨fun h => by rw [mem_setOf_eq, h], fun h => ?_⟩
      obtain ⟨c, hc⟩ := hshape T
      rw [mem_setOf_eq, hc, N25_2Pin.shift_apply, N25_2Pin.mass_unitTest htop, mul_one] at h
      have hc0 : c = 0 := by linarith
      rw [mem_setOf_eq, hc, hc0, N25_2Pin.shift_zero]
    have hS : MeasurableSet {T : Fld ⊤ | g.pin T = T} := by
      rw [hset]
      exact measurableSet_eq_fun ((measurable_distOn_apply _).comp hpin)
        (measurable_distOn_apply _)
    have h1 : ∀ᵐ T ∂(P.map F), g.pin T = T := by
      rw [hl, hlaw]
      exact (ae_map_iff hMm.aemeasurable hS).2 (Eventually.of_forall fun p => hidem _)
    exact ae_of_ae_map hm.aemeasurable h1
  refine ⟨hfix, fun φ hp => ?_⟩
  have hcm : Measurable fun T : Fld ⊤ => IGBlueprint.cis (T φ) :=
    (continuous_cis'.measurable).comp (measurable_distOn_apply φ)
  have h1 : (∫ x, IGBlueprint.cis (F x φ) ∂P) = ∫ p, IGBlueprint.cis (M p φ) ∂(Q.prod ν) := by
    rw [← integral_map (f := fun T : Fld ⊤ => IGBlueprint.cis (T φ)) hm.aemeasurable
      hcm.aestronglyMeasurable, hl, hlaw,
      integral_map hMm.aemeasurable hcm.aestronglyMeasurable]
  have h2 : (∫ p, IGBlueprint.cis (M p φ) ∂(Q.prod ν)) =
      (∫ ω, IGBlueprint.cis (f ω φ) ∂Q) *
        ∫ u, IGBlueprint.cis (N25_2.period g * u * IGBlueprint.mass φ) ∂ν := by
    rw [← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change IGBlueprint.cis (g.pin (shift (f p.1) (N25_2.period g * p.2)) φ) = _
    rw [(PinCharacter hg htop hp _).1, N25_2Pin.shift_apply, cis_add']
  rw [h1, h2]
  split_ifs with h0
  · have hone : (∫ u, IGBlueprint.cis (N25_2.period g * u * IGBlueprint.mass φ) ∂ν) = 1 := by
      simp [h0, IGBlueprint.cis]
    rw [hone, mul_one]
    exact N21_2.gff_char hf φ h0
  · have hz : (∫ u, IGBlueprint.cis (N25_2.period g * u * IGBlueprint.mass φ) ∂ν) = 0 := by
      cases g with
      | absolute => exact absurd hg id
      | constants => exact absurd hp h0
      | turns r =>
        obtain ⟨n, hn⟩ := hp
        have hn0 : n ≠ 0 := by
          rintro rfl
          rw [Int.cast_zero, mul_zero] at hn
          exact h0 ((mul_eq_zero.1 hn).resolve_left (ne_of_gt hg))
        rw [← N21_2.phase_integral n hn0]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        unfold IGBlueprint.cis
        have e : r * u * IGBlueprint.mass φ = 2 * Real.pi * n * u := by
          rw [← hn]; ring
        change Complex.exp (((r * u * IGBlueprint.mass φ : ℝ) : ℂ) * Complex.I) = _
        rw [e]
        congr 1
        push_cast
        ring
    rw [hz, mul_zero]

end IGBlueprint.Lib.N25_3
