import IGBlueprint.Lib.N13_1FinLaw
import IGBlueprint.Lib.N9_4Fin

/-!
# Node 13.1: the conditional measure between end segments

`n13_1_of` proves the frozen statement of node 13.1 from the frozen statement of node 7.4. Node 7.4 enters only
through node 9.4, and only for the finiteness of the weighted law of the profile.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin

section Input

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {p : Profile} {k n : ℝ}

theorem P0_none (p : Profile) (k : ℝ) : P0 none p k = p.reference k := by
  show (p.reference k).map (fun c : Curve => c.map id) = _
  rw [show (fun c : Curve => c.map id) = id from funext N1_1.map_id, Measure.map_id]

/-- The first part, for a region between two shields. -/
theorem cond_some (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hn : 0 < n) {s : Shields} (hs : usable s) :
    Channel.conditioned (some s) p k n (Channel.input (some s) p k) := by
  have hG : Channel.good (some s) := fun t ht => by cases ht; exact hs
  have hP := (P0_mid hG hp hw hk).1
  have h1 : tw (some s) p k = fun _ => 1 := funext fun x => ENNReal.ofReal_one
  have h2 : ∫⁻ x, tw (some s) p k x ∂P0 (some s) p k = 1 := by rw [h1, lintegral_one, measure_univ]
  refine conditioned_of hG hp hw hk hn (by rw [h1]; exact aemeasurable_const) (by rw [h2]; exact ENNReal.one_ne_top)
    (by rw [h2]; exact one_ne_zero) ?_
  rw [h1, show (fun _ : Curve => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  unfold normalize
  rw [measure_univ, inv_one, one_smul]
  exact redraw_eq hw s

/-- The first part, for the whole half-plane. -/
theorem cond_none (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hn : 0 < n)
    (hf : p.weighted k univ < ⊤) (hpos : 0 < p.weighted k univ) :
    Channel.conditioned none p k n (Channel.input none p k) := by
  have hG : Channel.good none := fun t ht => by cases ht
  have e := P0_none p k
  have h2 : ∫⁻ x, tw none p k x ∂P0 none p k = p.weighted k univ := by
    rw [e]
    unfold Profile.weighted weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  refine conditioned_of hG hp hw hk hn ?_ (by rw [h2]; exact hf.ne) (by rw [h2]; exact hpos.ne') ?_
  · rw [e]; exact (aem_dens hk hp).ennreal_ofReal
  · rw [e]; rfl

end Input

/-- **Node 13.1**, from the statement of node 7.4. -/
theorem n13_1_of
    (h7_4 : ∀ (k : ℝ) (p : Profile), ordinary k → p.valid → p.endsOK →
      0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k))
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (n : ℝ) (hn : p.clearEnds n) (G : Channel) (hg : G.good) :
    G.conditioned p k n (G.input p k) ∧
    ∀ e, StubPair.inside e G.region n →
      IsProbabilityMeasure (G.U p k e) ∧ IsProbabilityMeasure (G.base k e) ∧
      (∀ᵐ x ∂G.base k e, G.admitted e n x) ∧
      0 < G.R p k e univ ∧ Equivalent (G.R p k e) (G.base k e) ∧
      proportional (G.R p k e) (weight (G.base k e) (G.density p k e)) ∧
      ∀ x, G.admitted e n x → 0 < G.density p k e x ∧
        ∀ (U : ℕ → Channel) (f : ℕ → StubPair) (y : ℕ → Curve),
          (∀ i, (U i).admitted (f i) n (y i)) → G.approaches U →
          Tendsto (fun i => (f i).dist e) atTop (𝓝 0) → directedLimit atTop y x →
          Tendsto (fun i => (U i).density p k (f i) (y i)) atTop
            (𝓝 (G.density p k e x)) := by
  constructor
  · match G, hg with
    | some s, hg => exact cond_some hk hp hw hn.1 (hg s rfl)
    | none, _ =>
      obtain ⟨⟨h1, -, -, h2⟩, h3⟩ := (n9_4_of h7_4 k p hk hp hw).1
      have h4 : (p.weighted k univ)⁻¹ * p.weighted k univ = 1 := by
        have := h3.measure_univ
        rw [h2] at this
        unfold normalize at this
        rwa [Measure.smul_apply, smul_eq_mul] at this
      have h5 : p.weighted k univ < ⊤ := (wt_univ hk hp).2 h1
      refine cond_none hk hp hw hn.1 h5 (pos_iff_ne_zero.2 fun h => ?_)
      rw [h, mul_zero] at h4
      exact zero_ne_one h4
  · intro e he
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := part_two hg hp hw hk he
    refine ⟨h1, h2, h3, h4, h5, h6, fun x hx => ⟨dens_pos hp hw k hx, fun U f y hy hA hf hl => ?_⟩⟩
    obtain ⟨l1, l2⟩ := fst_lim hf
    exact (dens_lim hp hw k hx hy hA l1 l2 ((CurveMeas.directedLimit_iff _ _).1 hl)).2

end IGBlueprint.Lib.N13_1Fin
