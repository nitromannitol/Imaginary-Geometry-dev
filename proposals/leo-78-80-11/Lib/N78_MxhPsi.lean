import IGBlueprint.Lib.N78_MocInn
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N5_2FiniteSimple

/-!
# Node 78.1, `ChamberStep`: a measurable map from one chart to another

`Sees c`: a simple curve from the origin in the closed half-plane which is in the open half-plane at some time of every interval. This is a Borel set of curves,
and a chordal curve is in it almost surely. `exists_psi`: if `σ` is continuous on the closed half-plane, injective on the open one, and its boundary values are
not in the image of the open one, then one Borel map sends `c.map σ` to `c.map F` for ALL these curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mxh
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)

attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-- A simple curve from the origin which is in the half-plane at some time of every interval. -/
def Sees (c : Curve) : Prop :=
  c.Simple ∧ c.start = pt 0 ∧ c.trace ⊆ closure half ∧ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, c.run t ∈ half

theorem isOpen_half : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H

theorem sees_iff {c : Curve} : Sees c ↔ c.Simple ∧ c.start = pt 0 ∧ c.trace ⊆ closure half ∧
    ∀ a b : ℚ, (0:ℝ) ≤ a → (a:ℝ) < b → (b:ℝ) ≤ 1 → ∃ t : ℚ, (t:ℝ) ∈ Ioo (a:ℝ) b ∧ c.run t ∈ half := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun a b ha hab hb => ?_⟩
    obtain ⟨t, ht, h⟩ := h4 a b ha hab hb
    have ho : IsOpen (Ioo (a:ℝ) b ∩ c.run ⁻¹' half) := isOpen_Ioo.inter (isOpen_half.preimage (N17_2Window.continuous_run c))
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho ⟨t, ht, h⟩
    exact ⟨q, hq.1, hq.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun a b ha hab hb => ?_⟩
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hab
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
    obtain ⟨t, ht, h⟩ := h4 p q (ha.trans hp1.le) hq1 (hq2.le.trans hb)
    exact ⟨t, ⟨hp1.trans ht.1, ht.2.trans hq2⟩, h⟩

theorem meas_sees : MeasurableSet {c : Curve | Sees c} := by
  have e : {c : Curve | Sees c} = {c | c.Simple} ∩ ({c | c.run 0 = pt 0} ∩ ({c | c.trace ⊆ closure half} ∩
      ⋂ a : ℚ, ⋂ b : ℚ, ⋂ (_ : (0:ℝ) ≤ a ∧ (a:ℝ) < b ∧ (b:ℝ) ≤ 1), ⋃ t : ℚ, ⋃ (_ : (t:ℝ) ∈ Ioo (a:ℝ) b), {c | c.run t ∈ half})) := by
    ext c
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, sees_iff, exists_prop, and_imp]
    rfl
  rw [e]
  refine N4_5I.measurableSet_simple.inter ((N1_1.measurable_run 0 (measurableSet_singleton _)).inter
    ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.inter ?_))
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
    N1_1.measurable_run t isOpen_half.measurableSet

theorem Sees.inn {c : Curve} (h : Sees c) : N78_Moc.Inn c := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hc := N17_2Window.continuous_run c
  have key : ∀ t ∈ Icc (0:ℝ) 1, t ∈ closure {s ∈ Icc (0:ℝ) 1 | c.run s ∈ half} := fun t ht => by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have h1 : max 0 (t - ε) < min 1 (t + ε) := max_lt (lt_min one_pos (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
    obtain ⟨s, hs, h2⟩ := h.2.2.2 _ _ (le_max_left _ _) h1 (min_le_left _ _)
    have h3 := (le_max_left _ _).trans_lt hs.1
    have h4 := (le_max_right _ _).trans_lt hs.1
    have h5 := hs.2.trans_le (min_le_left _ _)
    have h6 := hs.2.trans_le (min_le_right _ _)
    exact ⟨s, ⟨⟨h3.le, h5.le⟩, h2⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  rintro _ ⟨t, ht, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hc (mem_image_of_mem _ (key t ht)))
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨⟨s, hs.1, rfl⟩, hs.2⟩

theorem sees_of {c : Curve} (h : N78_Moc.Inn c) : Sees c := by
  refine ⟨h.1, h.2.1, h.sub, fun a b ha hab hb => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨m, h1, h2⟩ := exists_between hab
  have hm : m ∈ Icc (0:ℝ) 1 := ⟨ha.trans h1.le, h2.le.trans hb⟩
  -- the rest of the curve is closed and does not hold the point at the time `m`
  have hc := N17_2Window.continuous_run c
  have hK : IsClosed (c.run '' (Icc 0 1 \ Ioo a b)) := ((isCompact_Icc.diff isOpen_Ioo).image hc).isClosed
  have h3 : c.trace ∩ half ⊆ c.run '' (Icc 0 1 \ Ioo a b) := by
    rintro _ ⟨⟨t, ht, rfl⟩, h4⟩
    exact ⟨t, ⟨ht, fun h5 => hn t h5 h4⟩, rfl⟩
  obtain ⟨t, ht, e⟩ := closure_minimal h3 hK (h.2.2 ⟨m, hm, rfl⟩)
  exact ht.2 (h.1 ht.1 hm e ▸ ⟨h1, h2⟩)

/-- **A chordal curve is in the set.** -/
theorem ae_sees {k : ℝ} (hk : flowing k) {v : Word} (hv : v.ready) : ∀ᵐ c ∂chordal k v, Sees c := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec ho hv
  have h5 : ∀ᵐ c ∂chordal k v, 0 < (N8_1Fin.rdr k v c).life := by
    have h := N6_2Assembly.ae_life_pos ho hv
    rw [← h2] at h
    exact ae_of_ae_map h1.aemeasurable h
  filter_upwards [h3, h5, N5_2.ae_chordal_simple_ready hk hv, N15_1.ae_start_ready hk.1 hv] with c hc hl hs h0
  refine sees_of ⟨hs, h0, ?_⟩
  have := N78_Moc.path_dense hc.2 hl
  rwa [hc.1] at this

/-- What is used of the inner chart `σ`. -/
structure Good (σ : SphereMap) : Prop where
  cont : ContinuousOn σ (closure half)
  inj : InjOn σ half
  off : ∀ p ∈ closure half, p ∉ half → σ p ∉ σ '' half

/-- **One Borel map for all curves of the set.** -/
theorem exists_psi {σ F : SphereMap} (hσ : Good σ) (hF : ContinuousOn F (closure half)) :
    ∃ ψ : Curve → Curve, Measurable ψ ∧ ∀ c, Sees c → ψ (c.map σ) = c.map F := by
  have hB : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace {c : Curve | Sees c} := meas_sees.standardBorel
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have m1 := measurable_mapOnTrace hK hσ.cont
  have m2 := measurable_mapOnTrace hK hF
  have hE : MeasurableEmbedding (fun c : {c : Curve | Sees c} => mapOnTrace (closure half) σ c) :=
    (m1.comp measurable_subtype_coe).measurableEmbedding fun a b e => Subtype.ext (by
      have e' : mapOnTrace (closure half) σ a = mapOnTrace (closure half) σ b := e
      rw [mapOnTrace_apply a.2.2.2.1, mapOnTrace_apply b.2.2.2.1] at e'
      exact N78_Moc.inn_inj hσ.cont hσ.inj hσ.off a.2.inn b.2.inn e')
  obtain ⟨ψ, hψ, h⟩ := hE.exists_measurable_extend (g := fun c : {c : Curve | Sees c} => mapOnTrace (closure half) F c)
    (m2.comp measurable_subtype_coe) (fun _ => ⟨default⟩)
  refine ⟨ψ, hψ, fun c hc => ?_⟩
  have h1 := congrFun h ⟨c, hc⟩
  have h2 : ψ (mapOnTrace (closure half) σ c) = mapOnTrace (closure half) F c := h1
  rwa [mapOnTrace_apply hc.2.2.1, mapOnTrace_apply hc.2.2.1] at h2

/-- The law of the image. -/
theorem law_psi {σ F : SphereMap} (hσ : Good σ) {k : ℝ} (hk : flowing k) {v : Word} (hv : v.ready)
    {ψ : Curve → Curve} (hψ : Measurable ψ) (h : ∀ c, Sees c → ψ (c.map σ) = c.map F) :
    (inChart σ (chordal k v)).map ψ = inChart F (chordal k v) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hs := ae_sees hk hv
  have m : AEMeasurable (fun c : Curve => c.map σ) (chordal k v) :=
    ⟨_, measurable_mapOnTrace hK hσ.cont, hs.mono fun c hc => (mapOnTrace_apply hc.2.2.1).symm⟩
  unfold inChart
  rw [AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable m]
  exact Measure.map_congr (hs.mono fun c hc => h c hc)

end IGBlueprint.Lib.N78_Mxh
