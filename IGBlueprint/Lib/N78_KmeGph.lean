import IGBlueprint.Lib.N78_KmeRun
import IGBlueprint.Lib.N56_3FinStrand

/-!
# Node 78.1, `FlowMeasStmt`: the run is a Borel function of the word and the curve

A run is determined by the word and the curve, at all times (`run_eq`). By Lusin and Souslin the pairs (word, curve) which have a run are a
Borel set, and the code of the run is a Borel function on it (`exists_reader`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Kme

open IGBlueprint

theorem isRunOf_iff {w : Word} {c : Curve} {a : Stage} : E3.IsRunOf w c a ↔ IsRun w a ∧ a.path = c := by
  unfold E3.IsRunOf IsRun; tauto

/-- Two paths which are constant after `T` and agree before `T` agree. -/
theorem eq_of_before {β : Type*} [TopologicalSpace β] [T2Space β] {T : ℝ≥0∞} {f g : ℝ≥0 → β} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → f t = g t) (h0 : f 0 = g 0) (hfT : ∀ t : ℝ≥0, T ≤ (t : ℝ≥0∞) → f t = f T.toNNReal)
    (hgT : ∀ t : ℝ≥0, T ≤ (t : ℝ≥0∞) → g t = g T.toNNReal) : f = g := by
  funext t
  rcases lt_or_ge (t : ℝ≥0∞) T with ht | ht
  · exact h t ht
  rw [hfT t ht, hgT t ht]
  rcases eq_or_ne T 0 with rfl | hT
  · exact h0
  have hTt : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  have hp : 0 < T.toNNReal := ENNReal.toNNReal_pos hT hTt
  have h1 := (StageLaw.tendsto_dB hp).mono_right nhdsWithin_le_nhds
  refine tendsto_nhds_unique ((hf.tendsto _).comp h1) (((hg.tendsto _).comp h1).congr fun n => ?_)
  exact (h _ (StageLaw.dB_lt_of_ne hT n)).symm

/-- **The run is unique, at all times.** -/
theorem run_eq {w : Word} {a b : Stage} (ha : IsRun w a) (hb : IsRun w b) (hp : a.path = b.path) : a = b := by
  obtain ⟨hl, hU⟩ := N78_KmvU.run_unique (isRunOf_iff.2 ⟨ha, hp⟩) (isRunOf_iff.2 ⟨hb, rfl⟩)
  obtain ⟨⟨aW, aV, aZ, aF⟩, ag, af⟩ := ha
  obtain ⟨⟨bW, bV, bZ, bF⟩, bg, bf⟩ := hb
  have hW : a.W = b.W := eq_of_before aW bW (fun t ht => (hU t ht).1) (af.1.trans bf.1.symm) (fun t ht => (aF t ht).1)
    (fun t ht => by rw [hl]; exact (bF t (hl ▸ ht)).1)
  have hV : a.V = b.V := by
    funext s i
    by_cases hi : i < (w.atSide s).length
    · refine eq_of_before (T := a.life) (aV s i) (bV s i) (fun t ht => ?_) ?_ (fun t ht => (aF t ht).2 s i) (fun t ht => by rw [hl]; exact (bF t (hl ▸ ht)).2 s i)
      · cases s
        · exact (hU t ht).2.1 ⟨i, hi⟩
        · exact (hU t ht).2.2 ⟨i, hi⟩
      · exact (((forceFlow_iff w a).1 af).2 s i hi).2.1.trans (((forceFlow_iff w b).1 bf).2 s i hi).2.1.symm
    · rw [aZ s i (not_lt.1 hi), bZ s i (not_lt.1 hi)]
  have hη : a.η = b.η := eq_of_before (T := a.life) (N4_3Start.eta_continuous ag) (N4_3Start.eta_continuous bg)
    (fun t ht => (N78_KmvU.eta_eq ag bg aW bW af.1 bf.1 hp ht).2) (ag.1.1.trans bg.1.1.symm) ag.2.2.1 (fun t ht => by rw [hl]; exact bg.2.2.1 t (hl ▸ ht))
  exact N2_3.stage_ext (N2_3.drive_ext hW hV hl) hη

theorem cod_run {w : Word} {a : Stage} (ha : IsRun w a) : dcd (cod a) = a :=
  dcd_cod ha.1.1 ha.1.2.1 (N4_3Start.eta_continuous ha.2.1)

/-- The codes of runs, each run once. -/
def runs : Set (Word × Cod) := {p | IsRun p.1 (dcd p.2) ∧ p.2 = cod (dcd p.2)}

theorem runs_meas : MeasurableSet runs := by
  have := standard_cod
  exact meas_runs.inter (measurableSet_eq_fun measurable_snd (meas_cod_dcd.comp measurable_snd))

/-- The word and the curve of a code. -/
def trace (p : Word × Cod) : Word × Curve := (p.1, Curve.ofRaw (PathMeasurable.raw (dcd p.2)))

theorem trace_meas : Measurable trace := measurable_fst.prodMk ((PathMeasurable.measurable_path'.comp meas_dcd).comp measurable_snd)

theorem trace_run {p : Word × Cod} (h : IsRun p.1 (dcd p.2)) : trace p = (p.1, (dcd p.2).path) := by
  unfold trace; rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.2.1)]

theorem trace_inj : InjOn trace runs := by
  rintro ⟨w, c⟩ ⟨h1, h2⟩ ⟨w', c'⟩ ⟨h1', h2'⟩ h
  rw [trace_run h1, trace_run h1'] at h
  obtain ⟨rfl, hp⟩ := Prod.mk.injEq _ _ _ _ ▸ h
  have e := run_eq h1 h1' hp
  refine Prod.ext rfl ?_
  show c = c'
  rw [show c = cod (dcd c) from h2, show c' = cod (dcd c') from h2']
  exact congrArg cod e

/-- **The run is read off the word and the curve by a Borel map.** -/
theorem exists_reader : ∃ (G : Set (Word × Curve)) (R : Word × Curve → Cod), MeasurableSet G ∧ Measurable R ∧
    (∀ p, p ∈ G ↔ ∃ a, E3.IsRunOf p.1 p.2 a) ∧ ∀ p ∈ G, E3.IsRunOf p.1 p.2 (dcd (R p)) := by
  have := standard_word
  have := standard_cod
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  let F : runs → Word × Curve := trace ∘ Subtype.val
  have hF : MeasurableEmbedding F := by
    refine ⟨injOn_iff_injective.1 trace_inj, trace_meas.comp measurable_subtype_coe, fun A hA => ?_⟩
    have hAm := (MeasurableEmbedding.subtype_coe runs_meas).measurableSet_image.2 hA
    have h := hAm.image_of_measurable_injOn trace_meas (trace_inj.mono (Subtype.coe_image_subset _ _))
    rwa [← image_comp] at h
  obtain ⟨R, hR, hRF⟩ := hF.exists_measurable_extend (measurable_snd.comp measurable_subtype_coe : Measurable fun p : runs => p.1.2) fun _ => ⟨default⟩
  have key : ∀ p, p ∈ range F → E3.IsRunOf p.1 p.2 (dcd (R p)) := by
    rintro _ ⟨x, rfl⟩
    have e : R (F x) = x.1.2 := congrFun hRF x
    rw [e, show F x = (x.1.1, (dcd x.1.2).path) from trace_run x.2.1]
    exact isRunOf_iff.2 ⟨x.2.1, rfl⟩
  refine ⟨range F, R, hF.measurableSet_range, hR, fun p => ⟨fun h => ⟨_, key p h⟩, ?_⟩, key⟩
  rintro ⟨a, ha⟩
  obtain ⟨h1, h2⟩ := isRunOf_iff.1 ha
  have e := cod_run h1
  have hm : (p.1, cod a) ∈ runs := ⟨by show IsRun p.1 (dcd (cod a)); rwa [e], by show cod a = cod (dcd (cod a)); rw [e]⟩
  refine ⟨⟨_, hm⟩, ?_⟩
  show trace (p.1, cod a) = p
  rw [trace_run hm.1]
  refine Prod.ext rfl ?_
  show (dcd (cod a)).path = p.2
  rw [e, h2]

end IGBlueprint.Lib.N78_Kme
