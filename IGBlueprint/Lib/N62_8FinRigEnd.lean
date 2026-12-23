import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N15_3
import IGBlueprint.Lib.N62_4DiskLaunch
import IGBlueprint.Lib.N62_8FinRdCar

/-!
# Node 62.8: the end of the path

A path of a ready word may end at a finite time, at a threshold. `end_of`: then it ends at a real point beyond a nonzero mark.
`Far w c`: the path `c` ends at the pole, or not nearer than every radius without nonzero marks.
`exists_path_carrier`: one Borel set of samples, full for every ready word, on which the path is simple, starts at `0`, stays in the
closed half-plane and is `Far`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint InteractingSLE InteractingSLE.Sec2
open IGBlueprint.Lib.N7_3Fin (Facts)
open QuantumZipper (IsForwardSol)

section Path

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞}

/-- `N7_3Fin.swallowed_of_threshold`, with the mark. -/
theorem mark_of_threshold (h : IsForcePath xL xR ρL ρR w vL vR ζ) (hwc : Continuous w)
    (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ j, Continuous (vR j)) {T : ℝ≥0} (hT : 0 < T)
    (hζ : (T : ℝ≥0∞) = ζ) (hS : (∑ j ∈ Finset.univ.filter (fun j => vR j T = w T), ρR j) ≤ -2) :
    ∃ m, 0 < xR m ∧ (∀ v : ℝ≥0, v < T → ∃ u, IsForwardSol (fun r : ℝ => w r.toNNReal) (xR m : ℂ) v u) ∧
      ¬ ∃ u, IsForwardSol (fun r : ℝ => w r.toNNReal) (xR m : ℂ) T u := by
  have hc : Continuous (fun s => (w s, fun i => vL i s, fun i => vR i s)) :=
    hwc.prodMk ((continuous_pi hLc).prodMk (continuous_pi hRc))
  have hlim : Tendsto (fun s => (w s, fun i => vL i s, fun i => vR i s)) (𝓝[<] T)
      (𝓝 (w T, fun i => vL i T, fun i => vR i T)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨m, hgap, hmT⟩ := h.exists_gapR_of_tendsto hT hζ hlim hS
  have hsol : ∀ r : ℝ, r < T → IsForwardSol (fun r : ℝ => w r.toNNReal) (xR m : ℂ) r
      (IsForcePath.gapR vR w m) := fun r hr => h.isForwardSol_gapR hζ hgap (fun _ _ _ => rfl) hr
  refine ⟨m, ?_, fun v hv => ⟨_, hsol v (NNReal.coe_lt_coe.2 hv)⟩, ?_⟩
  · have := hgap 0 hT
    rwa [h.w_zero, h.vR_zero] at this
  · refine IsForcePath.not_exists_isForwardSol_of_tendsto hT hsol ?_
    have hc2 : Continuous (IsForcePath.gapR vR w m) := by
      unfold IsForcePath.gapR
      exact Complex.continuous_ofReal.comp (((hRc m).comp continuous_real_toNNReal).sub
        (hwc.comp continuous_real_toNNReal))
    have h1 := (hc2.tendsto (T : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ico (0 : ℝ) T))
    have h2 : IsForcePath.gapR vR w m (T : ℝ) = 0 := by
      unfold IsForcePath.gapR
      rw [Real.toNNReal_coe]
      have : vR m T = w T := hmT
      simp [this]
    rwa [h2] at h1

end Path

variable {k : ℝ} {w : Word} {a : Stage} {b : ℝ≥0 → ℝ}

/-- **The end of a stage**: a record beyond a nonzero mark. -/
theorem end_of (hw : w.ready)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun i t => a.toDrive.right w i t) b a.life)
    (hF : Facts w a) (hl : a.life < ⊤) :
    0 < a.life ∧ ∃ s, ∃ x ∈ w.sites s, x ≠ 0 ∧ N2_8.NewRecord a s a.life.toNNReal ∧ |x| ≤ |(a.η a.life.toNNReal).re| := by
  have hfp := hp.isForcePath
  have hWc : Continuous a.W := hF.frozen.1
  set T := a.life.toNNReal with hTdef
  have hζ : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl.ne
  have hpos : 0 < a.life := pos_iff_ne_zero.2 fun h0 => hw.2 (hfp.threshold_of_eq_zero h0)
  have hT : 0 < T := by rw [← hζ] at hpos; exact ENNReal.coe_pos.1 hpos
  have hLc : ∀ i, Continuous fun t => a.toDrive.left w i t := fun i => hF.frozen.2.1 .left i
  have hRc : ∀ j, Continuous fun t => a.toDrive.right w j t := fun j => hF.frozen.2.1 .right j
  have hlim : Tendsto (fun s => (a.W s, fun i => a.toDrive.left w i s, fun i => a.toDrive.right w i s))
      (𝓝[<] T) (𝓝 (a.W T, fun i => a.toDrive.left w i T, fun i => a.toDrive.right w i T)) := by
    have hc : Continuous (fun s => (a.W s, fun i => a.toDrive.left w i s,
        fun i => a.toDrive.right w i s)) :=
      hWc.prodMk ((continuous_pi hLc).prodMk (continuous_pi hRc))
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hfp' := hp.reflect.isForcePath
  have hsw : ∀ (s' : Side) (x : ℝ), x ∈ s'.ray → (∀ v : ℝ≥0, v < T → a.toDrive.exposed x v) →
      ¬ a.toDrive.exposed x T → N2_8.NewRecord a s' T ∧ |x| ≤ |(a.η T).re| := fun s' x hx h1 h2 =>
    hF.simple.2.2 s' x hx T ⟨hT.ne', hζ.le, h2, h1⟩
  refine ⟨hpos, ?_⟩
  rcases hfp.threshold_of_tendsto hT hζ hlim with hS | hS
  · have hS' : (∑ i ∈ Finset.univ.filter (fun i => -a.toDrive.left w i T = -a.W T), w.ρL i) ≤ -2 := by
      simpa only [neg_inj] using hS
    obtain ⟨m, hx, h1, h2⟩ := mark_of_threshold hfp' hWc.neg (fun i => (hRc i).neg)
      (fun i => (hLc i).neg) hT hζ hS'
    have he : (-w.xL) m = -w.xL m := rfl
    rw [he] at hx h1 h2
    have h3 := hsw .left (w.xL m) (by simpa [Side.ray, Side.sign] using hx)
      (fun v hv => (N15_2.exposed_negDrive a.toDrive (w.xL m) v).1 (h1 v hv))
      (fun h => h2 ((N15_2.exposed_negDrive a.toDrive (w.xL m) T).2 h))
    exact ⟨.left, w.xL m, ⟨w.ρL m, List.get_mem _ _⟩, fun h => by rw [h] at hx; simp at hx, h3⟩
  · obtain ⟨m, hx, h1, h2⟩ := mark_of_threshold hfp hWc hLc hRc hT hζ hS
    have h3 := hsw .right (w.xR m) (by simpa [Side.ray, Side.sign] using hx) h1 h2
    exact ⟨.right, w.xR m, ⟨w.ρR m, List.get_mem _ _⟩, hx.ne', h3⟩

/-- The path ends at the pole, or not nearer than every radius without nonzero marks. -/
def Far (w : Word) (c : Curve) : Prop :=
  c.finish = pole ∨ ∀ q : ℚ, (∀ s, ∀ y ∈ w.sites s, y ∈ Icc (-(q : ℝ)) q → y = 0) → (q : ℝ) ≤ ‖value c.finish‖

attribute [-instance] curveTopology

theorem measurableSet_far : MeasurableSet {p : Word × Curve | Far p.1 p.2} := by
  have h1 : MeasurableSet {p : Word × Curve | p.2.finish = pole} :=
    N15_3.measurableSet_finish_pole.preimage measurable_snd
  have h2 : ∀ q : ℚ, MeasurableSet {p : Word × Curve |
      (∀ s, ∀ y ∈ p.1.sites s, y ∈ Icc (-(q : ℝ)) q → y = 0) → (q : ℝ) ≤ ‖value p.2.finish‖} := fun q => by
    have h3 := N62_4.measurableSet_diskClear (X := Curve) (F := fun _ z => z) measurable_snd (q : ℝ)
    simp only [Complex.ofReal_re] at h3
    have h4 : MeasurableSet {p : Word × Curve | (q : ℝ) ≤ ‖value p.2.finish‖} := measurableSet_le measurable_const
      (N1_1.measurable_value.comp (N1_1.measurable_finish.comp measurable_snd)).norm
    convert h3.compl.union h4 using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    exact imp_iff_not_or
  convert h1.union (MeasurableSet.iInter h2) using 1
  ext p
  simp [Far]

/-- **The path of a ready word.** -/
theorem ae_path (hk : ordinary k) (hw : w.ready) : ∀ᵐ c ∂chordal k w, c.Simple ∧ Far w c := by
  have := PathMeasurable.sph_borel
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, hae⟩, hXa, hlaw⟩ := hS
  have := hE.1
  have hp : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]; exact PathMeasurable.aemeasurable_path hk.1 hw.1
  have hch : chordal k w = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXa]
  have hF := N7_2Fin.ae_facts hk hw
  have hl := N6_2Assembly.ae_life_pos hk hw
  rw [← hlaw] at hF hl
  have hm : MeasurableSet {c : Curve | c.Simple ∧ Far w c} :=
    N4_5I.measurableSet_simple.inter (measurableSet_far.preimage (measurable_const.prodMk measurable_id))
  rw [hch, ae_map_iff (hp.comp_aemeasurable hXa) hm]
  filter_upwards [hE.2.2.2.2.2, ae_of_ae_map hXa hF, ae_of_ae_map hXa hl] with ω h1 h2 h3
  have hfa : Facts w (X ω) := ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1⟩
  have hend := fun hl : (X ω).life ≠ ⊤ => (end_of hw h1 hfa (lt_top_iff_ne_top.2 hl)).2
  refine ⟨N7_3Fin.path_simple hfa.gen hfa.simple h3 fun hl u hu he => ?_, ?_⟩
  · obtain ⟨s, x, -, -, h4, -⟩ := hend hl
    have h5 := h4.2.2 u hu (by rw [he, h4.1])
    rw [he] at h5
    exact lt_irrefl _ h5
  · by_cases hl : (X ω).life = ⊤
    · exact .inl (by show (X ω).path.finish = pole; rw [N7_3Fin.finish_eq hfa.gen, ite_eq_left hl])
    · obtain ⟨s, x, h4, h5, -, h6⟩ := hend hl
      refine .inr fun q hq => ?_
      have h7 : (X ω).path.finish = pt ((X ω).η (X ω).life.toNNReal) := by
        rw [N7_3Fin.finish_eq hfa.gen, ite_eq_right hl]
      show (q : ℝ) ≤ ‖value (X ω).path.finish‖
      rw [h7]
      have h8 : (q : ℝ) ≤ |x| := not_lt.1 fun h => h5 (hq s x h4 ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)
      exact h8.trans (h6.trans (Complex.abs_re_le_norm _))

/-- What is used of the path of a sample. -/
structure Goes (w : Word) (c : Curve) : Prop where
  start : c.start = pt 0
  upper : c.trace ⊆ closure half
  simple : c.Simple
  far : Far w c

/-- **One Borel set of samples on which the path is simple and goes far.** -/
theorem exists_path_carrier (hk : ordinary k) : ∃ S : Set Sample, Carrier k S ∧ ∀ p ∈ S, Goes p.1 p.2.1 := by
  have hm : MeasurableSet {p : Word × Curve | p.2.start = pt 0 ∧ p.2.trace ⊆ closure half ∧ p.2.Simple ∧ Far p.1 p.2} :=
    ((N4_3Start.measurableSet_start (pt 0)).preimage measurable_snd).inter
      (((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_snd).inter
        ((N4_5I.measurableSet_simple.preimage measurable_snd).inter measurableSet_far))
  refine ⟨{p | p.1.ready} ∩ (fun p : Sample => (p.1, p.2.1)) ⁻¹'
      {p : Word × Curve | p.2.start = pt 0 ∧ p.2.trace ⊆ closure half ∧ p.2.Simple ∧ Far p.1 p.2},
    ⟨(N42_1Fin.measurableSet_ready measurable_fst).inter (hm.preimage (by fun_prop)), fun p hp => hp.1, fun w hw => ?_⟩,
    fun p hp => ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩⟩
  have h1 := ae_path hk hw
  rw [← N15_6.paired_fst hk.1 hw.1] at h1
  filter_upwards [N4_1.ae_paired_geom hk.1 hw.1, ae_of_ae_map measurable_fst.aemeasurable h1] with z h2 h3
  exact ⟨hw, h2.1, h2.2, h3.1, h3.2⟩

end IGBlueprint.Lib.N62_8Fin
