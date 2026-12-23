import IGBlueprint.Lib.N72_8FinMirStp
import IGBlueprint.Lib.N63_3FinMir
import IGBlueprint.Lib.N63_3FinStr
import IGBlueprint.Lib.N59_1FinTrkLaw

/-!
# Node 72.8, `MirStep`: the mirrored field gives the mirrored walk

`Eqs`: a measurable form of the equality of two stages. `ae_sync`: for a ready word the sampler of the mirrored word and field is almost surely the mirrored stage.
`twin_stages`, `twin_result`: almost surely all states of the mirrored program in the mirrored field are the mirrored states.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Mi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (reflStage reflStage_reflStage)
open IGBlueprint.Lib.N8_4Fin (mir)
open IGBlueprint.Lib.N43_3Fin (flip)
open IGBlueprint.Lib.N63_6Fin (mst mst_valid)
open IGBlueprint.Lib.N42_1Fin (Path ae_path sampler)
open IGBlueprint.Lib.N4_1Stage
open InteractingSLE.Sec2.Assembly (dyad)

/-- The regular stages. -/
def Rgl : Set Stage := {a | DriveCont a} ∩ {a | Continuous a.η}

theorem meas_rgl : MeasurableSet Rgl := measurableSet_driveCont.inter PathMeasurable.measurableSet_cont

/-- Equality of two regular stages. -/
def Eqs : Set (Stage × Stage) :=
  {p | p.1 ∈ Rgl} ∩ {p | p.2 ∈ Rgl} ∩ {p | p.1.life = p.2.life} ∩ (⋂ n, ⋂ k, {p | p.1.W (dyad n k) = p.2.W (dyad n k)}) ∩
    (⋂ s, ⋂ i, ⋂ n, ⋂ k, {p | p.1.V s i (dyad n k) = p.2.V s i (dyad n k)}) ∩ (⋂ n, ⋂ k, {p | p.1.η (dyad n k) = p.2.η (dyad n k)})

theorem meas_eqs : MeasurableSet Eqs := by
  have h1 : Measurable fun p : Stage × Stage => p.1 := measurable_fst
  have h2 : Measurable fun p : Stage × Stage => p.2 := measurable_snd
  refine (((((meas_rgl.preimage h1).inter (meas_rgl.preimage h2)).inter
    (measurableSet_eq_fun (PathMeasurable.measurable_life.comp h1) (PathMeasurable.measurable_life.comp h2))).inter ?_).inter ?_).inter ?_
  · exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => measurableSet_eq_fun ((measurable_W_at _).comp h1) ((measurable_W_at _).comp h2)
  · have key : ∀ s : Side, MeasurableSet (⋂ i, ⋂ n, ⋂ k, {p : Stage × Stage | p.1.V s i (dyad n k) = p.2.V s i (dyad n k)}) := fun s =>
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
        measurableSet_eq_fun ((measurable_V_at _ _ _).comp h1) ((measurable_V_at _ _ _).comp h2)
    have e : (⋂ s, ⋂ i, ⋂ n, ⋂ k, {p : Stage × Stage | p.1.V s i (dyad n k) = p.2.V s i (dyad n k)}) =
        (⋂ i, ⋂ n, ⋂ k, {p : Stage × Stage | p.1.V .left i (dyad n k) = p.2.V .left i (dyad n k)}) ∩
          ⋂ i, ⋂ n, ⋂ k, {p : Stage × Stage | p.1.V .right i (dyad n k) = p.2.V .right i (dyad n k)} := by
      refine Subset.antisymm (fun p hp => ⟨mem_iInter.1 hp .left, mem_iInter.1 hp .right⟩) fun p hp => mem_iInter.2 fun s => ?_
      cases s
      · exact hp.1
      · exact hp.2
    rw [e]
    exact (key .left).inter (key .right)
  · exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      measurableSet_eq_fun ((PathMeasurable.measurable_eta_at _).comp h1) ((PathMeasurable.measurable_eta_at _).comp h2)

theorem self_eqs {a : Stage} (h : a ∈ Rgl) : (a, a) ∈ Eqs := by
  refine ⟨⟨⟨⟨⟨h, h⟩, rfl⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp

theorem eq_of_eqs {a b : Stage} (h : (a, b) ∈ Eqs) : a = b := by
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hl⟩, hW⟩, hV⟩, hE⟩ := h
  simp only [mem_iInter, mem_ofPred_eq] at hW hV hE
  exact stage_ext (eq_of_dyad h1.1 h3.1 hW) (funext fun s => funext fun i => eq_of_dyad (h1.2 s i) (h3.2 s i) (hV s i)) hl (eq_of_dyad_complex h2 h4 hE)

theorem ae_rgl {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : ∀ᵐ a ∂coupled k w, a.1 ∈ Rgl := by
  obtain ⟨e, X, h, ⟨-, -, hae⟩, hXh, hlaw⟩ := N4_1.coupled_spec hk hw
  rw [← hlaw]
  refine (ae_map_iff hXh (meas_rgl.preimage measurable_fst)).2 ?_
  filter_upwards [hae] with ω hω
  exact ⟨⟨hω.1.1, hω.1.2.1⟩, (PathMeasurable.good_of_generated hω.2).1⟩

/-- The strands whose mirrored word and field give the mirrored stage. -/
def Syn (k : ℝ) : Set (Word × (Stage × HField)) := {x | (sampleStage (k, x.1.swap, flip x.2.2), reflStage x.2.1) ∈ Eqs}

theorem meas_syn (k : ℝ) : MeasurableSet (Syn k) := by
  refine meas_eqs.preimage (Measurable.prodMk (sampler.1.comp ?_) (N1_1.measurable_reflStage.comp (measurable_fst.comp measurable_snd)))
  exact measurable_const.prodMk ((N63_3Fin.meas_swap.comp measurable_fst).prodMk (N43_3Fin.meas_flip.comp (measurable_snd.comp measurable_snd)))

theorem ae_sync {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) : ∀ᵐ p ∂coupled k w, (w, p) ∈ Syn k := by
  have h1 := sampler.2 k hk w.swap (N5_4.swap_ready w hw)
  have h2 := ae_rgl hk.1 (N5_4.swap_ready w hw).1
  rw [← N63_3Fin.coupled_swap hk.1 hw.1] at h1 h2
  have h3 := ae_of_ae_map N63_3Fin.meas_turnover.aemeasurable h1
  have h4 := ae_of_ae_map N63_3Fin.meas_turnover.aemeasurable h2
  filter_upwards [h3, h4] with p h5 h6
  show (sampleStage (k, w.swap, flip p.2), reflStage p.1) ∈ Eqs
  have h7 : sampleStage (k, w.swap, flip p.2) = reflStage p.1 := h5
  rw [h7]
  exact self_eqs h6

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField}

theorem tw_zero (hb : b.valid) : Tw (Outward.atStage k b u h 0) (Outward.atStage k (mst b) (mP u) (flip h) 0) := by
  refine ⟨?_, rfl, neg_zero.symm, rfl, rfl, fun _ => ⟨fun z _ => ?_, ?_, ?_⟩⟩
  · show Curve.const (realPt 0) = mir (.const (realPt 0))
    rw [N9_4Fin.mir_const, N8_4Fin.mirror_real, neg_zero]
  · have h1 := trans_mir 0 z
    rw [neg_zero] at h1
    exact h1
  · have h1 := word_mst hb k 0 0
    rwa [neg_zero] at h1
  · show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) (flip h) = flip (pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h)
    rw [N42_1Fin.pullAdd_zero, N42_1Fin.pullAdd_zero]

/-- **All states of the mirrored walk are the mirrored states.** -/
theorem twin_stages (hk : flowing k) (hb : b.valid) (hp : Path k b u h) (hp' : Path k (mst b) (mP u) (flip h))
    (hE : ∀ n, N59_1Fin.LaunchE k (Syn k) u (Outward.atStage k b u h n)) (n : ℕ) :
    Tw (Outward.atStage k b u h n) (Outward.atStage k (mst b) (mP u) (flip h) n) := by
  induction n with
  | zero => exact tw_zero hb
  | succ n ih =>
    rw [N42_1Fin.atStage_succ, N42_1Fin.atStage_succ]
    exact ih.step hk (hp.st n) (hp.launch n) (hp'.launch n) fun i hi hr => eq_of_eqs (hE n i hi hr)

theorem twin_result (hk : flowing k) (hb : b.valid) (hp : Path k b u h) (hp' : Path k (mst b) (mP u) (flip h))
    (hE : ∀ n, N59_1Fin.LaunchE k (Syn k) u (Outward.atStage k b u h n)) :
    Tw (Outward.result k b u h) (Outward.result k (mst b) (mP u) (flip h)) := by
  have h1 := twin_stages hk hb hp hp' hE
  have h2 : Outward.count k (mst b) (mP u) (flip h) = Outward.count k b u h := by
    unfold Outward.count
    congr 1
    ext n
    exact (h1 n).ended u
  unfold Outward.result
  rw [h2]
  exact h1 _

/-- **Almost surely the mirrored program in the mirrored field walks along the mirrored path.** -/
theorem ae_twin (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) (hu' : (mP u).valid) (ha' : (mst b).permits k (mP u)) :
    ∀ᵐ h ∂b.law, Tw (Outward.result k b u h) (Outward.result k (mst b) (mP u) (flip h)) := by
  have h1 := ae_path hk (mst_valid hb) hu' ha'
  rw [← N43_3Fin.law_flip hb (mst_valid hb) fun x _ => by show -b.value (- -x) = _; rw [neg_neg]] at h1
  filter_upwards [ae_path hk hb hu ha, ae_of_ae_map N43_3Fin.meas_flip.aemeasurable h1,
    N59_1Fin.ae_launchE hk hb hu ha (meas_syn k) fun w hw => ae_sync ⟨hk.1, hk.2.le⟩ hw] with h h2 h3 h4
  exact twin_result hk hb h2 h3 h4

end IGBlueprint.Lib.N72_8Fin.Mi
