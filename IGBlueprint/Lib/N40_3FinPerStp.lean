import IGBlueprint.Lib.N40_3FinRecTra

/-!
# Node 40.3: the state of a run at a random stop

`cutV`: the state and the disk pair at a stop of the path after the state. `cutV_null`: a set which is null at every good
state is null after the stop. `transferC`: from fixed states to the run, for every such cut.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}

/-- The state and the disk pair at the time `V y d` after the state `y`. -/
def cutV (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (V : St → Radial → ℝ≥0) (x : St × DiskPair) : St × DiskPair :=
  (ctS S j (V x.1 (radC x.2.1)) x.1 (radC x.2.1), ctD p (V x.1 (radC x.2.1)) x.2)

/-- A measurable stop of the path after every good state. -/
structure Stp (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (V : St → Radial → ℝ≥0) : Prop where
  meas : Measurable fun x : St × Radial => V x.1 (radC x.2)
  stop : ∀ y e, Held S j y e → RecordStop (rlaw p y.2.2.2.2) Radial.past (V y)

theorem measurable_ctD_of {Ω : Type} [MeasurableSpace Ω] {v : Ω → ℝ≥0} {X : Ω → DiskPair} (hv : Measurable v)
    (hX : Measurable X) : Measurable fun ω => ctD p (v ω) (X ω) := by
  have h4 : Measurable fun ω => (v ω, (X ω).1) := hv.prodMk hX.fst
  have h1 : Measurable fun ω => ((X ω).2, (v ω, (X ω).1)) := hX.snd.prodMk h4
  have h2 := N21_2Fin.measurable_rechart p.a p.σ p.b
  have h3 : Measurable fun ω => (radC (X ω).1).rechart p.a p.σ p.b (v ω) (X ω).2 :=
    Measurable.comp (g := fun y : DiskField × (ℝ≥0 × Radial) => (radC y.2.2).rechart p.a p.σ p.b y.2.1 y.1)
      (f := fun ω => ((X ω).2, (v ω, (X ω).1))) h2 h1
  have h5 : Measurable fun ω => (radC (X ω).1).rest (v ω) :=
    Measurable.comp (g := fun x : ℝ≥0 × Radial => (radC x.2).rest x.1) (f := fun ω => (v ω, (X ω).1))
      N21_2Fin.measurable_radC_rest h4
  exact Measurable.prodMk h5 h3

theorem measurable_cutV {V : St → Radial → ℝ≥0} (hV : Stp p S j V) : Measurable (cutV p S j V) := by
  have h1 : Measurable fun x : St × DiskPair => V x.1 (radC x.2.1) :=
    hV.meas.comp (measurable_fst.prodMk measurable_snd.fst)
  exact (measurable_ctS_of measurable_fst measurable_snd.fst h1).prodMk (measurable_ctD_of h1 measurable_snd)

/-- **A null set after the stop is null before it.** -/
theorem cutV_null (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) {V : St → Radial → ℝ≥0} (hV : Stp p S j V)
    {M : Set (St × DiskPair)} (hM : Nul3 p S j M) : Nul3 p S j (cutV p S j V ⁻¹' M) := by
  refine ⟨measurable_cutV hV hM.1, fun y ⟨e, hy⟩ => ?_⟩
  have hq : 0 < p.q := hp.2.2.1.1
  set a := y.2.2.2.2 with ha
  have ho : a.ordered := hy.ord
  have hj := hs.shp.lt
  have hfr' := ae_dlaw_fst hq ho (hs.ae_from hp hy.shp ho)
  have := isProb_dlaw (p := p) hq ho
  obtain ⟨-, -, W, -, hW⟩ := (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hq).2 a ho
  have hG := (hW _ (hV.stop y e hy)).2.2
  have hu : (dlaw p a).restrict {x | (V y x.1 : ℝ≥0∞) < x.1.life} = dlaw p a := by
    rw [Measure.restrict_congr_set (t := univ) (eventuallyEqSet_univ.2 ?_), Measure.restrict_univ]
    filter_upwards [hfr'] with x hx
    show _ < x.1.life
    rw [hx.reg.life]; exact ENNReal.coe_lt_top
  rw [hu] at hG
  let Φ : (ℝ≥0 × PastR × CircleWord) × DiskPair → St × DiskPair := fun z => (ctR j y z.1, z.2)
  have hΦ : Measurable Φ := ((measurable_ctR _ _).comp measurable_fst).prodMk measurable_snd
  have h1 := N8_1Fin.ae_of_given hG (hΦ hM.1.compl) (by
    filter_upwards [hfr'] with x hx
    have h2 := hM.2 _ ⟨_, Held.cut hy hj hx (V y x.1)⟩
    have h3 : (ctS S j (V y x.1) y x.1).2.2.2.2 = x.1.atCut a (V y x.1) := by rw [ha, atCut_eq_wd hy.shp]; rfl
    rw [h3] at h2
    filter_upwards [h2] with g hg
    show (ctR j y (x.1.record a (V y x.1)), _) ∉ M
    rw [ctR_record hy.shp]
    exact hg)
  filter_upwards [h1, hfr'] with x h4 h5
  have h6 : radC x.1 = x.1 := radC_of_mem h5.reg.cont
  have h7 : (ctR j y (x.1.record a (V y x.1)),
    (x.1.rest (V y x.1), x.1.rechart (a.strength p.q) (chi p.q) p.b (V y x.1) x.2)) ∉ M := h4
  rw [ctR_record hy.shp, hs.strength hy.shp] at h7
  show (ctS S j (V y (radC x.1)) y (radC x.1), ctD p (V y (radC x.1)) x) ∉ M
  unfold ctD
  rw [h6]
  exact h7

/-- A cut is a measurable map which pulls null sets back to null sets, and only reads the state without its list. -/
structure Cutm (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (C : St × DiskPair → St × DiskPair) : Prop where
  meas : Measurable C
  null : ∀ M, Nul3 p S j M → Nul3 p S j (C ⁻¹' M)

theorem Cutm.comp {C C' : St × DiskPair → St × DiskPair} (h : Cutm p S j C) (h' : Cutm p S j C') : Cutm p S j (C ∘ C') :=
  ⟨h.meas.comp h'.meas, fun M hM => h'.null _ (h.null M hM)⟩

theorem cutm_time (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) {v : St → ℝ≥0} (hv : Measurable v) :
    Cutm p S j fun x => (ctS S j (v x.1) x.1 (radC x.2.1), ctD p (v x.1) x.2) :=
  ⟨(measurable_ctS hv).prodMk (measurable_ctD hv), fun _ hM => cut_null hp hs hv hM⟩

theorem cutm_stop (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) {V : St → Radial → ℝ≥0} (hV : Stp p S j V) :
    Cutm p S j (cutV p S j V) := ⟨measurable_cutV hV, fun _ hM => cutV_null hp hs hV hM⟩

/-- The pair of a run after a cut. -/
def after (F : CircleWord → DiskField → Radial) (C : St × DiskPair → St × DiskPair) (x : St × DiskField) : St × DiskPair :=
  C (x.1, (rd F x, x.2))

theorem measurable_after (hF : Choice p F) {C : St × DiskPair → St × DiskPair} (hC : Cutm p S j C) :
    Measurable (after F C) :=
  hC.meas.comp (measurable_fst.prodMk ((measurable_rawF hF).prodMk measurable_snd))

/-- **Null sets after a cut are not met by the run.** -/
theorem after_null (hp : p.sector K) (hF : Choice p F) (W : End p (WPField p.r))
    (hW : ∀ N, Nul p W.S W.j N → ∀ᵐ x ∂wpField p.r, W.X x ∉ N) {C : St × DiskPair → St × DiskPair} (hC : Cutm p W.S W.j C)
    {M : Set (St × DiskPair)} (hM : Nul3 p W.S W.j M) : ∀ᵐ x ∂wpField p.r, after F C (W.X x) ∉ M :=
  hW _ (read_null hF hp W.stage (hC.null M hM))

end IGBlueprint.Lib.N40_3Fin
