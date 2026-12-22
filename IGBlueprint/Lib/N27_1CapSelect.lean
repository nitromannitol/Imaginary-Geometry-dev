import IGBlueprint.Lib.N27_1CapOpening

/-! Node 27.1 (board draft, igc-c2): **the measurable first-template cap selection.**

A *cover* is a countable family of small templates `T i` with compact targets `CV i ⊆ V`,
`CU i ⊆ U`, together with countable dense subsets `KI` of the closed inner cap and `KM` of the
middle cap. The selection set `sel i` asks that the measurable chart read `Gc` (`HullRead`) send
every point of `KI`, respectively `KM`, through the opening of `T i` into `CV i`, respectively
`CU i` (`test`). The cap event is `⋃ i, sel i`, and the index is the first passing template
(`exists_first`).

* `measurableSet_test`: each test is measurable (countably many measurable conditions with closed
  targets);
* `mapsTo_of_test`: at regular stop data a passed test gives the mapping condition on the whole
  cap. The chart is the frozen ray's exterior inverse there (`FrozenRead.chart_absolute`), it is
  continuous on the closed disc (`reciprocalDisk`), and the target is closed;
* `hφ_cover`: `hφ` at every radial-clock cap stop of the cover's selection rule, with no premise
  beyond the cover's own data, the candidate representation and the chain-stop start. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [local instance] N24_5.sph_borel'

namespace CapSelect

/-! ### First-index selection -/

/-- **The first index of a countable measurable family is measurable.** -/
theorem exists_first {X : Type} [MeasurableSpace X] {B : ℕ → Set X}
    (hB : ∀ i, MeasurableSet (B i)) :
    ∃ ι : X → ℕ, Measurable ι ∧ ∀ x ∈ ⋃ i, B i, x ∈ B (ι x) := by
  classical
  have hp : ∀ x, ∃ k, x ∈ B k ∨ x ∉ ⋃ i, B i := fun x => by
    by_cases hx : x ∈ ⋃ i, B i
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr hx⟩
  refine ⟨fun x => Nat.find (hp x),
    measurable_find hp fun k => (hB k).union (MeasurableSet.iUnion hB).compl, fun x hx => ?_⟩
  exact (Nat.find_spec (hp x)).resolve_right (not_not.2 hx)

/-! ### Chart tests -/

/-- The chart test of a template: the read chart sends every point of `K` through the opening
into `C`. -/
def test (Gc : Curve × ℂ → Sph) (ρ : ℝ) (T0 : CapOpening.Template) (K C : Set ℂ) :
    Set (ℝ × PlaneRay) :=
  ⋂ d ∈ K, (fun x => Gc (N22_1.prefixRead x, (CapOpening.opening ρ T0 x).f d)) ⁻¹' (pt '' C)

theorem isClosed_pt_image {C : Set ℂ} (hC : IsCompact C) : IsClosed (pt '' C : Set Sph) :=
  (hC.image OnePoint.continuous_coe).isClosed

theorem measurableSet_test {Gc : Curve × ℂ → Sph} (hGc : Measurable Gc) (ρ : ℝ)
    (T0 : CapOpening.Template) {K C : Set ℂ} (hK : K.Countable) (hC : IsCompact C) :
    MeasurableSet (test Gc ρ T0 K C) := by
  have hcl : MeasurableSet (pt '' C : Set Sph) := (isClosed_pt_image hC).measurableSet
  refine MeasurableSet.biInter hK fun d _ => ?_
  have hm : Measurable fun x : ℝ × PlaneRay =>
      Gc (N22_1.prefixRead x, (CapOpening.opening ρ T0 x).f d) :=
    hGc.fun_comp (N22_1.measurable_prefixRead.prodMk
      (CapOpening.measurable_f (ρ := ρ) (ι := fun _ => 0) (T := fun _ => T0) measurable_const d))
  exact hm hcl

theorem mem_closure_D {v : ℂ} (hv : ‖v‖ ≤ 1) : v ∈ closure D := by
  unfold D
  rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right]
  exact hv

theorem pt_mem_closure_disc {v : ℂ} (hv : ‖v‖ ≤ 1) : pt v ∈ closure disc :=
  image_closure_subset_closure_image OnePoint.continuous_coe ⟨v, mem_closure_D hv, rfl⟩

/-- The chart through an opening is continuous within any set of the closed upper half plane. -/
theorem continuousWithinAt_read {g : SphereMap} (hg : ContinuousOn g (closure disc)) {o : Opening}
    (hz : 0 < o.z.im) {K : Set ℂ} (hK : ∀ w ∈ K, 0 ≤ w.im) {w : ℂ} (hw : w ∈ K) :
    ContinuousWithinAt (fun w => g (pt (o.f w))) K w := by
  set F : ℂ → Sph := fun w => pt (o.f w) with hF
  have hmaps : MapsTo F K (closure disc) := fun w hw =>
    pt_mem_closure_disc (OpeningLift.norm_f_le_one o hz (hK w hw))
  have h1 : ContinuousAt F w :=
    ContinuousAt.comp_of_eq OnePoint.continuous_coe.continuousAt
      (OpeningLift.continuousAt_f o hz (hK w hw)) rfl
  exact (hg (F w) (hmaps hw)).comp h1.continuousWithinAt hmaps

/-- **A passed chart test gives the mapping condition** on the whole set, at regular stop data. -/
theorem mapsTo_of_test {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) {ρ : ℝ}
    {T0 : CapOpening.Template} (hz : 0 < T0.z.im) {K Kd C : Set ℂ} (hK : ∀ w ∈ K, 0 ≤ w.im)
    (hKd : Kd ⊆ K) (hdense : K ⊆ closure Kd) (hC : IsCompact C) {x : ℝ × PlaneRay}
    (hx : x ∈ test Gc ρ T0 Kd C) (hreg : RadCap.Reg x) :
    MapsTo (localCoord (x.2.inv x.1) ∘ (CapOpening.opening ρ T0 x).f) K C := by
  obtain ⟨e, hg, hc, hx2⟩ := hreg
  have hoz : 0 < (CapOpening.opening ρ T0 x).z.im := hz
  have hchart : ∀ w ∈ closure D, Gc (N22_1.prefixRead x, w) = x.2.inv x.1 (pt w) := by
    have h := FrozenRead.chart_absolute hGc hg hc (T := x.1) (s := x.1) le_rfl
    rw [← hx2] at h
    exact h
  have hat := FrozenRead.atTip_absolute hg (T := x.1) (s := x.1) le_rfl
  rw [← hx2] at hat
  have hgc : ContinuousOn (x.2.inv x.1) (closure disc) := hat.1.2
  have hd : MapsTo (fun w => x.2.inv x.1 (pt ((CapOpening.opening ρ T0 x).f w))) Kd
      (pt '' C) := by
    intro d hd
    have h1 := mem_iInter₂.1 hx d hd
    have hf : (CapOpening.opening ρ T0 x).f d ∈ closure D :=
      mem_closure_D (OpeningLift.norm_f_le_one _ hoz (hK d (hKd hd)))
    show x.2.inv x.1 (pt ((CapOpening.opening ρ T0 x).f d)) ∈ pt '' C
    rw [← hchart _ hf]
    exact h1
  intro w hw
  have hcw : ContinuousWithinAt (fun w => x.2.inv x.1 (pt ((CapOpening.opening ρ T0 x).f w)))
      Kd w :=
    (continuousWithinAt_read hgc hoz hK hw).mono hKd
  have hmem : x.2.inv x.1 (pt ((CapOpening.opening ρ T0 x).f w)) ∈ pt '' C := by
    have h := hcw.mem_closure (hdense hw) hd
    rwa [(isClosed_pt_image hC).closure_eq] at h
  obtain ⟨c, hcC, hc⟩ := hmem
  show value (x.2.inv x.1 (pt ((CapOpening.opening ρ T0 x).f w))) ∈ C
  rw [← hc]
  exact hcC

/-! ### Covers -/

/-- A cap cover: templates with compact targets, and countable dense subsets of the caps. -/
structure Cover where
  T : ℕ → CapOpening.Template
  CV : ℕ → Set ℂ
  CU : ℕ → Set ℂ
  KO : Set ℂ
  KM : Set ℂ
  G : ℕ → Set (ℝ × PlaneRay)

/-- The validity of a cover for a nest and two windows. -/
structure Cover.Valid (c : Cover) (N : Nest) (V U : Window) : Prop where
  small : ∀ i, CapOpening.Small N (c.T i)
  cv : ∀ i, IsCompact (c.CV i)
  cu : ∀ i, IsCompact (c.CU i)
  cvV : ∀ i, c.CV i ⊆ points V
  cuU : ∀ i, c.CU i ⊆ points U
  koC : c.KO.Countable
  kmC : c.KM.Countable
  ko : c.KO ⊆ closure (points N.outer.inside)
  kod : closure (points N.outer.inside) ⊆ closure c.KO
  km : c.KM ⊆ points N.middle.inside
  kmd : points N.middle.inside ⊆ closure c.KM
  gm : ∀ i, MeasurableSet (c.G i)

/-- The selection set of the `i`-th template. -/
def Cover.sel (c : Cover) (Gc : Curve × ℂ → Sph) (ρ : ℝ) (i : ℕ) : Set (ℝ × PlaneRay) :=
  test Gc ρ (c.T i) c.KO (c.CV i) ∩ test Gc ρ (c.T i) c.KM (c.CU i) ∩
    {x | x.2 ∈ N20_0.planeCont} ∩ c.G i

/-- The cap event of a cover. -/
def Cover.event (c : Cover) (Gc : Curve × ℂ → Sph) (ρ : ℝ) : Set (ℝ × PlaneRay) :=
  ⋃ i, c.sel Gc ρ i

theorem measurableSet_sel {c : Cover} {N : Nest} {V U : Window} (hc : c.Valid N V U)
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc) (ρ : ℝ) (i : ℕ) :
    MeasurableSet (c.sel Gc ρ i) :=
  (((measurableSet_test hGcm ρ (c.T i) hc.koC (hc.cv i)).inter
    (measurableSet_test hGcm ρ (c.T i) hc.kmC (hc.cu i))).inter
    (N20_0.measurableSet_planeCont.preimage measurable_snd)).inter (hc.gm i)

theorem measurableSet_event {c : Cover} {N : Nest} {V U : Window} (hc : c.Valid N V U)
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc) (ρ : ℝ) : MeasurableSet (c.event Gc ρ) :=
  MeasurableSet.iUnion (measurableSet_sel hc hGcm ρ)

/-- **The first-template index of a cover.** -/
theorem exists_index {c : Cover} {N : Nest} {V U : Window} (hc : c.Valid N V U)
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc) (ρ : ℝ) :
    ∃ ι : ℝ × PlaneRay → ℕ, Measurable ι ∧ ∀ x ∈ c.event Gc ρ, x ∈ c.sel Gc ρ (ι x) :=
  exists_first (measurableSet_sel hc hGcm ρ)

theorem z_pos_of_small {N : Nest} {T0 : CapOpening.Template} (h : CapOpening.Small N T0) :
    0 < T0.z.im := by
  obtain ⟨hR, hz, -⟩ := h
  linarith

/-- **The word conditions of a cover**: on the `i`-th word set, at regular stop data, the
template opening is valid, unforced and has a ready word. These conditions do not involve the chart;
they are asked of the measurable sets `c.G i` of the cover. -/
def Cover.Words (c : Cover) (ρ : ℝ) : Prop :=
  ∀ i, ∀ x ∈ c.G i, RadCap.Reg x → (CapOpening.opening ρ (c.T i) x).valid ∧
    (CapOpening.opening ρ (c.T i) x).unforced ∧ (CapOpening.opening ρ (c.T i) x).word.ready

/-- A small template point lies off the closed outer cap. -/
theorem z_not_mem_of_small {N : Nest} {T0 : CapOpening.Template} (h : CapOpening.Small N T0) :
    T0.z ∉ closure (points N.outer.inside) := by
  intro hz
  obtain ⟨hR, hzim, hK⟩ := h
  have h1 := hK hz
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 : T0.z.im ≤ ‖T0.z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  linarith

theorem closure_outer_im {N : Nest} (hN : N.valid) :
    ∀ w ∈ closure (points N.outer.inside), 0 ≤ w.im := by
  have hcl : closure (points N.outer.inside) ⊆ {w : ℂ | 0 ≤ w.im} :=
    closure_minimal (fun v hv => (im_pos_of_mem hN.2.2.1 hv).le)
      (isClosed_le continuous_const Complex.continuous_im)
  exact fun w hw => hcl hw

theorem inner_sub_outer {N : Nest} (hN : N.valid) :
    closure (points N.inner.inside) ⊆ closure (points N.outer.inside) :=
  closure_mono ((points_subset_of_within hN.2.2.2.1).trans (points_subset_of_within hN.2.2.2.2))

/-- **A selected template maps the closed outer cap into the exit window**, through the actual
plane chart at regular stop data. -/
theorem mapsTo_outer {N : Nest} {V U : Window} (hN : N.valid) {c : Cover} (hc : c.Valid N V U)
    {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) {ρ : ℝ} {i : ℕ}
    {x : ℝ × PlaneRay} (hx : x ∈ c.sel Gc ρ i) (hreg : RadCap.Reg x) :
    MapsTo (localCoord (x.2.inv x.1) ∘ (CapOpening.opening ρ (c.T i) x).f)
      (closure (points N.outer.inside)) (points V) :=
  (mapsTo_of_test hGc (z_pos_of_small (hc.small i)) (closure_outer_im hN) hc.ko hc.kod (hc.cv i)
    hx.1.1.1 hreg).mono_right (hc.cvV i)

/-- **A selected template maps the middle cap into the window**, at regular stop data. -/
theorem mapsTo_middle {N : Nest} {V U : Window} (hN : N.valid) {c : Cover} (hc : c.Valid N V U)
    {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) {ρ : ℝ} {i : ℕ}
    {x : ℝ × PlaneRay} (hx : x ∈ c.sel Gc ρ i) (hreg : RadCap.Reg x) :
    MapsTo (localCoord (x.2.inv x.1) ∘ (CapOpening.opening ρ (c.T i) x).f)
      (points N.middle.inside) (points U) :=
  (mapsTo_of_test hGc (z_pos_of_small (hc.small i))
    (fun w hw => (im_pos_of_mem hN.2.1 hw).le) hc.km hc.kmd (hc.cu i)
    hx.1.1.2 hreg).mono_right (hc.cuU i)

/-- **`hφ` at every radial-clock cap stop of a cover's selection rule.** -/
theorem hφ_cover {p : Seed} {m : ℂ → ℝ} {U V : Window} (hp : p.good)
    (hrep : ExitPassive.CandidateRep p m V U) {N : Nest} (hN : N.valid) {c : Cover}
    (hc : c.Valid N V U) {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc)
    (hGc : FieldRead.PrefixChartRead Gc) {ι : ℝ × PlaneRay → ℕ} (hι : Measurable ι)
    (hsel : ∀ x ∈ c.event Gc p.ρ, x ∈ c.sel Gc p.ρ (ι x))
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {σ0 : PlaneRay → ℝ} (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) (n : ℕ)
    (c0 : Curve × Fld N.middle.inside) :
    AEMeasurable (fun z : (ℝ × PlaneRay) × ExitPair U =>
        readOn (c.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (c.T (ι x)) x) N p c0 z.1 z.2)
      ((exitJoint p m V U).map fun y =>
        (stopData (RadCap.capSeq σ0 (c.event Gc p.ρ)
          (fun x => CapOpening.opening p.ρ (c.T (ι x)) x) N n) y, id y)) :=
  CapOpening.hφ_templates hp hrep hι hN hc.small (measurableSet_event hc hGcm p.ρ)
    (fun x hx => (hsel x hx).1.2)
    (fun x hx hreg => (mapsTo_outer hN hc hGc (hsel x hx) hreg).mono_left (inner_sub_outer hN))
    (fun x hx hreg => mapsTo_middle hN hc hGc (hsel x hx) hreg) hV0 hb hσ0 h0 n c0

/-- Countable dense subsets of the caps exist. -/
theorem exists_dense (K : Set ℂ) : ∃ Kd ⊆ K, Kd.Countable ∧ K ⊆ closure Kd :=
  (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset

end CapSelect

end IGBlueprint.Lib.N27_1
