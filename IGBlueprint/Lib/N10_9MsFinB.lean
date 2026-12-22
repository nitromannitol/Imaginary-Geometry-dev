import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 10.9: a side run with random data is measurable

A middle path `M` and a field `H` whose law, given observations that determine the wall seen from the side
disk, is that of the pass. `all_meas`: the two walks. `used_null`, `stoch_null`, `piece_meas`: the pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (imgB measurable_imgB Rec endAt measurable_endAt arcH measurable_arcH)
open IGBlueprint.Lib.N3_2 (wallChart measurable_wallChart wallChart_and_fit fillChart fill_cont)
open IGBlueprint.Lib.N9_3Fin (step_past piece_facts pieceOf)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### The arcs of the cursors grow -/

/-- **The next arc is an extension in the closed half-plane.** -/
theorem grow {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h : (p.cursor n).done = false) :
    (p.cursor n).past.Prefix (p.cursor (n + 1)).past ∧ (p.cursor (n + 1)).past.trace ⊆ closure half := by
  have hS := (st_all hk hu hR n h).1
  obtain ⟨h1, h2, -⟩ := piece_facts (hR n h)
  obtain ⟨h4, -, h5⟩ := map_facts h2 hS.trav.emb.cont
  have hj : (p.cursor n).past.finish = ((pieceOf p.k p.side (p.cursor n)).map (p.cursor n).chart).start := by
    rw [h4, h1, hS.trav.tip]
  rw [cursor_succ, step_past h]
  refine ⟨prefix_join hj, ?_⟩
  rw [trace_join hj, h5]
  rintro q (hq | ⟨y, hy, rfl⟩)
  · exact hS.trav.walk.sub hq
  · exact hS.trav.emb.maps (h2 hy)

/-- The segment number `m`, read from the history. -/
def seg (E : ℕ → Rec) (m : ℕ) : Curve := aft ((E (m + 1)).1, (E m).1)

theorem measurable_seg (m : ℕ) : Measurable fun E : ℕ → Rec => seg E m :=
  measurable_aft.comp ((measurable_fst.comp (measurable_pi_apply (m + 1))).prodMk
    (measurable_fst.comp (measurable_pi_apply m)))

theorem seg_eq {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h : n < p.length) : (p.cursor (n + 1)).past.after (p.cursor n).past = seg p.endHistory n ∧
      (seg p.endHistory n).trace ⊆ closure half := by
  have h1 : (p.cursor n).done = false := by
    rw [← Bool.not_eq_true]
    exact fun h2 => Nat.notMem_of_lt_sInf h h2
  obtain ⟨h2, h3⟩ := grow hk hu hR h1
  have h4 := after_eq h2
  refine ⟨h4, ?_⟩
  show (aft ((p.cursor (n + 1)).past, (p.cursor n).past)).trace ⊆ _
  rw [← h4]
  exact (aft_trace h2).trans h3

/-! ### The chart of a side disk -/

/-- The chart of the side disk is a Borel function of the middle path. -/
theorem disk_chart {M : Curve} (hM : Middle M) (s : Side) :
    EqOn (fillChart (wallChart s M)) (incident M s.sign).chart (closure half) ∧ Emb (incident M s.sign).chart := by
  have h1 := N9_4Fin.middle_opp hM s
  obtain ⟨h2, h3⟩ := side1_incident (s := s.opp) h1.walk hM.2.1 hM.1.2.1
  have e : s.opp.opp = s := by cases s <;> rfl
  rw [e] at h2 h3
  exact ⟨(wallChart_and_fit h2).1, h3.emb⟩

theorem map_img {F : N3_2.BankMap} {f : SphereMap} (hF : EqOn (fillChart F) f (closure half)) {c : Curve}
    (hc : c.trace ⊆ closure half) : c.map f = imgB (F, c) := by
  rw [imgB_eq hc]
  exact (N17_2Chart.map_congr hc hF).symm

theorem img_sub {F : N3_2.BankMap} {f : SphereMap} (hF : EqOn (fillChart F) f (closure half)) (hf : Emb f)
    {c : Curve} (hc : c.trace ⊆ closure half) : (imgB (F, c)).trace ⊆ closure half := by
  rw [← map_img hF hc, (map_facts hc hf.cont).2.2]
  rintro _ ⟨p, hp, rfl⟩
  exact hf.maps (hc hp)

/-- The chart of the second pass, applied to a curve. -/
theorem map_img2 {F G : N3_2.BankMap} {f g : SphereMap} (hF : EqOn (fillChart F) f (closure half))
    (hG : EqOn (fillChart G) g (closure half)) (hf : Emb f) (hg : Emb g) {c : Curve}
    (hc : c.trace ⊆ closure half) :
    (c.map (g ∘ exchange)).trace ⊆ closure half ∧ c.map (g ∘ exchange) = imgB (G, c.map exchange) ∧
      c.map (f ∘ g ∘ exchange) = imgB (F, imgB (G, c.map exchange)) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have h1 : (c.map exchange).trace ⊆ closure half := by
    rw [(map_facts hc hex).2.2]
    rintro _ ⟨p, hp, rfl⟩
    exact N17_2Raw.mapsTo_exchange (hc hp)
  have h2 : c.map (g ∘ exchange) = (c.map exchange).map g :=
    (N17_2Chart.map_map hK hK hc hex N17_2Raw.mapsTo_exchange hg.cont).symm
  have h3 : ContinuousOn (g ∘ exchange) (closure half) := hg.cont.comp hex N17_2Raw.mapsTo_exchange
  have h4 : MapsTo (g ∘ exchange) (closure half) (closure half) := hg.maps.comp N17_2Raw.mapsTo_exchange
  have h5 : c.map (f ∘ g ∘ exchange) = (c.map (g ∘ exchange)).map f :=
    (N17_2Chart.map_map hK hK hc h3 h4 hf.cont).symm
  have h6 := img_sub hG hg h1
  rw [map_img hG h1] at h2
  refine ⟨h2 ▸ h6, h2, ?_⟩
  rw [h5, h2, map_img hF h6]

/-! ### Random data -/

section Run

variable {Ω 𝒴 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒴] {P : Measure Ω} [IsFiniteMeasure P]
  {k : ℝ} {s : Side} {Y : Ω → 𝒴} {u : Wall} {M : Ω → Curve} {H : Ω → HField}

/-- The run with random data. -/
def rn (k : ℝ) (s : Side) (u : Wall) (M : Ω → Curve) (ω : Ω) : SideRun := ⟨k, s, u, M ω⟩

/-- The wall seen from the side disk. -/
def uD (s : Side) (u : Wall) (M : Ω → Curve) (ω : Ω) : Wall := u.inSide (incident (M ω) s.sign)

theorem inSide_valid {c : Curve} (hc : Middle c) (s : Side) {u : Wall} (hu : u.valid) :
    (u.inSide (incident c s.sign)).valid := by
  obtain ⟨T, h0, h1⟩ := N8_1Fin.inSide_eq_mv hc s
  rw [h1 u hu]
  exact N8_1Fin.mvU_valid h0 hu

/-- What is assumed of the data `(Y, M, H)`: the field has the law of the pass along the wall seen from the
side disk, given the observation `Y` and this wall. -/
structure Dat (P : Measure Ω) (k : ℝ) (s : Side) (Y : Ω → 𝒴) (u : Wall) (M : Ω → Curve) (H : Ω → HField) : Prop where
  ord : ordinary k
  val : u.valid
  mM : AEMeasurable M P
  mid : ∀ᵐ ω ∂P, Middle (M ω)
  law : CL P (fun ω => (Y ω, uD s u M ω)) H (kap0 𝒴 k s)

omit [IsFiniteMeasure P] in
theorem Dat.vU (D : Dat P k s Y u M H) : ∀ᵐ ω ∂P, (uD s u M ω).valid :=
  D.mid.mono fun _ h => inSide_valid h s D.val

/-- The history of the pass number `b`. -/
def hs (r : SideRun) (h : HField) (b : Bool) : ℕ → Rec := (r.pass h (b, 0)).endHistory

/-- **The histories are measurable.** -/
theorem hs_meas (D : Dat P k s Y u M H) (b : Bool) : AEMeasurable (fun ω => hs (rn k s u M ω) (H ω) b) P := by
  cases b
  · exact (measurable_snd.comp measurable_fst).comp_aemeasurable (pass_noise D.ord D.vU D.law).mF
  · exact (measurable_snd.comp measurable_fst).comp_aemeasurable
      (pass_noise D.ord (ae_flip_valid D.ord D.vU D.law) (second D.ord D.vU D.law)).mF

theorem used_null (D : Dat P k s Y u M H) (i : Leg) :
    NullMeasurableSet {ω | (rn k s u M ω).used (H ω) i} P :=
  (measurable_endAt.comp_aemeasurable (hs_meas D i.1)).nullMeasurableSet_preimage (measurableSet_Ioi (a := i.2))

theorem stoch_null (D : Dat P k s Y u M H) (i : Leg) :
    NullMeasurableSet {ω | (rn k s u M ω).stochastic (H ω) i} P := by
  refine (used_null D i).inter ?_
  have h1 : Measurable fun E : ℕ → Rec => (E i.2).2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i.2))
  exact (h1.comp_aemeasurable (hs_meas D i.1)).nullMeasurableSet_preimage measurableSet_rdy

/-- What holds almost surely for the charts and the passes. -/
theorem ae_facts (D : Dat P k s Y u M H) : ∀ᵐ ω ∂P,
    (EqOn (fillChart (wallChart s (M ω))) (rn k s u M ω).disk.chart (closure half) ∧ Emb (rn k s u M ω).disk.chart) ∧
    (EqOn (fillChart (wallChart s.opp ((rn k s u M ω).up (H ω)).arc)) ((rn k s u M ω).up (H ω)).retained.chart
      (closure half) ∧ Emb ((rn k s u M ω).up (H ω)).retained.chart) ∧
    ((rn k s u M ω).up (H ω)).arc.trace ⊆ closure half ∧ ((rn k s u M ω).up (H ω)).down.arc.trace ⊆ closure half ∧
    ∀ b : Bool, ((rn k s u M ω).pass (H ω) (b, 0)).data.valid ∧ Regular ((rn k s u M ω).pass (H ω) (b, 0)) := by
  filter_upwards [D.mid, D.vU, ae_two D.ord D.vU D.law, ae_regular' D.ord D.vU D.law,
    ae_flip_valid D.ord D.vU D.law, ae_regular' D.ord (ae_flip_valid D.ord D.vU D.law) (second D.ord D.vU D.law)]
    with ω h1 h2 h3 h4 h5 h6
  obtain ⟨⟨-, g1, g2, g3, -⟩, ⟨-, g4, -⟩, -⟩ := h3
  obtain ⟨g5, g6⟩ := side1_incident (s := s) ⟨g1.1, g1.2.2, g3⟩ g2 g1.2.1
  exact ⟨disk_chart h1 s, ⟨(wallChart_and_fit g5).1, g6.emb⟩, g1.2.2, g4.2.2, fun b => by
    cases b
    · exact ⟨h2, h4⟩
    · exact ⟨h5, h6⟩⟩

/-- **The two walks are measurable.** -/
theorem all_meas (D : Dat P k s Y u M H) : AEMeasurable (fun ω => (rn k s u M ω).all (H ω)) P := by
  have hD := (measurable_wallChart s).comp_aemeasurable D.mM
  have h1 : AEMeasurable (fun ω => arcH (hs (rn k s u M ω) (H ω) false)) P :=
    measurable_arcH.comp_aemeasurable (hs_meas D false)
  have h2 : AEMeasurable (fun ω => arcH (hs (rn k s u M ω) (H ω) true)) P :=
    measurable_arcH.comp_aemeasurable (hs_meas D true)
  have h3 : AEMeasurable (fun ω => (imgB (wallChart s (M ω), arcH (hs (rn k s u M ω) (H ω) false)),
      imgB (wallChart s (M ω), imgB (wallChart s.opp (arcH (hs (rn k s u M ω) (H ω) false)),
        (arcH (hs (rn k s u M ω) (H ω) true)).map exchange)))) P :=
    (measurable_imgB.comp_aemeasurable (hD.prodMk h1)).prodMk
      (measurable_imgB.comp_aemeasurable (hD.prodMk (measurable_imgB.comp_aemeasurable
        (((measurable_wallChart _).comp_aemeasurable h1).prodMk
          ((N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable.comp_aemeasurable h2)))))
  refine h3.congr ?_
  filter_upwards [ae_facts D] with ω hω
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5, g6, -⟩ := hω
  obtain ⟨q1, q2, -⟩ := map_img2 g1 g3 g2 g4 g6
  refine Prod.ext (map_img g1 g5).symm ?_
  show imgB (_, imgB (_, ((rn k s u M ω).up (H ω)).down.arc.map exchange)) =
    (((rn k s u M ω).up (H ω)).down.arc.map (((rn k s u M ω).up (H ω)).retained.chart ∘ exchange)).map _
  rw [map_img g1 q1, q2]
  rfl

/-- **The pieces are measurable.** -/
theorem piece_meas (D : Dat P k s Y u M H) (i : Leg) : ∃ G : Ω → Curve, AEMeasurable G P ∧
    ∀ᵐ ω ∂P, (rn k s u M ω).used (H ω) i → (rn k s u M ω).piece (H ω) i = G ω := by
  have hD := (measurable_wallChart s).comp_aemeasurable D.mM
  have hA : AEMeasurable (fun ω => arcH (hs (rn k s u M ω) (H ω) false)) P :=
    measurable_arcH.comp_aemeasurable (hs_meas D false)
  obtain ⟨b, m⟩ := i
  have hG : AEMeasurable (fun ω => seg (hs (rn k s u M ω) (H ω) b) m) P :=
    (measurable_seg m).comp_aemeasurable (hs_meas D b)
  cases b
  · refine ⟨fun ω => imgB (wallChart s (M ω), seg (hs (rn k s u M ω) (H ω) false) m),
      measurable_imgB.comp_aemeasurable (hD.prodMk hG), ?_⟩
    filter_upwards [ae_facts D] with ω hω hu
    obtain ⟨⟨g1, g2⟩, -, -, -, g7⟩ := hω
    obtain ⟨q1, q2⟩ := seg_eq (p := (rn k s u M ω).pass (H ω) (false, 0)) D.ord (g7 false).1 (g7 false).2 hu
    exact (congrArg (fun c : Curve => c.map (rn k s u M ω).disk.chart) q1).trans (map_img g1 q2)
  · refine ⟨fun ω => imgB (wallChart s (M ω), imgB (wallChart s.opp (arcH (hs (rn k s u M ω) (H ω) false)),
        (seg (hs (rn k s u M ω) (H ω) true) m).map exchange)),
      measurable_imgB.comp_aemeasurable (hD.prodMk (measurable_imgB.comp_aemeasurable
        (((measurable_wallChart _).comp_aemeasurable hA).prodMk
          ((N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable.comp_aemeasurable hG)))), ?_⟩
    filter_upwards [ae_facts D] with ω hω hu
    obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, -, -, g7⟩ := hω
    obtain ⟨q1, q2⟩ := seg_eq (p := (rn k s u M ω).pass (H ω) (true, 0)) D.ord (g7 true).1 (g7 true).2 hu
    obtain ⟨-, -, q3⟩ := map_img2 g1 g3 g2 g4 q2
    exact (congrArg (fun c : Curve => c.map
      ((rn k s u M ω).disk.chart ∘ ((rn k s u M ω).up (H ω)).retained.chart ∘ exchange)) q1).trans q3

end Run

end IGBlueprint.Lib.N10_9Fin
