import IGBlueprint.Lib.N78_MxyArr
import IGBlueprint.Lib.N78_TrlFinGod
import IGBlueprint.Lib.N77_1FinHeld
import IGBlueprint.Lib.N78_MpkAsm
import IGBlueprint.Lib.N78_MstStp
import IGBlueprint.Lib.N78_TrlFinLvl
import IGBlueprint.Lib.N11_3FinStpB
import IGBlueprint.Lib.N78_MtoFin
import IGBlueprint.Lib.N9_3_Connector
import IGBlueprint.Lib.N78_MomRst

/-!
# Node 78.1: `ReadStepB` from the six steps of `N78_MxyTxt`

`readStep_of : ObsStep → EdgeStep → HeadStep → ChamberStep → WordStep → LandStep → ReadStepBB`.
The level is `cutLevel` of the observation read from the three lines, the edge is `edgeOf` of it, the landing event is a Borel part of `Reads` with the
same mass for the law of (record, rest of the line).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Muf (wOf)
open IGBlueprint.Lib.N77_1Fin (Ana)

attribute [-instance] IGBlueprint.curveTopology

theorem witness_mono {p : PairParameters} {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {G G' : Set (DirectedPair × (Ray × Ray))} (hG : G' ⊆ G)
    {x : DirectedPair} {h : HField} {x' : DirectedPair} {γ : Ray × Ray} (hW : Witness p e δ u D j G' x h x' γ) : Witness p e δ u D j G x h x' γ :=
  ⟨hG hW.1, hW.2⟩

theorem conull_inter {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {G G' : Set (DirectedPair × (Ray × Ray))}
    (h : Conull p P e G) (h' : Conull p P e G') : Conull p P e (G ∩ G') := fun S => (h S).and (h' S)

/-- The lens of a seed is a lens of the gap, so `look` is continuous there. -/
theorem lens_cont {x : DirectedPair} (hx : orderedLifts (liftA x) (liftB x) x) {j : Bool} {z : ℂ} (hz : Holds (pr x j) z) :
    ContinuousOn (look (lensAtSeed (pr x j) z)) (closure half) := by
  have h1 : ∃ l, gapLensProp (heldLift (pr x j)) (liftSeed (heldLift (pr x j)) z) l := (Classical.epsilon_spec hz).2
  have h2 : gapLensProp (heldLift (pr x j)) (liftSeed (heldLift (pr x j)) z) (lensAtSeed (pr x j) z) := Classical.epsilon_spec h1
  have h3 : ∃ a : Passage, a.lifts (pr x j) := by
    cases j
    · exact ⟨_, hx.1⟩
    · exact ⟨_, hx.2.1⟩
  exact look_cont (SeedM.held_norm h3.choose_spec).1.1 h2.1

/-- On success the observation is good. -/
theorem obs_good {e : Exp} {δ : Decor} {u D : ℝ} {x : DirectedPair} {γ : Ray × Ray} (h : Succeeds e δ u D x γ) : (obs e δ x γ).good := by
  obtain ⟨-, -, ⟨-, -, ⟨I, hI⟩, -, -⟩, -⟩ := h
  exact hI.1 ▸ hI.2.2.2.1.1

/-- The data of the trial: a marked cut with a held path. -/
theorem wOf_held {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {x : DirectedPair} {γ : Ray × Ray} (h : Succeeds e δ u D x γ) :
    (wOf e δ u D j x γ).1.marked ∧ HeldPath (wOf e δ u D j x γ).1 (wOf e δ u D j x γ).2 (!j) := by
  obtain ⟨-, -, ⟨-, -, hI, -, -⟩, -⟩ := id h
  have h1 : cutProp (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ)) (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) :=
    Classical.epsilon_spec hI
  set I := cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ)) with hIdef
  have h2 : crossProp I x (Classical.epsilon (crossProp I x)) := Classical.epsilon_spec h1.2.2.2.2.2.2
  have h3 : wOf e δ u D j x γ = (I, pr (Classical.epsilon (crossProp I x)) j) := by
    show cxW j (trialMap e δ u D x γ 0) = _
    unfold trialMap
    rw [dite_eq_left h]
    rfl
  rw [h3]
  refine ⟨h1.2.2.2.1, ?_⟩
  cases j
  · exact ⟨_, h2.1.1⟩
  · exact ⟨_, h2.1.1⟩

/-- **The mass of the landing event.** -/
theorem mass_flow {q : ℝ} (hq : flowing q) {v : Word} (hv : v.ready) {F f : SphereMap} (hF : ContinuousOn F (closure half))
    (hf : ContinuousOn f (closure half)) (hfp : ∀ z ∈ closure half, f z ≠ pole) {E B : Set Sph} (hE : IsClosed E) (hB : IsClosed (B ∪ {pole})) {A L : Set Curve} (hA : MeasurableSet A)
    (h : ∀ᵐ c ∂chordal q v, (c.map F).through E ∈ A → (c.map f).through B ∈ L) :
    flowTo q E F v A ≤ ((inChart f (chordal q v)).map fun c => c.through B) L := by
  have ht := N11_3Fin.ae_trace_half ⟨hq.1, hq.2.le⟩ hv
  have m1 : ∀ {g : SphereMap}, ContinuousOn g (closure half) → AEMeasurable (fun c : Curve => c.map g) (chordal q v) := fun hg =>
    N17_2Chart.aemeasurable_map half_compact hg ht
  have m2 : ∀ {g : SphereMap} {Z : Set Sph}, ContinuousOn g (closure half) → IsClosed Z →
      (inChart g (chordal q v)).map (fun c => c.through Z) = (chordal q v).map fun c => (c.map g).through Z := fun hg hZ =>
    AEMeasurable.map_map_of_aemeasurable (N37_3.measurable_through hZ).aemeasurable (m1 hg)
  have m3 : ∀ {g : SphereMap} {Z : Set Sph}, ContinuousOn g (closure half) → IsClosed Z →
      AEMeasurable (fun c : Curve => (c.map g).through Z) (chordal q v) := fun hg hZ => (N37_3.measurable_through hZ).comp_aemeasurable (m1 hg)
  rw [flowTo, m2 hF hE, QAbs.stop_law hq hv hf hfp B, m2 hf hB, Measure.map_apply_of_aemeasurable (m3 hF hE) hA]
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply (m3 hf hB) L)
  filter_upwards [h, ht] with c h1 h2 h3
  show (c.map f).through (B ∪ {pole}) ∈ L
  rw [QAbs.through_pole ?_]
  · exact h1 h3
  · rw [N9_3.trace_mapOn h2 hf]
    rintro ⟨z, hz, e⟩
    exact hfp z (h2 hz) e

/-- A Borel part of an analytic event, with the same mass. -/
theorem exists_part {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {A : X → Prop} (hA : Ana A) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ L : Set X, MeasurableSet L ∧ (∀ x ∈ L, A x) ∧ ∀ᵐ x ∂μ, A x → x ∈ L := by
  obtain ⟨L, h1, h2, h3⟩ := (hA.null μ).exists_measurable_subset_ae_eq
  exact ⟨L, h2, fun x hx => h1 hx, h3.mono fun x hx => hx.mpr⟩

/-- Events for a sequence of maps. -/
theorem events_gen {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] {ν : Measure Ω} [IsFiniteMeasure ν] {A : X → Prop}
    (hA : Ana A) {y : ℕ → Ω → X} (hy : ∀ k, AEMeasurable (y k) ν) :
    ∃ L : ℕ → Set X, (∀ k, MeasurableSet (L k)) ∧ (∀ k, ∀ z ∈ L k, A z) ∧ ∀ᵐ ω ∂ν, ∀ k, A (y k ω) → y k ω ∈ L k := by
  choose L h1 h2 h3 using fun k => exists_part hA (ν.map (y k))
  exact ⟨L, h1, h2, ae_all_iff.2 fun k => ae_of_ae_map (hy k) (h3 k)⟩

/-- A record beside a curve stopped at a set read from the record. -/
theorem beside_aem {Ω K : Type} [MeasurableSpace Ω] [MeasurableSpace K] {ν : Measure Ω} {R : Ω → K × Curve} (hR : AEMeasurable R ν)
    {Z : Ω → Curve} (hZ : AEMeasurable Z ν) {W : K × Curve → Curve} (hW : Measurable W) : AEMeasurable (fun ω => (R ω, W ((R ω).1, Z ω))) ν := by
  have h1 : AEMeasurable (fun ω => ((R ω).1, Z ω)) ν := (measurable_fst.comp_aemeasurable hR).prodMk hZ
  exact hR.prodMk (hW.comp_aemeasurable h1)

/-- The part of an observation which `Reads` sees. -/
def seen (o : OuterObservation) : DirectedPair × (Bool → ℝ × ℝ) := (o.paths, o.receiverEnds)
def unseen (y : DirectedPair × (Bool → ℝ × ℝ)) : OuterObservation := ⟨y.1, y.2, [], fun _ => 0, fun _ => 0, fun _ => (0, 0)⟩

theorem meas_seen : Measurable seen := by
  have h : Measurable fun o : OuterObservation => (o.paths, o.receiverEnds, o.jumps, o.offsets, o.seeds, o.spots) := comap_measurable _
  exact h.fst.prodMk h.snd.fst

theorem meas_unseen : Measurable unseen := by
  refine measurable_comap_iff.2 ?_
  show Measurable fun y : DirectedPair × (Bool → ℝ × ℝ) => (y.1, y.2, ([] : Marks), (fun _ : Bool => (0 : ℤ)), (fun _ : Bool => (0 : ℂ)),
    fun _ : Bool => ((0 : ℂ), (0 : ℝ)))
  exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

theorem reads_seen (o : OuterObservation) (l : Lens) (s : Bool) (c : Curve) : Reads (unseen (seen o)) l s c ↔ Reads o l s c :=
  ⟨fun ⟨f, ⟨h1, h2⟩, h3⟩ => ⟨f, ⟨h1, h2.zero, h2.miss, h2.edge, h2.inj, h2.holo, h2.deriv⟩, h3⟩,
    fun ⟨f, ⟨h1, h2⟩, h3⟩ => ⟨f, ⟨h1, h2.zero, h2.miss, h2.edge, h2.inj, h2.holo, h2.deriv⟩, h3⟩⟩

/-- **The landing events**, for a sequence of maps. -/
theorem events_read {Ω K : Type} [MeasurableSpace Ω] [MeasurableSpace K] {ν : Measure Ω} [IsFiniteMeasure ν] {l : Lens}
    (hl : ContinuousOn (look l) (closure half)) (s : Bool) {O : K → OuterObservation} (hO : Measurable O) {y : ℕ → Ω → (K × Curve) × Curve}
    (hy : ∀ k, AEMeasurable (y k) ν) :
    ∃ L : ℕ → Set ((K × Curve) × Curve), (∀ k, MeasurableSet (L k)) ∧ (∀ k, ∀ z ∈ L k, Reads (O z.1.1) l s z.2) ∧
      ∀ᵐ ω ∂ν, ∀ k, Reads (O (y k ω).1.1) l s (y k ω).2 → y k ω ∈ L k := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hA : Ana fun z : (DirectedPair × (Bool → ℝ × ℝ)) × Curve => Reads (unseen z.1) l s z.2 :=
    reads_ana hl s (meas_unseen.comp measurable_fst) measurable_snd
  have hc : Measurable fun z : (K × Curve) × Curve => (seen (O z.1.1), z.2) :=
    (meas_seen.comp (hO.comp measurable_fst.fst)).prodMk measurable_snd
  obtain ⟨L, h1, h2, h3⟩ := events_gen hA (y := fun k ω => (seen (O (y k ω).1.1), (y k ω).2)) fun k => hc.comp_aemeasurable (hy k)
  exact ⟨fun k => (fun z : (K × Curve) × Curve => (seen (O z.1.1), z.2)) ⁻¹' L k, fun k => hc (h1 k),
    fun k z hz => (reads_seen _ _ _ _).1 (h2 k _ hz), h3.mono fun ω h k hk => h k ((reads_seen _ _ _ _).2 hk)⟩

attribute [local irreducible] edgeOf Curve.through Curve.firstTime Reads Arrives

section Pair
variable {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair}
  {Cn : HField → Curve} {O : Three → OuterObservation} {S : Stop} {g : Three × Curve → ℂ → ℝ} {Ln : Set ((Three × Curve) × Curve)}

/-- What a witness gives at the stop `S` of its level. -/
def AtWit (p : PairParameters) (u : ℝ) (δ : Decor) (e : Exp) (D : ℝ) (j : Bool) (x : DirectedPair) (Cn : HField → Curve) (E : Three → Set Sph)
    (S : Stop) (g : Three × Curve → ℂ → ℝ) (Ln : Set ((Three × Curve) × Curve)) (h : HField) (x' : DirectedPair) (γ : Ray × Ray) : Prop :=
  let k := threeAt p e j x Cn h
  let r := recAt p e j x Cn S h
  S.alive (E k) (lineAt p j h) ∧ GoesOn (zM e j x) k ∧ EdgeOK (zM e j x) (zH e j x) k (E k) ∧
    (r, (S.rest (lineAt p j h)).through (E k)) ∈ Ln ∧
      ∃ (F : SphereMap) (v : Word), TipChart p.q (recSet (zM e j x) (zH e j x) r) (E k) (g r) r.2.finish F v ∧
        N78_Mxw.Opens (movingWord p j) r.2.finish v ∧ flowTo p.q (E k) F v (Prod.mk r ⁻¹' Ln) ≤ (cxTerm p j (wOf e δ u D j x' γ)).2 (cxLands j (wOf e δ u D j x' γ))

/-- **One witness.** -/
theorem at_wit (hq : flowing p.q) (hE : ∀ k, IsClosed (edgeOf (lensM e j x) (O k))) (hLn : MeasurableSet Ln)
    (hsub : ∀ z ∈ Ln, Reads (O z.1.1) (lensM e j x) (!j) z.2) {h : HField} {x' : DirectedPair} {γ : Ray × Ray}
    (hs : Succeeds e δ u D x' γ) (hobs : obs e δ x' γ = O (threeAt p e j x Cn h))
    (hT : TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)))
    (f₁ : S.alive (edgeOf (lensM e j x) (obs e δ x' γ)) (lineAt p j h))
    (f₃ : GoesOn (zM e j x) (threeAt p e j x Cn h))
    (f₄ : EdgeOK (zM e j x) (zH e j x) (threeAt p e j x Cn h) (edgeOf (lensM e j x) (obs e δ x' γ)))
    (f₅ : Arrives (obs e δ x' γ) (lensM e j x) (!j) ((S.rest (lineAt p j h)).through (edgeOf (lensM e j x) (obs e δ x' γ))))
    (hin : Reads (O (threeAt p e j x Cn h)) (lensM e j x) (!j) ((S.rest (lineAt p j h)).through (edgeOf (lensM e j x) (O (threeAt p e j x Cn h)))) →
      (recAt p e j x Cn S h, (S.rest (lineAt p j h)).through (edgeOf (lensM e j x) (O (threeAt p e j x Cn h)))) ∈ Ln)
    (f₇ : ∀ D₀ ∈ (wOf e δ u D j x' γ).1.disks (wOf e δ u D j x' γ).2 (!j), (closure D₀.U ∩ (wOf e δ u D j x' γ).1.oneEdge).Nonempty →
      ∃ F, ChamberFits (lensM e j x) (wOf e δ u D j x' γ).1 D₀ (recSet (zM e j x) (zH e j x) (recAt p e j x Cn S h))
        (edgeOf (lensM e j x) (obs e δ x' γ)) (recAt p e j x Cn S h).2.finish F)
    (f₈ : ∀ D₀ ∈ (wOf e δ u D j x' γ).1.disks (wOf e δ u D j x' γ).2 (!j), (closure D₀.U ∩ (wOf e δ u D j x' γ).1.oneEdge).Nonempty →
      ∀ v, (wOf e δ u D j x' γ).1.terminalWord p (!j) (wOf e δ u D j x' γ).2 D₀ v →
        ∀ F, ChamberFits (lensM e j x) (wOf e δ u D j x' γ).1 D₀ (recSet (zM e j x) (zH e j x) (recAt p e j x Cn S h))
          (edgeOf (lensM e j x) (obs e δ x' γ)) (recAt p e j x Cn S h).2.finish F →
          N78_Mxw.Opens (movingWord p j) (recAt p e j x Cn S h).2.finish v ∧
            ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∀ z ∈ H, v.mean p.q z = g (recAt p e j x Cn S h) (localCoord F z) - chi p.q * a z)
    (f₆ : ∀ D₀ ∈ (wOf e δ u D j x' γ).1.disks (wOf e δ u D j x' γ).2 (!j), (closure D₀.U ∩ (wOf e δ u D j x' γ).1.oneEdge).Nonempty →
      ∀ v, (wOf e δ u D j x' γ).1.terminalWord p (!j) (wOf e δ u D j x' γ).2 D₀ v →
        ∀ (T : Set ℂ) (tip : Sph) (F : SphereMap), ChamberFits (lensM e j x) (wOf e δ u D j x' γ).1 D₀ T (edgeOf (lensM e j x) (obs e δ x' γ)) tip F →
          ∀ᵐ c ∂chordal p.q v, Arrives (obs e δ x' γ) (lensM e j x) (!j) ((c.map F).through (edgeOf (lensM e j x) (obs e δ x' γ))) →
            ((c.map D₀.chart).through (wOf e δ u D j x' γ).1.oneEdge).finish ∈ (wOf e δ u D j x' γ).1.receive (!j)) :
    AtWit p u δ e D j x Cn (fun k => edgeOf (lensM e j x) (O k)) S g Ln h x' γ := by
  have hgood := obs_good hs
  obtain ⟨hmark, A', hord⟩ := wOf_held (j := j) hs
  obtain ⟨D₀, hD₀, hedge, -, v, hv, hlaw⟩ := hT
  obtain ⟨F, hF⟩ := f₇ D₀ hD₀ hedge
  obtain ⟨hop, a, ha, hmean⟩ := f₈ D₀ hD₀ hedge v hv F hF
  have f₉ := f₆ D₀ hD₀ hedge v hv _ _ F hF
  rw [hobs] at f₁ f₄ f₅ hF f₉ hgood
  refine ⟨f₁, f₃, f₄, hin ((arrives_iff hgood).1 f₅), F, v, ⟨hv.1, hF.start, hF.out, hF.ext, a, ha, hmean⟩, hop, ?_⟩
  rw [hlaw]
  obtain ⟨_, _, hext⟩ := hF.ext
  have hchart : StripChart D₀.chart D₀.U D₀.enter D₀.leave := N79_1Rul.chart_strip hD₀.2.1
  have hfar : ∀ z ∈ closure half, D₀.chart z ∈ closure D₀.U := fun z hz =>
    closure_mono (image_subset_iff.2 hchart.1.1.1.2.2.1.mapsTo) (hchart.1.1.2.image_closure (mem_image_of_mem _ hz))
  refine mass_flow hq hv.1 hext.2 hchart.1.1.2 (fun z hz e => N78_Mhg.far_pole hmark hord hD₀ (e ▸ hfar z hz)) (hE _) (QWrap.closed_one _)
    (measurable_prodMk_left hLn) ?_
  filter_upwards [f₉] with c hc hcA
  exact hc ((arrives_iff hgood).2 (hsub _ hcA))

/-- The claim of `ReadStepB` at one pair. -/
def ReadClaim : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∃ (κ : Three → ℕ) (E : Three → Set Sph) (St : ℕ → Stop), Measurable κ ∧ EdgeMeas E ∧ (∀ k, (St k).good) ∧
    ∀ g : ℕ → Three × Curve → ℂ → ℝ, (∀ k, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn (St k) (g k)) →
      ∃ Ln : ℕ → Set ((Three × Curve) × Curve), (∀ k, MeasurableSet (Ln k)) ∧
        ∀ᵐ h ∂(movingWord p j).field p.q, ∀ x' γ, Witness p e δ u D j G x h x' γ →
          TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)) →
            AtWit p u δ e D j x Cn E (St (κ (threeAt p e j x Cn h))) (g (κ (threeAt p e j x Cn h))) (Ln (κ (threeAt p e j x Cn h))) h x' γ

theorem claim_read (h : ForPairs ReadClaim) : N78_Mxw.ReadStepB := h

/-- The landing events of all levels. -/
theorem exists_events (hp : p.good) (hl : ContinuousOn (look (lensM e j x)) (closure half)) (hOm : Measurable O) {St : ℕ → Stop}
    (hSt : ∀ k, (St k).good) {g : ℕ → Three × Curve → ℂ → ℝ}
    (hg : ∀ k, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn (St k) (g k)) :
    ∃ Ln : ℕ → Set ((Three × Curve) × Curve), (∀ k, MeasurableSet (Ln k)) ∧ (∀ k, ∀ z ∈ Ln k, Reads (O z.1.1) (lensM e j x) (!j) z.2) ∧
      ∀ᵐ h ∂(movingWord p j).field p.q, ∀ k,
        Reads (O (threeAt p e j x Cn h)) (lensM e j x) (!j) (((St k).rest (lineAt p j h)).through (edgeOf (lensM e j x) (O (threeAt p e j x Cn h)))) →
          (recAt p e j x Cn (St k) h, ((St k).rest (lineAt p j h)).through (edgeOf (lensM e j x) (O (threeAt p e j x Cn h)))) ∈ Ln k := by
  have hpν : IsProbabilityMeasure ((movingWord p j).field p.q) := N7_1F.isProb_word _ _
  have hEm := edge_meas hl hOm
  have hword := N78_Msp.moving_ordered p j
  have hXm : Measurable (lineAt p j) := (N15_6.fieldGraph_graphPath hp.1.1 hword).1
  have hXn : ∀ᵐ h ∂(movingWord p j).field p.q, (lineAt p j h).start ≠ (lineAt p j h).finish := by
    filter_upwards [N5_4.ae_graph_geom hp.1.1 hword, N78_Mom.ae_chordX hp.1 (N78_Mpk.moving_legal hp j)] with h h1 h2
    rw [h1.1, show (lineAt p j h).finish = pole from h2.2.1]
    exact OnePoint.coe_ne_infty _
  have hR : ∀ k, AEMeasurable (recAt p e j x Cn (St k)) ((movingWord p j).field p.q) := fun k => by
    obtain ⟨-, L', hL', he, -⟩ := (hg k).1
    exact ⟨L', hL', he.symm⟩
  have hZ : ∀ k, AEMeasurable (fun h => (St k).rest (lineAt p j h)) ((movingWord p j).field p.q) := fun k =>
    rest_aemeas hXm.aemeasurable hXn (hSt k)
  have hy := fun k => beside_aem (hR k) (hZ k) hEm.2.2
  exact events_read hl (!j) hOm hy

theorem read_pair {G₁ G₂ G₃ G₄ G₅ G₆ : Set (DirectedPair × (Ray × Ray))} (hp : p.good) (hx : orderedLifts (liftA x) (liftB x) x)
    (hs : SameLens e j (pr x j)) (a₁ : ObsClaim p u δ e D j G₁ x) (a₂ : EdgeClaim p u δ e D j G₂ x) (a₃ : HeadClaim p u δ e D j G₃ x)
    (a₄ : ChamberClaim p u δ e D j G₄ x) (a₅ : WordClaim p u δ e D j G₅ x) (a₆ : LandClaim p u δ e D j G₆ x) :
    ReadClaim p u δ e D j (G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ (G₅ ∩ G₆))))) x := by
  intro Cn hCn
  have hl : ContinuousOn (look (lensM e j x)) (closure half) := lens_cont hx hs.1
  obtain ⟨O, hOm, b₁⟩ := a₁ Cn hCn
  have b₂ := a₂ Cn hCn
  choose St hSt b₃ using a₃
  have hEm := edge_meas hl hOm
  refine ⟨fun k => cutLevel u D (O k), fun k => edgeOf (lensM e j x) (O k), St, (level_meas u D).comp hOm, hEm, hSt, fun g hg => ?_⟩
  obtain ⟨Ln, hLn, hsub, hin⟩ := exists_events hp hl hOm hSt hg
  refine ⟨Ln, hLn, ?_⟩
  have b₄ := fun k => a₄ Cn hCn (St k) (hSt k)
  have b₅ := fun k => a₅ Cn hCn (St k) (hSt k) (g k) (hg k)
  have b₆ := fun k => a₆ (St k) (hSt k)
  filter_upwards [b₁, b₂, ae_all_iff.2 b₃, ae_all_iff.2 b₄, ae_all_iff.2 b₅, ae_all_iff.2 b₆, hin] with h e₁ e₂ e₃ e₄ e₅ e₆ e₇ x' γ hwit hT
  have hobs : obs e δ x' γ = O (threeAt p e j x Cn h) := e₁ x' γ (witness_mono (fun _ h => h.1) hwit)
  have hk : cutLevel u D (obs e δ x' γ) = cutLevel u D (O (threeAt p e j x Cn h)) := by rw [hobs]
  obtain ⟨f₃, f₄⟩ := e₂ x' γ (witness_mono (fun _ h => h.2.1) hwit)
  obtain ⟨f₁, f₂⟩ := e₃ _ x' γ (witness_mono (fun _ h => h.2.2.1) hwit) hk
  obtain ⟨f₅, f₆⟩ := e₆ _ x' γ (witness_mono (fun _ h => h.2.2.2.2.2) hwit) f₁ f₂
  exact at_wit hp.1 hEm.1 (hLn _) (hsub _) hwit.2.1 hobs hT f₁ f₃ f₄ f₅ (e₇ _) (e₄ _ x' γ (witness_mono (fun _ h => h.2.2.2.1) hwit) f₁ f₂)
    (e₅ _ x' γ (witness_mono (fun _ h => h.2.2.2.2.1) hwit) f₁ f₂) f₆

end Pair

/-- **`ReadStepB` from the six steps.** -/
theorem readStep_of (hO : ObsStep) (hE : EdgeStep) (hH : HeadStep) (hC : ChamberStep) (hW : WordStep) (hL : LandStep) : N78_Mxw.ReadStepB := by
  refine claim_read ?_
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := hO p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₂, c₂, o₂⟩ := hE p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₃, c₃, o₃⟩ := hH p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₄, c₄, o₄⟩ := hC p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₅, c₅, o₅⟩ := hW p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₆, c₆, o₆⟩ := hL p P hp hP u hu δ hm hf ht e D j
  refine ⟨G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ (G₅ ∩ G₆)))), conull_inter c₁ (conull_inter c₂ (conull_inter c₃ (conull_inter c₄ (conull_inter c₅ c₆)))), ?_⟩
  filter_upwards [o₁, o₂, o₃, o₄, o₅, o₆, N77_1Fin.lifts_ordered p P hP] with x a₁ a₂ a₃ a₄ a₅ a₆ hx hs
  exact read_pair hp hx hs (a₁ hs) (a₂ hs) (a₃ hs) (a₄ hs) (a₅ hs) (a₆ hs)

end IGBlueprint.Lib.N78_Mxy
