import IGBlueprint.Lib.N27_3ShoreTests
import IGBlueprint.Lib.N27_3ShoreMeas
import IGBlueprint.Lib.N27_4_CutRestart
import IGBlueprint.Lib.N27_3ShoreLaw
import IGBlueprint.Lib.N27_3ShoreChartLaw
import IGBlueprint.Lib.N27_3ShoreIdentity
import IGBlueprint.Lib.N27_3ShoreInc
import IGBlueprint.Lib.N27_3ShoreDecode
import IGBlueprint.Lib.N27_3BoundsDefs
import IGBlueprint.Lib.N27_3GeoCorridor
import IGBlueprint.Lib.N27_3ShoreNests
import IGBlueprint.Lib.N27_3CapWitness

/-! The geometry of one contact below the critical weight and the countable list of
banks of node 27.3, with the receiver time and chart (`geo_time`) as the hypothesis. -/

/-! How `q` and `C` are chosen in `shore_geometry` (referee note).
`q`: a positive rational capacity of the RECEIVER (first line) whose time lies strictly after the contact time `s`
and before `T`; one `q` for the whole contact, so for all `u < t`. Alive: `q < life` of the receiver stage.
`C`: in the forward chart at `q`, a buffered corridor with rational data around the compact incoming arc up to its
landing `yhit`; its only real contacts are two short collars, at the
launch `0` and at `yhit`, shrunk to miss every other mark. The rational `x` is not the launch and not a contact: it is
the force point of the one-force reference, strictly between `0` and `yhit`. The corridors so used form the countable
set `CC` (rational data, `f = id`, `a = 0`). `C` is picked after `q`, before `u`; the nests `M`, `N` depend on `u` and come from `F`.
No lower bound on the weight: `crit k < -2`, so `weightAt k g e ≤ crit k` puts it below `-2`; an earlier conjunct
`-2 < weightAt k g e` could only hold if there were no such contact, and the assembly never used it. None of
the pieces needs it (`Word.ordered` constrains positions only).
`M`: its closed outer cap is bounded and misses the driver's hull at `q` (it lies in the inverse image of `C`, with
flat only at the untouched launch `0`), so the chart map has a limit at each of its points: the last clause of
`ChartNest`. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open InteractingSLE LocalExt

/-- The test event: the graph starts at zero in the closed half-plane and the reference graph reads the same
segment as the curve. -/
def testSet (k : ℝ) (w : Word) (x : ℝ) (F : Set Nest) : Set HField :=
  {f | ((graphPath k w f).start = pt 0 ∧ (graphPath k w f).trace ⊆ closure half) ∧
    ∀ N ∈ F, x ∉ N.outer.flat → refG k N (restrictField N.middle.inside f) =
      idSeg N (graphPath k w f)}

/-- A measurable conull part of the test event (Piece 3 is `shore_tests`, proved in Lib). -/
def testCore (k : ℝ) (w : Word) (x : ℝ) (F : Set Nest) : Set HField :=
  (toMeasurable (w.field k) (testSet k w x F)ᶜ)ᶜ

theorem testCore_measurable (k : ℝ) (w : Word) (x : ℝ) (F : Set Nest) :
    MeasurableSet (testCore k w x F) := (measurableSet_toMeasurable _ _).compl

theorem testCore_subset (k : ℝ) (w : Word) (x : ℝ) (F : Set Nest) :
    testCore k w x F ⊆ testSet k w x F :=
  compl_subset_comm.1 (subset_toMeasurable _ _)

theorem testCore_ae {k : ℝ} (hk : 0 < k) (s : Side) {x : ℝ} (hx : x ∈ s.ray) (m : ℝ)
    (F : Set Nest) (hF : F.Countable) (hv : ∀ N ∈ F, N.valid) :
    ∀ᵐ f ∂(Word.one s x m).field k, f ∈ testCore k (Word.one s x m) x F := by
  have hord : (Word.one s x m).ordered := 
    (N27_4.word_one_ordered_iff s x m).2 (le_of_lt hx)
  have h : (Word.one s x m).field k (testSet k (Word.one s x m) x F)ᶜ = 0 :=
    ae_iff.1 ((N5_4.ae_graph_geom hk hord).and (shore_tests hk s hx m F hF hv))
  refine compl_mem_ae_iff.2 ?_
  rw [measure_toMeasurable, h]

/-- Piece 4: the reference graphs decode both lines of the chart field. -/
theorem shore_decode {k : ℝ} (hk : 0 < k) (g : GatePair) (hg : g.valid k) (q : ℝ≥0)
    (F : Set Nest) (hF : F.Countable) (hv : ∀ N ∈ F, N.valid) :
    ∀ᵐ h ∂g.steps.law, Alive k g q h →
      let K := shoreKey k g (recStage k g h) q
      ∃ c : Curve, c.start = pt 0 ∧ c.trace ⊆ closure half ∧
        (∀ M ∈ F, ChartNest k g K M →
          refG k M ((chartLaunch K).localField M k (chartField K h)) =
            (chartLaunch K).segment M c) ∧
        ∀ N ∈ F, PlainNest k (chartWord K) N →
          refG k N (restrictField N.middle.inside (chartField K h)) = idSeg N c :=
  shore_decode_of_law hk g q F hF hv (shore_law hk g hg q)

variable {k : ℝ}

/-- Piece 7: the geometry of one contact below the critical weight. -/
theorem shore_geometry (hk : flowing k) (g : GatePair) (hg : g.valid k)
    (htime : ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t → weightAt k g e ≤ crit k →
      ∃ (q : ℚ≥0) (yhit r : ℝ) (φ : ℂ → ℂ),
        let K := shoreKey k g (recStage k g h) q
        let γ := fun u => keyF K ((g.second k h).pos u)
        Alive k g q h ∧ Uniformized (recStage k g h) K φ r ∧ HitArc γ t yhit ∧
        ChartHeights K e.opp (weightAt k g e) yhit ∧
        (∀ u ∈ Ioo 0 t, φ (γ u) = (g.second k h).pos u - (g.y : ℂ)) ∧
        InitialArcs (incCurve k g h) φ γ t) :
    ∃ CC : Set Corridor, CC.Countable ∧ ∃ F : Set Nest, F.Countable ∧ (∀ N ∈ F, N.valid) ∧
      ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t → weightAt k g e ≤ crit k →
        ∃ (q : ℚ≥0) (x : ℚ) (yhit : ℝ), ∃ C ∈ CC,
          let K := shoreKey k g (recStage k g h) q
          let B := g.second k h
          Alive k g q h ∧ (x : ℝ) ∈ e.opp.ray ∧ e.opp.sign * x < e.opp.sign * yhit ∧
          Tendsto (fun u => pt (keyF K (B.pos u))) (𝓝[<] t) (𝓝 (realPt yhit)) ∧
          C.fits hWin ∧ C.f = id ∧ C.a = 0 ∧ Agree k g K e.opp x (weightAt k g e) C ∧
          ∀ u ∈ Ioo 0 t, ∃ M ∈ F, ∃ N ∈ F,
            ChartNest k g K M ∧ PlainNest k (incWord k g) M ∧ Inverts k g (recStage k g h) K M ∧
            PlainNest k (chartWord K) N ∧ (x : ℝ) ∉ N.outer.flat ∧ N.middle.inside ≤ C.obs ∧
            ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
              (chartLaunch K).segment M c = idSeg M (incCurve k g h) →
              pt (keyF K (B.pos u)) ∈ (idSeg N c).trace := by
  obtain ⟨CC, hCC, hgood, hcor⟩ := geo_corridor k g
  obtain ⟨F, hF, hFv, hnest⟩ := geo_nests hk g hg
  refine ⟨CC, hCC, F, hF, hFv, ?_⟩
  filter_upwards [htime, inc_closed hk g hg] with h hh hinc
  intro e T s t ho hw
  obtain ⟨q, yhit, r, φ, hal, hU, harc, hht, -, hinit⟩ := hh e T s t ho hw
  obtain ⟨x, ρ, C, hC, hρ, hx, hxy, hag, hsub⟩ := hcor _ _ _ _ _ _ harc hht
  have hx0 : (x : ℝ) ≠ 0 := by
    intro h0
    have : (0 : ℝ) < e.opp.sign * (x : ℝ) := hx
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  exact ⟨q, x, yhit, C, hC, hal, hx, hxy,
    (OnePoint.continuous_coe.tendsto _).comp harc.finish, (hgood C hC).1, (hgood C hC).2.1,
    (hgood C hC).2.2, hag, hnest _ _ _ _ _ _ _ _ _ _ _ _ _ hU harc hht hinit hinc hx0 hρ hsub⟩

/-- The corridors used by the list. -/
def GoodCorridor (C : Corridor) : Prop := C.fits hWin ∧ C.f = id ∧ C.a = 0

theorem shoreList' {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k)
    (CC : Set Corridor) (hCC : CC.Countable)
    (hgeo : ∃ F : Set Nest, F.Countable ∧ (∀ N ∈ F, N.valid) ∧
      ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t → weightAt k g e ≤ crit k →
        ∃ (q : ℚ≥0) (x : ℚ) (yhit : ℝ), ∃ C ∈ CC,
          let K := shoreKey k g (recStage k g h) q
          let B := g.second k h
          Alive k g q h ∧ (x : ℝ) ∈ e.opp.ray ∧ e.opp.sign * x < e.opp.sign * yhit ∧
          Tendsto (fun u => pt (keyF K (B.pos u))) (𝓝[<] t) (𝓝 (realPt yhit)) ∧
          C.fits hWin ∧ C.f = id ∧ C.a = 0 ∧ Agree k g K e.opp x (weightAt k g e) C ∧
          ∀ u ∈ Ioo 0 t, ∃ M ∈ F, ∃ N ∈ F,
            ChartNest k g K M ∧ PlainNest k (incWord k g) M ∧ Inverts k g (recStage k g h) K M ∧
            PlainNest k (chartWord K) N ∧ (x : ℝ) ∉ N.outer.flat ∧ N.middle.inside ≤ C.obs ∧
            ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
              (chartLaunch K).segment M c = idSeg M (incCurve k g h) →
              pt (keyF K (B.pos u)) ∈ (idSeg N c).trace) :
    ∃ L : Set Shore, L.Countable ∧
      ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t →
        weightAt k g e ≤ crit k → ∃ p ∈ L, ReadsBank k g h e t p := by
  have hk0 : 0 < k := hk.1
  obtain ⟨F, hF, hFv, hgeo⟩ := hgeo
  have : Countable CC := hCC.to_subtype
  have : Countable Side :=
    Function.Injective.countable (f := fun s : Side => match s with | .left => true | .right => false)
      (by intro a b h; cases a <;> cases b <;> simp_all)
  let Idx := Side × ℚ≥0 × ℚ × CC
  let Good (i : Idx) : Prop := (i.2.2.1 : ℝ) ∈ i.1.opp.ray ∧ GoodCorridor i.2.2.2.1
  have hsub (i : Idx) (hi : Good i) : i.2.2.2.1.obs ≤ hWin := shore_obs_le _ hi.2.1
  let mk (i : {i : Idx // Good i}) : Shore :=
    { side := i.1.1.opp
      x := (i.1.2.2.1 : ℝ)
      hx := i.2.1
      W := i.1.2.2.2.1.obs
      sub := hsub i.1 i.2
      R := shoreR k g i.1.2.1
      J := shoreJ k g i.1.2.2.2.1.obs
      F := fun c => keyF (keyDec k g c)
      S := univ ×ˢ testCore k (Word.one i.1.1.opp (i.1.2.2.1 : ℝ) (weightAt k g i.1.1))
        (i.1.2.2.1 : ℝ) F
      mr := measurable_shoreR _ _ _
      mj := measurable_shoreJ _ (hsub i.1 i.2)
      ms := MeasurableSet.univ.prod (testCore_measurable _ _ _ _) }
  refine ⟨range mk, countable_range _, ?_⟩
  have hdec : ∀ᵐ h ∂g.steps.law, ∀ q : ℚ≥0, Alive k g q h →
      let K := shoreKey k g (recStage k g h) q
      ∃ c : Curve, c.start = pt 0 ∧ c.trace ⊆ closure half ∧
      (∀ M ∈ F, ChartNest k g K M →
        refG k M ((chartLaunch K).localField M k (chartField K h)) =
          (chartLaunch K).segment M c) ∧
      ∀ N ∈ F, PlainNest k (chartWord K) N →
        refG k N (restrictField N.middle.inside (chartField K h)) =
          idSeg N c :=
    ae_all_iff.2 fun q => shore_decode hk0 g hg q F hF hFv
  have hlaw := (ae_all_iff (μ := g.steps.law)).2 fun q : ℚ≥0 => shore_law hk0 g hg q
  have hid := (ae_all_iff (μ := g.steps.law)).2 fun q : ℚ≥0 => shore_identity hk0 g hg q
  filter_upwards [hgeo, hdec, hlaw, hid, shore_inc hk0 g hg F hF hFv] with h hgeo hdec hlaw hid
    hinc
  intro e T s t hor hle
  obtain ⟨q, x, yhit, C, hC, halive, hx, hlt, htend, hfit, hf, ha, hagr, hu⟩ :=
    hgeo e T s t hor hle
  let i : {i : Idx // Good i} := ⟨(e, q, x, ⟨C, hC⟩), hx, hfit, hf, ha⟩
  refine ⟨mk i, mem_range_self i, ?_⟩
  have hdecq := hdec q halive
  have hidq := hid q halive
  obtain ⟨hμ, hord, hcond⟩ := hlaw q halive
  have hkey : keyDec k g (shoreR k g q h) = shoreKey k g (recStage k g h) q :=
    keyDec_keyEnc k g _
  refine ⟨hμ, rfl, ?_, (testCore_ae hk0 e.opp hx _ F hF hFv).mono
    (fun f hf => ⟨mem_univ _, hf⟩), ⟨yhit, hlt, ?_⟩, ?_⟩
  · have hmeasAct : Measurable (keyAct (shoreKey k g (recStage k g h) q)) := measurable_keyAct _
    have hmeasT : Measurable (fun f : HField => restrictField C.obs (pullAdd hWin
        (fun z => z + (keyShift (shoreKey k g (recStage k g h) q) : ℂ))
        (fun _ => tilt k g) f)) :=
      measurable_shiftRead _ (shore_obs_le C hfit) _ _
    have heq : (fun f => (mk i).J (shoreR k g q h, f)) =
        (fun f => restrictField C.obs (pullAdd hWin
          (fun z => z + (keyShift (shoreKey k g (recStage k g h) q) : ℂ))
          (fun _ => tilt k g) f)) ∘ keyAct (shoreKey k g (recStage k g h) q) := by
      funext f
      show shoreJ k g C.obs (shoreR k g q h, f) = _
      unfold shoreJ
      rw [hkey]
      rfl
    change (Measure.map (fun f => (mk i).J (shoreR k g q h, f))
      (condDistrib (id : HField → HField) (shoreR k g q) g.steps.law (shoreR k g q h))) ≪ _
    rw [heq, ← Measure.map_map hmeasT hmeasAct, hcond]
    exact shore_ac hk0 _ e.opp _ _ hx C hfit hf ha hagr
  · change Tendsto (fun u => pt (keyF (keyDec k g (shoreR k g q h)) ((g.second k h).pos u))) _ _
    rw [hkey]
    exact htend
  · intro f hfS hfJ u hut
    obtain ⟨M, hM, N, hN, hCN, hPN, hInv, hPNc, hxN, hsubN, hpt⟩ := hu u hut
    change pt (keyF (keyDec k g (shoreR k g q h)) ((g.second k h).pos u)) ∈ _
    rw [hkey]
    obtain ⟨c, hc0, hct, hcM, hcN⟩ := hdecq
    have h1 : (chartLaunch (shoreKey k g (recStage k g h) q)).segment M c =
        idSeg M (incCurve k g h) := by
      rw [← hcM M hM hCN, hidq M (hFv M hM) hCN.1 hInv]
      exact hinc M hM hPN
    have h2 := hpt _ hc0 hct h1
    rw [← hcN N hN hPNc] at h2
    have hres : restrictField N.middle.inside f = restrictField N.middle.inside
        (chartField (shoreKey k g (recStage k g h) q) h) := by
      change restrictField C.obs f = shoreJ k g C.obs (shoreR k g q h, h) at hfJ
      unfold shoreJ at hfJ
      rw [hkey] at hfJ
      exact restrictField_eq_of_le hsubN (shore_obs_le C hfit) hfJ
    have htest := testCore_subset _ _ _ _ hfS.2
    rw [← hres, htest.2 N hN hxN] at h2
    exact idSeg_trace_subset (hFv N hN) htest.1.1 htest.1.2 h2

/-- `shoreList` of `BoundsRoot.lean`, with the receiver time and chart as the hypothesis. -/
theorem shoreList {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k)
    (htime : ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t → weightAt k g e ≤ crit k →
      ∃ (q : ℚ≥0) (yhit r : ℝ) (φ : ℂ → ℂ),
        let K := shoreKey k g (recStage k g h) q
        let γ := fun u => keyF K ((g.second k h).pos u)
        Alive k g q h ∧ Uniformized (recStage k g h) K φ r ∧ HitArc γ t yhit ∧
        ChartHeights K e.opp (weightAt k g e) yhit ∧
        (∀ u ∈ Ioo 0 t, φ (γ u) = (g.second k h).pos u - (g.y : ℂ)) ∧
        InitialArcs (incCurve k g h) φ γ t) :
    ∃ L : Set Shore, L.Countable ∧
      ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t →
        weightAt k g e ≤ crit k → ∃ p ∈ L, ReadsBank k g h e t p := by
  obtain ⟨CC, hCC, hgeo⟩ := shore_geometry hk g hg htime
  exact shoreList' hk g hg CC hCC hgeo

end IGBlueprint.Lib.N27_3
