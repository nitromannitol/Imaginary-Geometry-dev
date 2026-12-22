import IGBlueprint.S08Data
import IGBlueprint.Updates
import IGBlueprint.Lib.N8_2ArcNearCut
import IGBlueprint.Lib.N8_2ArcTail
import IGBlueprint.Lib.N8_2ArcMeas
import IGBlueprint.Lib.N8_2ArcLaw
import IGBlueprint.Lib.N8_2ArcNearTop
import IGBlueprint.Lib.N8_2ArcMatch
import IGBlueprint.Lib.N8_2NearEntrance
import IGBlueprint.Lib.N8_2ArcStable
import IGBlueprint.Lib.N8_2DropZeroArc
import IGBlueprint.Lib.N8_2ArcCoded
import IGBlueprint.Lib.N8_2ArcFirst
import IGBlueprint.Lib.N8_2ArcCut
import IGBlueprint.Lib.N8_2ArcCutSmall
import IGBlueprint.Lib.N8_2ArcCollapse
import IGBlueprint.Lib.N8_2ArcKerCont
import IGBlueprint.Lib.N8_2ArcDownEnd
import IGBlueprint.Lib.N8_2ArcUp
import IGBlueprint.Lib.N8_2FarPos
import IGBlueprint.Lib.N8_2ArcStep
import IGBlueprint.Lib.N8_2ArcMarkov
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_1_passCont
import InteractingSLE.Spec.Supplement.Aux4EntranceRestart
import IGBlueprint.Lib.N42_1OutwardCode
import LQGMetric.Field.StandardBorelRange
import IGBlueprint.Lib.N8_2ArcFlipEnd
import IGBlueprint.Lib.N8_2ArcLast
import IGBlueprint.Lib.N8_2ArcFar
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N8_2ArcCutAlong

/-! Cards 37 and 38 of node 8.2: the two comparisons of the passes, and the statement of 8.2
with the closeness of the observations (card 36) as its only hypothesis. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode CursorGeom)
open IGBlueprint.Lib.N8_2PassPrem (codedArc PassCont)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N8_2Prox (Near)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

/-- **The down pass with one step collapsing to the launch.** -/
theorem flipCollapse {k : ℝ} (hk : ordinary k) (hcont : PassCont k) {u : Wall} (hu : u.valid)
    (hb : 0 < u.bottom) (hd : ∀ x ∈ u.steps, x.2 ≠ 0) {v : ℕ → Wall} (hv : ∀ n, (v n).valid)
    (hvb : ∀ n, (v n).bottom = u.bottom) (hvd : ∀ n, (v n).steps.map Prod.snd = u.steps.map Prod.snd)
    (hvp : ∀ j, Tendsto (fun n => ((v n).steps.getD j (0,0)).1) atTop (𝓝 (u.steps.getD j (0,0)).1))
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (hev : ∀ n i, e n < (v n).pos i) (he0 : Tendsto e atTop (𝓝 0)) :
    WeakFor Curve.fd atTop (fun n => passLaw k .right (nearWall (v n) (e n))) (passLaw k .right u) :=
  flipCollapse_of_cutNear hk hcont
    (fun _ hnR ρL ρR _ hθ N => cut_near (ρL := ρL) (ρR := ρR) one_pos hnR hk hθ N)
    hu hb hd hv hvb hvd hvp he hev he0

theorem arcDown_of_passCont {k : ℝ} (hk : ordinary k) (hcont : PassCont k) : ArcDown k :=
  arcDown_of_flipCollapse hk hcont fun hu hb hd _ hv hvb hvd hvp _ he hev he0 =>
    flipCollapse hk hcont hu hb hd hv hvb hvd hvp he hev he0

/-! ## Card 37: helpers -/

/-- A measurable map of a standard Borel space has a measurable set of values of full
measure inside every set it hits almost surely. -/
theorem exists_measurable_sub_image {Ω W : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace W] [StandardBorelSpace W] (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → W}
    (hf : Measurable f) {A : Set W} (hA : ∀ᵐ ω ∂P, f ω ∈ A) :
    ∃ G : Set W, MeasurableSet G ∧ G ⊆ A ∧ ∀ᵐ ω ∂P, f ω ∈ G := by
  letI := upgradeStandardBorel W
  letI u := upgradeStandardBorel Ω
  obtain ⟨t', hle, hfc, ht'⟩ := hf.exists_continuous
  have hb : ‹MeasurableSpace Ω› = @borel Ω t' := by
    rw [MeasureTheory.borel_eq_borel_of_le (t := t') (t' := u.toTopologicalSpace) ht'
      u.toPolishSpace hle]
    exact eq_borel_upgradeStandardBorel Ω
  obtain ⟨N, hN1, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hA)
  letI : TopologicalSpace Ω := t'
  haveI : PolishSpace Ω := ht'
  haveI : BorelSpace Ω := ⟨hb⟩
  have hK : ∀ n : ℕ, ∃ K, K ⊆ Nᶜ ∧ IsCompact K ∧ P (Nᶜ \ K) < ((n:ℝ≥0∞)+1)⁻¹ := fun n =>
    hNm.compl.exists_isCompact_diff_lt (measure_ne_top P _)
      (ENNReal.inv_ne_zero.2 (by simp))
  choose K hKs hKc hKP using hK
  refine ⟨⋃ n, f '' K n, MeasurableSet.iUnion fun n => ((hKc n).image hfc).isClosed.measurableSet,
    ?_, ?_⟩
  · rintro y hy
    obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.1 hy
    by_contra h
    exact hKs n hx (hN1 h)
  · have hb' : ∀ n : ℕ, P {ω | f ω ∉ ⋃ n, f '' K n} ≤ ((n:ℝ≥0∞)+1)⁻¹ := fun n => by
      have hsub : {ω | f ω ∉ ⋃ n, f '' K n} ⊆ N ∪ (Nᶜ \ K n) := by
        intro ω hω
        by_cases h : ω ∈ N
        · exact Or.inl h
        · exact Or.inr ⟨h, fun hk => hω (mem_iUnion.2 ⟨n, ω, hk, rfl⟩)⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [hN0, zero_add]
      exact (hKP n).le
    have ht : Tendsto (fun n : ℕ => ((n:ℝ≥0∞)+1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    exact ae_iff.2 (le_antisymm (ge_of_tendsto' ht hb') bot_le)

section States
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- The same for coded states reached from the field. -/
theorem exists_good_states (P : Measure HField) [IsFiniteMeasure P] {S : HField → CodedCursor}
    (hS : Measurable S) {A : Set CodedCursor} (hA : ∀ᵐ h ∂P, S h ∈ A) :
    ∃ G : Set CodedCursor, MeasurableSet G ∧ G ⊆ A ∧ ∀ᵐ h ∂P, S h ∈ G := by
  haveI : StandardBorelSpace N42_1OutwardCode.WordCode := StandardBorelSpace.prod
  haveI : StandardBorelSpace C(K,Sph) := inferInstance
  let e : CodedCursor → C(K,Sph) × N42_1OutwardCode.WordCode × Bool × Curve :=
    fun z => (z.1, N42_1OutwardCode.encodeWord z.2.1, z.2.2.1, z.2.2.2)
  let d : C(K,Sph) × N42_1OutwardCode.WordCode × Bool × Curve → CodedCursor :=
    fun y => (y.1, N42_1OutwardCode.decodeWord y.2.1, y.2.2.1, y.2.2.2)
  have he : Measurable e := measurable_fst.prodMk
    ((N42_1OutwardCode.measurable_encodeWord.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hde : ∀ z, d (e z) = z := fun z => by
    simp only [e, d, N42_1OutwardCode.decode_encodeWord]
  obtain ⟨G, hGm, hGA, hG⟩ := exists_measurable_sub_image P (he.comp hS) (A := e '' A)
    (hA.mono fun h hh => mem_image_of_mem e hh)
  refine ⟨e ⁻¹' G, he hGm, fun z hz => ?_, hG⟩
  obtain ⟨y, hy, hyz⟩ := hGA hz
  have h := congrArg d hyz
  rw [hde, hde] at h
  exact h ▸ hy

end States

theorem measurable_code_join (c : Curve) :
    Measurable fun z : CodedCursor => z.2.2.2.join (mapCurve z.1 c) := by
  have h2 : Measurable fun z : CodedCursor => (z.1, c) := measurable_fst.prodMk measurable_const
  have h3 : Measurable ((fun p : C(K,Sph) × Curve => mapCurve p.1 p.2) ∘
      fun z : CodedCursor => (z.1, c)) := N42_1RecordOperations.measurable_mapCurve.comp h2
  have h4 : Measurable fun z : CodedCursor => z.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h5 : Measurable ((fun p : Curve × Curve => p.1.join p.2) ∘
      fun z : CodedCursor => (z.2.2.2, mapCurve z.1 c)) :=
    CurveMeas.measurable_join.comp (h4.prodMk h3)
  exact h5

theorem measurableSet_close_obs (ρ : ℝ) (u u' : Wall) :
    MeasurableSet {l : Curve × Curve | Close ρ (obs u l.1) (obs u' l.2)} := by
  have hf : Measurable fun l : Curve × Curve => (obs u l.1, obs u' l.2) :=
    ((measurable_obs u).comp measurable_fst).prodMk ((measurable_obs u').comp measurable_snd)
  have h := hf (measurableSet_close ρ)
  rw [Set.preimage_setOf_eq] at h
  exact h

/-- The coupling of card 37, with the passes abstract. -/
theorem arcMatch_glue {Ω Ω' Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {S : Ω → Z} {S' : Ω' → Z} {Y' : Ω' → Y}
    {A : Z → Y} (hS : Measurable S) (hS' : Measurable S') (hY' : Measurable Y') (hA : Measurable A)
    {δ τ : ℝ≥0∞} (h1 : TVLe (P'.map S') (P.map S) δ) (h2 : TVLe (P.map S) (P'.map S') δ)
    {B : Set (Y × Y)} (hB : MeasurableSet B) {H : Set Z} (hH : MeasurableSet H)
    (hHP : P {h | S h ∉ H} ≤ τ) {Bad : Set Ω'} (hBad : P' Bad ≤ τ)
    (hgood : ∀ h, h ∉ Bad → S' h ∈ H → (Y' h, A (S' h)) ∈ B) (hδ : δ ≤ τ) :
    ∃ J : Measure (Y × Y), IsProbabilityMeasure J ∧ TVLe (P'.map Y') (J.map Prod.fst) δ ∧
      J.map Prod.snd = P.map (fun ω => A (S ω)) ∧ J Bᶜ ≤ τ + (τ + τ) + τ := by
  obtain ⟨J, hJ, j1, j2, j3⟩ := exists_match hS hS' hY' hA h1 h2 hB
  have hH' : P' {h | S' h ∉ H} ≤ τ + δ := by
    have h := h1 (Hᶜ.indicator 1) (measurable_const.indicator hH.compl) (fun z => by
      exact indicator_apply_le' (fun _ => le_rfl) (fun _ => bot_le))
    rw [lintegral_indicator_one hH.compl, lintegral_indicator_one hH.compl,
      Measure.map_apply hS' hH.compl, Measure.map_apply hS hH.compl] at h
    exact h.trans (add_le_add hHP le_rfl)
  have hbad : P' {ω | (Y' ω, A (S' ω)) ∉ B} ≤ τ + (τ + δ) := by
    have hsub : {ω | (Y' ω, A (S' ω)) ∉ B} ⊆ Bad ∪ {h | S' h ∉ H} := by
      intro h hh
      by_cases hb : h ∈ Bad
      · exact Or.inl hb
      · exact Or.inr fun hh' => hh (hgood h hb hh')
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hBad hH'))
  refine ⟨J, hJ, j1, j2, j3.trans ?_⟩
  exact add_le_add (hbad.trans (add_le_add le_rfl (add_le_add le_rfl hδ))) hδ

theorem arcMatch_of_obsClose {k : ℝ} (hk : ordinary k)
  (hclose : ∀ (w : Wall), w.valid → w.top < 0 → ∀ θ : ℝ, 0 < θ →
      ∃ T : ℕ → Set C(K,Sph), (∀ N, MeasurableSet (T N)) ∧ Monotone T ∧
        (∀ z : CodedCursor, CodeGeom k w z → lastConn z → ∃ N, z.1 ∈ T N) ∧
        ∀ N, ∃ R : ℝ, 0 < R ∧ ∀ (z : CodedCursor) (c ξ : ℝ) (q : Curve), CodeGeom k w z → lastConn z →
          z.1 ∈ T N → 0 < c → (∀ i, w.pos i < c) → FarCurve R ξ q →
          N42_1ChartRead.eval z.1 (realPt ξ) = realPt (-c) →
          Close θ (obs (w.changeTop c) (z.2.2.2.join (mapCurve z.1 q)))
            (obs w (z.2.2.2.join (mapCurve z.1 (alongRay .left))))) :
    ArcMatch k := by
  intro w c hw htop hc hc' ρ ε hρ hε
  obtain ⟨δ, hδ, hTV⟩ := far_states hk hw htop hc hc' w.steps.length
  obtain ⟨T, hTm, hTmono, hTcov, hTR⟩ := hclose w hw htop _ hρ
  have hQ : IsProbabilityMeasure ((passWord k .left w).field k) :=
    N7_3Base.isProbabilityMeasure_word_field hk.1 _
  have hSm : Measurable (origState k w w.steps.length) := (measurable_states k w 0 _).1
  have hAm : Measurable fun z : CodedCursor => z.2.2.2.join (mapCurve z.1 (alongRay .left)) :=
    measurable_code_join (alongRay .left)
  have hgood : ∀ᵐ h ∂(passWord k .left w).field k,
      origState k w w.steps.length h ∈ {z | CodeGeom k w z ∧ lastConn z} := by
    filter_upwards [orig_last hk hw htop] with h hh
    exact ⟨hh.2.1, hh.1⟩
  obtain ⟨G, hGm, hGA, hG⟩ := exists_good_states _ hSm hgood
  have h4 : (0:ℝ≥0∞) < ENNReal.ofReal (ε/4) := ENNReal.ofReal_pos.2 (by positivity)
  have hN : ∃ N, (passWord k .left w).field k {h | (origState k w w.steps.length h).1 ∉ T N}
      ≤ ENNReal.ofReal (ε/4) := by
    have hanti : Antitone fun N => {h | (origState k w w.steps.length h).1 ∉ T N} :=
      fun a b hab h hh ha => hh (hTmono hab ha)
    have htend := tendsto_measure_iInter_atTop (μ := (passWord k .left w).field k)
      (s := fun N => {h | (origState k w w.steps.length h).1 ∉ T N})
      (fun N => ((measurable_fst.comp hSm) (hTm N)).compl.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h0 : (passWord k .left w).field k
        (⋂ N, {h | (origState k w w.steps.length h).1 ∉ T N}) = 0 := by
      refine measure_mono_null (fun h hh => ?_) (ae_iff.1 hgood)
      intro hg
      obtain ⟨N, hN⟩ := hTcov _ hg.1 hg.2
      exact mem_iInter.1 hh N hN
    rw [h0] at htend
    exact (htend.eventually_le_const h4).exists
  obtain ⟨N, hN⟩ := hN
  obtain ⟨R, hR, hclose⟩ := hTR N
  have htail := far_tail hk hw htop hc hc' hR
  have hHm : MeasurableSet (G ∩ {z : CodedCursor | z.1 ∈ T N}) :=
    hGm.inter (measurable_fst (hTm N))
  have hHQ : (passWord k .left w).field k
      {h | origState k w w.steps.length h ∉ G ∩ {z | z.1 ∈ T N}} ≤ ENNReal.ofReal (ε/4) := by
    have hsub : {h | origState k w w.steps.length h ∉ G ∩ {z | z.1 ∈ T N}} ⊆
        {h | origState k w w.steps.length h ∉ G} ∪
          {h | (origState k w w.steps.length h).1 ∉ T N} := by
      intro h hh
      by_cases hg : origState k w w.steps.length h ∈ G
      · exact Or.inr fun ht => hh ⟨hg, ht⟩
      · exact Or.inl hg
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ae_iff.1 hG, zero_add]
    exact hN
  filter_upwards [htail.eventually_le_const h4, hδ.eventually_le_const h4] with n htn hdn
  have hP : IsProbabilityMeasure ((passWord k .left (w.changeTop (c n))).field k) :=
    N7_3Base.isProbabilityMeasure_word_field hk.1 _
  have hlen : (w.changeTop (c n)).steps.length + 1 = w.steps.length + 2 := by
    simp [Wall.changeTop]
  have hS'm : Measurable fun h => dropCur (farState k w (c n) w.steps.length h) :=
    measurable_dropCur.comp (measurable_states k w (c n) _).2
  have hY'm : Measurable (codedArc k .left (passWord k .left (w.changeTop (c n)))
      (w.steps.length + 2)) := N8_2PassPrem.measurable_codedArc _ _ _ _
  have hBm : MeasurableSet {l : Curve × Curve |
      Close ρ (obs (w.changeTop (c n)) l.1) (obs w l.2)} :=
    measurableSet_close_obs ρ (w.changeTop (c n)) w
  obtain ⟨J, hJ, h1, h2, h3⟩ := arcMatch_glue hSm hS'm hY'm hAm (hTV n).1 (hTV n).2.1 hBm hHm hHQ
    (Bad := {h | ¬ FarTail R (c n) (farState k w (c n) w.steps.length h)
      (codedArc k .left (passWord k .left (w.changeTop (c n))) (w.steps.length + 2) h)}) htn
    (fun h hF hH => by
      obtain ⟨_, hinv, q, hq, harc⟩ := not_not.1 hF
      have hg := hGA hH.1
      have := hclose (dropCur (farState k w (c n) w.steps.length h)) (c n)
        (farOf (farState k w (c n) w.steps.length h)) q hg.1 hg.2 hH.2 (hc n).1 (hc n).2 hq hinv
      show Close ρ (obs (w.changeTop (c n))
          (codedArc k .left (passWord k .left (w.changeTop (c n))) (w.steps.length + 2) h))
        (obs w ((dropCur (farState k w (c n) w.steps.length h)).2.2.2.join
          (mapCurve (dropCur (farState k w (c n) w.steps.length h)).1 (alongRay .left))))
      rw [harc]
      exact this) hdn
  refine ⟨J, hJ, ?_, ?_, ?_⟩
  · rw [passLaw, hlen]
    exact N8_2TV.tvLe_mono (hdn.trans (ENNReal.ofReal_le_ofReal (by linarith))) h1
  · rw [h2, passLaw]
    refine Measure.map_congr ?_
    filter_upwards [orig_last hk hw htop] with h hh
    exact hh.2.2.symm
  · refine h3.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-! ## The new predicates can hold -/

example (s : Side) (w : Word) : DropZero s w w := ⟨Or.inl rfl, Or.inl rfl⟩

example : (0, (fun _ => -1, fun _ => 1)) ∈ Good 1 1 :=
  ⟨fun _ => by norm_num, fun _ => by norm_num, Subsingleton.strictAnti _, Subsingleton.strictMono _⟩

example (c : ℝ) : FarInv c (N7_3Geometry.idCode, ⟨[(-c, 0)], []⟩, false, default) := by
  unfold FarInv farOf
  exact eval_idCode_realPt _

example : LastFar 1 (N7_3Geometry.idCode, ⟨[(-1, 1)], []⟩, false, default) :=
  ⟨rfl, by norm_num [farOf], fun p hp => by simp [N8_2FarInv.dropFar] at hp⟩

/-! ## The root -/

/-- **8.2**, given the closeness of the observations. -/
theorem n8_2_of_obsClose (k : ℝ) (hk : ordinary k)
    (hclose : ∀ (w : Wall), w.valid → w.top < 0 → ∀ θ : ℝ, 0 < θ →
        ∃ T : ℕ → Set C(K,Sph), (∀ N, MeasurableSet (T N)) ∧ Monotone T ∧
          (∀ z : CodedCursor, CodeGeom k w z → lastConn z → ∃ N, z.1 ∈ T N) ∧
          ∀ N, ∃ R : ℝ, 0 < R ∧ ∀ (z : CodedCursor) (c ξ : ℝ) (q : Curve), CodeGeom k w z → lastConn z →
            z.1 ∈ T N → 0 < c → (∀ i, w.pos i < c) → FarCurve R ξ q →
            N42_1ChartRead.eval z.1 (realPt ξ) = realPt (-c) →
            Close θ (obs (w.changeTop c) (z.2.2.2.join (mapCurve z.1 q)))
              (obs w (z.2.2.2.join (mapCurve z.1 (alongRay .left)))))
    (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Tendsto b atTop atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  N8_2From73.n8_2_of_nearTop hk
    (nearTop_of_arcs hk (arcMatch_of_obsClose hk hclose)
      (arcDown_of_passCont hk (N8_1StageAlign.passCont hk)))
    M hm u hu h b hc hb

end IGBlueprint.Lib.N8_2Arc
