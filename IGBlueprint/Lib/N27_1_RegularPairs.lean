import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N25_1Seeds
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N22_1AeMapSourceSigma
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1Nested
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N1_1Cond

/-! Node 27.1, piece 13i: the rays of the actual experiment and of the resampled one are regular. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Versions

theorem atTip_stopped {e : PlaneRay} {s T : ℝ} (h : e.atTip s) (hs : s ≤ T) :
    (e.absolute T).atTip s := by
  unfold PlaneRay.atTip at h ⊢
  rw [StopAgree.trace_absolute hs, StopAgree.inv_absolute hs, StopAgree.w_absolute hs,
    StopAgree.absolute_eta_of_le hs]
  exact h

theorem atTip_turned {a : PlaneRay} {s : ℝ} (h : a.atTip s) (j : ℤ) : (a.addIndex j).atTip s := by
  show reciprocalDisk (a.trace s) s (a.inv s) ∧
    a.inv s (cpt ((a.addIndex j).w s)) = pt (a.η s)
  rw [N26_1.w_addIndex]
  exact h

/-- The properties of a ray that are checked at its source. -/
def goodRay (V : ℕ → Window) (v : Ray) : Prop :=
  Ray.consistent V v ∧ (∀ m, v m ∈ N20_0.planeCont ∧ Tendsto (v m).η atBot (𝓝 0)) ∧
  (∀ m, ∀ s ≤ (v m).exitTime (V m), (v m).atTip s) ∧ ∀ m, logStage (V m) (v m)

theorem regular_of_goodRay {U : Window} {z : ℂ} {v : Ray}
    (hE : Exhausts (around U z) (exhauster (around U z)))
    (h : goodRay (exhauster (around U z)) v) : Transfer.regular U z v := by
  obtain ⟨hc, hr, ht, hs⟩ := h
  refine ⟨hE, hc, hr, ?_, ClockLog (StageOrder hE hc hr) hE hs⟩
  intro t hl
  have hm : t ≤ Ray.endTime (around U z) v
      (sInf {n | t ≤ Ray.endTime (around U z) v n}) := Nat.sInf_mem hl
  exact atTip_stopped (ht _ t hm) le_rfl

/-- An assertion about rays that holds at a standard source holds under the law of the ray. -/
theorem ae_map_ray_of_coded {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {J : Measure α} [IsFiniteMeasure J]
    {enc : α → β} {dec : β → α} (henc : Measurable enc) (hdec : Measurable dec)
    (hid : ∀ᵐ x ∂J, dec (enc x) = x) {V : α → Ray} (hV : Measurable V)
    (hc : ∀ᵐ x ∂J, ∀ m, V x m ∈ N20_0.planeCont) {A : Ray → Prop}
    (hA : ∀ᵐ x ∂J, A (V x)) : ∀ᵐ v ∂J.map V, A v := by
  have hboth : ∀ᵐ x ∂J, A (V x) ∧ ∀ m, V x m ∈ N20_0.planeCont := hA.and hc
  set N := toMeasurable J {x | ¬ (A (V x) ∧ ∀ m, V x m ∈ N20_0.planeCont)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : J N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hboth
  have hgood : ∀ᵐ b ∂J.map enc, dec b ∈ Nᶜ := by
    refine (ae_map_iff henc.aemeasurable (hdec hNm.compl)).2 ?_
    filter_upwards [hid, measure_eq_zero_iff_ae_notMem.1 hN0] with x hx hn
    rw [hx]; exact hn
  set f : β → ℕ → N21_2.PlaneCode := fun b m => N21_2.encodePlane (V (dec b) m) with hf
  have hfm : Measurable f := Measurable.of_eval fun m =>
    N21_2.measurable_encodePlane.comp ((measurable_pi_apply m).comp (hV.comp hdec))
  have h := N22_1.ae_map_pred_source_sigmaFinite (P := J.map enc) hfm
    (p := fun s => A (fun m => N21_2.decodePlane (s m))) (by
      filter_upwards [hgood] with b hb
      have hb' : A (V (dec b)) ∧ ∀ m, V (dec b) m ∈ N20_0.planeCont := by
        by_contra hn
        exact hb (subset_toMeasurable _ _ hn)
      have e : (fun m => N21_2.decodePlane (f b m)) = V (dec b) :=
        funext fun m => N21_2.decodePlane_encode (hb'.2 m)
      rw [e]; exact hb'.1)
  set es : Ray → ℕ → N21_2.PlaneCode := fun v m => N21_2.encodePlane (v m) with hesd
  have hes : Measurable es := Measurable.of_eval fun m =>
    N21_2.measurable_encodePlane.comp (measurable_pi_apply m)
  have hmap : (J.map enc).map f = (J.map V).map es := by
    rw [Measure.map_map hfm henc, Measure.map_map hes hV]
    refine Measure.map_congr ?_
    filter_upwards [hid] with x hx
    show f (enc x) = es (V x)
    funext m
    simp only [hf, hesd, hx]
  rw [hmap] at h
  have hcm : ∀ᵐ v ∂J.map V, ∀ m, v m ∈ N20_0.planeCont := by
    refine ae_all_iff.2 fun m => ?_
    refine (ae_map_iff hV.aemeasurable
      ((measurable_pi_apply m) N20_0.measurableSet_planeCont)).2 ?_
    exact hc.mono fun x hx => hx m
  filter_upwards [ae_of_ae_map hes.aemeasurable h, hcm] with v hv hvc
  have e : (fun m => N21_2.decodePlane (es v m)) = v :=
    funext fun m => N21_2.decodePlane_encode (hvc m)
  rwa [e] at hv

theorem proper_goodRay {p : Seed} (hp : p.good) (hq : p.q < 4) {V : Window} {mV : ℂ → ℝ}
    (hprop : properData V mV) (hExh : Exhausts V (exhauster V)) :
    ∀ᵐ v ∂(maximal p V mV).map Prod.fst, goodRay (exhauster V) v := by
  have h22 := N25_1.n22_1_hyp p V mV hp hprop
  have hMax : Maximal p V mV (exhauster V) (maximal p V mV) := by
    obtain ⟨J, hJ, _⟩ := h22.2.2.1 (exhauster V) hExh
    exact Classical.epsilon_spec ⟨J, hJ⟩
  have : IsProbabilityMeasure (maximal p V mV) := hMax.1
  have hPres : ∀ m : ℕ, ExitPrescription p mV (exhauster V m) (exitJoint p mV (exhauster V m) V) :=
    fun m => by
      obtain ⟨⟨J', hJ', _⟩, _, _⟩ := h22.1 (exhauster V m) (hExh.1 m).1
      exact Classical.epsilon_spec ⟨J', hJ'⟩
  have hstage : ∀ m : ℕ, ∀ᵐ y ∂maximal p V mV,
      (y.1 m ∈ N20_0.planeCont ∧ Tendsto (y.1 m).η atBot (𝓝 0)) ∧
      (∀ s ≤ (y.1 m).exitTime (exhauster V m), (y.1 m).atTip s) ∧
      logStage (exhauster V m) (y.1 m) := fun m => by
    have hJ := hPres m
    have h1 : ∀ᵐ q ∂(exitJoint p mV (exhauster V m) V),
        (q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0)) ∧
        (∀ s ≤ q.1.exitTime (exhauster V m), q.1.atTip s) ∧
        logStage (exhauster V m) q.1 := by
      filter_upwards [N22_1.exit_continuous hJ, hJ.2.1, ProperStage hp hq hprop (hExh.1 m).1]
        with q hqc hq' hql
      exact ⟨⟨hqc, hq'.2.1.1.1⟩, fun s hs => (hq'.2.1.1.2.2.2 s hs).2.1, hql⟩
    exact ae_of_ae_map (p := fun q : ExitPair V =>
      (q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0)) ∧
      (∀ s ≤ q.1.exitTime (exhauster V m), q.1.atTip s) ∧
      logStage (exhauster V m) q.1) (hMax.2.2 m).1 ((hMax.2.2 m).2.symm ▸ h1)
  have hall : ∀ᵐ y ∂maximal p V mV, goodRay (exhauster V) y.1 := by
    filter_upwards [ae_all_iff.2 hstage, hMax.2.1] with y h1 h2
    exact ⟨h2, fun m => (h1 m).1, fun m => (h1 m).2.1, fun m => (h1 m).2.2⟩
  set enc : MaxPair V → (ℕ → N21_2.PlaneCode) × Fld V :=
    fun x => (fun m => N21_2.encodePlane (x.1 m), x.2) with henc
  set dec : (ℕ → N21_2.PlaneCode) × Fld V → MaxPair V :=
    fun c => (fun m => N21_2.decodePlane (c.1 m), c.2) with hdec
  have hencm : Measurable enc :=
    (Measurable.of_eval fun m => N21_2.measurable_encodePlane.comp
      ((measurable_pi_apply m).comp measurable_fst)).prodMk measurable_snd
  have hdecm : Measurable dec :=
    (Measurable.of_eval fun m => N21_2.measurable_decodePlane.comp
      ((measurable_pi_apply m).comp measurable_fst)).prodMk measurable_snd
  have : Nonempty ((ℕ → N21_2.PlaneCode) × Fld V) := by
    have : Nonempty (MaxPair V) := nonempty_of_isProbabilityMeasure (maximal p V mV)
    obtain ⟨x⟩ := this
    exact ⟨enc x⟩
  refine ae_map_ray_of_coded hencm hdecm ?_ measurable_fst
    (hall.mono fun y hy m => (hy.2.1 m).1) hall
  filter_upwards [hall] with x hx
  exact Prod.ext (funext fun m => N21_2.decodePlane_encode (hx.2.1 m).1) rfl

/-- The ray read from a whole plane ray after `j` turns. -/
def turnedRay (j : ℤ) (a : PlaneRay) : Ray :=
  fun n => (N20_0.planeContinuous (a.addIndex j)).exitRay (exhauster ⊤ n)

theorem measurable_turnedRay (j : ℤ) : Measurable (turnedRay j) :=
  Measurable.of_eval fun n => (N22_1.measurable_exitRay_version _).comp
    (N26_1.measurable_addIndex.comp (measurable_id.prodMk measurable_const))

theorem turned_cont {a : PlaneRay} (ha : a ∈ N20_0.planeCont) (j : ℤ) :
    a.addIndex j ∈ N20_0.planeCont :=
  ⟨⟨ha.1.1.add continuous_const, ha.1.2⟩, ha.2⟩

theorem turned_good {a : PlaneRay} (ha : a ∈ N20_0.planeCont) (hL : N29_1.LogProps a)
    (htl : Continuous a.tipLog) (hExh : Exhausts ⊤ (exhauster ⊤)) (j : ℤ) :
    goodRay (exhauster ⊤) (turnedRay j a) := by
  have hec := turned_cont ha j
  have hR : turnedRay j a = fun n => (a.addIndex j).exitRay (exhauster ⊤ n) := by
    funext n
    show (N20_0.planeContinuous (a.addIndex j)).exitRay _ = _
    rw [N25_1.planeContinuous_eq_of_cont hec]
  have he : N29_1.TipProps (a.addIndex j) := N29_1.tipProps_addIndex hL.toTipProps j
  have hspec := fun n => N29_1.exitTime_spec he (N29_1.zero_mem_exhauster n)
    (N29_1.isBounded_exhauster n)
  have hend : ∀ n, (turnedRay j a n).exitTime (exhauster ⊤ n)
      = (a.addIndex j).exitTime (exhauster ⊤ n) := fun n => by
    rw [hR]
    exact N29_1.exitTime_absolute he (N29_1.zero_mem_exhauster n) (N29_1.isBounded_exhauster n)
  refine ⟨fun m => ?_, fun m => ?_, fun m s hs => ?_, fun m => ?_⟩
  · rw [hR]
    set e := a.addIndex j with hed
    refine ⟨(N22_1.exitRay_stopped_of_hit (N29_1.zero_mem_exhauster m) he.cont he.zero
      ⟨_, (hspec m).1⟩).2, ?_⟩
    set tm := e.exitTime (exhauster ⊤ m) with htm
    set tm1 := e.exitTime (exhauster ⊤ (m + 1)) with htm1
    have hsub : points (exhauster ⊤ m) ⊆ points (exhauster ⊤ (m + 1)) :=
      subset_closure.trans (hExh.1 m).2.2
    have hle : tm ≤ tm1 := by
      by_contra hlt
      exact (hspec (m + 1)).1 (hsub ((hspec m).2 tm1 (not_le.1 hlt)))
    have hT : (e.exitRay (exhauster ⊤ (m + 1))).exitTime (exhauster ⊤ m) = tm :=
      N22_1.exitTime_absolute_of_first hle (hspec m).1 (hspec m).2
    show (e.exitRay (exhauster ⊤ (m + 1))).absolute
        ((e.exitRay (exhauster ⊤ (m + 1))).exitTime (exhauster ⊤ m)) = e.absolute tm
    rw [hT]
    show (e.absolute tm1).absolute tm = e.absolute tm
    rw [N22_1.absolute_absolute, min_eq_right hle]
  · rw [hR]
    exact ⟨N25_1.absolute_mem_planeCont hec _, he.zero.comp (tendsto_atBot_mono (fun t => min_le_right _ t) tendsto_id)⟩
  · rw [hend] at hs
    rw [hR]
    exact atTip_stopped (atTip_turned (hL.tip s) j) hs
  · rw [hR]
    exact ⟨a, j, hL, htl, rfl⟩

/-- The regularity of the receiver ray of an index, under its law. -/
theorem raySupport {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ} (hv : d.valid k) (i : ℕ) :
    Exhausts (around d.b.U (d.z i)) (exhauster (around d.b.U (d.z i))) ∧
    ∀ᵐ v ∂d.P.map (fun x => d.γ x i), goodRay (exhauster (around d.b.U (d.z i))) v := by
  have hE := (LabelRegular hv.1 i).2.2
  obtain ⟨hk, hfits, _, _, hSam, _⟩ := hv.1
  refine ⟨hE, ?_⟩
  set p : Seed := .flow k 0 0 with hpd
  have hp : p.good := ⟨hk.1, by
    simp [p, Seed.flow]
    linarith [hk.2]⟩
  have hq : p.q < 4 := by
    change k < 4
    exact hk.2
  by_cases htop : d.b.U = ⊤
  · have hS := hSam i
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨_, hγm, e, heLaw, hseq⟩ := hS
    have hfst : HasLawOn d.P e p.rayLaw := by
      refine ⟨heLaw.1.fst, ?_⟩
      have h := congrArg (fun m => m.map Prod.fst) heLaw.2
      rw [N24_5.map_fst_entrance hp,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable heLaw.1] at h
      exact h
    have har : around d.b.U (d.z i) = ⊤ := by simp [around, htop]
    rw [har] at hE ⊢
    have : IsProbabilityMeasure p.rayLaw := (N24_5.planeLaw_rayLaw hp).1
    have hsrc : ∀ᵐ a ∂p.rayLaw, a ∈ N20_0.planeCont ∧ N29_1.LogProps a ∧ Continuous a.tipLog := by
      filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, N29_1.ae_logProps hp hq,
        N29_1.ae_continuous_tipLog hp hq] with a ha hl htl
      have hU : Continuous a.U := continuous_iff_continuousAt.2 fun t =>
        (ha.1 (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
      exact ⟨⟨⟨hU, hl.cont⟩, ha.2.1⟩, hl, htl⟩
    have hj : ∀ j : ℤ, ∀ᵐ v ∂p.rayLaw.map (turnedRay j), goodRay (exhauster ⊤) v := by
      intro j
      have : Nonempty N21_2.PlaneCode := by
        have : Nonempty PlaneRay := ⟨default⟩
        exact ⟨N21_2.encodePlane default⟩
      refine ae_map_ray_of_coded N21_2.measurable_encodePlane N21_2.measurable_decodePlane
        (hsrc.mono fun a ha => N21_2.decodePlane_encode ha.1) (measurable_turnedRay j) ?_ ?_
      · filter_upwards [hsrc] with a ha m
        show (N20_0.planeContinuous (a.addIndex j)).exitRay _ ∈ N20_0.planeCont
        rw [N25_1.planeContinuous_eq_of_cont (turned_cont ha.1 j)]
        exact N25_1.absolute_mem_planeCont (turned_cont ha.1 j) _
      · filter_upwards [hsrc] with a ha
        exact turned_good ha.1 ha.2.1 ha.2.2 hE j
    set N : ℤ → Set Ray := fun j =>
      toMeasurable (p.rayLaw.map (turnedRay j)) {v | ¬ goodRay (exhauster ⊤) v} with hN
    have hNm : MeasurableSet (⋂ j, N j) :=
      MeasurableSet.iInter fun j => measurableSet_toMeasurable _ _
    have hN0 : ∀ j, p.rayLaw.map (turnedRay j) (N j) = 0 := fun j => by
      rw [hN]; dsimp only
      rw [measure_toMeasurable]; exact ae_iff.1 (hj j)
    have hnot : ∀ᵐ x ∂d.P, d.γ x i ∉ ⋂ j, N j := by
      have h1 : ∀ᵐ x ∂d.P, ∀ j, turnedRay j (e x) ∉ N j := by
        refine ae_all_iff.2 fun j => ?_
        have h2 : ∀ᵐ a ∂p.rayLaw, turnedRay j a ∉ N j :=
          ae_of_ae_map (measurable_turnedRay j).aemeasurable
            (measure_eq_zero_iff_ae_notMem.1 (hN0 j))
        exact ae_of_ae_map (p := fun a => turnedRay j a ∉ N j) hfst.1 (hfst.2.symm ▸ h2)
      have h3 : ∀ᵐ x ∂d.P, e x ∈ N20_0.planeCont :=
        ae_of_ae_map (p := fun a : PlaneRay => a ∈ N20_0.planeCont) hfst.1
          (hfst.2.symm ▸ hsrc.mono fun a ha => ha.1)
      filter_upwards [h1, h3, hseq] with x hx hc hs hmem
      obtain ⟨j, _, hγx⟩ := hs
      change d.γ x i = _ at hγx
      have he : d.γ x i = turnedRay j (e x) := by
        rw [hγx]
        funext n
        show ((e x).addIndex j).exitRay (exhauster ⊤ n)
          = (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ n)
        rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
      exact hx j (he ▸ mem_iInter.1 hmem j)
    have h0 : d.P.map (fun x => d.γ x i) (⋂ j, N j) = 0 := by
      rw [Measure.map_apply_of_aemeasurable hγm hNm]
      exact measure_eq_zero_iff_ae_notMem.2 hnot
    refine ae_iff.2 (measure_mono_null ?_ h0)
    exact fun v hv' => mem_iInter.2 fun j => subset_toMeasurable _ _ hv'
  · have hS := hSam i
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨hzU, _, hLaw⟩ := hS
    have hprop : properData (around d.b.U (d.z i)) (fun w => d.b.m (w + d.z i) + d.θ * p.σ) :=
      N25_1.properData_around hfits.1 hfits.2.1 htop hzU (d.θ * p.σ)
    have h := proper_goodRay hp hq hprop hE
    have he : d.P.map (fun x => d.γ x i)
        = (maximal p (around d.b.U (d.z i)) (fun w => d.b.m (w + d.z i) + d.θ * p.σ)).map
          Prod.fst := by
      rw [← hLaw.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hLaw.1]
      rfl
    rw [he]
    exact h

variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ}
  {K : Kernel (Fld d.b.U) (ℕ → Ray)} {R : Kernel Rc (Input d.b)}

-- 13i
theorem regularPairs (hv : d.valid k)
    (hK : IsMarkovKernel K) (hg : Given d.P d.h d.γ K)
    (hR : IsMarkovKernel R) (hG : Given d.P d.rc d.raw R) (n : ℕ) :
    (∀ᵐ x ∂d.P, typical d k n (orig d n x)) ∧
      (∀ᵐ r ∂d.P.map d.rc, ∀ᵐ x ∂R r, ∀ᵐ w ∂K x.1, typical d k n (res n r x.2 w)) := by
  have : IsProbabilityMeasure d.P := hv.1.2.2.1
  set Q : ℕ → Ray → Prop := fun i => goodRay (exhauster (around d.b.U (d.z i))) with hQ
  have hreg : ∀ i v, Q i v → Transfer.regular d.b.U (d.z i) v := fun i v h =>
    regular_of_goodRay (raySupport hv i).1 h
  set M : ℕ → Set Ray := fun i =>
    toMeasurable (d.P.map (fun x => d.γ x i)) {v | ¬ Q i v} with hM
  have hMm : ∀ i, MeasurableSet (M i) := fun i => measurableSet_toMeasurable _ _
  have hM0 : ∀ i, d.P.map (fun x => d.γ x i) (M i) = 0 := fun i => by
    rw [hM]; dsimp only
    rw [measure_toMeasurable]; exact ae_iff.1 (raySupport hv i).2
  have hQM : ∀ i v, v ∉ M i → Q i v := fun i v h => by
    by_contra hn
    exact h (subset_toMeasurable _ _ hn)
  have hγ : ∀ i, AEMeasurable (fun x => d.γ x i) d.P := fun i =>
    (measurable_pi_apply i).comp_aemeasurable hg.2.1
  have hMa : ∀ᵐ x ∂d.P, ∀ i, d.γ x i ∉ M i :=
    ae_all_iff.2 fun i => ae_of_ae_map (hγ i) (measure_eq_zero_iff_ae_notMem.1 (hM0 i))
  have hlive : ∀ᵐ x ∂d.P, Ray.live (around d.b.U (d.z 0)) (d.γ x 0) (d.T x) := hv.2.1.2
  refine ⟨?_, ?_⟩
  · filter_upwards [hMa, hlive] with x hx hl
    refine ⟨⟨hreg 0 _ (hQM 0 _ (hx 0)), hl, hreg _ _ (hQM _ _ (hx _))⟩, fun hlt => ?_⟩
    obtain ⟨m, hm⟩ := hl
    exact ⟨m, (le_of_lt hlt).trans hm⟩
  -- the resampled experiment
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure d.P
  obtain ⟨x0⟩ := hΩ
  have : Nonempty (Input d.b) := ⟨d.raw x0⟩
  have : Nonempty (ℕ → Ray) := ⟨d.γ x0⟩
  set A0 := around d.b.U (d.z 0) with hA0
  set G : Set (Fld d.b.U) := ⋂ j, {h | K h {w | w j ∈ M j} = 0} with hGd
  have hGm : MeasurableSet G := MeasurableSet.iInter fun j =>
    measurableSet_eq_fun (K.measurable_coe ((measurable_pi_apply j) (hMm j))) measurable_const
  have hGa : ∀ᵐ x ∂d.P, d.h x ∈ G := by
    obtain ⟨κ, hκm, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hg
    have h1 : ∀ j, ∀ᵐ h ∂d.P.map d.h, K h {w | w j ∈ M j} = 0 := fun j => by
      have h2 : ∀ᵐ z ∂d.P.map (fun x => (d.h x, d.γ x)), z.2 j ∉ M j := by
        refine (ae_map_iff (hg.1.prodMk hg.2.1)
          (((measurable_pi_apply j).comp measurable_snd) (hMm j)).compl).2 ?_
        exact hMa.mono fun x hx => hx j
      rw [hlaw] at h2
      filter_upwards [Measure.ae_ae_of_ae_compProd h2, hκK] with h hh he
      rw [he] at hh
      exact measure_eq_zero_iff_ae_notMem.2 hh
    have h3 : ∀ᵐ h ∂d.P.map d.h, h ∈ G := by
      filter_upwards [ae_all_iff.2 h1] with h hh
      exact mem_iInter.2 hh
    exact ae_of_ae_map hg.1 h3
  set S : Set (Rc × Input d.b) := {z | z.2.1 ∈ G} ∩ {z | z.2.2 ∉ M 0} ∩
    ⋃ m, {z | z.1.1.1 ≤ (N20_0.planeContinuous (z.2.2 m)).exitTime (exhauster A0 m)} with hSd
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {z : Rc × Input d.b | z.2.1 ∈ G} :=
      (measurable_fst.comp measurable_snd) hGm
    have h2 : MeasurableSet {z : Rc × Input d.b | z.2.2 ∉ M 0} :=
      ((measurable_snd.comp measurable_snd) (hMm 0)).compl
    refine (h1.inter h2).inter (MeasurableSet.iUnion fun m => ?_)
    exact measurableSet_le (measurable_fst.comp (measurable_fst.comp measurable_fst))
      ((N22_1.measurable_exitTime_version _).comp
        ((measurable_pi_apply m).comp (measurable_snd.comp measurable_snd)))
  have hSa : ∀ᵐ x ∂d.P, (d.rc x, d.raw x) ∈ S := by
    filter_upwards [hGa, hMa, hlive] with x h1 h2 h3
    refine ⟨⟨h1, h2 0⟩, ?_⟩
    obtain ⟨m, hm⟩ := h3
    refine mem_iUnion.2 ⟨m, ?_⟩
    show d.T x ≤ (N20_0.planeContinuous (d.γ x 0 m)).exitTime (exhauster A0 m)
    rw [N25_1.planeContinuous_eq_of_cont ((hQM 0 _ (h2 0)).2.1 m).1]
    exact hm
  have hS' : ∀ᵐ z ∂d.P.map (fun x => (d.rc x, d.raw x)), z ∈ S :=
    (ae_map_iff (hG.1.prodMk hG.2.1) hSm).2 hSa
  obtain ⟨κ, hκm, hκR, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  rw [hlaw] at hS'
  filter_upwards [Measure.ae_ae_of_ae_compProd hS', hκR] with r hr he
  rw [he] at hr
  filter_upwards [hr] with x hx
  obtain ⟨⟨hxG, hxM⟩, hxL⟩ := hx
  have hQ0 := hQM 0 _ hxM
  have hl : Ray.live A0 x.2 r.1.1 := by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hxL
    refine ⟨m, ?_⟩
    change r.1.1 ≤ (N20_0.planeContinuous (x.2 m)).exitTime (exhauster A0 m) at hm
    rwa [N25_1.planeContinuous_eq_of_cont (hQ0.2.1 m).1] at hm
  have hw : ∀ᵐ w ∂K x.1, ∀ j, w j ∉ M j :=
    ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (mem_iInter.1 hxG j)
  filter_upwards [hw] with w hw'
  refine ⟨⟨hreg 0 _ hQ0, hl, hreg _ _ (hQM _ _ (hw' _))⟩, fun hlt => ?_⟩
  obtain ⟨m, hm⟩ := hl
  exact ⟨m, (le_of_lt hlt).trans hm⟩

end Versions
end Items
end IGBlueprint.Lib.N27_1.Q025
