import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N1_2Chart
import IGBlueprint.Lib.N1_3M3

/-!
# Restarts at a prefix stop, conditionally on the cut

The restarted path at a prefix stop, read in the chart of the cut, has a conditional law given
the cut that is a restart in the sense of `RestartsAs`. The chart is read off the cut alone
(`segChart`), by the uniqueness of the zipping chart given the segment.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint

local notation "I" => unitInterval

/-- The chart read off a segment: the zipping chart of a chosen good stage with that segment. -/
noncomputable def segChart (y : Curve) : SphereMap :=
  if h : ∃ p : Stage × ℝ≥0, p.1 ∈ GoodSt ∧ 0 < p.2 ∧ p.1.segment p.2 = y then
    h.choose.1.zipChart h.choose.2 else id

theorem segChart_eq {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) :
    ∃ b : Stage, ∃ s : ℝ≥0, b ∈ GoodSt ∧ 0 < s ∧ b.segment s = a.segment t ∧
      segChart (a.segment t) = b.zipChart s := by
  have h : ∃ p : Stage × ℝ≥0, p.1 ∈ GoodSt ∧ 0 < p.2 ∧ p.1.segment p.2 = a.segment t :=
    ⟨(a, t), ha, ht, rfl⟩
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  refine ⟨h.choose.1, h.choose.2, h1, h2, h3, ?_⟩
  unfold segChart
  rw [dif_pos h]

/-- **The chart read off the segment is the zipping chart** on the closed upper half. -/
theorem segChart_spec {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) :
    EqOn (segChart (a.segment t)) (a.zipChart t) (closure half) := by
  obtain ⟨b, s, hb, hs, hbs, e⟩ := segChart_eq ha ht
  rw [e]
  exact (zipChart_eqOn_of_segment hb ha hs ht hbs).2

/-- **The chart read off the segment is a chord chart** of the remaining domain. -/
theorem segChart_chord {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) :
    ∃ U, IsComp (half \ (a.segment t).trace) U ∧
      ChordChart (segChart (a.segment t)) U (a.segment t).finish pole := by
  obtain ⟨b, s, hb, hs, hbs, e⟩ := segChart_eq ha ht
  rw [e, ← hbs]
  exact zipChart_chord hb.2.2.1 hb.2.2.2 hb.1 hb.2.1 hs

/-- The path of a generated stage of infinite lifetime ends at `pole`. -/
theorem path_finish' {a : Stage} (hg : a.generated) (hl : a.life = ⊤) : a.path.finish = pole := by
  have hpath : a.path = Curve.ofRaw (N1_1.rawOf (N4_3Start.fromTime_continuousOn hg)) :=
    N1_1.ofFun_eq_rawOf _
  rw [hpath, N4_3Rep.finish_ofRaw]
  exact N4_5I.fromTime_one hl

/-- **A hit at a positive time makes the path live.** -/
theorem live_of_hit {S : PrefixStop} (hS : S.Valid) {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0}
    (ht0 : 0 < t) (ht : a.segment t ∈ S.hits) : a.path ∈ S.live := by
  obtain ⟨h1, h2⟩ := cut_segment hS ha.1 ha.2.1 ht
  refine ⟨h1, fun he => ?_⟩
  obtain ⟨τ, hτ, e⟩ := (hS.2.2 _ ht).1
  have hsub : (S.cut a.path).trace ⊆ (a.segment t).trace := by
    rw [h2, ← e, N15_1.trace_part _ le_rfl hτ.1 hτ.2]
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, ⟨hu.1, hu.2.trans hτ.2⟩, rfl⟩
  rw [he] at hsub
  have hf := hsub ⟨1, unitInterval.one_mem, rfl⟩
  rw [trace_segment ha ht0] at hf
  obtain ⟨z, -, hz⟩ := hf
  have hp : a.path.run 1 = pole := path_finish' ha.1 ha.2.1
  rw [hp] at hz
  exact OnePoint.coe_ne_infty z hz

theorem measurableSet_live {S : PrefixStop} (hS : S.Valid) : MeasurableSet S.live :=
  hS.1.inter (measurableSet_eq_fun hS.2.1 measurable_id).compl

/-- Without a hit of the constant curve, the hitting time of a good stage is not zero. -/
theorem hitE_ne_zero {S : PrefixStop} (hS : S.Valid) (hc0 : c0 ∉ S.hits) {a : Stage}
    (ha : a ∈ GoodSt) : hitE S a ≠ 0 := by
  intro h
  have hm := (hitE_le_iff hS ha 0).1 (by rw [h]; exact bot_le)
  rw [segment_zero ha.1] at hm
  exact hc0 hm

/-- **Live paths with the cut in `A₁` are the restart events before some `N`.** -/
theorem live_iff_hitB {S : PrefixStop} (hS : S.Valid) (hc0 : c0 ∉ S.hits) {a : Stage}
    (ha : a ∈ GoodSt) (A₁ : Set Curve) :
    (a.path ∈ S.live ∧ S.cut a.path ∈ A₁) ↔ ∃ n : ℕ, a ∈ hitB S ((n : ℝ≥0) + 1) A₁ := by
  have hpath : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
    (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)).symm
  constructor
  · rintro ⟨hp, hc⟩
    have hfin := hitE_lt_top hS ha hp
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin.ne
    refine ⟨n, ha.2.1, ?_, hitE_ne_zero hS hc0 ha, ?_⟩
    · refine hn.le.trans ?_
      rw [ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one]
      exact le_self_add
    · rw [hpath]
      exact hc
  · rintro ⟨n, -, hle, -, hc⟩
    have hpos : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    refine ⟨live_of_hit hS ha hpos ((hitE_le_iff hS ha _).1 hle), ?_⟩
    rw [← hpath]
    exact hc

theorem hitB_mono (S : PrefixStop) (A₁ : Set Curve) :
    Monotone fun n : ℕ => hitB S ((n : ℝ≥0) + 1) A₁ := by
  intro n m hnm a ha
  obtain ⟨h1, h2, h3, h4⟩ := ha
  refine ⟨h1, h2.trans (ENNReal.coe_le_coe.2 (add_le_add_left (Nat.cast_le.2 hnm) 1)), h3, h4⟩

theorem hitN_eq_TE {S : PrefixStop} {N : ℝ≥0} {A₁ : Set Curve} {a : Stage}
    (ha : a ∈ hitB S N A₁) : hitN S N a = (hitE S a).toNNReal := hitN_eq ha

/-- The cut read on stages through the measurable path. -/
noncomputable def cutM (S : PrefixStop) (a : Stage) : Curve :=
  S.cut (Curve.ofRaw (PathMeasurable.raw a))

/-- The uncapped hitting time, as a real time. -/
noncomputable def hitT (S : PrefixStop) (a : Stage) : ℝ≥0 := (hitE S a).toNNReal

theorem measurable_cutM {S : PrefixStop} (hS : S.Valid) : Measurable (cutM S) :=
  hS.2.1.comp PathMeasurable.measurable_path'

theorem measurable_hitT {S : PrefixStop} (hS : S.Valid) : Measurable (hitT S) :=
  (measurable_hitE hS).ennreal_toNNReal

/-- The restarted path depends on the restart time only through its value. -/
theorem rpathAt_congr (w : Word) {T T' : Stage → ℝ≥0} {a : Stage} (h : T a = T' a) :
    rpathAt w T a = rpathAt w T' a := by
  have e1 : rpathAt w T a = rpathAt w (fun _ => T a) a := rfl
  have e2 : rpathAt w T' a = rpathAt w (fun _ => T' a) a := rfl
  rw [e1, e2, h]

theorem rker_congr (K : ℝ) (w : Word) {T T' : Stage → ℝ≥0} {a : Stage} (h : T a = T' a) :
    rker K w T a = rker K w T' a := by
  have e1 : rker K w T a = rker K w (fun _ => T a) a := rfl
  have e2 : rker K w T' a = rker K w (fun _ => T' a) a := rfl
  rw [e1, e2, h]

open IGBlueprint.Lib.StageMarkov in
/-- **The joint law of the cut and the restarted path before `N`.** -/
theorem joint_hitB {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {S : PrefixStop}
    (hS : S.Valid) (hgood : ∀ᵐ a ∂stageLaw K w, a ∈ GoodSt) {N : ℝ≥0} (hN : 0 < N)
    {A₁ : Set Curve} (hA₁ : MeasurableSet A₁) {D : Set (Curve × Curve)} (hD : MeasurableSet D) :
    stageLaw K w {a | a ∈ hitB S N A₁ ∧ (cutM S a, rpathAt w (hitT S) a) ∈ D} =
      ∫⁻ a in hitB S N A₁, rker K w (hitT S) a (Prod.mk (cutM S a) ⁻¹' D) ∂stageLaw K w := by
  have hB := measurableSet_hitB hS N hA₁
  have hY' : ∀ A₂ : Set Curve, MeasurableSet A₂ → ∀ t : ℝ≥0, ∃ D', PastMeasurable w t D' ∧
      ∀ᵐ a ∂stageLaw K w, (a ∈ hitB S N A₁ ∧ cutM S a ∈ A₂ ∧ hitN S N a ≤ t ↔ a ∈ D') := by
    intro A₂ hA₂ t
    obtain ⟨D', hD', hae⟩ := past_hitB hS hgood N (hA₁.inter hA₂) t
    refine ⟨D', hD', ?_⟩
    filter_upwards [hae] with a h
    rw [← h]
    simp only [hitB, cutM, mem_setOf_eq, mem_inter_iff]
    tauto
  have hj := stage_strong_markov_joint hK hw (measurable_hitN hS N) (stop_hitN hS hgood N) hB
    (fun a ha => hitB_time hN ha) (measurable_cutM hS) hY' hD
  have e1 : {a | a ∈ hitB S N A₁ ∧ (cutM S a, rpathAt w (hitT S) a) ∈ D} =
      {a | a ∈ hitB S N A₁ ∧ (cutM S a, rpathAt w (hitN S N) a) ∈ D} := by
    ext a
    simp only [mem_setOf_eq]
    refine and_congr_right fun ha => ?_
    rw [rpathAt_congr w (T' := hitT S) (hitN_eq ha)]
  rw [e1, hj]
  refine setLIntegral_congr_fun_ae hB ?_
  filter_upwards [ae_reword hK hw (measurable_hitN hS N) hB (fun a ha => hitB_time hN ha)]
    with a h ha
  rw [h ha, rker_congr K w (T' := hitT S) (hitN_eq ha)]

theorem measurable_rker_sec {K : ℝ} (hK : 0 < K) (w : Word) {S : PrefixStop} (hS : S.Valid)
    {D : Set (Curve × Curve)} (hD : MeasurableSet D) :
    Measurable fun a => rker K w (hitT S) a (Prod.mk (cutM S a) ⁻¹' D) := by
  set κ : Kernel Stage Curve := ⟨rker K w (hitT S), measurable_rker hK w (measurable_hitT hS)⟩
  haveI : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun a => rker_univ_le K w _ a⟩⟩
  exact Kernel.measurable_kernel_prodMk_left (κ := κ)
    (t := (fun p : Stage × Curve => (cutM S p.1, p.2)) ⁻¹' D)
    (((measurable_cutM hS).comp measurable_fst).prodMk measurable_snd hD)

/-- **The restart at a prefix stop, conditionally on the cut** (the predicate is `RestartsAs`
unfolded). If the constant curve is not hit,
the restart laws are almost surely a function `Λ` of the cut, and `R` holds almost surely of the
cut, its chart and `Λ`, then under the chordal law on the live paths the tail given the cut
restarts as `R`. -/
theorem restart_live {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {S : PrefixStop}
    (hS : S.Valid) (hgood : ∀ᵐ a ∂stageLaw K w, a ∈ GoodSt) (hc0 : c0 ∉ S.hits)
    {Λ : Curve → Measure Curve}
    (hΛ : ∀ᵐ a ∂stageLaw K w, a.path ∈ S.live →
      chordal K (a.reword w (hitE S a).toNNReal) = Λ (S.cut a.path))
    {R : Curve → SphereMap → Measure Curve → Prop}
    (hR : ∀ᵐ a ∂stageLaw K w, a.path ∈ S.live →
      R (S.cut a.path) (segChart (S.cut a.path)) (Λ (S.cut a.path))) :
    IGBlueprint.Conditional ((chordal K w).restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        R c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν) := by
  haveI := isProbabilityMeasure_stageLaw' hK hw
  set μ := stageLaw K w with hμ
  set pM : Stage → Curve := fun a => Curve.ofRaw (PathMeasurable.raw a) with hpM
  have hpm : Measurable pM := PathMeasurable.measurable_path'
  have hpath : ∀ᵐ a ∂μ, a.path = pM a := by
    filter_upwards [hgood] with a ha
    exact PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)
  have hTE := measurable_hitT hS
  have hY := measurable_cutM hS
  have hrp : Measurable (rpathAt w (hitT S)) := measurable_rpathAt w hTE
  set π' : Stage → Curve × Curve := fun a => (cutM S a, rpathAt w (hitT S) a) with hπ_def
  have hπ : Measurable π' := hY.prodMk hrp
  have hlive := measurableSet_live hS
  set E₀ : Set Stage := pM ⁻¹' S.live with hE₀_def
  have hE₀ : MeasurableSet E₀ := hpm hlive
  have hpos : ∀ a ∈ GoodSt, a.path ∈ S.live → 0 < hitT S a :=
    fun a ha hp => ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha) (hitE_lt_top hS ha hp).ne
  -- the tail factors through the cut and the restarted path
  set ψ : Curve × Curve → Curve := fun x => x.2.map (segChart x.1) with hψ_def
  have hfac : ∀ᵐ a ∂μ.restrict E₀, tailM S a = ψ (π' a) := by
    rw [ae_restrict_iff' hE₀]
    filter_upwards [hgood, hpath] with a ha hpa haE
    have hp : a.path ∈ S.live := by rw [hpa]; exact haE
    have hT := hpos a ha hp
    rw [tailM_eq hS ha hp, (tail_hitE w hS ha hp (hitE_ne_zero hS hc0 ha)).1]
    have e2 : ψ (π' a) = (rpathAt w (hitT S) a).map (segChart (cutM S a)) := rfl
    rw [e2, rpathAt_congr w (T := hitT S) (T' := fun _ => hitT S a) rfl]
    have e3 : cutM S a = S.cut a.path := by rw [hpa]; rfl
    rw [e3, ← segment_hitE hS ha hp]
    exact (map_congr_half (segChart_spec ha hT)
      (rpath_trace w ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 hT)).symm
  haveI := N2_3.standardBorelSpace_stageCode
  have hdc := ae_decode_stage hK hw
  have hdcE : ∀ᵐ a ∂μ.restrict E₀, N2_3.decode (N2_3.code a) = a := ae_restrict_of_ae hdc
  haveI : Nonempty Curve := ⟨c0⟩
  obtain ⟨g, hg, hψg, hφg'⟩ := AeFactor.ae_factor (P := (μ.restrict E₀).map N2_3.code)
    (hπ.comp N2_3.measurable_decode) ((measurable_tailM hS).comp N2_3.measurable_decode)
    (ψ := ψ) (AeFactor.ae_map_code N2_3.measurable_code N2_3.measurable_decode hdcE hfac)
  rw [AeFactor.map_code N2_3.measurable_code N2_3.measurable_decode hdcE hπ] at hψg
  have hφg : ∀ᵐ a ∂μ, a ∈ E₀ → tailM S a = g (π' a) := by
    rw [← ae_restrict_iff' hE₀]
    have h1 := ae_of_ae_map N2_3.measurable_code.aemeasurable hφg'
    filter_upwards [h1, hdcE] with a h1 h2
    simp only [Function.comp_apply, h2] at h1
    exact h1
  -- the restart events
  set B : ℕ → Set Curve → Set Stage := fun n A₁ => hitB S ((n : ℝ≥0) + 1) A₁ with hB_def
  have hBm : ∀ n {A₁ : Set Curve}, MeasurableSet A₁ → MeasurableSet (B n A₁) :=
    fun n A₁ hA₁ => measurableSet_hitB hS _ hA₁
  have hNpos : ∀ n : ℕ, (0 : ℝ≥0) < (n : ℝ≥0) + 1 := fun n => by positivity
  have hBE : ∀ᵐ a ∂μ, ∀ n, a ∈ B n univ → a ∈ GoodSt ∧ a.path = pM a ∧ a ∈ E₀ := by
    filter_upwards [hgood, hpath] with a ha hpa n hn
    refine ⟨ha, hpa, ?_⟩
    have := ((live_iff_hitB hS hc0 ha univ).2 ⟨n, hn⟩).1
    show pM a ∈ S.live
    rw [← hpa]
    exact this
  have hBsub : ∀ n A₁, B n A₁ ⊆ B n univ := fun n A₁ a ha => ⟨ha.1, ha.2.1, ha.2.2.1, trivial⟩
  -- the restart kernel is the chordal law of the reworded word on live paths
  have hre : ∀ᵐ a ∂μ, ∀ n, a ∈ B n univ →
      chordal K (a.reword w (hitT S a)) = rker K w (hitT S) a := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_reword hK hw (measurable_hitN hS _) (hBm n MeasurableSet.univ)
      (fun a ha => hitB_time (hNpos n) ha)] with a h ha
    have e : hitN S _ a = hitT S a := hitN_eq ha
    rw [← e, h ha, rker_congr K w (T' := hitT S) e]
  -- the null sections
  set Nn := toMeasurable ((μ.restrict E₀).map π') {x | ¬ ψ x = g x} with hNn_def
  have hNnm : MeasurableSet Nn := measurableSet_toMeasurable _ _
  have hNn : ∀ x, ¬ ψ x = g x → x ∈ Nn := fun x hx => subset_toMeasurable _ _ hx
  have hNn0 : μ (π' ⁻¹' Nn ∩ E₀) = 0 := by
    have h := ae_iff.1 hψg
    rw [← measure_toMeasurable, Measure.map_apply hπ hNnm, Measure.restrict_apply (hπ hNnm)] at h
    exact h
  have hsec : ∀ᵐ a ∂μ, ∀ n, a ∈ B n univ →
      rker K w (hitT S) a (Prod.mk (cutM S a) ⁻¹' Nn) = 0 := by
    rw [ae_all_iff]
    intro n
    have hj := joint_hitB hK hw hS hgood (hNpos n) MeasurableSet.univ hNnm
    have hle : μ {a | a ∈ B n univ ∧ π' a ∈ Nn} ≤ μ (π' ⁻¹' Nn ∩ E₀) := by
      refine measure_mono_ae ?_
      filter_upwards [hBE] with a h
      rintro ⟨h1, h2⟩
      exact ⟨h2, (h n h1).2.2⟩
    rw [hNn0, nonpos_iff_eq_zero] at hle
    rw [hle, eq_comm, lintegral_eq_zero_iff (measurable_rker_sec hK w hS hNnm)] at hj
    rw [← ae_restrict_iff' (hBm n MeasurableSet.univ)]
    filter_upwards [hj] with a h
    exact h
  -- the conditional laws
  set Q : Stage → Measure Curve :=
    fun a => (rker K w (hitT S) a).map (fun r => g (cutM S a, r)) with hQ_def
  have hQA : ∀ a A, MeasurableSet A →
      Q a A = rker K w (hitT S) a (Prod.mk (cutM S a) ⁻¹' (g ⁻¹' A)) :=
    fun a A hA => Measure.map_apply (hg.comp measurable_prodMk_left) hA
  have hQ : ∀ A, MeasurableSet A → Measurable fun a => Q a A := by
    intro A hA
    have e : (fun a => Q a A) =
        fun a => rker K w (hitT S) a (Prod.mk (cutM S a) ⁻¹' (g ⁻¹' A)) :=
      funext fun a => hQA a A hA
    rw [e]
    exact measurable_rker_sec hK w hS (hg hA)
  set L : Curve → Measure Curve := fun y => (Λ y).map fun r => r.map (segChart y) with hL_def
  -- pointwise facts on live paths
  have hpt : ∀ᵐ a ∂μ, a.path ∈ S.live → Q a = L (S.cut a.path) ∧
      (∃ U f ν', IsComp (half \ (S.cut a.path).trace) U ∧
        ChordChart f U (S.cut a.path).finish pole ∧
        R (S.cut a.path) f ν' ∧ HasLawOn ν' (fun d => d.map f) (Q a)) := by
    filter_upwards [hgood, hpath, hΛ, hR, hre, hsec] with a ha hpa hΛa hRa hrea hseca hp
    obtain ⟨n, hn⟩ := (live_iff_hitB hS hc0 ha univ).1 ⟨hp, trivial⟩
    have hc : cutM S a = S.cut a.path := by rw [hpa]; rfl
    have hk : rker K w (hitT S) a = Λ (S.cut a.path) := by
      rw [← hrea n hn]
      exact hΛa hp
    have hgψ : ∀ᵐ r ∂Λ (S.cut a.path), g (S.cut a.path, r) = r.map (segChart (S.cut a.path)) := by
      rw [← hk, ← hc]
      have h0 := hseca n hn
      rw [measure_eq_zero_iff_ae_notMem] at h0
      filter_upwards [h0] with r hr
      by_contra hne
      exact hr (hNn _ (Ne.symm hne))
    have hmapQ : Q a = (Λ (S.cut a.path)).map (fun r => r.map (segChart (S.cut a.path))) := by
      show (rker K w (hitT S) a).map (fun r => g (cutM S a, r)) = _
      rw [hk, hc]
      exact Measure.map_congr hgψ
    refine ⟨hmapQ, ?_⟩
    have hT := hpos a ha hp
    obtain ⟨U, hU, hC⟩ := segChart_chord ha hT
    have hs : a.segment (hitT S a) = S.cut a.path := segment_hitE hS ha hp
    rw [hs] at hU hC
    refine ⟨U, segChart (S.cut a.path), Λ (S.cut a.path), hU, hC, hRa hp, ?_, hmapQ.symm⟩
    exact ⟨fun r => g (S.cut a.path, r), hg.comp measurable_prodMk_left,
      hgψ.mono fun r h => h.symm⟩
  -- the joint identity
  have hjoint : ∀ A₁ A, MeasurableSet A₁ → MeasurableSet A →
      μ {a | a.path ∈ S.live ∧ S.cut a.path ∈ A₁ ∧ tailM S a ∈ A} =
        ∫⁻ a in {a | a.path ∈ S.live ∧ S.cut a.path ∈ A₁}, Q a A ∂μ := by
    intro A₁ A hA₁ hA
    have hU1 : {a | a.path ∈ S.live ∧ S.cut a.path ∈ A₁} =ᵐ[μ] ⋃ n, B n A₁ := by
      filter_upwards [hgood] with a ha
      simp only [eq_iff_iff, mem_iUnion, mem_setOf_eq]
      exact live_iff_hitB hS hc0 ha A₁
    have hU2 : {a | a.path ∈ S.live ∧ S.cut a.path ∈ A₁ ∧ tailM S a ∈ A} =ᵐ[μ]
        ⋃ n, (B n A₁ ∩ {a | (cutM S a, rpathAt w (hitT S) a) ∈ g ⁻¹' A}) := by
      filter_upwards [hgood, hBE, hφg] with a ha hBa hφa
      simp only [eq_iff_iff, mem_iUnion, mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨hp, hc, ht⟩
        obtain ⟨n, hn⟩ := (live_iff_hitB hS hc0 ha A₁).1 ⟨hp, hc⟩
        refine ⟨n, hn, ?_⟩
        have e := hφa (hBa n (hBsub n A₁ hn)).2.2
        rw [e] at ht
        exact ht
      · rintro ⟨n, hn, ht⟩
        obtain ⟨hp, hc⟩ := (live_iff_hitB hS hc0 ha A₁).2 ⟨n, hn⟩
        refine ⟨hp, hc, ?_⟩
        have e := hφa (hBa n (hBsub n A₁ hn)).2.2
        rw [e]
        exact ht
    have hd : Directed (· ⊆ ·) fun n => B n A₁ := (hitB_mono S A₁).directed_le
    rw [measure_congr hU2, Measure.restrict_congr_set hU1, setLIntegral_iUnion_of_directed _ hd,
      Monotone.measure_iUnion (fun n m hnm => inter_subset_inter_left _ (hitB_mono S A₁ hnm))]
    refine iSup_congr fun n => ?_
    refine (joint_hitB hK hw hS hgood (hNpos n) hA₁ (hg hA)).trans ?_
    exact lintegral_congr fun a => (hQA a A hA).symm
  have hGG : ∀ᵐ a ∂μ, a.path ∈ S.live → tailM S a = S.tail a.path := by
    filter_upwards [hgood] with a ha hp
    exact tailM_eq hS ha hp
  exact conditional_chordal hK hw hlive hS.2.1 (measurable_tailM hS) hGG hQ (L := L)
    (by filter_upwards [hpt] with a h hp; exact (h hp).1) hjoint
    (by filter_upwards [hpt] with a h hp; exact (h hp).2)

/-! ### A hit of the constant curve -/

theorem trace_c0 : c0.trace = {pt 0} := by
  have hf : ContinuousOn (fun _ : ℝ => pt 0) I := continuousOn_const
  unfold c0 Curve.ofFun
  rw [N19_2.trace_ofRaw]
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact N1_2.ofFun_spec hf u
  · rintro rfl
    exact ⟨0, N1_2.ofFun_spec hf 0⟩

theorem c0_run {x : ℝ} (hx : x ∈ I) : c0.run x = pt 0 := by
  have h : c0.run x ∈ c0.trace := ⟨x, hx, rfl⟩
  rw [trace_c0] at h
  exact h

theorem part_c0 {τ : ℝ} (hτ : τ ∈ I) : c0.part 0 τ = c0 := by
  show Curve.ofFun (fun s => c0.run (0 + (τ - 0) * s)) = Curve.ofFun fun _ => pt 0
  refine N6_3.ofFun_congr fun u hu => c0_run ?_
  rw [zero_add, sub_zero]
  exact ⟨mul_nonneg hτ.1 hu.1, mul_le_one₀ hτ.2 hu.1 hu.2⟩

theorem pt_zero_not_mem_half : pt 0 ∉ half := by
  rintro ⟨z, hz, e⟩
  have hz0 : z = 0 := OnePoint.coe_injective e
  rw [hz0] at hz
  exact (lt_irrefl (0 : ℝ)) (show (0 : ℝ) < (0 : ℂ).im from hz)

theorem isComp_half_c0 : IsComp (half \ c0.trace) half := by
  rw [trace_c0, diff_singleton_eq_self pt_zero_not_mem_half]
  have hI : pt Complex.I ∈ half := ⟨Complex.I, show 0 < Complex.I.im by simp, rfl⟩
  exact ⟨_, hI, (N1_2.isRegion_half.2.isPreconnected.connectedComponentIn hI).symm⟩

theorem chordChart_id_c0 : ChordChart id half c0.finish pole := by
  refine ⟨⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, bijOn_id _, continuousOn_id, fun z _ _ => ?_⟩,
    continuousOn_id⟩, (c0_run unitInterval.one_mem).symm, rfl⟩
  have e : localCoord id = fun z => z := rfl
  rw [e]
  exact differentiableAt_id

/-- **The restart when the constant curve is hit**: the cut is the constant curve and the tail is
the whole path, read in the identity chart. -/
theorem restart_c0 {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {S : PrefixStop}
    (hS : S.Valid) (hgood : ∀ᵐ a ∂stageLaw K w, a ∈ GoodSt) (hc0 : c0 ∈ S.hits)
    {R : Curve → SphereMap → Measure Curve → Prop} (hR : R c0 id (chordal K w)) :
    IGBlueprint.Conditional ((chordal K w).restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        R c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν) := by
  haveI := isProbabilityMeasure_stageLaw' hK hw
  set μ := stageLaw K w with hμ
  set pM : Stage → Curve := fun a => Curve.ofRaw (PathMeasurable.raw a) with hpM
  have hpm : Measurable pM := PathMeasurable.measurable_path'
  have hpath : ∀ᵐ a ∂μ, a.path = pM a := by
    filter_upwards [hgood] with a ha
    exact PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)
  have hcut0 : S.cut c0 = c0 := by
    obtain ⟨τ, hτ, e⟩ := (hS.2.2 _ hc0).1
    rw [← e, part_c0 hτ]
  -- on good stages the cut is `c0`, the path is live and the tail is the path
  have hpt : ∀ a ∈ GoodSt, S.cut a.path = c0 ∧ a.path ∈ S.live ∧ S.tail a.path = a.path := by
    intro a ha
    have h0 : a.segment 0 ∈ S.hits := by rw [segment_zero ha.1]; exact hc0
    obtain ⟨h1, h2⟩ := cut_segment hS ha.1 ha.2.1 h0
    rw [segment_zero ha.1, hcut0] at h2
    refine ⟨h2, ⟨h1, fun he => ?_⟩, ?_⟩
    · have hf := path_finish' ha.1 ha.2.1
      rw [← he, h2] at hf
      have h1' : c0.run 1 = pt 0 := c0_run unitInterval.one_mem
      exact OnePoint.coe_ne_infty 0 (h1'.symm.trans hf)
    · have hcl : cl a 0 = 0 := by
        have hz : ((0 : ℝ≥0) : ℝ) / (1 + ((0 : ℝ≥0) : ℝ)) = 0 := by simp
        unfold cl
        rw [hz]
        exact phr_zero (clock_raw_pos (PathMeasurable.good_of_generated ha.1) ha.2.1 ha.1.1.1)
      have hseg := segment_eq_part ha.1 ha.2.1 0
      rw [segment_zero ha.1, hcl] at hseg
      unfold PrefixStop.tail
      rw [h2, hseg, after_part (Lc_path_pos ha.1 ha.2.1) unitInterval.zero_mem, part_zero_one']
  have hGG : ∀ᵐ a ∂μ, a.path ∈ S.live → pM a = S.tail a.path := by
    filter_upwards [hgood, hpath] with a ha hpa _
    rw [(hpt a ha).2.2, hpa]
  have hjoint : ∀ A₁ A, MeasurableSet A₁ → MeasurableSet A →
      μ {a | a.path ∈ S.live ∧ S.cut a.path ∈ A₁ ∧ pM a ∈ A} =
        ∫⁻ a in {a | a.path ∈ S.live ∧ S.cut a.path ∈ A₁}, chordal K w A ∂μ := by
    intro A₁ A hA₁ hA
    rw [setLIntegral_const]
    have hch : chordal K w A = μ (pM ⁻¹' A) := by
      show (μ.map Stage.path) A = _
      rw [Measure.map_congr hpath, Measure.map_apply hpm hA]
    by_cases h : c0 ∈ A₁
    · have e1 : {a | a.path ∈ S.live ∧ S.cut a.path ∈ A₁ ∧ pM a ∈ A} =ᵐ[μ] pM ⁻¹' A := by
        filter_upwards [hgood] with a ha
        simp only [eq_iff_iff, mem_setOf_eq, mem_preimage, (hpt a ha).1]
        exact ⟨fun h' => h'.2.2, fun h' => ⟨(hpt a ha).2.1, h, h'⟩⟩
      have e2 : {a | a.path ∈ S.live ∧ S.cut a.path ∈ A₁} =ᵐ[μ] (univ : Set Stage) := by
        filter_upwards [hgood] with a ha
        simp only [eq_iff_iff, mem_setOf_eq, (hpt a ha).1, mem_univ, iff_true]
        exact ⟨(hpt a ha).2.1, h⟩
      rw [measure_congr e1, measure_congr e2, measure_univ, mul_one, hch]
    · have e1 : {a | a.path ∈ S.live ∧ S.cut a.path ∈ A₁ ∧ pM a ∈ A} =ᵐ[μ] (∅ : Set Stage) := by
        filter_upwards [hgood] with a ha
        simp only [eq_iff_iff, mem_setOf_eq, (hpt a ha).1, mem_empty_iff_false, iff_false]
        exact fun h' => h h'.2.1
      have e2 : {a | a.path ∈ S.live ∧ S.cut a.path ∈ A₁} =ᵐ[μ] (∅ : Set Stage) := by
        filter_upwards [hgood] with a ha
        simp only [eq_iff_iff, mem_setOf_eq, (hpt a ha).1, mem_empty_iff_false, iff_false]
        exact fun h' => h h'.2
      rw [measure_congr e1, measure_congr e2, measure_empty, mul_zero]
  refine conditional_chordal hK hw (measurableSet_live hS) hS.2.1 hpm hGG
    (Q := fun _ => chordal K w) (fun A hA => measurable_const) (L := fun _ => chordal K w)
    (Eventually.of_forall fun _ _ => rfl) hjoint ?_
  filter_upwards [hgood] with a ha _
  rw [(hpt a ha).1]
  refine ⟨half, id, chordal K w, isComp_half_c0, chordChart_id_c0, hR, ?_⟩
  have e : (fun d : Curve => d.map id) = id := funext N1_1.map_id
  rw [e]
  exact ⟨aemeasurable_id, Measure.map_id⟩

/-- **The restart property of a chordal law at every prefix stop.** -/
theorem restart_chordal {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hgood : ∀ᵐ a ∂stageLaw K w, a ∈ GoodSt) {S : PrefixStop} (hS : S.Valid)
    {Λ : Curve → Measure Curve}
    (hΛ : ∀ᵐ a ∂stageLaw K w, a.path ∈ S.live →
      chordal K (a.reword w (hitE S a).toNNReal) = Λ (S.cut a.path))
    {R : Curve → SphereMap → Measure Curve → Prop}
    (hR : ∀ᵐ a ∂stageLaw K w, a.path ∈ S.live →
      R (S.cut a.path) (segChart (S.cut a.path)) (Λ (S.cut a.path)))
    (hR0 : R c0 id (chordal K w)) :
    IGBlueprint.Conditional ((chordal K w).restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        R c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν) := by
  by_cases hc0 : c0 ∈ S.hits
  · exact restart_c0 hK hw hS hgood hc0 hR0
  · exact restart_live hK hw hS hgood hc0 hΛ hR

theorem reword_bare (a : Stage) (t : ℝ≥0) : a.reword Word.bare t = Word.bare := by
  simp [Stage.reword, Word.bare]

/-- **The bare chordal law restarts as itself** at every prefix stop. -/
theorem restart_bare {K : ℝ} (hK : 0 < K) (hgood : ∀ᵐ a ∂stageLaw K Word.bare, a ∈ GoodSt)
    {S : PrefixStop} (hS : S.Valid) :
    IGBlueprint.Conditional ((chordal K Word.bare).restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        ν' = chordal K Word.bare ∧ HasLawOn ν' (fun d => d.map f) ν) :=
  restart_chordal (R := fun _ _ ν' => ν' = chordal K Word.bare) (Λ := fun _ => chordal K Word.bare)
    hK N1_3.ordered_bare hgood hS
    (Eventually.of_forall fun a _ => by rw [reword_bare]) (Eventually.of_forall fun _ _ => rfl) rfl

end IGBlueprint.Lib.StrongMarkov
