import IGBlueprint.Lib.N15_3
import IGBlueprint.S02Path
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N6_3Fix

/-!
# Node 15.3: the upper bound, the steps without the restart chart

IG.tex 7215-7218: "At a separated rational cut between these visits the exposed `z` has
preceding cumulatives `0, s`. If `s > d`, Lemma farvertex excludes landing there at first
swallowing."

* `trace_iff`, `measurableSet_mem_trace`: visiting a point is a measurable event, jointly in the
  point.
* `first_visit_swallows`: B2 as a standalone pathwise fact, for any positive real point: the
  first visit is a swallowing.
* `novisit_right`: Lemma farvertex for the chord (node 2.5 with B2). A positive right mark with
  legal nearer cumulatives and cumulative above `crit K` is not visited by a chord ending at the
  target.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### Visiting a point is measurable -/

theorem trace_iff (c : Curve) (y : Sph) :
    y ∈ c.trace ↔ y ∈ closure (range fun q : ℚ => c.run q) := by
  constructor
  · rintro ⟨u, -, rfl⟩
    have h := (N17_2Window.continuous_run c).range_subset_closure_image_dense
      (Rat.denseRange_cast (𝕜 := ℝ))
    rw [← range_comp] at h
    exact h ⟨u, rfl⟩
  · intro h
    refine closure_minimal ?_ (N9_8.isClosed_trace c) h
    rintro _ ⟨q, rfl⟩
    exact N9_8.run_mem_trace c q

/-- **Visiting a moving point is measurable.** -/
theorem measurableSet_mem_trace {X : Type*} [MeasurableSpace X] {g : X → Sph}
    (hg : Measurable g) : MeasurableSet {p : X × Curve | g p.1 ∈ p.2.trace} := by
  have e : {p : X × Curve | g p.1 ∈ p.2.trace} =
      ⋂ n : ℕ, ⋃ q : ℚ, {p : X × Curve | dist (g p.1) (p.2.run q) < 1 / (n + 1)} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, trace_iff, Metric.mem_closure_iff,
      exists_range_iff]
    constructor
    · intro h n
      exact h _ (by positivity)
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq⟩ := h n
      exact ⟨q, hq.trans hn⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  exact measurableSet_lt ((hg.comp measurable_fst).dist
    ((N1_1.measurable_run _).comp measurable_snd)) measurable_const

theorem measurableSet_mem_trace' (y : Sph) : MeasurableSet {c : Curve | y ∈ c.trace} := by
  have h := measurableSet_mem_trace (X := Unit) (g := fun _ => y) measurable_const
  exact (show Measurable fun c : Curve => ((), c) from measurable_const.prodMk measurable_id) h

theorem measurableSet_finish_pole : MeasurableSet {c : Curve | c.finish = pole} :=
  N1_1.measurable_run 1 (measurableSet_singleton pole)

/-! ### B2: the first visit is a swallowing -/

/-- **B2, pathwise**: on a generated stage of infinite lifetime, the first visit of a positive
real point swallows it. -/
theorem first_visit_swallows {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hg : a.generated) (hl : a.life = ⊤) {z : ℝ} (hz : 0 < z) {t : ℝ≥0}
    (ht : a.η t = (z : ℂ)) :
    ∃ t0 : ℝ≥0, t0 ≤ t ∧ a.η t0 = (z : ℂ) ∧ (∀ s, s < t0 → a.η s ≠ (z : ℂ)) ∧
      a.toDrive.swallows z t0 := by
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hηc : Continuous a.η := N2_5.continuous_eta_of_generated hg
  have hlt : ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life := fun v => by rw [hl]; exact ENNReal.coe_lt_top
  have hS : IsClosed {s : ℝ≥0 | a.η s = (z : ℂ)} := isClosed_eq hηc continuous_const
  have hne : ({s : ℝ≥0 | a.η s = (z : ℂ)}).Nonempty := ⟨t, ht⟩
  set t0 := sInf {s : ℝ≥0 | a.η s = (z : ℂ)} with ht0def
  have ht0 : a.η t0 = (z : ℂ) := hS.csInf_mem hne (OrderBot.bddBelow _)
  have hmin : ∀ s, s < t0 → a.η s ≠ (z : ℂ) := fun s hs he =>
    not_le.2 hs (csInf_le (OrderBot.bddBelow _) he)
  have hγ0 : a.η 0 = 0 := by simpa using hγ.1
  have key : ∀ s : ℝ≥0, s < t0 → ∀ r : ℝ, z ≤ r → a.η s ≠ (r : ℂ) := by
    intro s hs r hr hsr
    rcases hr.lt_or_eq with hr | hr
    · exact InteractingSLE.Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hw0 hγ hsr
        (Or.inr ⟨hz, hr⟩) (fun s' hs' => hmin s' (lt_of_le_of_lt hs' hs)) t0 ht0
    · exact hmin s hs (by rw [hsr, hr])
  have hvis : ∀ y : ℝ, 0 < y → ∀ v : ℝ≥0, ¬ a.toDrive.exposed y v →
      ∃ s : ℝ≥0, s ≤ v ∧ ∃ r : ℝ, y ≤ r ∧ a.η s = (r : ℂ) := fun y hy v hv =>
    InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy hγ hW hw0 hy hv
  have ht0pos : t0 ≠ 0 := by
    intro h0
    rw [h0, hγ0] at ht0
    exact hz.ne' (by exact_mod_cast ht0.symm)
  refine ⟨t0, csInf_le (OrderBot.bddBelow _) ht, ht0, hmin, ht0pos, (hlt t0).le, ?_, ?_⟩
  · intro hex
    obtain ⟨u, hu, hexu⟩ := N2_7Life.exposed_extend a.toDrive hW (by rw [hw0]; exact hz) hex
    exact InteractingSLE.RLC.G8Det.not_alive_of_real_visit hηc hW hw0 hγ hu ht0 hexu
  · intro v hv
    by_contra hn
    obtain ⟨s, hs, r, hr, hsr⟩ := hvis z hz v hn
    exact key s (lt_of_le_of_lt hs hv) r hr hsr

/-! ### Lemma farvertex for the chord -/

/-- **A right mark beyond the critical cumulative is not visited** by a chord ending at the
target (node 2.5 and B2). -/
theorem novisit_right {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (j0 : Fin w.right.length) (hz : 0 < w.xR j0) (hprev : w.nearerLegal .right (w.xR j0))
    (hn : crit K < w.cum .right (w.xR j0)) :
    ∀ᵐ c ∂chordal K w, c.finish = pole → w.xR j0 ∉ c.realTrace := by
  set z := w.xR j0 with hzdef
  have hsite : z ∈ w.sites .right :=
    ⟨w.ρR j0, show ((w.right.get j0).1, (w.right.get j0).2) ∈ w.right from List.get_mem _ _⟩
  have hsep : z ∈ Side.right.ray := by
    show 0 < Side.right.sign * z
    simp only [Side.sign, one_mul]
    exact hz
  have h25 := n2_5 K w .right z hK hw hsite hsep hprev (by rwa [abs_of_pos hz])
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hlaw : e.law.map X = stageLaw K w := hlaw₀
  have hch := N6_3.chordal_eq_raw hK hw hR
  obtain ⟨hXm, ⟨F, B, hP, hE⟩, hae⟩ := hR
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [← hlaw] at h25
  have h25' := ae_of_ae_map hXa h25
  have hS : MeasurableSet {c : Curve | c.finish = pole → z ∉ c.realTrace} := by
    have e : {c : Curve | c.finish = pole → z ∉ c.realTrace} =
        {c : Curve | c.finish = pole}ᶜ ∪ {c : Curve | realPt z ∈ c.trace}ᶜ := by
      ext c
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, Curve.realTrace, mem_preimage]
      tauto
    rw [e]
    exact measurableSet_finish_pole.compl.union (measurableSet_mem_trace' _).compl
  rw [hch]
  refine (ae_map_iff hmeas.aemeasurable hS).2 ?_
  filter_upwards [h25', hE.2.2.2.2, hae] with ω h hp hfg hfin hvis
  have hgood := PathMeasurable.good_of_generated hfg.2
  have hl : (X ω).life = ⊤ := by
    rw [N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood] at hfin
    by_contra hne
    simp [Stage.fromTime, Stage.endPoint, hne, pt, pole] at hfin
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (X ω).η t = (z : ℂ) := by
    simp only [Curve.realTrace, mem_preimage, N15_3G1Cut.trace_ofRaw, mem_range] at hvis
    obtain ⟨u, hu⟩ := hvis
    rw [PathMeasurable.raw_apply, if_pos hgood] at hu
    unfold Stage.fromTime at hu
    split_ifs at hu with h1
    · exact ⟨_, OnePoint.coe_injective hu⟩
    · simp [Stage.endPoint, hl, pole, realPt, pt] at hu
  obtain ⟨t0, -, ht0, -, hsw⟩ := first_visit_swallows hfg.1.1 hp.1 hfg.2 hl hz ht
  exact h t0 hsw ht0

/-! ### Coalescence: right forces through a contact move together afterwards -/

/-- **Right forces coalesce** ("all right forces through `y` coalesce at the support end"):
after the force point `j` meets the driver, every nearer right force point equals it. -/
theorem coalesce_right {q : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ}
    {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q xL xR ρL ρR W vL vR b ⊤)
    {i j : Fin nR} (hij : i ≤ j) {σ : ℝ≥0} (hσ : vR j σ = W σ) {u : ℝ≥0} (hu : σ ≤ u) :
    vR i u = vR j u := by
  obtain ⟨-, -, -, -, -, -, -, -, hRle, hmon, -, hintR, -, -, hvReq, -, hcol, -⟩ := hp
  have hlt : ∀ v : ℝ≥0, (v : ℝ≥0∞) < ⊤ := fun v => ENNReal.coe_lt_top
  have hgi : ∀ (k : Fin nR) (v : ℝ≥0), IntervalIntegrable
      (fun s : ℝ => 2 / (vR k s.toNNReal - W s.toNNReal)) volume 0 v := by
    intro k v
    have h1 := (hintR v (hlt v) k).const_mul (-2)
    have hfun : (fun s : ℝ => 2 / (vR k s.toNNReal - W s.toNNReal)) =
        fun s => -2 * (W s.toNNReal - vR k s.toNNReal)⁻¹ := by
      funext s
      rw [div_eq_mul_inv, ← neg_sub, inv_neg]
      ring
    rw [hfun]
    exact h1
  have hnull : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < ⊤ ∧ W s.toNNReal = vR i s.toNNReal} :=
    measure_eq_zero_iff_ae_notMem.1 (hcol i)
  have hσeq : vR i σ = vR j σ :=
    le_antisymm ((hmon σ (hlt σ) hij).trans_eq rfl) (hσ ▸ hRle σ (hlt σ) i)
  have hdiff : ∀ k : Fin nR, vR k u - vR k σ =
      ∫ s in (σ : ℝ)..u, 2 / (vR k s.toNNReal - W s.toNNReal) := by
    intro k
    rw [hvReq u (hlt u) k, hvReq σ (hlt σ) k, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hgi k u) (hgi k σ)]
  have hint : ∫ s in (σ : ℝ)..u, 2 / (vR j s.toNNReal - W s.toNNReal) ≤
      ∫ s in (σ : ℝ)..u, 2 / (vR i s.toNNReal - W s.toNNReal) := by
    refine intervalIntegral.integral_mono_ae_restrict (NNReal.coe_le_coe.2 hu)
      ((hgi j σ).symm.trans (hgi j u)) ((hgi i σ).symm.trans (hgi i u)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull] with s hs hn
    have hs0 : 0 ≤ s := (NNReal.coe_nonneg σ).trans hs.1
    have hne : W s.toNNReal ≠ vR i s.toNNReal := fun h => hn ⟨hs0, hlt _, h⟩
    have hWi : W s.toNNReal < vR i s.toNNReal := lt_of_le_of_ne (hRle _ (hlt _) i) hne
    have hij' : vR i s.toNNReal ≤ vR j s.toNNReal := hmon _ (hlt _) hij
    exact div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hWi) (by linarith)
  have h1 := hdiff i
  have h2 := hdiff j
  have h3 : vR i u ≤ vR j u := hmon u (hlt u) hij
  linarith

/-! ### The restart at a fixed time, with a null kernel section -/

/-- The mark positions relative to the tip at `t`, killed at the lifetime. -/
def kSt (w : Word) (t : ℝ≥0) (a : Stage) : StageMarkov.St w.left.length w.right.length :=
  if (t : ℝ≥0∞) < a.life then StageMarkov.stSt w t a else 0

theorem measurable_kSt_past (w : Word) (t : ℝ≥0) : Measurable[N6_3.pastσ w t] (kSt w t) := by
  intro S hS
  set ψ : ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) →
      StageMarkov.St w.left.length w.right.length :=
    fun p => (fun i => p.2.1 i - p.1, fun j => p.2.2 j - p.1) with hψdef
  have hψ : Measurable ψ :=
    (measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd)).sub measurable_fst).prodMk
    (measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp
      (measurable_snd.comp measurable_snd)).sub measurable_fst)
  have hgen : ∀ A' : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)),
      MeasurableSet A' → MeasurableSet[N6_3.pastσ w t] {a : Stage | (t : ℝ≥0∞) < a.life ∧
        (a.W t, fun i => a.toDrive.left w i t, fun j => a.toDrive.right w j t) ∈ A'} := by
    intro A' hA'
    unfold N6_3.pastσ InteractingSLE.killedDrivingSigma
    exact MeasurableSpace.measurableSet_generateFrom ⟨t, le_rfl, A', hA', rfl⟩
  have e : kSt w t ⁻¹' S =
      {a : Stage | (t : ℝ≥0∞) < a.life ∧ (a.W t, fun i => a.toDrive.left w i t,
          fun j => a.toDrive.right w j t) ∈ ψ ⁻¹' S} ∪
        ({a : Stage | (t : ℝ≥0∞) < a.life ∧ (a.W t, fun i => a.toDrive.left w i t,
          fun j => a.toDrive.right w j t) ∈ (univ : Set (ℝ × (Fin w.left.length → ℝ) ×
            (Fin w.right.length → ℝ)))}ᶜ ∩ {_a : Stage | (0 : StageMarkov.St _ _) ∈ S}) := by
    ext a
    by_cases h : (t : ℝ≥0∞) < a.life
    · simp only [kSt, if_pos h, mem_preimage, mem_union, mem_setOf_eq, h, true_and, mem_univ,
        and_true, mem_compl_iff, not_true_eq_false, mem_inter_iff, false_and, or_false]
      rfl
    · simp [kSt, h]
  rw [e]
  refine MeasurableSet.union (hgen _ (hψ hS)) (MeasurableSet.inter (hgen _ MeasurableSet.univ).compl ?_)
  by_cases h0 : (0 : StageMarkov.St w.left.length w.right.length) ∈ S
  · simp only [h0, setOf_true]
    exact @MeasurableSet.univ Stage (N6_3.pastσ w t)
  · simp only [h0, setOf_false]
    exact @MeasurableSet.empty Stage (N6_3.pastσ w t)

theorem measurable_kSt (w : Word) (t : ℝ≥0) : Measurable (kSt w t) :=
  fun S hS => N6_3.past_le w t _ (measurable_kSt_past w t hS)

/-- **The restart rules out a section that the kernel gives zero**: for a measurable `E`, almost
surely before the lifetime, if the restart kernel gives zero to the section of `E` at the
current relative positions, the restarted path is not in it. -/
theorem restart_null {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {t : ℝ≥0} (ht : 0 < t)
    {E : Set (StageMarkov.St w.left.length w.right.length × Curve)} (hE : MeasurableSet E) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life →
      N6_3.rker hK w t a (Prod.mk (StageMarkov.stSt w t a) ⁻¹' E) = 0 →
        (StageMarkov.stSt w t a, StageMarkov.rpath w t a) ∉ E := by
  set κ : ProbabilityTheory.Kernel (StageMarkov.St w.left.length w.right.length) Curve :=
    ProbabilityTheory.Kernel.map (⟨StageMarkov.histLaw K w.ρL w.ρR,
      StageMarkov.measurable_histLaw hK⟩ : ProbabilityTheory.Kernel
        (StageMarkov.St w.left.length w.right.length)
        (InteractingSLE.LawUnique.HistorySpace w.left.length w.right.length))
      (N61_1.pathOf ∘ N2_1.Ψ w) with hκdef
  have hκ : ∀ a, N6_3.rker hK w t a = κ (StageMarkov.stSt w t a) := fun a => rfl
  haveI : ProbabilityTheory.IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun s => ?_⟩⟩
    rw [hκdef, ProbabilityTheory.Kernel.map_apply _ (N6_3.measurable_pathΨ w),
      Measure.map_apply (N6_3.measurable_pathΨ w) MeasurableSet.univ, preimage_univ]
    exact StageMarkov.histLaw_univ_le _
  have hh : Measurable fun s => κ s (Prod.mk s ⁻¹' E) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hE
  set Z := {s : StageMarkov.St w.left.length w.right.length | κ s (Prod.mk s ⁻¹' E) = 0}
    with hZdef
  have hZ : MeasurableSet Z := hh (measurableSet_singleton 0)
  have hE' : MeasurableSet (E ∩ Z ×ˢ (univ : Set Curve)) := hE.inter (hZ.prod MeasurableSet.univ)
  have hmk := N6_3.markov_joint hK hw ht (Φ := kSt w t)
    (fun S hS => measurable_kSt_past w t hS) (measurable_kSt w t) hE'
  have hT : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  have h0 : ∫⁻ a in {a : Stage | (t : ℝ≥0∞) < a.life},
      N6_3.rker hK w t a (Prod.mk (kSt w t a) ⁻¹' (E ∩ Z ×ˢ (univ : Set Curve)))
        ∂stageLaw K w = 0 := by
    refine (lintegral_congr_ae ((ae_restrict_iff' hT).2 (Eventually.of_forall
      fun a (ha : (t : ℝ≥0∞) < a.life) => ?_))).trans lintegral_zero
    show N6_3.rker hK w t a (Prod.mk (kSt w t a) ⁻¹' (E ∩ Z ×ˢ (univ : Set Curve))) = 0
    rw [kSt, if_pos ha, hκ]
    by_cases hz : StageMarkov.stSt w t a ∈ Z
    · exact measure_mono_null (fun c hc => hc.1) hz
    · have e : Prod.mk (StageMarkov.stSt w t a) ⁻¹' (E ∩ Z ×ˢ (univ : Set Curve)) = ∅ := by
        ext c
        simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true,
          mem_empty_iff_false, iff_false, not_and]
        exact fun _ => hz
      rw [e, measure_empty]
  rw [h0] at hmk
  rw [ae_iff]
  refine measure_mono_null (fun a ha => ?_) hmk
  simp only [mem_setOf_eq, not_imp, not_not] at ha
  obtain ⟨hl, hz, hmem⟩ := ha
  refine ⟨hl, ?_⟩
  rw [kSt, if_pos hl]
  refine ⟨hmem, ?_, mem_univ _⟩
  show κ _ _ = 0
  rw [← hκ a]
  exact hz

end IGBlueprint.Lib.N15_3
