import IGBlueprint.Lib.N5_2F
import IGBlueprint.Lib.N5_2G
import IGBlueprint.Lib.N2_8Four

/-!
# Node 5.2: stage facts on flow lines, the first contact, and the close of clause 1

* (S) `ae_flow_stage`: every almost sure property of `stageLaw k w` holds for the stage read off the
  killed drive of a legal flow line, whose lifetime is `⊤` and whose trace is the flow line moved to
  the origin. The property is carried by a Borel null set of stages and transferred with the law of
  the killed drive (`N2_1.law_eq`); on the stage side, a frozen generated stage of infinite lifetime
  is its own `mkStage` of the killed drive (`mkStage_killed_top`). With 2.8 this makes a legal flow
  line simple (`ae_injective`).
* (E) `exists_firstContact`: for two continuous transient curves with agreement after every contact
  (IG I, Thm 1.5(ii), `ae_agree`) and the second one simple, one contact gives a first contact in
  Leo's sense (`IsFirstContact`), with agreement after it.
* (C) `clause1_of`: clause 1 of `n5_2` from the remaining interior statement (IG.tex 1988-2029:
  the first contact is not real).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint IGBlueprint.Lib.StageLaw

/-! ### Legal words are ready -/

/-- A legal word has no continuation threshold at time zero. -/
theorem ready_of_legal {w : Word} (hw : w.legal) : w.ready := by
  refine ⟨hw.1, ?_⟩
  rintro (h | h)
  · refine absurd h (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (hw.2 .left 0 le_rfl) ?_
    show (∑ i : Fin w.left.length, if |(w.left.get i).1| ≤ 0 then (w.left.get i).2 else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.xL i = 0
    · have ha : |(w.left.get i).1| ≤ 0 := by
        show |w.xL i| ≤ 0
        rw [hi, abs_zero]
      exact (if_pos ha).trans (if_pos hi).symm
    · have ha : ¬ |(w.left.get i).1| ≤ 0 := fun h' => hi (abs_nonpos_iff.1 h')
      exact (if_neg ha).trans (if_neg hi).symm
  · refine absurd h (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (hw.2 .right 0 le_rfl) ?_
    show (∑ i : Fin w.right.length, if |(w.right.get i).1| ≤ 0 then (w.right.get i).2 else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.xR i = 0
    · have ha : |(w.right.get i).1| ≤ 0 := by
        show |w.xR i| ≤ 0
        rw [hi, abs_zero]
      exact (if_pos ha).trans (if_pos hi).symm
    · have ha : ¬ |(w.right.get i).1| ≤ 0 := fun h' => hi (abs_nonpos_iff.1 h')
      exact (if_neg ha).trans (if_neg hi).symm

/-! ### (S) Stage facts on a legal flow line -/

/-- Killing a drive of infinite lifetime, with zero padding, changes nothing. -/
theorem killed_top {d : Drive} (w : Word)
    (hV : ∀ s i, (w.atSide s).length ≤ i → d.V s i = fun _ => 0) (hl : d.life = ⊤) :
    d.killed w = d := by
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < d.life := fun t => by
    rw [hl]
    exact ENNReal.coe_lt_top
  have hW : (d.killed w).W = d.W := funext fun t => by
    show (if (t : ℝ≥0∞) < d.life then d.W t else 0) = d.W t
    exact if_pos (hlt t)
  have hV' : (d.killed w).V = d.V := by
    funext s i t
    show (if i < (w.atSide s).length ∧ (t : ℝ≥0∞) < d.life then d.V s i t else 0) = d.V s i t
    by_cases hi : i < (w.atSide s).length
    · exact if_pos ⟨hi, hlt t⟩
    · rw [if_neg fun h => hi h.1, hV s i (not_lt.1 hi)]
  have hL : (d.killed w).life = d.life := rfl
  calc d.killed w = ⟨(d.killed w).W, (d.killed w).V, (d.killed w).life⟩ := rfl
    _ = ⟨d.W, d.V, d.life⟩ := by rw [hW, hV', hL]
    _ = d := rfl

/-- A frozen generated stage of infinite lifetime is read off its killed drive. -/
theorem mkStage_killed_top {a : Stage} (w : Word) (hf : a.toDrive.frozen w) (hg : a.generated)
    (hW0 : a.W 0 = 0) (hl : a.life = ⊤) : N61_1.mkStage (a.toDrive.killed w) = a := by
  have hη := N61_1.ctrace_killed w hg hf.1 hW0
  have hD := killed_top w hf.2.2.1 hl
  show ({ toDrive := a.toDrive.killed w, η := ctrace (a.toDrive.killed w) } : Stage) = a
  rw [hη, hD]

open scoped Classical in
theorem measurableSet_life_top : MeasurableSet {d : Drive | d.life = ⊤} := by
  have hD : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable _
  exact (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hD)))
    (measurableSet_singleton ⊤)

/-- **(S) Stage facts on a legal flow line.** Every almost sure property of the stage law of the
word holds for a stage of infinite lifetime whose trace is the flow line moved to the origin. -/
theorem ae_flow_stage {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps} {x θ : ℝ}
    (hleg : (b.word k x θ).legal) {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) {p : Stage → Prop}
    (hp : ∀ᵐ a ∂stageLaw k (b.word k x θ), p a) :
    ∀ᵐ ω ∂P, ∃ a : Stage, p a ∧ a.life = ⊤ ∧ a.η = fun t => η ω t - x := by
  have hlt := ae_life_top hk hleg hF
  obtain ⟨h', F, W, VL, VR, B, -, hC, hgen⟩ := hF
  have hEv : Evolves k (b.word k x θ) P F (flowDrive W VL VR ζ) B := evolves_flow hC.1
  have hS : IsStageLaw k (b.word k x θ) (stageLaw k (b.word k x θ)) :=
    Classical.epsilon_spec (exists_isStageLaw hk hleg.1)
  obtain ⟨e, Y, ⟨-, ⟨F', B', hEv'⟩, hae⟩, hYa, hYl⟩ := hS
  have hlaw := N2_1.law_eq hk hleg.1 hEv hEv'
  have mP := N2_1.aemeasurable_killed hk hEv
  have mE := N2_1.aemeasurable_killed hk hEv'
  have hEtop : ∀ᵐ ω ∂e.law, (((Stage.toDrive ∘ Y) ω).killed (b.word k x θ)).life = ⊤ := by
    have h1 := (ae_map_iff (p := fun d : Drive => d.life = ⊤) mP measurableSet_life_top).2 hlt
    rw [hlaw] at h1
    exact (ae_map_iff (p := fun d : Drive => d.life = ⊤) mE measurableSet_life_top).1 h1
  obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hpN : ∀ a, a ∉ N → p a := fun a ha => by_contra fun hn => ha (hNs hn)
  have hNc : ∀ᵐ a ∂stageLaw k (b.word k x θ), a ∉ N :=
    ae_iff.2 (measure_mono_null (fun a ha => not_not.1 ha) hN0)
  rw [← hYl] at hNc
  have hY : ∀ᵐ ω ∂e.law, Y ω ∉ N := ae_of_ae_map hYa hNc
  have hY2 : ∀ᵐ ω ∂e.law,
      N61_1.mkStage (((Stage.toDrive ∘ Y) ω).killed (b.word k x θ)) ∉ N := by
    filter_upwards [hY, hEtop, hae, hEv'.2.2.2.2.2] with ω h1 h2 h3 h4
    rwa [show N61_1.mkStage (((Stage.toDrive ∘ Y) ω).killed (b.word k x θ)) = Y ω from
      mkStage_killed_top _ h3.1 h3.2 h4.1 h2]
  have hmN : MeasurableSet {d : Drive | N61_1.mkStage d ∉ N} :=
    N61_1.measurable_mkStage hNm.compl
  have hP2 : ∀ᵐ ω ∂P, N61_1.mkStage ((flowDrive W VL VR ζ ω).killed (b.word k x θ)) ∉ N := by
    have h1 := (ae_map_iff (p := fun d : Drive => N61_1.mkStage d ∉ N) mE hmN).2 hY2
    rw [← hlaw] at h1
    exact (ae_map_iff (p := fun d : Drive => N61_1.mkStage d ∉ N) mP hmN).1 h1
  filter_upwards [hP2, hgen, hC.1.2.2.2.2, hlt] with ω h1 hg h3 hζ
  refine ⟨_, hpN _ h1, hζ, ?_⟩
  exact ctrace_flow (b.word k x θ) (d := flowDrive W VL VR ζ ω) (g := fun t => η ω t - x)
    hg h3.2.2.2.1 h3.1 hζ

/-- A flow line starts at its real root, off `H`. -/
theorem ae_start {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {b : Steps} {x θ : ℝ} {P : Measure Ω}
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, η ω 0 ∉ H := by
  obtain ⟨h', F, W, VL, VR, B, -, -, hgen⟩ := hF
  filter_upwards [hgen] with ω hg hx
  have e : η ω 0 = (x : ℂ) := sub_eq_zero.1 hg.1
  have h0 : (0 : ℝ) < (η ω 0).im := hx
  rw [e, Complex.ofReal_im] at h0
  exact lt_irrefl _ h0

/-- **A legal flow line is simple** (2.8 through (S)). -/
theorem ae_injective {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : flowing k) {b : Steps}
    {x θ : ℝ} (hleg : (b.word k x θ).legal) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, Function.Injective (η ω) := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hsim := N2_8Four.n2_8_of_transfer k (b.word k x θ) hko (ready_of_legal hleg)
    (N2_8Transfer.simpleTransfer hko (ready_of_legal hleg))
  filter_upwards [ae_flow_stage hk.1 hleg hF hsim] with ω hs
  obtain ⟨a, hsa, hla, hηa⟩ := hs
  intro t₁ t₂ h12
  have hm : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => by
    rw [hla]
    exact ENNReal.coe_lt_top
  refine hsa.1 (hm t₁) (hm t₂) ?_
  simp only [hηa, h12]

/-! ### (E) The first contact -/

theorem continuous_of_regular {η : ℝ≥0 → ℂ} (hr : Regular η ⊤) : Continuous η := by
  have e : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ⊤} = univ := Set.eq_univ_of_forall fun t =>
    (le_top : (t : ℝ≥0∞) ≤ ⊤)
  have h := hr.1
  rw [e] at h
  exact continuousOn_univ.1 h

/-- **(E) A first contact.** Two continuous transient curves, the second one simple, with agreement
after every contact: one contact gives a first contact, with agreement after it. -/
theorem exists_firstContact {η₁ η₂ : ℝ≥0 → ℂ} (h₁ : Regular η₁ ⊤) (h₂ : Regular η₂ ⊤)
    (hi : Function.Injective η₂)
    (hag : ∀ s t : ℝ≥0, η₁ s = η₂ t → InteractingSLE.AgreeAsCurvesAfter η₁ ⊤ s η₂ ⊤ t)
    {s t : ℝ≥0} (hst : η₁ s = η₂ t) :
    ∃ s₀ t₀ : ℝ≥0, InteractingSLE.IsFirstContact η₁ ⊤ η₂ ⊤ s₀ t₀ ∧
      InteractingSLE.AgreeAsCurvesAfter η₁ ⊤ s₀ η₂ ⊤ t₀ := by
  have c₁ := continuous_of_regular h₁
  have c₂ := continuous_of_regular h₂
  have n₂ : Tendsto (fun t => ‖η₂ t‖) atTop atTop := N2_8Transfer.tendsto_norm_of_pole (h₂.2 rfl)
  -- the first time of `η₁` on `η₂` is a contact time
  obtain ⟨u, hua, hu, huS⟩ := exists_seq_tendsto_sInf (S := {s : ℝ≥0 | ∃ t, η₁ s = η₂ t})
    ⟨s, t, hst⟩ (OrderBot.bddBelow _)
  set s₀ := sInf {s : ℝ≥0 | ∃ t, η₁ s = η₂ t} with hs₀def
  have huS' : ∀ n, ∃ t, η₁ (u n) = η₂ t := huS
  choose v hv using huS'
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := u 0)).exists_bound_of_continuousOn
    c₁.continuousOn
  obtain ⟨T, hT⟩ := eventually_atTop.1 (n₂.eventually_gt_atTop C)
  have hvT : ∀ n, v n ∈ Icc (0 : ℝ≥0) T := fun n => ⟨zero_le, by
    by_contra hc
    have h1 := hT (v n) (not_le.1 hc).le
    rw [← hv n] at h1
    have h2 := hC (u n) ⟨zero_le, hua (Nat.zero_le n)⟩
    linarith⟩
  obtain ⟨t₀, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hvT
  have e1 : Tendsto (fun n => η₁ (u (φ n))) atTop (𝓝 (η₁ s₀)) :=
    (c₁.tendsto _).comp (hu.comp hφ.tendsto_atTop)
  have e2 : Tendsto (fun n => η₂ (v (φ n))) atTop (𝓝 (η₂ t₀)) := (c₂.tendsto _).comp hlim
  have e3 : (fun n => η₁ (u (φ n))) = fun n => η₂ (v (φ n)) := funext fun n => hv (φ n)
  rw [e3] at e1
  have h0 : η₁ s₀ = η₂ t₀ := tendsto_nhds_unique e1 e2
  have hA₀ := hag s₀ t₀ h0
  refine ⟨s₀, t₀, ⟨le_top, le_top, h0, fun s' t' _ _ h' => ?_⟩, hA₀⟩
  have hs' : s₀ ≤ s' := csInf_le (OrderBot.bddBelow _) ⟨t', h'⟩
  refine ⟨hs', ?_⟩
  obtain ⟨a, c, -, -, -, -, hac, e, he⟩ := hA₀
  by_cases ha : a = ⊤
  · have hd : s₀ ≤ s' ∧ (s' : ℝ≥0∞) ≤ a := ⟨hs', by rw [ha]; exact le_top⟩
    have h1 : η₂ (e ⟨s', hd⟩ : ℝ≥0) = η₂ t' := (he ⟨s', hd⟩).trans h'
    rw [← hi h1]
    exact (e ⟨s', hd⟩).2.1
  · -- otherwise the tail of `η₂` would stay in the compact image of `η₁` on `[s₀, a]`
    exfalso
    have hc : c = ⊤ := hac.resolve_left ha
    obtain ⟨C', hC'⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := a.toNNReal)).exists_bound_of_continuousOn
      c₁.continuousOn
    obtain ⟨T', hT'⟩ := eventually_atTop.1 (n₂.eventually_gt_atTop C')
    have hy : t₀ ≤ max T' t₀ ∧ ((max T' t₀ : ℝ≥0) : ℝ≥0∞) ≤ c :=
      ⟨le_max_right _ _, by rw [hc]; exact le_top⟩
    have h1 := he (e.symm ⟨_, hy⟩)
    rw [e.apply_symm_apply] at h1
    have h2 : η₂ (max T' t₀) = η₁ (e.symm ⟨_, hy⟩ : ℝ≥0) := h1
    have hle : ((e.symm ⟨_, hy⟩ : {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ a}) : ℝ≥0) ≤ a.toNNReal :=
      ENNReal.coe_le_coe.1 (by rw [ENNReal.coe_toNNReal ha]; exact (e.symm ⟨_, hy⟩).2.2)
    have h3 := hC' _ ⟨zero_le, hle⟩
    have h4 := hT' (max T' t₀) (le_max_left _ _)
    rw [h2] at h4
    linarith

/-! ### (C) Clause 1 of 5.2 from the interior first contact -/

/-- **(C) Clause 1 of `n5_2`**, from the statement that the first contact of two legal flow lines at
one angle is interior (IG.tex 1988-2029). -/
theorem clause1_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k u v θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hu : (b.word k u θ).legal) (hv : (b.word k v θ).legal)
    {A B : Ω → Curve} (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B)
    (hI : ∀ (η₁ η₂ : Ω → ℝ≥0 → ℂ) (ζ₁ ζ₂ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes u θ P h η₁ ζ₁ →
      InteractingSLE.IsFlowLine k b.value b.changes v θ P h η₂ ζ₂ →
      ∀ᵐ ω ∂P, ∀ s₀ t₀ : ℝ≥0, InteractingSLE.IsFirstContact (η₁ ω) ⊤ (η₂ ω) ⊤ s₀ t₀ →
        η₁ ω s₀ ∈ H) :
    ∀ᵐ ω ∂P, NoMeeting (A ω) (B ω) ∨ FirstJoin (A ω) (B ω) := by
  obtain ⟨η₁, η₂, ζ₁, ζ₂, h₁, h₂, hae⟩ := ae_noMeeting_or_merge_top hk hb hh hu hv hA hB
  filter_upwards [hae, ae_injective hk hv h₂, ae_agree hk hb hh h₁ h₂, hI η₁ η₂ ζ₁ ζ₂ h₁ h₂,
    ae_start h₁, ae_start h₂] with ω hω hinj hag hint s1 s2
  obtain ⟨z1, z2, eA, eB, r1, r2, hm⟩ := hω
  rcases hm with hm | ⟨s, t, -, -, hst, -⟩
  · exact Or.inl hm
  · right
    rw [z1] at r1 hag
    rw [z2] at r2 hag
    rw [eA, eB, z1, z2]
    obtain ⟨s₀, t₀, hF, hA₀⟩ := exists_firstContact r1 r2 hinj
      (fun s t hst => hag s t le_top le_top hst) hst
    exact firstJoin_of r1 r2 s1 s2 hF (hint s₀ t₀ hF) hA₀


end IGBlueprint.Lib.N5_2
