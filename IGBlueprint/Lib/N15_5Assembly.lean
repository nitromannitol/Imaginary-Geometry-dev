import IGBlueprint.Lib.N15_5HitTransfer
import IGBlueprint.Lib.N3_2ActualField
import IGBlueprint.Lib.N3_2ActualBoth
import IGBlueprint.Lib.N5_3PairOrder
import IGBlueprint.Lib.GivenOutput

/-!
# Node 15.5: full assembly of reflection and exchange in the half-plane

Combines `N15_5PlaneArms` (unconditional strict existence, uniqueness, incident base, and
involution of `exchangeArms`), `N15_5CriticalExchange` (critical invariance at `r = -k/2`), and
`N15_5HitTransfer` (positive right-shore hitting probability for `r < -k/2`) to prove the exact
statement of `IGBlueprint.n15_5` from:
1. the exact frozen universal statement of `IGBlueprint.n3_2` (`AdjacentReversal`), and
2. the exact frozen universal statement of `IGBlueprint.n5_3` (two-angle conditional reads),
via the strict standard-only reduction `adjPairRect_of_n5_3` and `n15_5_of_n3_2_and_n5_3`.

Note: `r' = r` follows immediately from the `r = -k/2` exclusion applied to BOTH `μ` and
`μ.map exchangeArms`, using the involution `(μ.map exchangeArms).map exchangeArms = μ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_5

open IGBlueprint IGBlueprint.Lib.N3_2 InteractingSLE

/-! ### Exact strict derivation of `AdjPairRect` from the frozen statement of `n5_3` -/

/-- General two-parameter adjacent pair words realized from a single piecewise-constant boundary
datum `wordSteps k (Word.adjacent a (c + b + 2))` at angles `0` and `-(b + 2) * lam k / chi k`. -/
theorem general_adjacent_pair_words {k a c b : ℝ} (hk : flowing k) (hb : -2 < b) :
    let wL := Word.adjacent a (c + b + 2)
    let wR := Word.adjacent (a + b + 2) c
    let D := N5_2.wordSteps k wL
    let d := (b + 2) * lam k
    let θ := -d / chi k
    D.word k 0 0 = wL ∧ D.word k 0 θ = wR ∧ θ * chi k = -d := by
  intro wL wR D d θ
  have hLam := N5_3.lam_pos hk.1
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hθd : θ * chi k = -d := div_mul_cancel₀ _ hχ.ne'
  have hD : D = ⟨Sec7.prop74Data (lam k * (1 + a)) (lam k * (1 + (c + b + 2))), {0}⟩ := by
    have hm : D.changes = {0} := by
      apply Finset.coe_injective
      rw [Finset.coe_singleton]
      exact (N5_2.wordSteps_marks k wL).trans (N6_3Nest.adj_marks a (c + b + 2))
    have hv : D.value = Sec7.prop74Data (lam k * (1 + a)) (lam k * (1 + (c + b + 2))) := by
      funext x
      change wL.heights k x = _
      rw [N6_3Nest.adj_heights]
      unfold Sec7.prop74Data
      split_ifs <;> simp [lam, sleLambda] <;> ring
    change (⟨D.value, D.changes⟩ : Steps) = _
    rw [hv, hm]
  refine ⟨?_, ?_, hθd⟩
  · rw [hD, two_height_word]
    congr 1 <;> field_simp [hLam.ne'] <;> ring
  · rw [hD, two_height_word, hθd]
    congr 1 <;> dsimp [d] <;> field_simp [hLam.ne'] <;> ring

theorem general_adjacent_diffBy (k a c b : ℝ) :
    DiffBy k ((b + 2) * lam k) (Word.adjacent a (c + b + 2)) (Word.adjacent (a + b + 2) c) := by
  intro x _
  rw [N6_3Nest.adj_heights, N6_3Nest.adj_heights]
  split_ifs <;> simp [lam, sleLambda] <;> ring

/-- The subcritical (`flowing k`) specialization of the two-angle conditional-read proposition
(no `k = 4` branch or `WangWuLevel` input). -/
def SubcriticalTwoAngleReads : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k d : ℝ) (hk : flowing k) (hd : 0 < d) (wL wR : Word)
    (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR)
    (h : Ω → HField) (L R : Ω → Curve) (hl : PathOf k wL P h L)
    (hr : PathOf k wR P (fun ω => shift (h ω) (-d)) R),
    Conditional P L (fun ω => (R ω, shift (h ω) (-d))) (ReadsSecond k .right wR (d / lam k - 2)) ∧
    Conditional P R (fun ω => (L ω, h ω)) (ReadsSecond k .left wL (d / lam k - 2))

/-- Exact strict reduction of `AdjPairRect k a c b` to `SubcriticalTwoAngleReads`. -/
theorem adjPairRect_of_subcritical_reads {k a c b : ℝ} (hk : flowing k) (ha : -2 < a)
    (hc : -2 < c) (hb : -2 < b) (h53 : SubcriticalTwoAngleReads) :
    AdjPairRect k a c b := by
  let wL := Word.adjacent a (c + b + 2)
  let wR := Word.adjacent (a + b + 2) c
  let D := N5_2.wordSteps k wL
  let d := (b + 2) * lam k
  let θ := -d / chi k
  let P := wL.field k
  haveI hP : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (wL.field k)
    haveI := N4_1.isProbabilityMeasure_paired hk.1 (ordered_adj a (c + b + 2))
    rw [← N4_1.paired_snd' hk.1 (ordered_adj a (c + b + 2))]
    infer_instance
  have hwL : wL.legal := legal_adjacent ha (by linarith)
  have hwR : wR.legal := legal_adjacent (by linarith) hc
  obtain ⟨hwordL, hwordR, hθd⟩ := general_adjacent_pair_words (a := a) (c := c) hk hb
  have hD : D.valid := N5_2.wordSteps_valid k wL
  have hG : IsGFFWithBoundaryData P id D.value D.changes :=
    N5_2.gff_wordSteps hk.1 hwL.1 measurable_id Measure.map_id
  obtain ⟨ηL, ζL, hFL⟩ := N7_1L.exists_isFlowLine_pos hk.1 hD (x := 0) (θ := 0) hG
  obtain ⟨ηR, ζR, hFR⟩ := N7_1L.exists_isFlowLine_pos hk.1 hD (x := 0) (θ := θ) hG
  let L := fun H => completedTrace (ηL H) (ζL H)
  let R := fun H => completedTrace (ηR H) (ζR H)
  have mkPath : ∀ {η : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞} {α : ℝ},
      IsFlowLine k D.value D.changes 0 α P id η ζ →
      (D.word k 0 α).legal →
      PathOf k (D.word k 0 α) P (fun H => shift H (α * chi k))
        (fun H => completedTrace (η H) (ζ H)) := fun {η ζ α} hf hleg => by
    have hm := N7_1L.aemeasurable_ct hk.1 hleg hf
    simp only [N7_1L.map_translate_zero] at hm
    have hB : BoundaryLine k D 0 α P id (fun H => completedTrace (η H) (ζ H)) :=
      ⟨hm, η, ζ, hf, Eventually.of_forall fun _ => rfl⟩
    obtain ⟨H', hH', hp⟩ := N5_2.pathOf_boundary' hk.1 hleg hB
    have he : H' = fun H => shift H (α * chi k) :=
      funext fun H => translate_zero_height (hH' H)
    rw [he] at hp
    unfold PathOf at hp ⊢
    simpa only [N7_1L.map_translate_zero] using hp
  have hPL0 := mkPath hFL (hwordL ▸ hwL)
  have hPR0 := mkPath hFR (hwordR ▸ hwR)
  have hPL : PathOf k wL P id L := by
    rw [hwordL, zero_mul] at hPL0
    simp only [N25_2Pin.shift_zero] at hPL0
    exact hPL0
  have hPR : PathOf k wR P (fun H => shift H (-d)) R := by
    rwa [hwordR, hθd] at hPR0
  have hLawL : HasLawOn P L (chordal k wL) := chordal_of_actual_path hk.1 hwL.1 hPL
  have hLawR : HasLawOn P R (chordal k wR) := chordal_of_actual_path hk.1 hwR.1 hPR
  have hLam := N5_3.lam_pos hk.1
  have hd : 0 < d := mul_pos (by linarith) hLam
  have hb_eq : d / lam k - 2 = b := by dsimp [d]; field_simp [hLam.ne']; ring
  obtain ⟨⟨K1, hK1, hR1⟩, ⟨K2, hK2, hR2⟩⟩ :=
    h53 P hP k d hk hd wL wR hwL hwR (general_adjacent_diffBy k a c b) id L R hPL hPR
  have hC : Conditional P L R (HolderLaw k wR .right b) :=
    ⟨fun x => (K1 x).map Prod.fst, N29_2.given_comp_output hK1 measurable_fst,
      hR1.mono fun _ h => hb_eq ▸ h.1⟩
  have hD' : Conditional P R L (HolderLaw k wL .left b) :=
    ⟨fun y => (K2 y).map Prod.fst, N29_2.given_comp_output hK2 measurable_fst,
      hR2.mono fun _ h => hb_eq ▸ h.1⟩
  intro A B hA hB
  exact N5_3.rectangle_of_holder_conditionals ⟨hk.1, hk.2.le⟩ hwL hwR hb hLawL hLawR hC hD' hA hB

/-! ### Full assembly of `n15_5` -/

/-- If `PlaneArms k r μ` and `PlaneArms k r' (μ.map exchangeArms)` with `r, r' ∈ Ioc (-2) (-k/2)`,
then `r = -k/2`. -/
theorem eq_crit_of_planeArms_exchange {K r r' : ℝ} (hK : narrow K)
    (hr : r ∈ Ioc (-2) (-dual K / 2)) (hr' : r' ∈ Ioc (-2) (-dual K / 2))
    (hrev : (adjLaw (dual K) (dual K - 4) r).map Curve.rev =
      inChart exchange (adjLaw (dual K) r (dual K - 4)))
    (hrect : AdjPairRect (dual K) (-dual K - r) r (dual K - 4))
    {μ : Measure Arms} (hμ : PlaneArms (dual K) r μ)
    (hμ' : PlaneArms (dual K) r' (μ.map exchangeArms)) :
    r = -dual K / 2 := by
  rcases hr.2.lt_or_eq with hlt | heq
  · exfalso
    have hpos := positive_hit_right_of_lt hK hr.1 hlt hrev hrect hμ
    have hdis := ae_disjoint_right_of_planeArms_exchange hK hr' hμ'
    have hzero : μ {a : Arms | (a.1.realTrace ∩ Side.right.ray).Nonempty} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hdis)
      intro a ⟨x, hx, hxr⟩ hda
      exact Set.disjoint_left.1 hda hx hxr
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  · exact heq

/-- Complete strict reduction of node `15.5` (`IGBlueprint.n15_5`) to adjacent-weight reversal
and the two-order adjacent rectangle `AdjPairRect`. -/
theorem n15_5_of_rev_and_rect (K : ℝ) (hK : narrow K) (r : ℝ)
    (hr : r ∈ Ioc (-2) (-dual K / 2))
    (hrev : ∀ s ∈ Ioc (-2) (-dual K / 2),
      (adjLaw (dual K) (dual K - 4) s).map Curve.rev =
        inChart exchange (adjLaw (dual K) s (dual K - 4)))
    (hrect : ∀ s ∈ Ioc (-2) (-dual K / 2),
      AdjPairRect (dual K) (-dual K - s) s (dual K - 4)) :
    let k := dual K
    (∃! μ, PlaneArms k r μ) ∧
    ∀ μ, PlaneArms k r μ →
      (∀ᵐ a ∂μ, let D₀ := incident a.2 (-1)
        D₀.ofChord a.2 ∧ D₀.base = Side.left.physicalRay) ∧
      (r = -k / 2 → μ.map exchangeArms = μ) ∧
      ∀ r' ∈ Ioc (-2) (-k / 2), PlaneArms k r' (μ.map exchangeArms) ↔ r = -k / 2 ∧ r' = r := by
  intro k
  refine ⟨n15_5_exists_unique hK hr, fun μ hμ => ⟨n15_5_incident_base hK hr hμ, ?_, ?_⟩⟩
  · intro hrcrit
    subst hrcrit
    have hrect_crit : AdjPairRect (dual K) (-dual K / 2) (-dual K / 2) (dual K - 4) := by
      intro A B hA hB
      have h0 := hrect (-dual K / 2) hr hA hB
      have h1 : -dual K - -dual K / 2 = -dual K / 2 := by ring
      rwa [h1] at h0
    exact planeArms_exchange_critical hK (hrev (-dual K / 2) hr) hrect_crit hμ
  · intro r' hr'
    constructor
    · intro hμ'
      have hr_eq : r = -k / 2 :=
        eq_crit_of_planeArms_exchange hK hr hr' (hrev r hr) (hrect r hr) hμ hμ'
      have hμ'' : PlaneArms k r ((μ.map exchangeArms).map exchangeArms) := by
        rw [map_exchangeArms_invol]; exact hμ
      have hr'_eq : r' = -k / 2 :=
        eq_crit_of_planeArms_exchange hK hr' hr (hrev r' hr') (hrect r' hr') hμ' hμ''
      exact ⟨hr_eq, hr'_eq.trans hr_eq.symm⟩
    · rintro ⟨hrcrit, rfl⟩
      subst hrcrit
      have hrect_crit : AdjPairRect (dual K) (-dual K / 2) (-dual K / 2) (dual K - 4) := by
        intro A B hA hB
        have h0 := hrect (-dual K / 2) hr hA hB
        have h1 : -dual K - -dual K / 2 = -dual K / 2 := by ring
        rwa [h1] at h0
      rw [planeArms_exchange_critical hK (hrev (-dual K / 2) hr) hrect_crit hμ]
      exact hμ

/-- Complete standard-only reduction of node `15.5` (`IGBlueprint.n15_5`) to the exact frozen
universal statement of `n3_2` and the subcritical (`flowing k`) two-angle read proposition. -/
theorem n15_5_of_n3_2_and_subcritical (K : ℝ) (hK : narrow K) (r : ℝ)
    (hr : r ∈ Ioc (-2) (-dual K / 2))
    (h32 : ∀ (k a b : ℝ), flowing k → -2 < a → -2 < b →
      (adjLaw k a b).map Curve.rev = inChart exchange (adjLaw k b a))
    (h53 : SubcriticalTwoAngleReads) :
    let k := dual K
    (∃! μ, PlaneArms k r μ) ∧
    ∀ μ, PlaneArms k r μ →
      (∀ᵐ a ∂μ, let D₀ := incident a.2 (-1)
        D₀.ofChord a.2 ∧ D₀.base = Side.left.physicalRay) ∧
      (r = -k / 2 → μ.map exchangeArms = μ) ∧
      ∀ r' ∈ Ioc (-2) (-k / 2), PlaneArms k r' (μ.map exchangeArms) ↔ r = -k / 2 ∧ r' = r :=
  n15_5_of_rev_and_rect K hK r hr
    (fun s hs => h32 (dual K) (dual K - 4) s (flowing_dual hK) (neg_two_lt_m hK) hs.1)
    (fun s hs => adjPairRect_of_subcritical_reads (flowing_dual hK) (neg_two_lt_neg_k_sub hK hs.2)
      hs.1 (neg_two_lt_m hK) h53)

end IGBlueprint.Lib.N15_5
