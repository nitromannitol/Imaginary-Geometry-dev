import IGBlueprint.Lib.N15_5PlaneArms
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N5_3HolderUnique

/-!
# Node 15.5: the two-order adjacent rectangle interface, critical exchange symmetry, and auxiliary marginal

Encodes the two-order adjacent rectangle `AdjPairRect k a c b`, proves that at the critical
parameter `r = -k/2` reflection and exchange preserve `PlaneArms k (-k/2) μ` (given adjacent
reversal and `AdjPairRect`), and identifies the first marginal of the auxiliary pair
`tildeArmsLaw k r` for every `r ∈ Ioc (-2) (-k/2)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_5

open IGBlueprint IGBlueprint.Lib.N3_2

/-! ### The two-order adjacent rectangle interface -/

/-- Exact two-order rectangle for legal adjacent words `Word.adjacent a (c + b + 2)` and
`Word.adjacent (a + b + 2) c` separated by `b > -2`. When `c = 0` this coincides with
`N3_2.AdjacentRectangle k a b`. -/
def AdjPairRect (k a c b : ℝ) : Prop :=
  ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
    (∫⁻ x in A, holderDraw k (Word.adjacent (a + b + 2) c) .right b x B
      ∂adjLaw k a (c + b + 2)) =
    ∫⁻ y in B, holderDraw k (Word.adjacent a (c + b + 2)) .left b y A
      ∂adjLaw k (a + b + 2) c

/-! ### Auxiliary pair law `(L̃, R)` with `R ~ adjLaw k (-2 - r) r` and `L̃ | R ~ adjLaw k (-k - r) (k - 4)` -/

def tildeArmsLaw (k r : ℝ) : Measure Arms :=
  ((adjLaw k (-2 - r) r).prod (adjLaw k (-k - r) (k - 4))).map (fun p => (joinLeft p, p.1))

theorem tildeArmsLaw_props {K r : ℝ} (hK : narrow K) (hr : r ∈ Ioc (-2) (-dual K / 2)) :
    let k := dual K
    let μ := tildeArmsLaw k r
    IsProbabilityMeasure μ ∧ HasLawOn μ Prod.snd (adjLaw k (-2 - r) r) ∧
      Given μ Prod.snd Prod.fst
        (fun c => inChart (incident c (-1)).chart (adjLaw k (-k - r) (k - 4))) := by
  intro k μ
  have hk := ordinary_dual hK
  haveI : IsProbabilityMeasure (adjLaw k (-2 - r) r) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  haveI : IsProbabilityMeasure (adjLaw k (-k - r) (k - 4)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have hKeq : ∀ᵐ c ∂adjLaw k (-2 - r) r,
      inChart (incident c (-1)).chart (adjLaw k (-k - r) (k - 4)) =
      (adjLaw k (-k - r) (k - 4)).map (fun y => joinLeft (c, y)) := by
    filter_upwards [ae_freeLeft_adj hk (avoid_le_neg_two_sub hr.2) hr.1] with c hc
    unfold inChart
    refine Measure.map_congr ?_
    filter_upwards [ae_trace hk.1 (ordered_adj (-k - r) (k - 4))] with y hy
    exact (joinLeft_eq hc.spec hy).symm
  exact joint_given_of_transport measurable_joinLeft hKeq

theorem tildeArmsLaw_rect {K r : ℝ} (hK : narrow K) (hr : r ∈ Ioc (-2) (-dual K / 2))
    (hrect : AdjPairRect (dual K) (-dual K - r) r (dual K - 4))
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let k := dual K
    tildeArmsLaw k r (A ×ˢ B) =
      ∫⁻ x in A, holderDraw k (Word.adjacent (-2 - r) r) .right (k - 4) x B
        ∂adjLaw k (-k - r) (r + k - 2) := by
  intro k
  obtain ⟨hP, hsnd, hG⟩ := tildeArmsLaw_props hK hr
  haveI := hP
  have hk := ordinary_dual hK
  have hset : A ×ˢ B = {a : Arms | a.2 ∈ B ∧ a.1 ∈ A} := by
    ext ⟨a, b⟩; exact and_comm
  rw [hset, hG.2.2.2.2 B A hB hA]
  have hKm : AEMeasurable
      (fun c => inChart (incident c (-1)).chart (adjLaw k (-k - r) (k - 4)) A)
      ((tildeArmsLaw k r).map Prod.snd) :=
    (Measure.measurable_coe hA).comp_aemeasurable hG.2.2.1
  rw [← setLIntegral_map_ae hB hKm measurable_snd, hsnd.2]
  have hfl := ae_freeLeft_adj hk (avoid_le_neg_two_sub hr.2) hr.1
  have hcongr :
      ∫⁻ c in B, inChart (incident c (-1)).chart (adjLaw k (-k - r) (k - 4)) A
        ∂adjLaw k (-2 - r) r =
      ∫⁻ c in B, holderDraw k (Word.adjacent (-k - r) (r + k - 2)) .left (k - 4) c A
        ∂adjLaw k (-2 - r) r := by
    refine setLIntegral_congr_fun_ae hB ?_
    filter_upwards [hfl] with c hc _
    rw [free_left_holderDraw hk (neg_two_lt_neg_k_sub hK hr.2) (neg_two_lt_m hK) hc]
  rw [hcongr]
  have h1 : (-k - r) + (k - 4) + 2 = -2 - r := by ring
  have h2 : r + (k - 4) + 2 = r + k - 2 := by ring
  have hr' := hrect hA hB
  rw [h1, h2] at hr'
  exact hr'.symm

/-- For every `r ∈ Ioc (-2) (-k/2)`, the first marginal of `tildeArmsLaw k r` is
`adjLaw k (-k - r) (r + k - 2)`. -/
theorem tildeArmsLaw_fst {K r : ℝ} (hK : narrow K) (hr : r ∈ Ioc (-2) (-dual K / 2))
    (hrect : AdjPairRect (dual K) (-dual K - r) r (dual K - 4)) :
    (tildeArmsLaw (dual K) r).map Prod.fst =
      adjLaw (dual K) (-dual K - r) (r + dual K - 2) := by
  set k := dual K
  have hk := ordinary_dual hK
  haveI := (tildeArmsLaw_props hK hr).1
  haveI : IsProbabilityMeasure (adjLaw k (-k - r) (r + k - 2)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have hw : (Word.adjacent (-k - r) (r + k - 2)).legal :=
    legal_adjacent (neg_two_lt_neg_k_sub hK hr.2) (neg_two_lt_r_add_k_sub_two hK hr.1)
  have hv : (Word.adjacent (-2 - r) r).legal :=
    legal_adjacent (neg_two_lt_neg_two_sub hK hr.2) hr.1
  have hgood := N5_3.ae_ordinary_holder hk hw .right
  ext A hA
  rw [Measure.map_apply measurable_fst hA]
  have hprod : Prod.fst ⁻¹' A = A ×ˢ (univ : Set Curve) := by ext ⟨a, b⟩; simp
  rw [hprod, tildeArmsLaw_rect hK hr hrect hA MeasurableSet.univ]
  have h1 : ∫⁻ x in A, holderDraw k (Word.adjacent (-2 - r) r) .right (k - 4) x univ
      ∂adjLaw k (-k - r) (r + k - 2) =
      ∫⁻ _ in A, (1 : ℝ≥0∞) ∂adjLaw k (-k - r) (r + k - 2) := by
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hgood] with c hc _
    have hHL := N5_3.holderDraw_spec hk hv (neg_two_lt_m hK) hc.1 hc.2
    haveI := hHL.1
    exact measure_univ
  rw [h1, setLIntegral_const, one_mul]

/-! ### Critical exchange symmetry at `r = -k/2` -/

theorem planeArms_eq_tilde_at_crit {K : ℝ} (hK : narrow K)
    (hrev : (adjLaw (dual K) (dual K - 4) (-dual K / 2)).map Curve.rev =
      inChart exchange (adjLaw (dual K) (-dual K / 2) (dual K - 4)))
    {μ : Measure Arms} (hμ : PlaneArms (dual K) (-dual K / 2) μ) :
    μ = tildeArmsLaw (dual K) (-dual K / 2) := by
  set k := dual K
  have hr : -k / 2 ∈ Ioc (-2) (-k / 2) := ⟨by linarith [dual_lt_four hK], le_rfl⟩
  have hG1 := planeArms_given_reversed hK hr hrev hμ
  obtain ⟨hP2, hsnd2, hG2⟩ := tildeArmsLaw_props hK hr
  have := hμ.1
  have := hP2
  have hpar : -k - (-k / 2) = -k / 2 := by ring
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hset : A ×ˢ B = {a : Arms | a.2 ∈ B ∧ a.1 ∈ A} := by ext ⟨a, b⟩; exact and_comm
  rw [hset, hG1.2.2.2.2 B A hB hA, hG2.2.2.2.2 B A hB hA]
  have hK1 : AEMeasurable
      (fun c => inChart (incident c (-1)).chart (adjLaw k (-k / 2) (k - 4)) A)
      (μ.map Prod.snd) :=
    (Measure.measurable_coe hA).comp_aemeasurable hG1.2.2.1
  have hK2 : AEMeasurable
      (fun c => inChart (incident c (-1)).chart (adjLaw k (-k - -k / 2) (k - 4)) A)
      ((tildeArmsLaw k (-k / 2)).map Prod.snd) :=
    (Measure.measurable_coe hA).comp_aemeasurable hG2.2.2.1
  rw [← setLIntegral_map_ae hB hK1 measurable_snd,
    ← setLIntegral_map_ae hB hK2 measurable_snd, hμ.2.1.2, hsnd2.2, hpar]

/-- At `r = -k/2`, `exchangeArms` preserves `PlaneArms k (-k/2) μ`. -/
theorem planeArms_exchange_critical {K : ℝ} (hK : narrow K)
    (hrev : (adjLaw (dual K) (dual K - 4) (-dual K / 2)).map Curve.rev =
      inChart exchange (adjLaw (dual K) (-dual K / 2) (dual K - 4)))
    (hrect : AdjPairRect (dual K) (-dual K / 2) (-dual K / 2) (dual K - 4))
    {μ : Measure Arms} (hμ : PlaneArms (dual K) (-dual K / 2) μ) :
    μ.map exchangeArms = μ := by
  set k := dual K
  have hk := ordinary_dual hK
  have hr : -k / 2 ∈ Ioc (-2) (-k / 2) := ⟨by linarith [dual_lt_four hK], le_rfl⟩
  have hpar1 : -k - (-k / 2) = -k / 2 := by ring
  have hpar2 : -k / 2 + k - 2 = -2 - (-k / 2) := by ring
  have hrect' : AdjPairRect k (-k - (-k / 2)) (-k / 2) (k - 4) := by
    rwa [hpar1]
  have hμeq : μ = tildeArmsLaw k (-k / 2) := planeArms_eq_tilde_at_crit hK hrev hμ
  have := hμ.1
  have : IsProbabilityMeasure (μ.map exchangeArms) :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) measurable_exchangeArms.aemeasurable).2 inferInstance
  refine Measure.ext_prod fun {A B} hA hB => ?_
  -- Evaluate LHS: (μ.map exchangeArms) (A ×ˢ B) = μ ((mirror ⁻¹' B) ×ˢ (mirror ⁻¹' A))
  let A' : Set Curve := (fun c => c.map mirror) ⁻¹' A
  let B' : Set Curve := (fun c => c.map mirror) ⁻¹' B
  have hA' : MeasurableSet A' := measurable_map_mirror hA
  have hB' : MeasurableSet B' := measurable_map_mirror hB
  have hpre : exchangeArms ⁻¹' (A ×ˢ B) = B' ×ˢ A' := by
    ext ⟨a, b⟩
    simp [exchangeArms, A', B', and_comm]
  rw [Measure.map_apply measurable_exchangeArms (hA.prod hB), hpre, hμeq,
    tildeArmsLaw_rect hK hr hrect' hB' hA']
  -- Evaluate RHS: tildeArmsLaw k (-k/2) (A ×ˢ B)
  obtain ⟨hP2, hsnd2, hG2⟩ := tildeArmsLaw_props hK hr
  have hset : A ×ˢ B = {a : Arms | a.2 ∈ B ∧ a.1 ∈ A} := by ext ⟨a, b⟩; exact and_comm
  rw [hset, hG2.2.2.2.2 B A hB hA]
  have hK2 : AEMeasurable
      (fun c => inChart (incident c (-1)).chart (adjLaw k (-k - -k / 2) (k - 4)) A)
      ((tildeArmsLaw k (-k / 2)).map Prod.snd) :=
    (Measure.measurable_coe hA).comp_aemeasurable hG2.2.2.1
  rw [← setLIntegral_map_ae hB hK2 measurable_snd, hsnd2.2, hpar1, hpar2]
  -- Change of variables `x ↦ x.map mirror` on the outer integral
  have hmir : adjLaw k (-2 - (-k / 2)) (-k / 2) =
      (adjLaw k (-k / 2) (-2 - (-k / 2))).map (fun c => c.map mirror) := by
    exact (adj_mirror k (-2 - (-k / 2)) (-k / 2) hk.1).symm
  have hK1 : AEMeasurable
      (fun c => inChart (incident c (-1)).chart (adjLaw k (-k / 2) (k - 4)) A)
      (adjLaw k (-2 - (-k / 2)) (-k / 2)) := by
    rw [← hsnd2.2]
    simpa only [hpar1] using hK2
  rw [hmir, setLIntegral_map_ae hB (hmir ▸ hK1) measurable_map_mirror]
  -- Compare integrands a.e. under `adjLaw k (-k/2) (-2 - (-k/2))`
  have hav : avoid k ≤ -2 - (-k / 2) := avoid_le_neg_two_sub le_rfl
  have hfree := ae_free_adj hk hr.1 hav
  refine setLIntegral_congr_fun_ae hB' ?_
  filter_upwards [hfree] with L hL _
  rw [free_right_holderDraw hk hr.1 (neg_two_lt_m hK) hL]
  -- Now compare `inChart (incident L 1).chart (adjLaw k (k - 4) (-k/2)) A'`
  -- with `inChart (incident (L.map mirror) (-1)).chart (adjLaw k (-k/2) (k - 4)) A`.
  have htr1 := ae_trace hk.1 (ordered_adj (k - 4) (-k / 2))
  have hp1c := hL.spec.1.2.2.2.2.1.1.1.2
  have hp2c := (Free.mirror_freeLeft hL).spec.1.2.2.2.2.1.1.1.2
  have hm_chart1 : AEMeasurable (fun y : Curve => y.map (incident L 1).chart)
      (adjLaw k (k - 4) (-k / 2)) :=
    N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp1c htr1
  have hconj := mirror_conjugate_chart_right hL
  -- Rewrite LHS as `inChart (mirror ∘ (incident L 1).chart) (adjLaw k (k - 4) (-k/2)) A`
  have hLHS : inChart (incident L 1).chart (adjLaw k (k - 4) (-k / 2)) A' =
      inChart (mirror ∘ (incident L 1).chart) (adjLaw k (k - 4) (-k / 2)) A := by
    unfold inChart A'
    rw [← Measure.map_apply measurable_map_mirror hA,
      AEMeasurable.map_map_of_aemeasurable measurable_map_mirror.aemeasurable hm_chart1]
    congr 1
    refine Measure.map_congr ?_
    filter_upwards [htr1] with y hy
    exact N17_2Chart.map_map isClosed_closure.isCompact isCompact_univ hy hp1c
      (mapsTo_univ _ _) continuous_mirror.continuousOn
  rw [hLHS]
  -- Rewrite RHS using `adj_mirror` and `mirror_conjugate_chart_right`
  have hmir2 : adjLaw k (-k / 2) (k - 4) = inChart mirror (adjLaw k (k - 4) (-k / 2)) :=
    (adj_mirror k (-k / 2) (k - 4) hk.1).symm
  rw [hmir2]
  dsimp only [adjLaw] at htr1 ⊢
  rw [N17_2Comp.inChart_inChart htr1 hp2c continuous_mirror.continuousOn mapsTo_mirror]
  congr 1
  unfold inChart
  refine Measure.map_congr ?_
  filter_upwards [htr1] with y hy
  refine N17_2Chart.map_congr hy fun z hz => ?_
  have he := hconj (mapsTo_mirror hz)
  simpa only [Function.comp_apply, N1_1.mirror_mirror] using he.symm

end IGBlueprint.Lib.N15_5
