import IGBlueprint.Lib.N9_4Neutral
import IGBlueprint.Lib.N9_4Conjugate
import IGBlueprint.Lib.N3_2Join
import IGBlueprint.Lib.N3_2Product
import IGBlueprint.Lib.N3_2Cancel
import IGBlueprint.Lib.N3_2Decode
import IGBlueprint.Lib.N14_1Right

/-!
# Node 9.4: cancellation of the neutral ray

With the zero wall on one side the law of the middle curve is the product law of the retained
shield and a fresh critical chord.  Doing this for the profile and for its reversal and then
cancelling the common critical factor in the semigroup of disk maps identifies the two shield
laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4 IGBlueprint.Lib.N9_4Mirror Side
open IGBlueprint.Lib.N3_2 (Free)

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The fresh critical chord which is drawn between the two shields. -/
def critChord (k : ℝ) : Measure Curve := adjLaw k (avoid k) (avoid k)

theorem isProbabilityMeasure_critChord {k : ℝ} (hk : ordinary k) :
    IsProbabilityMeasure (critChord k) :=
  StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj _ _)

theorem free_critChord {k : ℝ} (hk : ordinary k) : ∀ᵐ c ∂critChord k, Free c := by
  have ha : -2 < avoid k := conj_avoid_gt hk
  have hleg : (Word.adjacent (avoid k) (avoid k)).legal := by
    refine ⟨N3_2.ordered_adj _ _, fun s r hr => ?_⟩
    rw [N3_2.cum_adjacent_side _ _ _ hr]
    cases s
    · exact ha
    · exact ha
  have hJ : OpenReading (Word.adjacent (avoid k) (avoid k)) .right (Ioi 0) (avoid k) :=
    ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => by simpa [Side.ray, Side.sign] using hx,
      fun _ _ => N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)⟩
  have h := N5_1Full.n5_1_full _ _ _ _ _ hk (N5_2.ready_of_legal hleg) hJ le_rfl
  filter_upwards [N3_2.good_adjacent hk ha ha, h] with c hc he
  exact ⟨hc.1, hc.2, by simpa [Side.ray, Side.sign, Ioi] using he⟩

theorem redraw_ray {k : ℝ} (hk : ordinary k) {p : Profile} (hn : p.one = none) {a : Curve}
    (ha : Free a) :
    p.redraw k (a, alongRay .right) = (critChord k).map (fun η => N3_2.joinRight (a, η)) := by
  have hw : ∀ s, p.redrawWeight k s = avoid k := fun s => by
    unfold Profile.redrawWeight
    exact if_pos (Or.inl hn)
  unfold Profile.redraw
  rw [hw, hw]
  change betweenLaw a (alongRay .right) (critChord k) = _
  have hgood : N4_5I.Good a := ⟨ha.1, ha.2.1.1, ha.2.1.2.1, ha.2.1.2.2,
    N6_6Rec.rec_of_simple ha.1 ha.2.1.1 ha.2.1.2.1 ha.2.1.2.2⟩
  obtain ⟨hsp, hoq, hside, -⟩ := N7_4.incident_side_of_free (s := .right) ha.1 ha.2.1 ha.2.2
  have hBet := N14_1.isBetween_pocket_right hgood ha.2.2 hoq hside
  have hdil : ∀ b : ℝ, 0 < b → inChart (dilation b) (critChord k) = critChord k :=
    ChartChoice.adjLaw_dil hk.1 _ _
  have htr : ∀ᵐ c ∂critChord k, c.trace ⊆ closure half := N3_2.ae_trace hk.1 (N3_2.ordered_adj _ _)
  rw [betweenLaw_eq_inChart ha.2.1.1 ha.2.1.2.1 hBet hdil htr]
  unfold inChart
  refine Measure.map_congr ?_
  filter_upwards [free_critChord hk] with η hη
  have hs : (Side.right).sign = 1 := by norm_num [Side.sign]
  rw [hs] at hsp ⊢
  exact (N3_2.joinRight_eq hsp hη.2.1).symm

theorem disjoint_ray_of_open {c : Curve} (hc : halfChord c) {s : Side}
    (h : Disjoint (alongRay s).openTrace c.openTrace) : Disjoint c.trace s.physicalRay := by
  refine disjoint_left.2 ?_
  rintro z ⟨t, ht, rfl⟩ hz
  obtain ⟨x, hx, hxe⟩ := hz
  have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
  have h0 : c.run t ≠ pt 0 := fun a => hx0 (by
    rw [a] at hxe
    exact Complex.ofReal_eq_zero.1 (OnePoint.coe_injective hxe))
  have h1 : c.run t ≠ pole := fun a => by
    rw [a] at hxe
    exact OnePoint.coe_ne_infty _ hxe
  have hto : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨ht.1.lt_of_ne fun a => h0 (a ▸ hc.1), ht.2.lt_of_ne fun a => h1 (a.symm ▸ hc.2.1)⟩
  refine disjoint_left.1 h ?_ ⟨t, hto, rfl⟩
  rw [N14_1.alongRay_openTrace]
  exact ⟨x, hx, hxe⟩

/-- A law of shields and middle curves whose middle curve is redrawn from the shields. -/
def Redrawn (k : ℝ) (p : Profile) (G : Measure (Shields × Curve)) : Prop :=
  ∀ (A : Set Shields) (B : Set Curve), MeasurableSet A → MeasurableSet B →
    G (A ×ˢ B) = ∫⁻ S in A, p.redraw k S B ∂(G.map Prod.fst)

/-- The right shield is the positive ray. -/
def withRay (x : Curve × Curve) : Shields × Curve := ((x.2, alongRay .right), x.1)

theorem measurable_withRay : Measurable withRay :=
  (measurable_snd.prodMk measurable_const).prodMk measurable_fst

/-- The pair of the left shield and the middle curve is the pair of the left shield and the
composite with a fresh critical chord. -/
theorem neutral_swap {k : ℝ} (hk : ordinary k) {p : Profile} (hn : p.one = none)
    {Q : Measure Curve} [IsProbabilityMeasure Q] {κ : Kernel Curve Curve} [IsMarkovKernel κ]
    (hfree : ∀ᵐ a ∂(Q ⊗ₘ κ).map Prod.snd, Free a)
    (hr : Redrawn k p ((Q ⊗ₘ κ).map withRay)) :
    (Q ⊗ₘ κ).map Prod.swap =
      (((Q ⊗ₘ κ).map Prod.snd).prod (critChord k)).map (fun x => (x.1, N3_2.joinRight x)) := by
  set σ := (Q ⊗ₘ κ).map Prod.snd with hσ
  haveI := isProbabilityMeasure_critChord hk
  haveI : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hJ : Measurable fun x : Curve × Curve => (x.1, N3_2.joinRight x) :=
    measurable_fst.prodMk N3_2.measurable_joinRight
  set h : Curve → Shields := fun a => (a, alongRay .right) with hhd
  have hh : Measurable h := measurable_id.prodMk measurable_const
  have hGfst : ((Q ⊗ₘ κ).map withRay).map Prod.fst = σ.map h := by
    rw [Measure.map_map measurable_fst measurable_withRay, hσ,
      Measure.map_map hh measurable_snd]
    rfl
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hf : Measurable fun S : Shields =>
      (critChord k) {η | N3_2.joinRight (S.1, η) ∈ B} := by
    have hm : MeasurableSet {y : Shields × Curve | N3_2.joinRight (y.1.1, y.2) ∈ B} :=
      (N3_2.measurable_joinRight.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hB
    exact measurable_measure_prodMk_left (ν := critChord k) hm
  have hgood : ∀ᵐ S ∂σ.map h, p.redraw k S B =
      (critChord k) {η | N3_2.joinRight (S.1, η) ∈ B} := by
    have hm : MeasurableSet {S : Shields | S.2 = alongRay .right ∧ Free S.1} :=
      ((measurableSet_singleton (alongRay .right)).preimage measurable_snd).inter
        (N3_2.measurable_free.preimage measurable_fst)
    have hae : ∀ᵐ S ∂σ.map h, S.2 = alongRay .right ∧ Free S.1 :=
      (ae_map_iff hh.aemeasurable hm).2 (hfree.mono fun a ha => ⟨rfl, ha⟩)
    refine hae.mono fun S hS => ?_
    have e : S = (S.1, alongRay .right) := Prod.ext rfl hS.1
    have hjm : Measurable fun η => N3_2.joinRight (S.1, η) :=
      N3_2.measurable_joinRight.comp (measurable_const.prodMk measurable_id)
    calc p.redraw k S B = p.redraw k (S.1, alongRay .right) B := by rw [← e]
      _ = (critChord k) {η | N3_2.joinRight (S.1, η) ∈ B} := by
        rw [redraw_ray hk hn hS.2, Measure.map_apply hjm hB]
        rfl
  have hL : ((Q ⊗ₘ κ).map Prod.swap) (A ×ˢ B) =
      ((Q ⊗ₘ κ).map withRay) ((Prod.fst ⁻¹' A) ×ˢ B) := by
    rw [Measure.map_apply measurable_swap (hA.prod hB),
      Measure.map_apply measurable_withRay ((hA.preimage measurable_fst).prod hB)]
    rfl
  rw [hL, hr _ _ (hA.preimage measurable_fst) hB, hGfst,
    lintegral_congr_ae (ae_restrict_of_ae hgood),
    setLIntegral_map (hA.preimage measurable_fst) hf hh, Measure.map_apply hJ (hA.prod hB),
    Measure.prod_apply (hJ (hA.prod hB))]
  have e : (fun a => (critChord k) (Prod.mk a ⁻¹' ((fun x : Curve × Curve =>
      (x.1, N3_2.joinRight x)) ⁻¹' (A ×ˢ B)))) =
      A.indicator (fun a => (critChord k) {η | N3_2.joinRight (a, η) ∈ B}) := by
    funext a
    by_cases ha : a ∈ A
    · rw [indicator_of_mem ha]
      congr 1
      ext η
      exact and_iff_right ha
    · rw [indicator_of_notMem ha]
      have : Prod.mk a ⁻¹' ((fun x : Curve × Curve => (x.1, N3_2.joinRight x)) ⁻¹' (A ×ˢ B))
          = ∅ := eq_empty_of_forall_notMem fun η hη => ha hη.1
      rw [this, measure_empty]
  rw [e, lintegral_indicator hA]
  rfl

/-- Cancellation: two left shield kernels which both rebuild the same law of the middle curve
agree. -/
theorem neutral_core {k : ℝ} (hk : ordinary k) {p p' : Profile} (hn : p.one = none)
    (hn' : p'.one = none) {Q : Measure Curve} [IsProbabilityMeasure Q] (hQ : ∀ᵐ M ∂Q, Free M)
    {κ κ' : Kernel Curve Curve} [IsMarkovKernel κ] [IsMarkovKernel κ']
    (hfree : ∀ᵐ a ∂(Q ⊗ₘ κ).map Prod.snd, Free a)
    (hfree' : ∀ᵐ a ∂(Q ⊗ₘ κ').map Prod.snd, Free a)
    (hr : Redrawn k p ((Q ⊗ₘ κ).map withRay))
    (hr' : Redrawn k p' ((Q ⊗ₘ κ').map withRay)) : κ =ᵐ[Q] κ' := by
  haveI := isProbabilityMeasure_critChord hk
  have hJ : Measurable fun x : Curve × Curve => (x.1, N3_2.joinRight x) :=
    measurable_fst.prodMk N3_2.measurable_joinRight
  have main : ∀ (q : Profile), q.one = none → ∀ (μ : Kernel Curve Curve) [IsMarkovKernel μ],
      (∀ᵐ a ∂(Q ⊗ₘ μ).map Prod.snd, Free a) → Redrawn k q ((Q ⊗ₘ μ).map withRay) →
      IsProbabilityMeasure ((Q ⊗ₘ μ).map Prod.snd) ∧
      Q.map N3_2.diskCode = N3_1.Law (((Q ⊗ₘ μ).map Prod.snd).map N3_2.diskCode)
        ((critChord k).map N3_2.diskCode) := by
    intro q hq μ _ hf hrd
    set σ := (Q ⊗ₘ μ).map Prod.snd with hσ
    haveI : IsProbabilityMeasure σ :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    have hsw := neutral_swap hk hq hf hrd
    rw [← hσ] at hsw
    have hQe : Q = (σ.prod (critChord k)).map N3_2.joinRight := by
      have h1 := congrArg (Measure.map Prod.snd) hsw
      rw [Measure.map_map measurable_snd measurable_swap,
        Measure.map_map measurable_snd hJ] at h1
      have h2 : (Q ⊗ₘ μ).map (Prod.snd ∘ Prod.swap) = Q := by
        have : (Prod.snd ∘ Prod.swap : Curve × Curve → Curve) = Prod.fst := rfl
        rw [this]
        exact Measure.fst_compProd Q μ
      rw [h2] at h1
      exact h1
    refine ⟨inferInstance, ?_⟩
    conv_lhs => rw [hQe]
    refine N3_2.law_of_code N3_2.measurable_diskCode N3_2.measurable_joinRight ?_
    have h1 : ∀ᵐ x ∂σ.prod (critChord k), Free x.1 :=
      Measure.quasiMeasurePreserving_fst.ae hf
    have h2 : ∀ᵐ x ∂σ.prod (critChord k), Free x.2 :=
      Measure.quasiMeasurePreserving_snd.ae (free_critChord hk)
    have h3 : ∀ᵐ x ∂σ.prod (critChord k), Free (N3_2.joinRight x) :=
      ae_of_ae_map N3_2.measurable_joinRight.aemeasurable (hQe ▸ hQ)
    filter_upwards [h1, h2, h3] with x a b c
    exact N3_2.product_code a b c
  obtain ⟨hP, e⟩ := main p hn κ hfree hr
  obtain ⟨hP', e'⟩ := main p' hn' κ' hfree' hr'
  haveI := hP
  haveI := hP'
  have hD : Measurable N3_2.diskCode := N3_2.measurable_diskCode
  haveI : IsProbabilityMeasure (((Q ⊗ₘ κ).map Prod.snd).map N3_2.diskCode) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (((Q ⊗ₘ κ').map Prod.snd).map N3_2.diskCode) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ((critChord k).map N3_2.diskCode) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have hcodes := (N3_2.cancel_law (e.symm.trans e')).2 rfl
  obtain ⟨D, hDm, hDe⟩ := N3_2.exists_decode
  have hdec : ∀ (σ : Measure Curve), (∀ᵐ a ∂σ, Free a) → (σ.map N3_2.diskCode).map D = σ := by
    intro σ hσ
    rw [Measure.map_map hDm hD]
    refine (Measure.map_congr (hσ.mono fun a ha => ?_)).trans Measure.map_id
    exact hDe a ha
  have hσ : (Q ⊗ₘ κ).map Prod.snd = (Q ⊗ₘ κ').map Prod.snd := by
    rw [← hdec _ hfree, ← hdec _ hfree', hcodes]
  have hsw : (Q ⊗ₘ κ).map Prod.swap = (Q ⊗ₘ κ').map Prod.swap := by
    rw [neutral_swap hk hn hfree hr, neutral_swap hk hn' hfree' hr', hσ]
  have hc : Q ⊗ₘ κ = Q ⊗ₘ κ' := by
    have h1 := congrArg (Measure.map Prod.swap) hsw
    rwa [Measure.map_map measurable_swap measurable_swap,
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id,
      Measure.map_id] at h1
  exact Kernel.ae_eq_of_compProd_eq hc

/-- What a good law of the two walls profile says about the two shields and the middle curve. -/
theorem good_data {k : ℝ} (hk : ordinary k) (hg : AllGood k) {p : Profile} (hp : p.valid)
    (hn : p.one = none) :
    IsProbabilityMeasure (p.Q k) ∧ (∀ᵐ M ∂p.Q k, p.isMiddle M) ∧
    ∃ κL κR : Kernel Curve Curve, IsMarkovKernel κL ∧ IsMarkovKernel κR ∧
      (∀ᵐ M ∂p.Q k, κL M = shieldLaw k .left (p.wall .left) M) ∧
      (∀ᵐ M ∂p.Q k, κR M = shieldLaw k .right (p.wall .right) M) ∧
      Redrawn k p ((p.Q k ⊗ₘ (κL ×ₖ κR)).map Prod.swap) ∧
      (∀ᵐ S ∂((p.Q k ⊗ₘ (κL ×ₖ κR)).map Prod.swap).map Prod.fst, SafeShields S) := by
  obtain ⟨-, ⟨J', hstep, -⟩, J, hJP, hfst, hG1, hG2⟩ := hg p hp hn
  obtain ⟨-, -, hmid, -, -⟩ := hstep
  haveI := hJP
  have hsh : Measurable shields := measurable_shields
  haveI hQP : IsProbabilityMeasure (p.Q k) := by
    rw [← hfst]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hJP
  refine ⟨hQP, hmid, ?_⟩
  have haemK : AEMeasurable (p.K k) (p.Q k) := hfst ▸ hG1.2.2.1
  obtain ⟨K0, hK0M, hK0⟩ := exists_markov_kernel_ae haemK (by
    have h := hG1.2.2.2.1
    rwa [hfst] at h)
  haveI := hK0M
  have hsm : AEMeasurable (fun x : Curve × Walks => x.2) J := hG1.2.1
  have hJe : J = p.Q k ⊗ₘ K0 := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB]
    refine (hG1.2.2.2.2 A B hA hB).trans ?_
    have hf : AEMeasurable (fun M => p.K k M B) (J.map Prod.fst) :=
      (Measure.measurable_coe hB).comp_aemeasurable hG1.2.2.1
    rw [← conj_setLIntegral_map hA hf measurable_fst.aemeasurable, hfst]
    exact lintegral_congr_ae (ae_restrict_of_ae (hK0.mono fun M h => by simp only [h]))
  have hsm1 : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
  set κL : Kernel Curve Curve := K0.map (fun W => shield W.1) with hκL
  set κR : Kernel Curve Curve := K0.map (fun W => shield W.2) with hκR
  have hmL : Measurable fun W : Walks => shield W.1 := hsm1.comp measurable_fst
  have hmR : Measurable fun W : Walks => shield W.2 := hsm1.comp measurable_snd
  haveI : IsMarkovKernel κL := Kernel.IsMarkovKernel.map K0 hmL
  haveI : IsMarkovKernel κR := Kernel.IsMarkovKernel.map K0 hmR
  have hsplit : ∀ᵐ M ∂p.Q k, κL M = shieldLaw k .left (p.wall .left) M ∧
      κR M = shieldLaw k .right (p.wall .right) M ∧ (K0.map shields) M = (κL ×ₖ κR) M := by
    filter_upwards [hmid, hK0] with M hM e
    obtain ⟨e', P1, P2, -, -⟩ := conj_K hk hp hn hM
    haveI := P1
    haveI := P2
    have hKe : K0 M = (bufferedWalks k .left (p.wall .left) M).prod
        (bufferedWalks k .right (p.wall .right) M) := by rw [e, e']
    have hL : κL M = (bufferedWalks k .left (p.wall .left) M).map shield := by
      rw [hκL, Kernel.map_apply _ hmL, hKe]
      change Measure.map (shield ∘ Prod.fst) _ = _
      rw [← Measure.map_map hsm1 measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    have hR : κR M = (bufferedWalks k .right (p.wall .right) M).map shield := by
      rw [hκR, Kernel.map_apply _ hmR, hKe]
      change Measure.map (shield ∘ Prod.snd) _ = _
      rw [← Measure.map_map hsm1 measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    refine ⟨hL, hR, ?_⟩
    rw [Kernel.map_apply _ hsh, Kernel.prod_apply, hL, hR, hKe,
      Measure.map_prod_map _ _ hsm1 hsm1]
    rfl
  have hGe : J.map (fun x => (shields x.2, x.1)) = (p.Q k ⊗ₘ (κL ×ₖ κR)).map Prod.swap := by
    have hcomp : p.Q k ⊗ₘ (κL ×ₖ κR) = (p.Q k ⊗ₘ K0).map (Prod.map id shields) := by
      rw [← Measure.compProd_map hsh]
      exact Measure.compProd_congr (hsplit.mono fun M h => h.2.2.symm)
    rw [hcomp, ← hJe,
      AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
        ((measurable_id.prodMap hsh).aemeasurable)]
    rfl
  refine ⟨κL, κR, inferInstance, inferInstance, hsplit.mono fun M h => h.1,
    hsplit.mono fun M h => h.2.1, ?_, ?_⟩
  · rw [← hGe]
    intro A B hA hB
    have hF : AEMeasurable (fun x : Curve × Walks => shields x.2) J :=
      hsh.comp_aemeasurable hsm
    have hmm : AEMeasurable (fun x : Curve × Walks => (shields x.2, x.1)) J :=
      hF.prodMk measurable_fst.aemeasurable
    have hmf : (J.map (fun x => (shields x.2, x.1))).map Prod.fst
        = J.map (fun x => shields x.2) := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmm]
      rfl
    rw [hmf, Measure.map_apply_of_aemeasurable hmm (hA.prod hB),
      conj_setLIntegral_map (f := fun S => p.redraw k S B)
        (g := fun x : Curve × Walks => shields x.2) hA
        ((Measure.measurable_coe hB).comp_aemeasurable hG2.2.2.1) hF]
    exact hG2.2.2.2.2 A B hA hB
  · rw [← hGe]
    have h := conj_ae_safe hk hp hn hmid hK0
    rw [← hJe] at h
    have hmm : AEMeasurable (fun x : Curve × Walks => (shields x.2, x.1)) J :=
      (hsh.comp_aemeasurable hsm).prodMk measurable_fst.aemeasurable
    have e : (J.map (fun x => (shields x.2, x.1))).map Prod.fst
        = (J.map Prod.snd).map shields := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmm,
        AEMeasurable.map_map_of_aemeasurable hsh.aemeasurable measurable_snd.aemeasurable]
      rfl
    rw [e]
    exact h

theorem cancelCritical {k : ℝ} (hk : ordinary k) (hg : AllGood k) (ht : Turn k) : Neutral k := by
  intro u hu
  set p := twoWalls u (.constant 0) with hpd
  set p' := twoWalls (.constant 0) u.flip with hp'd
  have huf : u.flip.valid := N7_2Algebra.Wall.valid_flip hu
  have hp : p.valid :=
    ⟨fun s => by cases s <;> [exact hu; exact neutral_valid], fun h => absurd rfl h⟩
  have hp' : p'.valid :=
    ⟨fun s => by cases s <;> [exact neutral_valid; exact huf], fun h => absurd rfl h⟩
  have hn : p.one = none := rfl
  have hn' : p'.one = none := rfl
  have hturn : p.turned = p' := by
    have h : ∀ s : Side, p.turned.wall s = p'.wall s := fun s => by
      cases s
      · exact neutral_flip
      · rfl
    exact congrArg (fun w => (⟨w, none, 0⟩ : Profile)) (funext h)
  have hturn' : p'.turned = p := by
    have h : ∀ s : Side, p'.turned.wall s = p.wall s := fun s => by
      cases s
      · exact Wall.flip_flip hu
      · exact neutral_flip
    exact congrArg (fun w => (⟨w, none, 0⟩ : Profile)) (funext h)
  obtain ⟨hQP, hmid, κL, κR, hL, hR, eL, eR, hr, hsafe⟩ := good_data hk hg hp hn
  obtain ⟨hQP', hmid', κL', κR', hL', hR', eL', eR', hr', hsafe'⟩ := good_data hk hg hp' hn'
  have hQ' : p'.Q k = reverseLaw (p.Q k) := by
    rw [← hturn]
    exact (ht p hp hn).1.symm
  have hce : Measurable changeEnds := N17_2Rev.measurable_changeEnds
  have hQcc : (p'.Q k).map changeEnds = p.Q k := by
    rw [hQ']
    exact N6_5.reverseLaw_reverseLaw _
  -- the middle curve is a free chord on both sides
  have hfreeL : ∀ᵐ M ∂p.Q k, FreeOn .left M := by
    refine hmid.mono fun M h => ?_
    obtain ⟨hl, -⟩ := conj_middle hn h
    exact ⟨hl.1, hl.2.1, hl.2.2⟩
  have hfreeR : ∀ᵐ M ∂p.Q k, FreeOn .right M := by
    refine hmid.mono fun M h => ?_
    obtain ⟨-, hrr, -⟩ := conj_middle hn h
    exact ⟨hrr.1, hrr.2.1, hrr.2.2⟩
  have hfreeL' : ∀ᵐ M ∂p'.Q k, FreeOn .left M := by
    refine hmid'.mono fun M h => ?_
    obtain ⟨hl, -⟩ := conj_middle hn' h
    exact ⟨hl.1, hl.2.1, hl.2.2⟩
  have hQF : ∀ᵐ M ∂p.Q k, Free M := hfreeR.mono fun M h => ⟨h.simple, h.chord, h.disj⟩
  -- the zero wall side
  have hκR : ∀ᵐ M ∂p.Q k, κR M = Measure.dirac (alongRay .right) := by
    filter_upwards [eR, hfreeR] with M e hf
    rw [e]
    exact neutral_shield_right hk hf
  have hκL' : ∀ᵐ M ∂p'.Q k, κL' M = Measure.dirac (alongRay .left) := by
    filter_upwards [eL', hfreeL'] with M e hf
    rw [e]
    exact neutral_shield_left hk.1 hf
  have hGe : (p.Q k ⊗ₘ (κL ×ₖ κR)).map Prod.swap = (p.Q k ⊗ₘ κL).map withRay := by
    have hm0 : Measurable fun a : Curve => (a, alongRay .right) :=
      measurable_id.prodMk measurable_const
    have h : p.Q k ⊗ₘ (κL ×ₖ κR)
        = (p.Q k ⊗ₘ κL).map (Prod.map id (fun a => (a, alongRay .right))) := by
      have hm : Measurable fun a : Curve => (a, alongRay .right) :=
        measurable_id.prodMk measurable_const
      rw [← Measure.compProd_map hm]
      refine Measure.compProd_congr (hκR.mono fun M h => ?_)
      rw [Kernel.prod_apply, h, Kernel.map_apply _ hm, Measure.prod_dirac]
    rw [h, Measure.map_map measurable_swap (measurable_id.prodMap hm0)]
    rfl
  -- the conjugate shields of the turned profile
  set κc : Kernel Curve Curve := (κR'.comap changeEnds hce).map changeEnds with hκc
  haveI : IsMarkovKernel κc := Kernel.IsMarkovKernel.map _ hce
  set G' := (p'.Q k ⊗ₘ (κL' ×ₖ κR')).map Prod.swap with hG'
  have hG'P : IsProbabilityMeasure G' :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  set Φ : Shields × Curve → Shields × Curve := Prod.map swapCE changeEnds with hΦ
  have hΦm : Measurable Φ := measurable_swapCE.prodMap hce
  have hswap2 : ∀ S : Shields, swapCE (swapCE S) = S := fun S => by
    unfold swapCE
    simp [N6_5.changeEnds_changeEnds]
  set e : Shields ≃ᵐ Shields :=
    { toFun := swapCE, invFun := swapCE, left_inv := hswap2, right_inv := hswap2,
      measurable_toFun := measurable_swapCE, measurable_invFun := measurable_swapCE } with he
  have hGcfst : (G'.map Φ).map Prod.fst = (G'.map Prod.fst).map e := by
    rw [Measure.map_map measurable_fst hΦm, Measure.map_map e.measurable measurable_fst]
    rfl
  have hrc : Redrawn k p (G'.map Φ) := by
    intro A B hA hB
    have hA' : MeasurableSet (swapCE ⁻¹' A) := hA.preimage measurable_swapCE
    have hB' : MeasurableSet (changeEnds ⁻¹' B) := hB.preimage hce
    have h1 : (G'.map Φ) (A ×ˢ B) = G' ((swapCE ⁻¹' A) ×ˢ (changeEnds ⁻¹' B)) := by
      rw [Measure.map_apply hΦm (hA.prod hB), hΦ, preimage_prod_map_prod]
    rw [h1, hr' _ _ hA' hB', hGcfst, e.restrict_map, lintegral_map_equiv]
    refine lintegral_congr_ae (ae_restrict_of_ae (hsafe'.mono fun S hS => ?_))
    change p'.redraw k S (changeEnds ⁻¹' B) = p.redraw k (swapCE S) B
    have h2 := conj_redraw hk hn' hS
    rw [hturn'] at h2
    rw [h2]
    exact (Measure.map_apply hce hB).symm
  have hsplit' : p'.Q k ⊗ₘ (κL' ×ₖ κR')
      = (p'.Q k ⊗ₘ κR').map (Prod.map id (fun a => (alongRay .left, a))) := by
    have hm : Measurable fun a : Curve => (alongRay .left, a) :=
      measurable_const.prodMk measurable_id
    rw [← Measure.compProd_map hm]
    refine Measure.compProd_congr (hκL'.mono fun M h => ?_)
    rw [Kernel.prod_apply, h, Kernel.map_apply _ hm, Measure.dirac_prod]
  have hGc : G'.map Φ = (p.Q k ⊗ₘ κc).map withRay := by
    have hm : Measurable fun a : Curve => (alongRay .left, a) :=
      measurable_const.prodMk measurable_id
    have h2 : p.Q k ⊗ₘ κc = (p'.Q k ⊗ₘ κR').map (Prod.map changeEnds changeEnds) := by
      haveI := N7_2Pocket.isProbabilityMeasure_reference hk hp
      refine Measure.ext_prod fun {A B} hA hB => ?_
      have hf : Measurable fun M => κc M B := Kernel.measurable_coe κc hB
      rw [Measure.compProd_apply_prod hA hB, Measure.map_apply (hce.prodMap hce) (hA.prod hB),
        preimage_prod_map_prod,
        Measure.compProd_apply_prod (hA.preimage hce) (hB.preimage hce), ← hQcc,
        setLIntegral_map hA hf hce]
      refine lintegral_congr fun M => ?_
      rw [hκc, Kernel.map_apply _ hce, Kernel.comap_apply, N6_5.changeEnds_changeEnds,
        Measure.map_apply hce hB]
    have hw : Measurable (Prod.map id (fun a : Curve => (alongRay .left, a)) :
        Curve × Curve → Curve × Shields) := measurable_id.prodMap hm
    rw [hG', hsplit', h2, Measure.map_map measurable_swap hw,
      Measure.map_map hΦm (measurable_swap.comp hw),
      Measure.map_map measurable_withRay (hce.prodMap hce)]
    refine Measure.map_congr (Eventually.of_forall fun x => ?_)
    have hray : changeEnds (alongRay .left) = alongRay .right := changeEnds_alongRay .left
    change ((changeEnds x.2, changeEnds (alongRay .left)), changeEnds x.1)
      = ((changeEnds x.2, alongRay .right), changeEnds x.1)
    rw [hray]
  -- the two kernels have free samples
  have hfr : ∀ (ρ : Kernel Curve Curve) [IsMarkovKernel ρ] (G : Measure (Shields × Curve)),
      G = (p.Q k ⊗ₘ ρ).map withRay → (∀ᵐ S ∂G.map Prod.fst, Free S.1) →
      ∀ᵐ a ∂(p.Q k ⊗ₘ ρ).map Prod.snd, Free a := by
    intro ρ _ G hG h
    have hh : Measurable fun a : Curve => ((a, alongRay .right) : Shields) :=
      measurable_id.prodMk measurable_const
    have e1 : G.map Prod.fst
        = ((p.Q k ⊗ₘ ρ).map Prod.snd).map (fun a => (a, alongRay .right)) := by
      rw [hG, Measure.map_map measurable_fst measurable_withRay,
        Measure.map_map hh measurable_snd]
      rfl
    rw [e1] at h
    exact ae_of_ae_map hh.aemeasurable h
  have hfree : ∀ᵐ a ∂(p.Q k ⊗ₘ κL).map Prod.snd, Free a :=
    hfr κL _ hGe (hsafe.mono fun S h => ⟨h.1, h.2.1, h.2.2.1⟩)
  have hfree' : ∀ᵐ a ∂(p.Q k ⊗ₘ κc).map Prod.snd, Free a := by
    refine hfr κc _ hGc ?_
    rw [hGcfst]
    have hray : ∀ᵐ S ∂G'.map Prod.fst, S.1 = alongRay .left := by
      have hm : Measurable fun a : Curve => (alongRay .left, a) :=
        measurable_const.prodMk measurable_id
      have e1 : G'.map Prod.fst
          = ((p'.Q k ⊗ₘ κR').map Prod.snd).map (fun a => (alongRay .left, a)) := by
        rw [hG', hsplit', Measure.map_map measurable_swap (measurable_id.prodMap hm),
          Measure.map_map measurable_fst (measurable_swap.comp (measurable_id.prodMap hm)),
          Measure.map_map hm measurable_snd]
        rfl
      rw [e1]
      have hm1 : MeasurableSet {S : Shields | S.1 = alongRay .left} :=
        (measurableSet_singleton (alongRay .left)).preimage measurable_fst
      exact (ae_map_iff hm.aemeasurable hm1).2 (Eventually.of_forall fun _ => rfl)
    refine (e.measurableEmbedding.ae_map_iff).2 ((hsafe'.and hray).mono fun S hS => ?_)
    obtain ⟨hS, h1⟩ := hS
    have h2 : S.2.Simple ∧ halfChord S.2 := ⟨hS.2.2.2.1, hS.2.2.2.2.1⟩
    refine ⟨N6_6Pocket.simple_changeEnds h2.1, N6_5.halfChord_changeEnds h2.2, ?_⟩
    have hd : Disjoint S.2.trace (Side.left).physicalRay :=
      disjoint_ray_of_open h2.2 (by rw [← h1]; exact hS.2.2.2.2.2.2)
    have hd' : Disjoint (changeEnds S.2).trace (Side.right).physicalRay := by
      rw [N6_6Pocket.trace_changeEnds, show (Side.right) = (Side.left).opp from rfl,
        ← N7_4.exchange_physicalRay .left]
      exact disjoint_image_of_injective N7_1C.exchange_injective hd
    exact disjoint_left.2 fun x hx hxr => disjoint_left.1 hd' hx ⟨x, hxr, rfl⟩
  have hfin : κL =ᵐ[p.Q k] κc := by
    rw [hGe] at hr
    rw [hGc] at hrc
    exact neutral_core hk hn hn hQF hfree hfree' hr hrc
  change ∀ᵐ c ∂p.Q k, reverseLaw (shieldLaw k .left u c) = shieldLaw k .right u.flip (changeEnds c)
  have eRc : ∀ᵐ M ∂p.Q k, κR' (changeEnds M)
      = shieldLaw k .right u.flip (changeEnds M) := by
    have h := eR'
    rw [hQ'] at h
    exact ae_of_ae_map hce.aemeasurable h
  filter_upwards [hfin, eL, eRc] with M h a b
  have h1 : shieldLaw k .left u M = κc M := by
    rw [← h, a]
    rfl
  rw [h1, hκc, Kernel.map_apply _ hce, Kernel.comap_apply, b]
  exact N6_5.reverseLaw_reverseLaw _

end IGBlueprint.Lib.N9_4
