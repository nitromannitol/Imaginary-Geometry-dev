import IGBlueprint.Lib.N27_1Limsup
import IGBlueprint.Lib.N1_1Cond

/-! Node 27.1 (board draft, igc-c2): the sequence test (`ShrinkingTrials`), part B.
* `trial_mono`, `forall_nhds_frequently`, `ae_forall_nhds_frequently`: "for every neighbourhood O" reduces
  to the countable family of balls of radius 1/(j+1), because a trial in O is a trial in every larger set.
* `iIndepFun_coord_map`, `ae_frequently_fibre`: second Borel–Cantelli in receiver fibres. Coordinate 0 (the
  receiver) is independent of the other coordinates. If, for every receiver value r, trial n uses the
  coordinate `j r n ≠ 0` (injective in n) and succeeds with probability ≥ c > 0, then almost surely
  infinitely many trials succeed. This is the conditional form needed under `IndependentOver`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem trial_mono {a b : Passage} {k : ℝ} {e : Side} {T : ℝ} {V V' : Set ℂ} (hV : V ⊆ V')
    (h : a.trial b k e T V) : a.trial b k e T V' := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨s, t, h1, h2.trans hV, h3, h4⟩

theorem forall_nhds_frequently {p : ℂ} {Q : Set ℂ → ℕ → Prop}
    (hQ : ∀ V V' n, V ⊆ V' → Q V n → Q V' n)
    (h : ∀ j : ℕ, ∃ᶠ n in atTop, Q (Metric.ball p (1 / ((j : ℝ) + 1))) n) :
    ∀ O ∈ 𝓝 p, ∃ᶠ n in atTop, Q O n := by
  intro O hO
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  exact (h j).mono fun n hn => hQ _ _ n ((Metric.ball_subset_ball hj.le).trans hball) hn

theorem ae_forall_nhds_frequently {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → ℂ}
    {H : Ω → Prop} {Q : Ω → Set ℂ → ℕ → Prop} (hQ : ∀ x V V' n, V ⊆ V' → Q x V n → Q x V' n)
    (h : ∀ j : ℕ, ∀ᵐ x ∂P, H x → ∃ᶠ n in atTop, Q x (Metric.ball (p x) (1 / ((j : ℝ) + 1))) n) :
    ∀ᵐ x ∂P, H x → ∀ O ∈ 𝓝 (p x), ∃ᶠ n in atTop, Q x O n := by
  filter_upwards [ae_all_iff.2 h] with x hx hH
  exact forall_nhds_frequently (hQ x) fun j => hx j hH

/-- Independence of coordinates transfers to the law of a reindexing `g`. -/
theorem iIndepFun_coord_map {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    {g : (ℕ → X) → ℕ → X} (hg : Measurable g) (h : iIndepFun (fun i z => g z i) ν) :
    iIndepFun (fun i (t : ℕ → X) => t i) (ν.map g) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hm : ∀ i ∈ S, MeasurableSet ((fun t : ℕ → X => t i) ⁻¹' sets i) := fun i hi =>
    measurable_pi_apply i (hsets i hi)
  rw [Measure.map_apply hg (Finset.measurableSet_biInter S hm),
    Finset.prod_congr rfl fun i hi => Measure.map_apply hg (hm i hi), preimage_iInter₂]
  exact h S hsets

/-- Under independent coordinates, the head (coordinate 0) and the tail are independent: the joint
law is the product of the marginals. -/
theorem map_head_tail {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    [IsProbabilityMeasure ν] (hind : iIndepFun (fun i (z : ℕ → X) => z i) ν) :
    ν.map (fun z => (z 0, fun n => z (n + 1))) =
      (ν.map fun z => z 0).prod (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)) := by
  let tail : (ℕ → X) → ℕ → X := fun z n => z (n + 1)
  have htm : Measurable tail := Measurable.of_eval fun n => measurable_pi_apply (n + 1)
  have h0m : Measurable fun z : ℕ → X => z 0 := measurable_pi_apply 0
  -- coordinate 0 is independent of the tail
  let m : ℕ → MeasurableSpace (ℕ → X) := fun i => MeasurableSpace.comap (fun z => z i) inferInstance
  have hiI : iIndep m ν := (iIndepFun_iff_iIndep _ _ _).1 hind
  have hle : ∀ i, m i ≤ (inferInstance : MeasurableSpace (ℕ → X)) := fun i =>
    measurable_iff_comap_le.1 (measurable_pi_apply i)
  have hdis : Disjoint ({0} : Set ℕ) {i | i ≠ 0} := Set.disjoint_singleton_left.2 (by simp)
  have hInd := indep_iSup_of_disjoint hle hiI hdis
  have htail : @Measurable _ _ (⨆ i ∈ ({i | i ≠ 0} : Set ℕ), m i) _ tail := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap tail
      (⨆ n, MeasurableSpace.comap (fun f : ℕ → X => f n) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun n => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂ (f := fun i (_ : i ∈ ({i | i ≠ 0} : Set ℕ)) => m i) (n + 1) (Nat.succ_ne_zero n)
  have hInd' : Indep (MeasurableSpace.comap (fun z : ℕ → X => z 0) inferInstance)
      (MeasurableSpace.comap tail inferInstance) ν :=
    indep_of_indep_of_le_right
      (indep_of_indep_of_le_left hInd
        (le_iSup₂ (f := fun i (_ : i ∈ ({0} : Set ℕ)) => m i) 0 (mem_singleton 0)))
      (measurable_iff_comap_le.1 htail)
  have hIF : IndepFun (fun z : ℕ → X => z 0) tail ν := (IndepFun_iff_Indep _ _ _).2 hInd'
  have hprod : ν.map (fun z => (z 0, tail z)) = (ν.map fun z => z 0).prod (ν.map tail) :=
    (indepFun_iff_map_prod_eq_prod_map_map h0m.aemeasurable htm.aemeasurable).1 hIF
  exact hprod

/-- Second Borel–Cantelli in receiver fibres. -/
theorem ae_frequently_fibre {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    [IsProbabilityMeasure ν] (hind : iIndepFun (fun i (z : ℕ → X) => z i) ν)
    {j : X → ℕ → ℕ} (hjm : ∀ n, Measurable fun r => j r n) (hj0 : ∀ r n, j r n ≠ 0)
    (hjinj : ∀ r, Function.Injective (j r)) {A : ℕ → Set (X × X)}
    (hA : ∀ n, MeasurableSet (A n))
    (hsum : ∀ r, ∑' n, ν {z | (r, z (j r n)) ∈ A n} = ∞) :
    ∀ᵐ z ∂ν, ∃ᶠ n in atTop, (z 0, z (j (z 0) n)) ∈ A n := by
  let tail : (ℕ → X) → ℕ → X := fun z n => z (n + 1)
  have htm : Measurable tail := Measurable.of_eval fun n => measurable_pi_apply (n + 1)
  have h0m : Measurable fun z : ℕ → X => z 0 := measurable_pi_apply 0
  have hprod : ν.map (fun z => (z 0, tail z)) = (ν.map fun z => z 0).prod (ν.map tail) :=
    map_head_tail hind
  -- the good set on the split space
  let E : ℕ → Set (X × (ℕ → X)) := fun n => {p | (p.1, p.2 (j p.1 n - 1)) ∈ A n}
  have hEm : ∀ n, MeasurableSet (E n) := by
    intro n
    have e : E n = ⋃ k : ℕ, ({p : X × (ℕ → X) | j p.1 n = k} ∩ {p | (p.1, p.2 (k - 1)) ∈ A n}) := by
      ext p
      simp only [E, mem_setOf_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h
        exact ⟨_, rfl, h⟩
      · rintro ⟨k, hk, h⟩
        rw [hk]
        exact h
    rw [e]
    exact MeasurableSet.iUnion fun k =>
      (((hjm n).comp measurable_fst) (measurableSet_singleton k)).inter
        ((measurable_fst.prodMk ((measurable_pi_apply (k - 1)).comp measurable_snd)) (hA n))
  have hGm : MeasurableSet (limsup E atTop) := MeasurableSet.measurableSet_limsup hEm
  have hpre : {z : ℕ → X | ∃ᶠ n in atTop, (z 0, z (j (z 0) n)) ∈ A n} =
      (fun z => (z 0, tail z)) ⁻¹' limsup E atTop := by
    ext z
    have e : ∀ n, z (j (z 0) n - 1 + 1) = z (j (z 0) n) := fun n => by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hj0 _ n))]
    simp only [mem_setOf_eq, mem_preimage, Filter.mem_limsup_iff_frequently_mem, E, tail, e]
  -- each fibre has full measure
  have hfib : ∀ r, (ν.map tail) (Prod.mk r ⁻¹' limsup E atTop) = 1 := by
    intro r
    have hset : Prod.mk r ⁻¹' limsup E atTop =
        limsup (fun n => (fun t : ℕ → X => t (j r n - 1)) ⁻¹' (Prod.mk r ⁻¹' A n)) atTop := by
      ext t
      simp only [mem_preimage, Filter.mem_limsup_iff_frequently_mem, E, mem_setOf_eq]
    have hinj : Function.Injective fun n => j r n - 1 := fun a b hab => by
      have h1 := hj0 r a
      have h2 := hj0 r b
      have hab' : j r a - 1 = j r b - 1 := hab
      exact hjinj r (by omega)
    haveI : IsProbabilityMeasure (ν.map tail) := inferInstance
    rw [hset]
    refine measure_limsup_coord_eq_one' (iIndepFun_coord_map htm (hind.precomp Nat.succ_injective))
      hinj (fun n => measurable_prodMk_left (hA n)) ?_
    have e : ∀ n, (ν.map tail) ((fun t : ℕ → X => t (j r n - 1)) ⁻¹' (Prod.mk r ⁻¹' A n)) =
        ν {z | (r, z (j r n)) ∈ A n} := fun n => by
      rw [Measure.map_apply htm (measurable_pi_apply (j r n - 1) (measurable_prodMk_left (hA n)))]
      congr 1
      ext z
      simp only [mem_setOf_eq, mem_preimage, tail]
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hj0 r n))]
    rw [tsum_congr e]
    exact hsum r
  -- assemble
  have hmeas : MeasurableSet {z : ℕ → X | ∃ᶠ n in atTop, (z 0, z (j (z 0) n)) ∈ A n} := by
    rw [hpre]
    exact (h0m.prodMk htm) hGm
  rw [ae_iff_measure_eq hmeas.nullMeasurableSet, hpre,
    ← Measure.map_apply (h0m.prodMk htm) hGm, hprod, Measure.prod_apply hGm]
  simp only [hfib, lintegral_const, one_mul, Measure.map_apply h0m MeasurableSet.univ,
    preimage_univ]

/-- `ShrinkingTrials` with "every neighbourhood" replaced by the balls of radius 1/(j+1). -/
def BallTrials (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (T s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let X := fun x => γ x 0
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Ray.individual V P X T →
      Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x)) →
      ∀ j : ℕ, ∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
        (a x 0).pos (s x) ≠ z 0 →
        Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
        (a x 0).approaching (s x) e (z ∘ i x) →
        ∃ᶠ n in atTop, (a x 0).trial (a x (i x n)) k e (T x)
          (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1)))

/-- The sequence test reduces to countably many balls. -/
theorem shrinkingTrials_of_ballTrials {k : ℝ} (hB : BallTrials k) : ShrinkingTrials k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec
  have H := fun j : ℕ => hB b P z θ h γ hfam T s i e hind hrec j
  filter_upwards [ae_all_iff.2 H] with x hx h1 h2 h3 h4 h5 h6
  exact forall_nhds_frequently (Q := fun W n => (a x 0).trial (a x (i x n)) k e (T x) W)
    (fun _ _ _ hW => trial_mono hW) fun j => hx j h1 h2 h3 h4 h5 h6

/-- **The sequence test under `IndependentOver`.** Conditionally on the field `F`, the rays are
independent (`IndependentOver`). Suppose that in almost every field fibre each good receiver `r` has a
divergent sum of conditional trial probabilities (second Borel–Cantelli lemma). Then almost surely a good receiver sees infinitely many
successful trials. The kernel statement is lifted with `N1_1.ae_of_given`. The joint measurability of
the event (`hE`) is interface S-c. -/
theorem ae_frequently_of_independentOver {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : G → Measure (ℕ → Y)} (hG : Given P F Γ K)
    (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    (j : G → Y → ℕ → ℕ) (hjm : ∀ g n, Measurable fun r => j g r n) (hj0 : ∀ g r n, j g r n ≠ 0)
    (hjinj : ∀ g r, Function.Injective (j g r)) (Good : G → Set Y)
    (hGood : ∀ g, MeasurableSet (Good g)) (A : G → ℕ → Set (Y × Y))
    (hA : ∀ g n, MeasurableSet (A g n))
    (hE : MeasurableSet {p : G × (ℕ → Y) | p.2 0 ∈ Good p.1 →
      ∃ᶠ n in atTop, (p.2 0, p.2 (j p.1 (p.2 0) n)) ∈ A p.1 n})
    (hc : ∀ᵐ g ∂P.map F, ∀ r ∈ Good g, ∑' n, K g {z | (r, z (j g r n)) ∈ A g n} = ∞) :
    ∀ᵐ ω ∂P, Γ ω 0 ∈ Good (F ω) →
      ∃ᶠ n in atTop, (Γ ω 0, Γ ω (j (F ω) (Γ ω 0) n)) ∈ A (F ω) n := by
  have h := N1_1.ae_of_given hG hE ?_
  · exact h
  filter_upwards [hind, hG.2.2.2.1, hc] with g hg hgp hgc
  haveI := hgp
  classical
  let A' : ℕ → Set (Y × Y) := fun n => A g n ∪ {p | p.1 ∉ Good g}
  have hA' : ∀ n, MeasurableSet (A' n) := fun n =>
    (hA g n).union (measurable_fst (hGood g).compl)
  have hsum : ∀ r, ∑' n, K g {z | (r, z (j g r n)) ∈ A' n} = ∞ := fun r => by
    by_cases hr : r ∈ Good g
    · refine top_unique ((hgc r hr).symm.le.trans (ENNReal.tsum_le_tsum fun n => ?_))
      exact measure_mono fun z hz => Or.inl hz
    · have e : ∀ n, K g {z | (r, z (j g r n)) ∈ A' n} = 1 := fun n => by
        have e' : {z : ℕ → Y | (r, z (j g r n)) ∈ A' n} = univ := by
          ext z
          simp only [mem_setOf_eq, mem_univ, iff_true]
          show (r, z (j g r n)) ∈ A g n ∪ {p : Y × Y | p.1 ∉ Good g}
          exact Or.inr hr
        rw [e', measure_univ]
      rw [tsum_congr e]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hfib := ae_frequently_fibre hg (hjm g) (hj0 g) (hjinj g) hA' hsum
  filter_upwards [hfib] with z hz
  show z 0 ∈ Good g → ∃ᶠ n in atTop, (z 0, z (j g (z 0) n)) ∈ A g n
  intro hz0
  refine hz.mono fun n hn => ?_
  rcases hn with hn | hn
  · exact hn
  · exact absurd hz0 hn

/-- **Fibre identity.** Under independent coordinates, the head-conditional probability of a tail
event, integrated over a head event `T`, is the joint probability. -/
theorem lintegral_head_trial {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    [IsProbabilityMeasure ν] (hind : iIndepFun (fun i (z : ℕ → X) => z i) ν) {T : Set X}
    (hT : MeasurableSet T) {E : Set (X × (ℕ → X))} (hE : MeasurableSet E) :
    ∫⁻ z, T.indicator 1 (z 0) * ν {w | (z 0, fun n => w (n + 1)) ∈ E} ∂ν =
      ν {z | z 0 ∈ T ∧ (z 0, fun n => z (n + 1)) ∈ E} := by
  have htm : Measurable fun (z : ℕ → X) (n : ℕ) => z (n + 1) :=
    Measurable.of_eval fun n => measurable_pi_apply (n + 1)
  have h0m : Measurable fun z : ℕ → X => z 0 := measurable_pi_apply 0
  have hprod := map_head_tail hind
  have hfib : ∀ r, ν {w | (r, fun n => w (n + 1)) ∈ E} =
      (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)) (Prod.mk r ⁻¹' E) := fun r =>
    (Measure.map_apply (μ := ν) htm (measurable_prodMk_left hE)).symm
  have hf : Measurable fun r => T.indicator 1 r *
      (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)) (Prod.mk r ⁻¹' E) :=
    (measurable_one.indicator hT).mul (measurable_measure_prodMk_left hE)
  have hS : MeasurableSet {p : X × (ℕ → X) | p.1 ∈ T ∧ p ∈ E} := (measurable_fst hT).inter hE
  calc ∫⁻ z, T.indicator 1 (z 0) * ν {w | (z 0, fun n => w (n + 1)) ∈ E} ∂ν
      = ∫⁻ z, (fun r => T.indicator 1 r *
          (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)) (Prod.mk r ⁻¹' E)) (z 0) ∂ν :=
        lintegral_congr fun z => by rw [hfib (z 0)]
    _ = ∫⁻ r, T.indicator 1 r *
          (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)) (Prod.mk r ⁻¹' E) ∂(ν.map fun z => z 0) :=
        (lintegral_map hf h0m).symm
    _ = ∫⁻ r, (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1))
          (Prod.mk r ⁻¹' {p : X × (ℕ → X) | p.1 ∈ T ∧ p ∈ E}) ∂(ν.map fun z => z 0) :=
        lintegral_congr fun r => by
          by_cases hr : r ∈ T
          · rw [indicator_of_mem hr, Pi.one_apply, one_mul]
            congr 1
            ext t
            simp only [mem_preimage, mem_setOf_eq, hr, true_and]
          · rw [indicator_of_notMem hr, zero_mul]
            have e : Prod.mk r ⁻¹' {p : X × (ℕ → X) | p.1 ∈ T ∧ p ∈ E} = ∅ := by
              ext t
              simp only [mem_preimage, mem_setOf_eq, hr, false_and, mem_empty_iff_false]
            rw [e, measure_empty]
    _ = ((ν.map fun z => z 0).prod (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)))
          {p : X × (ℕ → X) | p.1 ∈ T ∧ p ∈ E} := (Measure.prod_apply hS).symm
    _ = (ν.map fun z => (z 0, fun n => z (n + 1))) {p : X × (ℕ → X) | p.1 ∈ T ∧ p ∈ E} := by
        rw [hprod]
    _ = ν {z | z 0 ∈ T ∧ (z 0, fun n => z (n + 1)) ∈ E} :=
        Measure.map_apply (h0m.prodMk htm) hS

/-- **(L1′) as an event statement.** Let the rays `Γ` be given the field `F` by `K`, with independent
coordinates. For a test set `T` of (field, receiver) and a trial event `E` of (receiver, other rays),
the conditional trial probability integrated over `{(F, Γ 0) ∈ T}` is the joint probability. So the
late-trial lower bound of `ae_tsum_eq_top_of_lower`, for finite-information events of (field,
receiver), is the plain statement `P(S ∩ trial) ≥ c P(S)`. -/
theorem setLIntegral_trial_eq {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : G → Measure (ℕ → Y)} (hF : AEMeasurable F P) (hΓ : AEMeasurable Γ P)
    (hG : Given P F Γ K) (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    {T : Set (G × Y)} (hT : MeasurableSet T) {E : Set (Y × (ℕ → Y))} (hE : MeasurableSet E) :
    ∫⁻ ω in {ω | (F ω, Γ ω 0) ∈ T}, K (F ω) {w | (Γ ω 0, fun n => w (n + 1)) ∈ E} ∂P =
      P {ω | (F ω, Γ ω 0) ∈ T ∧ (Γ ω 0, fun n => Γ ω (n + 1)) ∈ E} := by
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  haveI := hκ
  have h0 : Measurable fun z : ℕ → Y => z 0 := measurable_pi_apply 0
  have htm : Measurable fun (z : ℕ → Y) (n : ℕ) => z (n + 1) :=
    Measurable.of_eval fun n => measurable_pi_apply (n + 1)
  have hFΓ : AEMeasurable (fun ω => (F ω, Γ ω)) P := hF.prodMk hΓ
  have hTq : MeasurableSet {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T} :=
    (measurable_fst.prodMk (h0.comp measurable_snd)) hT
  have hEq : MeasurableSet {q : G × (ℕ → Y) | (q.2 0, fun n => q.2 (n + 1)) ∈ E} :=
    ((h0.comp measurable_snd).prodMk (htm.comp measurable_snd)) hE
  have hS2 : MeasurableSet {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T ∧
      (q.2 0, fun n => q.2 (n + 1)) ∈ E} := hTq.inter hEq
  let κ' : Kernel (G × Y) (ℕ → Y) := κ.comap Prod.fst measurable_fst
  have hκ'm : Measurable fun a : G × Y => κ' a
      (Prod.mk a ⁻¹' {p : (G × Y) × (ℕ → Y) | (p.1.2, fun n => p.2 (n + 1)) ∈ E}) :=
    Kernel.measurable_kernel_prodMk_left
      (((measurable_snd.comp measurable_fst).prodMk (htm.comp measurable_snd)) hE)
  let Φ : G × (ℕ → Y) → ℝ≥0∞ := fun q =>
    {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T}.indicator 1 q *
      κ q.1 {w | (q.2 0, fun n => w (n + 1)) ∈ E}
  have hΦ : Measurable Φ :=
    (measurable_one.indicator hTq).mul (hκ'm.comp (measurable_fst.prodMk (h0.comp measurable_snd)))
  have hS : NullMeasurableSet {ω | (F ω, Γ ω 0) ∈ T} P :=
    (hF.prodMk ((measurable_pi_apply 0).comp_aemeasurable hΓ)).nullMeasurableSet_preimage hT
  have hae : ∀ᵐ ω ∂P, κ (F ω) = K (F ω) := ae_of_ae_map hF hκK
  calc ∫⁻ ω in {ω | (F ω, Γ ω 0) ∈ T}, K (F ω) {w | (Γ ω 0, fun n => w (n + 1)) ∈ E} ∂P
      = ∫⁻ ω, Φ (F ω, Γ ω) ∂P := by
        rw [← lintegral_indicator₀ hS]
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        by_cases hω' : (F ω, Γ ω 0) ∈ T
        · rw [indicator_of_mem (show ω ∈ {ω | (F ω, Γ ω 0) ∈ T} from hω')]
          show K (F ω) {w | (Γ ω 0, fun n => w (n + 1)) ∈ E} =
            {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T}.indicator 1 (F ω, Γ ω) *
              κ (F ω) {w | (Γ ω 0, fun n => w (n + 1)) ∈ E}
          rw [indicator_of_mem (show (F ω, Γ ω) ∈ {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T} from hω'),
            Pi.one_apply, one_mul, hω]
        · rw [indicator_of_notMem (show ω ∉ {ω | (F ω, Γ ω 0) ∈ T} from hω')]
          show (0 : ℝ≥0∞) =
            {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T}.indicator 1 (F ω, Γ ω) *
              κ (F ω) {w | (Γ ω 0, fun n => w (n + 1)) ∈ E}
          rw [indicator_of_notMem
            (show (F ω, Γ ω) ∉ {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T} from hω'), zero_mul]
    _ = ∫⁻ q, Φ q ∂(P.map fun ω => (F ω, Γ ω)) := (lintegral_map' hΦ.aemeasurable hFΓ).symm
    _ = ∫⁻ g, ∫⁻ z, Φ (g, z) ∂κ g ∂(P.map F) := by rw [hlaw, Measure.lintegral_compProd hΦ]
    _ = ∫⁻ g, κ g {z | (g, z 0) ∈ T ∧ (z 0, fun n => z (n + 1)) ∈ E} ∂(P.map F) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hind, hκK] with g hg hgK
        rw [← hgK] at hg
        exact lintegral_head_trial hg (measurable_prodMk_left hT) hE
    _ = ((P.map F) ⊗ₘ κ) {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T ∧
          (q.2 0, fun n => q.2 (n + 1)) ∈ E} := (Measure.compProd_apply hS2).symm
    _ = (P.map fun ω => (F ω, Γ ω)) {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T ∧
          (q.2 0, fun n => q.2 (n + 1)) ∈ E} := by rw [hlaw]
    _ = P {ω | (F ω, Γ ω 0) ∈ T ∧ (Γ ω 0, fun n => Γ ω (n + 1)) ∈ E} :=
        Measure.map_apply_of_aemeasurable hFΓ hS2

/-- **The per-ball sequence interface (S-b, S-c, S-d).** For each ball radius `1/(j+1)`, the
following data are given:
- a selection `jf` of the trial labels as a measurable function of the receiver ray (S-d);
- measurable trial events `A n` on (receiver, trial ray) (S-c);
- one conditional law `K` of the rays given the field, with independent coordinates (for instance
  the kernel of `IndependentOver` in `OrdinaryFamily`), and for each field `g` a measurable set
  `Good g` of receivers on which the `K g`-probabilities of the trial events have a divergent sum
  (S-b). Naming the kernel avoids a uniqueness argument for conditional laws on the
  non-standard-Borel space `ℕ → Ray`;
- a link: on the hypotheses of the sequence test, almost surely the receiver is good for the field
  (the paper's `E p_n ≥ c` plus the 0–1 law over compact smooth energy coordinates), and membership
  in `A n` is a successful trial with label `i x n`.
Rays may be determined by the field, so the conditional kernel may be a Dirac mass. A uniform
conditional lower bound would then be false; the divergent-sum form is the correct interface. -/
def TrialBound (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (T s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let X := fun x => γ x 0
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Ray.individual V P X T →
      Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x)) →
      ∀ j : ℕ, ∃ (K : Fld b.U → Measure (ℕ → Ray)) (jf : Ray → ℕ → ℕ) (Good : Fld b.U → Set Ray)
        (A : ℕ → Set (Ray × Ray)),
        Given P h γ K ∧ (∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g)) ∧
        (∀ n, Measurable fun r => jf r n) ∧ (∀ r n, jf r n ≠ 0) ∧
        (∀ r, Function.Injective (jf r)) ∧ (∀ g, MeasurableSet (Good g)) ∧
        (∀ n, MeasurableSet (A n)) ∧
        MeasurableSet {p : Fld b.U × (ℕ → Ray) | p.2 0 ∈ Good p.1 →
          ∃ᶠ n in atTop, (p.2 0, p.2 (jf (p.2 0) n)) ∈ A n} ∧
        (∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
          (a x 0).pos (s x) ≠ z 0 →
          Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
          (a x 0).approaching (s x) e (z ∘ i x) →
          γ x 0 ∈ Good (h x) ∧ ∀ n, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
            (a x 0).trial (a x (i x n)) k e (T x)
              (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1)))) ∧
        ∀ᵐ g ∂P.map h, ∀ r ∈ Good g, ∑' n, K g {w | (r, w (jf r n)) ∈ A n} = ∞

/-- **The sequence test from the per-ball interface.** Conditional independence of the rays given
the field (part of `OrdinaryFamily`) and the fibre Borel–Cantelli lemma turn the divergent sum of
conditional success probabilities into infinitely many successful trials. -/
theorem ballTrials_of_trialBound {k : ℝ} (hB : TrialBound k) : BallTrials k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec j
  obtain ⟨K, jf, Good, A, hG, hindep, hjm, hj0, hjinj, hGood, hA, hE, hlink, hc⟩ :=
    hB b P z θ h γ hfam T s i e hind hrec j
  rcases isEmpty_or_nonempty Ω with hΩ | hΩne
  · exact Eventually.of_forall fun x => isEmptyElim x
  obtain ⟨x₀⟩ := hΩne
  haveI : Nonempty Ray := ⟨γ x₀ 0⟩
  haveI : IsProbabilityMeasure P := hfam.2.2.1
  have H := ae_frequently_of_independentOver hG hindep (fun _ => jf) (fun _ => hjm) (fun _ => hj0)
    (fun _ => hjinj) Good hGood (fun _ => A) (fun _ => hA) hE hc
  filter_upwards [H, hlink] with x hx hl h1 h2 h3 h4 h5 h6
  obtain ⟨hgood, hsel⟩ := hl h1 h2 h3 h4 h5 h6
  exact (hx hgood).mono fun n hn => hsel n hn

theorem shrinkingTrials_of_trialBound {k : ℝ} (hB : TrialBound k) : ShrinkingTrials k :=
  shrinkingTrials_of_ballTrials (ballTrials_of_trialBound hB)

end IGBlueprint.Lib.N27_1
