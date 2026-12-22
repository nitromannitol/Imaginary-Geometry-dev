import IGBlueprint.Lib.N6_5Mirror
import IGBlueprint.Lib.N5_3SampledBoth
import IGBlueprint.Lib.N5_3EquivalentInput
import IGBlueprint.Lib.N5_3NormalizedHolder
import IGBlueprint.Lib.N6_4Common
import IGBlueprint.Lib.N3_2Orders

/-!
# Node 6.5, part 6: the first case (left cumulative `a - 2`, right list with ≤ 1 separated mark)

Implements `IG.tex` 2516–2553 with all five inputs (`Input3_2`, `Input6_3`, `Input6_4`,
`InputRect`, `InputOneSided`) as explicit hypotheses (zero `sorryAx`):
* `exists_pair_law`: constructs the unweighted two-order pair measure from `N5_3.sampled_both`
  and `InputRect`.
* `given_normalize_weight_pair`: conditioning a weighted pair measure on the first coordinate yields
  the normalized weighted conditional kernel.
* `firstCase_direct`: direct `ReversalByPowers k ⟨[(0, a - 2)], r⟩` for `0 < a < 2` and canonical
  `r` with at most one separated mark, with normalizer independent of the mark position `x > 0`.
* `firstCase_holder_right` and `firstCase_holder_left`: reversal beside every simple holder
  `C` with exact normalizer `Z * sideTilt (changeEnds C)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

/-! ### Exact explicit-premise input signatures -/

/-- Exact original statement of node 3.2 (`IGBlueprint.n3_2`). -/
def Input3_2 : Prop :=
  ∀ (k a b : ℝ), flowing k → -2 < a → -2 < b → AdjacentReversal k a b

/-- Exact original statement of node 6.3 (`IGBlueprint.n6_3`). -/
def Input6_3 : Prop :=
  ∀ (k : ℝ) (w : Word), flowing k → w.legal →
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w)

/-- Exact original statement of node 6.4 (`IGBlueprint.n6_4`). -/
def Input6_4 : Prop :=
  ∀ (k : ℝ) (s : Side) (w : Word) (b : ℝ), flowing k → w.ordered →
    (∀ r, 0 ≤ r → -2 < w.cum s r) → -2 < b →
    ∀ (c d : Curve), Holder c s w → Holder d s w → SameEndsOff s c d →
      HolderLaw k w s b c (holderDraw k w s b c) ∧
      HolderLaw k w s b d (holderDraw k w s b d) ∧
      CommonPart (holderDraw k w s b c) (holderDraw k w s b d)

/-- Exact unweighted two-order rectangle (`Yu.prop_2_1` at zero powers, `N3_2.rectangle`). -/
def InputRect (k : ℝ) : Prop :=
  ∀ (ρ : ℝ) (w : Word), w.legal →
    w.left.Pairwise (fun a b => b.1 < a.1) → w.right.Pairwise (fun a b => a.1 < b.1) →
    -2 < ρ → (YuWays.tildeWord w ρ).legal →
    ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
    (∫⁻ c in A, holderDraw k (YuWays.tildeWord w ρ) .right ρ c B ∂chordal k w) =
      ∫⁻ y in B, holderDraw k w .left ρ y A ∂chordal k (YuWays.tildeWord w ρ)

/-- Exact one-sided reversal (`External.Yu.one_sided_reversal` for `k < 4`). -/
def InputOneSided (k : ℝ) : Prop :=
  ∀ (r : Marks), (∀ m ∈ r, 0 ≤ m.1) → r.Pairwise (fun a b => a.1 < b.1) →
    (∀ s : ℝ, 0 ≤ s → -2 < (⟨[], r⟩ : Word).cum .right s) →
    IsTilt (reverseLaw (chordal k ⟨[], r⟩))
      (chordal k ⟨(⟨[], r⟩ : Word).checkSide .right, []⟩) (sideTilt k r)

/-! ### Unweighted two-order pair law from `N5_3.sampled_both` and `InputRect` -/

theorem diffBy_of_tildeWord {k ρ : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (hcum : ∀ s r, 0 ≤ r → (YuWays.tildeWord w ρ).cum s r = v.cum s r) :
    DiffBy k ((ρ + 2) * lam k) w v := by
  intro x _
  have hht : (YuWays.tildeWord w ρ).heights k = v.heights k :=
    N14_1.heights_eq_of_cum (N3_2.ordered_add_root hw ρ) hv hcum
  rw [← hht, N7_1H.heights_eq, N7_1H.heights_eq]
  by_cases hlt : x < 0
  · rw [if_pos hlt, if_pos hlt]
    simp [YuWays.tildeWord, hlt, lam, InteractingSLE.sleLambda]; ring
  · have hge : 0 ≤ x := not_lt.1 hlt
    rw [if_neg hlt, if_neg hlt]
    simp [YuWays.tildeWord, hge, lam, InteractingSLE.sleLambda]; ring

/-- Constructing `Given` on `μ ⊗ₘ κ` from a Markov kernel `κ` agreeing with `K` a.e. -/
theorem given_of_eq_compProd {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : Kernel X Y} [IsMarkovKernel κ] {K : X → Measure Y}
    (hP : P = μ ⊗ₘ κ) (hκK : ∀ᵐ x ∂μ, κ x = K x) :
    P.map Prod.fst = μ ∧ Given P Prod.fst Prod.snd K := by
  have hfst : P.map Prod.fst = μ := by
    rw [hP]; exact Measure.fst_compProd μ κ
  have hKaem : AEMeasurable K (P.map Prod.fst) :=
    hfst ▸ κ.measurable.aemeasurable.congr hκK
  have hKprob : ∀ᵐ x ∂P.map Prod.fst, IsProbabilityMeasure (K x) := by
    rw [hfst]
    filter_upwards [hκK] with x hx
    rw [← hx]; infer_instance
  refine ⟨hfst, measurable_fst.aemeasurable, measurable_snd.aemeasurable, hKaem, hKprob, ?_⟩
  intro A B hA hB
  have hset : {p : X × Y | p.1 ∈ A ∧ p.2 ∈ B} = A ×ˢ B := rfl
  rw [hset, hP, Measure.compProd_apply_prod hA hB]
  have hmeas : Measurable fun x : X => κ x B := κ.measurable_coe hB
  have h1 : ∫⁻ p in Prod.fst ⁻¹' A, κ p.1 B ∂(μ ⊗ₘ κ) = ∫⁻ x in A, κ x B ∂μ := by
    rw [← setLIntegral_map hA hmeas measurable_fst]
    exact congrArg (fun m : Measure X => ∫⁻ x in A, κ x B ∂m) (Measure.fst_compProd μ κ)
  rw [← h1]
  refine setLIntegral_congr_fun_ae (measurable_fst hA) ?_
  have hκp : ∀ᵐ p ∂(μ ⊗ₘ κ), κ p.1 = K p.1 :=
    ae_of_ae_map (p := fun x => κ x = K x) measurable_fst.aemeasurable
      (by rwa [show (μ ⊗ₘ κ).map Prod.fst = μ from Measure.fst_compProd μ κ])
  filter_upwards [hκp] with p hp _
  exact congrArg (fun m : Measure Y => m B) hp

/-- **Unweighted pair law**: given strictly-ordered legal `w`, `ρ > -2`, and legal `v` matching
`tildeWord w ρ` in cumulatives, there is a joint probability measure `P` on `Curve × Curve` with
both marginals and both `holderDraw` conditionals. -/
theorem exists_pair_law {k ρ : ℝ} (hk : flowing k) (hrect : InputRect k)
    {w v : Word} (hw : w.legal) (hv : v.legal)
    (hl : w.left.Pairwise (fun a b => b.1 < a.1)) (hr : w.right.Pairwise (fun a b => a.1 < b.1))
    (hρ : -2 < ρ) (hcum : ∀ s r, 0 ≤ r → (YuWays.tildeWord w ρ).cum s r = v.cum s r) :
    ∃ P : Measure (Curve × Curve), IsProbabilityMeasure P ∧
      P.map Prod.fst = chordal k w ∧ P.map Prod.snd = chordal k v ∧
      Given P Prod.fst Prod.snd (holderDraw k v .right ρ) ∧
      Given P Prod.snd Prod.fst (holderDraw k w .left ρ) := by
  have hlam := N5_3.lam_pos hk.1
  let d := (ρ + 2) * lam k
  have hd : 0 < d := mul_pos (by linarith) hlam
  have hρ_eq : d / lam k - 2 = ρ := by
    dsimp [d]; field_simp [hlam.ne']; ring
  have hdiff : DiffBy k d w v := diffBy_of_tildeWord hk.1 hw.1 hv.1 hcum
  obtain ⟨F, G, hFm, hGm, -, hFg, -, hGg⟩ := N5_3.sampled_both ⟨hk.1, hk.2.le⟩ hd hw hv hdiff
  rw [hρ_eq] at hFg hGg
  have ht_leg : (YuWays.tildeWord w ρ).legal :=
    ⟨N3_2.ordered_add_root hw.1 ρ, fun s r hr => by rw [hcum s r hr]; exact hv.2 s r hr⟩
  have hch_eq : chordal k (YuWays.tildeWord w ρ) = chordal k v :=
    N14_1.chordal_eq_of_cum hk.1 ht_leg.1 hv.1 hcum
  have hhd_eq : holderDraw k (YuWays.tildeWord w ρ) .right ρ = holderDraw k v .right ρ :=
    funext (N5_3.holderDraw_congr hcum k .right ρ)
  have hpair := N5_3.sampled_pair_eq_of ⟨hk.1, hk.2.le⟩ hw hv hFg hGg fun {A B} hA hB => by
    rw [← hch_eq, ← hhd_eq]
    exact hrect ρ w hw hl hr hρ ht_leg hA hB
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hv.1
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  obtain ⟨κ, hκ, hκK, hκlaw⟩ := N1_1.map_pair_eq_compProd hFg
  obtain ⟨η, hη, hηK, hηlaw⟩ := N1_1.map_pair_eq_compProd hGg
  rw [N4_5ZT.paired_fst hk.1 hw.1] at hκK hκlaw
  rw [N4_5ZT.paired_fst hk.1 hv.1] at hηK hηlaw
  letI := hκ
  letI := hη
  set P := (paired k w).map (fun z => (z.1, F z)) with hPdef
  have hP_eq1 : P = (chordal k w) ⊗ₘ κ := hκlaw
  have hP_swap : P.map Prod.swap = (chordal k v) ⊗ₘ η := by
    rw [hpair, Measure.map_map measurable_swap (hGm.prodMk measurable_fst)]
    have hcomp : Prod.swap ∘ (fun z : Curve × HField => (G z, z.1)) = fun z => (z.1, G z) := rfl
    rw [hcomp]
    exact hηlaw
  have hPprob : IsProbabilityMeasure P := by
    rw [hP_eq1]; infer_instance
  obtain ⟨hPfst, hGivenR⟩ := given_of_eq_compProd hP_eq1 hκK
  obtain ⟨hPsnd_sw, hGivenL_sw⟩ := given_of_eq_compProd hP_swap hηK
  have hPsnd : P.map Prod.snd = chordal k v := by
    rw [← hPsnd_sw, Measure.map_map measurable_fst measurable_swap]; rfl
  have hGivenL : Given P Prod.snd Prod.fst (holderDraw k w .left ρ) := by
    refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable,
      by rw [hPsnd, ← hPsnd_sw]; exact hGivenL_sw.2.2.1,
      by rw [hPsnd, ← hPsnd_sw]; exact hGivenL_sw.2.2.2.1, ?_⟩
    intro A B hA hB
    have h1 := hGivenL_sw.2.2.2.2 A B hA hB
    have hlhs : P.map Prod.swap {p : Curve × Curve | p.1 ∈ A ∧ p.2 ∈ B} =
        P {p : Curve × Curve | p.2 ∈ A ∧ p.1 ∈ B} := by
      change (P.map Prod.swap) (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B) = _
      rw [Measure.map_apply measurable_swap ((measurable_fst hA).inter (measurable_snd hB))]
      rfl
    have hrhs : ∫⁻ p in Prod.fst ⁻¹' A, holderDraw k w .left ρ p.1 B ∂P.map Prod.swap =
        ∫⁻ p in Prod.snd ⁻¹' A, holderDraw k w .left ρ p.2 B ∂P := by
      have hm : AEMeasurable (fun x => holderDraw k w .left ρ x B) (chordal k v) :=
        (Measure.measurable_coe hB).comp_aemeasurable (hPsnd_sw ▸ hGivenL_sw.2.2.1)
      rw [← hPsnd_sw] at hm
      -- Compare both sides with `∫⁻ x in A, η x B ∂chordal k v`.
      have heq1 : ∫⁻ p in Prod.fst ⁻¹' A, holderDraw k w .left ρ p.1 B ∂P.map Prod.swap =
          ∫⁻ p in Prod.fst ⁻¹' A, η p.1 B ∂P.map Prod.swap := by
        refine setLIntegral_congr_fun_ae (measurable_fst hA) ?_
        have h := ae_of_ae_map (p := fun x => η x = holderDraw k w .left ρ x)
          measurable_fst.aemeasurable (hPsnd_sw.symm ▸ hηK)
        filter_upwards [h] with p hp _
        exact (congrArg (fun m : Measure Curve => m B) hp).symm
      have heq2 : ∫⁻ p in Prod.snd ⁻¹' A, holderDraw k w .left ρ p.2 B ∂P =
          ∫⁻ p in Prod.snd ⁻¹' A, η p.2 B ∂P := by
        refine setLIntegral_congr_fun_ae (measurable_snd hA) ?_
        have h := ae_of_ae_map (p := fun x => η x = holderDraw k w .left ρ x)
          measurable_snd.aemeasurable (hPsnd.symm ▸ hηK)
        filter_upwards [h] with p hp _
        exact (congrArg (fun m : Measure Curve => m B) hp).symm
      rw [heq1, heq2]
      have hswap_int : ∫⁻ p in Prod.fst ⁻¹' A, ((fun q : Curve × Curve => η q.1 B)) p ∂P.map Prod.swap =
          ∫⁻ p in Prod.swap ⁻¹' (Prod.fst ⁻¹' A), η (Prod.swap p).1 B ∂P :=
        setLIntegral_map (measurable_fst hA) ((η.measurable_coe hB).comp measurable_fst) measurable_swap
      exact hswap_int
    rw [hlhs, hrhs] at h1
    exact h1
  exact ⟨P, hPprob, hPfst, hPsnd, hGivenR, hGivenL⟩

/-! ### Conditioning a tilted pair measure -/

/-- Conditioning a normalized tilted pair measure `normalize (weight P (f ∘ snd))` on `Prod.fst`
yields the normalized tilted conditional kernel. -/
theorem given_normalize_weight_pair {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {K : X → Measure Y} (hG : Given P Prod.fst Prod.snd K)
    {f : Y → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hfI : Integrable (fun p : X × Y => f p.2) P)
    (hfpos : 0 < ∫ p, f p.2 ∂P) :
    let P' := normalize (weight P (fun p : X × Y => f p.2))
    let Z : X → ℝ := fun x => ∫ y, f y ∂K x
    IsProbabilityMeasure P' ∧
    (∀ᵐ x ∂P.map Prod.fst, Integrable f (K x)) ∧
    P'.map Prod.fst = normalize (weight (P.map Prod.fst) Z) ∧
    (∀ᵐ x ∂P'.map Prod.fst, 0 < Z x ∧ Integrable f (K x)) ∧
    Given P' Prod.fst Prod.snd (fun x => normalize (weight (K x) f)) := by
  intro P' Z
  obtain ⟨κ, hκ, hκK, hPlaw⟩ := N1_1.map_pair_eq_compProd hG
  letI := hκ
  have hP_eq : P = (P.map Prod.fst) ⊗ₘ κ := by
    have hmap_id : P.map (fun p : X × Y => (p.1, p.2)) = P := Measure.map_id
    simpa only [hmap_id] using hPlaw
  have hf_enn : Measurable fun p : X × Y => ENNReal.ofReal (f p.2) :=
    (hf.comp measurable_snd).ennreal_ofReal
  have hf_y_enn : Measurable fun y : Y => ENNReal.ofReal (f y) :=
    hf.ennreal_ofReal
  -- Tonelli for `weight P (f ∘ snd)` on rectangles `A ×ˢ B`.
  have hrect_w : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      weight P (fun p : X × Y => f p.2) (A ×ˢ B) =
        ∫⁻ x in A, weight (κ x) f B ∂P.map Prod.fst := by
    intro A B hA hB
    unfold weight
    rw [withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB), hP_eq,
      Measure.lintegral_compProd (hf_enn.indicator (hA.prod hB)), ← lintegral_indicator hA]
    rw [show (P.map Prod.fst ⊗ₘ κ).map Prod.fst = P.map Prod.fst from Measure.fst_compProd _ κ]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, withDensity_apply _ hB, ← lintegral_indicator hB]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ B
      · simp [hx, hy]
      · simp [hx, hy]
    · rw [indicator_of_notMem hx]
      have h0 : ∀ y, (A ×ˢ B).indicator (fun p : X × Y => ENNReal.ofReal (f p.2)) (x, y) = 0 :=
        fun y => indicator_of_notMem (fun h => hx h.1) _
      simp [h0]
  -- Total mass of `weight P (f ∘ snd)` is finite and positive.
  have htot_eq : weight P (fun p : X × Y => f p.2) univ = ENNReal.ofReal (∫ p, f p.2 ∂P) := by
    unfold weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfI (ae_of_all _ fun p => hf0 p.2)]
  have htot_pos : 0 < weight P (fun p : X × Y => f p.2) univ := by
    rw [htot_eq]; exact ENNReal.ofReal_pos.2 hfpos
  have htot_ne_top : weight P (fun p : X × Y => f p.2) univ ≠ ⊤ := by
    rw [htot_eq]; exact ENNReal.ofReal_ne_top
  haveI hP'prob : IsProbabilityMeasure P' := by
    refine ⟨?_⟩
    show ((weight P (fun p : X × Y => f p.2) univ)⁻¹ • weight P (fun p : X × Y => f p.2)) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel htot_pos.ne' htot_ne_top]
  -- `f` is integrable under `κ x` (hence `K x`) for `P.map fst`-a.e. `x`.
  have hκ_int_lt : ∀ᵐ x ∂P.map Prod.fst, ∫⁻ y, ENNReal.ofReal (f y) ∂κ x < ⊤ := by
    have hfin : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (f y) ∂κ x) ∂P.map Prod.fst < ⊤ := by
      have h1 := hrect_w univ univ MeasurableSet.univ MeasurableSet.univ
      rw [univ_prod_univ, Measure.restrict_univ] at h1
      have h2 : ∀ x, weight (κ x) f univ = ∫⁻ y, ENNReal.ofReal (f y) ∂κ x := fun x => by
        unfold weight; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simp_rw [h2] at h1
      rw [← h1]
      exact htot_ne_top.lt_top
    exact ae_lt_top (Measurable.lintegral_kernel_prod_right' (f := fun p : X × Y => ENNReal.ofReal (f p.2))
      hf_enn) hfin.ne
  have hK_int : ∀ᵐ x ∂P.map Prod.fst, Integrable f (K x) := by
    filter_upwards [hκ_int_lt, hκK] with x hx hkx
    rw [← hkx]
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    have : ∀ y, ‖f y‖ₑ = ENNReal.ofReal (f y) := fun y => Real.enorm_eq_ofReal (hf0 y)
    simpa [HasFiniteIntegral, this] using hx
  -- Identify `weight (κ x) f univ = ENNReal.ofReal (Z x)` a.e.
  have hZ_eq : ∀ᵐ x ∂P.map Prod.fst, weight (κ x) f univ = ENNReal.ofReal (Z x) := by
    filter_upwards [hK_int, hκK] with x hxi hkx
    unfold weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hkx,
      ← ofReal_integral_eq_lintegral_ofReal hxi (ae_of_all _ hf0)]
  -- Marginal `P'.map fst = normalize (weight (P.map fst) Z)`.
  have hmap_w : (weight P (fun p : X × Y => f p.2)).map Prod.fst = weight (P.map Prod.fst) Z := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA,
      show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Y) from by ext p; simp,
      hrect_w A univ hA MeasurableSet.univ, weight, withDensity_apply _ hA]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hZ_eq] with x hx _; exact hx
  have hP'_fst : P'.map Prod.fst = normalize (weight (P.map Prod.fst) Z) := by
    show ((weight P (fun p : X × Y => f p.2) univ)⁻¹ • weight P (fun p : X × Y => f p.2)).map Prod.fst = _
    rw [Measure.map_smul _ measurable_fst.aemeasurable, hmap_w]
    unfold normalize
    congr 2
    rw [← hmap_w, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have hP'_ac : P'.map Prod.fst ≪ P.map Prod.fst := by
    rw [hP'_fst]
    unfold normalize weight
    exact (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  -- `Z x > 0` for `P'.map fst`-a.e. `x`.
  have hZ_pos : ∀ᵐ x ∂P'.map Prod.fst, 0 < Z x ∧ Integrable f (K x) := by
    have hZ0 : (P'.map Prod.fst) {x | Z x ≤ 0} = 0 := by
      rw [hP'_fst]
      unfold normalize weight
      rw [Measure.smul_apply, smul_eq_mul]
      have hZm : Measurable (fun x => (∫⁻ y, ENNReal.ofReal (f y) ∂κ x).toReal) :=
        (Measurable.lintegral_kernel_prod_right' (f := fun p : X × Y => ENNReal.ofReal (f p.2))
          hf_enn).ennreal_toReal
      have hZ_ae : Z =ᵐ[P.map Prod.fst] fun x => (∫⁻ y, ENNReal.ofReal (f y) ∂κ x).toReal := by
        filter_upwards [hZ_eq] with x hx
        have h1 : weight (κ x) f univ = ∫⁻ y, ENNReal.ofReal (f y) ∂κ x := by
          unfold weight; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        rw [h1] at hx
        have hZ0' : 0 ≤ Z x := integral_nonneg hf0
        rw [hx, ENNReal.toReal_ofReal hZ0']
      have hset_eq : {x | Z x ≤ 0} =ᵐ[P.map Prod.fst]
          {x | (∫⁻ y, ENNReal.ofReal (f y) ∂κ x).toReal ≤ 0} := by
        filter_upwards [hZ_ae] with x hx
        show (Z x ≤ 0) = _
        rw [hx]
      have hms : MeasurableSet {x | (∫⁻ y, ENNReal.ofReal (f y) ∂κ x).toReal ≤ 0} :=
        measurableSet_le hZm measurable_const
      have hw_ac : (P.map Prod.fst).withDensity (fun x => ENNReal.ofReal (Z x)) ≪ P.map Prod.fst :=
        withDensity_absolutelyContinuous _ _
      rw [measure_congr (hw_ac.ae_eq hset_eq), withDensity_apply _ hms]
      have h0 : ∫⁻ x in {x | (∫⁻ y, ENNReal.ofReal (f y) ∂κ x).toReal ≤ 0},
          ENNReal.ofReal (Z x) ∂P.map Prod.fst = 0 := by
        have hZ_enn_aem : AEMeasurable (fun x => ENNReal.ofReal (Z x)) ((P.map Prod.fst).restrict
            {x | (∫⁻ y, ENNReal.ofReal (f y) ∂κ x).toReal ≤ 0}) :=
          (ENNReal.measurable_ofReal.comp_aemeasurable (hZm.aemeasurable.congr hZ_ae.symm)).restrict
        rw [lintegral_eq_zero_iff' hZ_enn_aem]
        filter_upwards [ae_restrict_of_ae hZ_ae, ae_restrict_mem hms] with x hx hle
        rw [hx]
        exact ENNReal.ofReal_eq_zero.2 hle
      rw [h0, mul_zero]
    have hpos_ae : ∀ᵐ x ∂P'.map Prod.fst, 0 < Z x := by
      have := ae_iff.2 (show P'.map Prod.fst {x | ¬ 0 < Z x} = 0 by
        convert hZ0 using 2; ext x; exact not_lt)
      exact this
    exact hpos_ae.and (hP'_ac.ae_le hK_int)
  -- Construct measurable Markov version of `fun x => normalize (weight (κ x) f)` to get `Given`.
  have hmeas_norm : Measurable fun x : X => normalize (weight (κ x) f) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    unfold normalize weight
    simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hB,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hm1 : Measurable fun x => ∫⁻ y in B, ENNReal.ofReal (f y) ∂κ x := by
      have : ∀ x, ∫⁻ y in B, ENNReal.ofReal (f y) ∂κ x =
          ∫⁻ y, B.indicator (fun y => ENNReal.ofReal (f y)) y ∂κ x :=
        fun x => (lintegral_indicator hB _).symm
      simp_rw [this]
      exact Measurable.lintegral_kernel_prod_right'
        (f := fun p : X × Y => B.indicator (fun y => ENNReal.ofReal (f y)) p.2)
        ((hf_y_enn.indicator hB).comp measurable_snd)
    have hm2 : Measurable fun x => ∫⁻ y, ENNReal.ofReal (f y) ∂κ x :=
      Measurable.lintegral_kernel_prod_right' (f := fun p : X × Y => ENNReal.ofReal (f p.2)) hf_enn
    exact (hm2.inv).mul hm1
  have hKaem : AEMeasurable (fun x => normalize (weight (K x) f)) (P'.map Prod.fst) :=
    hmeas_norm.aemeasurable.congr (Filter.Eventually.mono (hP'_ac.ae_le hκK) fun _ h => by dsimp only; rw [h])
  have hKprob : ∀ᵐ x ∂P'.map Prod.fst, IsProbabilityMeasure (normalize (weight (K x) f)) := by
    filter_upwards [hZ_pos, hP'_ac.ae_le hκK, hP'_ac.ae_le hZ_eq] with x ⟨hpos, _⟩ hkx hze
    refine ⟨?_⟩
    unfold normalize
    rw [Measure.smul_apply, smul_eq_mul, ← hkx, hze]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top
  have hGiven : Given P' Prod.fst Prod.snd (fun x => normalize (weight (K x) f)) := by
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, hKaem, hKprob, ?_⟩
    intro A B hA hB
    have hset : {p : X × Y | p.1 ∈ A ∧ p.2 ∈ B} = A ×ˢ B := rfl
    rw [hset]
    -- Compute LHS: `P' (A ×ˢ B) = tot⁻¹ * ∫⁻ x in A, weight (κ x) f B ∂(P.map fst)`.
    have hlhs : P' (A ×ˢ B) = (weight P (fun p : X × Y => f p.2) univ)⁻¹ *
        ∫⁻ x in A, weight (κ x) f B ∂P.map Prod.fst := by
      show ((weight P (fun p : X × Y => f p.2) univ)⁻¹ • weight P (fun p : X × Y => f p.2)) (A ×ˢ B) = _
      rw [Measure.smul_apply, smul_eq_mul, hrect_w A B hA hB]
    -- Compute RHS via `setLIntegral_map` and `P'.map fst = tot⁻¹ • weight (P.map fst) Z`.
    have hrhs : ∫⁻ p in Prod.fst ⁻¹' A, normalize (weight (K p.1) f) B ∂P' =
        ∫⁻ x in A, normalize (weight (κ x) f) B ∂P'.map Prod.fst := by
      have h1 : ∫⁻ p in Prod.fst ⁻¹' A, normalize (weight (κ p.1) f) B ∂P' =
          ∫⁻ x in A, normalize (weight (κ x) f) B ∂P'.map Prod.fst :=
        (setLIntegral_map hA ((Measure.measurable_coe hB).comp hmeas_norm) measurable_fst).symm
      rw [← h1]
      refine setLIntegral_congr_fun_ae (measurable_fst hA) ?_
      have h := ae_of_ae_map (p := fun x => κ x = K x) measurable_fst.aemeasurable (hP'_ac.ae_le hκK)
      filter_upwards [h] with p hp _
      rw [hp]
    rw [hlhs, hrhs, hP'_fst]
    unfold normalize
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    have htot_m : weight (P.map Prod.fst) Z univ = weight P (fun p : X × Y => f p.2) univ := by
      rw [← hmap_w, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    rw [htot_m]
    congr 1
    -- Finally `∫⁻ x in A, (weight (κ x) f univ)⁻¹ * weight (κ x) f B ∂(weight (P.map fst) Z)`
    -- equals `∫⁻ x in A, weight (κ x) f B ∂(P.map fst)`.
    have hm_normB : Measurable fun x => (weight (κ x) f univ)⁻¹ * weight (κ x) f B := by
      change Measurable ((fun μ : Measure Y => μ B) ∘ fun x => ((weight (κ x) f univ)⁻¹ • weight (κ x) f))
      exact (Measure.measurable_coe hB).comp hmeas_norm
    have hZ_meas : AEMeasurable (fun x => ENNReal.ofReal (Z x)) (P.map Prod.fst) :=
      (Measurable.lintegral_kernel_prod_right' (f := fun p : X × Y => ENNReal.ofReal (f p.2))
        hf_enn).aemeasurable.congr (hZ_eq.mono fun x hx => by
          have : weight (κ x) f univ = ∫⁻ y, ENNReal.ofReal (f y) ∂κ x := by
            unfold weight; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          exact this.symm.trans hx)
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [weight, restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul₀' hZ_meas.restrict hm_normB.aemeasurable]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hZ_eq, hκ_int_lt] with x hze hlt _
    simp only [Pi.mul_apply]
    rw [← hze]
    by_cases h0 : weight (κ x) f univ = 0
    · have hB0 : weight (κ x) f B = 0 :=
        le_antisymm (h0 ▸ measure_mono (subset_univ B)) (zero_le)
      simp [h0, hB0]
    · have htop : weight (κ x) f univ ≠ ⊤ := by
        unfold weight; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hlt.ne
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]
  exact ⟨hP'prob, hK_int, hP'_fst, hZ_pos, hGiven⟩

/-! ### Pushing a tilted measure forward by a map when the density factors through the map -/

/-- If `ν = normalize (weight μ (g ∘ T))` and `T` is measurable, then `ν.map T = normalize (weight (μ.map T) g)`
and `∫ g ∂(μ.map T) = ∫ g ∘ T ∂μ`. -/
theorem isTilt_map_factor {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ν μ : Measure X} {T : X → Y} (hT : Measurable T)
    {g : Y → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hTilt : IsTilt ν μ (fun x => g (T x))) :
    IsTilt (ν.map T) (μ.map T) g ∧ (∫ y, g y ∂μ.map T) = ∫ x, g (T x) ∂μ := by
  obtain ⟨hI, -, hpos, hν⟩ := hTilt
  have hIg : Integrable g (μ.map T) :=
    (integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable).2 hI
  have hint : (∫ y, g y ∂μ.map T) = ∫ x, g (T x) ∂μ :=
    integral_map hT.aemeasurable hg.aestronglyMeasurable
  refine ⟨⟨hIg, ae_of_all _ hg0, hint.symm ▸ hpos, ?_⟩, hint⟩
  rw [hν]
  unfold normalize weight
  rw [Measure.map_smul _ hT.aemeasurable]
  have hwd : (μ.withDensity (fun x => ENNReal.ofReal (g (T x)))).map T =
      (μ.map T).withDensity (fun y => ENNReal.ofReal (g y)) := by
    ext s hs
    rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
      setLIntegral_map hs hg.ennreal_ofReal hT]
  rw [hwd]
  congr 2
  rw [← hwd, Measure.map_apply hT MeasurableSet.univ, preimage_univ]

/-- Tilting one coordinate `i0` of an independent product measure `Measure.infinitePi L`
tilts the whole product measure by the density at coordinate `i0`. -/
theorem infinitePi_withDensity_coord {ι : Type} [Countable ι] {X : Type} [MeasurableSpace X]
    (L : ι → Measure X) [∀ i, IsProbabilityMeasure (L i)] (i0 : ι)
    {g : X → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgI : Integrable g (L i0)) (hgpos : 0 < ∫ x, g x ∂L i0) :
    let ν0 := normalize (weight (L i0) g)
    IsTilt (Measure.infinitePi (Function.update L i0 ν0)) (Measure.infinitePi L)
      (fun Y : ι → X => g (Y i0)) ∧
    (∫ Y, g (Y i0) ∂Measure.infinitePi L) = ∫ x, g x ∂L i0 := by
  intro ν0
  have hν0_prob : IsProbabilityMeasure ν0 := by
    refine ⟨?_⟩
    unfold ν0 normalize weight
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ hg0)]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hgpos).ne' ENNReal.ofReal_ne_top
  haveI : ∀ i, IsProbabilityMeasure (Function.update L i0 ν0 i) := fun i => by
    by_cases h : i = i0
    · subst h; simpa using hν0_prob
    · simp [Function.update_of_ne h]; infer_instance
  have hmeval : Measurable (fun Y : ι → X => Y i0) := measurable_pi_apply i0
  have heval_map : (Measure.infinitePi L).map (fun Y : ι → X => Y i0) = L i0 :=
    Measure.infinitePi_map_eval L i0
  have hI_prod : Integrable (fun Y : ι → X => g (Y i0)) (Measure.infinitePi L) := by
    have h1 : Integrable g ((Measure.infinitePi L).map (fun Y : ι → X => Y i0)) := by
      rwa [heval_map]
    exact (integrable_map_measure hg.aestronglyMeasurable hmeval.aemeasurable).1 h1
  have hint_eq : (∫ Y, g (Y i0) ∂Measure.infinitePi L) = ∫ x, g x ∂L i0 := by
    rw [← heval_map, integral_map hmeval.aemeasurable hg.aestronglyMeasurable]
  refine ⟨⟨hI_prod, ae_of_all _ fun Y => hg0 (Y i0), hint_eq.symm ▸ hgpos, ?_⟩, hint_eq⟩
  -- Prove equality of probability measures on cylinder sets `Set.univ.pi S` (finite support `s`).
  have htot : weight (Measure.infinitePi L) (fun Y : ι → X => g (Y i0)) univ =
      weight (L i0) g univ := by
    unfold weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← heval_map, lintegral_map hg.ennreal_ofReal hmeval]
  symm
  refine Measure.eq_infinitePi (μ := Function.update L i0 ν0) fun s S hS => ?_
  -- Expand on finite rectangle `s.pi S`; split on whether `i0 ∈ s`.
  by_cases hi0 : i0 ∈ s
  · -- Separate `i0` from `s.erase i0`.
    have hrec : (s : Set ι).pi S =
        (fun Y : ι → X => (Y i0, fun j : ↥(s.erase i0) => Y j.1)) ⁻¹'
          (S i0 ×ˢ Set.univ.pi (fun j : ↥(s.erase i0) => S j.1)) := by
      ext Y
      simp only [Set.mem_pi, Finset.mem_coe, mem_preimage, mem_prod, mem_univ, forall_true_left,
        Subtype.forall, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨h i0 hi0, fun j hj => h j hj.2⟩
      · rintro ⟨h1, h2⟩ i hi
        by_cases he : i = i0
        · exact he ▸ h1
        · exact h2 i ⟨he, hi⟩
    let φ : (ι → X) → X × (↥(s.erase i0) → X) := fun Y => (Y i0, fun j => Y j.1)
    have hφ : Measurable φ :=
      hmeval.prodMk (measurable_pi_iff.2 fun j : ↥(s.erase i0) => measurable_pi_apply j.1)
    -- Independence of coordinate `i0` and the remaining coordinates `s.erase i0` under `infinitePi L`.
    have hind : (Measure.infinitePi L).map φ =
        (L i0).prod (Measure.pi fun j : ↥(s.erase i0) => L j.1) := by
      apply Measure.ext_prod
      intro U V hU hV
      rw [Measure.prod_prod]
      -- Fix `U` and check equality as measures in `V` using `Measure.pi_eq`!
      have hfix : ∀ T : ∀ j : ↥(s.erase i0), Set X, (∀ j, MeasurableSet (T j)) →
          ((Measure.infinitePi L).map φ) (U ×ˢ Set.univ.pi T) = L i0 U * ∏ j : ↥(s.erase i0), L j.1 (T j) := by
        intro T hT
        rw [Measure.map_apply hφ (hU.prod (MeasurableSet.univ_pi hT))]
        have hpre : φ ⁻¹' (U ×ˢ Set.univ.pi T) =
            (s : Set ι).pi (fun i => if h : i = i0 then U else if h' : i ∈ s.erase i0 then T ⟨i, h'⟩ else univ) := by
          ext Y
          simp only [φ, mem_preimage, mem_prod, Set.mem_pi, Finset.mem_coe]
          constructor
          · rintro ⟨h1, h2⟩ i hi
            by_cases he : i = i0
            · simp [he, h1]
            · have hm : i ∈ s.erase i0 := Finset.mem_erase.2 ⟨he, hi⟩
              simp [he, hm, h2 ⟨i, hm⟩]
          · intro h
            refine ⟨by simpa using h i0 hi0, fun j => ?_⟩
            have := h j.1 (Finset.mem_of_mem_erase j.2)
            simpa [Finset.ne_of_mem_erase j.2, j.2] using this
        rw [hpre, Measure.infinitePi_pi _ (fun i hi => by
          by_cases he : i = i0
          · simp [he, hU]
          · have hm : i ∈ s.erase i0 := Finset.mem_erase.2 ⟨he, hi⟩
            simp [he, hm, hT ⟨i, hm⟩]),
          ← Finset.mul_prod_erase s _ hi0]
        simp only [↓reduceDIte]
        congr 1
        rw [← Finset.prod_coe_sort (s.erase i0)]
        refine Finset.prod_congr rfl fun j _ => by simp [Finset.ne_of_mem_erase j.2, j.2]
      let μ1 : Measure (↥(s.erase i0) → X) := (((Measure.infinitePi L).map φ).restrict (U ×ˢ univ)).map Prod.snd
      have hμ1_eq : μ1 = L i0 U • Measure.pi (fun j : ↥(s.erase i0) => L j.1) := by
        have hfin : IsFiniteMeasure μ1 := by
          refine ⟨?_⟩
          dsimp only [μ1]
          rw [Measure.map_apply measurable_snd MeasurableSet.univ,
            Measure.restrict_apply (measurable_snd MeasurableSet.univ)]
          exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)
        refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
        · rintro _ ⟨T, hT, rfl⟩
          have hTm : ∀ j, MeasurableSet (T j) := fun j => hT j (mem_univ j)
          rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
          dsimp only [μ1]
          rw [Measure.map_apply measurable_snd (MeasurableSet.univ_pi hTm),
            Measure.restrict_apply (measurable_snd (MeasurableSet.univ_pi hTm))]
          have hinter : (Prod.snd ⁻¹' Set.univ.pi T) ∩ (U ×ˢ univ) = U ×ˢ Set.univ.pi T := by
            ext p; simp [and_comm]
          rw [hinter]; exact hfix T hTm
        · dsimp only [μ1]
          rw [Measure.map_apply measurable_snd MeasurableSet.univ,
            Measure.restrict_apply (measurable_snd MeasurableSet.univ)]
          have hinter : (Prod.snd ⁻¹' (univ : Set (↥(s.erase i0) → X))) ∩ (U ×ˢ univ) = U ×ˢ Set.univ.pi (fun _ => univ) := by
            ext p; simp
          rw [hinter, hfix (fun _ => univ) (fun _ => MeasurableSet.univ), Measure.smul_apply, smul_eq_mul,
            measure_univ, mul_one]
          simp [measure_univ]
      have hV_eq := congrArg (fun m : Measure (↥(s.erase i0) → X) => m V) hμ1_eq
      rw [Measure.smul_apply, smul_eq_mul] at hV_eq
      rw [← hV_eq]
      dsimp only [μ1]
      rw [Measure.map_apply measurable_snd hV, Measure.restrict_apply (measurable_snd hV)]
      congr 1; ext p; simp [and_comm]
    let B2 : Set (↥(s.erase i0) → X) := Set.univ.pi (fun j : ↥(s.erase i0) => S j.1)
    have hB2 : MeasurableSet B2 := MeasurableSet.univ_pi fun j => hS j.1
    unfold normalize
    rw [Measure.smul_apply, smul_eq_mul, htot]
    unfold weight
    rw [withDensity_apply _ (MeasurableSet.pi s.countable_toSet fun i _ => hS i), hrec]
    have hl : ∫⁻ Y in φ ⁻¹' (S i0 ×ˢ B2), ENNReal.ofReal (g (Y i0)) ∂Measure.infinitePi L =
        ∫⁻ p in S i0 ×ˢ B2, ENNReal.ofReal (g p.1) ∂(Measure.infinitePi L).map φ :=
      (setLIntegral_map ((hS i0).prod hB2) (hg.comp measurable_fst).ennreal_ofReal hφ).symm
    rw [hl, hind, ← Measure.prod_restrict,
      lintegral_prod (fun p : X × (↥(s.erase i0) → X) => ENNReal.ofReal (g p.1))
        (hg.comp measurable_fst).ennreal_ofReal.aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ hg.ennreal_ofReal, ← mul_assoc,
      Measure.pi_pi]
    have h1 : (((L i0).withDensity fun x => ENNReal.ofReal (g x)) univ)⁻¹ *
        ∫⁻ x in S i0, ENNReal.ofReal (g x) ∂L i0 = ν0 (S i0) := by
      unfold ν0 normalize weight
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ (hS i0)]
    rw [h1, ← Finset.mul_prod_erase s _ hi0, Function.update_self]
    congr 1
    rw [← Finset.prod_coe_sort (s.erase i0)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase j.2)]
  · -- `i0 ∉ s`: `Y i0` is independent of `(Y j)_{j ∈ s}`, so the integral factors and normalizer cancels!
    let φ : (ι → X) → X × (↥s → X) := fun Y => (Y i0, fun j => Y j.1)
    have hφ : Measurable φ :=
      hmeval.prodMk (measurable_pi_iff.2 fun j : ↥s => measurable_pi_apply j.1)
    have hind : (Measure.infinitePi L).map φ = (L i0).prod (Measure.pi fun j : ↥s => L j.1) := by
      apply Measure.ext_prod
      intro U V hU hV
      rw [Measure.prod_prod]
      have hfix : ∀ T : ∀ j : ↥s, Set X, (∀ j, MeasurableSet (T j)) →
          ((Measure.infinitePi L).map φ) (U ×ˢ Set.univ.pi T) = L i0 U * ∏ j : ↥s, L j.1 (T j) := by
        intro T hT
        rw [Measure.map_apply hφ (hU.prod (MeasurableSet.univ_pi hT))]
        have hpre : φ ⁻¹' (U ×ˢ Set.univ.pi T) =
            ((insert i0 s : Finset ι) : Set ι).pi (fun i => if h : i = i0 then U else if h' : i ∈ s then T ⟨i, h'⟩ else univ) := by
          ext Y
          simp only [φ, mem_preimage, mem_prod, mem_univ_pi, Set.mem_pi, Finset.mem_coe, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩ i hi
            rcases hi with rfl | hi
            · simp [h1]
            · have hne : i ≠ i0 := fun h => hi0 (h ▸ hi)
              simp [hne, hi, h2 ⟨i, hi⟩]
          · intro h
            refine ⟨by simpa using h i0 (Or.inl rfl), fun j => ?_⟩
            have hne : j.1 ≠ i0 := fun h => hi0 (h ▸ j.2)
            have := h j.1 (Or.inr j.2)
            simpa [hne, j.2] using this
        rw [hpre, Measure.infinitePi_pi _ (fun i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hms
          · simp [hU]
          · have hne : i ≠ i0 := fun h => hi0 (h ▸ hms)
            simp [hne, hms, hT ⟨i, hms⟩]),
          Finset.prod_insert hi0]
        simp only [↓reduceDIte]
        congr 1
        rw [← Finset.prod_coe_sort s]
        refine Finset.prod_congr rfl fun j _ => by
          have hne : j.1 ≠ i0 := fun h => hi0 (h ▸ j.2)
          simp [hne, j.2]
      let μ1 : Measure (↥s → X) := (((Measure.infinitePi L).map φ).restrict (U ×ˢ univ)).map Prod.snd
      have hμ1_eq : μ1 = L i0 U • Measure.pi (fun j : ↥s => L j.1) := by
        have hfin : IsFiniteMeasure μ1 := by
          refine ⟨?_⟩
          dsimp only [μ1]
          rw [Measure.map_apply measurable_snd MeasurableSet.univ,
            Measure.restrict_apply (measurable_snd MeasurableSet.univ)]
          exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)
        refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
        · rintro _ ⟨T, hT, rfl⟩
          have hTm : ∀ j, MeasurableSet (T j) := fun j => hT j (mem_univ j)
          rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
          dsimp only [μ1]
          rw [Measure.map_apply measurable_snd (MeasurableSet.univ_pi hTm),
            Measure.restrict_apply (measurable_snd (MeasurableSet.univ_pi hTm))]
          have hinter : (Prod.snd ⁻¹' Set.univ.pi T) ∩ (U ×ˢ univ) = U ×ˢ Set.univ.pi T := by
            ext p; simp [and_comm]
          rw [hinter]; exact hfix T hTm
        · dsimp only [μ1]
          rw [Measure.map_apply measurable_snd MeasurableSet.univ,
            Measure.restrict_apply (measurable_snd MeasurableSet.univ)]
          have hinter : (Prod.snd ⁻¹' (univ : Set (↥s → X))) ∩ (U ×ˢ univ) = U ×ˢ Set.univ.pi (fun _ => univ) := by
            ext p; simp
          rw [hinter, hfix (fun _ => univ) (fun _ => MeasurableSet.univ), Measure.smul_apply, smul_eq_mul,
            measure_univ, mul_one]
          simp [measure_univ]
      have hV_eq := congrArg (fun m : Measure (↥s → X) => m V) hμ1_eq
      rw [Measure.smul_apply, smul_eq_mul] at hV_eq
      rw [← hV_eq]
      dsimp only [μ1]
      rw [Measure.map_apply measurable_snd hV, Measure.restrict_apply (measurable_snd hV)]
      congr 1; ext p; simp [and_comm]
    let B2 : Set (↥s → X) := Set.univ.pi (fun j : ↥s => S j.1)
    have hB2 : MeasurableSet B2 := MeasurableSet.univ_pi fun j => hS j.1
    have hrec : (s : Set ι).pi S = φ ⁻¹' (univ ×ˢ B2) := by
      ext Y
      simp only [Set.mem_pi, Finset.mem_coe, mem_preimage, mem_prod, mem_univ, true_and, B2,
        Subtype.forall]
      exact ⟨fun h i hi _ => h i hi, fun h i hi => h i hi trivial⟩
    unfold normalize
    rw [Measure.smul_apply, smul_eq_mul, htot]
    unfold weight
    rw [withDensity_apply _ (MeasurableSet.pi s.countable_toSet fun i _ => hS i), hrec]
    have hl : ∫⁻ Y in φ ⁻¹' (univ ×ˢ B2), ENNReal.ofReal (g (Y i0)) ∂Measure.infinitePi L =
        ∫⁻ p in univ ×ˢ B2, ENNReal.ofReal (g p.1) ∂(Measure.infinitePi L).map φ :=
      (setLIntegral_map (MeasurableSet.univ.prod hB2)
        (hg.comp measurable_fst).ennreal_ofReal hφ).symm
    rw [hl, hind, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod (fun p : X × (↥s → X) => ENNReal.ofReal (g p.1))
        (hg.comp measurable_fst).ennreal_ofReal.aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ hg.ennreal_ofReal, ← mul_assoc,
      Measure.pi_pi]
    have h1 : (((L i0).withDensity fun x => ENNReal.ofReal (g x)) univ)⁻¹ *
        ∫⁻ x, ENNReal.ofReal (g x) ∂L i0 = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ hg0)]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hgpos).ne' ENNReal.ofReal_ne_top
    rw [h1, one_mul, ← Finset.prod_coe_sort s]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem j.2 hi0)]

end IGBlueprint.Lib.N6_5
