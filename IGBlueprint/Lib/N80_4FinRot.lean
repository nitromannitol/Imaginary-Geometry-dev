import IGBlueprint.Lib.N80_4FinChn
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas

/-!
# Node 80.4: the reduction to the named pieces

Taken over from the other group (`proposals/open-pieces/80.4/Root80_4.lean`); text and names unchanged.
-/

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-! ## The root -/

theorem n80_4_of (h79 : N79_1) (h801 : N80_1) (h802 : N80_2) (h803 : N80_3) (hEnt : Entrance)
    (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p)
    (hLaw : LawCode p) (hExt : LawCode p → FieldExtension p) (hEdge : EdgeAngleBorel) (hGau : GaussianProb p) :
    ∃ s₀ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₀ ≤ s 0 →
      selectedTransitions p M s μ →
      ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
        ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
          gaussianSteps p s ζ (R.map Prod.fst) := by
  have : StandardBorelSpace AnnularCut := cut_standard
  have : StandardBorelSpace OuterObservation := outer_standard
  obtain ⟨c1, s1, -, hfill⟩ := (h801 p hp M hM hm).1
  have h802' := h802 p hp M hM hm (1/2) ⟨by norm_num, by norm_num⟩
  obtain ⟨s2, -, h2⟩ := h802'
  obtain ⟨s3, h3⟩ := h803 p hp M hM hm
  have hne : Nonempty (Measure AnnularCut) := ⟨0⟩
  obtain ⟨c0, hc0⟩ := level_bound (Classical.ofNonempty : Measure AnnularCut)
  refine ⟨max (max (max s1 (s2+1)) (max s3 (max (Real.log 16 + 1) 1))) c0, fun s μ hs0 hsel => ?_⟩
  obtain ⟨hsmono, hstop, hμ, htrans⟩ := hsel
  simp only [max_le_iff] at hs0
  obtain ⟨⟨⟨hs1, hs2⟩, hs3, hs4, hs5⟩, hsc⟩ := hs0
  have hle : ∀ n, s 0 ≤ s n := fun n => hsmono.monotone (Nat.zero_le n)
  have hspos : ∀ n, 0 < s n := fun n => lt_of_lt_of_le one_pos (hs5.trans (hle n))
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hμ n).1
  have hμae : ∀ n, ∀ᵐ I ∂μ n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n ∧
      0 < I.successProbability p ∧
      ∀ i < n, ∀ᵐ J ∂I.growthLaw p (s i), J.marked ∧ J.separated := fun n => (hμ n).2
  have hmatched : ∀ I : AnnularCut, I.outer = M → I.outer.matched p := fun I h => h ▸ hm
  -- growth measurability
  obtain ⟨I₀, h₀⟩ := (hμae 0).exists
  have hgm : AnnularCut.growthMeasurable p :=
    (h79 p I₀ hp h₀.1 h₀.2.1 (hmatched _ h₀.2.2.1)).2.2.2.2.2.2.1
  have meas : ∀ (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (c : ℝ), 0 < c →
      (∀ᵐ I ∂lam', I.marked ∧ I.separated ∧ I.outer = M ∧ c < I.modulus) →
      AEMeasurable (fun I => I.growthLaw p c) lam' ∧
        AEMeasurable (fun I => I.successProbability p) lam' := by
    intro lam' _ c hc hae
    have he : MeasurableEmbedding (fun I : AnnularCut => (I, c)) := measurableEmbedding_prod_mk_right c
    have h1 := hgm (lam'.map (fun I => (I, c))) inferInstance (by
      rw [he.ae_map_iff]
      filter_upwards [hae] with I hI
      exact ⟨hI.1, hI.2.1, hmatched _ hI.2.2.1, hc, hI.2.2.2⟩)
    exact ⟨he.aemeasurable_map_iff.1 h1.1, he.aemeasurable_map_iff.1 h1.2⟩
  have gauss : ∀ (lam' : Measure AnnularCut) [IsFiniteMeasure lam'],
      (∀ᵐ I ∂lam', I.marked ∧ I.separated ∧ I.outer = M) →
      ∀ᵐ I ∂lam', IsProbabilityMeasure (I.gaussian p) := fun lam' _ hae =>
    hGau lam' inferInstance (hae.mono fun I h => ⟨h.1, h.2.1, hmatched _ h.2.2⟩)
  have hμg : ∀ n, ∀ᵐ I ∂μ n, IsProbabilityMeasure (I.gaussian p) := fun n =>
    gauss (μ n) ((hμae n).mono fun I h => ⟨h.1, h.2.1, h.2.2.1⟩)
  have hHμ : ∀ n, AEMeasurable (fun I => I.successProbability p) (μ n) := by
    intro n
    refine (meas (μ n) (s n/2) (half_pos (hspos n)) ((hμae n).mono fun I h => ?_)).2
    exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; exact half_lt_self (hspos n)⟩
  have hKμ : ∀ i n, i < n → AEMeasurable (fun I => I.growthLaw p (s i)) (μ n) := by
    intro i n hin
    refine (meas (μ n) (s i) (hspos i) ((hμae n).mono fun I h => ?_)).1
    exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; exact hsmono hin⟩
  have hHle : ∀ n, ∀ᵐ I ∂μ n, I.successProbability p ≤ 1 := by
    intro n
    filter_upwards [hμg n] with I hI
    unfold AnnularCut.successProbability
    exact prob_le_one
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ → Measure AnnularCut, ν = fun n => removeSelection p (μ n) := ⟨_, rfl⟩
  have hνd : ∀ n, ν n = (μ n).withDensity (fun I => (I.successProbability p)⁻¹) := fun n => by
    rw [hν]; rfl
  have hνμ : ∀ n, ν n ≪ μ n := fun n => by
    rw [hνd]; exact withDensity_absolutelyContinuous _ _
  have hμν : ∀ n, μ n ≪ ν n := by
    intro n
    rw [hνd]
    refine withDensity_absolutelyContinuous' (hHμ n).inv ?_
    filter_upwards [hHle n] with I hI
    exact ENNReal.inv_ne_zero.2 (hI.trans_lt ENNReal.one_lt_top).ne
  have hνσ : ∀ n, SigmaFinite (ν n) := by
    intro n
    rw [hνd]
    refine SigmaFinite.withDensity_of_ne_top ?_
    filter_upwards [hμae n] with I hI
    exact ENNReal.inv_ne_top.2 hI.2.2.2.2.1.ne'
  have lint_ν : ∀ n (g : AnnularCut → ℝ≥0∞), AEMeasurable g (μ n) →
      ∫⁻ I, g I ∂ν n = ∫⁻ I, (I.successProbability p)⁻¹ * g I ∂μ n := by
    intro n g hg
    have hHi : AEMeasurable (fun I => (I.successProbability p)⁻¹) (μ n) := (hHμ n).inv
    rw [hνd, lintegral_withDensity_eq_lintegral_mul₀ hHi hg]
    rfl
  -- the cuts grown from a cut of level n
  have hG : ∀ n, ∀ᵐ I ∂μ n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub := by
    intro n
    filter_upwards [hμae n, hμg n] with I hI hIg i hin
    have hsi : s i ∈ Ioo 0 I.modulus := ⟨hspos i, by rw [hI.2.2.2.1]; exact hsmono hin⟩
    have hgr := ((h79 p I hp hI.1 hI.2.1 (hmatched _ hI.2.2.1)).2.2.2.2.2.2.2 (s i) hsi).1
    have hprob : IsProbabilityMeasure (I.growthLaw p (s i)) :=
      (Measure.isProbabilityMeasure_map_iff hgr.1).2 hIg
    refine ⟨hprob, ?_⟩
    have hS : MeasurableSet {J : AnnularCut | J.outer = M ∧ J.modulus = s i ∧ I.stub.StrictPrefix J.stub} := by
      refine (cut_outer (measurableSet_singleton M)).inter
        ((cut_modulus (measurableSet_singleton (s i))).inter ?_)
      exact (measurable_const.prodMk cut_stub :
        Measurable (fun J : AnnularCut => (I.stub, J.stub))) measurable_strictPrefix
    have h4 : ∀ᵐ J ∂I.growthLaw p (s i),
        J.outer = M ∧ J.modulus = s i ∧ I.stub.StrictPrefix J.stub := by
      unfold AnnularCut.growthLaw
      rw [ae_map_iff hgr.1 hS]
      filter_upwards [hgr.2.1] with h hh
      obtain ⟨A, -, hA⟩ := hh
      exact ⟨hA.1.trans hI.2.2.1, hA.2.2.1, hA.2.2.2.2.1⟩
    filter_upwards [h4, hI.2.2.2.2.2 i hin] with J hJ hJ'
    exact ⟨⟨hJ'.1, hJ'.2, hJ.1, hJ.2.1⟩, hJ.2.2⟩
  have hHpos : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → 0 < I.successProbability p :=
    fun I h1 h2 h3 => (h79 p I hp h1 h2 (hmatched _ h3)).2.2.1
  have hbindν : ∀ i n, i < n → ν i = (ν n).bind (fun I => I.growthLaw p (s i)) := by
    intro i n hin
    have htr := htrans i n hin
    have hK' : AEMeasurable (fun I : AnnularCut => (I.growthLaw p (s i)).withDensity
        (fun J => J.successProbability p / I.successProbability p)) (μ n) := by
      -- were this kernel not measurable, `μ i` would be the fixed value of `bind`, carried on another level
      by_contra hnk
      have : IsProbabilityMeasure (μ n) := hμp n
      have hfix : μ i = (Classical.ofNonempty : Measure AnnularCut) :=
        htr.trans (bind_fixed (μ n) _ (IsProbabilityMeasure.ne_zero _) hnk)
      have h1 : s i < c0 := hc0 (s i) (by rw [← hfix]; exact hμp i)
        (by rw [← hfix]; exact (hμae i).mono fun I h => h.2.2.2.1)
      exact absurd (hsc.trans (hle i)) (not_le.2 h1)
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hKν : AEMeasurable (fun I => I.growthLaw p (s i)) (ν n) := (hKμ i n hin).mono_ac (hνμ n)
    rw [Measure.lintegral_bind hKν hg.aemeasurable, lint_ν i g hg.aemeasurable,
      lint_ν n (fun I => ∫⁻ J, g J ∂I.growthLaw p (s i))
        ((Measure.measurable_lintegral hg).comp_aemeasurable (hKμ i n hin))]
    have hfm : AEMeasurable (fun J : AnnularCut => (J.successProbability p)⁻¹ * g J) (μ i) :=
      (hHμ i).inv.mul hg.aemeasurable
    have hfm' := hfm
    rw [htr] at hfm'
    conv_lhs => rw [htr]
    rw [Measure.lintegral_bind hK' hfm']
    refine lintegral_congr_ae ?_
    filter_upwards [hG n, hμae n] with I hI hIa
    obtain ⟨hprob, hJ⟩ := hI i hin
    have hJ3 : ∀ᵐ J ∂I.growthLaw p (s i), J.marked ∧ J.separated ∧ J.outer = M :=
      hJ.mono fun J h => ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩
    have hHK : AEMeasurable (fun J => J.successProbability p) (I.growthLaw p (s i)) := by
      refine (meas _ (s i/2) (half_pos (hspos i)) (hJ.mono fun J h => ?_)).2
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by rw [h.1.2.2.2]; exact half_lt_self (hspos i)⟩
    have hH0 : I.successProbability p ≠ 0 := hIa.2.2.2.2.1.ne'
    have hf1 : AEMeasurable (fun J => J.successProbability p / I.successProbability p)
        (I.growthLaw p (s i)) := hHK.div_const _
    have hg1 : AEMeasurable (fun J => (J.successProbability p)⁻¹ * g J) (I.growthLaw p (s i)) :=
      hHK.inv.mul hg.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hf1 hg1]
    rw [← lintegral_const_mul _ hg]
    refine lintegral_congr_ae ?_
    filter_upwards [hJ, gauss _ hJ3] with J hJJ hJg
    have h1 : J.successProbability p ≠ 0 := (hHpos J hJJ.1.1 hJJ.1.2.1 hJJ.1.2.2.1).ne'
    have h2 : J.successProbability p ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      unfold AnnularCut.successProbability
      exact prob_le_one
    simp only [Pi.mul_apply, div_eq_mul_inv]
    rw [mul_comm (J.successProbability p), mul_assoc, ← mul_assoc (J.successProbability p),
      ENNReal.mul_inv_cancel h1 h2, one_mul]
  have hsemi : ∀ i n, i+1 < n → ∀ᵐ I ∂μ n, I.growthLaw p (s i) =
      (I.growthLaw p (s (i+1))).bind (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    filter_upwards [hμae n, hμg n, hG n] with I hI hIg hIG
    have hmI := hmatched _ hI.2.2.1
    have hsi1 : s (i+1) ∈ Ioo 0 I.modulus := ⟨hspos _, by rw [hI.2.2.2.1]; exact hsmono hin⟩
    have hsi : s i ∈ Ioo 0 I.modulus :=
      ⟨hspos _, by rw [hI.2.2.2.1]; exact hsmono (by omega)⟩
    have hsii : s i < s (i+1) := hsmono (Nat.lt_succ_self i)
    have h791 := (h79 p I hp hI.1 hI.2.1 hmI).2.2.2.2.2.2.2
    obtain ⟨hprob, hJ⟩ := hIG (i+1) hin
    have hKi : AEMeasurable (fun J => J.growthLaw p (s i)) (I.growthLaw p (s (i+1))) := by
      refine (meas _ (s i) (hspos i) (hJ.mono fun J h => ?_)).1
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by rw [h.1.2.2.2]; exact hsii⟩
    ext B hB
    rw [Measure.bind_apply hB hKi]
    refine growth_semigroup p I (s (i+1)) (s i) (h791 _ hsi1).1 (h791 _ hsi).1 (h791 _ hsi1).2.1
      ⟨hspos i, hsii⟩ (hJ.mono fun J h => ⟨h.1.2.1, ?_⟩) B hB
    exact ((h79 p J hp h.1.1 h.1.2.1 (hmatched _ h.1.2.2.1)).2.2.2.2.2.2.2 (s i)
      ⟨hspos i, by rw [h.1.2.2.2]; exact hsii⟩).1
  have hGν : ∀ n, ∀ᵐ I ∂ν n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub := fun n => (hνμ n).ae_le (hG n)
  -- the chain
  have hne : Nonempty AnnularCut := ⟨I₀⟩
  have hκ : ∀ i, ∃ κ : Kernel AnnularCut AnnularCut, IsMarkovKernel κ ∧
      ∀ᵐ I ∂ν (i+1), κ I = I.growthLaw p (s i) := fun i =>
    markov_version _ _ ((hKμ i (i+1) (Nat.lt_succ_self i)).mono_ac (hνμ _))
      ((hGν (i+1)).mono fun I h => (h i (Nat.lt_succ_self i)).1)
  choose κ hκm hκe using hκ
  have hνκ : ∀ n, ν n = (ν (n+1)).bind (κ n) := by
    intro n
    rw [hbindν n (n+1) (Nat.lt_succ_self n)]
    exact Measure.bind_congr_right (Filter.EventuallyEq.symm (hκe n))
  obtain ⟨Q, hQe, hQm⟩ := chain ν κ hνκ
  have hQae : ∀ (n : ℕ) (P : AnnularCut → Prop), (∀ᵐ I ∂ν n, P I) → ∀ᵐ x ∂Q, P (x n) := by
    intro n P h
    rw [← hQe n] at h
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h
  have hQmarkov : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (fun k => x (i+1+k), x i) ∂Q =
        ∫⁻ x, ∫⁻ J, f (fun k => x (i+1+k), J) ∂(x (i+1)).growthLaw p (s i) ∂Q := by
    intro i f hf
    rw [hQm i f hf]
    refine lintegral_congr_ae ?_
    filter_upwards [hQae (i+1) _ (hκe i)] with x hx
    rw [hx]
  have hpair : ∀ d i (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
      ∫⁻ x, Φ (x (i+1+d), x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν (i+1+d) := by
    intro d
    induction d with
    | zero =>
      intro i Φ hΦ
      have hΦ' : Measurable (fun a : AnnularCut × AnnularCut => ∫⁻ y, Φ (a.1, y) ∂κ i a.2) :=
        Measurable.lintegral_kernel_prod_right (κ := (κ i).comap Prod.snd measurable_snd)
          (f := fun a y => Φ (a.1, y))
          (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have h1 := hQm i (fun a => Φ (a.1 0, a.2))
        (hΦ.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
      simp only [Nat.add_zero] at h1 ⊢
      have h2 : ∫⁻ x, ∫⁻ y, Φ (x (i+1), y) ∂κ i (x (i+1)) ∂Q =
          ∫⁻ I, ∫⁻ y, Φ (I, y) ∂κ i I ∂ν (i+1) := by
        rw [← hQe (i+1)]
        exact (lintegral_map (hΦ'.comp (measurable_id.prodMk measurable_id))
          (measurable_pi_apply (i+1))).symm
      rw [h1, h2]
      refine lintegral_congr_ae ?_
      filter_upwards [hκe i] with I hI
      rw [hI]
    | succ d ih =>
      intro i Φ hΦ
      have hΦ' : Measurable (fun a : AnnularCut × AnnularCut => ∫⁻ y, Φ (a.1, y) ∂κ i a.2) :=
        Measurable.lintegral_kernel_prod_right (κ := (κ i).comap Prod.snd measurable_snd)
          (f := fun a y => Φ (a.1, y))
          (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have h1 := hQm i (fun a => Φ (a.1 (d+1), a.2))
        (hΦ.comp (((measurable_pi_apply (d+1)).comp measurable_fst).prodMk measurable_snd))
      have e : i+1+(d+1) = i+1+1+d := by omega
      have h2 := ih (i+1) _ hΦ'
      rw [← e] at h2
      rw [h1, h2]
      have hin : i+1 < i+1+(d+1) := by omega
      refine lintegral_congr_ae ?_
      have h3 : ∀ᵐ I ∂ν (i+1+(d+1)), ∀ᵐ J ∂I.growthLaw p (s (i+1)), κ i J = J.growthLaw p (s i) := by
        have h4 := hκe i
        rw [hbindν (i+1) (i+1+(d+1)) hin] at h4
        exact ae_of_bind _ _ ((hKμ (i+1) _ hin).mono_ac (hνμ _)) h4
      filter_upwards [h3, (hνμ _).ae_le (hsemi i _ hin), hGν (i+1+(d+1))] with I h3I h4I h5I
      have hKi : AEMeasurable (fun J => J.growthLaw p (s i)) (I.growthLaw p (s (i+1))) := by
        obtain ⟨hprob, hJ⟩ := h5I (i+1) hin
        refine (meas _ (s i) (hspos i) (hJ.mono fun J h => ?_)).1
        exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by rw [h.1.2.2.2]; exact hsmono (Nat.lt_succ_self i)⟩
      have hΦI : Measurable (fun y : AnnularCut => Φ (I, y)) := hΦ.comp measurable_prodMk_left
      rw [h4I, Measure.lintegral_bind hKi hΦI.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [h3I] with J hJ
      rw [hJ]
  have hpair' : ∀ i n, i < n → ∀ (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
      ∫⁻ x, Φ (x n, x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν n := by
    intro i n hin Φ hΦ
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hin)
    exact hpair d i Φ hΦ
  have hQσ : SigmaFinite Q := by
    have : SigmaFinite (Q.map fun x => x 0) := by rw [hQe 0]; exact hνσ 0
    exact SigmaFinite.of_map Q (measurable_pi_apply 0).aemeasurable this
  have hgiven : ∀ i n, i < n → Given Q (fun x => x n) (fun x => x i) (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    have hKν : AEMeasurable (fun I => I.growthLaw p (s i)) (ν n) := (hKμ i n hin).mono_ac (hνμ n)
    refine ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply i).aemeasurable, ?_, ?_, ?_⟩
    · rw [hQe n]; exact hKν
    · rw [hQe n]; exact (hGν n).mono fun I h => (h i hin).1
    intro A B hA hB
    have h1 := hpair' i n hin ((A ×ˢ B).indicator 1) (measurable_one.indicator (hA.prod hB))
    have e1 : ∫⁻ x, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (x n, x i) ∂Q =
        Q {x | x n ∈ A ∧ x i ∈ B} := by
      have hm : Measurable (fun x : ℕ → AnnularCut => (x n, x i)) :=
        (measurable_pi_apply n).prodMk (measurable_pi_apply i)
      have : MeasurableSet {x : ℕ → AnnularCut | x n ∈ A ∧ x i ∈ B} := hm (hA.prod hB)
      rw [← lintegral_indicator_one this]
      refine lintegral_congr fun x => ?_
      simp only [indicator_apply, mem_prod, mem_setOf_eq, Pi.one_apply]
    have e2 : ∀ I : AnnularCut, ∫⁻ J, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J)
        ∂I.growthLaw p (s i) = A.indicator (fun I => I.growthLaw p (s i) B) I := by
      intro I
      by_cases hI : I ∈ A
      · rw [indicator_of_mem hI, ← lintegral_indicator_one hB]
        refine lintegral_congr fun J => ?_
        simp only [indicator_apply, mem_prod, hI, true_and, Pi.one_apply]
      · rw [indicator_of_notMem hI]
        have : ∀ J, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J) = 0 := fun J =>
          indicator_of_notMem (fun h => hI h.1) _
        simp only [this, lintegral_zero]
    rw [e1] at h1
    rw [h1]
    simp only [e2]
    have hKB : AEMeasurable (fun I => I.growthLaw p (s i) B) (Q.map fun x => x n) := by
      rw [hQe n]; exact (Measure.measurable_coe hB).comp_aemeasurable hKν
    rw [lintegral_indicator hA, ← hQe n]
    exact setLintegral_law Q (fun x => x n) (measurable_pi_apply n).aemeasurable _ hKB A hA
  have hGood : ∀ n, ∀ᵐ I ∂ν n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n := fun n =>
    (hνμ n).ae_le ((hμae n).mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  have hgeom : ∀ (n : ℕ) (I : AnnularCut), I.marked → I.outer = M → I.modulus = s n →
      pt 0 ∈ I.fill ∧ I.fill ⊆ M.region ∧ ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧
        ‖v‖ ≤ 8*Real.exp (-I.modulus) ∧ M.diskChart (pt v) = z := by
    intro n I h1 h2 h3
    exact cut_geometry M hM I h1 h2 (hfill I h1 h2 (by rw [h3]; exact hs1.trans (hle n))).2.1
  have hpre : ∀ i n, i < n → ∀ᵐ x ∂Q, (x n).stub.StrictPrefix (x i).stub := by
    intro i n hin
    have hT : MeasurableSet {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ :=
      (((cut_stub.comp measurable_fst).prodMk (cut_stub.comp measurable_snd) :
        Measurable (fun a : AnnularCut × AnnularCut => (a.1.stub, a.2.stub)))
          measurable_strictPrefix).compl
    have h1 := hpair' i n hin _ (measurable_one.indicator hT)
    have h2 : ∫⁻ I, ∫⁻ J, ({a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ).indicator
        (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J) ∂I.growthLaw p (s i) ∂ν n = 0 := by
      rw [← lintegral_zero (μ := ν n)]
      refine lintegral_congr_ae ?_
      filter_upwards [hGν n] with I hI
      rw [← lintegral_zero (μ := I.growthLaw p (s i))]
      refine lintegral_congr_ae ?_
      filter_upwards [(hI i hin).2] with J hJ
      exact indicator_of_notMem (fun h : (I, J) ∈ {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ =>
        h hJ.2) _
    rw [h2, lintegral_eq_zero_iff (by
      exact (measurable_one.indicator hT).comp
        ((measurable_pi_apply n).prodMk (measurable_pi_apply i)))] at h1
    filter_upwards [h1] with x hx
    by_contra hc
    have : (x n, x i) ∈ {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ := hc
    rw [indicator_of_mem this] at hx
    exact one_ne_zero hx
  have hsupp : ∀ᵐ x ∂Q, (∀ n, (x n).marked ∧ (x n).separated ∧ (x n).outer = M ∧ (x n).modulus = s n) ∧
      (⋃ n, (x n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x n).stub.StrictPrefix (x i).stub := by
    have h1 : ∀ᵐ x ∂Q, ∀ n, (x n).marked ∧ (x n).separated ∧ (x n).outer = M ∧ (x n).modulus = s n :=
      ae_all_iff.2 fun n => hQae n _ (hGood n)
    have h2 : ∀ᵐ x ∂Q, ∀ i n, i < n → (x n).stub.StrictPrefix (x i).stub := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
      by_cases h : i < n
      · exact (hpre i n h).mono fun x hx _ => hx
      · exact ae_of_all _ fun x h' => absurd h' h
    filter_upwards [h1, h2] with x hx hx2
    refine ⟨hx, ?_, hx2⟩
    have hreg : ∀ n, (x n).region = M.region \ (x n).fill := fun n => by
      unfold AnnularCut.region
      rw [(hx n).2.2.1]
    apply Subset.antisymm
    · refine iUnion_subset fun n => ?_
      rw [hreg n]
      intro z hz
      refine ⟨hz.1, fun h => hz.2 ?_⟩
      rw [mem_singleton_iff.1 h]
      exact (hgeom n _ (hx n).1 (hx n).2.2.1 (hx n).2.2.2).1
    · rintro z ⟨hz, hz0⟩
      have hbij : BijOn M.diskChart disc M.region := hM.2.2.2.1.1.2.2.1
      obtain ⟨y, ⟨v, hv, rfl⟩, hfy⟩ := hbij.surjOn hz
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact hz0 (mem_singleton_iff.2 (hfy.symm.trans hM.2.2.1))
      have htend : Tendsto (fun n => 8*Real.exp (-s n)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hstop).const_mul 8
      obtain ⟨n, hn⟩ := (htend.eventually_lt_const (norm_pos_iff.2 hv0)).exists
      refine mem_iUnion.2 ⟨n, ?_⟩
      rw [hreg n]
      refine ⟨hz, fun hzf => ?_⟩
      obtain ⟨v', hv', hnv', hfv'⟩ := (hgeom n _ (hx n).1 (hx n).2.2.1 (hx n).2.2.2).2.2 z hzf
      have : pt v' = pt v := hbij.injOn ⟨v', hv', rfl⟩ ⟨v, hv, rfl⟩ (hfv'.trans hfy.symm)
      rw [OnePoint.coe_injective this, (hx n).2.2.2] at hnv'
      exact absurd (hnv'.trans_lt hn) (lt_irrefl _)
  have hσmap : ∀ n, SigmaFinite (Q.map fun x => x n) := fun n => by rw [hQe n]; exact hνσ n
  obtain ⟨R, hRQ, hRc⟩ := hExt hLaw h79 M hM hm s hspos hsmono hstop Q hQσ hσmap hsupp hgiven hQmarkov
  have hReval : ∀ n, R.map (fun x : markedHistory M => x.1 n) = ν n := by
    intro n
    rw [← hQe n, ← hRQ, Measure.map_map (measurable_pi_apply n) measurable_fst]
    rfl
  -- slopes
  have hslμ : ∀ n, AEMeasurable (fun I : AnnularCut => I.slope p) (μ n) := fun n =>
    slope_aemeasurable hEdge p M (μ n) ((hμae n).mono fun I h => ⟨h.1, h.2.2.1⟩)
  have hslν : ∀ n, AEMeasurable (fun I : AnnularCut => I.slope p) (ν n) := fun n =>
    (hslμ n).mono_ac (hνμ n)
  have hfinite : ∀ n (C : ℝ), (ν n) {J | |J.slope p| ≤ C} < ⊤ := by
    intro n C
    obtain ⟨ε, hε, h⟩ := h3 (s n) (s n) (max C 0) (hs3.trans (hle n)) le_rfl (le_max_right _ _)
    have hg := (hslμ n).measurable_mk
    have hS : MeasurableSet {J | |(hslμ n).mk _ J| ≤ C} :=
      measurableSet_le (continuous_abs.measurable.comp hg) measurable_const
    have e : ν n {J | |J.slope p| ≤ C} = ν n {J | |(hslμ n).mk _ J| ≤ C} := by
      refine measure_congr ?_
      filter_upwards [(hνμ n).ae_le (hslμ n).ae_eq_mk] with J hJ
      change (|J.slope p| ≤ C) = (|(hslμ n).mk _ J| ≤ C)
      rw [← hJ]
    rw [e, hνd, withDensity_apply _ hS]
    have hb : ∫⁻ J in {J | |(hslμ n).mk _ J| ≤ C}, (J.successProbability p)⁻¹ ∂μ n ≤
        ∫⁻ _ in {J | |(hslμ n).mk _ J| ≤ C}, ε⁻¹ ∂μ n := by
      refine setLIntegral_mono_ae aemeasurable_const ?_
      filter_upwards [hμae n, (hslμ n).ae_eq_mk] with J hJ hJs hJm
      refine ENNReal.inv_le_inv.2 (h J hJ.1 hJ.2.1 hJ.2.2.1 ?_ ?_)
      · rw [hJ.2.2.2.1]; exact ⟨le_rfl, le_rfl⟩
      · rw [hJs]; exact hJm.trans (le_max_left _ _)
    refine hb.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hε) (measure_lt_top _ _)
  have hentr : unselectedEntrance p M s μ R := by
    have hνn : ∀ n, removeSelection p (μ n) = ν n := fun n => by rw [hν]
    refine ⟨fun n => ⟨?_, ?_, hRc n⟩, fun i n hin => ?_, ?_, fun n => ?_⟩
    · dsimp only; rw [hνn]; exact hReval n
    · dsimp only; rw [hνn]; exact hfinite n
    · have hg := hgiven i n hin
      have hRfst : ∀ (g : (ℕ → AnnularCut) → ℝ≥0∞) (A : Set (ℕ → AnnularCut)), MeasurableSet A →
          AEMeasurable g Q → ∫⁻ x in Prod.fst ⁻¹' A, g x.1 ∂R = ∫⁻ x in A, g x ∂Q := by
        intro g A hA hgm'
        rw [← hRQ] at hgm' ⊢
        exact (setLintegral_law R Prod.fst measurable_fst.aemeasurable g hgm' A hA).symm
      have hK : AEMeasurable (fun J => J.growthLaw p (s i)) (R.map fun x : markedHistory M => x.1 n) := by
        rw [hReval n]; exact (hKμ i n hin).mono_ac (hνμ n)
      refine ⟨((measurable_pi_apply n).comp measurable_fst).aemeasurable,
        ((measurable_pi_apply i).comp measurable_fst).aemeasurable, hK, ?_, ?_⟩
      · rw [hReval n]; exact (hGν n).mono fun I h => (h i hin).1
      intro A B hA hB
      have h1 := hg.2.2.2.2 A B hA hB
      have hm1 : MeasurableSet {x : ℕ → AnnularCut | x n ∈ A ∧ x i ∈ B} :=
        ((measurable_pi_apply n) hA).inter ((measurable_pi_apply i) hB)
      have e1 : R {x : markedHistory M | x.1 n ∈ A ∧ x.1 i ∈ B} = Q {x | x n ∈ A ∧ x i ∈ B} := by
        rw [← hRQ, Measure.map_apply measurable_fst hm1]
        rfl
      have hKQ : AEMeasurable (fun x : ℕ → AnnularCut => (x n).growthLaw p (s i) B) Q := by
        have : AEMeasurable (fun J => J.growthLaw p (s i) B) (Q.map fun x => x n) :=
          (Measure.measurable_coe hB).comp_aemeasurable hg.2.2.1
        exact this.comp_aemeasurable (measurable_pi_apply n).aemeasurable
      have e2 := hRfst _ ((fun x : ℕ → AnnularCut => x n) ⁻¹' A) ((measurable_pi_apply n) hA) hKQ
      rw [e1, h1]
      exact e2.symm
    · have h1 := hsupp
      rw [← hRQ] at h1
      have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
      filter_upwards [h2] with x hx
      exact ⟨fun n => (hx.1 n).2.2.2, hx.2.1, hx.2.2⟩
    · have hHR : AEMeasurable (fun x : markedHistory M => (x.1 n).successProbability p) R := by
        have : AEMeasurable (fun I => I.successProbability p) (R.map fun x : markedHistory M => x.1 n) := by
          rw [hReval n]; exact (hHμ n).mono_ac (hνμ n)
        exact this.comp_aemeasurable ((measurable_pi_apply n).comp measurable_fst).aemeasurable
      have hev : Measurable (fun x : markedHistory M => x.1 n) := (measurable_pi_apply n).comp measurable_fst
      refine Measure.ext_of_lintegral _ fun g hg => ?_
      have hgev : Measurable (fun x : markedHistory M => g (x.1 n)) := hg.comp hev
      rw [lintegral_map hg hev, lintegral_withDensity_eq_lintegral_mul₀ hHR hgev.aemeasurable]
      have hHg : AEMeasurable (fun I => I.successProbability p * g I) (ν n) :=
        ((hHμ n).mono_ac (hνμ n)).mul hg.aemeasurable
      have e1 : ∫⁻ x, ((fun x : markedHistory M => (x.1 n).successProbability p) *
            fun x : markedHistory M => g (x.1 n)) x ∂R = ∫⁻ I, I.successProbability p * g I ∂ν n := by
        have h' : AEMeasurable (fun I => I.successProbability p * g I)
            (R.map fun x : markedHistory M => x.1 n) := by rw [hReval n]; exact hHg
        rw [← hReval n, lintegral_map' h' hev.aemeasurable]
        rfl
      rw [e1, lint_ν n (fun I => I.successProbability p * g I) ((hHμ n).mul hg.aemeasurable)]
      refine lintegral_congr_ae ?_
      filter_upwards [hμae n, hHle n] with I hI hI1
      rw [← mul_assoc, ENNReal.inv_mul_cancel hI.2.2.2.2.1.ne'
        (ne_top_of_le_ne_top ENNReal.one_ne_top hI1), one_mul]
  -- the entrance
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n => (s n)⁻¹ := ⟨_, rfl⟩
  have hupos : ∀ n, 0 < u n := fun n => by rw [hu]; exact inv_pos.2 (hspos n)
  have huanti : StrictAnti u := fun a b h => by
    rw [hu]; exact inv_strictAnti₀ (hspos a) (hsmono h)
  have hutend : Tendsto u atTop (𝓝 0) := by
    rw [hu]; exact tendsto_inv_atTop_zero.comp hstop
  have hCm : ∀ n, AEMeasurable (fun x : ℕ → AnnularCut => (x n).slope p) Q := by
    intro n
    have : AEMeasurable (fun I : AnnularCut => I.slope p) (Q.map fun x => x n) := by
      rw [hQe n]; exact hslν n
    exact this.comp_aemeasurable (measurable_pi_apply n).aemeasurable
  have hC0 : ∀ c : ℝ, Q {x : ℕ → AnnularCut | |(x 0).slope p| ≤ c} < ⊤ := by
    intro c
    have h1 := Measure.le_map_apply (μ := Q) (measurable_pi_apply (X := fun _ : ℕ => AnnularCut) 0).aemeasurable
      {J : AnnularCut | |J.slope p| ≤ c}
    rw [hQe 0] at h1
    exact h1.trans_lt (hfinite 0 c)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → AnnularCut → ℝ, ∀ n, Measurable (g n) ∧
      ∀ᵐ I ∂ν n, I.slope p = g n I :=
    ⟨fun n => (hslν n).mk _, fun n => ⟨(hslν n).measurable_mk, (hslν n).ae_eq_mk⟩⟩
  have hgQ : ∀ᵐ x ∂Q, ∀ n, (x n).slope p = g n (x n) :=
    ae_all_iff.2 fun n => hQae n _ (hg n).2
  have hstep : ∀ k, ∀ᵐ x ∂Q, ((x (k+1)).growthLaw p (s k)).map (fun J => g k J - g (k+1) (x (k+1))) =
      gaussianReal 0 (u k - u (k+1)).toNNReal := by
    intro k
    refine hQae (k+1) (fun I => (I.growthLaw p (s k)).map (fun J => g k J - g (k+1) I) =
      gaussianReal 0 (u k - u (k+1)).toNNReal) ?_
    have hk : k < k+1 := Nat.lt_succ_self k
    have h4 : ∀ᵐ I ∂ν (k+1), ∀ᵐ J ∂I.growthLaw p (s k), J.slope p = g k J := by
      have h5 := (hg k).2
      rw [hbindν k (k+1) hk] at h5
      exact ae_of_bind _ _ ((hKμ k _ hk).mono_ac (hνμ _)) h5
    filter_upwards [h4, hGood (k+1), hGν (k+1), (hg (k+1)).2] with I hJs hI hIG hIs
    have htc : ∀ (n : ℕ) (J : AnnularCut), J.marked → J.outer = M → J.modulus = s n → testCircle J (1/2) := by
      intro n J h1 h2' h3' z hz
      obtain ⟨v, -, hv, hfv⟩ := (hgeom n J h1 h2' h3').2.2 z hz
      refine ⟨pt v, ⟨v, ?_, rfl⟩, by rw [h2']; exact hfv⟩
      rw [mem_ball_zero_iff]
      refine hv.trans_lt ?_
      have h6 : Real.log 16 + 1 ≤ J.modulus := by rw [h3']; exact hs4.trans (hle n)
      have h7 : Real.exp (-J.modulus) ≤ Real.exp (-(Real.log 16 + 1)) :=
        Real.exp_le_exp.2 (neg_le_neg h6)
      have h8 : Real.exp (-(Real.log 16 + 1)) = (16:ℝ)⁻¹ * Real.exp (-1) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 16)]
      have h9 : Real.exp (-1) < 1 := by
        rw [Real.exp_lt_one_iff]; norm_num
      rw [h8] at h7
      linarith
    have hs2k : s2 < s k := by
      have := hle k
      linarith
    have hskI : s k < I.modulus := by rw [hI.2.2.2]; exact hsmono hk
    have hmod : s2 ≤ I.modulus := hs2k.le.trans hskI.le
    obtain ⟨hprob, hJ⟩ := hIG k hk
    have hN := (h2 I hI.1 hI.2.1 hI.2.2.1 hmod (htc (k+1) I hI.1 hI.2.2.1 hI.2.2.2)).2.1 (s k)
      ⟨hs2k, hskI⟩ (hJ.mono fun J h => ⟨htc k J h.1.1 h.1.2.2.1 h.1.2.2.2, h.1.2.1⟩)
    have e : (I.growthLaw p (s k)).map (fun J => g k J - g (k+1) I) =
        (I.growthLaw p (s k)).map (fun J => J.slope p - I.slope p) := by
      refine Measure.map_congr ?_
      filter_upwards [hJs] with J hJ'
      rw [hJ', hIs]
    rw [e, normal_map _ _ hN]
    congr 2
    rw [hu, hI.2.2.2]
  have hinc : ∀ d i (f : ℝ × (Fin d → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (g (i+d) (x (i+d)), fun j : Fin d => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
        ∫⁻ x, ∫⁻ y, f (g (i+d) (x (i+d)), y)
          ∂(Measure.pi fun j : Fin d => gaussianReal 0 (u (i+j) - u (i+j+1)).toNNReal) ∂Q := by
    intro d
    induction d with
    | zero =>
      intro i f hf
      refine lintegral_congr fun x => ?_
      have : ∀ y : Fin 0 → ℝ, f (g (i+0) (x (i+0)), y) =
          f (g (i+0) (x (i+0)), fun j : Fin 0 => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) := by
        intro y
        congr 2
        exact Subsingleton.elim _ _
      simp only [this, lintegral_const, measure_univ, mul_one]
    | succ d ih =>
      intro i f hf
      have hcons : Measurable (fun a : ℝ × (Fin d → ℝ) => (Fin.cons a.1 a.2 : Fin (d+1) → ℝ)) := by
        refine measurable_pi_iff.2 fun j => ?_
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero]; exact measurable_fst
        · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
      have hid : i+(d+1) = i+1+d := by omega
      set c : (ℕ → AnnularCut) → ℝ := fun x => g (i+1+d) (x (i+1+d)) with hc
      set Δ : (ℕ → AnnularCut) → (Fin d → ℝ) := fun x j =>
        g (i+1+j) (x (i+1+j)) - g (i+1+j+1) (x (i+1+j+1)) with hΔ
      have hcm : Measurable c := (hg _).1.comp (measurable_pi_apply _)
      have hΔm : Measurable Δ := measurable_pi_iff.2 fun j =>
        ((hg _).1.comp (measurable_pi_apply _)).sub ((hg _).1.comp (measurable_pi_apply _))
      set γ0 := gaussianReal 0 (u i - u (i+1)).toNNReal with hγ0
      set π1 := Measure.pi fun j : Fin d => gaussianReal 0 (u (i+1+j) - u (i+1+j+1)).toNNReal with hπ1
      have hsplit : ∀ (x : ℕ → AnnularCut),
          (fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) =
            Fin.cons (g i (x i) - g (i+1) (x (i+1))) (Δ x) := by
        intro x
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
        · have e : i + (j.succ : ℕ) = i+1+(j : ℕ) := by
            rw [Fin.val_succ]; omega
          simp only [Fin.cons_succ, hΔ, e]
      let F : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞ := fun a =>
        f (g (i+1+d) (a.1 d), Fin.cons (g i a.2 - g (i+1) (a.1 0))
          (fun j : Fin d => g (i+1+j) (a.1 j) - g (i+1+j+1) (a.1 (j+1))))
      have hFm : Measurable F := by
        refine hf.comp (Measurable.prodMk ((hg _).1.comp ((measurable_pi_apply d).comp measurable_fst)) ?_)
        refine hcons.comp (Measurable.prodMk
          (((hg _).1.comp measurable_snd).sub ((hg _).1.comp ((measurable_pi_apply 0).comp measurable_fst)))
          (measurable_pi_iff.2 fun j => ?_))
        exact ((hg _).1.comp ((measurable_pi_apply (j : ℕ)).comp measurable_fst)).sub
          ((hg _).1.comp ((measurable_pi_apply ((j : ℕ)+1)).comp measurable_fst))
      have hF : ∀ (x : ℕ → AnnularCut) (y : AnnularCut), F (fun k => x (i+1+k), y) =
          f (c x, Fin.cons (g i y - g (i+1) (x (i+1))) (Δ x)) := by
        intro x y
        simp only [F, hc, hΔ, Nat.add_zero, Nat.add_assoc]
      have hm2 : Measurable (fun a : (ℕ → AnnularCut) × ℝ => f (c a.1, Fin.cons a.2 (Δ a.1))) :=
        hf.comp ((hcm.comp measurable_fst).prodMk
          (hcons.comp (measurable_snd.prodMk (hΔm.comp measurable_fst))))
      have step1 : ∫⁻ x, f (g (i+(d+1)) (x (i+(d+1))),
            fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
          ∫⁻ x, ∫⁻ z, f (c x, Fin.cons z (Δ x)) ∂γ0 ∂Q := by
        have h1 := hQmarkov i F hFm
        have e1 : ∫⁻ x, f (g (i+(d+1)) (x (i+(d+1))),
              fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
            ∫⁻ x, F (fun k => x (i+1+k), x i) ∂Q := by
          refine lintegral_congr fun x => ?_
          rw [hF, hsplit, hc]
          simp only [hid]
        rw [e1, h1]
        refine lintegral_congr_ae ?_
        filter_upwards [hstep i, hQae (i+1) _ (hGν (i+1))] with x hx hxG
        have hym : Measurable (fun J : AnnularCut => g i J - g (i+1) (x (i+1))) :=
          (hg _).1.sub measurable_const
        have hzm : Measurable (fun z : ℝ => f (c x, Fin.cons z (Δ x))) :=
          hm2.comp (measurable_prodMk_left (x := x))
        simp only [hF]
        rw [← lintegral_map hzm hym, hx]
      have step2 : ∫⁻ x, ∫⁻ z, f (c x, Fin.cons z (Δ x)) ∂γ0 ∂Q =
          ∫⁻ x, ∫⁻ z, ∫⁻ y, f (c x, Fin.cons z y) ∂π1 ∂γ0 ∂Q := by
        have hm3 : Measurable (fun a : ((ℕ → AnnularCut) × ℝ) × (Fin d → ℝ) =>
            f (c a.1.1, Fin.cons a.1.2 a.2)) :=
          hf.comp ((hcm.comp (measurable_fst.comp measurable_fst)).prodMk
            (hcons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
        have hm4 : Measurable (fun a : (ℕ → AnnularCut) × ℝ => ∫⁻ y, f (c a.1, Fin.cons a.2 y) ∂π1) :=
          hm3.lintegral_prod_right'
        rw [lintegral_lintegral_swap (f := fun x z => f (c x, Fin.cons z (Δ x))) hm2.aemeasurable,
          lintegral_lintegral_swap (f := fun x z => ∫⁻ y, f (c x, Fin.cons z y) ∂π1) hm4.aemeasurable]
        refine lintegral_congr fun z => ?_
        exact ih (i+1) (fun a => f (a.1, Fin.cons z a.2))
          (hf.comp (measurable_fst.prodMk (hcons.comp (measurable_const.prodMk measurable_snd))))
      rw [step1, step2]
      refine lintegral_congr fun x => ?_
      have hcx : g (i+(d+1)) (x (i+(d+1))) = c x := by simp only [hc, hid]
      rw [hcx]
      have hmp := measurePreserving_piFinSuccAbove (n := d) (α := fun _ => ℝ)
        (fun j : Fin (d+1) => gaussianReal 0 (u (i+j) - u (i+j+1)).toNNReal) 0
      have h0 : gaussianReal 0 (u (i+((0 : Fin (d+1)) : ℕ)) - u (i+((0 : Fin (d+1)) : ℕ)+1)).toNNReal = γ0 := by
        rw [hγ0]
        simp only [Fin.val_zero, Nat.add_zero]
      have h1 : (Measure.pi fun j : Fin d => gaussianReal 0
          (u (i+((Fin.succAbove 0 j : Fin (d+1)) : ℕ)) -
            u (i+((Fin.succAbove 0 j : Fin (d+1)) : ℕ)+1)).toNNReal) = π1 := by
        rw [hπ1]
        congr 1
        funext j
        have e : i + ((Fin.succAbove (0 : Fin (d+1)) j : Fin (d+1)) : ℕ) = i+1+(j : ℕ) := by
          rw [Fin.zero_succAbove, Fin.val_succ]; omega
        rw [e]
      rw [h0, h1] at hmp
      have hfm : Measurable (fun a : ℝ × (Fin d → ℝ) => f (c x, Fin.cons a.1 a.2)) :=
        hf.comp (measurable_const.prodMk hcons)
      have h2' := hmp.symm.lintegral_comp (f := fun w : Fin (d+1) → ℝ => f (c x, w))
        (hf.comp (measurable_const.prodMk measurable_id))
      rw [← h2', lintegral_prod _ (by
        exact (hf.comp (measurable_const.prodMk (measurable_id.comp
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm.measurable))).aemeasurable)]
      refine lintegral_congr fun z => lintegral_congr fun y => ?_
      congr 2
      change Fin.cons z y = Fin.insertNth (α := fun _ : Fin (d+1) => ℝ) (0 : Fin (d+1)) z y
      rw [Fin.insertNth_zero']
  have hbase : ∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f ((x n).slope p, fun i : Fin n => (x i).slope p - (x (i+1)).slope p) ∂Q =
        ∫⁻ x, ∫⁻ y, f ((x n).slope p, y)
          ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u i - u (i+1)).toNNReal) ∂Q := by
    intro n f hf
    have h1 := hinc n 0 f hf
    simp only [Nat.zero_add] at h1
    have e1 : ∫⁻ x, f ((x n).slope p, fun i : Fin n => (x i).slope p - (x (i+1)).slope p) ∂Q =
        ∫⁻ x, f (g n (x n), fun j : Fin n => g j (x j) - g (j+1) (x (j+1))) ∂Q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hgQ] with x hx
      simp only [hx]
    rw [e1, h1]
    refine lintegral_congr_ae ?_
    filter_upwards [hgQ] with x hx
    simp only [hx]
  obtain ⟨c, hcm, hctend, hcfin, hcsteps⟩ := hEnt (ℕ → AnnularCut) Q (fun n x => (x n).slope p) u
    hupos huanti hutend hCm hC0 hbase
  have hBM : ∃ P : Measure (ℝ≥0 → ℝ), ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
      IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P := by
    have key : ∀ (Ω : Type) [MeasurableSpace Ω] (Pm : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B Pm →
        ∃ P : Measure (ℝ≥0 → ℝ), ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P := by
      intro Ω _ Pm B hB
      exact ⟨Pm.map (fun ω u => B u ω), ⟨Ω, ‹_›, Pm⟩, B, hB,
        QuantumZipper.IsBrownianReal.aemeasurable_pathOf hB, rfl⟩
    obtain ⟨B, hB⟩ := QuantumZipper.BMExist.exists_isBrownianReal_stdP
    exact key _ _ _ hB
  have hcl : ∀ᵐ x ∂Q, limUnder atTop (fun n => (x n).slope p) = c x :=
    hctend.mono fun x hx => hx.limUnder_eq
  have hζ : Q.map (fun x => limUnder atTop (fun n => (x n).slope p)) = Q.map c := Measure.map_congr hcl
  have hsteps : gaussianSteps p s (Q.map (fun x => limUnder atTop (fun n => (x n).slope p))) Q := by
    refine ⟨?_, rfl, fun n f hf => ?_⟩
    · filter_upwards [hctend, hcl] with x hx hx'
      rw [hx']; exact hx
    obtain ⟨P, hP⟩ : ∃ P, P = Classical.epsilon (fun P : Measure (ℝ≥0 → ℝ) =>
        ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P) := ⟨_, rfl⟩
    have hPs : ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
        IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P := by
      rw [hP]; exact Classical.epsilon_spec hBM
    have hPp : IsProbabilityMeasure P := by
      obtain ⟨N, B, hB, hlaw⟩ := hPs
      have : IsProbabilityMeasure N.law := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
      rw [← hlaw.2]
      exact (Measure.isProbabilityMeasure_map_iff hlaw.1).2 this
    rw [← hP, hζ]
    have e1 : ∫⁻ x, f (limUnder atTop (fun m => (x m).slope p), fun i : Fin (n+1) => (x i).slope p) ∂Q =
        ∫⁻ x, f (c x, fun i : Fin (n+1) => (x i).slope p) ∂Q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hcl] with x hx
      rw [hx]
    have hinner : Measurable (fun b : ℝ =>
        ∫⁻ X, f (b, fun i : Fin (n+1) => b + X ((s i)⁻¹).toNNReal) ∂P) := by
      have : Measurable (fun a : ℝ × (ℝ≥0 → ℝ) =>
          f (a.1, fun i : Fin (n+1) => a.1 + a.2 ((s i)⁻¹).toNNReal)) :=
        hf.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
          measurable_fst.add ((measurable_pi_apply _).comp measurable_snd)))
      exact this.lintegral_prod_right'
    rw [e1, lintegral_map' hinner.aemeasurable hcm, hcsteps P hPs n f hf, hu]
  refine ⟨R, hentr, Q.map (fun x => limUnder atTop (fun n => (x n).slope p)), ⟨fun a => ?_, ?_⟩,
    fun ζ' h => ?_⟩
  · rw [hζ, Measure.map_apply_of_aemeasurable hcm measurableSet_Icc]
    have : c ⁻¹' Icc (-a) a = {x | |c x| ≤ a} := by
      ext x
      simp only [mem_preimage, mem_Icc, mem_setOf_eq, abs_le]
    rw [this]
    exact hcfin a
  · rw [hRQ]; exact hsteps
  · have h1 := h.2.2.1
    rw [hRQ] at h1
    exact h1.symm


end IGBlueprint.Root80_4
