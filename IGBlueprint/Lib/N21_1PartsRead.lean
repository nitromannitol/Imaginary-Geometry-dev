import IGBlueprint.Lib.N21_1PartsTerminal
import IGBlueprint.Lib.N21_1PartsWord
import IGBlueprint.Lib.N21_1DiskPredRead

/-!
# Node 21.1: readings which are jointly Borel in the word and the path

* `sumRead`: one jointly Borel function of the word and the path which equals the frozen
  predictable sum on every continuous path (`sumRead_eq`).
* `exists_kernel_limit`: limits in measure along a kernel have a jointly Borel version.
* `exists_wordRead`: the terminal stochastic integral, jointly Borel in the word and the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Parts

open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Avg (grid_mono)
open IGBlueprint.Lib.RMk (Rec)

/-- A function of a word and another variable is Borel if it is so on words of each length. -/
theorem measurable_word_prod {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {f : CircleWord × Z → Y}
    (hf : ∀ N, Measurable fun p : ParamWord N × Z => f (paramWord N p.1, p.2)) : Measurable f := by
  intro S hS
  have h : f ⁻¹' S = ⋃ N : ℕ, {p : CircleWord × Z | p.1.data.length = N} ∩
      (fun p : CircleWord × Z => (readParamWord N p.1, p.2)) ⁻¹'
        ((fun p : ParamWord N × Z => f (paramWord N p.1, p.2)) ⁻¹' S) := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · intro hp
      refine ⟨_, rfl, ?_⟩
      rwa [paramWord_read _ rfl]
    · rintro ⟨N, hN, hp⟩
      rwa [paramWord_read N hN] at hp
  rw [h]
  exact MeasurableSet.iUnion fun N =>
    (measurableSet_eq_fun (measurable_wordLength.comp measurable_fst) measurable_const).inter
      (((measurable_readParamWord N).comp measurable_fst |>.prodMk measurable_snd) (hf N hS))

/-- The innovation, read from the word, the path code and the time. -/
def wordInnovation (q b : ℝ) (p : CircleWord × (RadialCode × ℝ≥0)) : ℝ :=
  (decodeRadial p.2.1).innovation p.1 q b p.2.2

theorem measurable_wordInnovation (q b : ℝ) : Measurable (wordInnovation q b) := by
  refine measurable_word_prod fun N => ?_
  change Measurable fun p : ParamWord N × (RadialCode × ℝ≥0) =>
    (decodeRadial p.2.1).innovation (paramWord N p.1) q b p.2.2
  let G (i : Fin N) (p : ParamWord N × RadialCode) (t : ℝ≥0) : ℝ :=
    (decodeRadial p.2).V i t + 2*π*((p.1.2 i).2.2 : ℝ) - (decodeRadial p.2).W t
  have hi (i : Fin N) : Measurable fun u : ParamWord N => u.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have hG (i : Fin N) : Measurable fun p : (ParamWord N × (RadialCode × ℝ≥0)) × ℝ≥0 =>
      G i (p.1.1, p.1.2.1) p.2 := by
    have hct : Measurable fun p : (ParamWord N × (RadialCode × ℝ≥0)) × ℝ≥0 => (p.1.2.1, p.2) :=
      measurable_fst.snd.fst.prodMk measurable_snd
    have hv := (measurable_decodeRadial_V i.val).comp hct
    have hw := measurable_decodeRadial_W.comp hct
    have hk : Measurable fun p : (ParamWord N × (RadialCode × ℝ≥0)) × ℝ≥0 => (p.1.1.2 i).2.2 :=
      ((hi i).comp measurable_fst.fst).snd.snd
    have hk' := (measurable_of_countable (f := fun k : ℤ => (k : ℝ))).comp hk
    exact (hv.add (hk'.const_mul (2*π))).sub hw
  have hc (i : Fin N) : Measurable fun p : ParamWord N × (RadialCode × ℝ≥0) =>
      cotInt (G i (p.1, p.2.1)) p.2.2 :=
    measurable_cotInt_at (g := fun p : ParamWord N × (RadialCode × ℝ≥0) => G i (p.1, p.2.1))
      (hG i) measurable_snd.snd
  have e : (fun p : ParamWord N × (RadialCode × ℝ≥0) =>
      (decodeRadial p.2.1).innovation (paramWord N p.1) q b p.2.2) = fun p =>
      ((decodeRadial p.2.1).W p.2.2 - p.1.1 +
        (∑ i : Fin N, (p.1.2 i).2.1 * cotInt (G i (p.1, p.2.1)) p.2.2)/2) / Real.sqrt q - b*p.2.2 := by
    funext p
    unfold Radial.innovation
    have hs : (∑ i, (paramWord N p.1).ρ i * cotInt ((decodeRadial p.2.1).gap (paramWord N p.1) i) p.2.2) =
        ∑ i : Fin N, (p.1.2 i).2.1 * cotInt (G i (p.1, p.2.1)) p.2.2 := by
      refine (Fintype.sum_equiv (finCongr (paramWord_length N p.1).symm) _ _ fun i => ?_).symm
      change _ = (paramWord N p.1).ρ (Fin.cast (paramWord_length N p.1).symm i) *
        cotInt ((decodeRadial p.2.1).gap (paramWord N p.1)
          (Fin.cast (paramWord_length N p.1).symm i)) p.2.2
      rw [rho_paramWord]
      congr 2
      funext t
      simp [G, Radial.gap, CircleWord.offset, CircleWord.turns, paramWord]
      rfl
    rw [hs]
    rfl
  rw [e]
  have h1 : Measurable fun p : ParamWord N × (RadialCode × ℝ≥0) => (decodeRadial p.2.1).W p.2.2 :=
    measurable_decodeRadial_W.comp measurable_snd
  have h2 : Measurable fun p : ParamWord N × (RadialCode × ℝ≥0) => p.1.1 := measurable_fst.fst
  have h3 (i : Fin N) : Measurable fun p : ParamWord N × (RadialCode × ℝ≥0) => (p.1.2 i).2.1 :=
    ((hi i).comp measurable_fst).snd.fst
  have h4 : Measurable fun p : ParamWord N × (RadialCode × ℝ≥0) =>
      ∑ i : Fin N, (p.1.2 i).2.1 * cotInt (G i (p.1, p.2.1)) p.2.2 :=
    Finset.measurable_sum _ fun i _ => (h3 i).mul (hc i)
  have h5 : Measurable fun p : ParamWord N × (RadialCode × ℝ≥0) => b * (p.2.2 : ℝ) :=
    measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_snd.snd)
  exact (((h1.sub h2).add (h4.div_const 2)).div_const _).sub h5

/-- The predictable sum up to the lifetime, read from the word and the path code. -/
def sumReadCode (q b : ℝ) (φ : DiskTest) (n : ℕ) (p : CircleWord × RadialCode) : ℝ :=
  predictableSum (fun p t => diskTestPoissonRead φ (p.2.1,t))
    (fun t p => wordInnovation q b (p.1,(p.2,t))) (fun p => p.2.2.2) n p

theorem measurable_sumReadCode (q b : ℝ) (φ : DiskTest) (n : ℕ) :
    Measurable (sumReadCode q b φ n) := by
  let Δ (i : ℕ) := (i:ℝ)*((n:ℝ)+1)⁻¹
  have hV (i : ℕ) : Measurable fun p : CircleWord × RadialCode =>
      wordInnovation q b (p.1, (p.2, (min p.2.2.2 (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal)) := by
    have hl : Measurable fun p : CircleWord × RadialCode => p.2.2.2 := measurable_snd.snd.snd
    have ht : Measurable fun p : CircleWord × RadialCode =>
        (min p.2.2.2 (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal :=
      ENNReal.measurable_toNNReal.comp (hl.min measurable_const)
    have hp : Measurable fun p : CircleWord × RadialCode =>
        (p.1, (p.2, (min p.2.2.2 (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal)) :=
      measurable_fst.prodMk (measurable_snd.prodMk ht)
    exact (measurable_wordInnovation q b).comp hp
  let K (p : (CircleWord × RadialCode) × ℝ) := diskTestPoissonRead φ (p.1.2.1,p.2.toNNReal)
  have hK : Measurable K := (measurable_diskTestPoissonRead φ).comp (measurable_fst.snd.fst.prodMk
    (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hA (i : ℕ) : Measurable fun p : CircleWord × RadialCode => ∫ u in Δ (i-1)..Δ i,K (p,u) := by
    have hle : Δ (i-1)≤Δ i := grid_mono n (Nat.sub_le i 1)
    have he : (fun p : CircleWord × RadialCode => ∫ u in Δ (i-1)..Δ i,K (p,u)) =
        fun p => ∫ u,(univ ×ˢ Ioc (Δ (i-1)) (Δ i)).indicator K (p,u) := by
      funext p
      rw [intervalIntegral.integral_of_le hle,← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun u => by simp [Set.indicator_apply])
    rw [he]
    exact ((hK.indicator (MeasurableSet.univ.prod
      measurableSet_Ioc)).stronglyMeasurable.integral_prod_right').measurable
  change Measurable fun p : CircleWord × RadialCode => ∑ i ∈ Finset.range ((n+1)^2),
    (∫ u in Δ (i-1)..Δ i,K (p,u))/((n:ℝ)+1)⁻¹ *
      (wordInnovation q b (p.1, (p.2, (min p.2.2.2 (↑(Δ (i+1)).toNNReal:ℝ≥0∞)).toNNReal)) -
        wordInnovation q b (p.1, (p.2, (min p.2.2.2 (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal)))
  exact Finset.measurable_sum _ fun i _ => ((hA i).div_const _).mul ((hV (i+1)).sub (hV i))

/-- The predictable sum up to the lifetime, jointly Borel in the word and the path. -/
def sumRead (q b : ℝ) (φ : DiskTest) (n : ℕ) (p : CircleWord × Radial) : ℝ :=
  sumReadCode q b φ n (p.1, encodeRadial p.2)

theorem measurable_sumRead (q b : ℝ) (φ : DiskTest) (n : ℕ) : Measurable (sumRead q b φ n) :=
  (measurable_sumReadCode q b φ n).comp
    (measurable_fst.prodMk (measurable_encodeRadial.comp measurable_snd))

theorem sumRead_eq (q b : ℝ) (φ : DiskTest) (n : ℕ) (a : CircleWord) {r : Radial}
    (hr : r ∈ IGBlueprint.Lib.RadTransfer.Cont) :
    sumRead q b φ n (a, r) = radSum q b a Radial.life φ n r := by
  have he : decodeRadial (encodeRadial r) = r := decodeRadial_encode hr
  unfold sumRead sumReadCode radSum predictableSum wordInnovation
  dsimp only
  rw [he]
  have hp (t : ℝ≥0) : diskTestPoissonRead φ ((encodeRadial r).1, t) = against (r.poisson t) φ :=
    diskTestPoissonRead_eq hr.1 t φ
  simp only [hp]
  rfl

/-- Convergence in measure, as convergence of the bounded distance. -/
theorem lintegral_min_edist_tendsto {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {f : ℕ → Y → ℝ} {I : Y → ℝ} (h : TendstoInMeasure μ f atTop I) :
    Tendsto (fun n => ∫⁻ y, min 1 (edist (f n y) (I y)) ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hδ : 0 < ε/2 := ENNReal.half_pos hε.ne'
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (h (ε/2) hδ)) (ε/2) hδ] with n hn
  calc ∫⁻ y, min 1 (edist (f n y) (I y)) ∂μ
      ≤ ∫⁻ y, (ε/2 + {y | ε/2 ≤ edist (f n y) (I y)}.indicator (fun _ => 1) y) ∂μ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : ε/2 ≤ edist (f n y) (I y)
        · rw [indicator_of_mem (show y ∈ {y | ε/2 ≤ edist (f n y) (I y)} from hy)]
          exact (min_le_left _ _).trans le_add_self
        · exact (min_le_right _ _).trans ((not_le.1 hy).le.trans le_self_add)
    _ = ε/2 + ∫⁻ y, {y | ε/2 ≤ edist (f n y) (I y)}.indicator (fun _ => 1) y ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ε/2 + ε/2 := by
        gcongr
        exact (lintegral_indicator_one_le _).trans hn
    _ = ε := ENNReal.add_halves ε

theorem min_edist_triangle (x y z : ℝ) :
    min 1 (edist x z) ≤ min 1 (edist x y) + min 1 (edist y z) := by
  rcases le_total 1 (edist x y) with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans le_self_add
  rcases le_total 1 (edist y z) with h' | h'
  · rw [min_eq_left h']; exact (min_le_left _ _).trans le_add_self
  rw [min_eq_right h, min_eq_right h']
  exact (min_le_right _ _).trans (edist_triangle _ _ _)

/-- Limits in measure along a Markov kernel have a jointly Borel version. -/
theorem exists_kernel_limit {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y)
    [IsMarkovKernel κ] {S : ℕ → X × Y → ℝ} (hS : ∀ n, Measurable (S n)) :
    ∃ J : X × Y → ℝ, Measurable J ∧ ∀ x, (∃ I : Y → ℝ,
      TendstoInMeasure (κ x) (fun n y => S n (x,y)) atTop I) →
        TendstoInMeasure (κ x) (fun n y => S n (x,y)) atTop (fun y => J (x,y)) := by
  let e (n m : ℕ) (x : X) : ℝ≥0∞ := ∫⁻ y, min 1 (edist (S n (x,y)) (S m (x,y))) ∂κ x
  have he (n m : ℕ) : Measurable (e n m) :=
    (measurable_const.min ((hS n).edist (hS m))).lintegral_kernel_prod_right'
  let A (k : ℕ) (x : X) (n : ℕ) : Prop := ∀ m ≥ n, e n m x ≤ (2⁻¹ : ℝ≥0∞)^k
  let B (k : ℕ) (x : X) (n : ℕ) : Prop := A k x n ∨ ¬∃ n, A k x n
  have hAm (k n : ℕ) : MeasurableSet {x | A k x n} := by
    have : {x | A k x n} = ⋂ m, ⋂ _ : m ≥ n, {x | e n m x ≤ (2⁻¹ : ℝ≥0∞)^k} := by ext; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      measurableSet_le (he n m) measurable_const
  have hBm (k n : ℕ) : MeasurableSet {x | B k x n} := by
    have : {x | B k x n} = {x | A k x n} ∪ (⋃ n, {x | A k x n})ᶜ := by ext; simp [B]
    rw [this]
    exact (hAm k n).union (MeasurableSet.iUnion fun n => hAm k n).compl
  have hBex (k : ℕ) (x : X) : ∃ n, B k x n := by
    by_cases h : ∃ n, A k x n
    · obtain ⟨n, hn⟩ := h; exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr h⟩
  let T (k : ℕ) (p : X × Y) : ℝ := S (Nat.find (hBex k p.1)) p
  have hT (k : ℕ) : Measurable (T k) := by
    have hN : Measurable fun x => Nat.find (hBex k x) := measurable_find (hBex k) (hBm k)
    have hu : Measurable fun q : ℕ × (X × Y) => S q.1 q.2 := measurable_from_prod_countable_right hS
    exact hu.comp ((hN.comp measurable_fst).prodMk measurable_id)
  refine ⟨fun p => limUnder atTop fun k => T k p, (StronglyMeasurable.limUnder (l := atTop)
    fun k => (hT k).stronglyMeasurable).measurable, fun x hx => ?_⟩
  obtain ⟨I₀, hI₀⟩ := hx
  have hSx (n : ℕ) : Measurable fun y => S n (x,y) := (hS n).comp measurable_prodMk_left
  have hI₀m : AEMeasurable I₀ (κ x) := hI₀.aemeasurable fun n => (hSx n).aemeasurable
  let I := hI₀m.mk I₀
  have hIm : Measurable I := hI₀m.measurable_mk
  have hI : TendstoInMeasure (κ x) (fun n y => S n (x,y)) atTop I := hI₀.congr_right hI₀m.ae_eq_mk
  have hd := lintegral_min_edist_tendsto hI
  let d (n : ℕ) : ℝ≥0∞ := ∫⁻ y, min 1 (edist (S n (x,y)) (I y)) ∂κ x
  have hAx (k : ℕ) : ∃ n, A k x n := by
    have hp : 0 < (2⁻¹ : ℝ≥0∞)^k/2 := ENNReal.half_pos (pow_ne_zero _ (by simp))
    obtain ⟨n, hn⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hd _ hp)
    refine ⟨n, fun m hm => ?_⟩
    calc e n m x ≤ ∫⁻ y, (min 1 (edist (S n (x,y)) (I y)) + min 1 (edist (S m (x,y)) (I y))) ∂κ x := by
          refine lintegral_mono fun y => ?_
          rw [edist_comm (S m (x,y)) (I y)]
          exact min_edist_triangle _ _ _
      _ = d n + d m := lintegral_add_left (measurable_const.min ((hSx n).edist hIm)) _
      _ ≤ (2⁻¹ : ℝ≥0∞)^k/2 + (2⁻¹ : ℝ≥0∞)^k/2 := add_le_add (hn n le_rfl) (hn m hm)
      _ = _ := ENNReal.add_halves _
  have hTd (k : ℕ) : ∫⁻ y, min 1 (edist (T k (x,y)) (I y)) ∂κ x ≤ (2⁻¹ : ℝ≥0∞)^k := by
    have hN : A k x (Nat.find (hBex k x)) := (Nat.find_spec (hBex k x)).resolve_right (not_not.2 (hAx k))
    set n := Nat.find (hBex k x) with hn
    have hle : ∀ᶠ m in atTop, d n ≤ (2⁻¹ : ℝ≥0∞)^k + d m := by
      filter_upwards [eventually_ge_atTop n] with m hm
      calc d n ≤ ∫⁻ y, (min 1 (edist (S n (x,y)) (S m (x,y))) + min 1 (edist (S m (x,y)) (I y))) ∂κ x :=
            lintegral_mono fun y => min_edist_triangle _ _ _
        _ = e n m x + d m := lintegral_add_left (measurable_const.min ((hSx n).edist (hSx m))) _
        _ ≤ _ := by gcongr; exact hN m hm
    have hlim : Tendsto (fun m => (2⁻¹ : ℝ≥0∞)^k + d m) atTop (𝓝 ((2⁻¹ : ℝ≥0∞)^k + 0)) :=
      tendsto_const_nhds.add hd
    rw [add_zero] at hlim
    exact ge_of_tendsto hlim hle
  have hTx (k : ℕ) : Measurable fun y => T k (x,y) := (hT k).comp measurable_prodMk_left
  have hsum : ∫⁻ y, ∑' k, min 1 (edist (T k (x,y)) (I y)) ∂κ x ≠ ⊤ := by
    rw [lintegral_tsum fun k => (measurable_const.min ((hTx k).edist hIm)).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hTd)
    rw [ENNReal.tsum_geometric]
    simp
  have hae : ∀ᵐ y ∂κ x, Tendsto (fun k => T k (x,y)) atTop (𝓝 (I y)) := by
    filter_upwards [ae_lt_top (Measurable.tsum fun k =>
      measurable_const.min ((hTx k).edist hIm)) hsum] with y hy
    have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
    rw [tendsto_iff_edist_tendsto_0]
    rw [ENNReal.tendsto_nhds_zero] at h0 ⊢
    intro ε hε
    filter_upwards [h0 (min ε 2⁻¹) (lt_min hε (by simp))] with k hk
    rcases le_total 1 (edist (T k (x,y)) (I y)) with h | h
    · rw [min_eq_left h] at hk
      exact absurd (hk.trans (min_le_right _ _)) (by simp)
    · rw [min_eq_right h] at hk
      exact hk.trans (min_le_left _ _)
  exact hI.congr_right (hae.mono fun y hy => hy.limUnder_eq.symm)

end IGBlueprint.Lib.N21_1Parts
