import IGBlueprint.Lib.N29_4WeightedNoise
import IGBlueprint.Lib.N29_4LogGap
import IGBlueprint.Lib.N29_4

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open MathFin

/-- A bounded nonnegative normalized gap cannot enter from zero when its
normalized drift is bounded above by a strictly negative multiple of
the logarithmic clock. The estimate uses predictable increment sums and
Fatou, and allows integrable singular force drifts at the boundary. -/
theorem no_gap_entrance {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M D N H : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F P) {K : ℝ} (hK : 0 ≤ K)
    (hMb : ∀ᵐ x ∂P, ∀ t, |M t x| ≤ K)
    (hDa : StronglyAdapted F D) (hDc : ∀ x, Continuous (D · x))
    (hDmono : ∀ x, Monotone (D · x)) (hD0 : ∀ x, D 0 x = 0)
    (hNc : ∀ x, Continuous (N · x)) {T : ℝ≥0} (hT : 0 < T)
    (hpos : ∀ᵐ x ∂P, ∀ t : ℝ≥0, 0 < t → 0 < D t x)
    (hN : ∀ᵐ x ∂P, ∀ t, 0 ≤ N t x ∧ N t x ≤ D t x ∧ N t x = M t x+H t x)
    {d h : ℝ → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hpath : ∀ᵐ x ∂P, IntervalIntegrable (d · x) volume 0 T ∧ IntervalIntegrable (h · x) volume 0 T ∧
      (∀ u v : ℝ≥0, u ≤ v → v ≤ T → D v x-D u x = ∫ r in (u:ℝ)..(v:ℝ), d r x) ∧
      (∀ u v : ℝ≥0, u ≤ v → v ≤ T → H v x-H u x = ∫ r in (u:ℝ)..(v:ℝ), h r x) ∧
      ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc 0 (T:ℝ) →
        h r x-(N r.toNNReal x / D r.toNNReal x)*d r x ≤ -c*d r x) : False := by
  have estimate (s : ℝ≥0) (hs : 0 < s) (hst : s ≤ T) (δ : ℝ) (hδ : 0 < δ) :
      ∫⁻ x in {x | δ ≤ D s x}, ENNReal.ofReal (Real.log (D T x)-Real.log (D s x)) ∂P ≤ ENNReal.ofReal c⁻¹ := by
    let E := {x | δ ≤ D s x}
    have hE : MeasurableSet[F s] E := measurableSet_le measurable_const (hDa s).measurable
    have hEm := F.le s E hE
    let θ := fun t x => (max δ (D t x))⁻¹
    let X := fun t x => θ t x*N t x
    have hθa : StronglyAdapted F θ := fun t => ((measurable_const.max (hDa t).measurable).inv).stronglyMeasurable
    have hθc (x : Ω) : Continuous (θ · x) := (continuous_const.max (hDc x)).inv₀ fun t => (hδ.trans_le (le_max_left _ _)).ne'
    have hXc (x : Ω) : Continuous (X · x) := (hθc x).mul (hNc x)
    have hθb (t : ℝ≥0) (x : Ω) : 0 ≤ θ t x ∧ θ t x ≤ δ⁻¹ :=
      ⟨inv_nonneg.2 (hδ.le.trans (le_max_left _ _)),(inv_le_inv₀ (hδ.trans_le (le_max_left _ _)) hδ).2 (le_max_left _ _)⟩
    have hθmono (x : Ω) : Antitone (θ · x) := fun u v huv =>
      (inv_le_inv₀ (hδ.trans_le (le_max_left _ _)) (hδ.trans_le (le_max_left _ _))).2 (max_le_max_left _ (hDmono x huv))
    let J := fun x => X T x-X s x+(∫ r in (s:ℝ)..(T:ℝ), θ r.toNNReal x*X r.toNNReal x*d r x)-
      ∫ r in (s:ℝ)..(T:ℝ), θ r.toNNReal x*h r x
    have hpath' : ∀ᵐ x ∂P, x ∈ E →
        Tendsto (fun n : ℕ => ∑ k ∈ range n,
          θ (unifPartIcc s T n k) x*(M (unifPartIcc s T n (k+1)) x-M (unifPartIcc s T n k) x)) atTop (𝓝 (J x)) ∧
        -1+c*(Real.log (D T x)-Real.log (D s x)) ≤ J x := by
      filter_upwards [hN,hpath] with x hn hp he
      have hsT : (s:ℝ) ≤ T := by exact_mod_cast hst
      have hsub : uIcc (s:ℝ) T ⊆ uIcc (0:ℝ) T := by
        rw [uIcc_of_le hsT,uIcc_of_le (by positivity : (0:ℝ) ≤ T)]
        exact Icc_subset_Icc (by positivity) le_rfl
      have hdi := hp.1.mono_set hsub
      have hhi := hp.2.1.mono_set hsub
      have hDe (t : ℝ≥0) (ht : s ≤ t) : δ ≤ D t x := he.trans (hDmono x ht)
      have hinv (t : ℝ≥0) (ht : t ∈ Icc s T) : θ t x = (D t x)⁻¹ := by unfold θ; rw [max_eq_right (hDe t ht.1)]
      have hpos' (t : ℝ≥0) (ht : t ∈ Icc s T) : 0 < D t x := hδ.trans_le (hDe t ht.1)
      have hD' (u : ℝ≥0) (hu : u ∈ Icc s T) (v : ℝ≥0) (hv : v ∈ Icc s T) (huv : u ≤ v) := hp.2.2.1 u v huv hv.2
      have hH' (u : ℝ≥0) (hu : u ∈ Icc s T) (v : ℝ≥0) (hv : v ∈ Icc s T) (huv : u ≤ v) := hp.2.2.2.1 u v huv hv.2
      have hrel (t : ℝ≥0) (ht : t ∈ Icc s T) : D t x*X t x = M t x+H t x := by
        unfold X; rw [hinv t ht,←mul_assoc,mul_inv_cancel₀ (hpos' t ht).ne',one_mul,(hn t).2.2]
      have hθD (t : ℝ≥0) (ht : t ∈ Icc s T) : θ t x*D t x = 1 := by rw [hinv t ht,inv_mul_cancel₀ (hpos' t ht).ne']
      refine ⟨ratio_increment_limit (M := (M · x)) (D := (D · x)) (H := (H · x)) (X := (X · x)) (θ := (θ · x))
        (d := (d · x)) (h := (h · x)) (hXc x) (hθc x) hst hdi hhi hD' hH' hrel hθD,?_⟩
      have hlog := integral_log_gap (D := (D · x)) (θ := (θ · x)) (d := (d · x)) (hθc x) hst hdi hD' hpos' hinv
      have hXi (t : ℝ≥0) (ht : t ∈ Icc s T) : 0 ≤ X t x ∧ X t x ≤ 1 := by
        unfold X; rw [hinv t ht]
        exact ⟨mul_nonneg (inv_nonneg.2 (hpos' t ht).le) (hn t).1,
          (mul_le_mul_of_nonneg_left (hn t).2.1 (inv_nonneg.2 (hpos' t ht).le)).trans_eq (inv_mul_cancel₀ (hpos' t ht).ne')⟩
      have h1 : IntervalIntegrable (fun r : ℝ => θ r.toNNReal x*X r.toNNReal x*d r x) volume s T :=
        hdi.continuousOn_mul (((hθc x).mul (hXc x)).comp continuous_real_toNNReal).continuousOn
      have h2 : IntervalIntegrable (fun r : ℝ => θ r.toNNReal x*h r x) volume s T :=
        hhi.continuousOn_mul ((hθc x).comp continuous_real_toNNReal).continuousOn
      have h3 : IntervalIntegrable (fun r : ℝ => θ r.toNNReal x*d r x) volume s T :=
        hdi.continuousOn_mul ((hθc x).comp continuous_real_toNNReal).continuousOn
      have hineq : (∫ r in (s:ℝ)..(T:ℝ), c*(θ r.toNNReal x*d r x)) ≤
          ∫ r in (s:ℝ)..(T:ℝ), θ r.toNNReal x*X r.toNNReal x*d r x-θ r.toNNReal x*h r x := by
        apply intervalIntegral.integral_mono_ae_restrict hsT (h3.const_mul c) (h1.sub h2)
        change ∀ᵐ r ∂(volume.restrict (Icc (s:ℝ) T)), c*(θ r.toNNReal x*d r x) ≤ θ r.toNNReal x*X r.toNNReal x*d r x-θ r.toNNReal x*h r x
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hp.2.2.2.2] with r hr hrmem
        have hr0 : 0 < r := (show (0:ℝ) < s by exact_mod_cast hs).trans_le hrmem.1
        have hrI : r.toNNReal ∈ Icc s T := by
          constructor
          · exact_mod_cast (show (s:ℝ) ≤ r.toNNReal from by rw [Real.coe_toNNReal _ hr0.le]; exact hrmem.1)
          · exact Real.toNNReal_le_iff_le_coe.2 hrmem.2
        have hXeq : X r.toNNReal x = N r.toNNReal x / D r.toNNReal x := by unfold X; rw [hinv _ hrI,div_eq_mul_inv,mul_comm]
        have hle := mul_le_mul_of_nonneg_left (hr ⟨hr0,hrmem.2⟩) (hθb r.toNNReal x).1
        rw [←hXeq] at hle
        linarith
      rw [intervalIntegral.integral_const_mul,hlog,intervalIntegral.integral_sub h1 h2] at hineq
      change -1+c*(Real.log (D T x)-Real.log (D s x)) ≤ _
      unfold J
      linarith [(hXi T ⟨hst,le_rfl⟩).1,(hXi s ⟨le_rfl,hst⟩).2]
    obtain ⟨hJi,hJ0⟩ := integral_weighted_noise_zero (θ := θ) (J := J) (E := E) hM hK hMb hθa hθb hθmono hst hE
      (hpath'.mono fun x hx he => (hx he).1)
    have hJi' : Integrable J (P.restrict E) := (integrable_indicator_iff (f := J) hEm).1 hJi
    have hupper : ∀ᵐ x ∂(P.restrict E), Real.log (D T x)-Real.log (D s x) ≤ c⁻¹*(J x+1) := by
      rw [ae_restrict_iff' hEm]
      filter_upwards [hpath'] with x hx he
      rw [←div_eq_inv_mul,le_div_iff₀ hc]
      linarith [(hx he).2]
    have hnonneg : ∀ᵐ x ∂(P.restrict E), 0 ≤ c⁻¹*(J x+1) := by
      filter_upwards [hupper,ae_restrict_mem hEm] with x hx he
      refine (sub_nonneg.2 (Real.log_le_log (hδ.trans_le he) (hDmono x hst))).trans hx
    calc
      _ ≤ ∫⁻ x in E, ENNReal.ofReal (c⁻¹*(J x+1)) ∂P := lintegral_mono_ae (hupper.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal (∫ x in E, c⁻¹*(J x+1) ∂P) := (ofReal_integral_eq_lintegral_ofReal ((hJi'.add (integrable_const _)).const_mul _) hnonneg).symm
      _ ≤ ENNReal.ofReal c⁻¹ := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_const_mul,integral_add hJi' (integrable_const _),hJ0,zero_add,integral_const]
        simp only [smul_eq_mul,mul_one]
        exact mul_le_of_le_one_right (inv_nonneg.2 hc.le) (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using prob_le_one (μ := P) (s := E)))
  -- Remove the deterministic lower cut on the gap using monotone convergence.
  have estimate' (s : ℝ≥0) (hs : 0 < s) (hst : s ≤ T) :
      ∫⁻ x in {x | 0 < D s x}, ENNReal.ofReal (Real.log (D T x)-Real.log (D s x)) ∂P ≤ ENNReal.ofReal c⁻¹ := by
    let E := fun n : ℕ => {x | 1/((n:ℝ)+1) ≤ D s x}
    let Y := fun x => ENNReal.ofReal (Real.log (D T x)-Real.log (D s x))
    have hYm : Measurable Y := (Real.measurable_log.comp ((hDa T).mono (F.le T)).measurable |>.sub
      (Real.measurable_log.comp ((hDa s).mono (F.le s)).measurable)).ennreal_ofReal
    have hEm (n : ℕ) : MeasurableSet (E n) := measurableSet_le measurable_const ((hDa s).mono (F.le s)).measurable
    have hmono : Monotone E := by
      intro i j hij x hx
      change 1/((i:ℝ)+1) ≤ D s x at hx
      change 1/((j:ℝ)+1) ≤ D s x
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < (i:ℝ)+1) ?_).trans hx
      exact add_le_add_left (by exact_mod_cast hij : (i:ℝ) ≤ j) 1
    let G := fun n => (E n).indicator Y
    have hGm (n : ℕ) : Measurable (G n) := hYm.indicator (hEm n)
    have hGmono : Monotone G := fun i j hij => indicator_le_indicator_of_subset (hmono hij) (fun _ => bot_le)
    have heq : (fun x => ⨆ n, G n x) = {x | 0 < D s x}.indicator Y := by
      funext x
      by_cases hx : 0 < D s x
      · rw [indicator_of_mem (show x ∈ {x | 0 < D s x} from hx)]
        obtain ⟨n,hn⟩ := exists_nat_ge (D s x)⁻¹
        have he : x ∈ E n := by
          change 1/((n:ℝ)+1) ≤ D s x
          rw [div_le_iff₀ (by positivity)]
          have hh : 1 ≤ D s x * n := by
            calc 1 = D s x*(D s x)⁻¹ := (mul_inv_cancel₀ hx.ne').symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hn hx.le
          nlinarith
        refine le_antisymm (iSup_le fun i => ?_) ?_
        · change (E i).indicator Y x ≤ Y x
          by_cases hi : x ∈ E i <;> simp [hi]
        · exact (indicator_of_mem he Y).symm.le.trans (le_iSup (fun i => G i x) n)
      · rw [indicator_of_notMem (show x ∉ {x | 0 < D s x} from hx)]
        apply iSup_eq_bot.2
        intro n
        apply indicator_of_notMem
        intro hn
        exact hx ((by positivity : (0:ℝ) < 1/((n:ℝ)+1)).trans_le hn)
    rw [←lintegral_indicator (measurableSet_lt measurable_const ((hDa s).mono (F.le s)).measurable),←heq]
    change (∫⁻ x, ⨆ n, G n x ∂P) ≤ _
    rw [lintegral_iSup hGm hGmono]
    apply iSup_le
    intro n
    rw [lintegral_indicator (hEm n)]
    exact estimate s hs hst _ (by positivity)
  let s := fun n : ℕ => T/((n:ℝ≥0)+1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hst (n : ℕ) : s n ≤ T := by unfold s; exact div_le_self zero_le (by simp)
  have hden : Tendsto (fun n : ℕ => (n:ℝ≥0)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le) tendsto_natCast_atTop_atTop
  have hslim : Tendsto s atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.1
    have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa [s,NNReal.coe_div] using (tendsto_const_nhds (x := (T:ℝ))).div_atTop hh
  have hn := fatou_null P (A := univ) MeasurableSet.univ
    (Ak := fun n => {x | 0 < D (s n) x}) (fun n => measurableSet_lt measurable_const ((hDa _).mono (F.le _)).measurable)
    (Y := fun n x => ENNReal.ofReal (Real.log (D T x)-Real.log (D (s n) x)))
    (fun n => ((Real.measurable_log.comp ((hDa T).mono (F.le T)).measurable).sub
      (Real.measurable_log.comp ((hDa _).mono (F.le _)).measurable)).ennreal_ofReal)
    ENNReal.ofReal_lt_top (fun n => estimate' _ (hs n) (hst n)) ?_
  · rw [measure_univ] at hn; exact one_ne_zero hn
  · filter_upwards [hpos] with x hx _
    refine ⟨Eventually.of_forall fun n => hx _ (hs n),?_⟩
    have hDlim : Tendsto (fun n => D (s n) x) atTop (𝓝 0) := by
      simpa [Function.comp_def,hD0 x] using (hDc x).continuousAt.tendsto.comp hslim
    have hDlim' : Tendsto (fun n => D (s n) x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hDlim,Eventually.of_forall fun n => hx _ (hs n)⟩
    exact ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hDlim')))

end IGBlueprint.Lib.N29_4
