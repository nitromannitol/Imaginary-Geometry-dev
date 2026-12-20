import IGBlueprint.Lib.N35_2UniformHit
import IGBlueprint.Lib.N35_2FusionCost
import IGBlueprint.Lib.N35_2LastGapReturns
import IGBlueprint.Lib.N21_1PairWindowRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.LbMean

/-- In the subcritical range all angular labels reach the driving point
simultaneously in finite radial time. -/
theorem ae_subcritical_full_fusion {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (hc : -2 < a.total) (hsub : a.total < q/2-2) :
    ∀ᵐ r ∂radial q μ a, ∃ t : ℝ≥0, ∀ i : a.Idx, r.gap a i t = 0 := by
  by_cases hn : 0 < a.data.length
  · let j := lastLabel a hn
    have hj : ∀ i, i ≤ j := le_lastLabel a hn
    let s := a.gap j
    have hsrange : s ∈ Icc 0 (2*π) := ha.1.2 j
    obtain ⟨P,hP,F,X,hX,hXc,hLaw⟩ := exists_radialCode_experiment (μ := μ) hq ha.1 (legal_not_killed ha)
    letI : IsProbabilityMeasure P := hP
    rw [←hLaw]
    apply ae_radial_of_experiment hX.2.1 hXc
    have hinit (x) (hx : (X x).solves q μ a (codeNoise · x)) (i : a.Idx) : (X x).gap a i 0 = a.gap i := by
      obtain ⟨hw,hv⟩ := radial_initial_state hx (codeNoise_zero x)
      simp [Radial.gap,CircleWord.gap,hw,hv i]
    have hall (x) (hx : (X x).solves q μ a (codeNoise · x)) (t : ℝ≥0)
        (ht : (X x).gap a j t = 0) (i : a.Idx) : (X x).gap a i t = 0 := by
      have h := (ordered_cut_iff a (X x) t).1 (hx.2 t (by simp [life_top_of_legal ha hx])).1
      exact le_antisymm (ht ▸ h.1 (hj i)) (h.2 i).1
    by_cases hs0 : s = 0
    · filter_upwards [hX.2.2.2.2] with x hx
      exact ⟨0,hall x hx 0 ((hinit x hx j).trans hs0)⟩
    have hspos := lt_of_le_of_ne hsrange.1 (Ne.symm hs0)
    let G := (toMeasurable P {x | ¬(X x).solves q μ a (codeNoise · x)})ᶜ
    let H := usualAugmentation F P
    have hnull : P Gᶜ = 0 := by
      simp only [G,compl_compl,measure_toMeasurable]
      exact ae_iff.1 hX.2.2.2.2
    have hGa : ∀ᵐ x ∂P, x ∈ G := ae_iff.2 hnull
    have hG : MeasurableSet[H 0] G :=
      (Ito.measurableSet_usualAugmentation_of_null (measurableSet_toMeasurable _ _) (by simpa only [G,compl_compl] using hnull) 0).compl
    have hsol (x) (hx : x ∈ G) : (X x).solves q μ a (codeNoise · x) := by
      by_contra hb
      exact hx (subset_toMeasurable _ _ hb)
    have htop (x) (hx : x ∈ G) := life_top_of_legal ha (hsol x hx)
    have hB := Ito.isFilteredBrownianReal_usualAugmentation hX.2.2.1
    have hBadapt : StronglyAdapted H codeNoise := fun t => (hB.2.1 t).stronglyMeasurable
    have hXa : Adapted H (fun t x => (X x).past t) :=
      fun t => (hX.2.2.2.1 t).mono (Ito.le_usualAugmentation F P t) le_rfl
    have hgapm (i : a.Idx) (t : ℝ≥0) : Measurable[H t] (fun x => (X x).gap a i t) := by
      have hw : Measurable[H t] (fun x => (X x).W (min t t)) := (measurable_pi_apply t).comp (hXa t).fst
      have hv : Measurable[H t] (fun x => (X x).V i.val (min t t)) :=
        (measurable_pi_apply t).comp ((measurable_pi_apply i.val).comp (hXa t).snd.fst)
      have hw' : Measurable[H t] (fun x => (X x).W t) := by simpa only [min_self] using hw
      have hv' : Measurable[H t] (fun x => (X x).V i.val t+a.offset i) := by simpa only [min_self] using hv.add_const (a.offset i)
      exact hv'.sub hw'
    have hgapc (i : a.Idx) (x) : Continuous ((X x).gap a i) := ((hXc x).2 i.val |>.add continuous_const).sub (hXc x).1
    let S := fun t x => if x ∈ G then (X x).gap a j t else s
    have hSa : StronglyAdapted H S := fun t => (Measurable.ite (H.mono zero_le _ hG) (hgapm j t) measurable_const).stronglyMeasurable
    have hSc (x) : Continuous (S · x) := by
      by_cases hx : x ∈ G
      · simpa [S,hx] using hgapc j x
      · simpa [S,hx] using (continuous_const : Continuous (fun _ : ℝ≥0 => s))
    have hS0 (x) : S 0 x = s := by
      by_cases hx : x ∈ G
      · simp [S,hx,s,hinit x (hsol x hx) j]
      · simp [S,hx]
    have hSrange (x) (hx : x ∈ G) (t : ℝ≥0) : S t x ∈ Icc 0 (2*π) := by
      simpa [S,hx] using ((ordered_cut_iff a (X x) t).1 ((hsol x hx).2 t (by simp [htop x hx])).1).2 j
    let d := fun (t : ℝ≥0) x => if x ∈ G then lastGapDrift q μ a (X x) j t else 0
    have hd_eq (x) (hx : x ∈ G) (u : ℝ) : d u.toNNReal x = lastGapDrift q μ a (X x) j u := by simp [d,hx,lastGapDrift]
    have hcot : Measurable Real.cot := by
      rw [show Real.cot = (fun x : ℝ => Real.cos x / Real.sin x) from funext Real.cot_eq_cos_div_sin]
      exact Real.continuous_cos.measurable.div Real.continuous_sin.measurable
    have hpGap (i : a.Idx) : IsStronglyProgressive H (fun t x => (X x).gap a i t) :=
      (show StronglyAdapted H (fun t x => (X x).gap a i t) from fun t => (hgapm i t).stronglyMeasurable).isStronglyProgressive_of_continuous (hgapc i)
    have hpCot (i : a.Idx) : IsStronglyProgressive H (fun t x => Real.cot ((X x).gap a i t/2)) :=
      fun t => (hcot.comp ((hpGap i t).measurable.div_const 2)).stronglyMeasurable
    have hpG : IsStronglyProgressive H (fun t x => if x ∈ G then (1:ℝ) else 0) :=
      (show StronglyAdapted H (fun _ x => if x ∈ G then (1:ℝ) else 0) from fun t =>
        (Measurable.ite (H.mono zero_le _ hG) measurable_const measurable_const).stronglyMeasurable).isStronglyProgressive_of_continuous (fun _ => continuous_const)
    have hd : IsStronglyProgressive H d := by
      intro t
      letI : MeasurableSpace Sec2.Assembly.PCode := H t
      have hm : Measurable (fun z : Set.Iic t × _ => ∑ i : a.Idx, a.ρ i*Real.cot ((X z.2).gap a i z.1/2)) :=
        Finset.measurable_sum _ (fun i _ => measurable_const.mul (hpCot i t).measurable)
      have he := (((hpCot j t).measurable.sub_const (q*μ)).add (hm.div_const 2)).mul (hpG t).measurable
      convert he.stronglyMeasurable using 1
      ext z
      simp only [d,lastGapDrift,Real.toNNReal_coe]
      by_cases hz : z.2 ∈ G <;> simp [hz]
    have hdi (x) (hx : x ∈ G) (T : ℝ≥0) : IntervalIntegrable (fun u => d u.toNNReal x) volume 0 T := by
      simpa only [hd_eq x hx] using intervalIntegrable_lastGapDrift (hsol x hx) (htop x hx) j T
    let ε := fun n : ℕ => s/((n:ℝ)+1)
    have hε (n) : 0 < ε n := div_pos hspos (by positivity)
    have hε0 : Tendsto ε atTop (𝓝 0) := by
      simpa [ε,div_eq_mul_inv,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s
    have hεs (n) : ε n ≤ s := (div_le_self hspos.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    obtain ⟨σ,hσ,hσT,hσG,hbounds,hesc⟩ := lower_gap_localizations (P := P) hG hSa hSc hBadapt continuous_codeNoise codeNoise_zero hd hdi hε hε0
      (fun n x => (hS0 x).symm ▸ hεs n)
    let p := 2*(a.total+2)/q
    let l := 2*μ
    have hp : 0 < p := div_pos (by linarith) hq
    have hp' : p < 1 := (div_lt_one hq).2 (by linarith)
    have hrel : q*(-p) = -4*(1+a.total/2) := by dsimp [p]; field_simp [hq.ne']; ring
    have hll : q*l = 2*(q*μ) := by dsimp [l]; ring
    have hm (n) : Measurable (σ n) := measurable_of_Iic fun t => by
      have hh := H.le t _ (hσ n t)
      convert hh using 1
      ext x
      simp only [Set.mem_preimage,Set.mem_Iic,mem_setOf_eq,WithTop.coe_le_coe]
    have hmean (n) : (∫ x, (σ n x:ℝ) ∂P) ≤ (oscC l (-p)+fusionCost a p l)/g0C q l := by
      have hL := downLy (b2 := ε n) hq (by linarith : 0 ≤ 1+a.total/2) hll hrel
        (by linarith : -1 < -p) (by linarith : -p ≤ 1) (hε n)
      have hbound (x t) (ht : t ≤ σ n x) : S t x ∈ Icc 0 (2*π) ∧ S t x ∈ Icc (ε n) (2*π) ∧ |codeNoise t x| ≤ n := by
        by_cases hx : x ∈ G
        · have hr := hSrange x hx t
          have hh := hbounds n x hx t ht
          exact ⟨hr,⟨hh.1,hr.2⟩,hh.2.1⟩
        · have ht0 : t = 0 := le_antisymm (by simpa [hσG n x hx] using ht) zero_le
          simp only [ht0,hS0,codeNoise_zero,abs_zero]
          exact ⟨hsrange,⟨hεs n,hsrange.2⟩,Nat.cast_nonneg _⟩
      refine stopped_lyapunov_delay hB continuous_codeNoise hSa hSc (e := -Real.sqrt q) (by rw [neg_sq,Real.sq_sqrt hq.le]) hL (g0C_pos hq l)
        (hσ n) (T := n) (hσT n) (N := n) (Nat.cast_nonneg _) hbound (d := fun u x => d u.toNNReal x) (Kb := 2*(n:ℝ)) ?_ ?_ ?_ ?_
      · intro x
        by_cases hx : x ∈ G
        · exact hdi x hx _
        · rw [hσG n x hx,NNReal.coe_zero]
      · intro x t ht
        by_cases hx : x ∈ G
        · have he := lastGap_integral_equation (hsol x hx) (codeNoise_zero x) (htop x hx) j t
          simp only [S,hx,if_true,hinit x (hsol x hx) j,codeNoise_zero,mul_zero,sub_zero,hd_eq x hx]
          linarith
        · have ht0 : t = 0 := le_antisymm (by simpa [hσG n x hx] using ht) zero_le
          simp [ht0]
      · intro x
        by_cases hx : x ∈ G
        · have hi := hdi x hx (σ n x)
          have hprod : IntervalIntegrable (fun u => (d u.toNNReal x,(1:ℝ))) volume 0 (σ n x) :=
            ⟨hi.1.prodMk intervalIntegrable_const.1,hi.2.prodMk intervalIntegrable_const.2⟩
          have hI := intervalIntegral.integral_mono_on (σ n x).coe_nonneg
            hprod.norm (hi.abs.add intervalIntegrable_const)
            (fun u _ => by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_one]; exact max_le (le_add_of_nonneg_right (by norm_num)) (le_add_of_nonneg_left (abs_nonneg _)))
          rw [intervalIntegral.integral_add hi.abs intervalIntegrable_const,intervalIntegral.integral_const] at hI
          have hh := (hbounds n x hx (σ n x) le_rfl).2.2
          simp only [sub_zero,smul_eq_mul,mul_one] at hI
          have htime : (σ n x : ℝ) ≤ (n:ℝ) := by exact_mod_cast hσT n x
          exact hI.trans (by linarith [hh,htime])
        · simp [hσG n x hx]
      · filter_upwards [hGa] with x hx
        simp only [S,hx,if_true,hd_eq x hx]
        exact integrated_fusion_generator (hsol x hx) (htop x hx) hj hq hc hp hp' hll hrel (hε n) (σ n x)
          (fun t ht => by simpa only [S,hx,if_true] using (hbounds n x hx t ht).1)
    have hhit := hit_of_uniform_mean hm hσT hGa (fun x hx t => (hSrange x hx t).1) hesc hmean
    filter_upwards [hhit,hGa] with x ⟨t,ht⟩ hx
    exact ⟨t,hall x (hsol x hx) t (by simpa [S,hx] using ht)⟩
  · exact ae_of_all _ fun r => ⟨0,fun i => False.elim (hn (Nat.zero_lt_of_lt i.isLt))⟩

end IGBlueprint.Lib.N35_2
