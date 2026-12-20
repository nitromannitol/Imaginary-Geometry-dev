import IGBlueprint.Lib.N21_1PairMarkedSubdivisionLaw
import IGBlueprint.Lib.N21_1PairMarkedCornerGeometry
import IGBlueprint.Lib.N21_1PairCornerTest

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open LP.LP4HB IGBlueprint.Lib.StrongW

/-- The positive-width expectation comparison passes to a two-sided
corner at any finite localization stop. The paths are observed in the
original clock and only use independent increments after each positive
deterministic cut. -/
theorem marked_corner_test_equal {Ω : Type} {ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x)
    {ψ : MarkedPairState ι → ℝ} {Lip : ℝ≥0} (hψ : LipschitzWith Lip ψ)
    {Mb A A₀ : ℝ} (hMb : 0 ≤ Mb) (hA : 1 ≤ A) (hA₀ : 0 ≤ A₀)
    (hψb : ∀ v, |ψ v| ≤ Mb)
    (hψsupp : ∀ v : MarkedPairState ι, A < v.1+v.2.1 → ψ v = 0)
    {z : Ω → MarkedPairState ι} (hz : ∀ ω, (z ω).1 = 0 ∧ (z ω).2.1 = 0)
    (U₁ U₂ : IterPaths F z)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, τ ω ≤ T)
    (hpath : ∀ᵐ ω ∂P, 0 < τ ω ∧
      MarkedPairPath q μ l r R dr (B · ω) (U₁.1 · ω) (τ ω) ∧
      MarkedPairPath q μ l r R dr (B · ω) (U₂.1 · ω) (τ ω) ∧
      ∀ t ≤ τ ω, ‖U₁.1 t ω‖ ≤ A₀ ∧ ‖U₂.1 t ω‖ ≤ A₀) :
    ∀ᵐ ω ∂P, ψ (U₁.1 (τ ω) ω) = ψ (U₂.1 (τ ω) ω) := by
  classical
  obtain ⟨w⟩ := exists_wts hr hl
  obtain ⟨K,hK,hgen⟩ := w.exists_genBound hr hl (markedK_nonneg q μ l r dr)
  obtain ⟨C,hC,hcompare⟩ := marked_subdivision_expectation (Ω := Ω) (P := P)
    hq hl hr w dr hR hRb hRp hK hgen hψ hMb hA hψb hψsupp
  let G (ω : Ω) := 0 < τ ω ∧
      MarkedPairPath q μ l r R dr (B · ω) (U₁.1 · ω) (τ ω) ∧
      MarkedPairPath q μ l r R dr (B · ω) (U₂.1 · ω) (τ ω) ∧
      ∀ t ≤ τ ω, ‖U₁.1 t ω‖ ≤ A₀ ∧ ‖U₂.1 t ω‖ ≤ A₀
  let E := (toMeasurable P {ω | ¬G ω})ᶜ
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEa : ∀ᵐ ω ∂P, ω ∈ E := by
    rw [ae_iff,show {ω | ω ∉ E} = toMeasurable P {ω | ¬G ω} by ext ω; simp [E],measure_toMeasurable]
    exact ae_iff.1 hpath
  have hE0 : MeasurableSet[F 0] E := by
    simpa only [compl_compl] using (hnull Eᶜ hEm.compl (ae_iff.1 hEa)).compl
  have hEg (ω : Ω) (hω : ω ∈ E) : G ω := by
    by_contra he
    exact hω (subset_toMeasurable P _ he)
  let a (n : ℕ) : ℝ≥0 := T/(n+1:ℕ)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haT (n : ℕ) : a n ≤ T := by
    dsimp [a]
    exact div_le_self zero_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  let D (n : ℕ) := {ω | ω ∈ E ∧ a n < τ ω}
  have hDm (n : ℕ) : MeasurableSet[F (a n)] (D n) := by
    have hstop : MeasurableSet[F (a n)] {ω | τ ω ≤ a n} := by
      simpa only [WithTop.coe_le_coe] using hτ (a n)
    have he : {ω | a n < τ ω} = {ω | τ ω ≤ a n}ᶜ := by ext ω; simp [not_le]
    have heD : D n = E ∩ {ω | a n < τ ω} := by ext ω; simp [D]
    rw [heD,he]
    exact (F.mono zero_le _ hE0).inter hstop.compl
  let f (ω : Ω) := |ψ (U₁.1 (τ ω) ω)-ψ (U₂.1 (τ ω) ω)|
  let fₙ (n : ℕ) := (D n).indicator f
  have hRead (U : IterPaths F z) : Measurable (fun ω => ψ (U.1 (τ ω) ω)) := by
    have hh := adapted_stop (Y := fun t ω => ψ (U.1 t ω))
      (fun t => (hψ.continuous.measurable.comp (U.2.1 t)).stronglyMeasurable)
      (fun ω => hψ.continuous.comp (U.2.2.1 ω)) hτ T
    have hm := hh.measurable.mono (F.le T) le_rfl
    simpa only [min_eq_right (hτT _)] using hm
  have hfm : Measurable f := ((hRead U₁).sub (hRead U₂)).abs
  have hfb (ω : Ω) : |f ω| ≤ 2*Mb := by
    rw [abs_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (by linarith [hψb (U₁.1 (τ ω) ω),hψb (U₂.1 (τ ω) ω)])
  have hfi : Integrable f P := (integrable_const _).mono' hfm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfb ω)
  let s (n : ℕ) (ω : Ω) := if ω ∈ D n then
    max ((U₁.1 (a n) ω).1+(U₁.1 (a n) ω).2.1) ((U₂.1 (a n) ω).1+(U₂.1 (a n) ω).2.1) else 0
  have hsm (n : ℕ) : Measurable (s n) := by
    exact (Measurable.ite (F.le _ _ (hDm n))
      ((((U₁.2.1 _).fst.add (U₁.2.1 _).snd.fst).mono (F.le _) le_rfl).max
        (((U₂.2.1 _).fst.add (U₂.2.1 _).snd.fst).mono (F.le _) le_rfl)) measurable_const)
  have hs₀ (n : ℕ) (ω : Ω) : 0 ≤ s n ω := by
    by_cases hω : ω ∈ D n
    · have hn := ((hEg ω hω.1).2.1).nonneg (a n) hω.2.le
      exact (add_nonneg hn.1 hn.2).trans (by simp [s,hω])
    · simp [s,hω]
  have hsA (n : ℕ) (ω : Ω) : s n ω ≤ 2*A₀ := by
    by_cases hω : ω ∈ D n
    · obtain ⟨h1,h2⟩ := (hEg ω hω.1).2.2.2 (a n) hω.2.le
      simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at h1 h2
      simp only [s,hω,if_true,max_le_iff]
      constructor <;> linarith [le_abs_self (U₁.1 (a n) ω).1,le_abs_self (U₁.1 (a n) ω).2.1,
        le_abs_self (U₂.1 (a n) ω).1,le_abs_self (U₂.1 (a n) ω).2.1,h1.1,h1.2.1,h2.1,h2.2.1]
    · simp [s,hω,hA₀]
  have halim : Tendsto a atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.1
    refine ((tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    change (T:ℝ)/((n+1:ℕ):ℝ) = (a n:ℝ)
    simp only [a,NNReal.coe_div,NNReal.coe_natCast]
  have hEev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ D n := by
    filter_upwards [hEa] with ω hw
    filter_upwards [halim.eventually_lt_const (hEg ω hw).1] with n hn
    exact ⟨hw,hn⟩
  have hslim : ∀ᵐ ω ∂P, Tendsto (fun n => s n ω) atTop (𝓝 0) := by
    filter_upwards [hEev] with ω hw
    have h1 := (((U₁.2.2.1 ω).fst.add (U₁.2.2.1 ω).snd.fst).continuousAt (x := 0)).tendsto.comp halim
    have h2 := (((U₂.2.2.1 ω).fst.add (U₂.2.2.1 ω).snd.fst).continuousAt (x := 0)).tendsto.comp halim
    have hh : Tendsto (fun n => max ((U₁.1 (a n) ω).1+(U₁.1 (a n) ω).2.1) ((U₂.1 (a n) ω).1+(U₂.1 (a n) ω).2.1)) atTop
        (𝓝 (max ((U₁.1 0 ω).1+(U₁.1 0 ω).2.1) ((U₂.1 0 ω).1+(U₂.1 0 ω).2.1))) := h1.max h2
    rw [U₁.2.2.2,U₂.2.2.2,(hz ω).1,(hz ω).2,add_zero,max_self] at hh
    refine hh.congr' ?_
    filter_upwards [hw] with n hn
    simp only [s,hn,if_true]
  let C' := C*Real.exp (K*T)*(2*(1+2*(dr.Mmarks:ℝ)*(1+(T:ℝ)))*2^w.α*(2/(1-w.α)))
  have hα : 0 < w.α := by linarith [w.hc,w.hcα]
  have hden : 0 ≤ 2/(1-w.α) := div_nonneg (by norm_num) (sub_nonneg.2 w.hα1.le)
  have hC' : 0 ≤ C' := by
    dsimp [C']
    exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (mul_nonneg (by positivity) hden)
  have hest (n : ℕ) : (∫ ω, fₙ n ω ∂P) ≤ C'*∫ ω, (s n ω)^(1-w.α) ∂P := by
    let a' := a n
    let m := min 1 (Real.sqrt (8*(a':ℝ)))
    have hm : 0 < m := lt_min one_pos (Real.sqrt_pos.2 (by positivity : 0 < 8*(a':ℝ)))
    let z₁' (ω : Ω) := if ω ∈ D n then U₁.1 a' ω else (m,(0,0))
    let z₂' (ω : Ω) := if ω ∈ D n then U₂.1 a' ω else (m,(0,0))
    have hzm₁ : Measurable[shiftFiltration F a' 0] z₁' := by
      change Measurable[F (a'+0)] z₁'
      rw [add_zero]
      exact Measurable.ite (hDm n) (U₁.2.1 a') measurable_const
    have hzm₂ : Measurable[shiftFiltration F a' 0] z₂' := by
      change Measurable[F (a'+0)] z₂'
      rw [add_zero]
      exact Measurable.ite (hDm n) (U₂.2.1 a') measurable_const
    have hz₁' (ω : Ω) : 0 ≤ (z₁' ω).1 ∧ 0 ≤ (z₁' ω).2.1 := by
      by_cases hω : ω ∈ D n
      · simpa only [z₁',hω,if_true] using (hEg ω hω.1).2.1.nonneg a' hω.2.le
      · simp [z₁',hω,hm.le]
    have hz₂' (ω : Ω) : 0 ≤ (z₂' ω).1 ∧ 0 ≤ (z₂' ω).2.1 := by
      by_cases hω : ω ∈ D n
      · simpa only [z₂',hω,if_true] using (hEg ω hω.1).2.2.1.nonneg a' hω.2.le
      · simp [z₂',hω,hm.le]
    have hgeo (ω : Ω) (hω : ω ∈ D n) :
        Real.sqrt (8*(a':ℝ)) ≤ (U₁.1 a' ω).1+(U₁.1 a' ω).2.1 ∧
        Real.sqrt (8*(a':ℝ)) ≤ (U₂.1 a' ω).1+(U₂.1 a' ω).2.1 ∧
        ‖U₁.1 a' ω-U₂.1 a' ω‖ ≤ (1+2*(dr.Mmarks:ℝ)*(1+(T:ℝ)))*
          ((U₁.1 a' ω).1+(U₁.1 a' ω).2.1+((U₂.1 a' ω).1+(U₂.1 a' ω).2.1)) := by
      have hp := hEg ω hω.1
      have hh := marked_corner_geometry hq hR.continuous hRp dr hp.2.1 hp.2.2.1
        (U₁.2.2.1 ω) (U₂.2.2.1 ω)
        (by rw [U₁.2.2.2,U₂.2.2.2]) (by rw [U₁.2.2.2]; exact (hz ω).1)
        (by rw [U₁.2.2.2]; exact (hz ω).2) a' hω.2.le
      have hn := hp.2.1.nonneg a' hω.2.le
      have hn' := hp.2.2.1.nonneg a' hω.2.le
      exact ⟨hh.1,hh.2.1,hh.2.2.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hτT ω)) (by positivity : 0 ≤ 2*(dr.Mmarks:ℝ))])
        (add_nonneg (add_nonneg hn.1 hn.2) (add_nonneg hn'.1 hn'.2)))⟩
    have hw₁' (ω : Ω) : m ≤ (z₁' ω).1+(z₁' ω).2.1 := by
      by_cases hω : ω ∈ D n
      · simp only [z₁',hω,if_true]
        exact (min_le_right _ _).trans (hgeo ω hω).1
      · simp [z₁',hω]
    have hw₂' (ω : Ω) : m ≤ (z₂' ω).1+(z₂' ω).2.1 := by
      by_cases hω : ω ∈ D n
      · simp only [z₂',hω,if_true]
        exact (min_le_right _ _).trans (hgeo ω hω).2.1
      · simp [z₂',hω]
    have hb₁' (ω : Ω) : ‖z₁' ω‖ ≤ max A₀ 1 := by
      by_cases hω : ω ∈ D n
      · simp only [z₁',hω,if_true]
        exact ((hEg ω hω.1).2.2.2 a' hω.2.le).1.trans (le_max_left _ _)
      · simp only [z₁',hω,if_false,Prod.norm_def,Real.norm_eq_abs,abs_zero,norm_zero,max_self,abs_of_pos hm,max_eq_left hm.le]
        exact (min_le_left _ _).trans (le_max_right _ _)
    have hb₂' (ω : Ω) : ‖z₂' ω‖ ≤ max A₀ 1 := by
      by_cases hω : ω ∈ D n
      · simp only [z₂',hω,if_true]
        exact ((hEg ω hω.1).2.2.2 a' hω.2.le).2.trans (le_max_left _ _)
      · simp only [z₂',hω,if_false,Prod.norm_def,Real.norm_eq_abs,abs_zero,norm_zero,max_self,abs_of_pos hm,max_eq_left hm.le]
        exact (min_le_left _ _).trans (le_max_right _ _)
    let B' (t : ℝ≥0) (ω : Ω) := B (a'+t) ω-B a' ω
    have hB' : IsFilteredBrownianReal (shiftFiltration F a') B' P := isFilteredBrownianReal_shift hB a'
    have hBc' (ω : Ω) : Continuous (B' · ω) :=
      ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have hB₀' (ω : Ω) : B' 0 ω = 0 := by simp [B']
    obtain ⟨V₁,hV₁⟩ := exists_marked_positive_width (μ := μ) (l := l) (r := r) hq hl hr hm
      hzm₁ hz₁' hw₁' (null_shift a' hnull) hB' hBc' hB₀' dr hR hRb hRp T
    obtain ⟨V₂,hV₂⟩ := exists_marked_positive_width (μ := μ) (l := l) (r := r) hq hl hr hm
      hzm₂ hz₂' hw₂' (null_shift a' hnull) hB' hBc' hB₀' dr hR hRb hRp T
    let ξ (ω : Ω) := τ ω-a'
    have hξ : IsStoppingTime (shiftFiltration F a') (fun ω => (ξ ω : WithTop ℝ≥0)) := isStoppingTime_sub_shift hτ a'
    have hξT (ω : Ω) : ξ ω ≤ T := (tsub_le_self.trans (hτT ω))
    have hstat := hcompare (F := shiftFiltration F a') hm (by positivity : 0 ≤ max A₀ 1)
      hzm₁ hzm₂ hz₁' hz₂' hw₁' hw₂' hb₁' hb₂' (null_shift a' hnull) hB' hBc' hB₀'
      (scaled_filteredBrownian_martingale hB' (Real.sqrt q)) hξ hξT V₁ V₂ hV₁ hV₂
    -- The extended solutions agree with the actual shifted paths up to
    -- the common stop on D n, and with each other on its complement.
    have htestEq : (fun ω => |ψ (V₁.1 (ξ ω) ω)-ψ (V₂.1 (ξ ω) ω)|) =ᵐ[P] fₙ n := by
      filter_upwards [hV₁,hV₂] with ω hv₁ hv₂
      by_cases hω : ω ∈ D n
      · have hg := hEg ω hω.1
        have haτ : a'+ξ ω = τ ω := add_tsub_cancel_of_le hω.2.le
        have hshift₁ := hg.2.1.shift hq (show a'+ξ ω ≤ τ ω from haτ.le) (U₁.2.2.1 ω) hR.continuous
        have hshift₂ := hg.2.2.1.shift hq (show a'+ξ ω ≤ τ ω from haτ.le) (U₂.2.2.1 ω) hR.continuous
        have he₁ : V₁.1 0 ω = U₁.1 (a'+0) ω := by rw [V₁.2.2.2]; simp [z₁',hω]
        have he₂ : V₂.1 0 ω = U₂.1 (a'+0) ω := by rw [V₂.2.2.2]; simp [z₂',hω]
        have h1 := marked_pair_uniqueness hq hl hr dr hR hRb hRp (hv₁.restrict (hξT ω)) hshift₁
          (V₁.2.2.1 ω) ((U₁.2.2.1 ω).comp (continuous_const.add continuous_id)) he₁
          (by rw [V₁.2.2.2]; exact hm.trans_le (hw₁' ω)) (ξ ω) le_rfl
        have h2 := marked_pair_uniqueness hq hl hr dr hR hRb hRp (hv₂.restrict (hξT ω)) hshift₂
          (V₂.2.2.1 ω) ((U₂.2.2.1 ω).comp (continuous_const.add continuous_id)) he₂
          (by rw [V₂.2.2.2]; exact hm.trans_le (hw₂' ω)) (ξ ω) le_rfl
        have he₁' : V₁.1 (ξ ω) ω = U₁.1 (τ ω) ω := by rw [← haτ]; exact h1
        have he₂' : V₂.1 (ξ ω) ω = U₂.1 (τ ω) ω := by rw [← haτ]; exact h2
        simp [fₙ,f,hω,he₁',he₂']
      · have he : V₁.1 0 ω = V₂.1 0 ω := by rw [V₁.2.2.2,V₂.2.2.2]; simp [z₁',z₂',hω]
        have heq := marked_pair_uniqueness hq hl hr dr hR hRb hRp hv₁ hv₂ (V₁.2.2.1 ω) (V₂.2.2.1 ω) he
          (by rw [V₁.2.2.2]; exact hm.trans_le (hw₁' ω)) (ξ ω) (hξT ω)
        simp [fₙ,hω,heq]
    let d (ω : Ω) := ‖z₁' ω-z₂' ω‖
    let s₁ (ω : Ω) := (z₁' ω).1+(z₁' ω).2.1
    let s₂ (ω : Ω) := (z₂' ω).1+(z₂' ω).2.1
    let g (ω : Ω) := d ω*((max (s₁ ω) (s₂ ω)/2)^(-w.α)*(2/(1-w.α)))
    let C₀ := 2*(1+2*(dr.Mmarks:ℝ)*(1+(T:ℝ)))*2^w.α*(2/(1-w.α))
    have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; exact mul_nonneg (by positivity) hden
    have hbound (ω : Ω) : g ω ≤ C₀*(s n ω)^(1-w.α) := by
      by_cases hω : ω ∈ D n
      · have hd := (hgeo ω hω).2.2
        have hd' : d ω ≤ (1+2*(dr.Mmarks:ℝ)*(1+(T:ℝ)))*(s₁ ω+s₂ ω) := by
          simpa only [d,s₁,s₂,z₁',z₂',hω,if_true] using hd
        have hh := corner_mesh_cost_bound (hm.trans_le (hw₁' ω)) (hm.trans_le (hw₂' ω)) hα w.hα1 hd'
          (by positivity : 0 ≤ 1+2*(dr.Mmarks:ℝ)*(1+(T:ℝ)))
        simpa only [g,C₀,s,s₁,s₂,z₁',z₂',hω,if_true] using hh
      · simp only [g,d,s,z₁',z₂',hω,if_false,sub_self,norm_zero,zero_mul]
        exact mul_nonneg hC₀ (Real.rpow_nonneg (le_refl (0:ℝ)) _)
    have hgm : Measurable g := by
      have hm₁ := hzm₁.mono ((shiftFiltration F a').le 0) le_rfl
      have hm₂ := hzm₂.mono ((shiftFiltration F a').le 0) le_rfl
      unfold g d s₁ s₂
      fun_prop
    have hsi : Integrable (fun ω => (s n ω)^(1-w.α)) P := (integrable_const ((2*A₀)^(1-w.α))).mono'
      (((hsm n).pow_const _).aestronglyMeasurable) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hs₀ n ω) _)]
        exact Real.rpow_le_rpow (hs₀ n ω) (hsA n ω) (sub_nonneg.2 w.hα1.le))
    have hg₀ (ω : Ω) : 0 ≤ g ω := by
      have hs : 0 ≤ max (s₁ ω) (s₂ ω)/2 := div_nonneg ((hm.le.trans (hw₁' ω)).trans (le_max_left _ _)) (by norm_num)
      exact mul_nonneg (by dsimp [d]; positivity) (mul_nonneg (Real.rpow_nonneg hs _) hden)
    have hgi : Integrable g P := (hsi.const_mul C₀).mono' hgm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hg₀ ω)]; exact hbound ω)
    have hstat' : (∫ ω, fₙ n ω ∂P) ≤ C*Real.exp (K*T)*∫ ω, g ω ∂P := by
      rw [← integral_congr_ae htestEq]
      exact hstat
    exact hstat'.trans (by
      have hh := integral_mono hgi (hsi.const_mul C₀) hbound
      rw [integral_const_mul] at hh
      refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hC (Real.exp_pos (K*T)).le)).trans_eq ?_
      dsimp [C',C₀]
      ring)
  have hflim : Tendsto (fun n => ∫ ω, fₙ n ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2*Mb)
      (fun n => (hfi.indicator (F.le _ _ (hDm n))).aestronglyMeasurable) (integrable_const _)
    · intro n
      exact ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        by_cases hw : ω ∈ D n
        · simpa [fₙ,hw] using hfb ω
        · simp [fₙ,hw,hMb]
    · filter_upwards [hEev] with ω hw
      exact tendsto_const_nhds.congr' (hw.mono fun n hn => by simp [fₙ,hn])
  have hslim' : Tendsto (fun n => ∫ ω, (s n ω)^(1-w.α) ∂P) atTop (𝓝 0) := by
    have hp : 0 < 1-w.α := sub_pos.2 w.hα1
    have ht : ∀ᵐ ω ∂P, Tendsto (fun n => (s n ω)^(1-w.α)) atTop (𝓝 ((0:ℝ)^(1-w.α))) :=
      hslim.mono fun ω hw => ((Real.continuousAt_rpow_const 0 (1-w.α) (Or.inr hp.le)).tendsto.comp hw)
    have hh := tendsto_integral_of_dominated_convergence (fun _ => (2*A₀)^(1-w.α))
      (fun n => ((hsm n).pow_const _).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hs₀ n ω) _)]
        exact Real.rpow_le_rpow (hs₀ n ω) (hsA n ω) hp.le) ht
    simpa only [Real.zero_rpow hp.ne',integral_zero] using hh
  have hle : (∫ ω, f ω ∂P) ≤ 0 := by
    have hh := le_of_tendsto_of_tendsto' hflim (hslim'.const_mul C') hest
    simpa only [mul_zero] using hh
  have hz' : (∫ ω, f ω ∂P) = 0 := le_antisymm hle (integral_nonneg fun _ => abs_nonneg _)
  exact ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => abs_nonneg _) hfi).1 hz').mono
    fun ω hw => sub_eq_zero.1 (abs_eq_zero.1 hw)

end IGBlueprint.Lib.N21_1Pair
