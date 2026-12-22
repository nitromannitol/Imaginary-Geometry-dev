import IGBlueprint.Lib.N25_1FinBank
import IGBlueprint.Lib.N25_2Pin

/-!
# Node 25.1: the aligned integer is the integer of the conditional mean

`idx M n` is the integer that matches the canonical lift of the field with the conditional mean at
the time zero, read near the origin. `align_idx`: it is also the integer selected by the bank
reading in the definition of an aligned lift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric N22_1Fin N29_1 N29_2 N21_3
open N21_3Fin (r_pos)

section Sub

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A sequence tending to zero is summable along a deterministic subsequence. -/
theorem exists_summable_subseq [IsFiniteMeasure P] {v : ℕ → Ω → ℝ} (hm : ∀ n, AEMeasurable (v n) P)
    (h : ∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 0)) : ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂P, ∑' j, ENNReal.ofReal (v (k j) x) < ⊤ := by
  have h1 := tendstoInMeasure_of_tendsto_ae (f := v) (g := fun _ => (0 : ℝ))
    (fun n => (hm n).aestronglyMeasurable) h
  have h2 : ∀ j : ℕ, ∀ᶠ n in atTop, P {x | (1 / 2 : ℝ) ^ j ≤ |v n x|} ≤ (1 / 2 : ℝ≥0∞) ^ j := by
    intro j
    have h3 := h1 (ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) (by positivity)
    have h4 := h3.eventually (Iic_mem_nhds (show (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ j by
      exact ENNReal.pow_pos (by simp) j))
    filter_upwards [h4] with n hn
    refine le_trans (measure_mono fun x hx => ?_) hn
    show ENNReal.ofReal _ ≤ edist (v n x) 0
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_le_ofReal hx
  obtain ⟨k, hk, hkP⟩ := extraction_forall_of_eventually h2
  refine ⟨k, hk, ?_⟩
  have hs : ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ j ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]; simp
  have hBC := ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum hkP))
  filter_upwards [hBC] with x hx
  have hsm : Summable fun j => max (v (k j) x) 0 := by
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [hx] with j hj
    have h3 : |v (k j) x| < (1 / 2 : ℝ) ^ j := not_le.1 hj
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans h3.le) (by positivity)
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) hsm.tsum_ofReal_lt_top
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

theorem CG.subseq_zero (hG : G ≤ mΩ) {Y v : ℕ → Ω → ℝ} (h : ∀ n, CG P G (Y n) (v n))
    (hv : ∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 0)) : ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂P, Tendsto (fun j => Y (k j) x) atTop (𝓝 0) := by
  obtain ⟨k, hk, hs⟩ := exists_summable_subseq (fun n => (h n).vm' hG) hv
  exact ⟨k, hk, CG.tendsto_zero hG (fun j => h (k j)) hs⟩

end Sub

section Read

variable {p : Seed} {ν : Measure (PlanePair p)}

theorem measurable_past0 : Measurable fun x : PlanePair p => x.1.past 0 := by
  refine measurable_pi_iff.2 fun s => ?_
  have h1 : Measurable fun x : PlanePair p => x.1.U (min s 0) :=
    (N24_5.measurable_rayU _).comp measurable_fst
  have h2 : Measurable fun x : PlanePair p => x.1.X (min s 0) :=
    (N24_5.measurable_rayX _).comp measurable_fst
  have h3 : Measurable fun x : PlanePair p => x.1.η (min s 0) := measurable_rayη _
  exact (N21_2.continuous_cis.measurable.comp h1).prodMk (h2.prodMk h3)

theorem measurable_past0' : Measurable fun x : Cp (Fst ν fun _ => 0) =>
    PlaneRay.past (Prod.fst (α := PlaneRay) (β := WPField p.r) x) 0 := by
  refine N21_3.measurable_readSigma ν (F := hist fun _ => 0)
    (g := fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => y.2.1) (measurable_fst.comp measurable_snd)
    measurable_past0 fun x => rfl

/-- The bank reading at time zero of a field in place of the residual. -/
def beta (p : Seed) (n : ℕ) (e : PlaneRay) (g : PlaneField) : ℝ :=
  pullAdd punctured (localCoord (e.inv 0)) (fun _ => 0) g (bk p e n)

theorem measurable_bk (n : ℕ) (z : ℂ) : Measurable fun x : Cp (Fst ν fun _ => 0) =>
    bk p (Prod.fst (α := PlaneRay) (β := WPField p.r) x) n z := by
  have h0 := (measurable_pi_iff.1 (measurable_past0' (p := p) (ν := ν))) 0
  have hU : Measurable fun x : Cp (Fst ν fun _ => 0) =>
      (Prod.fst (α := PlaneRay) (β := WPField p.r) x).w 0 := by
    have h1 := (Complex.measurable_arg.comp (measurable_fst.comp h0)).neg
    have e : (fun x : Cp (Fst ν fun _ => 0) => (Prod.fst (α := PlaneRay) (β := WPField p.r) x).w 0) =
        fun x : Cp (Fst ν fun _ => 0) =>
          -(PlaneRay.past (Prod.fst (α := PlaneRay) (β := WPField p.r) x) 0 0).1.arg := by
      funext x
      show _ = -(cis (PlaneRay.U _ (min 0 0))).arg
      rw [min_self]; rfl
    rw [e]; exact h1
  have hV : Measurable fun x : Cp (Fst ν fun _ => 0) =>
      (Prod.fst (α := PlaneRay) (β := WPField p.r) x).v 0 := by
    have h1 := hU.sub (measurable_fst.comp (measurable_snd.comp h0))
    have e : (fun x : Cp (Fst ν fun _ => 0) => (Prod.fst (α := PlaneRay) (β := WPField p.r) x).v 0) =
        fun x : Cp (Fst ν fun _ => 0) => (Prod.fst (α := PlaneRay) (β := WPField p.r) x).w 0 -
          (PlaneRay.past (Prod.fst (α := PlaneRay) (β := WPField p.r) x) 0 0).2.1 := by
      funext x
      show _ = _ - PlaneRay.X _ (min 0 0)
      rw [min_self]; rfl
    rw [e]; exact h1
  have hi := (measurable_openingCodeIndex p.ρ).comp (hU.prodMk hV)
  exact measurable_countable_read _ hi
    (fun j x => diskBankTest ((Prod.fst (α := PlaneRay) (β := WPField p.r) x).w 0)
      ((Prod.fst (α := PlaneRay) (β := WPField p.r) x).v 0) p.ρ (code j) n z)
    fun j => measurable_diskBankTest hU hV p.ρ (code j) n z

theorem ae_gen (hJ : PlanePrescription p ν) : ∀ᵐ x ∂ν, x.1.generated :=
  hJ.2.2.1.mono fun _ hx T => (hx.2 T).1

/-- The reading has a version which is a function of the past and of the field. -/
theorem exists_beta (hJ : PlanePrescription p ν) :
    ∃ β : ℕ → Cp (Fst ν fun _ => 0) × PlaneField → ℝ, (∀ n, Measurable (β n)) ∧
      ∀ᵐ x ∂ν, ∀ n g, β n (toCp (Fst ν fun _ => 0) x, g) = beta p n x.1 g := by
  classical
  obtain ⟨F, _G, hF, -, hc, hE⟩ := N21_2Fin.exists_measurable_exteriorCorrection_from_trace p 0
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_gen hJ))
  have hNc : ∀ x, x ∉ N → x.1.generated := fun x hx => by
    by_contra h; exact hx (hN h)
  have hNG : MeasurableSet[Fst ν fun _ => 0] Nᶜ :=
    measurableSet_readSigma_of_ae ν _ hNm.compl (measure_eq_zero_iff_ae_notMem.1 hN0)
  have hη : ∀ e : PlaneRay, EqOn (fun s => (e.past 0 s).2.2) e.η (Iic 0) := fun e s hs => by
    show e.η (min s 0) = e.η s
    rw [min_eq_left hs]
  let f : Cp (Fst ν fun _ => 0) → ℂ → ℂ := fun x =>
    if x ∈ Nᶜ then F fun s => (PlaneRay.past (Prod.fst (α := PlaneRay) (β := WPField p.r) x) 0 s).2.2
    else id
  have hf1 : ∀ x : PlanePair p, x ∉ N →
      EqOn (f (toCp _ x)) (localCoord (x.1.inv 0)) (points punctured) := fun x hx => by
    have h1 : f (toCp _ x) = F x.1.η := by
      have h2 : f (toCp _ x) = F fun s => (x.1.past 0 s).2.2 := ite_eq_left (show x ∈ Nᶜ from hx)
      rw [h2]
      exact (hc _ _ (hη x.1)).1
    rw [h1]
    exact (hE x.1 (hNc x hx)).1
  have hfm : ∀ z, Measurable fun x => f x z := fun z => by
    have h1 : Measurable fun x : Cp (Fst ν fun _ => 0) => F (fun s =>
        (PlaneRay.past (Prod.fst (α := PlaneRay) (β := WPField p.r) x) 0 s).2.2) z := by
      refine (measurable_pi_apply z).comp (hF.comp (measurable_pi_iff.2 fun s => ?_))
      exact measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_iff.1 (measurable_past0' (p := p) (ν := ν))) s))
    have e : (fun x => f x z) = fun x : Cp (Fst ν fun _ => 0) => if x ∈ Nᶜ then F (fun s =>
        (PlaneRay.past (Prod.fst (α := PlaneRay) (β := WPField p.r) x) 0 s).2.2) z else z := by
      funext x
      simp only [f]
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hNG h1 measurable_const
  have hconf : ∀ x, DifferentiableOn ℂ (f x) (points punctured) ∧ InjOn (f x) (points punctured) := by
    intro x
    by_cases hx : x ∈ N
    · have : f x = id := ite_eq_right (not_not.2 hx)
      rw [this]
      exact ⟨differentiableOn_id, injOn_id _⟩
    · have h1 := hf1 x hx
      obtain ⟨hd, hi, -⟩ := N21_2Fin.chart_conf (hNc x hx) 0
      exact ⟨hd.congr h1, hi.congr h1.symm⟩
  have hK := N21_2Fin.measurable_pullAdd_chartFamily (U := (⊤ : Window)) (V := punctured) f
    (fun _ _ => 0) (fun x => (hconf x).1) (fun x => (hconf x).2) (fun _ _ _ => mem_univ _)
    (fun z _ => hfm z) (fun _ => continuousOn_const) fun _ _ => measurable_const
  refine ⟨fun n y => pullAdd punctured (f y.1) (fun _ => 0) y.2
    (bk p (Prod.fst (α := PlaneRay) (β := WPField p.r) y.1) n), fun n => ?_, ?_⟩
  · have h1 := measurable_pairing_of_testEval (U := punctured)
      (fun x : Cp (Fst ν fun _ => 0) => bk p (Prod.fst (α := PlaneRay) (β := WPField p.r) x) n)
      (measurable_bk n)
    have h2 : Measurable fun y : Cp (Fst ν fun _ => 0) × PlaneField =>
        ((pullAdd punctured (f y.1) (fun _ => 0) y.2 : Fld punctured), y.1) :=
      (hK.comp (measurable_snd.prodMk measurable_fst)).prodMk measurable_fst
    exact h1.comp h2
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx n g
    show pullAdd punctured (f (toCp _ x)) (fun _ => 0) g (bk p x.1 n) = _
    rw [N21_2Fin.pullAdd_congr_window g (hf1 x hx) (fun _ _ => rfl)]
    rfl

/-- The difference of two fields and of a number of turns. -/
def resid (r : ℝ) (y : PlaneField × PlaneField × ℤ) : PlaneField :=
  shift (y.1 - y.2.1) (-(r * (y.2.2 : ℝ)))

theorem resid_apply (r : ℝ) (y : PlaneField × PlaneField × ℤ) (φ : TestC) :
    resid r y φ = y.1 φ - y.2.1 φ + -(r * (y.2.2 : ℝ)) * mass φ :=
  N25_2Pin.shift_apply _ _ _

theorem measurable_resid (r : ℝ) : Measurable (resid r) := by
  refine N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [resid_apply]
  have hφ := LQGMetric.GFFInv.measurable_pair φ
  have hz : Measurable fun z : ℤ => (z : ℝ) := measurable_from_top
  exact ((hφ.comp measurable_fst).sub (hφ.comp (measurable_fst.comp measurable_snd))).add
    (((hz.comp (measurable_snd.comp measurable_snd)).const_mul _).neg.mul_const _)

/-- **The aligned integer is the integer of the conditional mean at time zero.** -/
theorem align_idx (hp : p.good) (hJ : PlanePrescription p ν) {M n}
    (h0 : StopData ν (fun _ => 0) M n) :
    ∀ᵐ x ∂ν, ∀ i m : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (m * p.r)) →
      i = idx M n x + m := by
  have := hJ.1
  have hr := r_pos hp
  have hG := fst_le (ν := ν) (fun _ => (0 : ℝ))
  obtain ⟨N, hN⟩ : ∃ N : PlanePair p → ℤ,
    ∀ x, N x = nIdx p.r fun k => dif Prod.snd M (nearTest k) x := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR0⟩ : ∃ R : PlanePair p → PlaneField, ∀ x, R x = resid p.r (x.2.rep, M x, N x) :=
    ⟨_, fun _ => rfl⟩
  have hMm : AEMeasurable M ν := h0.green.1
  have hRφ : ∀ (φ : TestC) x, R x φ = dif Prod.snd M φ x - p.r * N x * mass φ := fun φ x => by
    rw [hR0, resid_apply]
    unfold dif; ring
  have hNm : AEMeasurable N ν := ((measurable_nIdx p.r).comp_aemeasurable
    (aemeasurable_pi_iff.2 fun k => aemeasurable_dif hr measurable_snd.aemeasurable h0.green
      (nearTest k))).congr (Eventually.of_forall fun x => (hN x).symm)
  have hRm : AEMeasurable R ν := by
    have h3 : Measurable fun x : PlanePair p => x.2.rep :=
      (N21_2.measurable_rep hr).comp measurable_snd
    have h2 : AEMeasurable (fun x : PlanePair p => (x.2.rep, M x, N x)) ν :=
      h3.aemeasurable.prodMk (hMm.prodMk hNm)
    exact ((measurable_resid p.r).comp_aemeasurable h2).congr
      (Eventually.of_forall fun x => (hR0 x).symm)
  have hpit := ae_pit hp hJ (fun _ => (0 : ℝ))
  have hCG : ∀ φ : TestC, CG ν (Fst ν fun _ => 0) (fun x => R x φ)
      fun x => greenCov (x.1.outside 0) φ φ := fun φ => by
    have h1 := cg_index (F := hist fun _ => 0) hr measurable_snd.aemeasurable h0.green hpit φ
    refine h1.congr (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
    show dif Prod.snd M φ x - p.r * (nIdx p.r _ : ℝ) * mass φ = R x φ
    rw [hRφ, hN]
  obtain ⟨β, hβm, hβ⟩ := exists_beta hJ
  choose! Φ hΦ using fun (e : PlaneRay) (he : e.generated) (k : ℕ) => bank_push he (bk p e k)
  have hY : ∀ k, CG ν (Fst ν fun _ => 0) (fun x => β k (toCp _ x, R x))
      fun x => greenCov (x.1.outside 0) (Φ x.1 k) (Φ x.1 k) := fun k => by
    have h7 : ∀ᵐ x ∂ν, ∀ g, β k (toCp (Fst ν fun _ => 0) x, g) = g (Φ x.1 k) := by
      filter_upwards [hβ, ae_gen hJ] with x h1 h2 g
      rw [h1 k g]
      exact ((hΦ x.1 h2 k).2.2.2.1 _ continuousOn_const g).trans (by simp)
    exact CG.rand (G := Fst ν fun _ => 0) (R := R) (A := fun x => x.1.outside 0) (β := β k)
      (Φ := fun x => Φ x.1 k) hG hRm hpit hCG (hβm k) h7
  have hv : ∀ᵐ x ∂ν, Tendsto (fun k => greenCov (x.1.outside 0) (Φ x.1 k) (Φ x.1 k)) atTop (𝓝 0) := by
    filter_upwards [ae_gen hJ] with x h2
    exact bank_var hp h2 fun k => (hΦ x.1 h2 k).2.2.2.2
  obtain ⟨k, hk, hk0⟩ := CG.subseq_zero hG hY hv
  filter_upwards [hk0, hβ, ae_gen hJ, h0.rep, hJ.2.2.1] with x h1 h2 h3 h4 h5 i m hal
  have hsel := selectedBankRead_limit_of_aligned hp (⟨x.1, h3⟩, shift x.2.rep (m * p.r)) i hal
  have hrd := bank_read hp h3 h4.2 (shift x.2.rep (m * p.r))
  have hlim : Tendsto (fun j => beta p j x.1 (shift x.2.rep (m * p.r) - M x)) atTop
      (𝓝 (i * p.r - n x * p.r)) := by
    have h6 := (hsel.sub hrd).sub_const (n x * p.r)
    rw [sub_zero] at h6
    refine h6.congr fun j => ?_
    rw [← cutBankRead_zero h3 h5.1]
    unfold beta
    ring
  have hmass : ∀ᶠ j in atTop, mass (bk p x.1 j) = 1 := by
    obtain ⟨hv, -, hI, -⟩ := cutOpening_ready hp h3 0
    have hmass := BankTest.eventually_mass_bankTest hv
    rw [hI] at hmass
    filter_upwards [hmass] with j hj
    exact (bankPush_pairing (x.1.w 0) (x.1.v 0) p.ρ p.q p.b (cutOpeningCode p x.1 0) j).2.2.trans hj
  have hR : ∀ᶠ j in atTop, beta p j x.1 (shift x.2.rep (m * p.r) - M x) =
      β j (toCp _ x, R x) + (N x + m) * p.r := by
    filter_upwards [hmass] with j hj
    rw [h2 j (R x)]
    obtain ⟨-, h7, -, h8, -⟩ := hΦ x.1 h3 j
    have h9 : ∀ g : PlaneField, beta p j x.1 g = g (Φ x.1 j) := fun g =>
      (h8 _ continuousOn_const g).trans (by simp)
    rw [h9, h9, hRφ]
    show shift x.2.rep (m * p.r) (Φ x.1 j) - M x (Φ x.1 j) = _
    rw [N25_2Pin.shift_apply, h7, hj]
    unfold dif; ring
  have hlim2 := (hlim.congr' hR).comp hk.tendsto_atTop
  have hlim3 := h1.add_const (((N x : ℝ) + m) * p.r)
  have h10 := tendsto_nhds_unique hlim2 hlim3
  have h11 : (i : ℝ) - n x - (N x + m) = 0 := by
    have : ((i : ℝ) - n x - (N x + m)) * p.r = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hr.ne'
  have h12 : (i : ℝ) = ((idx M n x + m : ℤ) : ℝ) := by
    unfold idx
    rw [← hN]
    push_cast; linarith
  exact_mod_cast h12

end Read

end IGBlueprint.Lib.N25_1Fin
