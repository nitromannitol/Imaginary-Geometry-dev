import IGBlueprint.Lib.N22_1FinPlane

/-!
# Node 22.1: the integer of the plane field does not depend on the stop

For a plane prescription and a stop `τ` bounded above, `idx` is the integer which matches the
canonical lift of the field with the mean of the lifted ray at the time `τ`: near the origin
`rep h - r · idx - mean` vanishes. `idx_const`: this integer is almost surely the same at all
stops. The proof compares the centre of the mean, which is continuous in time, with conditionally
Gaussian increments of small variance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {p : Seed} {ν : Measure (PlanePair p)}

/-- A stop with a mean and its integer. -/
structure StopData (ν : Measure (PlanePair p)) (τ : PlaneRay → ℝ) (M : PlanePair p → PlaneField)
    (n : PlanePair p → ℤ) : Prop where
  stop : RecordStop (ν.map Prod.fst) PlaneRay.past τ
  rep : ∀ᵐ x ∂ν, x.1.hasBanks p (τ x.1) ∧ Represents (M x) (x.1.outside (τ x.1))
    (fun z => x.1.mean p (τ x.1) z + n x * p.r)
  green : ModGreenGiven ν (Fst ν τ) Prod.snd M (fun x => x.1.outside (τ x.1))

theorem exists_stopData (hJ : PlanePrescription p ν) {τ : PlaneRay → ℝ}
    (hτ : RecordStop (ν.map Prod.fst) PlaneRay.past τ) : ∃ M n, StopData ν τ M n := by
  classical
  obtain ⟨M, hM, hG⟩ := hJ.2.2.2 τ hτ
  refine ⟨M, fun x => if h : ∃ n : ℤ, Represents (M x) (x.1.outside (τ x.1))
    (fun z => x.1.mean p (τ x.1) z + n * p.r) then h.choose else 0, hτ, ?_, hG⟩
  filter_upwards [hM] with x hx
  refine ⟨hx.1, ?_⟩
  rw [dif_pos hx.2]
  exact hx.2.choose_spec

/-- The integer matching the canonical lift with the mean of the lifted ray. -/
def idx (M : PlanePair p → PlaneField) (n : PlanePair p → ℤ) (x : PlanePair p) : ℤ :=
  nIdx p.r (fun k => dif Prod.snd M (nearTest k) x) + n x

section Setup

variable (hp : p.good) (hJ : PlanePrescription p ν)
include hp hJ

theorem ae_pit (τ : PlaneRay → ℝ) : ∀ᵐ x ∂ν, Pit (x.1.outside (τ x.1)) :=
  hJ.2.2.1.mono fun _ hx => pit_outside hx _

theorem aem_hist {τ : PlaneRay → ℝ} (hτ : RecordStop (ν.map Prod.fst) PlaneRay.past τ) :
    AEMeasurable (hist (p := p) τ) ν := by
  have h : ∀ᵐ e ∂ν.map Prod.fst, e ∈ N20_0.planeCont := by
    refine ((ae_map_iff measurable_fst.aemeasurable N21_3Fin.measurableSet_good).2
      (hJ.2.2.1.mono fun _ hx => N21_3Fin.admissible_cont hx)).mono fun e he => ?_
    exact he
  exact (N20_0.aemeasurable_plane_record h hτ.1 p.ρ).comp_aemeasurable measurable_fst.aemeasurable

/-- the difference of the lift and the mean of the lifted ray, on the centre test -/
theorem center_cg {T : ℝ} {ψ : PlaneTest} (hψ : IsCenter p T ψ) {τ : PlaneRay → ℝ} {M n}
    (h : StopData ν τ M n) (hT : ∀ᵐ x ∂ν, τ x.1 ≤ T) :
    CG ν (Fst ν τ) (fun x => x.2.rep ψ - centerValue x.1 p (τ x.1) - p.r * idx M n x)
      (fun x => gq x.1 (τ x.1) ψ) := by
  have := hJ.1
  have h1 := cg_index (F := hist τ) (r_pos hp) measurable_snd.aemeasurable h.green
    (ae_pit hp hJ τ) ψ
  refine h1.congr ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [h.rep, hT, hJ.2.2.1] with x h2 h3 h4
  have h5 := hψ.mean x.1 h4 _ h3 (M x) (n x) h2.2
  unfold idx
  rw [hψ.mass_one, dif, h5]
  push_cast; ring

theorem idx_step {T : ℝ} {ψ : PlaneTest} (hψ : IsCenter p T ψ) {σ τ : PlaneRay → ℝ} {M M' n n'}
    (h : StopData ν σ M n) (h' : StopData ν τ M' n') (hT : ∀ᵐ x ∂ν, τ x.1 ≤ T)
    (hστ : ∀ᵐ x ∂ν, σ x.1 ≤ τ x.1)
    (hD : AEStronglyMeasurable[Fst ν σ] (fun x => τ x.1 - σ x.1) ν) :
    CG ν (Fst ν σ) (fun x => centerValue x.1 p (τ x.1) - centerValue x.1 p (σ x.1) +
      p.r * ((idx M' n' x : ℝ) - idx M n x)) fun x => τ x.1 - σ x.1 := by
  have := hJ.1
  have hr := r_pos hp
  have hσT : ∀ᵐ x ∂ν, σ x.1 ≤ T := by
    filter_upwards [hT, hστ] with x h1 h2 using h2.trans h1
  have c1 := center_cg hp hJ hψ h hσT
  have c2 := center_cg hp hJ hψ h' hT
  have hmono : Fst ν σ ≤ Fst ν τ := fst_mono hJ.2.2.1 h.stop (aem_hist hp hJ h'.stop) hστ
  have hW : AEStronglyMeasurable[Fst ν τ] (fun x =>
      (x.2.rep ψ - centerValue x.1 p (σ x.1) - p.r * idx M n x) -
        (x.2.rep ψ - centerValue x.1 p (τ x.1) - p.r * idx M' n' x)) ν := by
    have m1 : AEStronglyMeasurable[Fst ν τ] (fun x => M x ψ) ν := (mean_aesm h.green ψ).mono hmono
    have m2 : AEStronglyMeasurable[Fst ν τ] (fun x => M' x ψ) ν := mean_aesm h'.green ψ
    have m3 : AEStronglyMeasurable[Fst ν τ] (fun x => p.r *
        (nIdx p.r (fun k => dif Prod.snd M' (nearTest k) x) : ℝ) -
        p.r * (nIdx p.r (fun k => dif Prod.snd M (nearTest k) x) : ℝ)) ν := by
      refine aesm_of_tendsto (f := fun k x => M x (nearTest k) - M' x (nearTest k)) (fun k =>
        ((mean_aesm h.green _).mono hmono).sub (mean_aesm h'.green _)) ?_
      filter_upwards [exists_index (F := hist σ) hr measurable_snd.aemeasurable h.green
        (ae_pit hp hJ σ), exists_index (F := hist τ) hr measurable_snd.aemeasurable h'.green
        (ae_pit hp hJ τ)] with x h1 h2
      refine (h2.sub h1).congr fun k => ?_
      simp only [dif]; ring
    refine ((m2.sub m1).add m3).congr ?_
    filter_upwards [h.rep, h'.rep, hT, hσT, hJ.2.2.1] with x h2 h2' h3 h3' h4
    have h5 := hψ.mean x.1 h4 _ h3' (M x) (n x) h2.2
    have h6 := hψ.mean x.1 h4 _ h3 (M' x) (n' x) h2'.2
    show M' x ψ - M x ψ + _ = _
    rw [h5, h6]
    unfold idx
    push_cast; ring
  have c3 := CG.step hmono (fst_le τ) c1 c2 hW hD (hστ.mono fun x hx => sub_nonneg.2 hx) ?_
  · refine c3.congr (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
    show _ = _
    ring
  · filter_upwards [hJ.2.2.1, hT, hστ] with x h1 h2 h3
    have := hψ.var x.1 h1 _ _ h3 h2
    rw [this]; ring

theorem idx_eq_of_eq {T : ℝ} {ψ : PlaneTest} (hψ : IsCenter p T ψ) {σ τ : PlaneRay → ℝ}
    {M M' n n'} (h : StopData ν σ M n) (h' : StopData ν τ M' n') (hT : ∀ᵐ x ∂ν, τ x.1 ≤ T)
    (hστ : ∀ᵐ x ∂ν, σ x.1 ≤ τ x.1)
    (hD : AEStronglyMeasurable[Fst ν σ] (fun x => τ x.1 - σ x.1) ν) :
    ∀ᵐ x ∂ν, σ x.1 = τ x.1 → idx M n x = idx M' n' x := by
  have := hJ.1
  have hr := r_pos hp
  have c := idx_step hp hJ hψ h h' hT hστ hD
  let D := hD.mk _
  have hS : MeasurableSet[Fst ν σ] {x | D x = 0} :=
    hD.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
  have h1 := c.eq_zero (fst_le σ) hS (by
    filter_upwards [hD.ae_eq_mk] with x hx hx0
    exact Eq.trans hx hx0)
  filter_upwards [h1, hD.ae_eq_mk] with x hx hxD he
  have h2 := hx (hxD.symm.trans (by rw [he, sub_self]))
  rw [he, sub_self, zero_add] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left hr.ne'
  have : (idx M' n' x : ℝ) = idx M n x := by linarith
  exact_mod_cast this.symm

omit hJ hp in
theorem stop_max {τ : PlaneRay → ℝ} (hτ : RecordStop (ν.map Prod.fst) PlaneRay.past τ) (s : ℝ) :
    RecordStop (ν.map Prod.fst) PlaneRay.past fun e => max (τ e) s := by
  refine ⟨hτ.1.max aemeasurable_const, fun t => ?_⟩
  by_cases h : s ≤ t
  · have : {e | max (τ e) s ≤ t} = {e | τ e ≤ t} := by ext e; simp [h]
    rw [this]; exact hτ.2 t
  · have : {e | max (τ e) s ≤ t} = ∅ := by ext e; simp [h]
    rw [this]
    exact ⟨∅, @MeasurableSet.empty _ (observed fun e : PlaneRay => e.past t),
      Eventually.of_forall fun _ => Iff.rfl⟩

/-- **The integer is the same at all stops up to `T`.** -/
theorem idx_const {T : ℝ} {σ : PlaneRay → ℝ} {M M' n n'} (h : StopData ν σ M n)
    (h' : StopData ν (fun _ => T) M' n') (hT : ∀ᵐ x ∂ν, σ x.1 ≤ T) :
    ∀ᵐ x ∂ν, idx M n x = idx M' n' x := by
  have := hJ.1
  have hr := r_pos hp
  obtain ⟨ψ, hψ⟩ := exists_center p T
  have key : ∀ m : ℕ, ∀ᵐ x ∂ν, -(m : ℝ) ≤ σ x.1 → idx M n x = idx M' n' x := by
    intro m
    by_cases hmT : -(m : ℝ) ≤ T
    swap
    · filter_upwards [hT] with x hx hm
      exact absurd (hm.trans hx) hmT
    set L := T + m with hL
    have hL0 : 0 ≤ L := by linarith
    -- the grid at level `k`
    let t : ℕ → ℕ → ℝ := fun k i => min T (-(m : ℝ) + i * (L / 2 ^ k))
    have ht0 : ∀ k, t k 0 = -(m : ℝ) := fun k => by simp [t, hmT]
    have htT : ∀ k i, t k i ≤ T := fun k i => min_le_left _ _
    have htm : ∀ k i, t k i ≤ t k (i + 1) := fun k i => by
      refine min_le_min_left _ ?_
      push_cast
      have : 0 ≤ L / 2 ^ k := by positivity
      linarith
    have htd : ∀ k i, t k (i + 1) - t k i ≤ L / 2 ^ k := fun k i => by
      have h0 : 0 ≤ L / 2 ^ k := by positivity
      simp only [t]
      push_cast
      rcases le_total T (-(m : ℝ) + i * (L / 2 ^ k)) with h1 | h1
      · rw [min_eq_left h1]
        linarith [min_le_left T (-(m : ℝ) + ((i : ℝ) + 1) * (L / 2 ^ k))]
      · rw [min_eq_right h1]
        linarith [min_le_right T (-(m : ℝ) + ((i : ℝ) + 1) * (L / 2 ^ k))]
    have htN : ∀ k, t k (2 ^ k) = T := fun k => by
      simp only [t]
      have : -(m : ℝ) + ((2 ^ k : ℕ) : ℝ) * (L / 2 ^ k) = T := by
        push_cast
        rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0), hL]; ring
      rw [this, min_self]
    let S : ℕ → ℕ → PlaneRay → ℝ := fun k i e => max (σ e) (t k i)
    have hS : ∀ k i, RecordStop (ν.map Prod.fst) PlaneRay.past (S k i) := fun k i =>
      stop_max h.stop _
    choose N j hN using fun k i => exists_stopData hJ (hS k i)
    have hST : ∀ k i, ∀ᵐ x ∂ν, S k i x.1 ≤ T := fun k i => hT.mono fun x hx =>
      max_le hx (htT k i)
    have hSm : ∀ k i, ∀ᵐ x ∂ν, S k i x.1 ≤ S k (i + 1) x.1 := fun k i =>
      Eventually.of_forall fun x => max_le_max le_rfl (htm k i)
    have hSD : ∀ k i, AEStronglyMeasurable[Fst ν (S k i)]
        (fun x => S k (i + 1) x.1 - S k i x.1) ν := fun k i => by
      have h1 := stop_time (hS k i)
      have hc : Continuous fun y : ℝ => max y (t k (i + 1)) - y := by fun_prop
      refine (hc.comp_aestronglyMeasurable h1).congr (Eventually.of_forall fun x => ?_)
      show max (max (σ x.1) (t k i)) _ - _ = _
      rw [max_assoc, max_eq_right (htm k i)]
    have c := fun k i => idx_step hp hJ hψ (hN k i) (hN k (i + 1)) (hST k (i + 1)) (hSm k i)
      (hSD k i)
    -- the increments
    let W : ℕ → ℕ → PlanePair p → ℝ := fun k i x =>
      centerValue x.1 p (S k (i + 1) x.1) - centerValue x.1 p (S k i x.1) +
        p.r * ((idx (N k (i + 1)) (j k (i + 1)) x : ℝ) - idx (N k i) (j k i) x)
    have hWt : ∀ k i, ν {x | p.r / 2 ≤ |W k i x|} ≤
        ENNReal.ofReal (4 * (L / 2 ^ k) ^ 2 / (p.r / 2) ^ 4) := fun k i => by
      refine (c k i).tail (fst_le _) (by positivity) (Eventually.of_forall fun x => ?_)
        (by positivity)
      refine le_trans ?_ (htd k i)
      show max (σ x.1) (t k (i + 1)) - max (σ x.1) (t k i) ≤ _
      have h2 := htm k i
      rcases le_total (σ x.1) (t k i) with h1 | h1
      · rw [max_eq_right h1, max_eq_right (h1.trans h2)]
      · rw [max_eq_left h1]
        have := max_le (show σ x.1 ≤ σ x.1 + (t k (i + 1) - t k i) by linarith)
          (show t k (i + 1) ≤ σ x.1 + (t k (i + 1) - t k i) by linarith)
        linarith
    let B : ℕ → Set (PlanePair p) := fun k => ⋃ i ∈ Finset.range (2 ^ k), {x | p.r / 2 ≤ |W k i x|}
    set K : ℝ := 4 * L ^ 2 / (p.r / 2) ^ 4 with hK
    have hK0 : 0 ≤ K := by positivity
    have hB : ∀ k, ν (B k) ≤ ENNReal.ofReal (K * (1 / 2) ^ k) := fun k => by
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hWt k i).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [hK, one_div, inv_pow]
      push_cast
      field_simp
    have hBC : ∀ᵐ x ∂ν, ∀ᶠ k in atTop, x ∉ B k := by
      refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hB))
      have hsm : Summable fun k : ℕ => K * (1 / 2 : ℝ) ^ k := summable_geometric_two.mul_left K
      exact hsm.tsum_ofReal_lt_top.ne
    -- the first and the last stop
    have hfirst : ∀ᵐ x ∂ν, ∀ k, σ x.1 = S k 0 x.1 → idx M n x = idx (N k 0) (j k 0) x := by
      refine ae_all_iff.2 fun k => idx_eq_of_eq hp hJ hψ h (hN k 0) (hST k 0)
        (Eventually.of_forall fun x => le_max_left _ _) ?_
      have h1 := stop_time h.stop
      have hc : Continuous fun y : ℝ => max y (t k 0) - y := by fun_prop
      exact hc.comp_aestronglyMeasurable h1
    have hlast : ∀ᵐ x ∂ν, ∀ k, S k (2 ^ k) x.1 = T →
        idx (N k (2 ^ k)) (j k (2 ^ k)) x = idx M' n' x := by
      refine ae_all_iff.2 fun k => idx_eq_of_eq hp hJ hψ (hN k (2 ^ k)) h'
        (Eventually.of_forall fun _ => le_rfl) (hST k _) ?_
      have h1 := stop_time (hS k (2 ^ k))
      have hc : Continuous fun y : ℝ => T - y := by fun_prop
      exact hc.comp_aestronglyMeasurable h1
    filter_upwards [hBC, hfirst, hlast, hT, hJ.2.2.1] with x h1 h2 h3 h4 h5 h6
    -- uniform continuity of the centre
    have hcont : Continuous fun s => centerValue x.1 p s := by
      have := continuous_noiseN p x.1
      simpa only [noiseN_eq h5] using this
    have huc := (isCompact_Icc (a := -(m : ℝ)) (b := T)).uniformContinuousOn_of_continuous
      hcont.continuousOn
    obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (p.r / 2) (by positivity)
    have hsmall : ∀ᶠ k : ℕ in atTop, L / 2 ^ k < δ := by
      have h7 : Tendsto (fun k : ℕ => L * ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 (L * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul L
      rw [mul_zero] at h7
      filter_upwards [h7.eventually (gt_mem_nhds hδ)] with k hk
      rwa [inv_pow, ← div_eq_mul_inv] at hk
    obtain ⟨k, hk1, hk2⟩ := (h1.and hsmall).exists
    have hmem : ∀ i, S k i x.1 ∈ Icc (-(m : ℝ)) T := fun i =>
      ⟨h6.trans (le_max_left _ _), max_le h4 (htT k i)⟩
    have hchain : ∀ i ≤ 2 ^ k, idx (N k i) (j k i) x = idx (N k 0) (j k 0) x := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← ih (by omega)]
        have hi' : i < 2 ^ k := by omega
        have h7 : |W k i x| < p.r / 2 := by
          by_contra hcon
          refine hk1 (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi', ?_⟩)
          exact not_lt.1 hcon
        have h8 : |centerValue x.1 p (S k (i + 1) x.1) - centerValue x.1 p (S k i x.1)| <
            p.r / 2 := by
          have h9 := hδc (S k (i + 1) x.1) (hmem (i + 1)) (S k i x.1) (hmem i) (by
            rw [Real.dist_eq]
            refine lt_of_le_of_lt ?_ hk2
            refine le_trans ?_ (htd k i)
            show |max (σ x.1) (t k (i + 1)) - max (σ x.1) (t k i)| ≤ _
            rw [max_comm (σ x.1), max_comm (σ x.1)]
            refine (abs_max_sub_max_le_abs (t k (i + 1)) (t k i) (σ x.1)).trans (le_of_eq ?_)
            rw [abs_of_nonneg (sub_nonneg.2 (htm k i))])
          rwa [Real.dist_eq] at h9
        have h10 : |p.r * ((idx (N k (i + 1)) (j k (i + 1)) x : ℝ) - idx (N k i) (j k i) x)| <
            p.r := by
          have h11 := abs_lt.1 h7
          have h12 := abs_lt.1 h8
          simp only [W] at h11
          rw [abs_lt]; constructor <;> linarith [h11.1, h11.2, h12.1, h12.2]
        rw [abs_mul, abs_of_pos hr] at h10
        have h13 : |(idx (N k (i + 1)) (j k (i + 1)) x : ℝ) - idx (N k i) (j k i) x| < 1 := by
          by_contra hcon
          have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hr.le
          linarith
        have h14 : |idx (N k (i + 1)) (j k (i + 1)) x - idx (N k i) (j k i) x| < 1 := by
          exact_mod_cast h13
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h14)
    rw [h2 k (by show σ x.1 = max (σ x.1) (t k 0); rw [ht0, max_eq_left h6]),
      ← hchain (2 ^ k) (Nat.le_refl _)]
    exact h3 k (by show max (σ x.1) (t k (2 ^ k)) = T; rw [htN, max_eq_right h4])
  filter_upwards [ae_all_iff.2 key] with x hx
  obtain ⟨m, hm⟩ := exists_nat_ge (-(σ x.1))
  exact hx m (by linarith)

end Setup

end IGBlueprint.Lib.N22_1Fin
