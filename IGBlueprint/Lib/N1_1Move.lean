import IGBlueprint.Lib.N1_1Reach
import IGBlueprint.Lib.N1_1SStop

/-!
# Node 1.1, item 4a: the running size of the gap and its passage stops (IG.tex 306-311)

"Successive unit moves take independent identically distributed positive times." The moves are
read through the size `gsz x X = max (|X|/x, x/|X|)` of the gap (`⊤` at a zero):
* `gmax E x c u`: the largest size before the capacity of curve time `u`. It is nondecreasing
  and left-continuous along the curve and is read from the prefix (`gmax_of_part`), and its value
  at a cut is measurable (`measurable_gmax_cut`), through a rational reduction (`le_biSup_rat`).
* **`exists_gmax_stop`**: valid first-passage stops of the running size at every level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

local notation "I" => unitInterval

/-- The size of the gap relative to `x` (`⊤` at a zero). -/
def gsz (x g : ℝ) : ℝ≥0∞ := max (ENNReal.ofReal (|g| / x)) (ENNReal.ofReal (|g| / x))⁻¹

theorem continuous_gsz (x : ℝ) : Continuous (gsz x) :=
  (ENNReal.continuous_ofReal.comp (continuous_abs.div_const x)).max
    ((ENNReal.continuous_ofReal.comp (continuous_abs.div_const x)).inv)

/-- The largest size of the gap before the capacity of curve time `u`. -/
def gmax (E : Set Curve) (x : ℝ) (c : Curve) (u : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ capSet c u, gsz x (gapR E x c t)

/-- A continuous function on an open set is bounded by its values at nonnegative rationals. -/
theorem le_biSup_rat {h : ℝ → ℝ≥0∞} (hh : Continuous h) {O : Set ℝ} (hO : IsOpen O) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ∈ O) :
    h t ≤ ⨆ (q : ℚ) (_ : 0 ≤ (q : ℝ) ∧ (q : ℝ) ∈ O), h q := by
  refine le_of_forall_lt fun v hv => ?_
  have hU : IsOpen (O ∩ h ⁻¹' Ioi v) := hO.inter (isOpen_Ioi.preimage hh)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU t ⟨ht, hv⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  have hq : (q : ℝ) ∈ O ∩ h ⁻¹' Ioi v := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  exact lt_of_lt_of_le hq.2 (le_iSup₂_of_le (f := fun (q : ℚ) (_ : 0 ≤ (q : ℝ) ∧ (q : ℝ) ∈ O) =>
    h q) q ⟨by linarith, hq.1⟩ le_rfl)

section Gmax

variable {E : Set Curve} {x : ℝ} {c : Curve}

theorem gmax_eq_rat (u : ℝ) : gmax E x c u =
    ⨆ (q : ℚ) (_ : 0 ≤ (q : ℝ) ∧ (q : ℝ) ∈ ENNReal.ofReal ⁻¹' Iio (capU c u)),
      gsz x (gapR E x c q) := by
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun q hq => ?_)
  · exact le_biSup_rat ((continuous_gsz x).comp (continuous_gapR E x c))
      (isOpen_Iio.preimage ENNReal.continuous_ofReal) ht.1 ht.2
  · exact le_iSup₂_of_le (f := fun t (_ : t ∈ capSet c u) => gsz x (gapR E x c t)) (q : ℝ) hq
      le_rfl

theorem gmax_mono (hd : IsDrivenCurve (cf c)) : MonotoneOn (gmax E x c) I :=
  fun _ hu _ hv huv => biSup_mono fun _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 (capU_mono hd hu hv huv)⟩

theorem gmax_leftCont (hg : GoodD c) {u : ℝ} (hu : u ∈ I) (hu0 : 0 < u) :
    gmax E x c u ≤ ⨆ w ∈ Ico (0 : ℝ) u, gmax E x c w := by
  refine iSup₂_le fun t ht => ?_
  obtain ⟨n, hn⟩ := exists_capU_gt hg hu hu0 ht.1 ht.2
  have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hw : u * (1 - 1 / ((n : ℝ) + 1)) ∈ Ico (0 : ℝ) u :=
    ⟨mul_nonneg hu.1 (by linarith), by nlinarith⟩
  exact le_iSup₂_of_le (f := fun w (_ : w ∈ Ico (0 : ℝ) u) => gmax E x c w) _ hw
    (le_iSup₂_of_le (f := fun t (_ : t ∈ capSet c (u * (1 - 1 / ((n : ℝ) + 1)))) =>
      gsz x (gapR E x c t)) t ⟨ht.1, hn⟩ le_rfl)

end Gmax

/-- **The running size at a cut is read from the prefix.** -/
theorem gmax_of_part {E : Set Curve} {x : ℝ} {c c' : Curve} (hc : c ∈ E) (hc' : c' ∈ E)
    (hg : GoodD c) (hg' : GoodD c') {τ τ' : ℝ} (hτ : τ ∈ I) (hτ' : τ' ∈ I)
    (h : c.part 0 τ = c'.part 0 τ') : gmax E x c τ = gmax E x c' τ' := by
  rcases eq_or_lt_of_le hτ.2 with h1 | h1
  · rcases eq_or_lt_of_le hτ'.2 with h1' | h1'
    · subst h1
      subst h1'
      rw [part_zero_one, part_zero_one] at h
      rw [h]
    · rw [h1] at h
      exact (not_part_one_eq hg.1 hg'.1 hτ' h1' h).elim
  · rcases eq_or_lt_of_le hτ'.2 with h1' | h1'
    · rw [h1'] at h
      exact (not_part_one_eq hg'.1 hg.1 hτ h1 h.symm).elim
    · have hC := capClock_of_part hτ h1 hτ' h1' h
      have hS : capSet c τ = capSet c' τ' := by
        unfold capSet capU
        rw [if_pos h1, if_pos h1', hC]
      unfold gmax
      rw [← hS]
      refine iSup_congr fun t => iSup_congr fun ht => ?_
      have ht' : ((t.toNNReal : ℝ≥0) : ℝ) < capClock (cf c) (τ / (1 - τ)) := by
        rw [Real.coe_toNNReal t ht.1]
        exact lt_of_mem_capSet h1 ht
      unfold gapR
      rw [VE_eq_of_part hc hc' hg hg' hτ h1 hτ' h1' h x ht',
        WE_eq_of_part hc hc' hg hg' hτ h1 hτ' h1' h ht']

/-- The running size at a measurable curve time is measurable on a set of driven curves. -/
theorem measurable_gmax_sub {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ) {v : E → ℝ} (hv : Measurable v) :
    Measurable fun c : E => gmax E x c.1 (v c) := by
  have hU : Measurable fun c : E => capU c.1 (v c) := by
    show Measurable fun c : E =>
      if v c < 1 then ENNReal.ofReal (capClock (cf c.1) (v c / (1 - v c))) else ⊤
    exact Measurable.ite (measurableSet_lt hv measurable_const)
      (ENNReal.measurable_ofReal.comp (measurable_capClock_at hd (hv.div (measurable_const.sub hv))))
      measurable_const
  have hg : ∀ q : ℝ, Measurable fun c : E => gsz x (gapR E x c.1 q) := fun q =>
    (continuous_gsz x).measurable.comp ((measurable_gapR_at hE hd x q).comp measurable_subtype_coe)
  classical
  simp only [gmax_eq_rat, iSup_eq_if]
  refine Measurable.iSup fun q => Measurable.ite ?_ (hg q) measurable_const
  exact (MeasurableSet.const (0 ≤ (q : ℝ))).inter
    (measurableSet_lt measurable_const hU)

theorem measurable_gmax_cut {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ) (r : ℚ) :
    Measurable (E.indicator fun c => gmax E x c (r / Lc c)) := by
  refine measurable_of_restrict_of_restrict_compl hE ?_ ?_
  · have h := measurable_gmax_sub hE hd x (v := fun c : E => (r : ℝ) / Lc c.1)
      ((measurable_Lc.comp measurable_subtype_coe).const_div _)
    convert h using 1
    funext c
    exact indicator_of_mem c.2 _
  · have he : (Eᶜ).domRestrict (E.indicator fun c => gmax E x c (r / Lc c)) = fun _ => 0 := by
      funext c
      exact indicator_of_notMem c.2 _
    rw [he]
    exact measurable_const

/-- **First-passage stops of the running size of the gap.** -/
theorem exists_gmax_stop {E : Set Curve} (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c)
    (x : ℝ) :
    ∃ Ψ : ℚ → Curve → ℝ≥0∞, (∀ ℓ, (passStop (envL Ψ) ℓ).Valid) ∧
      (∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ gmax E x c u})) ∧
      ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = gmax E x c v := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_prefix_clock_on hE
    (measurable_gmax_cut hE (fun c hc => (hg c hc).2.1) x)
    (fun r hr c hc c' hc' hrc hrc' h => gmax_of_part hc hc' (hg c hc) (hg c' hc')
      ⟨div_nonneg hr (Lc_nonneg c), (div_le_one (hg c hc).1.Lc_pos).2 hrc⟩
      ⟨div_nonneg hr (Lc_nonneg c'), (div_le_one (hg c' hc').1.Lc_pos).2 hrc'⟩ h)
  refine ⟨Ψ, passStop_envL_valid hΨm, fun c hc ℓ => ?_, fun c hc v hv => ?_⟩
  · exact passT_envL_eq (hg c hc).1.Lc_pos (hΨ c hc) (gmax_mono (hg c hc).2.1)
      (fun u hu hu0 => gmax_leftCont (hg c hc) hu hu0) ℓ
  · exact envL_part_of (hg c hc).1.Lc_pos (hΨ c hc) (gmax_mono (hg c hc).2.1)
      (fun u hu hu0 => gmax_leftCont (hg c hc) hu hu0) hv

end IGBlueprint.Lib.N1_1
