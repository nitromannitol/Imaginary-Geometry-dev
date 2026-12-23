import IGBlueprint.Lib.N72_7FinKgrAvg
import IGBlueprint.Lib.N72_7FinKgrDet
import IGBlueprint.Lib.N72_7FinKgrLim
import QuantumZipper.Proofs.RS.BMModulus

/-!
# Node 72.7: `GridP`

`Bad m q`: a start `s` of an interval without zeros of the gap, such that all points left of the driver live up to the rational
time `q`, with gaps at least `1/(m+1)` at `q`, on a path with a Hölder bound. `bad_cell`: for each fine grid there is a cell with
the event of `SurvP`. `bad_le`: so the probability is at most a power of the mesh with positive exponent. `gridP`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open InteractingSLE.Sec2.Assembly2 (pastC futC measurable_pastC measurable_futC)
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ksi.Kgr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_7Fin.Ksi
open IGBlueprint.Lib.ExtMillerWu (cT cD cDr BesG ae_BesG)
open IGBlueprint.Lib.N38_3Fin (Pair)

variable {K α : ℝ}

/-- The gap and the driver in real time. -/
def tT (K : ℝ) (f : CPath) (s : ℝ) : ℝ := cT K (crit K) f s.toNNReal
def tw (K : ℝ) (f : CPath) (s : ℝ) : ℝ := cD K (crit K) f s.toNNReal

theorem drv (hK : 4 < K) {f : CPath} (hf : f ∈ BesG K (crit K)) :
    Drv (crit K + 2) (crit K) (tw K f) (tT K f) fun s => √K * canonBM s.toNNReal f := by
  have h2 : (0 : ℝ) < crit K + 2 := by have := crit_gt hK; linarith
  have h : Bessel.IsBesselPath (crit K + 2) 0 (fun t => -(√K * canonBM t f)) (cT K (crit K) f) := hf
  have hi : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun r => (tT K f r)⁻¹) volume 0 s := fun s hs => by
    have := h.2.2.2.1 s.toNNReal
    rwa [Real.coe_toNNReal _ hs] at this
  have hT : ∀ s : ℝ, 0 ≤ s → tT K f s = -(√K * canonBM s.toNNReal f) + (crit K + 2) * ∫ r in (0 : ℝ)..s, (tT K f r)⁻¹ := fun s hs => by
    have := h.2.2.2.2 s.toNNReal
    rw [Real.coe_toNNReal _ hs] at this
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, zero_add] at this
    exact this
  have hw : ∀ s : ℝ, 0 ≤ s → tw K f s = √K * canonBM s.toNNReal f - crit K * ∫ r in (0 : ℝ)..s, (tT K f r)⁻¹ := fun s hs => by
    have e : tw K f s = 2 / (crit K + 2) * (tT K f s + √K * canonBM s.toNNReal f) - tT K f s := rfl
    rw [e, hT s hs]
    field_simp
    ring
  have hj : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ r in s..t, (tT K f r)⁻¹ = (∫ r in (0 : ℝ)..t, (tT K f r)⁻¹) - ∫ r in (0 : ℝ)..s, (tT K f r)⁻¹ := fun s t hs ht =>
    (intervalIntegral.integral_interval_sub_left (hi t ht) (hi s hs)).symm
  have hTc : Continuous (tT K f) := h.continuous_real
  refine ⟨hTc, ?_, fun s => h.2.1 _, fun s t hs ht => (hi s hs).symm.trans (hi t ht), fun s t hs ht => ?_, fun s t hs ht => ?_⟩
  · show Continuous fun s => 2 / (crit K + 2) * (tT K f s + √K * canonBM s.toNNReal f) - tT K f s
    exact (continuous_const.mul (hTc.add (continuous_const.mul (cont_path f)))).sub hTc
  · rw [hj s t hs ht, hT t ht, hT s hs]; ring
  · rw [hj s t hs ht, hw t ht, hw s hs]; ring

/-- The bad event. -/
def Bad (K α : ℝ) (m : ℕ) (q : ℚ) : Set CPath :=
  {f | f ∈ BesG K (crit K) ∧ (∀ t : ℝ≥0, (t : ℝ) ≤ q → ∀ h : ℝ≥0, 0 < h → h ≤ 1 / 2 → |canonBM (t + h) f - canonBM t f| ≤ m * (h : ℝ) ^ α) ∧
    1 / ((m : ℝ) + 1) ≤ tT K f q ∧
    ∃ s : ℝ, 1 / ((m : ℝ) + 1) ≤ s ∧ s + 1 / ((m : ℝ) + 1) ≤ q ∧ tT K f s = 0 ∧ (∀ r ∈ Ioc s (q : ℝ), 0 < tT K f r) ∧
      ∀ y > 0, Alive (dv (tw K f) s) y (q - s) ∧ 1 / ((m : ℝ) + 1) ≤ cflow (dv (tw K f) s) y (q - s)}

/-- The bound of a cell. -/
def Mc (K : ℝ) (m : ℕ) : ℝ := Dc (crit K + 2) (crit K) * (1 + √K * m)

theorem Mc_pos (hK : 4 < K) (m : ℕ) : 0 < Mc K m := by
  have := Dc_pos (ρ := crit K) (show (0 : ℝ) < crit K + 2 by have := crit_gt hK; linarith)
  unfold Mc; positivity

/-- **A bad path has a bad cell in each fine grid.** -/
theorem bad_cell (hK : 4 < K) (hα0 : 0 < α) (hα : α < 1 / 2) {m n : ℕ} {q : ℚ} {δ θ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hδm : δ ≤ 1 / ((m : ℝ) + 1))
    (hn : (n : ℝ) * δ = q) (hθ : θ ∈ Ioc 0 δ) {f : CPath} (hf : f ∈ Bad K α m q) :
    ∃ j ∈ Finset.range n, θ + j * δ + δ ≤ q ∧ tT K f (θ + j * δ) ≤ Mc K m * δ ^ α ∧ tT K f (θ + j * δ + δ) ∈ Ioc 0 (Mc K m * δ ^ α) ∧
      futC (θ + j * δ + δ).toNNReal f ∈ Sv K (1 / ((m : ℝ) + 1)) (q - (θ + j * δ + δ)) (Mc K m * δ ^ α) (tT K f (θ + j * δ + δ)) := by
  obtain ⟨hB, hH, hTq, s, hs1, hs2, hs0, hsp, hy⟩ := hf
  have hd := drv hK hB
  have hc : (0 : ℝ) < crit K + 2 := by have := crit_gt hK; linarith
  have hsθ : 0 ≤ s - θ := by linarith [hθ.2]
  set j := ⌊(s - θ) / δ⌋₊
  have j1 : (j : ℝ) * δ ≤ s - θ := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg hsθ hδ.le))
  have j2 : s - θ < (j + 1) * δ := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
  set b := θ + j * δ
  have hb0 : 0 ≤ b := by have := hθ.1; positivity
  have hbs : b ≤ s := by linarith
  have hsa : s < b + δ := by linarith
  have haq : b + δ ≤ q := by linarith
  have hj : j ∈ Finset.range n := by
    rw [Finset.mem_range]
    have : (j : ℝ) * δ < n * δ := by rw [hn]; linarith [hθ.1]
    exact_mod_cast lt_of_mul_lt_mul_right this hδ.le
  have hsK : 0 ≤ √K := Real.sqrt_nonneg _
  have hδα : 0 ≤ δ ^ α := by positivity
  have osc1 : ∀ r ∈ Icc b (b + δ), ∀ r' ∈ Icc b (b + δ), r ≤ r' → |canonBM r'.toNNReal f - canonBM r.toNNReal f| ≤ m * δ ^ α := by
    intro r hr r' hr' hrr
    have hr0 : 0 ≤ r := hb0.trans hr.1
    rcases hrr.eq_or_lt with rfl | hlt
    · rw [sub_self, abs_zero]; positivity
    have h1 := hH r.toNNReal (by rw [Real.coe_toNNReal _ hr0]; linarith [hr.2]) (r' - r).toNNReal (Real.toNNReal_pos.2 (sub_pos.2 hlt))
      (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.2 hrr)]; push_cast; linarith [hr'.2, hr.1])
    rw [← Real.toNNReal_add hr0 (sub_nonneg.2 hrr), add_sub_cancel, Real.coe_toNNReal _ (sub_nonneg.2 hrr)] at h1
    refine h1.trans ?_
    gcongr
    linarith [hr'.2, hr.1]
  have osc : ∀ r ∈ Icc b (b + δ), ∀ r' ∈ Icc b (b + δ), |√K * canonBM r.toNNReal f - √K * canonBM r'.toNNReal f| ≤ √K * (m * δ ^ α) := by
    intro r hr r' hr'
    rw [← mul_sub, abs_mul, abs_of_nonneg hsK]
    gcongr
    rcases le_total r r' with h | h
    · rw [abs_sub_comm]; exact osc1 r hr r' hr' h
    · exact osc1 r' hr' r hr h
  have he : (0 : ℝ) < √δ := Real.sqrt_pos.2 hδ
  obtain ⟨b1, b2, b3⟩ := hd.bounds hc hb0 hbs hsa.le he (by rw [Real.sq_sqrt hδ.le]; linarith) osc hs0
  have hM : Dc (crit K + 2) (crit K) * (√δ + √K * (m * δ ^ α)) ≤ Mc K m * δ ^ α := by
    have h1 : √δ ≤ δ ^ α := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hδ (by linarith) hα.le
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 (√K * (m * δ ^ α))) (Dc_pos (ρ := crit K) hc).le
    refine h2.trans (le_of_eq ?_)
    unfold Mc; ring
  have hX := (hy _ he).1.isPosSol (cont_dv hd.wc s)
  have hb3 := b3 _ (hX.mono (by linarith : b + δ - s ≤ q - s))
  exact ⟨j, hj, haq, b1.trans hM, ⟨hsp _ ⟨hsa, haq⟩, b2.trans hM⟩,
    hd.mem_sv (B := fun t => canonBM t f) (hb0.trans hbs) hsa haq (fun r hr => hsp r ⟨hsa.trans_le hr.1, hr.2⟩) hX (hb3.trans hM) (hy _ he).2 hTq⟩

/-- The weight of a cell. -/
theorem Fl_le (hK : 4 < K) {M z η : ℝ} (hM : 0 < M) (hη : 0 < η) (hz : 0 < z) (hzM : z ≤ M) :
    Fl K M z / Fl K η η ≤ 2 ^ ((K - 4) / 4) / Fl K η η * M ^ (K / 4) := by
  have hF : 0 < Fl K η η := by unfold Fl; positivity
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hF.le
  have hp : 0 ≤ (K - 4) / 4 := by linarith
  unfold Fl
  calc M ^ (1 - 4 / K) * z ^ (4 / K) * (M + z) ^ ((K - 4) / 4)
      ≤ M ^ (1 - 4 / K) * M ^ (4 / K) * (2 * M) ^ ((K - 4) / 4) := by
        gcongr
        linarith
    _ = 2 ^ ((K - 4) / 4) * M ^ (K / 4) := by
        rw [← Real.rpow_add hM, Real.mul_rpow two_pos.le hM.le, show 1 - 4 / K + 4 / K = 1 by ring, mul_left_comm, ← Real.rpow_add hM]
        congr 2; ring

/-- **The bad event is null.** -/
theorem bad_null (hs : SurvP) (hK : 4 < K) (hα0 : 0 < α) (hα : α < 1 / 2) (hα2 : 1 < α * (K / 4 + 1)) {ν : Measure CPath} (hν : IsBrownianReal canonBM ν)
    (m : ℕ) (q : ℚ) (hq : (0 : ℝ) < q) : ν (Bad K α m q) = 0 := by
  have hK0 : 0 < K := by linarith
  have hρ := crit_gt hK
  obtain ⟨I, hI, hg⟩ := grid hK0 hρ hν hq
  set η : ℝ := 1 / ((m : ℝ) + 1)
  have hη : 0 < η := by positivity
  have hF : 0 < Fl K η η := by unfold Fl; positivity
  set A := Mc K m
  have hA : 0 < A := Mc_pos hK m
  set C := 2 ^ ((K - 4) / 4) / Fl K η η
  have hC : 0 < C := by positivity
  have hd0 : Tendsto (fun n : ℕ => (q : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have key : ∀ᶠ n : ℕ in atTop, ν (Bad K α m q) ≤ ENNReal.ofReal (C * A ^ (K / 4 + 1) * ((q : ℝ) / n) ^ (α * (K / 4 + 1) - 1)) * I := by
    filter_upwards [eventually_gt_atTop 0, hd0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), hd0.eventually_le_const hη] with n hn h1 h2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨θ, hθ, hsum⟩ := hg n hn
    set δ := (q : ℝ) / n
    have hδ : 0 < δ := div_pos hq hn'
    have hnδ : (n : ℝ) * δ = q := by simp only [δ]; field_simp
    set M := A * δ ^ α
    have hM : 0 < M := by positivity
    have hcell : ∀ j ∈ Finset.range n, ν {f | θ + j * δ + δ ≤ q ∧ tT K f (θ + j * δ) ≤ M ∧ tT K f (θ + j * δ + δ) ∈ Ioc 0 M ∧
        futC (θ + j * δ + δ).toNNReal f ∈ Sv K η (q - (θ + j * δ + δ)) M (tT K f (θ + j * δ + δ))} ≤
        ENNReal.ofReal (C * M ^ (K / 4)) * ν {f | cT K (crit K) f (θ + j * δ).toNNReal ≤ M} := by
      intro j _
      by_cases haq : θ + j * δ + δ ≤ q
      swap
      · rw [show {f | θ + j * δ + δ ≤ q ∧ _} = (∅ : Set CPath) from eq_empty_of_forall_notMem fun f hf => haq hf.1, measure_empty]
        exact zero_le
      have hba : (θ + j * δ).toNNReal ≤ (θ + j * δ + δ).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
      have h3 := cell hs hK hν (θ + j * δ + δ).toNNReal (Y := fun p => cT K (crit K) p (θ + j * δ + δ).toNNReal) (meas_cT' hK0 hρ _)
        (E := {p | cT K (crit K) p (θ + j * δ).toNNReal ≤ M}) (measurableSet_le (meas_cT' hK0 hρ _) measurable_const) hM hη (sub_nonneg.2 haq)
        (c := ENNReal.ofReal (C * M ^ (K / 4))) fun z hz hzM => ENNReal.ofReal_le_ofReal (Fl_le hK hM hη hz hzM)
      simp only [mem_ofPred_eq, past_cT hK0 hρ hba, past_cT hK0 hρ le_rfl] at h3
      exact le_trans (measure_mono fun f (hf : _ ∧ _ ∧ _ ∧ _) => And.intro (And.intro hf.2.1 hf.2.2.1) hf.2.2.2) h3
    calc ν (Bad K α m q) ≤ ν (⋃ j ∈ Finset.range n, {f | θ + j * δ + δ ≤ q ∧ tT K f (θ + j * δ) ≤ M ∧ tT K f (θ + j * δ + δ) ∈ Ioc 0 M ∧
          futC (θ + j * δ + δ).toNNReal f ∈ Sv K η (q - (θ + j * δ + δ)) M (tT K f (θ + j * δ + δ))}) := measure_mono fun f hf => by
            obtain ⟨j, hj, h4⟩ := bad_cell hK hα0 hα hδ h1 h2 hnδ hθ hf
            exact mem_iUnion₂.2 ⟨j, hj, h4⟩
      _ ≤ _ := measure_biUnion_finset_le _ _
      _ ≤ _ := Finset.sum_le_sum hcell
      _ = ENNReal.ofReal (C * M ^ (K / 4)) * ∑ j ∈ Finset.range n, ν {f | cT K (crit K) f (θ + j * δ).toNNReal ≤ M} := (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal (C * M ^ (K / 4)) * (ENNReal.ofReal M * (I / ENNReal.ofReal δ)) := mul_le_mul_right (hsum M hM) _
      _ = _ := by
        rw [div_eq_mul_inv I, ← ENNReal.ofReal_inv_of_pos hδ, mul_comm I, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [mul_assoc C, ← Real.rpow_add_one hM.ne', Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hδ.le, Real.rpow_sub_one hδ.ne']
        ring
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * A ^ (K / 4 + 1) * ((q : ℝ) / n) ^ (α * (K / 4 + 1) - 1)) * I) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => C * A ^ (K / 4 + 1) * ((q : ℝ) / n) ^ (α * (K / 4 + 1) - 1)) atTop (𝓝 0) := by
      have h2 := (hd0.rpow_const (p := α * (K / 4 + 1) - 1) (Or.inr (by linarith))).const_mul (C * A ^ (K / 4 + 1))
      rwa [Real.zero_rpow (by linarith), mul_zero] at h2
    have h3 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hI) (b := I)
    rwa [ENNReal.ofReal_zero, zero_mul] at h3
  exact le_antisymm (ge_of_tendsto hlim key) zero_le

/-- **The estimate for two gaps gives the swallowing at the starts of the intervals without zeros.** -/
theorem gridP : GridP := by
  intro hs K hK ν hν
  have hK0 : 0 < K := by linarith
  have hρ := crit_gt hK
  set α : ℝ := (1 / 2 + 1 / (K / 4 + 1)) / 2
  have hk : (0 : ℝ) < K / 4 + 1 := by linarith
  have hk1 : 1 / (K / 4 + 1) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith)
  have hk0 : 0 < 1 / (K / 4 + 1) := by positivity
  have hα0 : 0 < α := by simp only [α]; linarith
  have hα : α < 1 / 2 := by simp only [α]; linarith
  have hα2 : 1 < α * (K / 4 + 1) := by rw [← div_lt_iff₀ hk]; simp only [α]; linarith
  have h1 : ∀ᵐ f ∂ν, ∀ m : ℕ, ∀ q : ℚ, (0 : ℝ) < q → f ∉ Bad K α m q :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun q => ae_all_iff.2 fun hq => measure_eq_zero_iff_ae_notMem.1 (bad_null hs hK hα0 hα hα2 hν m q hq)
  filter_upwards [h1, ae_BesG hK0 hρ hν, QuantumZipper.RS.bm_holder hν hα, N38_3Fin.ae_left hK hρ hν, N38_3Fin.ae_pth hK0 hρ hν] with f hbad hB hH hL hP
  intro s t hs0 hst hTs hTp
  by_contra hcon
  push Not at hcon
  have hd := drv hK hB
  rcases hs0.eq_or_lt with rfl | hsp
  · obtain ⟨x, hx, hx'⟩ := hL t.toNNReal (Real.toNNReal_pos.2 hst)
    refine hx' ?_
    have := hcon x hx
    rw [sub_zero] at this
    rw [Real.coe_toNNReal _ hst.le]
    simp only [zero_add, Real.toNNReal_zero, hP.2.1, sub_zero] at this
    exact this
  have hcv : Continuous (dv (tw K f) s) := cont_dv hd.wc s
  have hal : ∀ y > 0, Alive (dv (tw K f) s) y (t - s) := hcon
  obtain ⟨q, hq, η, hη, hlow⟩ := exists_low_rat hcv (sub_pos.2 hst) hal s
  have hpos : ∀ r ∈ Ioc s (q : ℝ), 0 < tT K f r := fun r hr =>
    lt_of_le_of_ne (hd.Tnn r) (hTp r ⟨hr.1, by linarith [hr.2, hq.2]⟩).symm
  have hTq := hpos q ⟨by linarith [hq.1], le_rfl⟩
  obtain ⟨C, hC⟩ := hH (q : ℝ).toNNReal
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge C
  obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt (lt_min (lt_min hη hTq) (lt_min hsp hq.1))
  set m := max m₁ m₂
  have hm : 1 / ((m : ℝ) + 1) < min (min η (tT K f q)) (min s (q - s)) :=
    (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right _ _)).trans_lt hm₂
  have q0 : (0 : ℝ) < q := by linarith [hq.1]
  refine hbad m q q0 ⟨hB, fun r hr h hh hh2 => (hC r ?_ h hh hh2).trans ?_, ?_, s, ?_, ?_, hTs, hpos, fun y hy => ⟨(hal y hy).mono hq.2.le, ?_⟩⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ q0.le]; exact hr
  · gcongr
    exact hm₁.trans (by exact_mod_cast le_max_left _ _)
  · exact (hm.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  · exact (hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  · linarith [hm.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  · exact (hm.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le.trans (hlow y hy)

end IGBlueprint.Lib.N72_7Fin.Ksi.Kgr
