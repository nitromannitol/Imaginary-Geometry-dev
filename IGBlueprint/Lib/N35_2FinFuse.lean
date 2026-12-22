import IGBlueprint.Lib.N35_2FinVisit
import IGBlueprint.S35FusionData

/-!
# Node 35.2: total fusion below the collision threshold

For total weight below `q/2 - 2` every word of the class fuses almost surely: from a small level
the last gap vanishes before it grows with probability at least one half (`fuse_half`), and that
level is visited at arbitrarily late times (`ae_fuse`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib N20_1Z InteractingSLE.Sec2.Assembly

variable {a b : CircleWord} {ε q μ : ℝ}

theorem gap_start {r : Radial} (h : r.atCut a 0 = b) (hs : Sib a b) (i : a.Idx) :
    r.gap a i 0 = b.gap (hs.lab i) := by
  subst h; exact (cut_gap hs i).symm

/-- The sum of all gaps; it vanishes exactly at a total fusion. -/
def fz (a : CircleWord) (r : Radial) (t : ℝ≥0) : ℝ := ∑ i, |r.gap a i t|

theorem fz_eq_zero {r : Radial} {t : ℝ≥0} : fz a r t = 0 ↔ ∀ i, r.gap a i t = 0 := by
  unfold fz
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  simp

theorem obs_fz (a : CircleWord) : Obs (fz a) := fun u t hu => by
  choose F hF he using fun i => obs_gap a i u t hu
  exact ⟨fun h => ∑ i, |F i h|, Finset.measurable_sum _ fun i _ => (hF i).abs, fun r => by
    unfold fz; simp only [he]⟩

theorem Good.fz_cont {r : Radial} (h : Good a ε q μ r) : Continuous (fz a r) :=
  continuous_finset_sum _ fun i _ => (h.gap_cont i).abs

/-- The event that `f` reaches `ℓ`. -/
def reachEv (f : Radial → Angle) (ℓ : ℝ) : Set Radial := ⋃ n : ℕ, visitEv f ℓ 0 n

theorem mem_reachEv {f : Radial → Angle} {r : Radial} (hr : Continuous (f r)) {ℓ : ℝ} :
    r ∈ reachEv f ℓ ↔ ∃ u, f r u = ℓ := by
  unfold reachEv
  rw [mem_iUnion]
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨u, -, e⟩ := (mem_visitEv hr zero_le).1 h
    exact ⟨u, e⟩
  · rintro ⟨u, e⟩
    obtain ⟨n, hn⟩ := exists_nat_ge u
    exact ⟨n, (mem_visitEv hr zero_le).2 ⟨u, ⟨zero_le, hn⟩, e⟩⟩

theorem measurableSet_reachEv {f : Radial → Angle} (hf : Obs f) (ℓ : ℝ) :
    MeasurableSet[⨆ n, filt n] (reachEv f ℓ) := by
  refine MeasurableSet.iUnion fun n => ?_
  obtain ⟨A, hA, e⟩ := exists_visitEv hf ℓ 0 n
  exact (le_iSup filt n) _ ⟨A, hA, e.symm⟩

theorem measurableSet_reachEv' {f : Radial → Angle} (hf : Obs f) (ℓ : ℝ) :
    MeasurableSet (reachEv f ℓ) := MeasurableSet.iUnion fun n => measurableSet_visitEv hf ℓ 0 n

theorem Good.rest_cont {r : Radial} (h : Good a ε q μ r) (u : ℝ≥0) (i : a.Idx) :
    Continuous ((r.rest u).gap a i) :=
  (h.gap_cont i).comp (continuous_const.add continuous_id)

/-- A level reached after a restart is reached. -/
theorem uniform_reach (hq : 0 < q) (hε : 0 < ε) {f : Radial → Angle}
    (hfc : ∀ r, Good a ε q μ r → Continuous (f r))
    (hfr : ∀ r (u t : ℝ≥0), f (r.rest u) t = f r (u + t)) {ℓ : ℝ} {p : ℝ≥0∞}
    (h : ∀ b, Cls a ε b → p ≤ radial q μ b {r | ∃ u : ℝ≥0, r.rest u ∈ reachEv f ℓ})
    (hb : Cls a ε b) : p ≤ radial q μ b (reachEv f ℓ) := by
  refine (h b hb).trans (measure_mono_ae ?_)
  filter_upwards [ae_good (μ := μ) hq hε hb] with r hr
  rintro ⟨u, hu⟩
  have hc : Continuous (f (r.rest u)) := by
    rw [show f (r.rest u) = fun t => f r (u + t) from funext (hfr r u)]
    exact (hfc r hr.1).comp (continuous_const.add continuous_id)
  obtain ⟨t, ht⟩ := (mem_reachEv hc).1 hu
  exact (mem_reachEv (hfc r hr.1)).2 ⟨u + t, by rw [← hfr]; exact ht⟩

theorem ae_reach (hq : 0 < q) (hε : 0 < ε) {f : Radial → Angle} (hf : Obs f)
    (hfc : ∀ r, Good a ε q μ r → Continuous (f r))
    (hfr : ∀ r (u t : ℝ≥0), f (r.rest u) t = f r (u + t)) {ℓ : ℝ} {p : ℝ≥0∞} (hp : 0 < p)
    (h : ∀ b, Cls a ε b → p ≤ radial q μ b {r | ∃ u : ℝ≥0, r.rest u ∈ reachEv f ℓ})
    (hb : Cls a ε b) : ∀ᵐ r ∂radial q μ b, ∃ u, f r u = ℓ := by
  have h1 := ae_of_uniform (M := reachEv f ℓ) (E := reachEv f ℓ) hq hε (measurableSet_reachEv' hf ℓ)
    hp (fun b hb => uniform_reach hq hε hfc hfr h hb) (measurableSet_reachEv hf ℓ)
    (Eventually.of_forall fun n r hr hrM => by
      have hc : Continuous (f (r.rest n)) := by
        rw [show f (r.rest n) = fun t => f r (n + t) from funext (hfr r n)]
        exact (hfc r hr).comp (continuous_const.add continuous_id)
      obtain ⟨t, ht⟩ := (mem_reachEv hc).1 hrM
      exact (mem_reachEv (hfc r hr)).2 ⟨n + t, by rw [← hfr]; exact ht⟩) hb
  filter_upwards [h1, ae_good (μ := μ) hq hε hb] with r hr hg
  exact (mem_reachEv (hfc r hg.1)).1 hr

/-- **The last gap visits every interior level almost surely.** -/
theorem ae_visit (hq : 0 < q) (hε : 0 < ε) (hc : -2 < a.total) {m i₀ : a.Idx}
    (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i) {ℓ : ℝ} (hℓ : ℓ ∈ Ioo 0 (2 * π)) (hb : Cls a ε b) :
    ∀ᵐ r ∂radial q μ b, ∃ u, r.gap a m u = ℓ := by
  refine ae_reach (f := fun r => r.gap a m) (p := 1 * ENNReal.ofReal (1 / 2)) hq hε (obs_gap a m)
    (fun r hr => hr.gap_cont m) (fun r u t => rfl) (by simp) (fun b hb => ?_) hb
  refine visit_restart (δ := 2 * π) hq hε hc hm hi hℓ Real.two_pi_pos
    (measurableSet_reachEv' (obs_gap a m) ℓ) (fun b hb hbm _ => ?_) hb
  have := isProb (μ := μ) hq hb
  rw [← measure_univ (μ := radial q μ b)]
  refine measure_mono_ae ?_
  filter_upwards [ae_good (μ := μ) hq hε hb] with r hr _
  refine (mem_reachEv (f := fun r => r.gap a m) (hr.1.gap_cont m)).2 ⟨0, ?_⟩
  rw [gap_start hr.2 hb.sib, hbm]

/-- **From a small level the last gap vanishes before it grows**, with probability at least one
half. -/
theorem fuse_half (hq : 0 < q) (hε : 0 < ε) (hc : -2 < a.total) (hc' : a.total < q / 2 - 2)
    {m i₀ : a.Idx} (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i) :
    ∃ ℓ ∈ Ioo 0 (2 * π), ∀ b (hb : Cls a ε b), b.gap (hb.sib.lab m) = ℓ →
      ENNReal.ofReal (1 / 2) ≤ radial q μ b (reachEv (fz a) 0) := by
  have hR := Rw_nonneg a
  have hδ : 0 < ε / 2 := by linarith
  -- the exponent
  set β : ℝ := (1 - 2 * (a.total + 2) / q) / 2 with hβdef
  have hfrac : 2 * (a.total + 2) / q < 1 := by rw [div_lt_one hq]; linarith
  have hfrac0 : 0 < 2 * (a.total + 2) / q := div_pos (by linarith) hq
  have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hgap : 0 < q * (1 - β) / 2 - 2 * ((a.total + 2) / 2) := by
    have : q * (1 - β) / 2 = q / 4 + (a.total + 2) / 2 := by rw [hβdef]; field_simp; ring
    rw [this]; linarith
  set gp := q * (1 - β) / 2 - 2 * ((a.total + 2) / 2) with hgp
  -- the outer level
  set K := (1 + Rw a) * (q * |μ|) with hK
  have hK0 : 0 ≤ K := by positivity
  set y₀ := min π (gp / (K + 1)) with hy₀def
  have hy₀0 : 0 < y₀ := lt_min Real.pi_pos (by positivity)
  have hsm : 2 * ((a.total + 2) / 2) + (1 + Rw a) * (q * |μ|) * y₀ ≤ q * (1 - β) / 2 := by
    have h1 : K * y₀ ≤ gp := by
      calc K * y₀ ≤ K * (gp / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK0
        _ ≤ gp := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  -- the inner level
  have hlim : Tendsto (fun s : ℝ => (((1 + Rw a) * s) ^ β + C3 a (ε / 2) β * (s ^ β / β)) /
      (ε / 2 * y₀) ^ β) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => (((1 + Rw a) * s) ^ β + C3 a (ε / 2) β * (s ^ β / β)) /
        (ε / 2 * y₀) ^ β :=
      (((continuous_const.mul continuous_id).rpow_const fun _ => .inr hβ.1.le).add
        (continuous_const.mul ((continuous_id.rpow_const fun _ => .inr hβ.1.le).div_const _))).div_const _
    have h2 := h1.tendsto 0
    simpa [Real.zero_rpow hβ.1.ne'] using h2
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1
    (hlim.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  set ℓ := min (e / 2) (y₀ / 2)
  have hℓ0 : 0 < ℓ := lt_min (by linarith) (by linarith)
  have hℓy : ℓ < y₀ := (min_le_right _ _).trans_lt (by linarith)
  have hval := hball (y := ℓ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hℓ0]; exact (min_le_left _ _).trans_lt (by linarith))
  have hy₀π : y₀ ≤ π := min_le_left _ _
  refine ⟨ℓ, ⟨hℓ0, by linarith [Real.pi_pos]⟩, fun b hb hbm => ?_⟩
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ :=
    N21_1Pair.exists_radialCode_experiment (μ := μ) hq hb.ord (hb.not_killed hε)
  set N := N21_1Pair.codeNoise
  -- the localized events
  let E : ℕ → Set PCode := fun n => {c | ∃ t ≤ (n : ℝ≥0), y₀ ≤ (X c).gap a m t ∧
    ∀ u ≤ t, |N u c| < n ∧ ℓ / (n + 1) < (X c).gap a m u}
  have hEb : ∀ n, P (E n) ≤ ENNReal.ofReal (1 / 2) := fun n => by
    have h1 := reach_loc hq hε hb hX hXc hm hi hβ hy₀π hsm (by rw [hbm]; exact ⟨hℓ0, hℓy⟩)
      (η := ℓ / (n + 1)) (by positivity) (by
        rw [hbm]; exact div_le_self hℓ0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])) n (n : ℝ≥0)
    rw [hbm] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal hval)
  have hEm : Monotone E := by
    intro n n' hnn c hc
    obtain ⟨t, ht, hyt, hu⟩ := hc
    have h1 : (n : ℝ) ≤ n' := by exact_mod_cast hnn
    refine ⟨t, ht.trans (by exact_mod_cast hnn), hyt, fun u hut => ⟨(hu u hut).1.trans_le h1, ?_⟩⟩
    exact (div_le_div_of_nonneg_left hℓ0.le (by positivity) (by linarith)).trans_lt (hu u hut).2
  have hU : P (⋃ n, E n) ≤ ENNReal.ofReal (1 / 2) := by
    rw [hEm.measure_iUnion]; exact iSup_le hEb
  have hFm : MeasurableSet (reachEv (fz a) 0) := measurableSet_reachEv' (obs_fz a) 0
  rw [← hL, Measure.map_apply hX.2.1 hFm]
  have hvis := ae_visit (μ := μ) hq hε hc hm hi (ℓ := y₀)
    ⟨hy₀0, hy₀π.trans_lt (by linarith [Real.pi_pos])⟩ hb
  have hgood := ae_good (μ := μ) hq hε hb
  rw [← hL] at hvis hgood
  have hvis := ae_of_ae_map hX.2.1.aemeasurable hvis
  have hgood := ae_of_ae_map hX.2.1.aemeasurable hgood
  have hsub : (X ⁻¹' reachEv (fz a) 0)ᶜ ≤ᵐ[P] ⋃ n, E n := by
    filter_upwards [hvis, hgood] with c ⟨t, ht⟩ hg hcn
    obtain ⟨B, -, -, hr, -⟩ := hg.1.run
    have hpos : ∀ u, 0 < (X c).gap a m u := fun u => by
      refine lt_of_le_of_ne (hr.mem m u).1 fun h0 => hcn ?_
      refine (mem_reachEv hg.1.fz_cont).2 ⟨u, fz_eq_zero.2 fun i => ?_⟩
      exact le_antisymm (h0 ▸ hr.mono i m u (hm i)) (hr.mem i u).1
    -- the bounds on `[0, t]`
    obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le : 0 ≤ t))
      ((hr.cont m).continuousOn (s := Icc 0 t))
    obtain ⟨u₁, -, hu₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : 0 ≤ t))
      ((N21_1Pair.continuous_codeNoise c).abs.continuousOn (s := Icc 0 t))
    obtain ⟨n1, h1⟩ := exists_nat_gt (ℓ / (X c).gap a m u₀)
    obtain ⟨n2, h2⟩ := exists_nat_gt |N u₁ c|
    obtain ⟨n3, h3⟩ := exists_nat_ge t
    refine mem_iUnion.2 ⟨max n1 (max n2 n3), t, h3.trans ?_, ht.ge, fun u hu => ⟨?_, ?_⟩⟩
    · exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    · refine (hu₁ ⟨zero_le, hu⟩).trans_lt (h2.trans_le ?_)
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    · refine lt_of_lt_of_le ?_ (hu₀ ⟨zero_le, hu⟩)
      rw [div_lt_comm₀ (by positivity) (hpos u₀)]
      refine h1.trans ?_
      have : (n1 : ℝ) ≤ (max n1 (max n2 n3) : ℕ) := by exact_mod_cast le_max_left _ _
      linarith
  have h3 := (measure_mono_ae hsub).trans hU
  rw [prob_compl_eq_one_sub (hX.2.1 hFm), tsub_le_iff_right] at h3
  have h5 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [h5] at h3
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h3

/-- **Total fusion.** -/
theorem ae_fuse (hq : 0 < q) (hε : 0 < ε) (hc : -2 < a.total) (hc' : a.total < q / 2 - 2)
    {m i₀ : a.Idx} (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i) (hb : Cls a ε b) :
    ∀ᵐ r ∂radial q μ b, ∃ t, r.fullFusion a t := by
  obtain ⟨ℓ, hℓ, h⟩ := fuse_half (μ := μ) hq hε hc hc' hm hi
  have := ae_reach (p := ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)) hq hε (obs_fz a)
    (fun r hr => hr.fz_cont) (fun r u t => rfl) (ENNReal.mul_pos (by simp) (by simp)) (fun b hb =>
      visit_restart (δ := 2 * π) hq hε hc hm hi hℓ Real.two_pi_pos
        (measurableSet_reachEv' (obs_fz a) 0) (fun b hb hbm _ => h b hb hbm) hb) hb
  filter_upwards [this] with r ⟨u, hu⟩
  exact ⟨u, fz_eq_zero.1 hu⟩

end IGBlueprint.Lib.N35_2Fin
