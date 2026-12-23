import IGBlueprint.RadialMarkov
import IGBlueprint.Lib.N36_3Defs
import IGBlueprint.Lib.N20_1LevelStop
import IGBlueprint.Lib.N21_1DiskImageAC
import IGBlueprint.Lib.N24_1SurvivorCond

/-!
# Node 36.3: the cut time is a stopping time

The first time the gap of a mark has a given value, on the event that there is such a time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

/-- The first time the gap of mark `j` is `b`; zero if there is none. -/
def hitTime (j : ℕ) (b : ℝ) (r : Radial) : ℝ≥0 := sInf {s | gapAt r j s = b}

theorem continuous_gapAt {j : ℕ} {r : Radial} (hW : Continuous r.W) (hV : Continuous (r.V j)) :
    Continuous fun s => gapAt r j s :=
  (hW.add continuous_const).sub hV

theorem gapAt_hitTime {j : ℕ} {b : ℝ} {r : Radial} (hW : Continuous r.W)
    (hV : Continuous (r.V j)) (hit : ∃ s, gapAt r j s = b) : gapAt r j (hitTime j b r) = b :=
  (isClosed_eq (continuous_gapAt hW hV) continuous_const).csInf_mem hit (OrderBot.bddBelow _)

theorem hitTime_le_iff {j : ℕ} {b : ℝ} {r : Radial} (hW : Continuous r.W)
    (hV : Continuous (r.V j)) (hit : ∃ s, gapAt r j s = b) (t : ℝ≥0) :
    hitTime j b r ≤ t ↔ ∃ s ≤ t, gapAt r j s = b := by
  constructor
  · exact fun h => ⟨_, h, gapAt_hitTime hW hV hit⟩
  · rintro ⟨s, hs, he⟩
    exact (csInf_le (OrderBot.bddBelow {s : ℝ≥0 | gapAt r j s = b}) he).trans hs

/-- A visit before `t` is read from the samples before `t`. -/
theorem visit_iff_samples {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) (b : ℝ) :
    (∃ s ≤ t, g s = b) ↔
      ∀ n : ℕ, ∃ q : ℚ, |g (min t (q : ℝ).toNNReal) - b| ≤ 1 / ((n : ℝ) + 1) := by
  have hf : Continuous fun s => |g s - b| := (hg.sub continuous_const).abs
  constructor
  · rintro ⟨s, hs, he⟩ n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hdense : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
      (Function.Surjective.denseRange fun x : ℝ≥0 => ⟨(x : ℝ), Real.toNNReal_coe⟩).comp
        Rat.denseRange_cast continuous_real_toNNReal
    have hc : Continuous fun x : ℝ≥0 => |g (min t x) - b| :=
      hf.comp (continuous_const.min continuous_id)
    have hopen : IsOpen {x : ℝ≥0 | |g (min t x) - b| < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt hc continuous_const
    have hne : {x : ℝ≥0 | |g (min t x) - b| < 1 / ((n : ℝ) + 1)}.Nonempty := by
      refine ⟨s, ?_⟩
      simp only [mem_setOf_eq, min_eq_right hs, he, sub_self, abs_zero]
      exact hpos
    obtain ⟨q, hq⟩ := hdense.exists_mem_open hopen hne
    exact ⟨q, hq.le⟩
  · intro h
    obtain ⟨s, hs, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn
      ⟨0, le_rfl, zero_le⟩ hf.continuousOn
    refine ⟨s, hs.2, ?_⟩
    have h0 : |g s - b| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq⟩ := h n
      have h1 : |g s - b| ≤ |g (min t (q : ℝ).toNNReal) - b| :=
        hmin ⟨zero_le, min_le_left _ _⟩
      rw [zero_add]
      exact h1.trans (hq.trans hn.le)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

private theorem measurable_gapAt_past (j : ℕ) {u t : ℝ≥0} (hu : u ≤ t) :
    Measurable[observed (fun r : Radial => r.past t)] (fun r => gapAt r j u) := by
  let F (h : N20_1Z.Hist) : ℝ := h.1 u + fullTurn - h.2.1 j u
  have hm : Measurable F :=
    (((measurable_pi_apply u).comp measurable_fst).add_const _).sub
      ((measurable_pi_apply u).comp ((measurable_pi_apply j).comp
        (measurable_fst.comp measurable_snd)))
  have he : (fun r : Radial => gapAt r j u) = F ∘ fun r => r.past t := by
    funext r
    simp [F, gapAt, Radial.past, min_eq_right hu]
  rw [he]
  exact hm.comp (Measurable.of_comap_le le_rfl)

theorem recordStop_hitTime {P : Measure Radial} {j : ℕ} {b : ℝ}
    (h : ∀ᵐ r ∂P, Continuous r.W ∧ Continuous (r.V j) ∧ ∃ s, gapAt r j s = b) :
    RecordStop P Radial.past (hitTime j b) := by
  have hknown (t : ℝ≥0) :
      Known P (observed fun r : Radial => r.past t) {r | hitTime j b r ≤ t} := by
    refine ⟨⋂ n : ℕ, ⋃ q : ℚ, {r : Radial |
      |gapAt r j (min t (q : ℝ).toNNReal) - b| ≤ 1 / ((n : ℝ) + 1)}, ?_, ?_⟩
    · letI : MeasurableSpace Radial := observed fun r : Radial => r.past t
      refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
      exact measurableSet_le
        (((measurable_gapAt_past j (min_le_left _ _)).sub measurable_const).abs)
        measurable_const
    · filter_upwards [h] with r hr
      obtain ⟨hW, hV, hit⟩ := hr
      simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
      exact (hitTime_le_iff hW hV hit t).trans
        (visit_iff_samples (continuous_gapAt hW hV) t b)
  refine ⟨?_, hknown⟩
  have hnull (t : ℝ≥0) : NullMeasurableSet {r | hitTime j b r ≤ t} P := by
    obtain ⟨E, hE, he⟩ := hknown t
    exact ⟨E, (N20_1Z.measurable_past t).comap_le E hE, he.mono fun _ h => propext h⟩
  have h2 := measurable_of_Iic (δ := NullMeasurableSpace Radial P) (f := hitTime j b) hnull
  exact (show NullMeasurable (hitTime j b) P from fun E hE => h2 hE).aemeasurable

/-! ### The gap of the force mark reaches every small level -/

theorem cot_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < π) : Real.cot y ≤ Real.cot x := by
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (hxy.trans_lt hy)
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (hx.trans_le hxy) hy
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_le_div_iff₀ hsy hsx]
  have h : 0 ≤ Real.sin (y - x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at h
  linarith

/-- A Brownian motion does not stay below a line of negative slope. -/
theorem measure_below_line {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {K b c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    P {ω | ∀ t : ℝ≥0, Real.sqrt K * B t ω ≤ b - c * t} = 0 := by
  have hlim : Tendsto (fun T : ℝ≥0 => ENNReal.ofReal (4 * K / c ^ 2 * (T : ℝ)⁻¹)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h : Tendsto (fun T : ℝ≥0 => (T : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp h).const_mul (4 * K / c ^ 2)
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [eventually_ge_atTop (Real.toNNReal (2 * b / c)), eventually_gt_atTop 0]
    with T hT hT0
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  set d : ℝ := c * T / (2 * Real.sqrt K) with hd
  have hd0 : 0 < d := by positivity
  have hsub : {ω | ∀ t : ℝ≥0, Real.sqrt K * B t ω ≤ b - c * t} ⊆ B T ⁻¹' {x | d ≤ |x|} := by
    intro ω hω
    have h1 := hω T
    have h2 : 2 * b ≤ c * T := by
      have h3 : 2 * b / c ≤ (T : ℝ) := (Real.le_coe_toNNReal _).trans (by exact_mod_cast hT)
      rw [div_le_iff₀ hc] at h3
      linarith
    have h4 : d ≤ -B T ω := by
      rw [hd, div_le_iff₀ (by positivity)]
      nlinarith
    exact h4.trans (neg_le_abs _)
  have hlaw := hB.toIsPreBrownianReal.hasLaw_eval T
  have hcheb : gaussianReal 0 T {x | d ≤ |x|} ≤ ENNReal.ofReal (T / d ^ 2) := by
    have h := meas_ge_le_variance_div_sq (μ := gaussianReal 0 T) (X := id)
      (memLp_id_gaussianReal' 2 (by simp)) hd0
    rw [variance_id_gaussianReal] at h
    simpa only [id_eq, integral_id_gaussianReal, sub_zero] using h
  have hm : MeasurableSet {x : ℝ | d ≤ |x|} :=
    measurableSet_le measurable_const measurable_id.abs
  have he : P (B T ⁻¹' {x | d ≤ |x|}) = gaussianReal 0 T {x | d ≤ |x|} := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm]
  have e2 : (T : ℝ) / d ^ 2 = 4 * K / c ^ 2 * (T : ℝ)⁻¹ := by
    rw [hd]
    have h5 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
    field_simp
    rw [h5]
    ring
  calc P {ω | ∀ t : ℝ≥0, Real.sqrt K * B t ω ≤ b - c * t}
      ≤ P (B T ⁻¹' {x | d ≤ |x|}) := measure_mono hsub
    _ ≤ ENNReal.ofReal (T / d ^ 2) := he ▸ hcheb
    _ = _ := by rw [e2]

/-- On a solution of the radial equations whose only weighted mark starts at the driver, the gap
of that mark reaches `b` unless the driving motion stays below a line. -/
theorem below_of_not_hit {K b : ℝ} (hK : 4 < K) (hb0 : 0 < b) (hbπ : b < π) {a : CircleWord}
    (j : a.Idx) (hgap : a.gap j = 2 * π) (ht : a.turns j = 0)
    (hρ : ∀ i, a.ρ i = if i = j then K - 6 else 0) {r : Radial} {B : Angle}
    (hs : r.solves K 0 a B) (hl : r.life = ⊤) (h0 : B 0 = 0)
    (hno : ∀ s, gapAt r j s ≠ b) (t : ℝ≥0) :
    Real.sqrt K * B t ≤ b - (K - 4) / 2 * Real.cot (b / 2) * t := by
  have hle (t : ℝ≥0) : (t : ℝ≥0∞) ≤ r.life := by rw [hl]; exact le_top
  have hoff : a.offset j = 0 := by simp [CircleWord.offset, ht]
  have haj : a.v j = a.w + 2 * π := by
    unfold CircleWord.gap at hgap
    rw [hoff] at hgap
    linarith
  have hg (s : ℝ≥0) : r.gap a j s = 2 * π - gapAt r j s := by
    unfold Radial.gap gapAt fullTurn
    rw [hoff]
    ring
  have heq (t : ℝ≥0) : gapAt r j t = Real.sqrt K * B t - (K - 4) / 2 * cotInt (r.gap a j) t := by
    have h := hs.2 t (hle t)
    have hV := (h.2.2.1 j).2
    have hW := h.2.2.2
    have hsum : ∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) t = (K - 6) * cotInt (r.gap a j) t := by
      rw [Finset.sum_eq_single j]
      · rw [hρ, if_pos rfl]
      · intro i _ hi
        rw [hρ, if_neg hi, zero_mul]
      · exact fun h => absurd (Finset.mem_univ j) h
    unfold gapAt fullTurn
    rw [hV, hW, hsum, haj]
    ring
  have hcont : Continuous fun s => gapAt r j s :=
    continuous_gapAt hs.1.1 (hs.1.2.1 j.val)
  have hstart : gapAt r j 0 = 0 := by
    rw [heq 0, h0]
    simp [cotInt]
  have hlt (s : ℝ≥0) : gapAt r j s < b := by
    by_contra h
    have h1 : b ∈ Icc (gapAt r j 0) (gapAt r j s) := ⟨by rw [hstart]; exact hb0.le, not_lt.1 h⟩
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc zero_le hcont.continuousOn h1
    exact hno u hu
  have hcot : 0 < Real.cot (b / 2) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  have hI : cotInt (r.gap a j) t ≤ -(Real.cot (b / 2) * t) := by
    have hint := radial_cot_intervalIntegrable hs (hle t) j
    have hae := ((hs.2 t (hle t)).2.2.1 j).1.1
    have h := intervalIntegral.integral_mono_ae_restrict (g := fun _ => -Real.cot (b / 2))
      (NNReal.coe_nonneg t) hint intervalIntegrable_const (by
        filter_upwards [hae] with u hu
        rw [hg] at hu ⊢
        have h1 : 0 < gapAt r j u.toNNReal := by linarith [hu.2]
        have h2 := hlt u.toNNReal
        have h3 : Real.cot ((2 * π - gapAt r j u.toNNReal) / 2) =
            -Real.cot (gapAt r j u.toNNReal / 2) := by
          rw [show (2 * π - gapAt r j u.toNNReal) / 2 = π - gapAt r j u.toNNReal / 2 by ring,
            Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
            neg_div]
        rw [h3, neg_le_neg_iff]
        exact cot_anti (by linarith) (by linarith) (by linarith [Real.pi_pos]))
    refine h.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h := hlt t
  rw [heq t] at h
  have h6 : (K - 4) / 2 * cotInt (r.gap a j) t ≤ (K - 4) / 2 * -(Real.cot (b / 2) * t) :=
    mul_le_mul_of_nonneg_left hI (by linarith)
  have h7 : 0 ≤ (K - 4) / 2 * Real.cot (b / 2) * t :=
    mul_nonneg (mul_nonneg (by linarith) hcot.le) (NNReal.coe_nonneg t)
  have h8 : gapAt r j t < b := hlt t
  have h9 : Real.sqrt K * B t + (K - 4) / 2 * Real.cot (b / 2) * t ≤
      Real.sqrt K * B t - (K - 4) / 2 * cotInt (r.gap a j) t := by
    linarith
  rw [← heq t] at h9
  linarith

theorem ae_hit_level {K b : ℝ} (hK : 4 < K) (hb0 : 0 < b) (hbπ : b < π) {a : CircleWord}
    (ha : a.legal) (j : a.Idx) (hgap : a.gap j = 2 * π) (ht : a.turns j = 0)
    (hρ : ∀ i, a.ρ i = if i = j then K - 6 else 0) :
    ∀ᵐ r ∂radial K 0 a, Continuous r.W ∧ Continuous (r.V j) ∧
      (r.life = ⊤ → ∃ s, gapAt r j s = b) := by
  have hK0 : 0 < K := by linarith
  set S : Set Radial := ⋃ N : ℕ, ⋂ n : ℕ, ⋃ q : ℚ,
    {r | |gapAt r j (min (N : ℝ≥0) (q : ℝ).toNNReal) - b| ≤ 1 / ((n : ℝ) + 1)} with hS
  have hSm : MeasurableSet S := by
    refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iUnion fun q => measurableSet_le ?_ measurable_const
    exact (((RadTransfer.measurable_W _).add_const _).sub (RadTransfer.measurable_V _ _)
      |>.sub measurable_const).abs
  have hLm : MeasurableSet {r : Radial | r.life = ⊤} :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp RadTransfer.measurable_obs)))
      (measurableSet_singleton ⊤)
  have hlaw : RadialLaw K 0 a (radial K 0 a) :=
    Classical.epsilon_spec (N21_1Pair.existsUnique_radialLaw_all hK0 ha.1).exists
  have hT : ∀ᵐ r ∂radial K 0 a, r.life = ⊤ → r ∈ S := by
    obtain ⟨e, F, X, B, hsde, hX⟩ := hlaw
    have hB : IsBrownianReal B e.law := hsde.2.2.1.1
    have h0 : ∀ᵐ ω ∂e.law, B 0 ω = 0 := by
      have h := hB.toIsPreBrownianReal.hasLaw_eval 0
      refine ae_of_ae_map (p := fun x : ℝ => x = 0) h.aemeasurable ?_
      rw [h.map_eq, gaussianReal_zero_var, ae_dirac_eq]
      exact rfl
    have hc : 0 < (K - 4) / 2 * Real.cot (b / 2) := by
      refine mul_pos (by linarith) ?_
      rw [Real.cot_eq_cos_div_sin]
      exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
    have hD := measure_below_line hB (b := b) hK0 hc
    rw [← hX.2, ae_map_iff hX.1 (p := fun r : Radial => r.life = ⊤ → r ∈ S)
      (by
        have : {r : Radial | r.life = ⊤ → r ∈ S} = {r : Radial | r.life = ⊤}ᶜ ∪ S := by
          ext r
          exact imp_iff_not_or
        rw [this]
        exact hLm.compl.union hSm)]
    filter_upwards [hsde.2.2.2.2, h0, measure_eq_zero_iff_ae_notMem.1 hD] with ω hsol h0ω hnot hl
    have hit : ∃ s, gapAt (X ω) j s = b := by
      by_contra hno
      rw [not_exists] at hno
      exact hnot fun t => below_of_not_hit hK hb0 hbπ j hgap ht hρ hsol hl h0ω hno t
    obtain ⟨s, hs⟩ := hit
    obtain ⟨N, hN⟩ := exists_nat_ge s
    refine mem_iUnion.2 ⟨N, ?_⟩
    have h := (visit_iff_samples (continuous_gapAt hsol.1.1 (hsol.1.2.1 j.val)) N b).1 ⟨s, hN, hs⟩
    exact mem_iInter.2 fun n => mem_iUnion.2 (h n)
  filter_upwards [hT, N24_1.ae_radial_solves_all (μ := 0) hK0 ha] with r hr hsol
  refine ⟨hsol.2.1, hsol.2.2.1 _, fun hl => ?_⟩
  obtain ⟨N, hN⟩ := mem_iUnion.1 (hr hl)
  have hN' : ∀ n : ℕ, ∃ q : ℚ,
      |gapAt r j.val (min (N : ℝ≥0) (q : ℝ).toNNReal) - b| ≤ 1 / ((n : ℝ) + 1) := fun n => by
    simpa only [mem_iUnion, mem_setOf_eq] using mem_iInter.1 hN n
  obtain ⟨s, -, hs⟩ := (visit_iff_samples (continuous_gapAt hsol.2.1 (hsol.2.2.1 j.val)) N b).2 hN'
  exact ⟨s, hs⟩

end IGBlueprint.Lib.N36_3
