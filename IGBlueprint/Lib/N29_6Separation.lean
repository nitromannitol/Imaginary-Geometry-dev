import IGBlueprint.Lib.N29_6Defs
import IGBlueprint.Lib.N27_1_ShorePieces
import IGBlueprint.Lib.N24_3TraceKernelContinuity

/-!
Separation for node 29.6: at a fresh time the gap of a generated ray is strictly between zero and
a full turn. If it were not, the driver and the force point would coincide at that time, and a
short restart would send the tip to the hull of the restart time.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_6
open N23_1 N22_1 RadSew

theorem cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  rw [cis, cis, cis, ← Complex.exp_add]; push_cast; ring_nf

theorem cis_fracTurn (u : ℝ) : cis (fracTurn u) = cis u := by
  have h := Complex.norm_mul_exp_arg_mul_I (cis u)
  rw [N74_1Full.norm_cis'] at h
  simpa [fracTurn, cis] using h

theorem cis_neg_fracTurn (u : ℝ) : cis (-fracTurn u) = cis (-u) := by
  have h := cis_fracTurn u
  unfold cis at h ⊢
  push_cast
  rw [neg_mul, neg_mul, Complex.exp_neg, Complex.exp_neg, h]

variable {e : PlaneRay} {t : ℝ}

theorem separation (hg : e.generated) (_hc : Continuous e.X)
    (hw : Windows e) (hf : e.freshTip t) : e.X t ∈ Ioo 0 fullTurn := by
  have G := hg t
  have hXt := (G.2.2.2 t le_rfl).1
  have hAt := (G.2.2.2 t le_rfl).2.1
  by_contra hX
  have hend : e.X t = 0 ∨ e.X t = 2 * π := by
    rcases hXt.1.lt_or_eq with h0 | h0
    · rcases hXt.2.lt_or_eq with h1 | h1
      · exact absurd ⟨h0, h1⟩ hX
      · exact Or.inr h1
    · exact Or.inl h0.symm
  have hU : ContinuousAt e.U t :=
    (hg (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hUδ⟩ := Metric.continuousAt_iff.1 hU (1 / 8) (by norm_num)
  set c := Real.cot (1 / 8) with hc
  set T : ℝ := min (δ / 2) (min (1 / 2) (1 / (4 * (|c| + 1)))) with hT
  have hT0 : 0 < T := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hTδ : T < δ := (min_le_left _ _).trans_lt (by linarith)
  have hT1 : T < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hTc : c * T ≤ 1 / 4 := by
    have h1 : T ≤ 1 / (4 * (|c| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (|c| + 1) * T ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    calc c * T ≤ (|c| + 1) * T :=
          mul_le_mul_of_nonneg_right ((le_abs_self c).trans (by linarith)) hT0.le
      _ ≤ 1 / 4 := h2
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show t - T < t by linarith)
  have Ga := G.2.2.2 (a : ℝ) ha2.le
  set W : Angle := (e.inward a).W with hW
  set g : Angle := fun r => 2 * π - e.X ((a : ℝ) + r) with hg'
  have hWval : ∀ r : ℝ≥0, W r = e.w a - (e.U ((a : ℝ) + r) - e.U a) := fun r => rfl
  have hosc : ∀ x ∈ Icc (0 : ℝ) T,
      |W (((0 : ℚ) : ℝ).toNNReal + x.toNNReal) - W ((0 : ℚ) : ℝ).toNNReal| ≤ 1 / 4 := by
    intro x hx
    simp only [Rat.cast_zero, Real.toNNReal_zero, zero_add, hWval, Real.coe_toNNReal x hx.1,
      NNReal.coe_zero, add_zero, sub_self, sub_zero]
    have h1 : |e.U a - e.U t| < 1 / 8 := hUδ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h2 : |e.U (a + x) - e.U t| < 1 / 8 := hUδ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    rw [abs_lt] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨pole, y, -, -, -, hforce, -⟩ := (hw a).1 0 le_rfl T hT0 hT1 hTc hosc
  have hs0 : ∀ f : Angle, shiftW f ((0 : ℚ) : ℝ).toNNReal = f := by
    intro f
    funext r
    simp [shiftW]
  rw [hs0, hs0] at hforce
  set r : ℝ≥0 := (t - (a : ℝ)).toNNReal with hr
  have hrv : (r : ℝ) = t - a := Real.coe_toNNReal _ (by linarith)
  have har : (a : ℝ) + r = t := by rw [hrv]; ring
  have hgen0 : diskGenerated W 0 := (Ga.2.2.2 0 (by simpa using ha2.le)).1
  have hcont : ContinuousOn (radialTip W) (Iic r) := by
    refine Ga.2.2.1.mono fun q hq => ?_
    have h1 : (q : ℝ) ≤ r := NNReal.coe_le_coe.2 hq
    show (a : ℝ) + q ≤ t
    linarith
  set S : Set ℝ≥0 := Iic r ∩ radialTip W ⁻¹' circle with hS
  have hScl : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Iic isClosed_sphere
  have hScpt : IsCompact S :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) r)).of_isClosed_subset hScl
      fun q hq => ⟨zero_le, hq.1⟩
  have h0S : (0 : ℝ≥0) ∈ S := by
    refine ⟨mem_Iic.2 zero_le, ?_⟩
    show radialTip W 0 ∈ circle
    rw [N20_2.radialTip_time_zero hgen0]
    exact mem_sphere_zero_iff_norm.2 (N74_1Full.norm_cis' _)
  obtain ⟨τ, hτS, hτmax⟩ := hScpt.exists_isGreatest ⟨0, h0S⟩
  have hread := hforce r τ (by rw [hrv]; linarith) hτS.1 hτS.2
    (fun q hq hqc => hτmax ⟨hq, hqc⟩)
  set z : ℂ := cis (W r + g r) with hz
  have hζ : ‖radialInv W r z‖ = 1 := by
    rw [hread]
    split
    · exact N74_1Full.norm_cis' _
    · exact mem_sphere_zero_iff_norm.1 hτS.2
  have hstep := (Ga.2.2.2 r har.le).2.2 z (by
    have : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (N74_1Full.norm_cis' _).le
    show z ∈ closure (ball (0 : ℂ) 1)
    rwa [closure_ball _ one_ne_zero])
  rw [har] at hstep
  have hzw : z = cis (e.w t) := by
    have hgr : cis (g r) = 1 := by
      have : g r = 2 * π - e.X t := by simp only [hg', har]
      rw [this]
      rcases hend with h | h <;> rw [h] <;> simp [cis]
    have hWr : W r = -fracTurn (e.U a) + (e.U a - e.U t) := by
      rw [hWval, har]; unfold PlaneRay.w; ring
    rw [hz, cis_add', hgr, mul_one, hWr, cis_add', cis_neg_fracTurn, ← cis_add']
    unfold PlaneRay.w
    rw [cis_neg_fracTurn]
    congr 1
    ring
  have htip : pt (e.η t) = e.inv a (pt (radialInv W r z)) := by
    have h := hAt.2
    unfold cpt at h
    rw [← h, ← hzw]
    exact hstep
  have hhull := N27_1.Q025.Items.circle_mem_hull Ga.2.1.1 (mem_insert _ _)
    (N24_3.compact_trace_of_continuous_prefix G.1 G.2.2.1 ha2.le) hζ
  rw [← htip] at hhull
  obtain ⟨w, hwm, hwe⟩ := hhull
  have hwt : w = e.η t := OnePoint.coe_injective hwe
  rw [hwt] at hwm
  rcases hwm with h | ⟨q, hq, hqe⟩
  · exact hf.1 h
  · exact hf.2 ⟨q, lt_of_le_of_lt hq ha2, hqe⟩

end IGBlueprint.Lib.N29_6
