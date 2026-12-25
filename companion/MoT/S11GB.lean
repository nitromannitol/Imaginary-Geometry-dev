import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N73_1FinNear
import MoT.S11GDef

/-! # 11-G: proof of (c)

After time `t` a simple proper trace stays at a positive distance `d` from its starting point `0`. So after
division by `ε` it lies outside the disk of radius `d/ε`, which is small near `∞` on the sphere. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint

namespace MoT.S11G

/-- A simple proper trace stays away from its starting point after any positive time. -/
theorem exists_away {η : ℝ≥0 → ℂ} (hc : Continuous η) (hinj : Function.Injective η) (h0 : η 0 = 0)
    (hinf : Tendsto (pt ∘ η) atTop (𝓝 pole)) {t : ℝ≥0} (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ ∀ u, t ≤ u → d ≤ ‖η u‖ := by
  have hcob : Tendsto (fun u => ‖η u‖) atTop atTop := by
    refine tendsto_norm_cobounded_atTop.comp ?_
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
      ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 hinf
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hcob.eventually_ge_atTop 1)
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := t) (b := max t M)).exists_isMinOn
    ⟨t, le_rfl, le_max_left _ _⟩ hc.norm.continuousOn
  have hpos : 0 < ‖η u₀‖ := by
    refine norm_pos_iff.2 fun h => ?_
    exact (ht.trans_le hu₀.1).ne' (hinj (h.trans h0.symm))
  refine ⟨min 1 ‖η u₀‖, lt_min one_pos hpos, fun u hu => ?_⟩
  rcases le_total u (max t M) with h | h
  · exact (min_le_right _ _).trans (hmin ⟨hu, h⟩)
  · exact (min_le_left _ _).trans (hM u ((le_max_right _ _).trans h))

theorem sdist_far' {x y : Sph} {M : ℝ} (hM : 0 < M) (hx : x = pole ∨ ∃ z, x = pt z ∧ M ≤ ‖z‖)
    (hy : ∃ z, y = pt z ∧ M ≤ ‖z‖) : sdist x y ≤ 2 * Real.pi / M := by
  obtain ⟨w, rfl, hw⟩ := hy
  rcases hx with rfl | ⟨z, rfl, hz⟩
  · rw [Lib.CurveBorel.sdist_comm]
    refine (Lib.N73_1Fin.sdist_pt_pole_le (norm_pos_iff.1 (hM.trans_le hw))).trans ?_
    have := Real.pi_pos
    calc Real.pi / ‖w‖ ≤ Real.pi / M := div_le_div_of_nonneg_left this.le hM hw
      _ ≤ 2 * Real.pi / M := by gcongr; linarith
  · exact Lib.N73_1Fin.sdist_far hM hz hw

/-- The bound `2 π ε / d` for the error of the cut. -/
theorem cutError_le {a : Stage} {t : ℝ≥0} {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (h : ∀ u, t ≤ u → d ≤ ‖a.η u‖) : cutError a t ε ≤ 2 * Real.pi / (d / ε) := by
  have hM : 0 < d / ε := div_pos hd hε
  have hε2 : 0 < ε ^ 2 := by positivity
  have hB : 0 ≤ 2 * Real.pi / (d / ε) := by have := Real.pi_pos; positivity
  have ht0 : (0 : ℝ) ≤ t / ε ^ 2 := by positivity
  have hfar : ∀ u : ℝ≥0, t ≤ u → d / ε ≤ ‖a.η u / (ε : ℂ)‖ := fun u hu => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact div_le_div_of_nonneg_right (h u hu) hε.le
  refine ciSup_le fun u => ?_
  rcases le_total u (ENNReal.ofReal (t / ε ^ 2)) with hu | hu
  · rw [min_eq_left hu, Lib.CurveBorel.sdist_self]; exact hB
  rw [min_eq_right hu]
  refine sdist_far' hM ?_ ?_
  · by_cases htop : u = ⊤
    · exact Or.inl (ite_eq_left htop)
    · refine Or.inr ⟨_, ite_eq_right htop, hfar _ ?_⟩
      have h1 : t / ε ^ 2 ≤ u.toReal := (ENNReal.ofReal_le_iff_le_toReal htop).1 hu
      rw [div_le_iff₀ hε2] at h1
      exact NNReal.le_toNNReal_of_coe_le (by linarith)
  · refine ⟨_, ite_eq_right ENNReal.ofReal_ne_top, hfar _ ?_⟩
    rw [ENNReal.toReal_ofReal ht0, mul_div_cancel₀ _ hε2.ne', Real.toNNReal_coe]

theorem cutError_nonneg (a : Stage) (t : ℝ≥0) (ε : ℝ) : 0 ≤ cutError a t ε :=
  Real.iSup_nonneg fun _ => Lib.sdist_nonneg _ _

theorem cutError_tendsto_aux {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ a ∂stageLaw k (.adjacent l r), ∀ t : ℝ≥0, 0 < t →
      Tendsto (cutError a t) (𝓝[>] 0) (𝓝 0) := by
  have hw := Lib.N7_1.legal_adj hl hr
  filter_upwards [Lib.N7_2Fin.ae_facts hk (Lib.N5_2.ready_of_legal hw)] with a ha t ht
  obtain ⟨-, hg, hs, -, -, hlife⟩ := ha
  have hlt := hlife hw
  have hc : Continuous a.η := continuousOn_univ.1 <| hg.1.2.1.mono fun u _ => by
    show (u : ℝ≥0∞) ≤ a.life
    rw [hlt]; exact le_top
  have hinj : Function.Injective a.η := fun u v huv =>
    hs.1 (show (u : ℝ≥0∞) < a.life by rw [hlt]; exact ENNReal.coe_lt_top)
      (show (v : ℝ≥0∞) < a.life by rw [hlt]; exact ENNReal.coe_lt_top) huv
  obtain ⟨d, hd, hfar⟩ := exists_away hc hinj hg.1.1 (hg.2.2.2 hlt) ht
  have hlim : Tendsto (fun ε : ℝ => 2 * Real.pi / (d / ε)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => 2 * Real.pi / d * ε) (𝓝 0) (𝓝 (2 * Real.pi / d * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h1
    refine (h1.mono_left nhdsWithin_le_nhds).congr fun ε => ?_
    rw [div_div_eq_mul_div]; ring
  refine squeeze_zero' (Eventually.of_forall fun ε => cutError_nonneg a t ε) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact cutError_le hd hε hfar

end MoT.S11G
