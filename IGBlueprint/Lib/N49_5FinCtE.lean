import IGBlueprint.Lib.N49_5FinCtD
import IGBlueprint.Lib.N57_2FinPrj
import IGBlueprint.Lib.N49_5FinPth

/-!
# Node 49.5, `CutStep`: the path behind the full fusion

`Aft`: the path to `v` and the path behind its full fusion, for one field; `aft_ae`: it holds almost surely. `ball_in`: the domains at the fusions of
the targets near `u` contain one ball. `ev_side`: for a side which occurs, the rooted path is almost surely in the measurable events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N51_1Fin
open IGBlueprint.Lib.N33_1Fin (dh diskToHalf_pt injOn_dh one_sub_ne)

variable {K : ℝ} {w : Word} {u v : ℂ} {g : HField}

/-- The path behind the full fusion of the target `v`. -/
def rst' (K : ℝ) (w : Word) (v : ℂ) (g : HField) : Radial := rI K (Fusion.side (fusedAt K w g v)) (Fusion.unsigned (fusedAt K w g v))

/-- **The path and the path behind its full fusion.** -/
structure Aft (K : ℝ) (w : Word) (v : ℂ) (g : HField) : Prop where
  whole : Whole (radialTarget K w v g)
  gen : AllGen (radialTarget K w v g).W
  start : (radialTarget K w v g).W 0 = 2 * v.arg
  whole' : Whole (rst' K w v g)
  gen' : AllGen (rst' K w v g).W
  later : Later (radialTarget K w v g) (rst' K w v g) (Fusion.time (fusedAt K w g v))
  cell : Fusion.cell (fusedAt K w g v) = diskToHalf v '' (pt '' radialDomain (radialTarget K w v g).W (Fusion.time (fusedAt K w g v)))
  mem : pt v ∈ Fusion.cell (fusedAt K w g v)

theorem aft_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hv : v ∈ H) : ∀ᵐ g ∂w.field K, Aft K w v g := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 : ∀ s : Side, ∀ᵐ h ∂s.rootLaw K, AllGen (rI K s h).W := fun s => by
    have h2 := (good_ae h35 hK s I_mem).mono fun g hg => hg.2
    rw [← (N49_2Fin.law_root hK0 0).2] at h2
    exact ae_of_ae_map (N49_2Fin.law_root hK0 0).1 h2
  filter_upwards [whole_ae h35 hK hw hv, avg_ae h35 hK hw hv h1, fused_rest h35 hK hw hv, N51_1Fin.markStep h35 K w hK hw v hv]
    with g ⟨a1, a2, a3⟩ a4 ⟨a5, a6⟩ a7
  refine ⟨a1, a2, a3, a5.whole', a4, ⟨π - Fusion.W (fusedAt K w g v), fun t => ?_⟩, ?_, a7.1.2.2.1⟩
  · have := a6 t
    show (rI K _ _).W t = (Fusion.r (fusedAt K w g v)).W (Fusion.time (fusedAt K w g v) + t) + _
    linarith
  · have h2 := N49_3Fin.cut_trace a1 hv (Fusion.time (fusedAt K w g v))
    refine Eq.trans ?_ (N49_1Fin.sv_cr a1 hv (Fusion.time (fusedAt K w g v))).2.2.symm
    show connectedComponentIn (half \ (Fusion.past (fusedAt K w g v)).trace) (pt v) = _
    have h3 : (Fusion.past (fusedAt K w g v)).trace = N49_1Fin.Cr v (radialTarget K w v g) (Fusion.time (fusedAt K w g v)) :=
      Eq.trans h2 (image_image (diskToHalf v) pt (radialTip (radialTarget K w v g).W '' Icc 0 (Fusion.time (fusedAt K w g v)))).symm
    rw [h3]

theorem dh_near {v z : ℂ} {c : ℝ} (hz : ‖z‖ < c) (hc : c ≤ 1 / 2) : ‖dh v z - v‖ ≤ 4 * c * ‖v‖ := by
  have h1 : 1 / 2 ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at this; linarith
  have h2 : 1 - z ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : dh v z - v = z * (v - star v) / (1 - z) := by unfold dh; field_simp; ring
  rw [e, norm_div, norm_mul, div_le_iff₀ (by linarith)]
  have h3 : ‖v - star v‖ ≤ 2 * ‖v‖ := (norm_sub_le _ _).trans (by rw [norm_star]; linarith)
  have h4 : ‖z‖ * ‖v - star v‖ ≤ c * (2 * ‖v‖) := mul_le_mul hz.le h3 (norm_nonneg _) ((norm_nonneg z).trans hz.le)
  have h5 : 0 ≤ c * ‖v‖ := mul_nonneg ((norm_nonneg z).trans hz.le) (norm_nonneg _)
  nlinarith

/-- **One ball for all near targets.** -/
theorem ball_in {C : Region} (hC : IsOpen C) (hu : pt u ∈ C) : ∃ c > 0, ∀ᶠ v in 𝓝 u, v ∈ H → ∀ (W : Angle) (T : ℝ≥0),
    radialDomain W T ⊆ D → C = diskToHalf v '' (pt '' radialDomain W T) → Metric.ball (0:ℂ) c ⊆ radialDomain W T := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (hC.preimage OnePoint.continuous_coe) u hu
  have hN : 0 < 8 * (‖u‖ + ρ) + 1 := by positivity
  refine ⟨min (1 / 2) (ρ / (8 * (‖u‖ + ρ) + 1)), lt_min (by norm_num) (by positivity), ?_⟩
  filter_upwards [Metric.ball_mem_nhds u (half_pos hρ)] with v hv hvH W T hD e z hz
  set c := min (1 / 2) (ρ / (8 * (‖u‖ + ρ) + 1)) with hc
  have hz' := mem_ball_zero_iff.1 hz
  have h1 := dh_near (v := v) hz' (min_le_left _ _)
  have hv' : ‖v - u‖ < ρ / 2 := by rw [← dist_eq_norm]; exact hv
  have h2 : ‖v‖ ≤ ‖u‖ + ρ := by
    have := norm_le_norm_add_norm_sub' v u
    linarith
  have hc0 : 0 ≤ c := (norm_nonneg z).trans hz'.le
  have h3 : 4 * c * ‖v‖ ≤ ρ / 2 := by
    have h4 : c ≤ ρ / (8 * (‖u‖ + ρ) + 1) := min_le_right _ _
    rw [le_div_iff₀ hN] at h4
    have h5 : c * ‖v‖ ≤ c * (‖u‖ + ρ) := mul_le_mul_of_nonneg_left h2 hc0
    nlinarith
  have h6 : dh v z ∈ Metric.ball u ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖dh v z - u‖ = ‖(dh v z - v) + (v - u)‖ := by ring_nf
      _ ≤ ‖dh v z - v‖ + ‖v - u‖ := norm_add_le _ _
      _ < ρ := by linarith
  have h7 : pt (dh v z) ∈ C := hb h6
  rw [e] at h7
  obtain ⟨_, ⟨y, hy, rfl⟩, h8⟩ := h7
  have hyD := hD hy
  have hzD : z ∈ D := mem_ball_zero_iff.2 (hz'.trans_le ((min_le_left _ _).trans (by norm_num)))
  rw [diskToHalf_pt fun e => one_sub_ne hyD (by rw [e, sub_self])] at h8
  rw [← injOn_dh hvH hyD hzD (OnePoint.coe_injective h8)]
  exact hy

/-- **The rooted path of a side which occurs.** -/
theorem ev_side (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hv : v ∈ H) (hE : earlyBanks K w v) {s : Side}
    (hs : w.field K {g | Fusion.side (fusedAt K w g v) = s} ≠ 0) {η : ℝ} (hη : 0 < η) :
    s.rootLaw K {h | ∀ m : ℕ, rI K s h ∉ Evw (1 / ((m : ℝ) + 1)) η} = 0 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hm : MeasurableSet {h | ∀ m : ℕ, rI K s h ∉ Evw (1 / ((m : ℝ) + 1)) η} := by
    have e : {h | ∀ m : ℕ, rI K s h ∉ Evw (1 / ((m : ℝ) + 1)) η} = ⋂ m : ℕ, (rI K s ⁻¹' Evw (1 / ((m : ℝ) + 1)) η)ᶜ := by
      ext h; simp only [mem_iInter]; rfl
    rw [e]
    exact MeasurableSet.iInter fun m => ((meas_rI hK0 s) (meas_Evw _ _)).compl
  have h1 := law_side h35 hK hw hv s hm
  have h2 : w.field K {g | Fusion.side (fusedAt K w g v) = s ∧
      Fusion.unsigned (fusedAt K w g v) ∈ {h | ∀ m : ℕ, rI K s h ∉ Evw (1 / ((m : ℝ) + 1)) η}} = 0 := by
    have h3 : ∀ᵐ g ∂w.field K, ¬(Fusion.side (fusedAt K w g v) = s ∧
        Fusion.unsigned (fusedAt K w g v) ∈ {h | ∀ m : ℕ, rI K s h ∉ Evw (1 / ((m : ℝ) + 1)) η}) := by
      filter_upwards [aft_ae h35 hK hw hv, lab_ae hE] with g a b
      rintro ⟨e, h4⟩
      obtain ⟨m, h5⟩ := ((cof_lab b a.whole a.gen a.start).later a.gen a.gen' a.later).ev a.whole' a.gen' hη
      refine h4 m ?_
      unfold rst' at h5
      rwa [e] at h5
    rw [ae_iff] at h3
    simpa only [not_not] using h3
  rw [h2] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left hs

end IGBlueprint.Lib.N49_5Fin
