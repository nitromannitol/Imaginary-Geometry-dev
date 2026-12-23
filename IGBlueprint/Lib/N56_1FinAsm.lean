import IGBlueprint.Lib.N56_1FinDefs
import IGBlueprint.Lib.N38_6Fin
import IGBlueprint.S20
import IGBlueprint.Lib.N38_6FinGap
import IGBlueprint.Lib.N45_1FinDisk
import IGBlueprint.Lib.N45_1FinLift

/-!
# Node 56.1: the assembly

`disk_of`: for one path the statement of the node follows from 38.3, the visit bound two on the circle and `Dk`. `n56_1_of_steps`: the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis le_visits_disk)
open IGBlueprint.Lib.N23_1Fin (AllGen)

theorem circle_ne {z : ℂ} (hz : z ∈ circle) : z ≠ 0 := fun h => by
  have := mem_sphere_zero_iff_norm.1 hz
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem forced_pos {K ρ : ℝ} (hK : 8 ≤ K) (hr : crit K < ρ) (h : ρ < avoid K) : 0 < forcedDim K ρ := by
  unfold crit at hr
  unfold avoid at h
  unfold forcedDim
  have h0 : 0 < K := by linarith
  rw [sub_pos, div_lt_one h0]
  nlinarith

/-- The dimension of an arc of the circle. -/
theorem dim_circle {A : Set ℂ} (hA : A ⊆ circle) (h : hasArc A) : dimH A = 1 := by
  obtain ⟨x, y, hxy, -, hs⟩ := h
  have hc : Differentiable ℝ cis := fun t =>
    ((Complex.ofRealCLM.differentiableAt (x := t)).mul_const Complex.I).cexp
  refine le_antisymm ?_ ?_
  · have h1 : A ⊆ range cis := fun z hz => ⟨z.arg, (N45_1Fin.eq_cis_arg (mem_sphere_zero_iff_norm.1 (hA hz))).symm⟩
    refine (dimH_mono h1).trans ((hc.dimH_range_le).trans ?_)
    simp
  · let g : ℂ → ℝ := fun z => (z * cis (-x)).im
    have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun a b => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      show |(a * cis (-x)).im - (b * cis (-x)).im| ≤ _
      rw [← Complex.sub_im, ← sub_mul]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_cis, mul_one]
    have hgc : ∀ t, g (cis t) = Real.sin (t - x) := fun t => by
      show (cis t * cis (-x)).im = _
      rw [← N38_6Fin.cis_mul, ← sub_eq_add_neg, N45_1Fin.cis_im]
    set δ := min (y - x) (π / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
    have h2 : Icc 0 (Real.sin δ) ⊆ g '' A := by
      have h3 := intermediate_value_Icc (f := fun t => Real.sin (t - x)) (a := x) (b := x + δ) (by linarith) (by fun_prop)
      simp only [sub_self, Real.sin_zero, add_sub_cancel_left] at h3
      intro u hu
      obtain ⟨t, ht, rfl⟩ := h3 hu
      exact ⟨cis t, hs ⟨t, ⟨ht.1, ht.2.trans (by linarith [min_le_left (y - x) (π / 2)])⟩, rfl⟩, hgc t⟩
    have h4 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [min_le_right (y - x) (π / 2), Real.pi_pos])
    have h5 : dimH (Icc 0 (Real.sin δ)) = 1 := (Real.dimH_of_nonempty_interior (by rw [interior_Icc (a := (0 : ℝ))]; exact nonempty_Ioo.2 h4)).trans (by simp)
    rw [← h5]
    exact (dimH_mono h2).trans (hg.dimH_image_le A)

theorem disk_of {K ρ : ℝ} (hK : 8 ≤ K) (hr : crit K < ρ) {r : Radial} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0))
    (hF : First K ρ r) (hM : ∀ z ∈ unitCircle, z ≠ cpt (r.W 0) → r.path.visits z ≤ 2) (hD : Dk r) :
    dimH (r.typeLevel false 1) = 1 ∧ (r.typeLevel false 2).Nonempty ∧ (r.typeLevel false 2).Countable ∧ r.circlePeak 2 ∧
    r.firstCircle true = r.typeLevel true 1 ∧ certainFirst K ρ r := by
  obtain ⟨f1, f2, f3, z₀, hz₀, f4⟩ := hF
  have hb : ∀ {z : ℂ}, z ∈ circle → z ≠ cis (r.W 0) → r.path.visits (pt z) ≤ 2 := fun {z} hz h0 =>
    hM _ ⟨z, hz, rfl⟩ fun h => h0 (OnePoint.coe_injective h)
  have hvis : ∀ {z : ℂ}, z ∈ circle → ∀ k : ℕ, (k : ℕ∞) ≤ r.path.visits (pt z) ↔ Vis r.W k z := fun hz k =>
    le_visits_disk hA hl (circle_ne hz) k
  have hone : ∀ {b : Bool} {z : ℂ}, z ∈ r.firstCircle b → 1 ≤ r.path.visits (pt z) := fun {b z} hz => by
    obtain ⟨h1, -, t, h2, -⟩ := hz
    have := (hvis h1 1).2 ⟨fun _ => t, fun i j hij => absurd hij (by omega), fun _ => h2⟩
    exact_mod_cast this
  have htwo : ∀ {z : ℂ}, z ∈ circle → (r.path.visits (pt z) = 2 → Vis r.W 2 z) := fun hz h =>
    (hvis hz 2).1 (by rw [h]; rfl)
  have hcases : ∀ {b : Bool} {z : ℂ}, z ∈ r.firstCircle b → r.path.visits (pt z) = 1 ∨ r.path.visits (pt z) = 2 := fun {b z} hz => by
    have h1 := hone hz
    have h2 := hb hz.1 hz.2.1
    rcases h1.eq_or_lt with h | h
    · exact .inl h.symm
    · refine .inr (le_antisymm h2 ?_)
      have := Order.add_one_le_of_lt h
      rwa [one_add_one_eq_two] at this
  have hcnt : (r.typeLevel false 2).Countable := by
    refine hD.cnt.mono fun z hz => ?_
    exact ⟨hz.1.1, hz.1.2.1, htwo hz.1.1 (by exact_mod_cast hz.2)⟩
  have hpk : r.circlePeak 2 := ⟨fun z hz => hb hz.1 hz.2, .inr ⟨z₀, ⟨hz₀.1, hz₀.2.1⟩, le_antisymm (hb hz₀.1 hz₀.2.1) f4⟩⟩
  have hz₂ : r.path.visits (pt z₀) = 2 := le_antisymm (hb hz₀.1 hz₀.2.1) f4
  refine ⟨?_, ⟨z₀, hz₀, hz₂⟩, hcnt, hpk, ?_, f1, fun h => ⟨?_, f2 h⟩⟩
  · have h1 := dim_circle (fun z hz => hz.1) f3
    have h2 : r.firstCircle false ⊆ r.typeLevel false 1 ∪ r.typeLevel false 2 := fun z hz =>
      (hcases hz).imp (fun h => show z ∈ r.typeLevel false 1 from ⟨hz, by exact_mod_cast h⟩) fun h => show z ∈ r.typeLevel false 2 from ⟨hz, by exact_mod_cast h⟩
    refine le_antisymm (h1 ▸ dimH_mono fun z hz => hz.1) ?_
    have h3 := dimH_mono h2
    rwa [h1, dimH_union, hcnt.dimH_zero, max_eq_left zero_le] at h3
  · refine Subset.antisymm (fun z hz => ⟨hz, ?_⟩) fun z hz => hz.1
    rcases hcases hz with h | h
    · exact_mod_cast h
    · exfalso
      have hv := htwo hz.1 h
      obtain ⟨h1, h2, t, h3, -, h4⟩ := hz
      have hc : Col r t := by
        rcases h4.1 rfl with h5 | h5
        · exact congrArg cis (sub_eq_zero.1 h5)
        · have : r.V 0 t = r.W t + fullTurn * ((1 : ℤ) : ℝ) := by
            have h5 : r.V 0 t - r.W t = fullTurn := h5
            push_cast; linarith
          unfold Col
          rw [this]; exact N45_1Fin.cis_turn _ 1
      subst h3
      exact hD.col t hc h1 h2 hv
  · refine nonempty_iff_ne_empty.2 fun he => ?_
    have h1 := f2 h
    rw [he, dimH_empty] at h1
    exact (ENNReal.ofReal_pos.2 (forced_pos hK hr h)).ne h1

/-- **The assembly.** -/
theorem n56_1_of_steps (s1 : BandStep) (s2 : ColStep) (s3 : PlaneStep) (s4 : InStep) (s5 : GapStep) (s6 : StartStep) (s7 : BackStep)
    (s8 : MirStep) (h : Inw) : Shared56_1 := by
  intro K ρ μ hK hr w v hv
  have hK0 : 0 < K := by linarith
  have hρ : -2 < ρ := by unfold crit at hr; linarith
  have hx : v ∈ Icc (0 : ℝ) (2 * π) := by
    rcases hv with rfl | rfl
    · exact ⟨by unfold fullTurn; positivity, le_rfl⟩
    · exact ⟨le_rfl, by positivity⟩
  have hP := s3 s1 s2 h K ρ (-μ) hK hr
  have hI : ∀ᵐ a ∂wpLaw K ρ (-μ), Dk (a.inward 0) := by
    filter_upwards [hP, N38_6Fin.wp_reg (-μ) hK0 hρ] with a h1 h2 using s4 a h2.1 h2.2.1 h2.2.2 h1
  have hG := s6 K ρ (- -μ) hK0 hρ (s5 K ρ (-μ) hK0 hρ hI) w v hx
  have hM := (N38_6Fin.n38_6 K ρ (-μ) 3 (by linarith) hr (hP.mono fun a h => h.max)).1 w v hx
  rw [neg_neg] at hG hM
  filter_upwards [s8 K ρ μ w v hK hr hv, hG, hM, N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hρ hx,
    (n20_1 K ρ μ hK0 hρ).1 w v hx] with r a1 a2 a3 a4 a5
  exact disk_of hK hr a4 a5.1 a1 (fun z hz h0 => a3.2 z hz h0) (s7 r a4 a2)

end IGBlueprint.Lib.N56_1Fin
