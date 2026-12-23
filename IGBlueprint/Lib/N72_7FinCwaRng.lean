import IGBlueprint.Lib.N72_5FinTpl
import IGBlueprint.Lib.N72_3FinRooLiv
import IGBlueprint.Lib.N72_7FinAbtShe
import IGBlueprint.Lib.N72_7FinCwaRep

/-!
# Node 72.7, `TipSide`: the image of the last mark (not random)

`arc_range`: an angle strictly between the first and the last mark goes, in the cover, to a point of the circle strictly between the opening and its copy one turn up. So the
image of the last mark is in `[0, 2π]` (`last_range`). `tipIn_of`: if the path lands at the last mark at late times, the lifted tip is in `(0, 2π)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good all_offset)
open IGBlueprint.Lib.N49_3Fin (Marks2 Flow)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.RadSew (shiftW)

variable {p : ConeProfile} {r : Radial}

/-- The index of the last mark. -/
abbrev lst (p : ConeProfile) : ℕ := (markedWord p).data.length - 1

theorem good_marks (h : Good p r) : Marks2 r.W (r.V 0) (r.V (lst p)) :=
  (N61_2Fin.ends (by unfold markedWord; simp) all_offset h.mono h.run).1

theorem good_apart (h : Good p r) {v : ℝ≥0} (hv : v < T p r) : r.V 0 v < r.V (lst p) v := by
  obtain ⟨hM, hb⟩ := N61_2Fin.ends (by unfold markedWord; simp) all_offset h.mono h.run
  exact N61_2Fin.apart h.run all_offset hM hb (by rw [h.first]; exact hv)

/-- **The arc between the marks stays between the opening and its copy.** -/
theorem arc_range (h : Good p r) {v : ℝ≥0} (hu : r.untouched (markedWord p) v) {ξ : ℝ} (hξ : ξ ∈ Ioo (r.V 0 v) (r.V (lst p) v)) :
    ∃ b ∈ Ioo 0 (2 * π), radialCoverInv r.W v ξ = ((b : ℝ) : ℂ) := by
  have hA := h.sound.gen
  have hM := good_marks h
  obtain ⟨h1, h2⟩ := (hu.2.2.2 ξ hξ).1
  have hex := N64_1Fin.exp_inv hA v ξ
  have hre : radialCoverInv r.W v ξ = (((radialCoverInv r.W v ξ).re : ℝ) : ℂ) := by
    refine Complex.ext (by simp) ?_
    have h3 : ‖Complex.exp (Complex.I * radialCoverInv r.W v ξ)‖ = 1 := by rw [hex]; exact mem_sphere_zero_iff_norm.1 h1
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at h3
    simpa using h3
  set b := (radialCoverInv r.W v ξ).re with hb
  refine ⟨b, ?_, hre⟩
  have hcb : cis b = r.inv v (cis ξ) := by rw [N23_1Fin.cis_eq_exp, ← hre, hex]; rfl
  obtain ⟨θ, t1, t2, t3, t4⟩ := N72_3Fin.Roo.acc_flow hA (fun u hu' e => h2 (by rw [← hcb, ← e]; exact ⟨u, ⟨zero_le, hu'⟩, rfl⟩)) hre
  have hWc : Continuous fun u : ℝ => r.W u.toNNReal := hA.cont.comp continuous_real_toNNReal
  have hθc : ContinuousOn θ (Icc 0 (v : ℝ)) := fun x hx => (t3 x hx).continuousWithinAt
  obtain ⟨k, hk⟩ := N72_3Fin.Roo.sheet (g := fun x => θ x - r.W x.toNNReal) (hθc.sub hWc.continuousOn) t4
  have hpi := Real.pi_pos
  have k0 : k = 0 := by
    have a1 := hk v ⟨v.coe_nonneg, le_rfl⟩
    rw [Real.toNNReal_coe, t2] at a1
    have a2 := hM.low v
    have a3 := hM.high v
    have b1 : (k : ℝ) < 1 := by by_contra! hc; nlinarith [a1.1, hξ.2]
    have b2 : (-1 : ℝ) < k := by by_contra! hc; nlinarith [a1.2, hξ.1]
    have b1' : k < 1 := by exact_mod_cast b1
    have b2' : -1 < k := by exact_mod_cast b2
    omega
  subst k0
  have hF : Flow (fun x => r.W x.toNNReal) θ v := N49_3Fin.flow_of_deriv v.coe_nonneg hWc.continuousOn t3 fun x hx => by
    have := hk x hx; simpa using this
  have s1 := N58_1Fin.start_lt v.coe_nonneg (hM.flowP hA.cont v) hF (by rw [Real.toNNReal_coe, t2]; exact hξ.1)
  have s2 := N58_1Fin.start_lt v.coe_nonneg hF (hM.flowQ hA.cont v) (by rw [Real.toNNReal_coe, t2]; exact hξ.2)
  rw [t1, Real.toNNReal_zero, hM.startP, h.sound.seed] at s1
  rw [t1, Real.toNNReal_zero, hM.startQ, h.sound.seed, zero_add] at s2
  exact ⟨s1, s2⟩

/-- **The image of the last mark.** -/
theorem last_range (h : Good p r) {v : ℝ≥0} (hv : v < T p r) (hu : r.untouched (markedWord p) v) :
    ∃ b ∈ Icc 0 (2 * π), radialCoverInv r.W v (r.V (lst p) v) = ((b : ℝ) : ℂ) := by
  have hA := h.sound.gen
  have hc : Continuous fun ξ : ℝ => radialCoverInv r.W v ξ :=
    (radialCoverInv_spec hA.cont (hA.gen0 v)).1.comp_continuous Complex.continuous_ofReal fun y => by simp
  have hK : IsClosed ((fun b : ℝ => (b : ℂ)) '' Icc 0 (2 * π)) := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have h1 : closure (Ioo (r.V 0 v) (r.V (lst p) v)) ⊆ (fun ξ : ℝ => radialCoverInv r.W v ξ) ⁻¹' ((fun b : ℝ => (b : ℂ)) '' Icc 0 (2 * π)) :=
    closure_minimal (fun ξ hξ => by
      obtain ⟨b, hb, e⟩ := arc_range h hu hξ
      exact ⟨b, Ioo_subset_Icc_self hb, e.symm⟩) (hK.preimage hc)
  have h2 := good_apart h hv
  rw [closure_Ioo h2.ne] at h1
  obtain ⟨b, hb, e⟩ := h1 ⟨h2.le, le_rfl⟩
  exact ⟨b, hb, e.symm⟩

/-- The lifted tip at the collision, from the time `v`. -/
theorem cover_from (h : Good p r) {v : ℝ≥0} (hv : v < T p r) : radialCoverTip r.W (T p r) = radialCoverInv r.W v (radialCoverTip (shiftW r.W v) (T p r - v)) := by
  have hA := h.sound.gen
  have e : v + (T p r - v) = T p r := add_tsub_cancel_of_le hv.le
  have h1 := N23_1.radialCoverInv_add hA.cont (s := v) (t := T p r - v) (hA.gen0 v) ((N28_1Fin.allGen_shift hA v).gen0 _) (hA.gen0 _) (z := (r.W (T p r) : ℂ)) (by simp)
  rw [e] at h1
  unfold N23_1.radialCoverTip
  rw [h1, show shiftW r.W v (T p r - v) = r.W (T p r) by unfold RadSew.shiftW; rw [e]]

/-- **The side of the collision**, if the path lands at the first or at the last mark at late times, and the tip is not the opening. -/
theorem tipIn_of (h : Good p r) (h1 : r.tip (T p r) ≠ 1)
    (h2 : ∀ v₀ < T p r, ∃ v, v₀ < v ∧ v < T p r ∧ r.untouched (markedWord p) v ∧ r.V 0 v ∈ Ioo (r.W v) (r.W v + 2 * π) ∧
      (radialTip (shiftW r.W v) (T p r - v) = cis (r.V 0 v) ∨ radialTip (shiftW r.W v) (T p r - v) = cis (r.V (lst p) v))) : TipIn p r := by
  have hA := h.sound.gen
  have hM := good_marks h
  have hpi := Real.pi_pos
  obtain ⟨v₀, hv₀, hsh⟩ := Abt.sheet_near h
  obtain ⟨v, a1, a2, a3, a4, a5⟩ := h2 v₀ hv₀
  obtain ⟨θ, c1, c2, c3⟩ := hsh v a1 a2
  have c2' : r.V (lst p) v ≤ θ := c2 (N72_3Fin.i1 p)
  have hap := good_apart h a2
  have hAs := N28_1Fin.allGen_shift hA v
  have hcis : radialTip (shiftW r.W v) (T p r - v) = cis θ := by
    rw [← N23_1.radialCoverTip_exp hAs.cont (hAs.gen0 _), c1, N23_1Fin.cis_eq_exp]
  -- the landing is at the last mark
  have hθ : θ = r.V (lst p) v := by
    have key : ∀ y : ℝ, cis θ = cis y → 0 ≤ θ - y → θ - y < 2 * π → θ = y := fun y e g1 g2 => by
      rw [N23_1Fin.cis_eq_exp, N23_1Fin.cis_eq_exp, Complex.exp_eq_exp_iff_exists_int] at e
      obtain ⟨n, hn⟩ := e
      have hn' : θ = y + n * (2 * π) := by
        have : (θ : ℂ) = ((y + n * (2 * π) : ℝ) : ℂ) := by
          push_cast; linear_combination (-Complex.I) * hn + (θ - y - 2 * π * n) * Complex.I_sq
        exact_mod_cast this
      have b1 : (n : ℝ) < 1 := by by_contra! hc; nlinarith
      have b2 : (-1 : ℝ) < n := by by_contra! hc; nlinarith
      have b1' : n < 1 := by exact_mod_cast b1
      have b2' : -1 < n := by exact_mod_cast b2
      have : n = 0 := by omega
      rw [hn', this]; simp
    rcases a5 with e | e
    · have := key _ (hcis.symm.trans e) (by linarith) (by linarith [a4.1])
      linarith
    · exact key _ (hcis.symm.trans e) (by linarith) (by linarith [a4.1])
  obtain ⟨b, hb, e⟩ := last_range h a2 a3
  have e1 : radialCoverTip r.W (T p r) = ((b : ℝ) : ℂ) := by rw [cover_from h a2, c1, hθ, e]
  have e2 : r.tip (T p r) = Complex.exp (Complex.I * b) := by rw [← e1]; exact (N23_1.radialCoverTip_exp hA.cont (hA.gen0 _)).symm
  unfold TipIn
  rw [e1, Complex.ofReal_re]
  refine ⟨lt_of_le_of_ne hb.1 fun e3 => h1 ?_, lt_of_le_of_ne hb.2 fun e3 => h1 ?_⟩
  · rw [e2, ← e3]; simp
  · rw [e2, e3, show Complex.I * ((2 * π : ℝ) : ℂ) = 2 * π * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]

end IGBlueprint.Lib.N72_7Fin
