import IGBlueprint.Lib.N72_7FinCcpDefs
import IGBlueprint.Lib.N72_7FinAbtVal
import IGBlueprint.Lib.N72_7FinAbtWay
import IGBlueprint.Lib.N58_1FinSkp
import IGBlueprint.Lib.N72_3FinRooLiv
import IGBlueprint.Lib.N72_2FinSpa
import IGBlueprint.Lib.N72_6FinGenVal

/-!
# Node 72.7, `CcpField`: the two heights at the corner

`St`: what is used of almost every path up to the collision. `arc_order`: a point of the arc between the marks comes from a point of the circle, and the order of the marks
is kept. `harm_split`: the harmonic function of the marks at a point between the marks. `hgt_low`, `hgt_high`: the mean at the time `v` below and above the last mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ccf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T i0 i1 all_offset Sol Sound rad hK0)
open IGBlueprint.Lib.N49_3Fin (Flow)
open IGBlueprint.Lib.N23_1 (radialCoverInv)

variable {p : ConeProfile} {r : Radial} {v : ℝ≥0}

/-- What is used of the path. -/
structure St (p : ConeProfile) (r : Radial) : Prop where
  sol : Sol p r
  snd : Sound p r
  span : ∀ t < T p r, r.untouched (markedWord p) t
  mark : ∀ (i : (markedWord p).Idx) (t : ℝ≥0), noCollisionTime (r.gap (markedWord p) i) t ∧ r.V i.val t = (markedWord p).v i + cotInt (r.gap (markedWord p) i) t

theorem ae_st (hp : Fit p) : ∀ᵐ r ∂rad p, St p r := by
  have h0 := N72_3Fin.ae_all N72_3Fin.used72 hp
  filter_upwards [h0, N72_3Fin.ae_marks hp (h0.mono fun r h => h.2.life),
    N72_3Fin.to_path hp (A := fun r => ∀ t, r.beforeFusion (markedWord p) t → r.untouched (markedWord p) t) (N72_2Fin.spanStep p hp.1 (N72_3Fin.low hp))] with r a b c
  refine ⟨a.1, a.2, fun s hs => c s (N72_2Fin.before_of_lt ?_), b⟩
  show (s : ℝ≥0∞) < N72_3Fin.fusionTime p r
  rw [← ENNReal.coe_toNNReal a.2.fuse.ne]
  exact ENNReal.coe_lt_coe.2 hs

namespace St

variable (h : St p r)
include h

omit h in
theorem gap_eq (i : (markedWord p).Idx) : r.gap (markedWord p) i = fun t => r.V i.val t - r.W t := funext fun t => by
  unfold Radial.gap; rw [all_offset, add_zero]

theorem init (i : (markedWord p).Idx) : r.V i.val 0 = (markedWord p).gap i := by
  have := h.sol.gap_init i
  rw [gap_eq] at this; simp only [h.sol.init.1, sub_zero] at this; exact this

theorem flow (i : (markedWord p).Idx) (v : ℝ≥0) : Flow (fun s => r.W s.toNNReal) (fun s => r.V i.val s.toNNReal) v :=
  N49_3Fin.flow_of_mark h.sol.contW (h.sol.contV _) (fun t => by have := (h.mark i t).1; rwa [gap_eq] at this)
    (fun t => by have := (h.mark i t).2; rw [gap_eq] at this; rw [this, h.sol.init.2]) v

/-- The marks lie between the tip and its next copy. -/
theorem range (i : (markedWord p).Idx) (v : ℝ≥0) : r.W v ≤ r.V i.val v ∧ r.V i.val v ≤ r.W v + 2 * π := by
  obtain ⟨B, hrun⟩ := h.sol.run
  have := hrun.mem i v
  rw [gap_eq] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Before the collision the first and the last mark are apart. -/
theorem apart (hv : v < T p r) : r.V (i0 p).val v < r.V (i1 p).val v := nonempty_Ioo.1 (h.span v hv).1

/-- **The order of the marks is kept.** -/
theorem arc_order (hv : v < T p r) {ξ : ℝ} (hξ : ξ ∈ Ioo (r.V (i0 p).val v) (r.V (i1 p).val v)) :
    ∃ b ∈ Ioo 0 (2 * π), radialCoverInv r.W v ξ = ((b : ℝ) : ℂ) ∧
      ∀ i : (markedWord p).Idx, (r.V i.val v < ξ → (markedWord p).gap i < b) ∧ (ξ < r.V i.val v → b < (markedWord p).gap i) := by
  have hA := h.snd.gen
  have hu := h.span v hv
  obtain ⟨h1, h2⟩ := (hu.2.2.2 ξ hξ).1
  have hex := N64_1Fin.exp_inv hA v ξ
  have hre : radialCoverInv r.W v ξ = (((radialCoverInv r.W v ξ).re : ℝ) : ℂ) := by
    refine Complex.ext (by simp) ?_
    have h3 : ‖Complex.exp (Complex.I * radialCoverInv r.W v ξ)‖ = 1 := by rw [hex]; exact mem_sphere_zero_iff_norm.1 h1
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at h3
    simpa using h3
  set b := (radialCoverInv r.W v ξ).re with hb
  have hcb : cis b = r.inv v (cis ξ) := by rw [N23_1Fin.cis_eq_exp, ← hre, hex]; rfl
  obtain ⟨θ, t1, t2, t3, t4⟩ := N72_3Fin.Roo.acc_flow hA (fun u hu' e => h2 (by rw [← hcb, ← e]; exact ⟨u, ⟨zero_le, hu'⟩, rfl⟩)) hre
  have hWc : Continuous fun u : ℝ => r.W u.toNNReal := hA.cont.comp continuous_real_toNNReal
  have hθc : ContinuousOn θ (Icc 0 (v : ℝ)) := fun x hx => (t3 x hx).continuousWithinAt
  obtain ⟨k, hk⟩ := N72_3Fin.Roo.sheet (g := fun x => θ x - r.W x.toNNReal) (hθc.sub hWc.continuousOn) t4
  have hpi := Real.pi_pos
  have k0 : k = 0 := by
    have a1 := hk v ⟨v.coe_nonneg, le_rfl⟩
    rw [Real.toNNReal_coe, t2] at a1
    have a2 := (h.range (i0 p) v).1
    have a3 := (h.range (i1 p) v).2
    have b1 : (k : ℝ) < 1 := by by_contra! hc; nlinarith [a1.1, hξ.2]
    have b2 : (-1 : ℝ) < k := by by_contra! hc; nlinarith [a1.2, hξ.1]
    have b1' : k < 1 := by exact_mod_cast b1
    have b2' : -1 < k := by exact_mod_cast b2
    omega
  subst k0
  have hF : Flow (fun x => r.W x.toNNReal) θ v := N49_3Fin.flow_of_deriv v.coe_nonneg hWc.continuousOn t3 fun x hx => by
    have := hk x hx; simpa using this
  have key : ∀ i : (markedWord p).Idx, (r.V i.val v < ξ → (markedWord p).gap i < b) ∧ (ξ < r.V i.val v → b < (markedWord p).gap i) := fun i => by
    constructor <;> intro hi
    · have s1 := N58_1Fin.start_lt v.coe_nonneg (h.flow i v) hF (by rw [Real.toNNReal_coe, t2]; exact hi)
      rwa [t1, Real.toNNReal_zero, h.init] at s1
    · have s1 := N58_1Fin.start_lt v.coe_nonneg hF (h.flow i v) (by rw [Real.toNNReal_coe, t2]; exact hi)
      rwa [t1, Real.toNNReal_zero, h.init] at s1
  refine ⟨b, ⟨?_, ?_⟩, hre, key⟩
  · have := (key (i0 p)).1 hξ.1; rwa [N72_3Fin.gap_i0] at this
  · have := (key (i1 p)).2 hξ.2; rwa [N72_3Fin.gap_i1] at this

end St

/-- **The harmonic function between the marks.** -/
theorem harm_split (a : CircleWord) (q C : ℝ) {θ : ℝ} (h0 : θ - a.w ∈ Ioo 0 (2 * π)) (h : ∀ i, θ - a.v i ∈ Ioo (-(2 * π)) (2 * π) ∧ a.v i ≠ θ) :
    a.harmonic q C (cis θ) = C - (2 + a.total) / (2 * Real.sqrt q) * (θ - π) - π / Real.sqrt q * ∑ i, if a.v i ≤ θ then 0 else a.ρ i := by
  have h1 := congrFun (N21_1.harmonic_cis a q C) θ
  have hA0 : N21_1.A (θ - a.w) = (θ - a.w) / 2 - π / 2 := by
    rw [N21_1.A_eq_of (θ := θ - a.w) (k := 0) (by simpa using h0)]; push_cast; ring
  have hA : ∀ i, N21_1.A (θ - a.v i) = (θ - a.v i) / 2 - π / 2 + if a.v i ≤ θ then 0 else π := fun i => by
    obtain ⟨h2, h3⟩ := h i
    by_cases hi : a.v i ≤ θ
    · have h4 := lt_of_le_of_ne hi h3
      rw [ite_eq_left hi, N21_1.A_eq_of (k := 0) (by push_cast; constructor <;> linarith [h2.2])]; push_cast; ring
    · have h4 := not_le.1 hi
      rw [ite_eq_right hi, N21_1.A_eq_of (k := -1) (by push_cast; constructor <;> linarith [h2.1])]; push_cast; ring
  have h2 : ∑ i, a.ρ i / Real.sqrt q * N21_1.A (θ - a.v i) = (θ - π) / (2 * Real.sqrt q) * a.total - (∑ i, a.ρ i * a.v i) / (2 * Real.sqrt q) +
      π / Real.sqrt q * ∑ i, if a.v i ≤ θ then 0 else a.ρ i := by
    unfold CircleWord.total
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA i]; split_ifs <;> ring
  simp only [Function.comp] at h1
  rw [h1, hA0, h2]; ring

/-! ### The two heights -/

/-- The mean at the time `v`, at the angle `θ`. -/
def val (p : ConeProfile) (r : Radial) (v : ℝ≥0) (θ : ℝ) : ℝ :=
  period (dual p.K) / 2 + 2 * π * chi (dual p.K) - p.circular.strength p.K * θ - chi (dual p.K) * (π / 2 + θ) -
    (r.atCut (markedWord p) v).harmonic p.K p.C (cis θ)

theorem val_split (hp : Fit p) (h : St p r) {θ : ℝ} (h0 : θ - r.W v ∈ Ioo 0 (2 * π)) (hi : ∀ i : (markedWord p).Idx, r.V i.val v ≠ θ) :
    val p r v θ = beta p + lam p.K * ∑ i : (markedWord p).Idx, if r.V i.val v ≤ θ then 0 else (markedWord p).ρ i := by
  set w := r.atCut (markedWord p) v with hw
  have ht0 : w.total = p.c := by
    rw [← N72_3Fin.total_marked p]
    exact (Fintype.sum_equiv (N21_1Pair.cutLabel r (markedWord p) v) _ _ fun i => (N21_1Pair.cutLabel_ρ r (markedWord p) v i).symm).symm
  have h1 := harm_split w p.K p.C h0 (fun i => by
    obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel r (markedWord p) v).surjective i
    have h3 : w.v (N21_1Pair.cutLabel r (markedWord p) v j) = r.V j.val v := N21_1Pair.cutLabel_v _ _ _ _
    rw [h3]
    have := h.range j v
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, hi j⟩)
  have h2 : (∑ i, if w.v i ≤ θ then 0 else w.ρ i) = ∑ i : (markedWord p).Idx, if r.V i.val v ≤ θ then 0 else (markedWord p).ρ i :=
    (Fintype.sum_equiv (N21_1Pair.cutLabel r (markedWord p) v) _ _ fun i => by
      rw [N21_1Pair.cutLabel_v, N21_1Pair.cutLabel_ρ]).symm
  have h3 := Abt.val_eq hp (t := θ) (m := p.C - (2 + p.c) / (2 * Real.sqrt p.K) * (θ - π)) rfl rfl
  unfold val
  rw [← hw, h1, h2, ht0, ← h3, show lam p.K = π / Real.sqrt p.K from rfl]
  ring

/-- **Above all marks.** -/
theorem hgt_high (hp : Fit p) (hc : p.c = crit p.K) (h : St p r) {θ : ℝ} (h0 : θ - r.W v ∈ Ioo 0 (2 * π)) (hi : ∀ i : (markedWord p).Idx, r.V i.val v < θ) :
    val p r v θ = wallHeight (dual p.K) := by
  rw [val_split hp h h0 fun i => (hi i).ne, Finset.sum_eq_zero fun i _ => ite_eq_left (hi i).le, mul_zero, add_zero]
  have h1 := N72_4Fin.lam_dual' (hK0 hp)
  have h2 := N17_1Fin.chi_crit (hK0 hp)
  unfold beta wallHeight
  rw [hc]
  have h3 : π * chi (dual p.K) = (crit p.K + 2) * lam p.K := h2
  linarith

/-- **Between the marks.** -/
theorem hgt_low (hp : Fit p) (h : St p r) (hv : v < T p r) {θ θ₁ : ℝ} (hθ : θ ∈ Ioo (r.V (i0 p).val v) (r.V (i1 p).val v)) (hθ₁ : θ₁ ∈ Ioo (r.V (i0 p).val v) (r.V (i1 p).val v))
    (hi : ∀ i : (markedWord p).Idx, (r.V i.val v < θ ∧ r.V i.val v < θ₁) ∨ (θ < r.V i.val v ∧ θ₁ < r.V i.val v)) {q : ℝ}
    (hq : N72_3Fin.Lap.dn (radialCoverInv r.W v θ₁) = realPt q) : val p r v θ = p.coverHeight q := by
  obtain ⟨b, hb, e, ho⟩ := h.arc_order hv hθ₁
  have hm : ¬N72_2Fin.circleMark p b := fun hm => by
    obtain ⟨i, hi'⟩ := (N72_2Fin.Fo.gap_iff hb).2 hm
    rcases hi i with h1 | h1
    · exact ((ho i).1 h1.2).ne hi'
    · exact ((ho i).2 h1.2).ne' hi'
  have hq' : q = -1 / b := by
    rw [e, Abt.dn_pt (Complex.ofReal_ne_zero.2 hb.1.ne')] at hq
    have := OnePoint.coe_injective hq
    have h2 : ((-1 / b : ℝ) : ℂ) = q := by rw [← this]; push_cast; ring
    exact_mod_cast h2.symm
  have hq0 : q < 0 := by rw [hq']; exact div_neg_of_neg_of_pos (by norm_num) hb.1
  have hsum : (∑ i : (markedWord p).Idx, if r.V i.val v ≤ θ then 0 else (markedWord p).ρ i) = p.c - p.clockwiseSum b := by
    have hs : (∑ i : (markedWord p).Idx, if b ≤ (markedWord p).gap i then (markedWord p).ρ i else 0) = p.c - p.clockwiseSum b := N72_2Fin.Fo.sum_ge hp.1 hb hm
    rw [← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hi i with h1 | h1
    · rw [ite_eq_left h1.1.le, ite_eq_right (not_le.2 ((ho i).1 h1.2))]
    · rw [ite_eq_right (not_le.2 h1.1), ite_eq_left ((ho i).2 h1.2).le]
  have r0 := h.range (i0 p) v
  have r1 := h.range (i1 p) v
  rw [val_split hp h ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ fun i => by rcases hi i with h1 | h1 <;> [exact h1.1.ne; exact h1.1.ne'], hsum,
    N72_5Fin.cover_val (p := p) (j := 0) hq' hb (by push_cast; ring) hb.1.ne', Complex.arg_ofReal_of_neg hq0]
  unfold beta
  push_cast; ring

end IGBlueprint.Lib.N72_7Fin.Ccf
