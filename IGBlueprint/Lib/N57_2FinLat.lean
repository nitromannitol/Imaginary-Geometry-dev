import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N57_2FinInD
import IGBlueprint.Lib.N20_1Rotate

/-!
# Node 57.2: the lift after a time is the lift of the later path

`later`: if `r'` is the path `r` after the time `T`, turned by a constant, then the lift of `r` after `T` is the image of the lift of `r'` under the
lifted chart `Ph`. `lift_tail`: the same for the curves.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp radialCoverTip_zero deck_eq_of_cover_exp_eq)
open IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.RadSew (shiftW continuous_shiftW)

/-- **The lifted tip of a turned path.** -/
theorem coverTip_turn {W W' : Angle} (hA : AllGen W) (hA' : AllGen W') {c : ℝ} (h : ∀ t, W' t = c + W t) (t : ℝ≥0) :
    radialCoverTip W' t = radialCoverTip W t + c := by
  have e : W' = fun s => c + W s := funext h
  have hd : ∀ t, ∃ n : ℤ, radialCoverTip W' t = radialCoverTip W t + c + 2 * π * n := fun t => by
    refine deck_eq_of_cover_exp_eq ?_
    rw [radialCoverTip_exp hA'.cont (hA'.gen0 t), mul_add, Complex.exp_add, radialCoverTip_exp hA.cont (hA.gen0 t)]
    have h1 := N20_1.radialTip_rotate hA.cont (hA.gen0 t) c (by rw [← e]; exact hA'.gen0 t)
    rw [e, h1, mul_comm]
    congr 1
    unfold cis; rw [mul_comm]
  -- the integer is constant
  let f : ℝ≥0 → ℝ := fun t => ((radialCoverTip W' t - radialCoverTip W t - c) / (2 * π)).re
  have hf : Continuous f := Complex.continuous_re.comp ((((continuous_coverTip hA').sub (continuous_coverTip hA)).sub continuous_const).div_const _)
  have hp : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hn : ∀ t, ∃ n : ℤ, f t = n ∧ radialCoverTip W' t = radialCoverTip W t + c + 2 * π * n := fun t => by
    obtain ⟨n, hn⟩ := hd t
    refine ⟨n, ?_, hn⟩
    show ((radialCoverTip W' t - radialCoverTip W t - c) / (2 * π)).re = n
    rw [hn, show (radialCoverTip W t + c + 2 * π * n - radialCoverTip W t - c) / (2 * π) = (n : ℂ) by field_simp; ring]
    simp
  choose n hn1 hn2 using hn
  have hnc : Continuous n := by
    have h1 : Continuous fun t => ((n t : ℤ) : ℝ) := by simpa only [← hn1] using hf
    exact Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 h1
  have hc : n t = n 0 := (PreconnectedSpace.constant inferInstance hnc)
  have h0 : n 0 = 0 := by
    have h1 := hn2 0
    rw [radialCoverTip_zero hA'.cont (hA'.gen0 0), radialCoverTip_zero hA.cont (hA.gen0 0), h 0] at h1
    push_cast at h1
    have h2 : (2 * π : ℂ) * (n 0 : ℂ) = 0 := by linear_combination -h1
    exact_mod_cast (mul_eq_zero.1 h2).resolve_left hp
  have h3 := hn2 t
  rw [hc, h0] at h3
  simpa using h3

/-- The path `r'` is the path `r` after the time `T`, turned by a constant. -/
def Later (r r' : Radial) (T : ℝ≥0) : Prop := ∃ c : ℝ, ∀ t, r'.W t = r.W (T + t) + c

variable {r r' : Radial} {T : ℝ≥0} (hA : AllGen r.W) (hA' : AllGen r'.W) (hL : Later r r' T)
include hA hA' hL

/-- **The lift after the time `T`.** -/
theorem later (t : ℝ≥0) : lc r (T + t) = ph r.W T (lc r' t) := by
  obtain ⟨c, hc⟩ := hL
  have hS : AllGen (shiftW r.W T) := ⟨continuous_shiftW hA.cont T, fun s t => by rw [shiftW_shiftW]; exact hA.gen _ _,
    fun s => by rw [shiftW_shiftW]; exact hA.tip _⟩
  have h1 := coverTip_turn hS hA' (c := c) (fun t => by rw [hc t]; show _ = c + r.W (T + t); ring) t
  have h2 := coverTip_step hA (u := T) (v := T + t) (self_le_add_right T t)
  rw [add_tsub_cancel_left] at h2
  unfold lc ph
  rw [h2, h1, hc 0, add_zero]
  congr 2
  push_cast; ring

omit hA' hL in
theorem ph_zero : ph r.W T 0 = lc r T := by unfold ph lc radialCoverTip; rw [zero_add]

theorem later_liftF {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Ph r.W T (liftF r' s) = liftF r (rs T s) := by
  rcases hs.2.lt_or_eq with h | h
  · have h1 := rs_lt T.coe_nonneg h
    unfold liftF
    rw [ite_eq_left h, ite_eq_left h1, rs_frac T.coe_nonneg h, Real.toNNReal_add T.coe_nonneg (div_nonneg hs.1 (sub_pos.2 h).le), Real.toNNReal_coe,
      later hA hA' hL]
    unfold Ph
    rw [ite_eq_right (wp_ne _), wc_wp]
  · rw [h, rs_one, liftF_one, liftF_one]; exact Ph_zero

/-- **The lifted curve after the time `T`.** -/
theorem lift_tail (h : Whole r) (h' : Whole r') : ∃ a ∈ Icc (0:ℝ) 1, (liftC r).part a 1 = (liftC r').map (Ph r.W T) ∧
    (liftC r).run a = wp (lc r T) ∧ (liftC r).run '' Icc 0 a = (fun t => wp (lc r t)) '' Icc 0 T := by
  have hF := liftF_cont h hA
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hT := T.coe_nonneg
  have h2 := N47_2Fin.part_of (d := liftC r) (G := fun s => liftF r (rs T s)) (σ := fun s => φ (rs T s)) (a := 0) (b := 1) zero_le_one
    (hφ.cont.comp (rs_cont hT) fun s hs => rs_mem hT hs) (fun x hx y hy hxy => hφ.mono (rs_mem hT hx) (rs_mem hT hy) (rs_mono hT hx hy hxy))
    fun s hs => hφ.run _ (rs_mem hT hs)
  have e1 : rs T 0 = T / (1 + T) := by unfold rs; simp
  have hg : ∀ x : ℝ, 0 ≤ x → x / (1 + x) ∈ Icc (0:ℝ) 1 ∧ liftF r (x / (1 + x)) = wp (lc r x.toNNReal) := fun x hx => by
    have h0 : (0:ℝ) < 1 + x := by linarith
    have h1 : x / (1 + x) < 1 := (div_lt_one h0).2 (by linarith)
    refine ⟨⟨div_nonneg hx h0.le, h1.le⟩, ?_⟩
    unfold liftF
    rw [ite_eq_left h1, show x / (1 + x) / (1 - x / (1 + x)) = x by field_simp; ring]
  have hgT := hg T hT
  rw [Real.toNNReal_coe] at hgT
  rw [rs_one, hφ.one, e1] at h2
  refine ⟨φ (T / (1 + T)), hφ.maps hgT.1, h2.trans ?_, (hφ.run _ hgT.1).trans hgT.2, ?_⟩
  · have hc : ContinuousOn (fun s => Ph r.W T (liftF r' s)) (Icc 0 1) :=
      (Ph_cont hA).comp (liftF_cont h' hA') fun s _ => liftF_mem hA' s
    unfold liftC
    rw [N62_7Fin.map_ofFun (liftF_cont h' hA') hc]
    refine (N62_7Fin.ofFun_congr hc fun s hs => ?_)
    rw [later_liftF hA hA' hL hs]
    congr 1; ring_nf
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (0:ℝ) (T / (1 + T)), φ u = x :=
        intermediate_value_Icc hgT.1.1 (hφ.cont.mono (Icc_subset_Icc_right hgT.1.2)) (by rw [hφ.zero]; exact hx)
      have hu1 : u < 1 := hu.2.trans_lt ((div_lt_one (by positivity)).2 (by linarith))
      refine ⟨(u / (1 - u)).toNNReal, ⟨bot_le, ?_⟩, ?_⟩
      · rw [← Real.toNNReal_coe (r := T)]
        refine Real.toNNReal_le_toNNReal ?_
        have h1 := hu.2
        rw [le_div_iff₀ (by positivity)] at h1
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      · show wp (lc r _) = (Curve.ofFun (liftF r)).run (φ u)
        rw [hφ.run u ⟨hu.1, hu1.le⟩]; unfold liftF; rw [ite_eq_left hu1]
    · rintro _ ⟨t, ht, rfl⟩
      have h1 := hg t t.coe_nonneg
      rw [Real.toNNReal_coe] at h1
      refine ⟨φ (t / (1 + t)), ⟨(hφ.maps h1.1).1, hφ.mono h1.1 hgT.1 ?_⟩, (hφ.run _ h1.1).trans h1.2⟩
      have : (t:ℝ) ≤ T := ht.2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

end IGBlueprint.Lib.N57_2Fin
