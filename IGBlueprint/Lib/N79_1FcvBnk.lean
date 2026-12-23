import IGBlueprint.Lib.N79_1FcvMap
import IGBlueprint.Lib.N79_1FcvArz

/-!
# `HeightStep` of 79.1, part 6: the banks

`argA_arg`, `argA_high`: the argument of the derivative of `GG`. `lim_at`: at a prime end which was the tip at a time `u` with `T u ≤ a` the map `GG` has a real limit,
over the point of the second line at the time `T u`. `bank_data`: on a short piece of a bank these limits are continuous and increase, and the argument of the derivative goes to 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip)
open IGBlueprint.Lib.N79_1Fsl (Along)
open RadSew

variable {p : PairParameters} {v : ℝ} {k : Smp p} {r : Radial} {T : ℝ≥0 → ℝ} {n : ℤ} {t : ℝ≥0} {a : ℝ}

/-- The argument of the derivative of `GG`. -/
def argA (p : PairParameters) (v : ℝ) (k : Smp p) (r : Radial) (t : ℝ≥0) (n : ℤ) (a : ℝ) (x : ℂ) : ℝ :=
  Lam (one p k) 1 (zet p v k r t x, zet p v k r t x) + argz r.W t x - Lam (two p k) a (GG p v k r t n a x, GG p v k r t n a x)

theorem arg_quot {x y z : ℝ} {b c d g : ℂ} (h1 : ArgOf x b) (h2 : ArgOf y c) (h3 : ArgOf z d) (he : d * g = b * c) : ArgOf (x + y - z) g := by
  have hd : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h3.1)
  have hg : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at he; exact mul_ne_zero h1.1 h2.1 he.symm
  refine ⟨hg, ?_⟩
  have hn : (‖d‖ : ℂ) * ‖g‖ = ‖b‖ * ‖c‖ := by
    have := congrArg norm he
    rw [norm_mul, norm_mul] at this
    exact_mod_cast this
  have e1 : cis (x + y - z) * cis z = cis x * cis y := by unfold cis; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  refine mul_left_cancel₀ h3.1 ?_
  rw [he, h1.2, h2.2]
  conv_rhs => rw [h3.2]
  rw [show (‖d‖ : ℂ) * cis z * (‖g‖ * cis (x + y - z)) = (‖d‖ * ‖g‖) * (cis (x + y - z) * cis z) by ring, hn, e1]
  ring

theorem neBot_line (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (H_mem_closure (by simp))

section
variable (h : Along p v k r T n)
include h

theorem argA_cont (ho : Out p v k r t a) : ContinuousOn (argA p v k r t n a) H := by
  have hz : ContinuousOn (zet p v k r t) H := fun x hx => (zet_deriv h hx).continuousAt.continuousWithinAt
  have hG := (GG_diff h ho).continuousOn
  exact (((Lam_spec h.one.gen 1).cont.comp (hz.prodMk hz) fun x hx => Or.inl ⟨zet_H h hx, zet_H h hx⟩).add (argz_cont h.flow.cont)).sub
    ((Lam_spec h.two.gen a).cont.comp (hG.prodMk hG) fun x hx => Or.inl ⟨(GG_spec h ho hx).1, (GG_spec h ho hx).1⟩)

theorem argA_arg (ho : Out p v k r t a) {x : ℂ} (hx : x ∈ H) : ArgOf (argA p v k r t n a x) (deriv (GG p v k r t n a) x) := by
  have h1 := (Lam_spec h.one.gen 1).arg (zet p v k r t x, zet p v k r t x) (Or.inl ⟨zet_H h hx, zet_H h hx⟩)
  have h2 := (Lam_spec h.two.gen a).arg (GG p v k r t n a x, GG p v k r t n a x) (Or.inl ⟨(GG_spec h ho hx).1, (GG_spec h ho hx).1⟩)
  rw [dslope_same] at h1 h2
  exact arg_quot h1 (argz_arg h.flow.cont (h.flow.gen t) hx) h2 (GG_deriv h ho hx)

theorem argA_high (ho : Out p v k r t a) : ∃ R, ∀ x : ℂ, R ≤ x.im → |argA p v k r t n a x| < 3 * π / 2 := by
  obtain ⟨R₁, h1p, h1⟩ := N29_8Fin.Lam_high h.one.gen 1
  obtain ⟨R₂, h2p, h2⟩ := N29_8Fin.Lam_high h.two.gen a
  obtain ⟨R₃, h3p, h3⟩ := argz_high (t := t) h.flow.cont
  obtain ⟨R₄, h4p, h4⟩ := GG_up h ho R₂
  obtain ⟨R₅, h5p, h5⟩ := zet_far (t := t) h 1 one_pos
  refine ⟨max (max R₃ R₄) (max R₅ (R₁ + 1)), fun x hx => ?_⟩
  have a3 := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have a4 := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have a5 := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have a1 := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have b3 := (Complex.abs_im_le_norm _).trans (h5 x a5)
  have e1 : (zet p v k r t x - x - ((off p v k : ℂ) + I * ((t : ℝ) : ℂ))).im = (zet p v k r t x).im - x.im - t := by simp
  rw [e1] at b3
  have hz : R₁ ≤ (zet p v k r t x).im := by linarith [(abs_le.1 b3).1, t.coe_nonneg]
  have c1 := abs_lt.1 (h1 _ _ hz hz)
  have c2 := abs_lt.1 (h2 _ _ (h4 x a4) (h4 x a4))
  have c3 := abs_lt.1 (h3 x a3)
  unfold argA
  rw [abs_lt]
  constructor <;> linarith [Real.pi_gt_three, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

/-- **The limit at a prime end which was a tip.** -/
theorem lim_at (ho : Out p v k r t a) {x : ℝ} {u : ℝ≥0} (hu : 0 < u) {m : ℤ} (he : radialCoverInv r.W t (x : ℂ) = radialCoverTip r.W u + 2 * π * m) (ha : T u ≤ a) :
    ∃ y : ℝ, Tendsto (GG p v k r t n a) (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) ∧ Vis (two p k) a (y : ℂ) ∧ Psi (two p k) a (y : ℂ) = deck (-m) ((two p k).tipLog (T u)) := by
  have := neBot_line x
  obtain ⟨sc, -, sm, -, -, -, -⟩ := radialCoverInv_spec h.flow.cont (h.flow.gen t)
  have hx0 : (x : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
  have hHs : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => show 0 ≤ z.im from le_of_lt (show 0 < z.im from hz)
  have ez : zet p v k r t (x : ℂ) = lft r.W (off p v k) u + 2 * π * m := by rw [zet, he, lft]; ring
  have hv : Vis (one p k) 1 (lft r.W (off p v k) u + 2 * π * m) := vis_period (h.vis u hu) m
  have hz : Tendsto (zet p v k r t) (𝓝[H] (x : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (lft r.W (off p v k) u + 2 * π * m)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => le_of_lt (show 0 < (zet p v k r t z).im from zet_H h hz)⟩
    rw [← ez]
    exact (((sc _ hx0).mono hHs).tendsto).add_const _
  have hP : Tendsto (PP p v k r t n) (𝓝[H] (x : ℂ)) (𝓝 (deck (-m) ((two p k).tipLog (T u)))) := by
    have h1 := ((Psi_cont h.one.gen hv).tendsto.comp hz).add_const (deck (-n) 0)
    rw [Psi_period, h.eq u hu] at h1
    have e1 : deck n ((two p k).tipLog (T u)) - 2 * π * m * I + deck (-n) 0 = deck (-m) ((two p k).tipLog (T u)) := by unfold deck fullTurn; push_cast; ring
    rw [e1] at h1
    exact h1.congr fun z => by simp only [Function.comp_apply, PP]; unfold deck; ring
  obtain ⟨y, y1, y2, y3⟩ := conv_at (s := a) h.two.gen (L := 𝓝[H] (x : ℂ)) (fun U hU => by
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hU
      exact ⟨ball (x : ℂ) ε ∩ H, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin, hb, ((convex_ball _ _).inter convex_H).isPreconnected⟩)
    hP (U₀ := H) self_mem_nhdsWithin (fun z hz => (PP_deriv h hz).continuousAt.continuousWithinAt) (fun z hz => PP_mem h ho hz)
  have hn : Psi (two p k) a y ∉ Ds (two p k) a := fun hd => by
    have h1 : cexp (Psi (two p k) a y) ∈ (two p k).exterior a := hd
    rw [y3, N29_5Fin.exp_deck, h.two.exp] at h1
    exact not_trace_at h1 (mem_insert_of_mem _ ⟨T u, ha, rfl⟩)
  have hy := im_zero_at h.two.gen y2 hn
  exact ⟨y.re, hy ▸ y1, hy ▸ y2, by rw [hy]; exact y3⟩

/-- **A short piece of a bank.** -/
theorem bank_data (ho : Out p v k r t a) {B : Set ℝ} (hBo : IsOpen B) {m : ℤ} {S : ℝ → ℝ≥0}
    (hS : ∀ x ∈ B, 0 < S x ∧ S x < t ∧ radialCoverInv r.W t (x : ℂ) = radialCoverTip r.W (S x) + 2 * π * m) {θ : ℝ} (hθ : θ ∈ B) (ha : T (S θ) < a) :
    ∃ ρ > 0, ∃ y : ℝ → ℝ, Ioo (θ - ρ) (θ + ρ) ⊆ B ∧ ContinuousOn S (Ioo (θ - ρ) (θ + ρ)) ∧ ContinuousOn y (Ioo (θ - ρ) (θ + ρ)) ∧ StrictMonoOn y (Ioo (θ - ρ) (θ + ρ)) ∧
      (∀ x ∈ Ioo (θ - ρ) (θ + ρ), T (S x) ≤ a ∧ Vis (two p k) a (y x : ℂ) ∧ Psi (two p k) a (y x : ℂ) = deck (-m) ((two p k).tipLog (T (S x)))) ∧
      Tendsto (GG p v k r t n a) (𝓝[H] (θ : ℂ)) (𝓝 (y θ : ℂ)) ∧ Tendsto (argA p v k r t n a) (𝓝[H] (θ : ℂ)) (𝓝 0) := by
  obtain ⟨sc, -, -, -, -, -, -⟩ := radialCoverInv_spec h.flow.cont (h.flow.gen t)
  have hSc : ∀ x ∈ B, ContinuousAt S x := fun x hx => by
    intro N hN
    have h1 : Tendsto (fun x' : ℝ => radialCoverInv r.W t (x' : ℂ) - 2 * π * m) (𝓝 x) (𝓝 (radialCoverTip r.W (S x))) := by
      have h2 : Tendsto (fun x' : ℝ => (x' : ℂ)) (𝓝 x) (𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto x, Eventually.of_forall fun x' => by simp⟩
      have h3 := ((sc (x : ℂ) (by simp)).tendsto.comp h2).sub_const (2 * π * m : ℂ)
      rwa [(hS x hx).2.2, add_sub_cancel_right] at h3
    show S ⁻¹' N ∈ 𝓝 x
    filter_upwards [h1.eventually (h.times_near (hS x hx).1 t hN), hBo.mem_nhds hx] with x' h4 h5
    exact h4 _ (hS x' h5).2.1.le (by rw [(hS x' h5).2.2, add_sub_cancel_right])
  have hTS : ContinuousAt (fun x => T (S x)) θ := (h.cont.continuousAt (Ioi_mem_nhds (hS θ hθ).1)).comp (hSc θ hθ)
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 ((hBo.eventually_mem hθ).and (hTS.eventually (gt_mem_nhds ha)))
  have hIn : ∀ x ∈ Ioo (θ - ρ) (θ + ρ), x ∈ B ∧ T (S x) < a := fun x hx => hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hy : ∀ x : ℝ, ∃ y : ℝ, x ∈ Ioo (θ - ρ) (θ + ρ) → Tendsto (GG p v k r t n a) (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) ∧ Vis (two p k) a (y : ℂ) ∧
      Psi (two p k) a (y : ℂ) = deck (-m) ((two p k).tipLog (T (S x))) := fun x => by
    by_cases hx : x ∈ Ioo (θ - ρ) (θ + ρ)
    · obtain ⟨b1, b2⟩ := hIn x hx
      obtain ⟨y, hy⟩ := lim_at h ho (hS x b1).1 (hS x b1).2.2 b2.le
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => absurd hx' hx⟩
  choose y hy using hy
  have hθI : θ ∈ Ioo (θ - ρ) (θ + ρ) := ⟨by linarith, by linarith⟩
  have hN := near h ho
  obtain ⟨K, k1, k2, k3, k4⟩ := hN.real_side hρ fun x hx => (hy x hx).1
  obtain ⟨c1, c2⟩ := real_mono k1 k2 k4
  exact ⟨ρ, hρ, y, fun x hx => (hIn x hx).1, fun x hx => (hSc x (hIn x hx).1).continuousWithinAt, c1, c2,
    fun x hx => ⟨(hIn x hx).2.le, (hy x hx).2.1, (hy x hx).2.2⟩, (hy θ hθI).1,
    arg_zero hN hρ k1 k2 k3 (argA_cont h ho) (fun z hz => argA_arg h ho hz) (argA_high h ho)⟩

end

end IGBlueprint.Lib.N79_1Fcv
