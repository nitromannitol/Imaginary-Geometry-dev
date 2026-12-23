import IGBlueprint.Lib.N72_7FinAbvDefs
import IGBlueprint.Lib.N72_7FinClr
import IGBlueprint.Lib.N27_1Q3
import IGBlueprint.Lib.N72_4FinSen
import IGBlueprint.Lib.N47_2FinSli

/-!
# Node 72.7, `AboveStep`: the assembly

`aboveStep_of`: `AboveStep` from `AbvField`, `AbvSide`, `AbvTurn`. The chart of `Near` never meets the real line (`Near.real`), so the clause of the heights in `Passes` is
empty and one constant program serves for all samples. `Near.not_clear`: for the same reason these walks do not have the clause of `Clear` at the start of the lap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)

variable {p : ConeProfile} {x : DiskPair} {v : ℝ≥0} {y ρ : ℝ} {f : SphereMap}

/-- The real line, without `0`, lies over the circle. -/
theorem cone_real {t : ℝ} (ht : t ≠ 0) : coneProjection (realPt t) ∉ disc := by
  have h0 : realPt t ≠ pt 0 := fun e => ht (by simpa using OnePoint.coe_injective e)
  have h1 : N72_3Fin.Lap.cu (realPt t) = ((-1 / t : ℝ) : ℂ) := by
    show value (exchange (pt (t : ℂ))) = _
    rw [N33_1Fin.exchange_pt (by exact_mod_cast ht)]
    show -((t : ℂ))⁻¹ = _
    push_cast; ring
  rw [N72_5Fin.cone_cu h0, h1]
  rintro ⟨z, hz, e⟩
  rw [OnePoint.coe_injective e] at hz
  have h2 : ‖Complex.exp (Complex.I * ((-1 / t : ℝ) : ℂ))‖ < 1 := by simpa [D] using hz
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I] at h2
  exact lt_irrefl _ h2

/-- **The chart does not meet the real line.** -/
theorem Near.real (h : Near p x v y ρ f) {z : Sph} (hz : z ∈ closure half) (t : ℝ) : f z ≠ realPt t := fun e => by
  obtain ⟨h1, h2⟩ := h.off z hz
  rw [e] at h1 h2
  by_cases ht : t = 0
  · exact h2 (by rw [ht]; exact N72_5Fin.cone_zero)
  · exact cone_real ht h1

/-- **No clause of `Clear` here**: the real points of the chart do not go to the boundary of the half-plane. -/
theorem Near.not_clear (h : Near p x v y ρ f) (s : ℝ) : f (realPt s) ∉ frontier half := fun hf => by
  have hs := N72_3Fin.real_cl s
  rcases N5_3Fin.closed_half_cases (frontier_subset_closure hf) with e | ⟨w, hw, e⟩
  · have h1 := (h.off _ hs).1
    rw [e, cone_pole] at h1; exact one_disc h1
  · have h1 : w.im = 0 := by
      by_contra hn
      have h2 : f (realPt s) ∈ half := ⟨w, lt_of_le_of_ne hw (Ne.symm hn), e.symm⟩
      exact ((N69_2Fin.frontier_iff (frontier_subset_closure hf)).1 hf) h2
    exact h.real hs w.re (e.trans (congrArg pt (Complex.ext (by simp) (by simp [h1]))))

/-! ### The program -/

theorem flat_valid (p : ConeProfile) : (flat p).valid := fun _ _ => Eventually.of_forall fun _ => rfl

theorem lft_valid : lft.valid := N47_2Fin.side_valid .left

/-- The height of the left walk lies strictly between the two flanks: both weights are above `-2`. -/
theorem height_mem (hp : Fit p) (hc : crit p.K < p.c) : beta p + π / 2 * chi (dual p.K) ∈ Ioo (-lam (dual p.K)) (lam (dual p.K)) := by
  have hK : 4 < p.K := hp.1.1
  have hK0 : 0 < p.K := by linarith
  have h1 := N72_4Fin.lam_dual' hK0
  have hl : 0 < lam p.K := by rw [N7_3Fin.lam_eq]; positivity
  have h2 : π * chi (dual p.K) = (p.K / 2 - 2) * lam p.K := by
    have h3 : chi (dual p.K) = -chi p.K := N72_5Fin.chi_dual' hK0
    rw [h3, N7_3Fin.lam_eq]
    unfold chi QuantumZipper.chiC
    have h4 : √p.K * √p.K = p.K := Real.mul_self_sqrt hK0.le
    have h5 : √p.K ≠ 0 := (Real.sqrt_pos.2 hK0).ne'
    field_simp
    nlinarith [h4]
  have h6 : p.c * lam p.K < (p.K / 2 - 2) * lam p.K := mul_lt_mul_of_pos_right hp.2.2 hl
  have h7 : (p.K / 2 - 4) * lam p.K < p.c * lam p.K := mul_lt_mul_of_pos_right hc hl
  unfold beta
  constructor <;> nlinarith

theorem flat_permits (hp : Fit p) (hc : crit p.K < p.c) : (flat p).permits (dual p.K) lft := by
  intro i hi s y _ _
  have hK : 4 < p.K := hp.1.1
  have hk : dual p.K < 4 := by unfold dual; rw [div_lt_iff₀ (by linarith)]; linarith
  have hi' : i = foreverTurn Side.left.θ .left := List.mem_singleton.1 hi
  have h1 := height_mem hp hc
  have hl : 0 < lam (dual p.K) := by linarith [h1.1, h1.2]
  have e : (flat p).value y + i.θ * chi (dual p.K) = beta p + π / 2 * chi (dual p.K) := by
    rw [hi']; show beta p + Side.left.θ * _ = _
    congr 2; simp [Side.θ, Side.sign]
  have h2 : -2 < (flat p).reading (dual p.K) i.θ s y := by
    unfold Steps.reading
    rw [e]
    have h3 := (lt_div_iff₀ hl).2 (show -1 * lam (dual p.K) < beta p + π / 2 * chi (dual p.K) by linarith [h1.1])
    have h4 := (div_lt_iff₀ hl).2 (show beta p + π / 2 * chi (dual p.K) < 1 * lam (dual p.K) by linarith [h1.2])
    cases s <;> simp only [Side.sign, mul_div_assoc] <;> linarith
  refine lt_trans ?_ h2
  unfold avoid; linarith

theorem take_zero (p : ConeProfile) (G : HField) : (Outward.result (dual p.K) (flat p) (lft.take 0) G).state.past = Curve.const (realPt 0) := by
  have h : Outward.count (dual p.K) (flat p) (lft.take 0) G = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inl ?_)
    exact Or.inr (Nat.zero_le _)
  unfold Outward.result
  rw [h]; rfl

theorem part_const {R : Curve} (h : R.start = pt 0) : R.part 0 0 = Curve.const (realPt 0) := by
  unfold Curve.part Curve.const
  refine congrArg _ (funext fun s => ?_)
  show R.run (0 + (0 - 0) * s) = _
  rw [sub_zero, zero_mul, add_zero]
  exact h.trans (congrArg pt Complex.ofReal_zero.symm)

theorem cap_ball : onSphere cap = pt '' Metric.ball (0 : ℂ) (1 / 4) ∩ half := by
  unfold cap onSphere
  rw [N27_1Q3.points_hCap]
  show pt '' (H ∩ _) = _
  exact (image_inter OnePoint.coe_injective).trans (inter_comm _ _)

/-- **`AboveStep` from its three parts.** -/
theorem aboveStep_of (h1 : AbvField) (h2 : AbvSide) (h3 : AbvTurn) : AboveStep := by
  intro p hp hc S hS
  obtain ⟨A, hA, h2'⟩ := h2 p hp hc
  have hS' := hS (flat p) lft (flat_valid p) lft_valid (flat_permits hp hc)
  filter_upwards [h1 p hp hc (A ∩ S (flat p) lft) (hA.and hS'), h2' S hS, h3 p hp hc S hS] with x a1 a2 a3 hf hs d hd t ht e
  obtain ⟨v, y, ρ, f, hv, hN, hl, h4⟩ := a2 hf hs d hd t ht e
  obtain ⟨a, ha, hb, h5⟩ := a3 hf hs d hd t ht e v y ρ f hv hN hl
  obtain ⟨G, hG, hGe⟩ := a1 v y ρ f a hv hN ha hb
  obtain ⟨hR, hRc, l, hl, r, hr, q, w, hq, hqw, hw, k1, k2⟩ := h4 a ha hb G hG.1 hGe
  refine ⟨l, hl, r, hr, f '' half, f, a, flat p, lft, pt '' Metric.ball 0 (1 / 4), cap, G, hN.chart, hN.sub, hN.inj, ha, flat_valid p, lft_valid,
    flat_permits hp hc, fun z _ u hu => absurd hu (hN.real (N72_3Fin.real_cl z) u), fun z u hu => absurd hu (hN.real (N72_3Fin.real_cl z) u),
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball, cap_ball, hG.2, hGe, 0, by simp [lft], fun i hi => ?_, 0, ⟨le_rfl, zero_le_one⟩, q,
    ⟨hq, hqw.le.trans hw⟩, w, ⟨hqw.le, hw⟩, ?_, k1, k2, h5 _ hR hRc l hl r hr q w hq hqw hw k2⟩
  · have h6 : i = foreverTurn Side.left.θ .left := List.mem_singleton.1 hi
    rw [h6]; show Side.left.θ = Side.left.θ + π - π; ring
  · exact (part_const hRc.1).trans (take_zero p G).symm

end IGBlueprint.Lib.N72_7Fin
