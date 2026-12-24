import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N5_3PairCellGeometry
import IGBlueprint.Lib.N6_6Branch
import IGBlueprint.Lib.N6_6Region
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4PocketBridge
import IGBlueprint.Lib.N27_4AlexanderLift

/-!
# Node 27.4, part 52: global pocket-gluing chord straightening `G : ℂ ≃ₜ ℂ` and zero-extra-data
`pasted_onSide_and_signed`

Constructs the global plane homeomorphism `G : ℂ ≃ₜ ℂ` straightening ANY simple interior
half-chord `c` onto `i ℝ_{≥0}` directly from its two side pockets `p_L, p_R`
(`N27_4PocketBridge.exists_side_pockets_of_simple_interior`), without compact support or
Schoenflies:
* `compl_eq_union_side_pockets`: proves `H \ c.finiteTrace = points p_L.dom ∪ points p_R.dom`
  (disjoint) in 10 lines via `N5_3.exists_pocket_at` + `N6_6Region.region_at`.
* `sqrtR`, `sqrtL`: explicit continuous square-root homeomorphisms `Hbar ≃ₜ Q_R` and
  `Hbar ≃ₜ Q_L` with inverses `w ↦ w ^ 2` and `w ↦ -w ^ 2`.
* `exists_global_chord_straightening`: glues `sqrtL ∘ p_L.chart⁻¹` on `closure (points p_L.dom)`
  with `Φ_ρ ∘ sqrtR ∘ p_R.chart⁻¹` on `closure (points p_R.dom)` (where `ρ : [0, ∞) ≃ₜ [0, ∞)`
  is the exact chart-transition map on `i ℝ_{≥0}`, extended radially by `Φ_ρ`), and reflects
  across `ℝ` via `star`, producing `G : ℂ ≃ₜ ℂ` fixing `0`, preserving `H, -H, ℝ_{>0}, ℝ_{<0}`,
  mapping `c` strictly monotonically onto `i ℝ_{≥0}`, and mapping `points p_L.dom` /
  `points p_R.dom` onto the open left / right quadrants!
* `pasted_onSide_and_signed`: combines `exists_global_chord_straightening` +
  `exists_pairLift_of_halfPlane_homeo` (`N27_4AlexanderLift`) + `straightened_onSide_and_signed`
  (`N27_4Secant`) to prove BOTH `(boundaryPassage k θ₁ c).onSide (boundaryPassage k θ₂ y) s t e`
  AND `(boundaryPassage k θ₁ c).signed (boundaryPassage k θ₂ y) k s t e ((θ₁ - θ₂) * chi k)`
  at EVERY interior contact `(s, t)` of ANY simple interior pasted pair `(c, y)` with monotonic
  contact order and no common subarc!
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar isClosed_Hbar H_subset_Hbar)

/-! ### 1. Elementary gluing and monotonicity helpers -/

theorem continuousOn_piecewise_closed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A B : Set α} (hA : IsClosed A) (hB : IsClosed B)
    {f g : α → β} (hf : ContinuousOn f A) (hg : ContinuousOn g B)
    (hfg : EqOn f g (A ∩ B)) :
    ContinuousOn (fun x => if x ∈ A then f x else g x) (A ∪ B) := by
  let h : α → β := fun x => if x ∈ A then f x else g x
  intro x hx
  have hEqA : EqOn h f A := fun y hy => if_pos hy
  have hEqB : EqOn h g B := fun y hy => by
    by_cases hyA : y ∈ A
    · rw [show h y = f y from if_pos hyA]; exact hfg ⟨hyA, hy⟩
    · exact if_neg hyA
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · have h1 : Tendsto h (𝓝[A] x) (𝓝 (h x)) :=
        ((hf x hxA).congr hEqA (hEqA hxA))
      have h2 : Tendsto h (𝓝[B] x) (𝓝 (h x)) := by
        rw [hEqA hxA, hfg ⟨hxA, hxB⟩]
        have h3 : ContinuousWithinAt h B x := (hg x hxB).congr hEqB (hEqB hxB)
        rwa [ContinuousWithinAt, hEqB hxB] at h3
      change Tendsto h (𝓝[A ∪ B] x) (𝓝 (h x))
      rw [nhdsWithin_union]
      exact h1.sup h2
    · have h1 : Tendsto h (𝓝[A] x) (𝓝 (h x)) := (hf x hxA).congr hEqA (hEqA hxA)
      have hnh : 𝓝[A ∪ B] x = 𝓝[A] x := by
        refine le_antisymm ?_ (nhdsWithin_mono x subset_union_left)
        rw [nhdsWithin_union]
        have hB0 : 𝓝[B] x = ⊥ := by
          rw [← notMem_closure_iff_nhdsWithin_eq_bot, hB.closure_eq]
          exact hxB
        rw [hB0, sup_bot_eq]
      change Tendsto h (𝓝[A ∪ B] x) (𝓝 (h x))
      rwa [hnh]
  · have hxB : x ∈ B := hx.resolve_left hxA
    have h2 : Tendsto h (𝓝[B] x) (𝓝 (h x)) := (hg x hxB).congr hEqB (hEqB hxB)
    have hnh : 𝓝[A ∪ B] x = 𝓝[B] x := by
      refine le_antisymm ?_ (nhdsWithin_mono x subset_union_right)
      rw [nhdsWithin_union]
      have hA0 : 𝓝[A] x = ⊥ := by
        rw [← notMem_closure_iff_nhdsWithin_eq_bot, hA.closure_eq]
        exact hxA
      rw [hA0, bot_sup_eq]
    change Tendsto h (𝓝[A ∪ B] x) (𝓝 (h x))
    rwa [hnh]

theorem strictMonoOn_of_injOn_continuousOn_Ico {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ico 0 1)) (hi : InjOn f (Ico 0 1))
    (h0 : f 0 = 0) (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t) :
    StrictMonoOn f (Ico 0 1) := by
  intro a ha b hb hab
  by_contra hle
  have hlt : f b < f a := lt_of_le_of_ne (not_lt.1 hle) (hi.ne hb ha hab.ne')
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha.1 with rfl | h
    · exfalso; linarith [h0, hpos b ⟨hab, hb.2⟩]
    · exact h
  have hfb_pos : 0 < f b := hpos b ⟨ha_pos.trans hab, hb.2⟩
  have hmem : f b ∈ Icc (f 0) (f a) := ⟨by linarith, hlt.le⟩
  have hsub : Icc 0 a ⊆ Ico 0 1 := fun t ht => ⟨ht.1, ht.2.trans_lt ha.2⟩
  obtain ⟨c, hcI, hce⟩ := intermediate_value_Icc ha.1 (hc.mono hsub) hmem
  have hcb : c ≠ b := (hcI.2.trans_lt hab).ne
  exact hcb (hi (hsub hcI) hb hce)

/-! ### 2. Quadrant square roots `sqrtR : Hbar ≃ₜ Q_R` and `sqrtL : Hbar ≃ₜ Q_L` -/

def Q_R : Set ℂ := {w : ℂ | 0 ≤ w.re ∧ 0 ≤ w.im}
def Q_L : Set ℂ := {w : ℂ | w.re ≤ 0 ∧ 0 ≤ w.im}

def sqrtR (z : ℂ) : ℂ :=
  ((Real.sqrt ‖z‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I)

def sqrtL (z : ℂ) : ℂ := Complex.I * sqrtR z

theorem sqrtR_zero : sqrtR 0 = 0 := by simp [sqrtR]
theorem sqrtL_zero : sqrtL 0 = 0 := by simp [sqrtL, sqrtR_zero]

theorem sq_sqrtR (z : ℂ) : (sqrtR z) ^ 2 = z := by
  unfold sqrtR
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z), ← Complex.exp_nat_mul]
  have h1 : (2 : ℕ) * (((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I) = (Complex.arg z : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem neg_sq_sqrtL (z : ℂ) : -(sqrtL z) ^ 2 = z := by
  unfold sqrtL
  rw [mul_pow, Complex.I_sq, neg_one_mul, neg_neg, sq_sqrtR]

theorem norm_sqrtR (z : ℂ) : ‖sqrtR z‖ = Real.sqrt ‖z‖ := by
  unfold sqrtR
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem continuousOn_sqrtR : ContinuousOn sqrtR Hbar := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    have hca : ContinuousAt sqrtR 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε ^ 2, sq_pos_of_pos hε, fun w hw => ?_⟩
      rw [sqrtR_zero, dist_zero_right, norm_sqrtR]
      rw [dist_zero_right] at hw
      exact (Real.sqrt_lt' hε).2 hw
    exact hca.continuousWithinAt
  · have harg : ContinuousWithinAt Complex.arg Hbar z := by
      have h1 := continuousOn_arg_upperHalf z ⟨hz, hz0⟩
      have hopen : IsOpen {w : ℂ | w ≠ 0} := isOpen_ne
      have hnh : 𝓝[{w : ℂ | 0 ≤ w.im ∧ w ≠ 0}] z = 𝓝[Hbar] z := by
        have heq : {w : ℂ | 0 ≤ w.im ∧ w ≠ 0} = Hbar ∩ {w : ℂ | w ≠ 0} := rfl
        rw [heq]
        exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hopen.mem_nhds hz0))
      rwa [ContinuousWithinAt, hnh] at h1
    have h1 : ContinuousWithinAt (fun w : ℂ => ((Real.sqrt ‖w‖ : ℝ) : ℂ)) Hbar z :=
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_norm)).continuousWithinAt
    have h2 : ContinuousWithinAt (fun w : ℂ => Complex.exp (((Complex.arg w / 2 : ℝ) : ℂ) * Complex.I)) Hbar z :=
      Complex.continuous_exp.continuousAt.comp_continuousWithinAt
        (((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (harg.div_const 2))).mul
          continuousWithinAt_const)
    exact h1.mul h2

theorem continuousOn_sqrtL : ContinuousOn sqrtL Hbar :=
  continuousOn_const.mul continuousOn_sqrtR

theorem sqrtR_mem_QR {z : ℂ} (hz : z ∈ Hbar) : sqrtR z ∈ Q_R := by
  by_cases hz0 : z = 0
  · subst hz0; simp [sqrtR_zero, Q_R]
  · have hnn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 hz
    have hle : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
    have hre : (sqrtR z).re = Real.sqrt ‖z‖ * Real.cos (Complex.arg z / 2) := by
      unfold sqrtR; rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have him : (sqrtR z).im = Real.sqrt ‖z‖ * Real.sin (Complex.arg z / 2) := by
      unfold sqrtR; rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    refine ⟨?_, ?_⟩
    · rw [hre]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    · rw [him]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem sqrtL_mem_QL {z : ℂ} (hz : z ∈ Hbar) : sqrtL z ∈ Q_L := by
  have h := sqrtR_mem_QR hz
  refine ⟨?_, ?_⟩
  · simp [sqrtL]; linarith [h.2]
  · simp [sqrtL]; exact h.1

theorem sqrtR_open_H {z : ℂ} (hz : z ∈ H) : 0 < (sqrtR z).re ∧ 0 < (sqrtR z).im := by
  have hzne : z ≠ 0 := fun h0 => by
    have h1 : 0 < z.im := hz
    rw [h0] at h1; exact lt_irrefl (0 : ℝ) h1
  have hpos : 0 < Complex.arg z := by
    have h1 : 0 < z.im := hz
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun h => ?_
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    linarith
  have hlt : Complex.arg z < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi z) fun hpi => by
    have := (Complex.arg_eq_pi_iff.1 hpi).2; change 0 < z.im at hz; linarith
  have hre : (sqrtR z).re = Real.sqrt ‖z‖ * Real.cos (Complex.arg z / 2) := by
    unfold sqrtR; rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (sqrtR z).im = Real.sqrt ‖z‖ * Real.sin (Complex.arg z / 2) := by
    unfold sqrtR; rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact mul_pos (Real.sqrt_pos.2 (norm_pos_iff.2 hzne)) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [him]
    exact mul_pos (Real.sqrt_pos.2 (norm_pos_iff.2 hzne)) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem sqrtL_open_H {z : ℂ} (hz : z ∈ H) : (sqrtL z).re < 0 ∧ 0 < (sqrtL z).im := by
  have h := sqrtR_open_H hz
  exact ⟨by simp [sqrtL]; exact h.2, by simp [sqrtL]; exact h.1⟩

theorem sqrtR_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : sqrtR (x : ℂ) = (Real.sqrt x : ℂ) := by
  unfold sqrtR
  rw [Complex.arg_ofReal_of_nonneg hx, Complex.norm_real, Real.norm_of_nonneg hx]
  simp

theorem sqrtR_ofReal_nonpos {x : ℝ} (hx : x ≤ 0) : sqrtR (x : ℂ) = (Real.sqrt (-x) : ℂ) * Complex.I := by
  rcases eq_or_lt_of_le hx with rfl | hneg
  · simp [sqrtR_zero]
  · unfold sqrtR
    rw [Complex.arg_eq_pi_iff.2 ⟨by simp [hneg], by simp⟩, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg hneg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

theorem sqrtL_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : sqrtL (x : ℂ) = (Real.sqrt x : ℂ) * Complex.I := by
  unfold sqrtL; rw [sqrtR_ofReal_nonneg hx]; ring

theorem sqrtL_ofReal_nonpos {x : ℝ} (hx : x ≤ 0) : sqrtL (x : ℂ) = -(Real.sqrt (-x) : ℂ) := by
  unfold sqrtL; rw [sqrtR_ofReal_nonpos hx]; ring_nf; simp [Complex.I_sq]

theorem sqrtR_sq_eq {w : ℂ} (hw : w ∈ Q_R) : sqrtR (w ^ 2) = w := by
  by_cases hw0 : w = 0
  · subst hw0; simp [sqrtR_zero]
  · have harg_nn : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.2 hw.2
    have harg_le : Complex.arg w ≤ Real.pi / 2 := by
      by_contra hgt
      have hlt : Real.pi / 2 < Complex.arg w := not_le.1 hgt
      have hcos_neg : Real.cos (Complex.arg w) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hlt (lt_of_le_of_lt (Complex.arg_le_pi w) (by linarith [Real.pi_pos]))
      have hcos_eq : Real.cos (Complex.arg w) = w.re / ‖w‖ := Complex.cos_arg hw0
      have hnn : 0 ≤ w.re / ‖w‖ := div_nonneg hw.1 (norm_nonneg w)
      linarith
    have h2arg_Ioc : 2 * Complex.arg w ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    have harg_sq : Complex.arg (w ^ 2) = 2 * Complex.arg w := by
      rw [sq, (Complex.arg_mul_eq_add_arg_iff hw0 hw0).2 (by rwa [two_mul] at h2arg_Ioc), two_mul]
    unfold sqrtR
    rw [norm_pow, Real.sqrt_sq (norm_nonneg w), harg_sq]
    have hdiv : 2 * Complex.arg w / 2 = Complex.arg w := by ring
    rw [hdiv]
    exact Complex.norm_mul_exp_arg_mul_I w

theorem sqrtL_neg_sq_eq {w : ℂ} (hw : w ∈ Q_L) : sqrtL (-w ^ 2) = w := by
  let u : ℂ := -Complex.I * w
  have hu : u ∈ Q_R := ⟨by simp [u, hw.2], by simp [u]; linarith [hw.1]⟩
  have hsq : u ^ 2 = -w ^ 2 := by dsimp [u]; ring_nf; simp [Complex.I_sq]
  unfold sqrtL
  rw [← hsq, sqrtR_sq_eq hu]
  dsimp [u]; ring_nf; simp [Complex.I_sq]

theorem sq_mem_Hbar_of_QR {w : ℂ} (hw : w ∈ Q_R) : w ^ 2 ∈ Hbar := by
  change 0 ≤ (w ^ 2).im
  rw [sq, Complex.mul_im]
  nlinarith [hw.1, hw.2]

theorem neg_sq_mem_Hbar_of_QL {w : ℂ} (hw : w ∈ Q_L) : -w ^ 2 ∈ Hbar := by
  change 0 ≤ (-w ^ 2).im
  rw [Complex.neg_im, sq, Complex.mul_im]
  nlinarith [hw.1, hw.2]

/-! ### 3. Radial rescaling `Φ_ρ : Q_R ≃ₜ Q_R` -/

def radialScale (ρ : ℝ → ℝ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else ((ρ ‖w‖ / ‖w‖ : ℝ) : ℂ) * w

theorem norm_radialScale {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 0) (hρ_nn : ∀ r ≥ 0, 0 ≤ ρ r) (w : ℂ) :
    ‖radialScale ρ w‖ = ρ ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; simp [radialScale, hρ0]
  · simp only [radialScale, if_neg hw, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (hρ_nn ‖w‖ (norm_nonneg w)) (norm_nonneg w))]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)

theorem continuous_radialScale {ρ : ℝ → ℝ} (hρc : ContinuousOn ρ (Ici 0))
    (hρ0 : ρ 0 = 0) (hρ_nn : ∀ r ≥ 0, 0 ≤ ρ r) :
    Continuous (radialScale ρ) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    have ht : Tendsto ρ (𝓝[Ici 0] 0) (𝓝 0) := by
      have h := hρc 0 self_mem_Ici
      unfold ContinuousWithinAt at h
      rwa [hρ0] at h
    rw [Metric.tendsto_nhdsWithin_nhds] at ht
    obtain ⟨δ, hδ, hδ_sub⟩ := ht ε hε
    refine ⟨δ, hδ, fun u hu => ?_⟩
    rw [show radialScale ρ 0 = 0 by simp [radialScale], dist_zero_right, norm_radialScale hρ0 hρ_nn]
    have h1 := hδ_sub (norm_nonneg u) (by simpa [Real.dist_eq, dist_zero_right, abs_of_nonneg (norm_nonneg u)] using hu)
    simpa [Real.dist_eq, abs_of_nonneg (hρ_nn _ (norm_nonneg u))] using h1
  · have hopen : IsOpen {u : ℂ | u ≠ 0} := isOpen_ne
    have hρ_at : ContinuousAt (fun u : ℂ => ρ ‖u‖) w := by
      have h1 : ContinuousWithinAt ρ (Ici 0) ‖w‖ := hρc ‖w‖ (norm_nonneg w)
      have h2 : ContinuousAt ρ ‖w‖ := h1.continuousAt (Ici_mem_nhds (norm_pos_iff.2 hw))
      exact h2.comp continuous_norm.continuousAt
    have hc : ContinuousAt (fun u : ℂ => ((ρ ‖u‖ / ‖u‖ : ℝ) : ℂ) * u) w :=
      (Complex.continuous_ofReal.continuousAt.comp (hρ_at.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hw))).mul
        continuous_id.continuousAt
    refine hc.congr ?_
    filter_upwards [hopen.mem_nhds hw] with u hu
    simp [radialScale, hu]

theorem radialScale_comp {ρ₁ ρ₂ : ℝ → ℝ}
    (h10 : ρ₁ 0 = 0) (h1_pos : ∀ r > 0, 0 < ρ₁ r)
    (h20 : ρ₂ 0 = 0) (h2_nn : ∀ r ≥ 0, 0 ≤ ρ₂ r)
    (hcomp : ∀ r ≥ 0, ρ₂ (ρ₁ r) = r) (w : ℂ) :
    radialScale ρ₂ (radialScale ρ₁ w) = w := by
  by_cases hw : w = 0
  · subst hw; simp [radialScale]
  · have h1_nn : ∀ r ≥ 0, 0 ≤ ρ₁ r := fun r hr => by
      rcases eq_or_lt_of_le hr with rfl | hp
      · rw [h10]
      · exact (h1_pos r hp).le
    have hne1 : radialScale ρ₁ w ≠ 0 := by
      intro h0
      have hn := norm_radialScale h10 h1_nn w
      rw [h0, norm_zero] at hn
      exact (h1_pos ‖w‖ (norm_pos_iff.2 hw)).ne hn
    have h2 : radialScale ρ₂ (radialScale ρ₁ w) =
        ((ρ₂ ‖radialScale ρ₁ w‖ / ‖radialScale ρ₁ w‖ : ℝ) : ℂ) * radialScale ρ₁ w := by
      rw [radialScale, if_neg hne1]
    rw [h2, norm_radialScale h10 h1_nn w, hcomp ‖w‖ (norm_nonneg w)]
    rw [radialScale, if_neg hw, ← mul_assoc, ← Complex.ofReal_mul]
    have hmul : (‖w‖ / ρ₁ ‖w‖) * (ρ₁ ‖w‖ / ‖w‖) = 1 := by
      have hne_w : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      have hne_ρ : ρ₁ ‖w‖ ≠ 0 := (h1_pos ‖w‖ (norm_pos_iff.2 hw)).ne'
      field_simp [hne_w, hne_ρ]
    rw [hmul, Complex.ofReal_one, one_mul]

/-! ### 4. Complement partition `H \ c.finiteTrace = points p_L.dom ∪ points p_R.dom` -/

theorem compl_eq_union_side_pockets {c : Curve} {p_L p_R : Pocket}
    (hc_simp : c.Simple) (hc_half : halfChord c) (hc_int : MapsTo c.run (Ioo (0 : ℝ) 1) half)
    (hpL : p_L.ofChord c) (hpL_s : p_L.side = .left)
    (hpL_far : ∀ x : ℝ, x < 0 → ∃ r > 0, Metric.ball (x : ℂ) r ∩ H ⊆ points p_L.dom)
    (hpR : p_R.ofChord c) (hpR_s : p_R.side = .right)
    (hpR_far : ∀ x : ℝ, 0 < x → ∃ r > 0, Metric.ball (x : ℂ) r ∩ H ⊆ points p_R.dom) :
    (H \ c.finiteTrace = points p_L.dom ∪ points p_R.dom) ∧
    Disjoint (points p_L.dom) (points p_R.dom) ∧
    (∀ x : ℝ, x < 0 → realPt x ∈ p_L.base) ∧
    (∀ x : ℝ, 0 < x → realPt x ∈ p_R.base) ∧
    (closure (points p_L.dom) ∪ closure (points p_R.dom) = Hbar) ∧
    (closure (points p_L.dom) ∩ closure (points p_R.dom) = c.finiteTrace) := by
  have hreal_not : ∀ x : ℝ, x ≠ 0 → realPt x ∉ c.trace := fun x hx ⟨t, ht, htx⟩ => by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [show c.run 0 = pt 0 from hc_half.1] at htx; exact hx (Complex.ofReal_injective (OnePoint.coe_injective htx.symm))
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
      · rw [show c.run 1 = pole from hc_half.2.1] at htx; exact OnePoint.coe_ne_infty (x : ℂ) htx.symm
      · obtain ⟨z, hzH, hzeq⟩ := hc_int ⟨hpos, hlt1⟩
        have : z = (x : ℂ) := OnePoint.coe_injective (hzeq.trans htx)
        rw [this] at hzH; have h9 := show (0 : ℝ) < Complex.im _ from hzH; simp at h9
  have hcl_of_ball : ∀ {D : Window} {x r : ℝ}, 0 < r → Metric.ball (x : ℂ) r ∩ H ⊆ points D →
      (x : ℂ) ∈ closure (points D) := fun {D} {x} {r} hr hsub => by
    have htend : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
      have hc : Continuous (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
      have h3 := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [Complex.ofReal_zero, zero_mul, add_zero] at h3
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε0, hεr⟩
    refine hsub ⟨?_, by change 0 < ((x : ℂ) + (ε : ℂ) * Complex.I).im; simp [hε0]⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    exact hεr
  have hpt_cl : ∀ {D : Window} {z : ℂ}, z ∈ closure (points D) → pt z ∈ closure (onSphere D) := fun {D} {z} hz =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
  have hL_base : ∀ x : ℝ, x < 0 → realPt x ∈ p_L.base := fun x hx => by
    obtain ⟨r, hr, hsub⟩ := hpL_far x hx
    have hcl := hpt_cl (hcl_of_ball hr hsub)
    rcases N6_6Region.closed_cases hpL hcl with hdom | hbase | ⟨t, ht, htx⟩
    · exfalso; obtain ⟨z, hzH, hzeq⟩ := (N6_6Region.dom_in hpL hdom).1
      rw [OnePoint.coe_injective hzeq] at hzH; have h9 := show (0 : ℝ) < Complex.im _ from hzH; simp at h9
    · exact hbase
    · exfalso; exact hreal_not x hx.ne ⟨t, ⟨hpL.1.trans ht.1, ht.2.trans hpL.2.2.1⟩, htx⟩
  have hR_base : ∀ x : ℝ, 0 < x → realPt x ∈ p_R.base := fun x hx => by
    obtain ⟨r, hr, hsub⟩ := hpR_far x hx
    have hcl := hpt_cl (hcl_of_ball hr hsub)
    rcases N6_6Region.closed_cases hpR hcl with hdom | hbase | ⟨t, ht, htx⟩
    · exfalso; obtain ⟨z, hzH, hzeq⟩ := (N6_6Region.dom_in hpR hdom).1
      rw [OnePoint.coe_injective hzeq] at hzH; have h9 := show (0 : ℝ) < Complex.im _ from hzH; simp at h9
    · exact hbase
    · exfalso; exact hreal_not x hx.ne' ⟨t, ⟨hpR.1.trans ht.1, ht.2.trans hpR.2.2.1⟩, htx⟩
  -- 1. `H \ c.finiteTrace = points p_L.dom ∪ points p_R.dom`:
  have hunion : H \ c.finiteTrace = points p_L.dom ∪ points p_R.dom := by
    refine Subset.antisymm (fun z hz => ?_) (union_subset (isComp_sub_dom hpL.2.2.2.1) (isComp_sub_dom hpR.2.2.2.1))
    obtain ⟨p, hp, hpz⟩ := N5_3.exists_pocket_at ⟨hc_simp, hc_half⟩ ⟨⟨z, hz.1, rfl⟩, hz.2⟩
    have hpbase_ne : p.base.Nonempty := ⟨p.chart (realPt p.side.sign),
      ⟨realPt p.side.sign, ⟨p.side.sign, by cases p.side <;> simp [Side.ray, Side.sign], rfl⟩, rfl⟩⟩
    obtain ⟨y, hy_base⟩ := hpbase_ne
    obtain ⟨x, hx_ray, rfl⟩ := hp.2.2.2.2.2.1 hy_base
    have hx_sign : 0 < p.side.sign * x := hx_ray
    cases hs : p.side with
    | left =>
      rw [hs, Side.sign] at hx_sign
      have hx_neg : x < 0 := by linarith
      obtain ⟨r, hr, hsub⟩ := hpL_far x hx_neg
      have hdom_eq := N6_6Region.region_at (N6_6Region.dom_region hp) (N6_6Region.dom_region hpL)
        (N6_6Region.dom_in hp) (N6_6Region.dom_in hpL) (N6_6Region.dom_closed hp) (N6_6Region.dom_closed hpL)
        (hreal_not x hx_neg.ne) (N6_6Region.base_closure hp hy_base) (hpt_cl (hcl_of_ball hr hsub))
      left
      rw [hdom_eq] at hpz
      obtain ⟨w, hw, hweq⟩ := hpz
      exact (OnePoint.coe_injective hweq) ▸ hw
    | right =>
      rw [hs, Side.sign] at hx_sign
      have hx_pos : 0 < x := by linarith
      obtain ⟨r, hr, hsub⟩ := hpR_far x hx_pos
      have hdom_eq := N6_6Region.region_at (N6_6Region.dom_region hp) (N6_6Region.dom_region hpR)
        (N6_6Region.dom_in hp) (N6_6Region.dom_in hpR) (N6_6Region.dom_closed hp) (N6_6Region.dom_closed hpR)
        (hreal_not x hx_pos.ne') (N6_6Region.base_closure hp hy_base) (hpt_cl (hcl_of_ball hr hsub))
      right
      rw [hdom_eq] at hpz
      obtain ⟨w, hw, hweq⟩ := hpz
      exact (OnePoint.coe_injective hweq) ▸ hw
  -- 2. `Disjoint (points p_L.dom) (points p_R.dom)`:
  have hdisj : Disjoint (points p_L.dom) (points p_R.dom) := by
    refine Set.disjoint_left.2 fun z hzL hzR => ?_
    have hdom_eq := N6_6Region.region_eq (N6_6Region.dom_region hpL) (N6_6Region.dom_region hpR)
      (N6_6Region.dom_in hpL) (N6_6Region.dom_in hpR) (N6_6Region.dom_closed hpL) (N6_6Region.dom_closed hpR)
      ⟨pt z, ⟨z, hzL, rfl⟩, ⟨z, hzR, rfl⟩⟩
    have hcl_m1 : realPt (-1) ∈ closure (onSphere p_R.dom) :=
      hdom_eq ▸ N6_6Region.base_closure hpL (hL_base (-1) (by norm_num))
    rcases N6_6Region.closed_cases hpR hcl_m1 with hdom | hbase | ⟨t, ht, htx⟩
    · obtain ⟨w, hwH, hweq⟩ := (N6_6Region.dom_in hpR hdom).1
      rw [OnePoint.coe_injective hweq] at hwH; have h9 := show (0 : ℝ) < Complex.im _ from hwH; simp at h9
    · have hsign := N9_8.mem_physicalRay.1 (hpR.2.2.2.2.2.1 hbase)
      rw [hpR_s, Side.sign] at hsign; linarith
    · exact hreal_not (-1) (by norm_num) ⟨t, ⟨hpR.1.trans ht.1, ht.2.trans hpR.2.2.1⟩, htx⟩
  -- Helper: `z ∈ closure (points p.dom) ↔ pt z ∈ closure (onSphere p.dom)` (since `pt` is an open embedding `ℂ → Sph`!)
  have hcl_iff : ∀ (p : Pocket) (z : ℂ), z ∈ closure (points p.dom) ↔ pt z ∈ closure (onSphere p.dom) := by
    intro p z
    refine ⟨hpt_cl, fun hcl => ?_⟩
    rw [_root_.mem_closure_iff] at hcl ⊢
    intro U hU hzU
    obtain ⟨w, ⟨w', hw'U, rfl⟩, ⟨w'', hw''D, hweq⟩⟩ := hcl (pt '' U) (OnePoint.isOpenMap_coe U hU) ⟨z, hzU, rfl⟩
    exact ⟨w', hw'U, (OnePoint.coe_injective hweq) ▸ hw''D⟩
  -- Helper: `c.finiteTrace ⊆ closure (points p_L.dom)` and `⊆ closure (points p_R.dom)`:
  obtain ⟨hpL0, hpL1, _⟩ := pocket_ends_and_unbounded hc_half hc_int hpL
  obtain ⟨hpR0, hpR1, _⟩ := pocket_ends_and_unbounded hc_half hc_int hpR
  have htr_subL : c.finiteTrace ⊆ closure (points p_L.dom) := by
    rintro z ⟨t, ht, htz⟩
    rw [hcl_iff p_L z, ← htz, N6_6Region.run_mem hpL hc_simp ht, hpL0, hpL1]
    exact ht
  have htr_subR : c.finiteTrace ⊆ closure (points p_R.dom) := by
    rintro z ⟨t, ht, htz⟩
    rw [hcl_iff p_R z, ← htz, N6_6Region.run_mem hpR hc_simp ht, hpR0, hpR1]
    exact ht
  -- 3. `closure (points p_L.dom) ∪ closure (points p_R.dom) = Hbar`:
  have hcl_union : closure (points p_L.dom) ∪ closure (points p_R.dom) = Hbar := by
    refine Subset.antisymm (union_subset
      (closure_minimal (((isComp_sub_dom hpL.2.2.2.1).trans diff_subset).trans H_subset_Hbar) isClosed_Hbar)
      (closure_minimal (((isComp_sub_dom hpR.2.2.2.1).trans diff_subset).trans H_subset_Hbar) isClosed_Hbar)) ?_
    intro z hz
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ z.im from hz) with him0 | him_pos
    · have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
      rcases lt_trichotomy z.re 0 with hneg | h0 | hpos
      · left; obtain ⟨r, hr, hsub⟩ := hpL_far z.re hneg; rw [hz_real]; exact hcl_of_ball hr hsub
      · left; have hz0 : z = 0 := Complex.ext h0 him0.symm
        rw [hz0]; exact htr_subL ⟨0, unitInterval.zero_mem, hc_half.1⟩
      · right; obtain ⟨r, hr, hsub⟩ := hpR_far z.re hpos; rw [hz_real]; exact hcl_of_ball hr hsub
    · by_cases htr : z ∈ c.finiteTrace
      · left; exact htr_subL htr
      · rcases (show z ∈ points p_L.dom ∪ points p_R.dom from hunion ▸ ⟨him_pos, htr⟩) with hL | hR
        · left; exact subset_closure hL
        · right; exact subset_closure hR
  -- 4. `closure (points p_L.dom) ∩ closure (points p_R.dom) = c.finiteTrace`:
  have hcl_inter : closure (points p_L.dom) ∩ closure (points p_R.dom) = c.finiteTrace := by
    refine Subset.antisymm (fun z ⟨hzL, hzR⟩ => ?_) (subset_inter htr_subL htr_subR)
    rcases N6_6Region.closed_cases hpL ((hcl_iff p_L z).1 hzL) with hdomL | hbaseL | ⟨t, ht, htz⟩
    · exfalso
      have hdomR : pt z ∈ onSphere p_R.dom :=
        N6_6Region.dom_closed hpR ⟨(hcl_iff p_R z).1 hzR, N6_6Region.dom_in hpL hdomL⟩
      obtain ⟨w₁, hw₁, heq₁⟩ := hdomL
      obtain ⟨w₂, hw₂, heq₂⟩ := hdomR
      exact Set.disjoint_left.1 hdisj ((OnePoint.coe_injective heq₁) ▸ hw₁) ((OnePoint.coe_injective heq₂) ▸ hw₂)
    · exfalso
      obtain ⟨x, hx_ray, hxz⟩ := hpL.2.2.2.2.2.1 hbaseL
      have hx_neg : x < 0 := by
        rw [hpL_s] at hx_ray
        have h9 : 0 < Side.left.sign * x := hx_ray
        simp [Side.sign] at h9; exact h9
      have hxz' : z = (x : ℂ) := OnePoint.coe_injective hxz.symm
      rw [hxz'] at hzR
      rcases N6_6Region.closed_cases hpR ((hcl_iff p_R (x : ℂ)).1 hzR) with hdomR | hbaseR | ⟨t, ht, htx⟩
      · obtain ⟨w, hwH, hweq⟩ := (N6_6Region.dom_in hpR hdomR).1
        rw [OnePoint.coe_injective hweq] at hwH; have h9 := show (0 : ℝ) < Complex.im _ from hwH; simp at h9
      · have hsign := N9_8.mem_physicalRay.1 (hpR.2.2.2.2.2.1 hbaseR)
        rw [hpR_s, Side.sign] at hsign; linarith
      · exact hreal_not x hx_neg.ne ⟨t, ⟨hpR.1.trans ht.1, ht.2.trans hpR.2.2.1⟩, htx⟩
    · exact ⟨t, ⟨hpL.1.trans ht.1, ht.2.trans hpL.2.2.1⟩, htz⟩
  exact ⟨hunion, hdisj, hL_base, hR_base, hcl_union, hcl_inter⟩

/-! ### 5. Global pocket-gluing straightening homeomorphism `G : ℂ ≃ₜ ℂ` -/

/-- **Global half-plane chord straightening**: for ANY simple interior half-chord `c` with side
pockets `p_L, p_R`, constructs a global plane homeomorphism `G : ℂ ≃ₜ ℂ` such that:
* `G 0 = 0`, `G` preserves `H`, `-H`, `ℝ_{>0}`, `ℝ_{<0}`,
* `G` maps `c(Ico 0 1)` strictly monotonically onto `i ℝ_{≥0}`,
* `G` maps `points p_L.dom` onto `{w ∈ H | w.re < 0}` and `points p_R.dom` onto `{w ∈ H | 0 < w.re}`! -/
theorem exists_global_chord_straightening {c : Curve} {p_L p_R : Pocket}
    (hc_simp : c.Simple) (hc_half : halfChord c) (hc_int : MapsTo c.run (Ioo (0 : ℝ) 1) half)
    (hpL : p_L.ofChord c) (hpL_s : p_L.side = .left)
    (hpL_far : ∀ x : ℝ, x < 0 → ∃ r > 0, Metric.ball (x : ℂ) r ∩ H ⊆ points p_L.dom)
    (hpR : p_R.ofChord c) (hpR_s : p_R.side = .right)
    (hpR_far : ∀ x : ℝ, 0 < x → ∃ r > 0, Metric.ball (x : ℂ) r ∩ H ⊆ points p_R.dom) :
    ∃ G : ℂ ≃ₜ ℂ,
      G 0 = 0 ∧
      (∀ z : ℂ, 0 < z.im → 0 < (G z).im) ∧
      (∀ z : ℂ, z.im < 0 → (G z).im < 0) ∧
      (∀ x : ℝ, 0 < x → 0 < (G (x : ℂ)).re ∧ (G (x : ℂ)).im = 0) ∧
      (∀ x : ℝ, x < 0 → (G (x : ℂ)).re < 0 ∧ (G (x : ℂ)).im = 0) ∧
      (∀ u ∈ Ico (0 : ℝ) 1, (G (value (c.run u))).re = 0 ∧ 0 ≤ (G (value (c.run u))).im) ∧
      StrictMonoOn (fun u => (G (value (c.run u))).im) (Ico 0 1) ∧
      (∀ z ∈ points p_L.dom, (G z).re < 0 ∧ 0 < (G z).im) ∧
      (∀ z ∈ points p_R.dom, 0 < (G z).re ∧ 0 < (G z).im) := by
  obtain ⟨hunion, hdisj, hL_base, hR_base, hcl_union, hcl_inter⟩ :=
    compl_eq_union_side_pockets hc_simp hc_half hc_int hpL hpL_s hpL_far hpR hpR_s hpR_far
  obtain ⟨hpL0, hpL1, _⟩ := pocket_ends_and_unbounded hc_half hc_int hpL
  obtain ⟨hpR0, hpR1, _⟩ := pocket_ends_and_unbounded hc_half hc_int hpR
  let K_L : Set ℂ := closure (points p_L.dom)
  let K_R : Set ℂ := closure (points p_R.dom)
  have hpt_cl : ∀ {p : Pocket} {z : ℂ}, z ∈ closure (points p.dom) → pt z ∈ closure (onSphere p.dom) :=
    fun {p} {z} hz => image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
  have hcl_iff : ∀ (p : Pocket) (z : ℂ), z ∈ closure (points p.dom) ↔ pt z ∈ closure (onSphere p.dom) := by
    intro p z
    refine ⟨hpt_cl, fun hcl => ?_⟩
    rw [_root_.mem_closure_iff] at hcl ⊢
    intro U hU hzU
    obtain ⟨w, ⟨w', hw'U, rfl⟩, ⟨w'', hw''D, hweq⟩⟩ := hcl (pt '' U) (OnePoint.isOpenMap_coe U hU) ⟨z, hzU, rfl⟩
    exact ⟨w', hw'U, (OnePoint.coe_injective hweq) ▸ hw''D⟩
  -- Helper properties of a pocket chart `p` with `p.first = 0, p.last = 1`:
  have hchart_0 : p_L.chart (pt 0) = pt 0 ∧ p_R.chart (pt 0) = pt 0 :=
    ⟨by rw [hpL.2.2.2.2.1.1.2.1, hpL0]; exact hc_half.1,
     by rw [hpR.2.2.2.2.1.1.2.1, hpR0]; exact hc_half.1⟩
  have hchart_pole : p_L.chart pole = pole ∧ p_R.chart pole = pole :=
    ⟨by rw [hpL.2.2.2.2.1.1.2.2, hpL1]; exact hc_half.2.1,
     by rw [hpR.2.2.2.2.1.1.2.2, hpR1]; exact hc_half.2.1⟩
  have hinv_spec : ∀ (p : Pocket), p.ofChord c → p.chart pole = pole →
      ∀ z ∈ closure (points p.dom),
        let w := InverseOn p.chart (closure half) (pt z)
        w ∈ closure half ∧ w ≠ pole ∧ p.chart w = pt z ∧ value w ∈ Hbar := by
    intro p hp hpp z hz
    have hcl : pt z ∈ closure (onSphere p.dom) := hpt_cl hz
    rw [← N6_6Branch.closed_image hp] at hcl
    have hs := Classical.epsilon_spec (show ∃ w, w ∈ closure half ∧ p.chart w = pt z from hcl)
    have hne : InverseOn p.chart (closure half) (pt z) ≠ pole := fun h => by
      have h' := hs.2
      change p.chart (InverseOn p.chart (closure half) (pt z)) = pt z at h'
      rw [h, hpp] at h'
      exact OnePoint.coe_ne_infty z h'.symm
    have hHbar : value (InverseOn p.chart (closure half) (pt z)) ∈ Hbar := by
      cases hw : InverseOn p.chart (closure half) (pt z) with
      | none => exact (hne hw).elim
      | some u =>
        have hu_cl : pt u ∈ closure half := by
          have h := hs.1
          change InverseOn p.chart (closure half) (pt z) ∈ closure half at h
          rw [hw] at h
          exact h
        change 0 ≤ u.im
        by_contra hneg
        have hopen : IsOpen (pt '' {v : ℂ | v.im < 0}) :=
          OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)
        obtain ⟨y, ⟨v, hv, rfl⟩, ⟨v', hv', heq⟩⟩ :=
          mem_closure_iff.1 hu_cl _ hopen ⟨u, not_le.1 hneg, rfl⟩
        have := OnePoint.coe_injective heq
        have h1 : v.im < 0 := hv
        have h2 : 0 < v'.im := hv'
        have h3 : v'.im = v.im := by rw [this]
        linarith
    exact ⟨hs.1, hne, hs.2, hHbar⟩
  have hpt_Hbar : ∀ w : ℂ, w ∈ Hbar → pt w ∈ closure half := fun w hw => by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ w.im from hw) with him0 | him_pos
    · have hw_eq : pt w = realPt w.re := by congr 1; exact Complex.ext rfl (by simp [him0])
      rw [hw_eq]; exact N9_8.realPt_mem_closure_half w.re
    · exact subset_closure ⟨w, him_pos, rfl⟩
  have hchart_fin : ∀ (p : Pocket), p.ofChord c → p.chart pole = pole →
      ∀ w ∈ Hbar, p.chart (pt w) ≠ pole ∧ value (p.chart (pt w)) ∈ closure (points p.dom) := by
    intro p hp hpp w hw
    have hmem : pt w ∈ closure half := hpt_Hbar w hw
    have hne : p.chart (pt w) ≠ pole := fun h =>
      OnePoint.coe_ne_infty w (hp.2.2.2.2.1.2 hmem N4_5.pole_mem_closure_half (h.trans hpp.symm))
    have hcl : p.chart (pt w) ∈ closure (onSphere p.dom) := by
      rw [← N6_6Branch.closed_image hp]; exact ⟨pt w, hmem, rfl⟩
    refine ⟨hne, (hcl_iff p _).2 ?_⟩
    rwa [N74_1Full.pt_value hne]
  -- Define raw maps `G_L : K_L → Q_L`, `H_L : Q_L → K_L`, `G_R0 : K_R → Q_R`, `H_R0 : Q_R → K_R`!
  let G_L : ℂ → ℂ := fun z => sqrtL (value (InverseOn p_L.chart (closure half) (pt z)))
  let H_L : ℂ → ℂ := fun w => value (p_L.chart (pt (-w ^ 2)))
  let G_R0 : ℂ → ℂ := fun z => sqrtR (value (InverseOn p_R.chart (closure half) (pt z)))
  let H_R0 : ℂ → ℂ := fun w => value (p_R.chart (pt (w ^ 2)))
  have hGL_cont : ContinuousOn G_L K_L := by
    intro z hz
    have hsp := hinv_spec p_L hpL hchart_pole.1 z hz
    have hv : ContinuousAt value (InverseOn p_L.chart (closure half) (pt z)) := by
      rw [← N74_1Full.pt_value hsp.2.1]; exact SphereRiemann.continuousAt_value _
    have hptc : Continuous fun u : ℂ => pt u := OnePoint.continuous_coe
    have hi : ContinuousWithinAt (fun u : ℂ => InverseOn p_L.chart (closure half) (pt u)) K_L z :=
      ContinuousWithinAt.comp (f := fun u : ℂ => pt u)
        (N6_6Branch.inverse_continuous hpL (pt z) (hpt_cl hz)) hptc.continuousWithinAt
        (fun u hu => hpt_cl hu)
    have hvi : ContinuousWithinAt (fun u : ℂ => value (InverseOn p_L.chart (closure half) (pt u))) K_L z :=
      hv.comp_continuousWithinAt (f := fun u : ℂ => InverseOn p_L.chart (closure half) (pt u)) hi
    exact ContinuousWithinAt.comp (f := fun u : ℂ => value (InverseOn p_L.chart (closure half) (pt u)))
      (t := Hbar) (continuousOn_sqrtL _ hsp.2.2.2) hvi
      (fun u hu => (hinv_spec p_L hpL hchart_pole.1 u hu).2.2.2)
  have hGR0_cont : ContinuousOn G_R0 K_R := by
    intro z hz
    have hsp := hinv_spec p_R hpR hchart_pole.2 z hz
    have hv : ContinuousAt value (InverseOn p_R.chart (closure half) (pt z)) := by
      rw [← N74_1Full.pt_value hsp.2.1]; exact SphereRiemann.continuousAt_value _
    have hptc : Continuous fun u : ℂ => pt u := OnePoint.continuous_coe
    have hi : ContinuousWithinAt (fun u : ℂ => InverseOn p_R.chart (closure half) (pt u)) K_R z :=
      ContinuousWithinAt.comp (f := fun u : ℂ => pt u)
        (N6_6Branch.inverse_continuous hpR (pt z) (hpt_cl hz)) hptc.continuousWithinAt
        (fun u hu => hpt_cl hu)
    have hvi : ContinuousWithinAt (fun u : ℂ => value (InverseOn p_R.chart (closure half) (pt u))) K_R z :=
      hv.comp_continuousWithinAt (f := fun u : ℂ => InverseOn p_R.chart (closure half) (pt u)) hi
    exact ContinuousWithinAt.comp (f := fun u : ℂ => value (InverseOn p_R.chart (closure half) (pt u)))
      (t := Hbar) (continuousOn_sqrtR _ hsp.2.2.2) hvi
      (fun u hu => (hinv_spec p_R hpR hchart_pole.2 u hu).2.2.2)
  have hHL_cont : ContinuousOn H_L Q_L := by
    intro w hw
    have hsq := neg_sq_mem_Hbar_of_QL hw
    have hfin := hchart_fin p_L hpL hchart_pole.1 (-w ^ 2) hsq
    have hv : ContinuousAt value (p_L.chart (pt (-w ^ 2))) := by
      rw [← N74_1Full.pt_value hfin.1]; exact SphereRiemann.continuousAt_value _
    have hptc : Continuous fun u : ℂ => pt (-u ^ 2) :=
      OnePoint.continuous_coe.comp (by fun_prop : Continuous fun u : ℂ => -u ^ 2)
    have hc : ContinuousWithinAt (fun u : ℂ => p_L.chart (pt (-u ^ 2))) Q_L w :=
      ContinuousWithinAt.comp (f := fun u : ℂ => pt (-u ^ 2)) (t := closure half)
        (hpL.2.2.2.2.1.1.1.2 (pt (-w ^ 2)) (hpt_Hbar _ hsq)) hptc.continuousWithinAt
        (fun u hu => hpt_Hbar _ (neg_sq_mem_Hbar_of_QL hu))
    exact hv.comp_continuousWithinAt (f := fun u : ℂ => p_L.chart (pt (-u ^ 2))) hc
  have hHR0_cont : ContinuousOn H_R0 Q_R := by
    intro w hw
    have hsq := sq_mem_Hbar_of_QR hw
    have hfin := hchart_fin p_R hpR hchart_pole.2 (w ^ 2) hsq
    have hv : ContinuousAt value (p_R.chart (pt (w ^ 2))) := by
      rw [← N74_1Full.pt_value hfin.1]; exact SphereRiemann.continuousAt_value _
    have hptc : Continuous fun u : ℂ => pt (u ^ 2) :=
      OnePoint.continuous_coe.comp (by fun_prop : Continuous fun u : ℂ => u ^ 2)
    have hc : ContinuousWithinAt (fun u : ℂ => p_R.chart (pt (u ^ 2))) Q_R w :=
      ContinuousWithinAt.comp (f := fun u : ℂ => pt (u ^ 2)) (t := closure half)
        (hpR.2.2.2.2.1.1.1.2 (pt (w ^ 2)) (hpt_Hbar _ hsq)) hptc.continuousWithinAt
        (fun u hu => hpt_Hbar _ (sq_mem_Hbar_of_QR hu))
    exact hv.comp_continuousWithinAt (f := fun u : ℂ => p_R.chart (pt (u ^ 2))) hc
  have hHL_GL : ∀ z ∈ K_L, H_L (G_L z) = z := fun z hz => by
    have hsp := hinv_spec p_L hpL hchart_pole.1 z hz
    simp only [H_L, G_L, neg_sq_sqrtL, N74_1Full.pt_value hsp.2.1, hsp.2.2.1]; rfl
  have hGL_HL : ∀ w ∈ Q_L, G_L (H_L w) = w := fun w hw => by
    have hsq := neg_sq_mem_Hbar_of_QL hw
    have hfin := hchart_fin p_L hpL hchart_pole.1 (-w ^ 2) hsq
    simp only [G_L, H_L, N74_1Full.pt_value hfin.1,
      N6_6Branch.inverse_at hpL (hpt_Hbar _ hsq)]
    exact sqrtL_neg_sq_eq hw
  have hHR0_GR0 : ∀ z ∈ K_R, H_R0 (G_R0 z) = z := fun z hz => by
    have hsp := hinv_spec p_R hpR hchart_pole.2 z hz
    simp only [H_R0, G_R0, sq_sqrtR, N74_1Full.pt_value hsp.2.1, hsp.2.2.1]; rfl
  have hGR0_HR0 : ∀ w ∈ Q_R, G_R0 (H_R0 w) = w := fun w hw => by
    have hsq := sq_mem_Hbar_of_QR hw
    have hfin := hchart_fin p_R hpR hchart_pole.2 (w ^ 2) hsq
    simp only [G_R0, H_R0, N74_1Full.pt_value hfin.1,
      N6_6Branch.inverse_at hpR (hpt_Hbar _ hsq)]
    exact sqrtR_sq_eq hw
  -- Chord boundary values: `H_L (I * s) ∈ c.finiteTrace` and `H_R0 (I * r) ∈ c.finiteTrace`,
  -- and conversely `z ∈ c.finiteTrace → (G_L z).re = 0 ∧ 0 ≤ (G_L z).im ∧ (G_R0 z).re = 0 ∧ 0 ≤ (G_R0 z).im`!
  have hHL_im_chord : ∀ s : ℝ, 0 ≤ s → H_L ((s : ℂ) * Complex.I) ∈ c.finiteTrace := fun s hs => by
    rcases eq_or_lt_of_le hs with rfl | hpos
    · simp only [H_L, Complex.ofReal_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, neg_zero, hchart_0.1]
      exact ⟨0, unitInterval.zero_mem, hc_half.1⟩
    · have hneg_sq : -((s : ℂ) * Complex.I) ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]; push_cast; ring
      have hbank : p_L.chart (realPt (s ^ 2)) ∈ bank p_L.chart p_L.side.opp :=
        ⟨realPt (s ^ 2), ⟨s ^ 2, by
          rw [hpL_s]
          show 0 < Side.right.sign * s ^ 2
          rw [show Side.right.sign = 1 from rfl, one_mul]
          positivity, rfl⟩, rfl⟩
      rw [hpL.2.2.2.2.2.2.2.1, Pocket.arc, hpL0, hpL1, N1_1.part_zero_one] at hbank
      obtain ⟨t, ht, hteq⟩ := hbank
      have hfin := hchart_fin p_L hpL hchart_pole.1 ((s ^ 2 : ℝ) : ℂ) (Complex.ofReal_im _).ge
      refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
      change c.run t = pt (value (p_L.chart (pt (-((s : ℂ) * Complex.I) ^ 2))))
      rw [hneg_sq, N74_1Full.pt_value hfin.1]; exact hteq
  have hHR0_im_chord : ∀ r : ℝ, 0 ≤ r → H_R0 ((r : ℂ) * Complex.I) ∈ c.finiteTrace := fun r hr => by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · simp only [H_R0, Complex.ofReal_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, hchart_0.2]
      exact ⟨0, unitInterval.zero_mem, hc_half.1⟩
    · have hsq : ((r : ℂ) * Complex.I) ^ 2 = ((-(r ^ 2) : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]; push_cast; ring
      have hbank : p_R.chart (realPt (-(r ^ 2))) ∈ bank p_R.chart p_R.side.opp :=
        ⟨realPt (-(r ^ 2)), ⟨-(r ^ 2), by
          rw [hpR_s]
          show 0 < Side.left.sign * -(r ^ 2)
          rw [show Side.left.sign = -1 from rfl]
          linarith [sq_pos_of_pos hpos], rfl⟩, rfl⟩
      rw [hpR.2.2.2.2.2.2.2.1, Pocket.arc, hpR0, hpR1, N1_1.part_zero_one] at hbank
      obtain ⟨t, ht, hteq⟩ := hbank
      have hfin := hchart_fin p_R hpR hchart_pole.2 ((-(r ^ 2) : ℝ) : ℂ) (Complex.ofReal_im _).ge
      refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
      change c.run t = pt (value (p_R.chart (pt (((r : ℂ) * Complex.I) ^ 2))))
      rw [hsq, N74_1Full.pt_value hfin.1]; exact hteq
  have hchord_im_axis : ∀ z ∈ c.finiteTrace,
      (G_L z).re = 0 ∧ 0 ≤ (G_L z).im ∧ (G_R0 z).re = 0 ∧ 0 ≤ (G_R0 z).im := by
    rintro z ⟨t, ht, htz⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · have hz0 : z = 0 := OnePoint.coe_injective (htz.symm.trans hc_half.1)
      subst hz0
      have hL0 : G_L 0 = 0 := by
        show sqrtL (value (InverseOn p_L.chart (closure half) (pt 0))) = 0
        rw [← hchart_0.1, N6_6Branch.inverse_at hpL N6_6.pt_zero_mem_closure_half]
        exact sqrtL_zero
      have hR0 : G_R0 0 = 0 := by
        show sqrtR (value (InverseOn p_R.chart (closure half) (pt 0))) = 0
        rw [← hchart_0.2, N6_6Branch.inverse_at hpR N6_6.pt_zero_mem_closure_half]
        exact sqrtR_zero
      simp [hL0, hR0]
    · have hlt1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => by
        rw [h1] at htz
        exact OnePoint.coe_ne_infty z (htz.symm.trans hc_half.2.1)
      have hopen : pt z ∈ c.openTrace := ⟨t, ⟨hpos, hlt1⟩, htz⟩
      have hbankL : pt z ∈ bank p_L.chart p_L.side.opp := by
        rwa [hpL.2.2.2.2.2.2.2.1, Pocket.arc, hpL0, hpL1, N1_1.part_zero_one]
      have hbankR : pt z ∈ bank p_R.chart p_R.side.opp := by
        rwa [hpR.2.2.2.2.2.2.2.1, Pocket.arc, hpR0, hpR1, N1_1.part_zero_one]
      obtain ⟨_, ⟨xL, hxL, rfl⟩, hLx⟩ := hbankL
      obtain ⟨_, ⟨xR, hxR, rfl⟩, hRx⟩ := hbankR
      have hxL_pos : 0 < xL := by
        rw [hpL_s] at hxL; simpa [Side.ray, Side.sign, Side.opp] using hxL
      have hxR_neg : xR < 0 := by
        rw [hpR_s] at hxR; simpa [Side.ray, Side.sign, Side.opp] using hxR
      have hGLz : G_L z = (Real.sqrt xL : ℂ) * Complex.I := by
        simp only [G_L, ← hLx, N6_6Branch.inverse_at hpL (N9_8.realPt_mem_closure_half xL)]
        exact sqrtL_ofReal_nonneg hxL_pos.le
      have hGR0z : G_R0 z = (Real.sqrt (-xR) : ℂ) * Complex.I := by
        simp only [G_R0, ← hRx, N6_6Branch.inverse_at hpR (N9_8.realPt_mem_closure_half xR)]
        exact sqrtR_ofReal_nonpos hxR_neg.le
      simp [hGLz, hGR0z, Real.sqrt_nonneg]
  -- Define boundary transition `ρ, ρ_inv : ℝ → ℝ` on `[0, ∞)`!
  let ρ : ℝ → ℝ := fun r => (G_L (H_R0 ((r : ℂ) * Complex.I))).im
  let ρ_inv : ℝ → ℝ := fun s => (G_R0 (H_L ((s : ℂ) * Complex.I))).im
  have hGL_HR0_eq : ∀ r : ℝ, 0 ≤ r → G_L (H_R0 ((r : ℂ) * Complex.I)) = (ρ r : ℂ) * Complex.I := fun r hr => by
    have hc := hchord_im_axis _ (hHR0_im_chord r hr)
    exact Complex.ext (by simp [hc.1]) (by simp [ρ])
  have hGR0_HL_eq : ∀ s : ℝ, 0 ≤ s → G_R0 (H_L ((s : ℂ) * Complex.I)) = (ρ_inv s : ℂ) * Complex.I := fun s hs => by
    have hc := hchord_im_axis _ (hHL_im_chord s hs)
    exact Complex.ext (by simp [hc.2.2.1]) (by simp [ρ_inv])
  have hρ_nn : ∀ r ≥ 0, 0 ≤ ρ r := fun r hr => (hchord_im_axis _ (hHR0_im_chord r hr)).2.1
  have hρinv_nn : ∀ s ≥ 0, 0 ≤ ρ_inv s := fun s hs => (hchord_im_axis _ (hHL_im_chord s hs)).2.2.2
  have hρ0 : ρ 0 = 0 := by
    have hH0 : H_R0 0 = 0 := by simp [H_R0, hchart_0.2] <;> rfl
    have hG0 : G_L 0 = 0 := by
      show sqrtL (value (InverseOn p_L.chart (closure half) (pt 0))) = 0
      rw [← hchart_0.1, N6_6Branch.inverse_at hpL N6_6.pt_zero_mem_closure_half]
      exact sqrtL_zero
    simp [ρ, hH0, hG0]
  have hρinv0 : ρ_inv 0 = 0 := by
    have hH0 : H_L 0 = 0 := by simp [H_L, hchart_0.1] <;> rfl
    have hG0 : G_R0 0 = 0 := by
      show sqrtR (value (InverseOn p_R.chart (closure half) (pt 0))) = 0
      rw [← hchart_0.2, N6_6Branch.inverse_at hpR N6_6.pt_zero_mem_closure_half]
      exact sqrtR_zero
    simp [ρ_inv, hH0, hG0]
  have hρ_left : ∀ r ≥ 0, ρ_inv (ρ r) = r := fun r hr => by
    have hz : H_R0 ((r : ℂ) * Complex.I) ∈ K_L := (hcl_inter ▸ hHR0_im_chord r hr).1
    have h1 : ((ρ_inv (ρ r) : ℂ) * Complex.I) = (r : ℂ) * Complex.I := by
      rw [← hGR0_HL_eq (ρ r) (hρ_nn r hr), ← hGL_HR0_eq r hr, hHL_GL _ hz,
        hGR0_HR0 _ ⟨by simp, by simp [hr]⟩]
    have h2 := congrArg Complex.im h1; simpa using h2
  have hρ_right : ∀ s ≥ 0, ρ (ρ_inv s) = s := fun s hs => by
    have hz : H_L ((s : ℂ) * Complex.I) ∈ K_R := (hcl_inter ▸ hHL_im_chord s hs).2
    have h1 : ((ρ (ρ_inv s) : ℂ) * Complex.I) = (s : ℂ) * Complex.I := by
      rw [← hGL_HR0_eq (ρ_inv s) (hρinv_nn s hs), ← hGR0_HL_eq s hs, hHR0_GR0 _ hz,
        hGL_HL _ ⟨by simp, by simp [hs]⟩]
    have h2 := congrArg Complex.im h1; simpa using h2
  have hρ_pos : ∀ r > 0, 0 < ρ r := fun r hr =>
    lt_of_le_of_ne (hρ_nn r hr.le) fun h0 => hr.ne (by have := hρ_left r hr.le; rw [← h0, hρinv0] at this; exact this)
  have hρinv_pos : ∀ s > 0, 0 < ρ_inv s := fun s hs =>
    lt_of_le_of_ne (hρinv_nn s hs.le) fun h0 => hs.ne (by have := hρ_right s hs.le; rw [← h0, hρ0] at this; exact this)
  have hρ_cont : ContinuousOn ρ (Ici 0) :=
    Complex.continuous_im.comp_continuousOn
      ((hGL_cont.comp (hHR0_cont.comp (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * Complex.I).continuousOn
        fun r hr => ⟨by simp, by simpa using (show (0 : ℝ) ≤ r from hr)⟩)
        fun r hr => (hcl_inter ▸ hHR0_im_chord r hr).1))
  have hρinv_cont : ContinuousOn ρ_inv (Ici 0) :=
    Complex.continuous_im.comp_continuousOn
      ((hGR0_cont.comp (hHL_cont.comp (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * Complex.I).continuousOn
        fun s hs => ⟨by simp, by simpa using (show (0 : ℝ) ≤ s from hs)⟩)
        fun s hs => (hcl_inter ▸ hHL_im_chord s hs).2))
  -- Define matched right-side homeomorphism `G_R = Φ_ρ ∘ G_R0` and `H_R = H_R0 ∘ Φ_{ρ_inv}`!
  let G_R : ℂ → ℂ := fun z => radialScale ρ (G_R0 z)
  let H_R : ℂ → ℂ := fun w => H_R0 (radialScale ρ_inv w)
  have hΦ_QR : ∀ {f : ℝ → ℝ}, (∀ r ≥ 0, 0 ≤ f r) → ∀ w ∈ Q_R, radialScale f w ∈ Q_R := fun {f} hf w hw => by
    by_cases hw0 : w = 0
    · subst hw0; simp [radialScale, Q_R]
    · simp only [radialScale, if_neg hw0]
      have hfac : 0 ≤ f ‖w‖ / ‖w‖ := div_nonneg (hf ‖w‖ (norm_nonneg w)) (norm_nonneg w)
      exact ⟨by simp; exact mul_nonneg hfac hw.1, by simp; exact mul_nonneg hfac hw.2⟩
  have hGR_cont : ContinuousOn G_R K_R :=
    (continuous_radialScale hρ_cont hρ0 hρ_nn).comp_continuousOn hGR0_cont
  have hHR_cont : ContinuousOn H_R Q_R :=
    hHR0_cont.comp (continuous_radialScale hρinv_cont hρinv0 hρinv_nn).continuousOn (hΦ_QR hρinv_nn)
  have hHR_GR : ∀ z ∈ K_R, H_R (G_R z) = z := fun z hz => by
    simp only [H_R, G_R, radialScale_comp hρ0 hρ_pos hρinv0 hρinv_nn hρ_left, hHR0_GR0 z hz]
  have hGR_HR : ∀ w ∈ Q_R, G_R (H_R w) = w := fun w hw => by
    simp only [G_R, H_R, hGR0_HR0 _ (hΦ_QR hρinv_nn w hw),
      radialScale_comp hρinv0 hρinv_pos hρ0 hρ_nn hρ_right]
  -- Exact agreement on `K_L ∩ K_R = c.finiteTrace` AND `Q_L ∩ Q_R = i ℝ_{≥0}`!
  have hG_agree : EqOn G_L G_R (K_L ∩ K_R) := fun z hz => by
    have htr : z ∈ c.finiteTrace := hcl_inter ▸ hz
    have hc := hchord_im_axis z htr
    let r := (G_R0 z).im
    have hr : 0 ≤ r := hc.2.2.2
    have hGR0_eq : G_R0 z = (r : ℂ) * Complex.I := Complex.ext (by simp [hc.2.2.1]) (by simp [r])
    have hz_eq : H_R0 ((r : ℂ) * Complex.I) = z := by rw [← hGR0_eq]; exact hHR0_GR0 z hz.2
    have hrad : radialScale ρ ((r : ℂ) * Complex.I) = (ρ r : ℂ) * Complex.I := by
      rcases eq_or_lt_of_le hr with hr0 | hrpos
      · rw [← hr0]; simp [radialScale, hρ0]
      · have hne : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hrpos.ne') Complex.I_ne_zero
        have hn : ‖(r : ℂ) * Complex.I‖ = r := by
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hr]
        simp only [radialScale, if_neg hne, hn]
        rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hrpos.ne']
    change G_L z = radialScale ρ (G_R0 z)
    rw [hGR0_eq, hrad, ← hGL_HR0_eq r hr, hz_eq]
  have hH_agree : EqOn H_L H_R (Q_L ∩ Q_R) := fun w ⟨hwL, hwR⟩ => by
    have hre0 : w.re = 0 := le_antisymm hwL.1 hwR.1
    let s := w.im
    have hs : 0 ≤ s := hwL.2
    have hw_eq : w = (s : ℂ) * Complex.I := Complex.ext (by simp [hre0]) (by simp [s])
    have hrad : radialScale ρ_inv ((s : ℂ) * Complex.I) = (ρ_inv s : ℂ) * Complex.I := by
      rcases eq_or_lt_of_le hs with hs0 | hspos
      · rw [← hs0]; simp [radialScale, hρinv0]
      · have hne : (s : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hspos.ne') Complex.I_ne_zero
        have hn : ‖(s : ℂ) * Complex.I‖ = s := by
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hs]
        simp only [radialScale, if_neg hne, hn]
        rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hspos.ne']
    change H_L w = H_R0 (radialScale ρ_inv w)
    rw [hw_eq, hrad, ← hGR0_HL_eq s hs]
    exact (hHR0_GR0 _ (hcl_inter ▸ hHL_im_chord s hs).2).symm
  -- Glue on `Hbar = K_L ∪ K_R` and `Hbar = Q_L ∪ Q_R`!
  let G_H : ℂ → ℂ := fun z => if z ∈ K_L then G_L z else G_R z
  let H_H : ℂ → ℂ := fun w => if w ∈ Q_L then H_L w else H_R w
  have hQL_closed : IsClosed Q_L :=
    (isClosed_le Complex.continuous_re continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have hQR_closed : IsClosed Q_R :=
    (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le continuous_const Complex.continuous_im)
  have hQ_union : Q_L ∪ Q_R = Hbar := by
    ext w; simp only [mem_union, Q_L, Q_R, Hbar, mem_setOf_eq]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h; rcases le_total w.re 0 with hre | hre; exact Or.inl ⟨hre, h⟩; exact Or.inr ⟨hre, h⟩
  have hGH_cont : ContinuousOn G_H Hbar :=
    hcl_union ▸ continuousOn_piecewise_closed isClosed_closure isClosed_closure hGL_cont hGR_cont hG_agree
  have hHH_cont : ContinuousOn H_H Hbar :=
    hQ_union ▸ continuousOn_piecewise_closed hQL_closed hQR_closed hHL_cont hHR_cont hH_agree
  have hGH_mem_Hbar : ∀ z ∈ Hbar, G_H z ∈ Hbar := fun z hz => by
    by_cases hzL : z ∈ K_L
    · rw [show G_H z = G_L z from if_pos hzL]
      exact (sqrtL_mem_QL (hinv_spec p_L hpL hchart_pole.1 z hzL).2.2.2).2
    · have hzR : z ∈ K_R := (hcl_union ▸ hz).resolve_left hzL
      rw [show G_H z = G_R z from if_neg hzL]
      exact (hΦ_QR hρ_nn _ (sqrtR_mem_QR (hinv_spec p_R hpR hchart_pole.2 z hzR).2.2.2)).2
  have hHH_mem_Hbar : ∀ w ∈ Hbar, H_H w ∈ Hbar := fun w hw => by
    by_cases hwL : w ∈ Q_L
    · rw [show H_H w = H_L w from if_pos hwL]
      have hKL : H_L w ∈ K_L := (hchart_fin p_L hpL hchart_pole.1 _ (neg_sq_mem_Hbar_of_QL hwL)).2
      exact hcl_union ▸ Or.inl hKL
    · have hwR : w ∈ Q_R := (hQ_union ▸ hw).resolve_left hwL
      rw [show H_H w = H_R w from if_neg hwL]
      have hKR : H_R w ∈ K_R := (hchart_fin p_R hpR hchart_pole.2 _ (sq_mem_Hbar_of_QR (hΦ_QR hρinv_nn w hwR))).2
      exact hcl_union ▸ Or.inr hKR
  have hHH_GH : ∀ z ∈ Hbar, H_H (G_H z) = z := fun z hz => by
    by_cases hzL : z ∈ K_L
    · have hG : G_H z = G_L z := if_pos hzL
      have hQL : G_L z ∈ Q_L := sqrtL_mem_QL (hinv_spec p_L hpL hchart_pole.1 z hzL).2.2.2
      rw [hG, show H_H (G_L z) = H_L (G_L z) from if_pos hQL, hHL_GL z hzL]
    · have hzR : z ∈ K_R := (hcl_union ▸ hz).resolve_left hzL
      have hG : G_H z = G_R z := if_neg hzL
      have hQR : G_R z ∈ Q_R := hΦ_QR hρ_nn _ (sqrtR_mem_QR (hinv_spec p_R hpR hchart_pole.2 z hzR).2.2.2)
      rw [hG]
      by_cases hQL : G_R z ∈ Q_L
      · rw [show H_H (G_R z) = H_L (G_R z) from if_pos hQL, hH_agree ⟨hQL, hQR⟩, hHR_GR z hzR]
      · rw [show H_H (G_R z) = H_R (G_R z) from if_neg hQL, hHR_GR z hzR]
  have hGH_HH : ∀ w ∈ Hbar, G_H (H_H w) = w := fun w hw => by
    by_cases hwL : w ∈ Q_L
    · have hH : H_H w = H_L w := if_pos hwL
      have hKL : H_L w ∈ K_L := (hchart_fin p_L hpL hchart_pole.1 _ (neg_sq_mem_Hbar_of_QL hwL)).2
      rw [hH, show G_H (H_L w) = G_L (H_L w) from if_pos hKL, hGL_HL w hwL]
    · have hwR : w ∈ Q_R := (hQ_union ▸ hw).resolve_left hwL
      have hH : H_H w = H_R w := if_neg hwL
      have hKR : H_R w ∈ K_R := (hchart_fin p_R hpR hchart_pole.2 _ (sq_mem_Hbar_of_QR (hΦ_QR hρinv_nn w hwR))).2
      rw [hH]
      by_cases hKL : H_R w ∈ K_L
      · rw [show G_H (H_R w) = G_L (H_R w) from if_pos hKL, hG_agree ⟨hKL, hKR⟩, hGR_HR w hwR]
      · rw [show G_H (H_R w) = G_R (H_R w) from if_neg hKL, hGR_HR w hwR]
  -- Boundary signs on `ℝ`:
  have hGH0 : G_H 0 = 0 := by
    have h0L : (0 : ℂ) ∈ K_L := by
      have h : (0 : ℂ) ∈ c.finiteTrace := ⟨0, unitInterval.zero_mem, hc_half.1⟩
      rw [← hcl_inter] at h
      exact h.1
    rw [show G_H 0 = G_L 0 from if_pos h0L]
    show sqrtL (value (InverseOn p_L.chart (closure half) (pt 0))) = 0
    rw [← hchart_0.1, N6_6Branch.inverse_at hpL N6_6.pt_zero_mem_closure_half]
    exact sqrtL_zero
  have hGH_neg : ∀ x : ℝ, x < 0 → (G_H (x : ℂ)).re < 0 ∧ (G_H (x : ℂ)).im = 0 := fun x hx => by
    have hxb : realPt x ∈ p_L.base := hL_base x hx
    have hxL : (x : ℂ) ∈ K_L := (hcl_iff p_L (x : ℂ)).2 (N6_6Region.base_closure hpL hxb)
    rw [show G_H (x : ℂ) = G_L (x : ℂ) from if_pos hxL]
    obtain ⟨_, ⟨u, hu, rfl⟩, hux⟩ := hxb
    have hu_neg : u < 0 := by
        rw [hpL_s] at hu; simpa [Side.ray, Side.sign, Side.opp] using hu
    have hGLx : G_L (x : ℂ) = -(Real.sqrt (-u) : ℂ) := by
      show sqrtL (value (InverseOn p_L.chart (closure half) (pt (x : ℂ)))) = _
      rw [show pt (x : ℂ) = p_L.chart (realPt u) from hux.symm,
        N6_6Branch.inverse_at hpL (N9_8.realPt_mem_closure_half u)]
      exact sqrtL_ofReal_nonpos hu_neg.le
    rw [hGLx]
    refine ⟨?_, by simp⟩
    rw [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
    exact Real.sqrt_pos.2 (neg_pos.2 hu_neg)
  have hGH_pos : ∀ x : ℝ, 0 < x → 0 < (G_H (x : ℂ)).re ∧ (G_H (x : ℂ)).im = 0 := fun x hx => by
    have hxb : realPt x ∈ p_R.base := hR_base x hx
    have hxR : (x : ℂ) ∈ K_R := (hcl_iff p_R (x : ℂ)).2 (N6_6Region.base_closure hpR hxb)
    have hnotL : (x : ℂ) ∉ K_L := fun hL => by
      have htr : (x : ℂ) ∈ c.finiteTrace := hcl_inter ▸ ⟨hL, hxR⟩
      exact Set.disjoint_left.1 hpR.2.2.2.2.2.2.1 hxb htr
    rw [show G_H (x : ℂ) = G_R (x : ℂ) from if_neg hnotL]
    obtain ⟨_, ⟨u, hu, rfl⟩, hux⟩ := hxb
    have hu_pos : 0 < u := by
        rw [hpR_s] at hu; simpa [Side.ray, Side.sign, Side.opp] using hu
    have hGR0x : G_R0 (x : ℂ) = (Real.sqrt u : ℂ) := by
      show sqrtR (value (InverseOn p_R.chart (closure half) (pt (x : ℂ)))) = _
      rw [show pt (x : ℂ) = p_R.chart (realPt u) from hux.symm,
        N6_6Branch.inverse_at hpR (N9_8.realPt_mem_closure_half u)]
      exact sqrtR_ofReal_nonneg hu_pos.le
    have hne : (Real.sqrt u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hu_pos).ne'
    have hGRx : G_R (x : ℂ) = (ρ (Real.sqrt u) : ℂ) := by
      simp only [G_R, hGR0x, radialScale, if_neg hne, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg u), ← Complex.ofReal_mul,
        div_mul_cancel₀ _ (Real.sqrt_pos.2 hu_pos).ne']
    rw [hGRx]; exact ⟨by simp; exact hρ_pos _ (Real.sqrt_pos.2 hu_pos), by simp⟩
  have hGH_real : ∀ x : ℝ, (G_H (x : ℂ)).im = 0 := fun x => by
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact (hGH_neg x h).2
    · rw [Complex.ofReal_zero, hGH0, Complex.zero_im]
    · exact (hGH_pos x h).2
  have hHH_real : ∀ x : ℝ, (H_H (x : ℂ)).im = 0 := fun x => by
    have hx_mem : (x : ℂ) ∈ Hbar := by change (0 : ℝ) ≤ ((x : ℂ)).im; simp
    have hH_mem := hHH_mem_Hbar (x : ℂ) hx_mem
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (H_H (x : ℂ)).im from hH_mem) with him0 | him_pos
    · exact him0.symm
    · exfalso
      -- If `H_H x ∈ H`, then `G_H (H_H x) = x` would have `im > 0`, contradiction!
      have hG_im : 0 < (G_H (H_H (x : ℂ))).im := by
        by_cases htr : H_H (x : ℂ) ∈ c.finiteTrace
        · have hne0 : H_H (x : ℂ) ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at him_pos; exact lt_irrefl 0 him_pos
          have hL : H_H (x : ℂ) ∈ K_L := (hcl_inter ▸ htr).1
          rw [show G_H (H_H (x : ℂ)) = G_L (H_H (x : ℂ)) from if_pos hL]
          have hc := hchord_im_axis _ htr
          refine lt_of_le_of_ne hc.2.1 fun h0 => hne0 ?_
          have hG0 : G_L (H_H (x : ℂ)) = 0 := Complex.ext hc.1 h0.symm
          rw [← hHL_GL _ hL, hG0]; simp [H_L, hchart_0.1] <;> rfl
        · rcases hunion.subset (show H_H (x : ℂ) ∈ H \ c.finiteTrace from ⟨him_pos, htr⟩) with hzL | hzR
          · rw [show G_H (H_H (x : ℂ)) = G_L (H_H (x : ℂ)) from if_pos (subset_closure hzL)]
            have hinvH : value (InverseOn p_L.chart (closure half) (pt (H_H (x : ℂ)))) ∈ H := by
              have h1 : pt (H_H (x : ℂ)) ∈ onSphere p_L.dom := ⟨_, hzL, rfl⟩
              rw [← N9_8.image_half hpL] at h1
              obtain ⟨_, ⟨u, huH, rfl⟩, hu_eq⟩ := h1
              rw [← hu_eq, N6_6Branch.inverse_at hpL (subset_closure ⟨u, huH, rfl⟩)]; exact huH
            exact (sqrtL_open_H hinvH).2
          · have hnotL : H_H (x : ℂ) ∉ K_L := fun hL => by
              have htr' : H_H (x : ℂ) ∈ c.finiteTrace := by
                rw [← hcl_inter]; exact ⟨hL, subset_closure hzR⟩
              exact htr htr'
            rw [show G_H (H_H (x : ℂ)) = G_R (H_H (x : ℂ)) from if_neg hnotL]
            have hinvH : value (InverseOn p_R.chart (closure half) (pt (H_H (x : ℂ)))) ∈ H := by
              have h1 : pt (H_H (x : ℂ)) ∈ onSphere p_R.dom := ⟨_, hzR, rfl⟩
              rw [← N9_8.image_half hpR] at h1
              obtain ⟨_, ⟨u, huH, rfl⟩, hu_eq⟩ := h1
              rw [← hu_eq, N6_6Branch.inverse_at hpR (subset_closure ⟨u, huH, rfl⟩)]; exact huH
            have h0 := sqrtR_open_H hinvH
            have hne : G_R0 (H_H (x : ℂ)) ≠ 0 := fun h => by
              have h1 := h0.2
              change 0 < (G_R0 (H_H (x : ℂ))).im at h1
              rw [h, Complex.zero_im] at h1
              exact lt_irrefl 0 h1
            simp only [G_R, radialScale, if_neg hne, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            exact mul_pos (div_pos (hρ_pos _ (norm_pos_iff.2 hne)) (norm_pos_iff.2 hne)) h0.2
      rw [hGH_HH (x : ℂ) hx_mem] at hG_im; simp at hG_im
  -- Reflect across `ℝ` to build `G : ℂ ≃ₜ ℂ`!
  let G_fn : ℂ → ℂ := fun z => if z ∈ Hbar then G_H z else star (G_H (star z))
  let H_fn : ℂ → ℂ := fun w => if w ∈ Hbar then H_H w else star (H_H (star w))
  let HbarNeg : Set ℂ := {z : ℂ | z.im ≤ 0}
  have hHneg_closed : IsClosed HbarNeg := isClosed_le Complex.continuous_im continuous_const
  have huniv_H : Hbar ∪ HbarNeg = univ := by
    ext z; simp only [mem_union, Hbar, HbarNeg, mem_setOf_eq, mem_univ, iff_true]; exact le_total 0 z.im
  have hG_cont : Continuous G_fn := by
    rw [← continuousOn_univ, ← huniv_H]
    refine continuousOn_piecewise_closed isClosed_Hbar hHneg_closed hGH_cont ?_ ?_
    · exact Complex.continuous_conj.comp_continuousOn
        (hGH_cont.comp Complex.continuous_conj.continuousOn fun z hz => by
          change 0 ≤ (starRingEnd ℂ z).im
          rw [Complex.conj_im]
          have : z.im ≤ 0 := hz
          linarith)
    · intro z ⟨hz1, hz2⟩
      have him0 : z.im = 0 := le_antisymm hz2 hz1
      have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hz_real, Complex.star_def]
      beta_reduce
      rw [Complex.conj_ofReal]
      exact (Complex.conj_eq_iff_im.2 (hGH_real z.re)).symm
  have hH_cont : Continuous H_fn := by
    rw [← continuousOn_univ, ← huniv_H]
    refine continuousOn_piecewise_closed isClosed_Hbar hHneg_closed hHH_cont ?_ ?_
    · exact Complex.continuous_conj.comp_continuousOn
        (hHH_cont.comp Complex.continuous_conj.continuousOn fun w hw => by
          change 0 ≤ (starRingEnd ℂ w).im
          rw [Complex.conj_im]
          have : w.im ≤ 0 := hw
          linarith)
    · intro w ⟨hw1, hw2⟩
      have him0 : w.im = 0 := le_antisymm hw2 hw1
      have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hw_real, Complex.star_def]
      beta_reduce
      rw [Complex.conj_ofReal]
      exact (Complex.conj_eq_iff_im.2 (hHH_real w.re)).symm
  have hHG : Function.LeftInverse H_fn G_fn := fun z => by
    by_cases hz : z ∈ Hbar
    · rw [show G_fn z = G_H z from if_pos hz, show H_fn (G_H z) = H_H (G_H z) from if_pos (hGH_mem_Hbar z hz),
        hHH_GH z hz]
    · have hsz : star z ∈ Hbar := by
        change 0 ≤ (starRingEnd ℂ z).im
        rw [Complex.conj_im]
        have : ¬ (0 : ℝ) ≤ z.im := hz
        linarith [not_le.1 this]
      rw [show G_fn z = star (G_H (star z)) from if_neg hz]
      by_cases hmem : star (G_H (star z)) ∈ Hbar
      · have him0 : (G_H (star z)).im = 0 := le_antisymm (by
          have h : 0 ≤ (starRingEnd ℂ (G_H (star z))).im := hmem
          rw [Complex.conj_im] at h
          linarith)
          (hGH_mem_Hbar _ hsz)
        have hst : star (G_H (star z)) = G_H (star z) := Complex.conj_eq_iff_im.2 him0
        rw [show H_fn (star (G_H (star z))) = H_H (star (G_H (star z))) from if_pos hmem,
          hst, hHH_GH _ hsz]
        have him_sz : (star z).im = 0 := by
          have := hHH_real (G_H (star z)).re
          have hgr : G_H (star z) = ((G_H (star z)).re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact him0)
          rw [← hgr, hHH_GH _ hsz] at this; exact this
        exact Complex.conj_eq_iff_im.2 (by simp at him_sz; linarith)
      · rw [show H_fn (star (G_H (star z))) = star (H_H (star (star (G_H (star z))))) from if_neg hmem,
          star_star, hHH_GH _ hsz, star_star]
  have hGH : Function.RightInverse H_fn G_fn := fun w => by
    by_cases hw : w ∈ Hbar
    · rw [show H_fn w = H_H w from if_pos hw, show G_fn (H_H w) = G_H (H_H w) from if_pos (hHH_mem_Hbar w hw),
        hGH_HH w hw]
    · have hsw : star w ∈ Hbar := by
        change 0 ≤ (starRingEnd ℂ w).im
        rw [Complex.conj_im]
        have : ¬ (0 : ℝ) ≤ w.im := hw
        linarith [not_le.1 this]
      rw [show H_fn w = star (H_H (star w)) from if_neg hw]
      by_cases hmem : star (H_H (star w)) ∈ Hbar
      · have him0 : (H_H (star w)).im = 0 := le_antisymm (by
          have h : 0 ≤ (starRingEnd ℂ (H_H (star w))).im := hmem
          rw [Complex.conj_im] at h
          linarith)
          (hHH_mem_Hbar _ hsw)
        have hst : star (H_H (star w)) = H_H (star w) := Complex.conj_eq_iff_im.2 him0
        rw [show G_fn (star (H_H (star w))) = G_H (star (H_H (star w))) from if_pos hmem,
          hst, hGH_HH _ hsw]
        have him_sw : (star w).im = 0 := by
          have := hGH_real (H_H (star w)).re
          have hhr : H_H (star w) = ((H_H (star w)).re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact him0)
          rw [← hhr, hGH_HH _ hsw] at this; exact this
        exact Complex.conj_eq_iff_im.2 (by simp at him_sw; linarith)
      · rw [show G_fn (star (H_H (star w))) = star (G_H (star (star (H_H (star w))))) from if_neg hmem,
          star_star, hGH_HH _ hsw, star_star]
  let G : ℂ ≃ₜ ℂ :=
    { toFun := G_fn
      invFun := H_fn
      left_inv := hHG
      right_inv := hGH
      continuous_toFun := hG_cont
      continuous_invFun := hH_cont }
  -- Verify all properties of `G`!
  have hG_pL : ∀ z ∈ points p_L.dom, (G z).re < 0 ∧ 0 < (G z).im := fun z hz => by
    have hzH : z ∈ Hbar := H_subset_Hbar ((isComp_sub_dom hpL.2.2.2.1) hz).1
    change (G_fn z).re < 0 ∧ 0 < (G_fn z).im
    rw [show G_fn z = G_H z from if_pos hzH, show G_H z = G_L z from if_pos (show z ∈ K_L from subset_closure hz)]
    have hinvH : value (InverseOn p_L.chart (closure half) (pt z)) ∈ H := by
      have h1 : pt z ∈ onSphere p_L.dom := ⟨z, hz, rfl⟩
      rw [← N9_8.image_half hpL] at h1
      obtain ⟨_, ⟨u, huH, rfl⟩, hu_eq⟩ := h1
      rw [← hu_eq, N6_6Branch.inverse_at hpL (subset_closure ⟨u, huH, rfl⟩)]; exact huH
    exact sqrtL_open_H hinvH
  have hG_pR : ∀ z ∈ points p_R.dom, 0 < (G z).re ∧ 0 < (G z).im := fun z hz => by
    have hzH : z ∈ Hbar := H_subset_Hbar ((isComp_sub_dom hpR.2.2.2.1) hz).1
    have hnotL : z ∉ K_L := fun hL =>
      ((isComp_sub_dom hpR.2.2.2.1) hz).2 (hcl_inter ▸ ⟨hL, subset_closure hz⟩)
    change 0 < (G_fn z).re ∧ 0 < (G_fn z).im
    rw [show G_fn z = G_R z from by simp [G_fn, G_H, hzH, hnotL]]
    have hinvH : value (InverseOn p_R.chart (closure half) (pt z)) ∈ H := by
      have h1 : pt z ∈ onSphere p_R.dom := ⟨z, hz, rfl⟩
      rw [← N9_8.image_half hpR] at h1
      obtain ⟨_, ⟨u, huH, rfl⟩, hu_eq⟩ := h1
      rw [← hu_eq, N6_6Branch.inverse_at hpR (subset_closure ⟨u, huH, rfl⟩)]; exact huH
    have h0 := sqrtR_open_H hinvH
    have hne : G_R0 z ≠ 0 := fun h => by
      have h1 := h0.2
      change 0 < (G_R0 z).im at h1
      rw [h, Complex.zero_im] at h1
      exact lt_irrefl 0 h1
    simp only [G_R, radialScale, if_neg hne, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hfac : 0 < ρ ‖G_R0 z‖ / ‖G_R0 z‖ := div_pos (hρ_pos _ (norm_pos_iff.2 hne)) (norm_pos_iff.2 hne)
    exact ⟨mul_pos hfac h0.1, mul_pos hfac h0.2⟩
  have hG_H : ∀ z : ℂ, 0 < z.im → 0 < (G z).im := fun z hz => by
    by_cases htr : z ∈ c.finiteTrace
    · have hne0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hz; exact lt_irrefl 0 hz
      have hL : z ∈ K_L := (hcl_inter ▸ htr).1
      change 0 < (G_fn z).im
      rw [show G_fn z = G_L z from by simp [G_fn, G_H, H_subset_Hbar hz, hL]]
      have hc := hchord_im_axis z htr
      refine lt_of_le_of_ne hc.2.1 fun h0 => hne0 ?_
      have hG0 : G_L z = 0 := Complex.ext hc.1 h0.symm
      rw [← hHL_GL z hL, hG0]; simp [H_L, hchart_0.1] <;> rfl
    · rcases hunion.subset (show z ∈ H \ c.finiteTrace from ⟨hz, htr⟩) with hzL | hzR
      · exact (hG_pL z hzL).2
      · exact (hG_pR z hzR).2
  have hG0 : G 0 = 0 := by change G_fn 0 = 0; rw [show G_fn 0 = G_H 0 from if_pos (by change (0 : ℝ) ≤ (0 : ℂ).im; simp), hGH0]
  have hGc_axis : ∀ u ∈ Ico (0 : ℝ) 1, (G (value (c.run u))).re = 0 ∧ 0 ≤ (G (value (c.run u))).im := fun u hu => by
    have hfin : c.run u ≠ pole := fun h => by
      have heq := hc_simp ⟨hu.1, hu.2.le⟩ unitInterval.one_mem (h.trans hc_half.2.1.symm)
      linarith [hu.2]
    have htr : value (c.run u) ∈ c.finiteTrace := ⟨u, ⟨hu.1, hu.2.le⟩, (N74_1Full.pt_value hfin).symm⟩
    have hL : value (c.run u) ∈ K_L := (hcl_inter ▸ htr).1
    have hHb : value (c.run u) ∈ Hbar := hcl_union ▸ Or.inl hL
    change (G_fn (value (c.run u))).re = 0 ∧ 0 ≤ (G_fn (value (c.run u))).im
    rw [show G_fn (value (c.run u)) = G_L (value (c.run u)) from by simp [G_fn, G_H, hHb, hL]]
    exact ⟨(hchord_im_axis _ htr).1, (hchord_im_axis _ htr).2.1⟩
  have hGc_mono : StrictMonoOn (fun u => (G (value (c.run u))).im) (Ico 0 1) := by
    have hc_fin : ∀ u ∈ Ico (0 : ℝ) 1, c.run u ≠ pole := fun u hu h => by
      have := hc_simp ⟨hu.1, hu.2.le⟩ unitInterval.one_mem (h.trans hc_half.2.1.symm); linarith [hu.2]
    have hcont : ContinuousOn (fun u => (G (value (c.run u))).im) (Ico 0 1) := by
      intro u hu
      have hv : ContinuousAt value (c.run u) := by
        rw [← N74_1Full.pt_value (hc_fin u hu)]; exact SphereRiemann.continuousAt_value _
      exact Complex.continuous_im.continuousAt.comp_continuousWithinAt
        (G.continuous.continuousAt.comp_continuousWithinAt
          (hv.comp_continuousWithinAt (N17_2Window.continuous_run c).continuousWithinAt))
    have hinj : InjOn (fun u => (G (value (c.run u))).im) (Ico 0 1) := fun u₁ hu₁ u₂ hu₂ heq => by
      have hGeq : G (value (c.run u₁)) = G (value (c.run u₂)) :=
        Complex.ext ((hGc_axis u₁ hu₁).1.trans (hGc_axis u₂ hu₂).1.symm) heq
      have hveq : value (c.run u₁) = value (c.run u₂) := G.injective hGeq
      have hreq : c.run u₁ = c.run u₂ :=
        (N74_1Full.pt_value (hc_fin u₁ hu₁)).symm.trans ((congrArg pt hveq).trans (N74_1Full.pt_value (hc_fin u₂ hu₂)))
      exact hc_simp ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₂.1, hu₂.2.le⟩ hreq
    refine strictMonoOn_of_injOn_continuousOn_Ico hcont hinj ?_ fun u hu => ?_
    · change (G (value c.start)).im = 0
      rw [hc_half.1]
      change (G 0).im = 0
      rw [hG0, Complex.zero_im]
    · obtain ⟨z, hzH, hzeq⟩ := hc_int hu
      rw [← hzeq]; exact hG_H z hzH
  refine ⟨G, hG0, hG_H, fun z hz => ?_, fun x hx => ?_, fun x hx => ?_, hGc_axis, hGc_mono, hG_pL, hG_pR⟩
  · change (G_fn z).im < 0
    have hnot : z ∉ Hbar := not_le.2 hz
    rw [show G_fn z = star (G_H (star z)) from if_neg hnot]
    have hsz : 0 < (star z).im := by simp; linarith
    have hpos : 0 < (G (star z)).im := hG_H (star z) hsz
    have hGeq : G (star z) = G_H (star z) := if_pos (H_subset_Hbar hsz)
    rw [← hGeq]; simp; exact hpos
  · change 0 < (G_fn (x : ℂ)).re ∧ (G_fn (x : ℂ)).im = 0
    rw [show G_fn (x : ℂ) = G_H (x : ℂ) from if_pos (by change (0 : ℝ) ≤ ((x : ℂ)).im; simp)]
    exact hGH_pos x hx
  · change (G_fn (x : ℂ)).re < 0 ∧ (G_fn (x : ℂ)).im = 0
    rw [show G_fn (x : ℂ) = G_H (x : ℂ) from if_pos (by change (0 : ℝ) ≤ ((x : ℂ)).im; simp)]
    exact hGH_neg x hx

/-! ### 6. Zero-extra-data `pasted_onSide_and_signed` for ANY simple interior pasted pair `(c, y)` -/

/-- **Zero-extra-data `onSide` + `signed` for pasted simple interior chords**:
for ANY simple interior half-chords `c, y` with `Pasted c y e`, monotonic contact order, and
no common subarc, at EVERY interior contact `(s, t) ∈ Ioo 0 1 × Ioo 0 1` (`c.run s = y.run t`):
* `(boundaryPassage k θ₁ c).onSide (boundaryPassage k θ₂ y) s t e`, AND
* `(boundaryPassage k θ₁ c).signed (boundaryPassage k θ₂ y) k s t e ((θ₁ - θ₂) * chi k)`! -/
theorem pasted_onSide_and_signed {k θ₁ θ₂ : ℝ} {e : Side} {c y : Curve} {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hc_simp : c.Simple) (hc_half : halfChord c) (hc_H : MapsTo c.run (Ioo (0 : ℝ) 1) half)
    (hy_simp : y.Simple) (hy_half : halfChord y) (hy_H : MapsTo y.run (Ioo (0 : ℝ) 1) half)
    (hpaste : Pasted c y e)
    (heq_st : c.run s = y.run t)
    (hord : ∀ s₁ t₁ s₂ t₂, s₁ ∈ Ioo (0 : ℝ) 1 → t₁ ∈ Ioo (0 : ℝ) 1 →
      s₂ ∈ Ioo (0 : ℝ) 1 → t₂ ∈ Ioo (0 : ℝ) 1 →
      c.run s₁ = y.run t₁ → c.run s₂ = y.run t₂ → (s₁ ≤ s₂ ↔ t₁ ≤ t₂))
    (hnoArc : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < 1 → ¬ (y.run '' Icc t₁ t₂ ⊆ c.trace)) :
    let a := boundaryPassage k θ₁ c
    let b := boundaryPassage k θ₂ y
    a.onSide b s t e ∧ a.signed b k s t e ((θ₁ - θ₂) * chi k) := by
  intro a b
  obtain ⟨_, ⟨p_L, hpL, hpL_s, _, hpL_far⟩, ⟨p_R, hpR, hpR_s, _, hpR_far⟩⟩ :=
    exists_side_pockets_of_simple_interior hc_simp hc_half hc_H
  obtain ⟨hunion, _, _, _, _, _⟩ :=
    compl_eq_union_side_pockets hc_simp hc_half hc_H hpL hpL_s hpL_far hpR hpR_s hpR_far
  obtain ⟨G, hG0, hGH, hGL, hGpos, hGneg, hGc_axis, hGc_mono, hG_pL, hG_pR⟩ :=
    exists_global_chord_straightening hc_simp hc_half hc_H hpL hpL_s hpL_far hpR hpR_s hpR_far
  obtain ⟨G_L, hGL_lift, hG_norm⟩ := exists_pairLift_of_halfPlane_homeo G hG0 hGH hGL hGpos hGneg
  have hc_fin : ∀ u ∈ Ico (0 : ℝ) 1, c.run u ≠ pole := fun u hu h => by
    have := hc_simp ⟨hu.1, hu.2.le⟩ unitInterval.one_mem (h.trans hc_half.2.1.symm); linarith [hu.2]
  have hy_fin : ∀ v ∈ Ico (0 : ℝ) 1, y.run v ≠ pole := fun v hv h => by
    have := hy_simp ⟨hv.1, hv.2.le⟩ unitInterval.one_mem (h.trans hy_half.2.1.symm); linarith [hv.2]
  have ha0 : a.pos 0 = 0 := by change value c.start = 0; rw [hc_half.1]; rfl
  have hb0 : b.pos 0 = 0 := by change value y.start = 0; rw [hy_half.1]; rfl
  have ha_H : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (a.pos u).im := fun u hu => by
    obtain ⟨z, hzH, hzeq⟩ := hc_H hu; change 0 < (value (c.run u)).im; rw [← hzeq]; exact hzH
  have hb_H : ∀ v ∈ Ioo (0 : ℝ) 1, 0 < (b.pos v).im := fun v hv => by
    obtain ⟨z, hzH, hzeq⟩ := hy_H hv; change 0 < (value (y.run v)).im; rw [← hzeq]; exact hzH
  have ha_spec := boundaryPassage_spec (k := k) (θ := θ₁) hc_fin (hc_simp.mono Ico_subset_Icc_self)
    (by rw [show value (c.run 0) = 0 from ha0]; simp) (fun u hu => (ha_H u hu).le)
  have hb_spec := boundaryPassage_spec (k := k) (θ := θ₂) hy_fin (hy_simp.mono Ico_subset_Icc_self)
    (by rw [show value (y.run 0) = 0 from hb0]; simp) (fun v hv => (hb_H v hv).le)
  have ha_cont : ContinuousOn a.pos (Ico 0 1) := fun u hu => by
    have hv : ContinuousAt value (c.run u) := by rw [← N74_1Full.pt_value (hc_fin u hu)]; exact SphereRiemann.continuousAt_value _
    exact hv.comp_continuousWithinAt (N17_2Window.continuous_run c).continuousWithinAt
  have hb_cont : ContinuousOn b.pos (Ico 0 1) := fun v hv => by
    have hv' : ContinuousAt value (y.run v) := by rw [← N74_1Full.pt_value (hy_fin v hv)]; exact SphereRiemann.continuousAt_value _
    exact hv'.comp_continuousWithinAt (N17_2Window.continuous_run y).continuousWithinAt
  have ha_inj : InjOn a.pos (Ico 0 1) := fun u₁ hu₁ u₂ hu₂ heq =>
    hc_simp ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₂.1, hu₂.2.le⟩
      ((N74_1Full.pt_value (hc_fin u₁ hu₁)).symm.trans ((congrArg pt heq).trans (N74_1Full.pt_value (hc_fin u₂ hu₂))))
  have hb_inj : InjOn b.pos (Ico 0 1) := fun v₁ hv₁ v₂ hv₂ heq =>
    hy_simp ⟨hv₁.1, hv₁.2.le⟩ ⟨hv₂.1, hv₂.2.le⟩
      ((N74_1Full.pt_value (hy_fin v₁ hv₁)).symm.trans ((congrArg pt heq).trans (N74_1Full.pt_value (hy_fin v₂ hv₂))))
  have hpaired : a.pairedAt b s t :=
    ⟨ha_spec.2.2 s hs, hb_spec.2.2 t ht, by simp only [a, b, boundaryPassage, Function.comp_apply, heq_st]⟩
  -- `y` avoids the opposite pocket `p_{e.opp}`, so `G (b.pos v)` lies in the closed `e`-quadrant,
  -- and `(G (b.pos v)).re = 0 ↔ y.run v ∈ c.trace`!
  have hy_quad_and_re : ∀ v ∈ Ico (0 : ℝ) 1,
      0 ≤ e.sign * (G (b.pos v)).re ∧ 0 ≤ (G (b.pos v)).im ∧
      ((G (b.pos v)).re = 0 → y.run v ∈ c.trace) := fun v hv => by
    rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · rw [hb0, hG0]
      exact ⟨by simp, by simp, fun _ => ⟨0, unitInterval.zero_mem, hc_half.1.trans hy_half.1.symm⟩⟩
    · have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hv_pos, hv.2⟩
      obtain ⟨z, hzH, hzeq⟩ := hy_H hv_Ioo
      have hbv : b.pos v = z := by change value (y.run v) = z; rw [← hzeq]; rfl
      rw [hbv]
      by_cases htr : z ∈ c.finiteTrace
      · obtain ⟨u, hu, huz⟩ := htr
        have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h1 => by rw [h1, show c.run 1 = pole from hc_half.2.1] at huz; exact OnePoint.coe_ne_infty z huz.symm
        have huz' : value (c.run u) = z := by rw [huz]; rfl
        have hax := hGc_axis u ⟨hu.1, hu1⟩
        rw [huz'] at hax
        exact ⟨by rw [hax.1, mul_zero], hax.2, fun _ => ⟨u, hu, huz.trans hzeq⟩⟩
      · rcases (show z ∈ points p_L.dom ∪ points p_R.dom by rw [← hunion]; exact ⟨hzH, htr⟩) with hzL | hzR
        · cases he : e with
          | right =>
            exfalso
            have hd := N5_3.pasted_avoids_opposite (he ▸ hpaste) hpL (by rw [hpL_s]; decide)
            exact Set.disjoint_left.1 hd ⟨v, Ioo_subset_Icc_self hv_Ioo, hzeq.symm⟩ ⟨z, hzL, rfl⟩
          | left =>
            have hL := hG_pL z hzL
            exact ⟨by simp [Side.sign]; linarith [hL.1], hL.2.le, fun h0 => (hL.1.ne h0).elim⟩
        · cases he : e with
          | left =>
            exfalso
            have hd := N5_3.pasted_avoids_opposite (he ▸ hpaste) hpR (by rw [hpR_s]; decide)
            exact Set.disjoint_left.1 hd ⟨v, Ioo_subset_Icc_self hv_Ioo, hzeq.symm⟩ ⟨z, hzR, rfl⟩
          | right =>
            have hR := hG_pR z hzR
            exact ⟨by simp [Side.sign]; linarith [hR.1], hR.2.le, fun h0 => (hR.1.ne' h0).elim⟩
  have hGb_axis_lt : ∀ v ∈ Ico (0 : ℝ) 1, v < t → (G (b.pos v)).re = 0 →
      (G (b.pos v)).im < (G (b.pos t)).im := fun v hv hvt hre0 => by
    obtain ⟨u, hu, huv⟩ := (hy_quad_and_re v hv).2.2 hre0
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h1 => by rw [h1, show c.run 1 = pole from hc_half.2.1] at huv; exact hy_fin v hv huv.symm
    have hus : u < s := by
      rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
      · have hu0 : u = 0 := hc_simp hu unitInterval.zero_mem (huv.trans (hy_half.1.trans hc_half.1.symm))
        rw [hu0]; exact hs.1
      · have hu_pos : 0 < u := by
          rcases eq_or_lt_of_le hu.1 with rfl | h
          · exfalso; have := hy_simp ⟨hv_pos.le, hv.2.le⟩ unitInterval.zero_mem
              (huv.symm.trans (hc_half.1.trans hy_half.1.symm)); linarith
          · exact h
        have hle := (hord u v s t ⟨hu_pos, hu1⟩ ⟨hv_pos, hv.2⟩ hs ht huv heq_st).2 hvt.le
        exact lt_of_le_of_ne hle fun heq => hvt.ne (hy_simp ⟨hv_pos.le, hv.2.le⟩ ⟨ht.1.le, ht.2.le⟩
          (huv.symm.trans ((congrArg c.run heq).trans heq_st)))
    have hbv : b.pos v = value (c.run u) := by change value (y.run v) = value (c.run u); rw [huv]
    have hbt : b.pos t = value (c.run s) := by change value (y.run t) = value (c.run s); rw [heq_st]
    rw [hbv, hbt]
    exact hGc_mono ⟨hu.1, hu1⟩ ⟨hs.1.le, hs.2⟩ hus
  have hfrom : ∃ᶠ v in 𝓝[<] t, 0 < e.sign * (G (b.pos v)).re := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.mem_nhdsWithin_iff.1 hnot
    let t₁ := max (t / 2) (t - δ / 2)
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos ht.1) (le_max_left _ _)
    have ht₁_lt : t₁ < t := max_lt (half_lt_self ht.1) (by linarith)
    refine hnoArc t₁ ((t₁ + t) / 2) ht₁_pos (by linarith) (by linarith [ht.2]) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv_lt : v < t := hv.2.trans_lt (by linarith)
    have hdist : dist v t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hv_lt)]
      have : t - δ / 2 ≤ v := (le_max_right _ _).trans hv.1
      linarith
    have hle0 : e.sign * (G (b.pos v)).re ≤ 0 := not_lt.1 (hδ_le ⟨Metric.mem_ball.2 hdist, hv_lt⟩)
    have hge0 : 0 ≤ e.sign * (G (b.pos v)).re := (hy_quad_and_re v ⟨(ht₁_pos.trans_le hv.1).le, hv_lt.trans ht.2⟩).1
    have hre0 : (G (b.pos v)).re = 0 := by
      have hmul0 : e.sign * (G (b.pos v)).re = 0 := le_antisymm hle0 hge0
      exact (mul_eq_zero.1 hmul0).resolve_left (by cases e <;> norm_num [Side.sign])
    exact (hy_quad_and_re v ⟨(ht₁_pos.trans_le hv.1).le, hv_lt.trans ht.2⟩).2.2 hre0
  have hres := straightened_onSide_and_signed (k := k) (e := e) rfl rfl hs ht hpaired
    ha_cont hb_cont ha_inj hb_inj ⟨ha_spec.1, ha_spec.2.1⟩ ⟨hb_spec.1, hb_spec.2.1⟩
    ha0 hb0 G G_L hGL_lift hG0 (fun z hz => hG_norm z hz)
    (fun u hu => (hGc_axis u hu).1) hGc_mono
    (fun v hv => ⟨(hy_quad_and_re v hv).1, (hy_quad_and_re v hv).2.1⟩)
    hGb_axis_lt hfrom ha_H hb_H
  have hoff : b.offset - a.offset = (θ₁ - θ₂) * chi k := by simp only [a, b, boundaryPassage]; ring
  rwa [hoff] at hres

end IGBlueprint.Lib.N27_4
