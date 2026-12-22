import IGBlueprint.Lib.N43_3FinVerA
import IGBlueprint.Lib.N43_3FinLaw
import IGBlueprint.Lib.N43_2FinPol

/-!
# Node 43.3, first landing: the test of 25.6 at the breaks

`ae_test`: the repaired 25.6 for the rays `halfRay k θ b z`, with the branch as a whole number of turns. `not_break`: the ray of
angle `± π/2` in the unsigned field of a two-ended word does not land at a break.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Lands version R25.Repaired25_6)

/-! ### The law of a proper ray depends on the mean inside the window only -/

theorem prescription_congr {p : Seed} {U V : Window} {m m' : ℂ → ℝ} (h : ∀ z ∈ points U, m z = m' z) :
    ExitPrescription (U := U) p m V = ExitPrescription p m' V := by
  have h1 : ∀ φ : Test U, ∫ z, m z * φ z = ∫ z, m' z * φ z := fun φ => by
    congr 1; funext z
    by_cases hz : z ∈ points U
    · rw [h z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (φ.tsupport_subset hm), mul_zero, mul_zero]
  have h2 : ∀ (e : PlaneRay) (s : ℝ) (ψ : ℂ → ℝ), tsupport ψ ⊆ points U → ψ * (e.mean p s - m) = ψ * (e.mean p s - m') :=
    fun e s ψ hψ => by
      funext z
      show ψ z * (e.mean p s z - m z) = ψ z * (e.mean p s z - m' z)
      by_cases hz : z ∈ points U
      · rw [h z hz]
      · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hψ hm), zero_mul, zero_mul]
  have h3 : ∀ (e : PlaneRay) (s : ℝ) (M : Fld U), e.grounded p m s M ↔ e.grounded p m' s M := fun e s M => by
    unfold PlaneRay.grounded
    refine and_congr Iff.rfl (forall_congr' fun ψ => forall_congr' fun hψ => forall_congr' fun φ => forall_congr' fun _ => ?_)
    have e1 : e.sourceTerm p s m ψ = e.sourceTerm p s m' ψ := by unfold PlaneRay.sourceTerm; rw [h2 e s ψ hψ.2.2.1]
    have e2 : against (m + ψ * (e.mean p s - m)) φ = against (m' + ψ * (e.mean p s - m')) φ := by
      unfold against
      rw [h2 e s ψ hψ.2.2.1]
      congr 1; funext z
      show (m z + _) * φ z = (m' z + _) * φ z
      by_cases hz : z ∈ points U
      · rw [h z hz]
      · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (φ.tsupport_subset hm), mul_zero, mul_zero]
    rw [e1, e2]
  funext J
  unfold ExitPrescription GFF
  simp only [h1, h3]

theorem maximal_congr {p : Seed} {U : Window} {m m' : ℂ → ℝ} (h : ∀ z ∈ points U, m z = m' z) :
    maximal p U m = maximal p U m' := by
  have h1 : ∀ V, exitJoint p m V U = exitJoint p m' V U := fun V => by
    unfold exitJoint; rw [prescription_congr h]
  have h2 : Maximal p U m (exhauster U) = Maximal p U m' (exhauster U) := by
    funext J; unfold Maximal; simp only [h1]
  unfold maximal; rw [h2]

/-! ### The test for the rays -/

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem valid_height (hb : b.valid) (c : ℝ) : (b.withHeight c).valid := fun y hy => by
  filter_upwards [hb y hy] with u hu
  show b.value u + c = b.value y + c
  rw [hu]

theorem mean_height (hb : b.valid) (c : ℝ) : EqOn (b.withHeight c).mean (fun u => b.mean u + c) IGBlueprint.H := by
  have h1 := N25_6Fin.mean_spec hb
  obtain ⟨C, hC⟩ := h1.2.1
  exact mean_of (valid_height hb c) (g := fun x => b.value x + c) b.changes.finite_toSet
    ⟨fun u hu => (h1.1 u hu).add (InnerProductSpace.harmonicAt_const _), ⟨C + |c|, fun u hu =>
      (abs_add_le _ _).trans (by linarith [hC u hu])⟩, fun x hx => (h1.2.2 x hx).add_const _⟩ fun _ _ _ => rfl

/-- The inequalities of the terminal test, with the branch `n` turns, for the one-sided heights `hL`, `hR`. -/
def Test25 (k hL hR : ℝ) (n : ℤ) : Prop :=
  avoid k ≤ -(hR - chi k * (n * fullTurn - fullTurn)) / lam k - 1 ∧ avoid k ≤ (hL - chi k * (n * fullTurn)) / lam k - 1

/-- **25.6 for the rays.** -/
theorem ae_test (R : R25.Repaired25_6) (hk : flowing k) (hb : b.valid) (hz : z ∈ IGBlueprint.H) (x : ℝ) :
    ∀ᵐ h ∂b.law, Lands k θ b z h (realPt x) →
      let hL := N5_2Fin.limL (b.withHeight (θ * chi k)).value x
      let hR := N5_2Fin.limR (b.withHeight (θ * chi k)).value x
      (hR - hL) / lam k ≤ -2 ∧ ∃ n, Test25 k hL hR n := by
  set c := θ * chi k with hc
  have h1 := (R k hk).2.2 (b.withHeight c) (valid_height hb c) z hz x
  dsimp only at h1
  have h2 := N43_1Fin.sample_proper (h := id) N43_1Fin.half_greenian.2.1 (version (θ := θ) hk hb hz).2
  have h3 : maximal (Seed.flow k 0 0) (around hWin z) (fun u => (b.withHeight c).mean (u + z)) =
      maximal (Seed.flow k 0 0) (around hWin z) (fun w => b.mean (w + z) + θ * (Seed.flow k 0 0).σ) :=
    maximal_congr fun u hu => mean_height hb c (N25_1Fin.mem_around.1 hu)
  rw [h3, ← h2.2] at h1
  filter_upwards [ae_of_ae_map h2.1 h1] with g h4 h5
  obtain ⟨h6, ⟨s, F, α, h7⟩, h8⟩ := h4 h5
  obtain ⟨a, h9, -, h10⟩ := h8 s F α h7
  obtain ⟨n, rfl⟩ := turn_of_aimed h7 h9
  exact ⟨h6, n, h10⟩

/-! ### The heights of a two-ended word -/

variable {K : ℝ} {w : Word}

theorem cum_bounds (hw : w.twoEnded K) (s : Side) (x : ℝ) : -2 < w.cum s |x| ∧ w.cum s |x| < K / 2 - 2 :=
  ⟨hw.1.2 s _ (abs_nonneg x), hw.2 s _ (abs_nonneg x)⟩

theorem lims (K : ℝ) (w : Word) (c x : ℝ) : ∃ y₁ < x, ∃ y₂ > x, y₁ ∉ w.breaks ∧ y₂ ∉ w.breaks ∧ (0 < x → 0 < y₁) ∧
    (x < 0 → y₂ < 0) ∧ N5_2Fin.limL ((w.unsigned K).withHeight c).value x = (w.unsigned K).value y₁ + c ∧
      N5_2Fin.limR ((w.unsigned K).withHeight c).value x = (w.unsigned K).value y₂ + c := by
  have hv := valid_height (steps_valid K w) c
  have h1 : ∀ᶠ y in 𝓝[<] x, (0 < x → 0 < y) := by
    by_cases hx : 0 < x
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx)] with y hy _ using hy
    · exact Eventually.of_forall fun y h => absurd h hx
  have h2 : ∀ᶠ y in 𝓝[>] x, (x < 0 → y < 0) := by
    by_cases hx : x < 0
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y hy _ using hy
    · exact Eventually.of_forall fun y h => absurd h hx
  obtain ⟨y₁, ⟨a1, a2⟩, a3, a4⟩ := ((N5_2Fin.eventually_limL hv x).and (h1.and self_mem_nhdsWithin)).exists
  obtain ⟨y₂, ⟨b1, b2⟩, b3, b4⟩ := ((N5_2Fin.eventually_limR hv x).and (h2.and self_mem_nhdsWithin)).exists
  exact ⟨y₁, a4, y₂, b4, a1, b1, a3, b3, a2.symm, b2.symm⟩

theorem value_left (hw : w.twoEnded K) {x : ℝ} (hx : x < 0) (hb : x ∉ w.breaks) :
    (w.unsigned K).value x = lam K * (1 + w.cum .left |x|) := by
  rw [value_unsigned hw.1.1 (s := .left) (show 0 < (-1 : ℝ) * x by linarith) hb]
  show -((-1 : ℝ) * _ * _) = _
  ring

theorem value_right (hw : w.twoEnded K) {x : ℝ} (hx : 0 < x) (hb : x ∉ w.breaks) :
    (w.unsigned K).value x = -(lam K * (1 + w.cum .right |x|)) := by
  rw [value_unsigned hw.1.1 (s := .right) (show 0 < (1 : ℝ) * x by linarith) hb]
  show -((1 : ℝ) * _ * _) = _
  ring

theorem lam_mul (hK : 0 < K) : lam K * K = 4 * lam (dual K) := by
  rw [lam_K hK]
  unfold dual
  field_simp
  ring

/-- No branch passes the test at the origin. `cL`, `cR` are the heights on the two sides. -/
theorem no_branch {k l l' cL cR θ : ℝ} {n : ℤ} (hk2 : k ≤ 2) (hl : 0 < l) (hkl : l' = k / 4 * l)
    (hP : π * chi k = 2 * (l - l')) (hL : cL < 2 * l - l') (hR : cR < 2 * l - l')
    (h4 : avoid k ≤ -(-cR + θ * chi k - chi k * (n * fullTurn - fullTurn)) / l - 1)
    (h5 : avoid k ≤ (cL + θ * chi k - chi k * (n * fullTurn)) / l - 1)
    (hθ : ∃ m : ℤ, θ = π / 2 + 2 * m * π ∨ θ = -(π / 2) + 2 * m * π) : False := by
  set T := 4 * (l - l') with hT
  have hTp : 0 < T := by rw [hT, hkl]; nlinarith
  have h4' : 2 * l' - l ≤ cR - θ * chi k + (n - 1) * T := by
    have h1 : avoid k + 1 ≤ -(-cR + θ * chi k - chi k * (n * fullTurn - fullTurn)) / l := by linarith
    rw [le_div_iff₀ hl] at h1
    have e1 : (avoid k + 1) * l = 2 * l' - l := by rw [hkl]; unfold avoid; ring
    have e2 : chi k * (n * fullTurn - fullTurn) = (n - 1) * T := by
      unfold fullTurn; rw [hT]; linear_combination 2 * ((n : ℝ) - 1) * hP
    rw [e1, e2] at h1
    linarith
  have h5' : 2 * l' - l ≤ cL + θ * chi k - n * T := by
    have h1 : avoid k + 1 ≤ (cL + θ * chi k - chi k * (n * fullTurn)) / l := by linarith
    rw [le_div_iff₀ hl] at h1
    have e1 : (avoid k + 1) * l = 2 * l' - l := by rw [hkl]; unfold avoid; ring
    have e2 : chi k * (n * fullTurn) = n * T := by
      unfold fullTurn; rw [hT]; linear_combination 2 * (n : ℝ) * hP
    rw [e1, e2] at h1
    linarith
  obtain ⟨m, h⟩ := hθ
  have key : 0 < ((n : ℝ) - m) * T ∧ ((n : ℝ) - m) * T < 1 * T := by
    rcases h with h | h
    · have e : θ * chi k = l - l' + m * T := by rw [h, hT]; linear_combination (1 / 2 + 2 * (m : ℝ)) * hP
      rw [e] at h4' h5'
      constructor <;> linarith
    · have e : θ * chi k = -(l - l') + m * T := by rw [h, hT]; linear_combination (-1 / 2 + 2 * (m : ℝ)) * hP
      rw [e] at h4' h5'
      constructor <;> linarith
  have v1 : (n : ℝ) - m < 1 := lt_of_mul_lt_mul_right key.2 hTp.le
  have v2 : 0 < (n : ℝ) - m := (mul_pos_iff_of_pos_right hTp).1 key.1
  have v3 : n - m < 1 := by exact_mod_cast v1
  have v4 : 0 < n - m := by exact_mod_cast v2
  omega

/-- **No landing at a break.** -/
theorem not_break (R : R25.Repaired25_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ IGBlueprint.H)
    (hθ : ∃ m : ℤ, θ = π / 2 + 2 * m * π ∨ θ = -(π / 2) + 2 * m * π) :
    ∀ᵐ h ∂(w.unsigned K).law, ∀ x ∈ w.breaks, ¬ Lands (dual K) θ (w.unsigned K) z h (realPt x) := by
  have hk := dual_flowing hK
  have hK0 := K_pos hK
  refine (ae_ball_iff w.breaks.countable_toSet).2 fun x _ => ?_
  filter_upwards [ae_test (θ := θ) R hk.1 (steps_valid K w) hz x] with h h1 h2
  obtain ⟨h3, n, h4, h5⟩ := h1 h2
  obtain ⟨y₁, a1, y₂, a2, a3, a4, a5, a6, a7, a8⟩ := lims K w (θ * chi (dual K)) x
  rw [a7, a8] at h3
  rw [a8] at h4
  rw [a7] at h5
  have hl : 0 < lam (dual K) := N4_3.lam_pos hk.1.1
  have hl' : 0 < lam K := N4_3.lam_pos hK0
  have hKk := lam_mul hK0
  have hkl : lam K = dual K / 4 * lam (dual K) := lam_K hK0
  have hP := period_dual _ hk.1.1
  set k := dual K
  set l := lam k
  set l' := lam K
  have hk0 := hk.1.1
  have hk2 := hk.2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [value_left hw (a1.trans hx) a3, value_left hw (a6 hx) a4, div_le_iff₀ hl] at h3
    have b1 := cum_bounds hw .left y₁
    have b2 := cum_bounds hw .left y₂
    nlinarith
  · rw [value_right hw a2 a4] at h4
    rw [value_left hw a1 a3] at h5
    have b1 := (cum_bounds hw .left y₁).2
    have b2 := (cum_bounds hw .right y₂).2
    refine no_branch hk2 hl hkl ?_ ?_ ?_ h4 h5 hθ
    · have : 2 * (π * chi k) = (4 - k) * l := by rw [← hP]; unfold period; ring
      rw [hkl]; linarith
    · nlinarith
    · nlinarith
  · rw [value_right hw (a5 hx) a3, value_right hw (hx.trans a2) a4, div_le_iff₀ hl] at h3
    have b1 := cum_bounds hw .right y₁
    have b2 := cum_bounds hw .right y₂
    nlinarith

end IGBlueprint.Lib.N43_3Fin
