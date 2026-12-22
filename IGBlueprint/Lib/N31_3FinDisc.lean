import IGBlueprint.Lib.N31_3FinSame

/-!
# Node 31.3: the difference of two fields tested in a disc

`disc_test`: when the integers of all seeds in a window differ by `c`, the difference of the fields tested against `f` in this
window is `period k * c * ∫ f`. The test is a combination of translates of one annulus test about the seeds, up to a small rest.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U D : Window} {m : ℂ → ℝ} {k θ : ℝ}

/-- Measurable with second moment at most `ε ^ 2`. -/
def Bd (P : Measure Ω) (Y : Ω → ℝ) (ε : ℝ) : Prop := AEMeasurable Y P ∧ eLpNorm Y 2 P ≤ ENNReal.ofReal ε

theorem Bd.mono {Y : Ω → ℝ} {ε ε' : ℝ} (h : Bd P Y ε) (hε : ε ≤ ε') : Bd P Y ε' :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hε)⟩

theorem Bd.add {Y Y' : Ω → ℝ} {ε ε' : ℝ} (h : Bd P Y ε) (h' : Bd P Y' ε') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') :
    Bd P (fun x => Y x + Y' x) (ε + ε') := by
  refine ⟨h.1.add h'.1, ?_⟩
  rw [ENNReal.ofReal_add hε hε']
  exact (eLpNorm_add_le h.1.aestronglyMeasurable h'.1.aestronglyMeasurable one_le_two).trans (add_le_add h.2 h'.2)

theorem Bd.abs {Y : Ω → ℝ} {ε : ℝ} (h : Bd P Y ε) : Bd P (fun x => |Y x|) ε := by
  refine ⟨h.1.abs, le_of_eq_of_le (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)) h.2⟩
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]

theorem Bd.const [IsProbabilityMeasure P] (c : ℝ) (hc : 0 ≤ c) : Bd P (fun _ => c) c := by
  refine ⟨aemeasurable_const, (eLpNorm_le_of_ae_bound (C := c) (ae_of_all _ fun _ => ?_)).trans (le_of_eq ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg hc]
  · rw [measure_univ, ENNReal.one_rpow, one_mul]

theorem Bd.mul {Y : Ω → ℝ} {ε : ℝ} (h : Bd P Y ε) (c : ℝ) : Bd P (fun x => c * Y x) (|c| * ε) := by
  refine ⟨h.1.const_mul c, ?_⟩
  rw [ENNReal.ofReal_mul (abs_nonneg c)]
  refine (eLpNorm_const_smul_le (c := c) (f := Y) (p := 2) (μ := P)).trans ?_
  rw [← Real.norm_eq_abs, ofReal_norm]
  gcongr
  exact h.2

theorem Bd.sum [IsProbabilityMeasure P] {ι : Type} (J : Finset ι) (c : ι → ℝ) {Y : ι → Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ j ∈ J, Bd P (Y j) ε) : Bd P (fun x => ∑ j ∈ J, c j * Y j x) (∑ j ∈ J, |c j| * ε) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using Bd.const (P := P) 0 le_rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).mul (c a)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
      (by positivity) (Finset.sum_nonneg fun j _ => by positivity)

/-- The difference of the integers at stage zero. -/
def jump (U : Window) (w : ℕ → ℂ) (g₁ g₂ : ℕ → Ray) (j : ℕ) : ℤ :=
  Ray.indices (around U (w j)) (g₁ j) 0 - Ray.indices (around U (w j)) (g₂ j) 0

/-- The balls about a seed as exit windows, with a translated plateau. -/
theorem windows_at {K : Set ℂ} {G : ℂ → ℝ} (hG : plateau K U G 1) {z : ℂ} {b : ℝ} (hb : 0 < b)
    (hK : closedBall z (3 * b) ⊆ K) (hKU : K ⊆ points U) :
    ∃ A O : Window, exitWindow A (around U z) ∧ exitWindow O (around U z) ∧ insideCompactly A O ∧
      closedBall 0 b ⊆ points A ∧ plateau (closure (points O)) (around U z) (fun v => G (v + z)) 1 := by
  have hin : ∀ v ∈ closedBall (0 : ℂ) (3 * b), v + z ∈ K := fun v hv => hK (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    rwa [mem_closedBall, dist_zero_right] at hv)
  have hball : ∀ c : ℝ, 0 < c → c ≤ 3 * b → exitWindow (⟨ball 0 c, isOpen_ball⟩ : Window) (around U z) := fun c hc hcb => by
    have hcl : closure (ball (0 : ℂ) c) ⊆ closedBall 0 c := closure_ball_subset_closedBall
    refine ⟨mem_ball_self hc, ⟨⟨0, mem_ball_self hc⟩, (convex_ball _ _).isPreconnected⟩,
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl, fun v hv => ?_⟩
    exact N25_1Fin.mem_around.2 (hKU (hin v (closedBall_subset_closedBall hcb (hcl hv))))
  obtain ⟨h1, h2, h3, V, hV, hKV, hVe⟩ := hG
  have hcont : Continuous fun v : ℂ => v + z := continuous_id.add continuous_const
  refine ⟨⟨ball 0 (2 * b), isOpen_ball⟩, ⟨ball 0 (3 * b), isOpen_ball⟩, hball _ (by linarith) (by linarith),
    hball _ (by linarith) le_rfl, ⟨(hball (2 * b) (by linarith) (by linarith)).2.2.1, ?_⟩,
    closedBall_subset_ball (by linarith), ?_, ?_, ?_, (fun v => v + z) ⁻¹' V, hV.preimage hcont, ?_, fun v hv => hVe hv⟩
  · exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  · exact h1.comp (contDiff_id.add contDiff_const)
  · exact h2.comp_isClosedEmbedding (Homeomorph.addRight z).isClosedEmbedding
  · rw [N30_2Around.tsupport_translate]
    exact fun v hv => N25_1Fin.mem_around.2 (h3 hv)
  · exact fun v hv => hKV (hin v (closure_ball_subset_closedBall hv))

/-- **One seed inside the window.** -/
theorem seed_test (hO : OneSeed) (hS : SameIndex) {z : ℂ} {h₁ h₂ : Ω → Fld U} {γ₁ γ₂ : Ω → Ray}
    (H : SeedPair P U m k θ z h₁ h₂ γ₁ γ₂) {K : Set ℂ} {G : ℂ → ℝ} (hG : plateau K U G 1) (hKU : K ⊆ points U)
    {b : ℝ} (hb : 0 < b) (hK : closedBall z (3 * b) ⊆ K) {q : LQGMetric.TestC} {a : ℝ} (ha : 0 < a)
    (hq : tsupport (q : ℂ → ℝ) ⊆ {v | ‖v‖ ∈ Ioo a b}) (hq1 : ∫ v, q v = 1) (t : Test U) (ht : ∀ v, t v = q (v - z)) (c : ℤ) :
    ∃ R : Ω → ℝ, Bd P R (2 * err q) ∧ ∀ᵐ x ∂P,
      Ray.indices (around U z) (γ₁ x) 0 - Ray.indices (around U z) (γ₂ x) 0 = c →
        |(h₁ x - h₂ x) t - period k * c| ≤ |period k * c| * (err q * Real.sqrt (energy univ G)) + |R x| := by
  obtain ⟨A, O, h1, h2, h3, h4, h5⟩ := windows_at hG hb hK hKU
  obtain ⟨u, R, hR, hRe, hx⟩ := hO P U m k θ z h₁ h₂ γ₁ γ₂ H A O h1 h2 h3 _ h5 q a b ha hq h4 hq1 t
    fun v => by rw [ht, add_sub_cancel_right]
  refine ⟨R, ⟨hR, hRe⟩, ?_⟩
  filter_upwards [hx, hS P U m k θ z h₁ h₂ γ₁ γ₂ H A h1] with x x1 x2 x3
  have e : energy univ (fun v => G (v + z)) = energy univ G := N30_2Around.E0_translate G z
  rw [x2, x3, e] at x1
  rw [x1.2, show period k * (c : ℝ) * u x + R x - period k * c = period k * c * (u x - 1) + R x by ring]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left x1.1 (abs_nonneg _)

end IGBlueprint.Lib.N31_3Fin
