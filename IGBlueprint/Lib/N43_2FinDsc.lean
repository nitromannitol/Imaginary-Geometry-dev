import IGBlueprint.Lib.N43_2FinCst
import IGBlueprint.Lib.N4_1L2

/-!
# Node 43.2: the half-disc over an interval without changes

`disc_ac`: on such a half-disc the field is absolutely continuous with respect to the field of a constant height. `levels_dl`: an
exhaustion of the half-disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N27_1Q3 (flat flat_valid)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- The window of a half-disc. -/
def hb (x ρ : ℝ) : Window := ⟨hBall x ρ, QuantumZipper.isOpen_H.inter isOpen_ball⟩

theorem value_const (hb : b.valid) {x₀ r : ℝ} (hd : Disjoint (ball x₀ r) (b.changes : Set ℝ)) {x : ℝ} (hx : x ∈ ball x₀ r) :
    b.value x = b.value x₀ := by
  have h1 : ∀ y ∈ ball x₀ r, b.value =ᶠ[𝓝 y] fun _ => b.value y := fun y hy => hb y (disjoint_left.1 hd hy)
  have hr : 0 < r := dist_nonneg.trans_lt hx
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x₀ r).isPreconnected
    (fun y hy => ((h1 y hy).differentiableAt_iff.2 (differentiableAt_const _)).differentiableWithinAt)
    (fun y hy => by rw [(h1 y hy).deriv_eq, deriv_const]; rfl) hx (mem_ball_self hr)

/-- **Absolute continuity on a half-disc.** -/
theorem disc_ac (k : ℝ) (hv : b.valid) {x₀ ρ r' : ℝ} (hρ : 0 < ρ) (hr : ρ < r')
    (hd : Disjoint (ball x₀ r') (b.changes : Set ℝ)) :
    b.law.map (restrictField (hb x₀ ρ)) ≪ (flat (b.value x₀)).law.map (restrictField (hb x₀ ρ)) := by
  have hsub : points (hb x₀ ρ) ⊆ H := inter_subset_left
  have hcl : closure (points (hb x₀ ρ)) ⊆ closedBall (x₀ : ℂ) ρ :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hflat : N4_1.FlatAt hWin (hb x₀ ρ) (fun z => z) := by
    intro x _
    exact ⟨1, one_pos, inter_subset_right, continuousOn_id, fun _ _ h => h, injOn_id _⟩
  have hm := N25_6Fin.mean_spec hv
  have hm2 := N25_6Fin.mean_spec (flat_valid (b.value x₀))
  have h := N4_1.local_equiv_of_charts (O := hWin) (Ob := hb x₀ ρ) (σ := chi k) (M₁ := b.mean)
    (M₂ := (flat (b.value x₀)).mean) (f₁ := fun z => z) (f₂ := fun z => z) (a₁ := fun _ => 0) (a₂ := fun _ => 0)
    hm.1 hm2.1 subset_rfl hsub ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl) inter_subset_right
    ⟨x₀ + (ρ / 2 : ℝ) * Complex.I, show 0 < ((x₀ : ℂ) + (ρ / 2 : ℝ) * Complex.I).im by simpa using hρ, by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]; linarith⟩
    differentiableOn_id (injOn_id _) (fun _ h => h) (N4_6.lift_id _) hflat
    differentiableOn_id (injOn_id _) (fun _ h => h) (N4_6.lift_id _) hflat (by
      intro x hx
      have h1 : dist x x₀ ≤ ρ := by
        have := hcl hx
        rwa [mem_closedBall, Complex.dist_of_im_eq (by simp)] at this
      refine ⟨r' - ρ, by linarith, fun t ht => ?_⟩
      have h2 : t ∈ ball x₀ r' := by
        rw [Real.dist_eq, abs_le] at h1
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2, h1.1, h1.2]
      have h3 := (hm.2.2 t (disjoint_left.1 hd h2)).sub (hm2.2.2 t (by simp [flat]))
      rw [value_const hv hd h2] at h3
      simp only [mul_zero, sub_zero]
      rw [show (flat (b.value x₀)).value t = b.value x₀ from rfl, sub_self] at h3
      exact h3)
  have e : ∀ g : HField, coordField (hb x₀ ρ) (fun z => z) (fun _ => 0) (chi k) g = restrictField (hb x₀ ρ) g := fun g => by
    unfold coordField
    simp only [mul_zero]
    exact N27_3Fin.pullAdd_self hsub g
  have h' := h.1
  simp only [funext e] at h'
  exact h'

/-! ### The exhaustion -/

section Exh

variable {x₀ r ρ : ℝ}

/-- The level `n` of the half-disc of radius `ρ`. -/
def dl (x₀ r ρ : ℝ) (n : ℕ) : Window :=
  ⟨{w | 1 / ((n : ℝ) + 2) < w.im} ∩ ball (x₀ : ℂ) (ρ - (ρ - r) / ((n : ℝ) + 2)),
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball⟩

theorem mem_dl {n : ℕ} {w : ℂ} : w ∈ points (dl x₀ r ρ n) ↔
    1 / ((n : ℝ) + 2) < w.im ∧ dist w x₀ < ρ - (ρ - r) / ((n : ℝ) + 2) := Iff.rfl

theorem closure_dl (n : ℕ) : closure (points (dl x₀ r ρ n)) ⊆
    {w | 1 / ((n : ℝ) + 2) ≤ w.im} ∩ closedBall (x₀ : ℂ) (ρ - (ρ - r) / ((n : ℝ) + 2)) :=
  closure_minimal (fun _ hw => ⟨(mem_dl.1 hw).1.le, (mem_dl.1 hw).2.le⟩)
    ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)

theorem one_div_step (n : ℕ) : 1 / (((n + 1 : ℕ) : ℝ) + 2) < 1 / ((n : ℝ) + 2) :=
  one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)

theorem dl_compact (n : ℕ) : IsCompact (closure (points (dl x₀ r ρ n))) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure ((closure_dl n).trans inter_subset_right)

theorem dl_step (hr : r < ρ) (n : ℕ) : insideCompactly (dl x₀ r ρ n) (dl x₀ r ρ (n + 1)) := by
  refine ⟨dl_compact n, fun w hw => mem_dl.2 ?_⟩
  obtain ⟨h1, h2⟩ := closure_dl n hw
  have h3 := one_div_step n
  refine ⟨h3.trans_le h1, (mem_closedBall.1 h2).trans_lt ?_⟩
  rw [div_eq_mul_one_div (ρ - r), div_eq_mul_one_div (ρ - r)]
  nlinarith

theorem dl_mono (hr : r < ρ) : Monotone fun n => points (dl x₀ r ρ n) :=
  monotone_nat_of_le_succ fun n => subset_closure.trans (dl_step hr n).2

theorem dl_sub (hr : r < ρ) (n : ℕ) : points (dl x₀ r ρ n) ⊆ hBall x₀ ρ := fun w hw => by
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have h1 : 0 < (ρ - r) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
  exact ⟨h0.trans (mem_dl.1 hw).1, (mem_dl.1 hw).2.trans (by linarith)⟩

theorem exists_dl (hr : r < ρ) {w : ℂ} (hw : w ∈ hBall x₀ r) : ∃ n, w ∈ points (dl x₀ r ρ n) := by
  have h0 : 0 < w.im := hw.1
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / w.im)
  refine ⟨n, mem_dl.2 ⟨?_, (mem_ball.1 hw.2).trans_le ?_⟩⟩
  · rw [div_lt_comm₀ (by positivity) h0]; linarith
  · have h1 : (ρ - r) / ((n : ℝ) + 2) ≤ ρ - r := div_le_self (by linarith) (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

theorem levels_dl (hr : r < ρ) {m : ℕ} (hz : z ∈ points (dl x₀ r ρ m)) : Levels (fun n => dl x₀ r ρ (n + m)) z where
  mem n := dl_mono hr (Nat.le_add_left m n) hz
  conn n := ⟨⟨z, dl_mono hr (Nat.le_add_left m n) hz⟩, ((convex_halfSpace_im_gt _).inter (convex_ball _ _)).isPreconnected⟩
  step n := by
    have := dl_step (x₀ := x₀) hr (n + m)
    rwa [show n + m + 1 = n + 1 + m by ring] at this
  inH n := ⟨dl_compact _, (dl_step hr _).2.trans ((dl_sub hr _).trans inter_subset_left)⟩

end Exh

/-- An exit position is in the closure of its window. -/
theorem Exits.closure {D : ℕ → Window} {x : ℝ → ℂ} {I : Set ℝ} {e : ℕ → ℂ} {T : ℕ → ℝ} (h : Exits D x I e T) (hP : Path z x I)
    (n : ℕ) : e n ∈ _root_.closure (points (D n)) := by
  rw [h.eq n]
  have h1 := ((hP.cont _ (h.mem n)).continuousAt (hP.op.mem_nhds (h.mem n))).tendsto
  exact mem_closure_of_tendsto (b := 𝓝[<] (T n)) (h1.mono_left nhdsWithin_le_nhds) (by
    filter_upwards [self_mem_nhdsWithin] with t ht using h.before n t ht)

end IGBlueprint.Lib.N43_2Fin
