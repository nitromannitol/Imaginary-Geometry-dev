import IGBlueprint.Lib.N37_4FinHtsSid
import IGBlueprint.Lib.N37_4FinHtsTrn
import IGBlueprint.Lib.N37_4FinLawMeaG

/-!
# Node 37.4, heights at a tip: the reading at the tip time, from the means of earlier times

`StgVal p e s W u`: on `W` the function `u` has at the banks the values of the exterior mean of the time `s`. `arc_right`, `arc_left`: then the
reading of `u` in the chart of a later time `T` has the limit `λ` on the right bank and `-λ` on the left bank, at the points which are drawn
before `s`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis Lam Gm Gm_spec Psi_step Psi_step_int)
open IGBlueprint.Lib.N29_8Fin (reading reading_left reading_right)

variable {e : PlaneRay} {p : Seed} {W : Set ℂ} {u : ℂ → ℝ} {s s₀ t₀ w y : ℝ} {c : ℝ≥0} {R L τ : ℝ → ℝ} {J : Set ℝ}

/-- The values of `u` at the banks at the time `s`. -/
def StgVal (p : Seed) (e : PlaneRay) (s : ℝ) (W : Set ℂ) (u : ℂ → ℝ) : Prop :=
  ∀ θ ρ : ℝ, 0 < ρ → MapsTo (fun y => cexp (Psi e s y)) (H ∩ ball (θ : ℂ) ρ) W →
    Tendsto (fun y => u (cexp (Psi e s y)) - e.extMean p s (cexp (Psi e s y))) (𝓝[H] (θ : ℂ)) (𝓝 0)

/-- The reading of `u` in the chart of the time `T`. -/
def urd (p : Seed) (e : PlaneRay) (T : ℝ) (u : ℂ → ℝ) (y : ℂ) : ℝ :=
  u (cexp (Psi e T y)) - (p.A + p.σ) * (Psi e T y).im - p.b * (Psi e T y).re - p.σ * Lam e T (y, y)

/-- **From the time `s` to a later time.** -/
theorem arc_core (h : Fine e) (hu : StgVal p e s W u) (hJ : IsOpen J) (hJo : OrdConnected J)
    (hv : ∀ y ∈ J, Vis e (s + c) (y : ℂ) ∧ Psi e (s + c) (y : ℂ) = e.tipLog (τ y)) (hτ : ∀ y ∈ J, τ y ≤ s) (hi : InjOn τ J)
    {g : ℝ → ℝ} (gm : ∀ y ∈ J, Tendsto (Gm e s c) (𝓝[H] (y : ℂ)) (𝓝[H] (g y : ℂ))) (hy : y ∈ J) {ρ ℓ : ℝ} (hρ : 0 < ρ)
    (hW : MapsTo (fun y => cexp (Psi e (s + c) y)) (H ∩ ball (y : ℂ) ρ) W) (hr : Tendsto (reading e p s) (𝓝[H] (g y : ℂ)) (𝓝 ℓ)) :
    Tendsto (urd p e (s + c) u) (𝓝[H] (y : ℂ)) (𝓝 ℓ) := by
  have E := step_edge h hJ hJo hv hτ
  have ht := step_turn h hJ hJo hv hτ hi y hy
  obtain ⟨g', -, -, hg'⟩ := E.exists_val
  have hNB := Lfa.neBot_real y
  have hgg : (g' y : ℂ) = g y := tendsto_nhds_unique ((hg' y hy).1.mono_right nhdsWithin_le_nhds) ((gm y hy).mono_right nhdsWithin_le_nhds)
  obtain ⟨δ, hδ, h1⟩ := (hg' y hy).2.2 ρ hρ
  rw [hgg] at h1
  have h2 := (hu (g y) δ hδ (fun z hz => by
    obtain ⟨z', hz', rfl⟩ := h1 ⟨hz.2, hz.1⟩
    show cexp (Psi e s (Gm e s c z')) ∈ W
    rw [← Psi_step_int h.gen s c hz'.2]
    exact hW ⟨hz'.2, hz'.1⟩)).comp (gm y hy)
  have h3 := ((h2.add (hr.comp (gm y hy))).sub (ht.const_mul p.σ))
  rw [zero_add, mul_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply, urd, reading]
  rw [Psi_step_int h.gen s c hz]
  ring

/-- **The right bank.** -/
theorem arc_right (hp : p.good) (h : Ln e) (La : Lst e (s + c) s₀ t₀) (B : Bks e (s + c) s₀ t₀ w R L) (ha : Aft s₀ t₀ s)
    (hu : StgVal p e s W u) (hy : y ∈ Ioo (-e.U (s + c)) w) (hs : R y < s) {ρ : ℝ} (hρ : 0 < ρ)
    (hW : MapsTo (fun y => cexp (Psi e (s + c) y)) (H ∩ ball (y : ℂ) ρ) W) :
    Tendsto (urd p e (s + c) u) (𝓝[H] (y : ℂ)) (𝓝 (lam p.q)) := by
  have hsT : s ≤ s + c := by simp
  have hfr := La.fresh h hsT ha
  obtain ⟨w', R', L', B'⟩ := exists_banks h hfr (La.low hsT ha)
  set J : Set ℝ := Ioo (-e.U (s + c)) w ∩ R ⁻¹' Iio s with hJd
  have hJ : IsOpen J := B.Rc.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hJo : OrdConnected J := ⟨fun a ha b hb x hx => by
    have h1 : x ∈ Ioo (-e.U (s + c)) w := ⟨ha.1.1.trans_le hx.1, hx.2.trans_lt hb.1.2⟩
    exact ⟨h1, (B.Rm.antitoneOn ha.1 h1 hx.1).trans_lt ha.2⟩⟩
  have hv : ∀ y ∈ J, Vis e (s + c) (y : ℂ) ∧ Psi e (s + c) (y : ℂ) = e.tipLog (R y) := fun y hy => B.Rv y hy.1
  have hτ : ∀ y ∈ J, R y ≤ s := fun y hy => le_of_lt hy.2
  obtain ⟨g, g1, g2, g3⟩ := step_val h.fine (step_edge h.fine hJ hJo hv hτ)
  have hyJ : y ∈ J := ⟨hy, hs⟩
  have h1 := B'.side_right h hfr hJ g1 g2 (τ := R) (fun y hy => by
    rw [← (g3 y hy).1, ← Psi_step h.fine.gen s c (hv y hy).1]; exact (hv y hy).2)
    (fun y hy => ⟨hy.2, fun r h1 h2 => B.Rl y hy.1 r h1 (h2.trans hsT)⟩) (B.Rm.mono inter_subset_left) y hyJ
  refine arc_core h.fine hu hJ hJo hv hτ (B.Rm.injOn.mono inter_subset_left) (fun y hy => (g3 y hy).2) hyJ hρ hW
    (reading_right h.fine.gen hp ⟨by linarith [h1.1], ?_⟩)
  have := B'.vX
  linarith [h1.2]

/-- **The left bank.** -/
theorem arc_left (hp : p.good) (h : Ln e) (La : Lst e (s + c) s₀ t₀) (B : Bks e (s + c) s₀ t₀ w R L) (ha : Aft s₀ t₀ s)
    (hu : StgVal p e s W u) (hy : y ∈ Ioo (w - 2 * π) (-e.U (s + c))) (hs : L (y + 2 * π) < s) {ρ : ℝ} (hρ : 0 < ρ)
    (hW : MapsTo (fun y => cexp (Psi e (s + c) y)) (H ∩ ball (y : ℂ) ρ) W) :
    Tendsto (urd p e (s + c) u) (𝓝[H] (y : ℂ)) (𝓝 (-lam p.q)) := by
  have hsT : s ≤ s + c := by simp
  have hfr := La.fresh h hsT ha
  obtain ⟨w', R', L', B'⟩ := exists_banks h hfr (La.low hsT ha)
  have hm : MapsTo (fun y : ℝ => y + 2 * π) (Ioo (w - 2 * π) (-e.U (s + c))) (Ioo w (-e.U (s + c) + 2 * π)) := fun y hy =>
    ⟨by simp only; linarith [hy.1], by simp only; linarith [hy.2]⟩
  have hLm : StrictMonoOn (fun y => L (y + 2 * π)) (Ioo (w - 2 * π) (-e.U (s + c))) := fun a ha b hb hab =>
    B.Lm (hm ha) (hm hb) (by simp only; linarith)
  have hLc : ContinuousOn (fun y => L (y + 2 * π)) (Ioo (w - 2 * π) (-e.U (s + c))) := B.Lc.comp (by fun_prop) hm
  set J : Set ℝ := Ioo (w - 2 * π) (-e.U (s + c)) ∩ (fun y => L (y + 2 * π)) ⁻¹' Iio s with hJd
  have hJ : IsOpen J := hLc.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hJo : OrdConnected J := ⟨fun a ha b hb x hx => by
    have h1 : x ∈ Ioo (w - 2 * π) (-e.U (s + c)) := ⟨ha.1.1.trans_le hx.1, hx.2.trans_lt hb.1.2⟩
    exact ⟨h1, (hLm.monotoneOn h1 hb.1 hx.2).trans_lt hb.2⟩⟩
  have hv : ∀ y ∈ J, Vis e (s + c) (y : ℂ) ∧ Psi e (s + c) (y : ℂ) = e.tipLog (L (y + 2 * π)) := fun y hy => B.left_arc hy.1
  have hτ : ∀ y ∈ J, L (y + 2 * π) ≤ s := fun y hy => le_of_lt hy.2
  obtain ⟨g, g1, g2, g3⟩ := step_val h.fine (step_edge h.fine hJ hJo hv hτ)
  have hyJ : y ∈ J := ⟨hy, hs⟩
  have h1 := B'.side_left h hfr hJ g1 g2 (τ := fun y => L (y + 2 * π)) (fun y hy => by
    rw [← (g3 y hy).1, ← Psi_step h.fine.gen s c (hv y hy).1]; exact (hv y hy).2)
    (fun y hy => ⟨hy.2, fun r h1 h2 => B.Ll _ (hm hy.1) r h1 (h2.trans hsT)⟩) (hLm.mono inter_subset_left) y hyJ
  refine arc_core h.fine hu hJ hJo hv hτ (hLm.injOn.mono inter_subset_left) (fun y hy => (g3 y hy).2) hyJ hρ hW
    (reading_left h.fine.gen hp ⟨?_, by linarith [h1.2]⟩)
  have := B'.vX
  linarith [h1.1]

end IGBlueprint.Lib.N37_4Fin
