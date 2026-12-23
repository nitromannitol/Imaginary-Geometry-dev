import IGBlueprint.Lib.Stm54_2
import IGBlueprint.S54SourceData
import IGBlueprint.S54OuterData
import IGBlueprint.Lib.N52_1FinSor
import IGBlueprint.Lib.N54_1FinDefs

/-!
# Node 54.2: the steps, and the frozen statement from them

`Meet f g`: two lines have a common point. `Folds e m`: the lifted line of the ray `e` meets its translate by `m` turns.
For `1 ≤ m` this is a point with `m + 1` visits.

`Order`, `Height`: the lines are ordered, and lines which meet have a height difference below `2 lp`.
`Count`: the number of visits from the translates which meet.
`First`: the ray has a double point. `ZeroOne`: folds exist almost surely or almost never.
`Over`: if the ray of angle `α` meets its translate by `m` turns, then it meets with positive probability the translate by
`m` turns of a ray of a slightly larger angle `β`. `Under`: if this happens with positive probability, then the ray has
points of the next order.
`n54_2_from`: the frozen statement from these steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_5Fin (Below)

/-- Two lines have a common point. -/
def Meet (f g : ℝ → ℂ) : Prop := ∃ s t, f s = g t

/-- The line of the ray meets its translate by `m` turns. -/
def Folds (e : PlaneRay) (m : ℤ) : Prop := Meet e.tipLog (deck m ∘ e.tipLog)

/-- The conclusion of 54.1 for a line `f` below a line `g`, with the added chord above `g`. -/
def Reach (k b : ℝ) (f g : ℝ → ℂ) : Prop := ∀ s t x : ℝ × ℝ,
  let j : PostGate := ⟨⟨univ, f, fun _ _ => 0, 0⟩, ⟨univ, g, fun _ _ => 0, 0⟩, s, t, x⟩
  j.valid → j.reaches k b .left

/-- A version of the rays of the plane field, and samples of all angles. -/
structure Frame (p : Seed) (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray) : Prop where
  version : PlaneVersion p Φ
  smp : ∀ α, N29_12Fin.Smp p Φ α (S α)

/-- **Step 1.** -/
def Order (p : Seed) : Prop :=
  ∀ᵐ e ∂p.rayLaw, Nice e ∧ N29_7Fin.Fine e ∧ Below e.tipLog (deck 1 ∘ e.tipLog)

/-- **Step 2.** -/
def Height (p : Seed) : Prop := ∀ᵐ e ∂p.rayLaw, ∀ m : ℤ, 0 < m → Folds e m → m * p.r < 2 * lp p.q

/-- **Step 3.** -/
def Count : Prop := ∀ e : PlaneRay, Nice e → N29_7Fin.Fine e → Below e.tipLog (deck 1 ∘ e.tipLog) →
  ∀ m : ℕ, (∀ n : ℤ, Folds e n → n ≤ m) → Folds e m → planeMultiplicity e (m + 1)

/-- **Step 4.** -/
def First (p : Seed) : Prop := ∀ᵐ e ∂p.rayLaw, Folds e 1

/-- **Step 5.** -/
def ZeroOne (p : Seed) : Prop := ∀ m : ℤ, ¬ (∀ᵐ e ∂p.rayLaw, ¬ Folds e m) → ∀ᵐ e ∂p.rayLaw, Folds e m

/-- **Step 6.** -/
def Over (p : Seed) : Prop := ∀ (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray), Frame p Φ S →
  ∀ α β : ℝ, β - α ∈ Ioo 0 (p.r / p.σ) → ∀ m : ℤ, 1 ≤ m → m * p.r + (β - α) * p.σ < 2 * lp p.q →
    (∀ᵐ e ∂p.rayLaw, Folds e m) → (∀ᵐ e ∂p.rayLaw, ¬ Folds e (m + 1)) →
      ¬ ∀ᵐ h ∂plaw p, ¬ Meet (lf p S h α 0) (lf p S h β m)

/-- **Step 7.** -/
def Under (p : Seed) : Prop := ∀ (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray), Frame p Φ S →
  ∀ α β : ℝ, β - α ∈ Ioo 0 (p.r / p.σ) → ∀ m : ℤ, 1 ≤ m → (m + 1) * p.r < 2 * lp p.q →
    (∀ᵐ e ∂p.rayLaw, ¬ Folds e (m + 1)) → ∀ᵐ h ∂plaw p, ¬ Meet (lf p S h β (-1)) (lf p S h α m)

theorem exists_frame {p : Seed} (hp : p.good) (hk : p.q < 4) : ∃ Φ S, Frame p Φ S := by
  obtain ⟨Φ, hΦ⟩ := N29_2Closed.exists_planeVersion_of_good frozen27_5 N28_2Proof.n28_2 hp hk
  choose S hS using exists_smp hp hk hΦ
  exact ⟨Φ, S, hΦ, hS⟩

/-- One more period in the angle is one more turn. -/
theorem ae_shift {p : Seed} (hp : p.good) (hk : p.q < 4) {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
    (F : Frame p Φ S) (α : ℝ) : ∀ᵐ h ∂plaw p, ∀ i : ℤ, lf p S h (α + p.r / p.σ) i = lf p S h α (1 + i) := by
  have hσ := σ_pos hp hk
  have := isProb_plaw hp
  have hid : HasLawOn (plaw p) id (plaw p) := ⟨aemeasurable_id, Measure.map_id⟩
  have hgen : ∀ᵐ y ∂entrance p, y.1.generated :=
    N28_4Fin.Rk.ae_entrance_fst hp ((N24_5.planeLaw_rayLaw hp).2.1.mono fun e he => he.1)
  have h1 := N29_2.raySample_reindex hp hσ.ne' (F.smp α).sample hgen 1
  rw [Int.cast_one, one_mul] at h1
  filter_upwards [N52_1Fin.sample_unique hp F.version hid (F.smp (α + p.r / p.σ)).sample h1] with h hh i
  have h2 := N29_2.logLine_reindex (p := p) hσ.ne' ⊤ (S α h) α i 1
  rw [Int.cast_one, one_mul] at h2
  unfold lf
  rw [hh, h2]

/-- **All folds below the bound exist.** -/
theorem folds_all {p : Seed} (hp : p.good) (hk : p.q < 4) (h4 : First p) (h5 : ZeroOne p) (h6 : Over p) (h7 : Under p) :
    ∀ m : ℕ, ((m : ℝ) + 1) * p.r < 2 * lp p.q → ∀ᵐ e ∂p.rayLaw, Folds e (m + 1) := by
  have hr := r_pos hp
  have hσ := σ_pos hp hk
  intro m
  induction m with
  | zero => intro _; unfold First at h4; simpa using h4
  | succ m ih =>
    intro hm
    push_cast at hm ⊢
    have h1 := ih (by nlinarith)
    by_contra hcon
    have h2 : ∀ᵐ e ∂p.rayLaw, ¬ Folds e ((m : ℤ) + 1 + 1) := by
      by_contra h3; exact hcon (h5 _ h3)
    obtain ⟨Φ, S, F⟩ := exists_frame hp hk
    have hd : 0 < p.r / p.σ := div_pos hr hσ
    have e1 : (p.r / p.σ / 2) * p.σ = p.r / 2 := by field_simp
    refine h6 Φ S F 0 (p.r / p.σ / 2) ⟨by linarith, by linarith⟩ (m + 1) (by omega) ?_ h1 h2 ?_
    · push_cast
      rw [sub_zero, e1]; nlinarith
    · have h3 := h7 Φ S F (p.r / p.σ / 2) (0 + p.r / p.σ) ⟨by linarith, by linarith⟩ (m + 1) (by omega) (by
        push_cast; linarith) h2
      filter_upwards [h3, ae_shift hp hk F 0] with h a b
      rwa [b] at a

/-- **The frozen statement of 54.2 from the steps.** -/
theorem n54_2_from (h1 : ∀ p : Seed, p.good → p.q < 4 → Order p) (h2 : ∀ p : Seed, p.good → p.q < 4 → Height p)
    (h3 : Count) (h4 : ∀ p : Seed, p.good → p.q < 4 → p.r < 2 * lp p.q → First p)
    (h5 : ∀ p : Seed, p.good → p.q < 4 → ZeroOne p) (h6 : ∀ p : Seed, p.good → p.q < 4 → Over p)
    (h7 : ∀ p : Seed, p.good → p.q < 4 → Under p) : IGBlueprint.Lib.Stm.n54_2 := by
  intro k r μ hk hr
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  let p : Seed := ⟨k, r / lam k - 2, -μ * Real.sqrt k⟩
  have hp : p.good := ⟨hk.1, by show -2 < r / lam k - 2; linarith [div_pos hr.1 hl]⟩
  have hpr : p.r = r := by
    show (r / lam k - 2 + 2) * lam k = r
    field_simp; ring
  have hlaw : p.rayLaw = wpLaw k (r / lam k - 2) μ := by
    have : p.μ = μ := by
      show -(-μ * Real.sqrt k) / Real.sqrt k = μ
      field_simp
    unfold Seed.rayLaw
    rw [this]
  rw [← hlaw]
  have hr' : p.r < 2 * lp p.q := by rw [hpr]; exact hr.2
  have hB : 1 < 2 * lp k / r := (one_lt_div hr.1).2 hr.2
  have hM : 1 < sourceMax k r := Nat.lt_ceil.2 (by rw [Nat.cast_one]; exact hB)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, sourceMax k r = m + 1 + 1 := ⟨sourceMax k r - 2, by omega⟩
  have hlt : ((m : ℝ) + 1) * p.r < 2 * lp p.q := by
    have h8 : ((m + 1 : ℕ) : ℝ) < 2 * lp k / r := Nat.lt_ceil.1 (show m + 1 < sourceMax k r by omega)
    rw [hpr]
    push_cast at h8
    exact (lt_div_iff₀ hr.1).1 h8
  filter_upwards [h1 p hp hk.2, h2 p hp hk.2, folds_all hp hk.2 (h4 p hp hk.2 hr') (h5 p hp hk.2) (h6 p hp hk.2) (h7 p hp hk.2)
    m hlt] with e a1 a2 a3
  rw [hm]
  refine h3 e a1.1 a1.2.1 a1.2.2 (m + 1) (fun n hn => ?_) (by push_cast; exact a3)
  by_contra hcon
  have h8 : (m : ℤ) + 1 + 1 ≤ n := by push_cast at hcon; omega
  have h9 := a2 n (by omega) hn
  rw [hpr] at h9
  have h10 : ((m : ℝ) + 1 + 1) * r ≤ n * r := mul_le_mul_of_nonneg_right (by exact_mod_cast h8) hr.1.le
  have h11 : 2 * lp k / r ≤ sourceMax k r := Nat.le_ceil _
  rw [hm, div_le_iff₀ hr.1] at h11
  push_cast at h11
  exact absurd (h11.trans h10) (not_le.2 h9)

end IGBlueprint.Lib.N54_2Fin
