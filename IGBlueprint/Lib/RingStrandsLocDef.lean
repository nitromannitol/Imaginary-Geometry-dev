import IGBlueprint.Lib.RingStrandsDef

/-!
# Localisation: the pieces

The line from `0` is stopped at the time zero. Windows are put on a bank of its past, as near to the tip as wanted. In
every window the line from a given dense set of seeds merges into the past with a fixed probability.
`TrialLoc` and `TipSeats` are about one outcome or one path, `NullLoc` is measurability, `LocRec` is the estimate
over one past, and `LocInv` is the change of scale.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal Real

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N27_1Fin (Bk)
open IGBlueprint.Lib.N29_7Fin (Psi)
open IGBlueprint.Lib.N21_2Fin (planeField)

/-- The path `y` merges into `x` at a time of `x` in `[c - ε, c]`, and stays within `ε` of `x c` until then. -/
def LocJoin (x y : ℝ → ℂ) (c ε : ℝ) : Prop :=
  ∃ s ∈ Icc (c - ε) c, ∃ t, Mat x y s t ∧ ∀ r ≤ t, y r ∈ closedBall (x c) ε

/-- **Piece 1a: the event is measurable up to null sets.** -/
def NullLoc : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ (θ : ℝ) (z w : ℂ) (c ε : ℝ),
    NullMeasurableSet {h | LocJoin (ln F θ z h) (ln F θ w h) c ε} (plaw (sd k))

/-- **Piece 1b: what a trial with gap zero gives.** The paths `x`, `y` have the same tail from the times `s`, `t` on, the
visit of `x` at the time `s` is isolated in its past, `y` does not meet this past before the time `t`, and it is in `O`. -/
def TrialLoc : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ (θ : ℝ) {z w : ℂ}
    {S T : PlaneField → Ray}, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id S →
    (∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F θ z h).addIndex j).sequence) →
    RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) w θ id T →
    (∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, T h = ((ray F θ w h).addIndex j).sequence) →
    ∀ᵐ h ∂plaw (sd k), ∀ (d : Side) (q : ℝ) (O : Set ℂ),
      (Passage.ray ⊤ z (S h) k θ).trial (Passage.ray ⊤ w (T h) k θ) k d q O →
      ∃ s < q, ∃ t, Mat (ln F θ z h) (ln F θ w h) s t ∧
        (∀ M ∈ 𝓝 s, ln F θ z h s ∉ closure (ln F θ z h '' (Iic q \ M))) ∧
        (∀ r < t, ln F θ w h r ∉ ln F θ z h '' Iic q) ∧ ∀ r ≤ t, ln F θ w h r ∈ O

/-- The windows `y` with the seats `Y (n j)` on the bank `d` of the past `e` are near the tip, in place and in time. -/
structure NearTip (Λ ε : ℝ) (d : Side) (e : PlaneRay) (Y : ℕ → ℂ) {m : ℕ} (n : Fin m → ℕ) (y : Fin m → ℂ) : Prop where
  apart : Apart Λ y
  bank : ∀ j, ∀ x : ℝ, |x| ≤ Λ * (y j).im → (y j).re + x ∈ Bk d e 0
  seat : ∀ j, cexp (Psi e 0 (y j)) = Y (n j)
  place : ∀ j, ∀ v : ℂ, 0 ≤ v.im → ‖v‖ ≤ 2 * (y j).im → cexp (Psi e 0 ((y j).re + v)) ∈ ball (e.η 0) ε
  time : ∀ j, ∀ x : ℝ, |x| ≤ 2 * (y j).im → ∃ r ∈ Icc (-ε) 0, Psi e 0 (((y j).re + x : ℝ) : ℂ) = e.tipLog r

/-- **Piece 1c: there is room near the tip** for any number of windows, with seats in a given dense set. -/
def TipSeats : Prop :=
  ∀ e : PlaneRay, N29_7Fin.Fine e → ∀ (m : ℕ) (Λ ε : ℝ), 1 ≤ Λ → 0 < ε → ∀ Y : ℕ → ℂ, DenseRange Y →
    ∃ (d : Side) (n : Fin m → ℕ) (y : Fin m → ℂ), NearTip Λ ε d e Y n y

/-- The almost sure properties of a plane field which are used over one past: those of `GoodF`, and `TrialLoc`. -/
structure GoodL {k : ℝ} (hk : flowing k) (F : WPField (sd k).r → PlaneRay) (θ : ℝ) (Y : ℕ → ℂ) (J : PlaneField → ℤ)
    (T : ℕ → PlaneField → Ray) (h : PlaneField) : Prop where
  good : GoodF hk F θ Y J T h
  trial : ∀ (n : ℕ) (d : Side) (O : Set ℂ),
    (Passage.ray ⊤ 0 ((ray F θ 0 h).addIndex (J h)).sequence k θ).trial (Passage.ray ⊤ (Y n) (T n h) k θ) k d 0 O →
    ∃ s < 0, ∃ t, Mat (ln F θ 0 h) (ln F θ (Y n) h) s t ∧
      (∀ M ∈ 𝓝 s, ln F θ 0 h s ∉ closure (ln F θ 0 h '' (Iic 0 \ M))) ∧
      (∀ r < t, ln F θ (Y n) h r ∉ ln F θ 0 h '' Iic 0) ∧ ∀ r ≤ t, ln F θ (Y n) h r ∈ O

/-- **Piece 1d: the estimate over one past.** The constants depend on `k` only. -/
def LocRec : Prop :=
  ∀ {k : ℝ} (hk : flowing k), ∃ p' c C₁ Λ₁ : ℝ, 0 < p' ∧ p' ≤ 1 ∧ 0 < c ∧ 0 < C₁ ∧ 1 ≤ Λ₁ ∧
    ∀ {Λ ε : ℝ}, Λ₁ ≤ Λ → 0 < ε → ∀ {m : ℕ} {d : Side} {e : PlaneRay} {y : Fin m → ℂ} {n : Fin m → ℕ}
      {F : WPField (sd k).r → PlaneRay} {θ : ℝ} {Y : ℕ → ℂ} {J : PlaneField → ℤ} {T : ℕ → PlaneField → Ray}
      {μ : Measure PlaneField}, N29_7Fin.Fine e → NearTip Λ ε d e Y n y →
      volume {t ∈ Bk d e 0 | ¬ Iso e 0 t} = 0 →
      Measurable J → (∀ i, Measurable (T i)) → (∀ᵐ h ∂μ, GoodL hk F θ Y J T h) →
      (∀ᵐ h ∂μ, e.absolute 0 = (ray F θ 0 h).absolute 0) →
      μ.map (fun h => restrictField (ow e) (lft k θ (J h) h)) =
        (gffLaw dWin (wM k e)).map (planeField (ow e) e (sd k) 0) →
      μ {h | ∀ i, ¬ LocJoin (ln F θ 0 h) (ln F θ (Y i) h) 0 ε} ≤
        ENNReal.ofReal (C₁ * m * Real.exp (-c * Λ ^ 2) + (1 - p') ^ m)

/-- Localisation for the line from `0` at the time zero, with any dense sequence of seeds. -/
def LocCore : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ (θ ε : ℝ), 0 < ε →
    ∀ Y : ℕ → ℂ, DenseRange Y → ∀ᵐ h ∂plaw (sd k), ∃ n, LocJoin (ln F θ 0 h) (ln F θ (Y n) h) 0 ε

/-- **Piece 1e: the change of place and scale.** -/
def LocInv : Prop := NullLoc → LocCore → LocalJoin

end IGBlueprint.Lib.RingStrands
