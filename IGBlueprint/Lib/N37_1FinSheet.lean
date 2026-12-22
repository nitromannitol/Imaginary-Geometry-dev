import IGBlueprint.Lib.N37_1FinDefs

/-!
# Node 37.1: a plane ray as a flow path of the field of the domain, on every sheet

`Lab.up`: the disc with another number of the sheet. The field of the disc changes by a constant, so the same ray has another angle
(`Gd.up`, `Fits.up`, `ln_up`). `fl_of`: hence the ray is a flow path for each logarithm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N31_6Fin (turn)

/-- The next sheets. -/
def up (L : Lab) (n : ℤ) : Lab := ⟨L.q, L.ρ, L.N + n⟩

variable {L : Lab} {U : Window}

theorem ok_up (h : L.ok U) (n : ℤ) : (up L n).ok U := h

theorem log_up (n : ℤ) (z : ℂ) : (up L n).sh.log z = L.sh.log z + turn n := by
  show Complex.log (ratC L.q - 0) + Complex.log ((z - 0) / (ratC L.q - 0)) + fullTurn * ((L.N + n : ℤ) : ℂ) * Complex.I =
    Complex.log (ratC L.q - 0) + Complex.log ((z - 0) / (ratC L.q - 0)) + fullTurn * (L.N : ℂ) * Complex.I +
      fullTurn * n * Complex.I
  push_cast; ring

/-- The change of the field on the sheet. -/
theorem field_up (hL : L.ok U) (p : Seed) (h : Fld U) (n : ℤ) :
    (up L n).sh.field L.win p h = shift (L.sh.field L.win p h) (-p.A * (fullTurn * n)) := by
  refine N25_2.fld_ext fun ψ => ?_
  rw [N25_2Pin.shift_apply]
  show restrictField L.win h ψ + regular L.win ((up L n).sh.insertion p) ψ =
    restrictField L.win h ψ + regular L.win (L.sh.insertion p) ψ + _
  have h1 := continuousOn_insertion hL.over p
  have h2 : (up L n).sh.insertion p = fun z => L.sh.insertion p z + -p.A * (fullTurn * n) := funext fun z => by
    unfold Sheet.insertion
    rw [log_up]
    have e : turn n = ((fullTurn * n : ℝ) : ℂ) * Complex.I := by unfold turn; push_cast; ring
    have e1 : (L.sh.log z + turn n).im = (L.sh.log z).im + fullTurn * n := by rw [e]; simp
    have e2 : (L.sh.log z + turn n).re = (L.sh.log z).re := by rw [e]; simp
    rw [e1, e2]; ring
  have h5 : ContinuousOn (fun z => L.sh.insertion p z + -p.A * (fullTurn * n)) (points L.win) :=
    h1.add continuousOn_const
  rw [h2, N25_2.regular_apply (h5.locallyIntegrableOn L.win.isOpen.measurableSet),
    N25_2.regular_apply (h1.locallyIntegrableOn L.win.isOpen.measurableSet)]
  have h3 := N21_2Fin.integrable_mul_test h1 ψ
  have h4 := (N21_2Fin.integrable_test ψ).const_mul (-p.A * (fullTurn * n))
  simp only [add_mul (L.sh.insertion p _)]
  rw [integral_add h3 h4, integral_const_mul, add_assoc]
  rfl

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w : ℂ}
  {h : Fld U} {g : PlaneField}

/-- The angle of the ray on the sheet `n`. -/
def angUp (p : Seed) (φ : ℝ) (n : ℤ) : ℝ := φ + p.A * (fullTurn * n) / p.σ

theorem angUp_eq (hp : p.good) (hk : flowing p.q) (φ : ℝ) (n : ℤ) :
    angUp p φ n = φ + ((-n : ℤ) : ℝ) * period p.q / p.σ + (n : ℤ) * p.r / p.σ := by
  have hσ := (σ_pos hp hk.2).ne'
  have ht : (fullTurn : ℝ) ≠ 0 := by unfold fullTurn; positivity
  have h1 : period p.q = p.σ * fullTurn := by unfold period fullTurn Seed.σ; ring
  unfold angUp Seed.A
  rw [h1]
  field_simp
  push_cast; ring

/-- The plane field on the sheet `n`. -/
def gUp (p : Seed) (g : PlaneField) (n : ℤ) : PlaneField := shift g (-(p.A * (fullTurn * n)))

theorem gd_up (hg : Gd hk hG F φ w g) (n : ℤ) : Gd hk hG F (angUp p φ n) w (gUp p g n) := hg.shift _

theorem ln_up (hk : flowing p.q) (n : ℤ) (z : ℂ) : ln F (angUp p φ n) z (gUp p g n) = ln F φ z g := ln_shift hk _ _ z g

theorem fits_up (hL : L.ok U) (hf : Fits p.q p h L g) (n : ℤ) : Fits p.q p h (up L n) (gUp p g n) := by
  show fieldCongr _ ((up L n).sh.field L.win p h) (restrictField L.win (gUp p g n))
  rw [field_up hL, gUp, restrict_shift le_top, neg_mul]
  obtain ⟨j, hj⟩ := hf
  exact ⟨j, by rw [hj, N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_comm]⟩

/-- **A path which follows a ray of the disc is a flow path.** -/
theorem fl_of (hL : L.ok U) (hg : Gd hk hG F φ w g) (hf : Fits p.q p h L g) {i : ℕ} {u : ℝ → ℂ} {x t : ℝ}
    (hgm : Germ (ex u) (ln F φ (sk w i) g) x t) (hx : Complex.exp (u x) ∈ points L.win)
    (hlog : L.sh.log (Complex.exp (u x)) = u x) : Fl hk hG F φ w p h u x := by
  have hpos : ln F φ (sk w i) g t = Complex.exp (u x) := hgm.pos
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 L.win.isOpen _ hx
  obtain ⟨j, s, s', h1, -, h2, h3⟩ := hg.cov i t ε hε
  rw [hpos] at h3
  exact ⟨L, g, j, s, s', hL, hg, hf, hx, hlog, h1, fun q hq => hεL (h3 ⟨q, hq, rfl⟩), hgm.trans h2⟩

/-- The same on every sheet. -/
theorem fl_up (hL : L.ok U) (hg : Gd hk hG F φ w g) (hf : Fits p.q p h L g) (n : ℤ) {i : ℕ} {u : ℝ → ℂ} {x t : ℝ}
    (hgm : Germ (ex u) (ln F φ (sk w i) g) x t) (hx : Complex.exp (u x) ∈ points L.win)
    (hlog : L.sh.log (Complex.exp (u x)) + turn n = u x) : Fl hk hG F (angUp p φ n) w p h u x := by
  refine fl_of (L := up L n) (ok_up hL n) (gd_up hg n) (fits_up hL hf n) (i := i) (t := t) ?_ hx ?_
  · rw [ln_up hk]; exact hgm
  · rw [log_up]; exact hlog

end IGBlueprint.Lib.N37_1Fin
