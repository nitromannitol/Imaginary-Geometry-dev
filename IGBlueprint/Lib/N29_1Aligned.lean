import IGBlueprint.Lib.BankTest
import IGBlueprint.RayFamilies
import IGBlueprint.Lib.PlaneAlignment

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_1

open IGBlueprint Set

/-- The regular field read in an opening of the time-zero exterior. -/
def openingPullback (e : PlaneRay) (p : Seed) (o : Opening) (H : PlaneField) : Fld (hCap (2 * o.R)) :=
  pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b)
    (pullAdd punctured (localCoord (e.inv 0))
      (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z)) H)

/-- One aligned lift cannot have the same bank reading under two distinct additive constants.
The hypothesis records constant-shift covariance for the two chart changes in `aligned`. -/
theorem eq_zero_of_aligned_shift {e : PlaneRay} {p : Seed} {H : PlaneField} {d : ℝ}
    (hchart : ∀ o : Opening, o.a = e.lifted p.ρ 0 → o.valid →
      openingPullback e p o (shift H d) = shift (openingPullback e p o H) d)
    (h₀ : e.aligned p H) (h₁ : e.aligned p (shift H d)) : d = 0 := by
  obtain ⟨⟨o, ho, hv, hu⟩, hread⟩ := h₀
  have hread₀ := hread o ho hv hu
  have hread₁ := h₁.2 o ho hv hu
  change o.reads p.q (openingPullback e p o (shift H d)) at hread₁
  rw [hchart o ho hv] at hread₁
  exact BankTest.reads_shift hv hread₀ hread₁

/-- The one-turn alignment rule acts on every nonnegative change of the deck index. -/
theorem aligned_add_nat {e : PlaneRay} {p : Seed}
    (hturn : ∀ i : ℤ, ∀ H : PlaneField, (e.addIndex i).aligned p H →
      (e.addIndex (i + 1)).aligned p (shift H p.r))
    {i : ℤ} {H : PlaneField} (hi : (e.addIndex i).aligned p H) (n : ℕ) :
    (e.addIndex (i + n)).aligned p (shift H ((n : ℝ) * p.r)) := by
  induction n with
  | zero => simpa [N25_2Pin.shift_zero] using hi
  | succ n ih =>
    have hn := hturn _ _ ih
    rw [N25_2Pin.shift_shift] at hn
    have hind : i + (n + 1 : ℕ) = (i + n) + 1 := by push_cast; ring
    have hheight : ((n + 1 : ℕ) : ℝ) * p.r = (n : ℝ) * p.r + p.r := by push_cast; ring
    rwa [hind, hheight]

/-- The bank readings on two aligned deck lifts determine their height difference exactly. -/
theorem aligned_height_difference {e : PlaneRay} {p : Seed}
    (hturn : ∀ i : ℤ, ∀ H : PlaneField, (e.addIndex i).aligned p H →
      (e.addIndex (i + 1)).aligned p (shift H p.r))
    (hconstant : ∀ i : ℤ, ∀ (H : PlaneField) (a : ℝ), (e.addIndex i).aligned p H →
      (e.addIndex i).aligned p (shift H a) → a = 0)
    {i j : ℤ} {H : PlaneField} {d : ℝ} (hi : (e.addIndex i).aligned p H)
    (hj : (e.addIndex j).aligned p (shift H d)) : d = ((j - i : ℤ) : ℝ) * p.r := by
  have hordered {a b : ℤ} {g : PlaneField} {c : ℝ} (hab : a ≤ b)
      (ha : (e.addIndex a).aligned p g) (hb : (e.addIndex b).aligned p (shift g c)) :
      c = ((b - a : ℤ) : ℝ) * p.r := by
    obtain ⟨n, hn⟩ := Int.le.dest_sub hab
    have hind : a + (n : ℤ) = b := by omega
    have hnat := aligned_add_nat hturn ha n
    rw [hind] at hnat
    have hb' : (e.addIndex b).aligned p (shift (shift g ((n : ℝ) * p.r)) (c - (n : ℝ) * p.r)) := by
      rw [N25_2Pin.shift_shift, show (n : ℝ) * p.r + (c - (n : ℝ) * p.r) = c by ring]
      exact hb
    have h0 := hconstant b _ _ hnat hb'
    have hcast : ((b - a : ℤ) : ℝ) = (n : ℝ) := by exact_mod_cast hn
    rw [hcast]
    linarith
  rcases le_total i j with h | h
  · exact hordered h hi hj
  · have hi' : (e.addIndex i).aligned p (shift (shift H d) (-d)) := by
      rwa [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
    have he := hordered h hj hi'
    push_cast at he ⊢
    linarith

/-- Two constants strictly less than a period apart cannot align lifts of the same ray. -/
theorem no_aligned_height_between {e : PlaneRay} {p : Seed} (hr : 0 < p.r)
    (hturn : ∀ i : ℤ, ∀ H : PlaneField, (e.addIndex i).aligned p H →
      (e.addIndex (i + 1)).aligned p (shift H p.r))
    (hconstant : ∀ i : ℤ, ∀ (H : PlaneField) (a : ℝ), (e.addIndex i).aligned p H →
      (e.addIndex i).aligned p (shift H a) → a = 0)
    {i j : ℤ} {H : PlaneField} {d : ℝ} (hd : 0 < d) (hdr : d < p.r)
    (hi : (e.addIndex i).aligned p H) (hj : (e.addIndex j).aligned p (shift H d)) : False := by
  have he := aligned_height_difference hturn hconstant hi hj
  rw [he] at hd hdr
  have h₀ : (0 : ℝ) < ((j - i : ℤ) : ℝ) :=
    lt_of_mul_lt_mul_right (by simpa only [zero_mul] using hd) hr.le
  have h₁ : ((j - i : ℤ) : ℝ) < 1 :=
    lt_of_mul_lt_mul_right (by simpa only [one_mul] using hdr) hr.le
  have h₀' : (0 : ℤ) < j - i := by exact_mod_cast h₀
  have h₁' : j - i < (1 : ℤ) := by exact_mod_cast h₁
  omega

/-- A valid opening and the reciprocal exterior chart preserve constant field shifts. -/
theorem openingPullback_shift {e : PlaneRay} {p : Seed} {o : Opening} (H : PlaneField) (d : ℝ)
    (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0)) (ho : o.a = e.lifted p.ρ 0) (hv : o.valid) :
    openingPullback e p o (shift H d) = shift (openingPullback e p o H) d := by
  unfold openingPullback
  rw [PlaneTurn.exterior_shift hf p H d]
  obtain ⟨a, z, R, x⟩ := o
  change a = CircleWord.reciprocal (-(e.U 0)) (-(e.V 0)) p.ρ at ho
  subst a
  have hR : 0 < R := hv.2.1
  have hz : 8 * R < z.im := hv.2.2.1
  obtain ⟨hd, hi, hm⟩ := PlaneTurn.opening_chart (-(e.U 0)) (-(e.V 0)) p.ρ z R x hR hz
  have hsub : points (hCap (2 * R)) ⊆ Metric.ball (0 : ℂ) (3 * R) := by
    intro u hu
    have hu' := (PlaneTurn.mem_of_points_hCap hu).2
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hg := (PlaneTurn.continuousOn_correction (-(e.U 0)) (-(e.V 0)) p.ρ z R x hR hz p.q p.b).mono hsub
  simpa only [sub_zero] using PlaneTurn.pullAdd_shift hd hi hm hg d 0
    (fun _ _ => (sub_zero _).symm)
    (pullAdd punctured (localCoord (e.inv 0)) (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z)) H)

/-- The bank reading of a reciprocal exterior fixes its additive constant. -/
theorem eq_zero_of_aligned_reciprocal {e : PlaneRay} {p : Seed} {H : PlaneField} {d : ℝ}
    (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0))
    (h₀ : e.aligned p H) (h₁ : e.aligned p (shift H d)) : d = 0 :=
  eq_zero_of_aligned_shift (fun _ ho hv => openingPullback_shift H d hf ho hv) h₀ h₁

/-- The two bank readings for one canonical geometry are incompatible at a height difference
strictly between zero and its period. -/
theorem no_aligned_height_between_of_reciprocal {e : PlaneRay} {p : Seed}
    (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0)) (hr : 0 < p.r)
    {i j : ℤ} {H : PlaneField} {d : ℝ} (hd : 0 < d) (hdr : d < p.r)
    (hi : (e.addIndex i).aligned p H) (hj : (e.addIndex j).aligned p (shift H d)) : False :=
  no_aligned_height_between hr (PlaneTurn.aligned_turn hf p)
    (fun _ _ _ => eq_zero_of_aligned_reciprocal hf) hd hdr hi hj

end IGBlueprint.Lib.N29_1
