import IGBlueprint.Lib.N62_6FinQCCht
import IGBlueprint.Lib.N62_6FinQCWgt
import IGBlueprint.Lib.N62_6FinQCStg

/-!
# Node 62.6, `CopiesStep`: two successive chords fit at their joint

`fits`: the held stages of two successive chords satisfy `fitsJoint` in the charts of `N62_6FinQCCht`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos)
open IGBlueprint.Lib.N63_6Fin (lyr Facts)

variable {a : Arrival}

/-- The chart at the start of the chord `j`. -/
def chS (a : Arrival) (j : ℕ) : EndChart := if j < a.turns then chG a.width else chI

theorem place_real (a : Arrival) (s : Side) (y : ℝ) : a.place s (realPt y) = a.stem.hydroChart (realPt (a.port s + s.sign * y)) := by
  show a.stem.hydroChart (translate (a.port s) (s.toRight (realPt y))) = _
  congr 1
  cases s
  · show pt (-(star (y:ℂ)) + (a.port .left : ℂ)) = pt (((a.port .left + (-1:ℝ) * y : ℝ)) : ℂ)
    congr 1
    rw [show star (y:ℂ) = (y:ℂ) from Complex.conj_ofReal y]; push_cast; ring
  · show pt ((y:ℂ) + (a.port .right : ℂ)) = pt (((a.port .right + (1:ℝ) * y : ℝ)) : ℂ)
    congr 1; push_cast; ring

/-- Beyond the far corner the place is real. -/
theorem place_far (S : Slit a.stem a.z a.x a.port a.seam) {y : ℝ} (hy : y < -a.width) :
    a.place a.chosen (realPt y) = realPt (value (a.place a.chosen (realPt y))).re := by
  have hw : a.width = a.corners.2 - a.corners.1 := rfl
  have h1 : a.port a.chosen + a.chosen.sign * y ∉ Icc (a.port .left) (a.port .right) := by
    show _ ∉ Icc a.corners.1 a.corners.2
    rintro ⟨h2, h3⟩
    cases h : a.chosen <;> rw [h] at h2 h3
    · have h3 : a.corners.1 + (-1:ℝ) * y ≤ a.corners.2 := h3
      linarith
    · have h2 : a.corners.1 ≤ a.corners.2 + (1:ℝ) * y := h2
      linarith
  rw [place_real, S.f_real]
  show pt _ = pt _
  exact congrArg pt (S.out_real h1).2

theorem shift_two (f : HField) (x y : ℝ) : shift f (x + y) = shift (shift f x) y := by
  refine N25_2Pin.fld_ext fun ψ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

theorem shift_tilt {j : ℕ} (hj : j ≤ a.turns) : a.chosen.sign * a.cornerShift a.chosen - j * period a.k = a.tilt j := by
  rw [shift_eq, tilt_cast hj]

/-- **The held stages of two successive chords fit at their joint.** -/
theorem fits (F : Facts a) (hreg : a.regularHit) (hk : flowing a.k) (hb : a.b.valid) {v : ℕ → ℝ} (hv : ∀ q : ℚ, ∃ n, v n = q) {j : ℕ} (hj : 1 ≤ j)
    (hjt : j ≤ a.turns) {A B : HeldStage} (hA : Stg a v (j-1) A) (hB : Stg a v j B) {Q : ℕ → ℝ}
    (hQ : ∀ n, Q n = (value (a.place a.chosen (realPt (-v n)))).re) {r : ℝ} (hr : 0 < r) (hrW : r < a.width) :
    fitsJoint N43_3Fin.flip a a.chosen (j * period a.k) r A B (chF a.width) (chS a j) Q := by
  have S := F.slit
  have hW := width_pos S
  have hj1 : j - 1 < a.turns := by omega
  have hj2 : j - 1 + 1 = j := by omega
  have hP : 0 < period a.k := by
    rw [N43_3Fin.period_dual a.k hk.1]; exact mul_pos (by linarith [hk.2]) (N62_7Fin.lam_pos hk)
  have hx := hreg.2
  have hr0 := right_zero S hk hb hx hjt
  refine ⟨hreg, F.law, mul_pos (by exact_mod_cast hj) hP, ?_, ⟨?_, ?_⟩, hA.life, ?_, ?_, chF_sector hW hr hrW, ?_, ?_, ?_, fun x hx' => ?_⟩
  · rw [← hr0]; exact (F.legal j hjt).2 .right 0 le_rfl
  · rw [hA.w, right_total S hk hb hx hj1, hj2]
  · rw [hA.w, show Side.right.opp = Side.left from rfl, left_total S hk hb hj1, hj2]
  · rw [hB.w, hr0]
  · rw [hB.w]; exact left_zero S hk hb hjt
  · unfold chS
    split_ifs
    · exact chG_sector hW hr hrW
    · exact chI_sector hr
  · rw [shift_tilt hjt, hA.h]
    have e1 : lyr a (j-1) = targetField a.k (-a.width) (shift (shift (N62_7Fin.viewed N43_3Fin.flip a a.chosen) (a.tilt j)) (period a.k)) := by
      rw [← shift_two]
      show (if j - 1 < a.turns then targetField a.k (-a.width) (shift _ (a.tilt (j-1))) else _) = _
      rw [ite_eq_left hj1]
      congr 2
      rw [tilt_cast hj1.le, tilt_cast hjt, Nat.cast_sub hj]; push_cast; ring
    rw [e1, chF_pull hW, Complex.ofReal_neg]
  · rw [shift_tilt hjt, hB.h]
    unfold chS
    by_cases ht : j < a.turns
    · rw [ite_eq_left ht, show lyr a j = targetField a.k (-a.width) (shift (N62_7Fin.viewed N43_3Fin.flip a a.chosen) (a.tilt j)) from ite_eq_left ht, chG_pull hW]
    · rw [ite_eq_right ht, show lyr a j = shift (N62_7Fin.viewed N43_3Fin.flip a a.chosen) (a.tilt j) from ite_eq_right ht, chI_pull]
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show max (a.width + x - ε) (a.width) < a.width + x from max_lt (by linarith) (by linarith [hx'.1]))
    obtain ⟨n, hn⟩ := hv q
    have h3 : a.width < q := (le_max_right _ _).trans_lt h1
    have h4 : a.width + x - ε < q := (le_max_left _ _).trans_lt h1
    have h5 : (0:ℝ) < q - a.width := by linarith
    refine ⟨q - a.width, ⟨⟨⟨h5, by linarith [hx'.2]⟩, ?_⟩, ?_⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
    · rw [show Side.left.sign * ((q:ℝ) - a.width) = -(q - a.width) by show (-1:ℝ) * _ = _; ring, chF_real hW (neg_ne_zero.2 h5.ne')]
      refine ⟨_, ⟨n+1, rfl⟩, ?_⟩
      rw [hA.probes, hn]
      congr 1
      rw [div_neg]; field_simp; ring
    · refine ⟨_, ⟨n, rfl⟩, ?_⟩
      rw [hQ, hn, show -a.width - ((q:ℝ) - a.width) = -q by ring]
      exact (place_far S (by linarith)).symm

end IGBlueprint.Lib.N62_6Fin.QC
