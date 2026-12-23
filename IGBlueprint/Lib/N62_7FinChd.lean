import IGBlueprint.Lib.N62_7FinDefs
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N10_3FinVal
import IGBlueprint.Lib.N11_1FinFinE
import IGBlueprint.Lib.N14_2Null
import IGBlueprint.S05

/-!
# Node 62.7: chords along a protected bank

`chordStep : ChordStep`: the open bank by 5.1, its end because fixed points are not hit, and the order on the negative ray
because every contact after the start is a new record (2.8).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib

theorem chord_order {a : Stage} {w : Word} (h : N7_3Fin.Facts w a) (hl : a.life = ⊤) :
    ∀ p ∈ unitInterval, ∀ t ∈ unitInterval, p < t → ∀ x < (0 : ℝ), ∀ y < (0 : ℝ),
      a.path.run p = realPt x → a.path.run t = realPt y → y < x := by
  have P := N11_1FinFin.par_top h.gen hl
  obtain ⟨φ, hφ⟩ := exists_clocked P.cont
  have hp : a.path = Curve.ofFun a.fromTime := rfl
  intro p hp' t ht hpt x hx y hy h1 h2
  obtain ⟨u, hu, rfl⟩ := hφ.surj hp'
  obtain ⟨v, hv, rfl⟩ := hφ.surj ht
  have huv : u < v := by
    by_contra hn; exact absurd (hφ.mono hv hu (not_lt.1 hn)) (not_le.2 hpt)
  rw [hp, hφ.run u hu] at h1
  rw [hp, hφ.run v hv] at h2
  have hv1 : v < 1 := by
    refine lt_of_le_of_ne hv.2 fun he => ?_
    have h3 : a.fromTime 1 = pole := by
      simp only [Stage.fromTime]
      rw [ite_eq_right (lt_irrefl _)]; unfold Stage.endPoint; rw [ite_eq_left hl]
    rw [he, h3] at h2
    exact OnePoint.coe_ne_infty _ h2.symm
  have hu' : u ∈ Ico (0:ℝ) 1 := ⟨hu.1, huv.trans hv1⟩
  have hv' : v ∈ Ico (0:ℝ) 1 := ⟨hv.1, hv1⟩
  rw [(P.val u hu').1] at h1
  rw [(P.val v hv').1] at h2
  have h1 : a.η _ = (x : ℂ) := OnePoint.coe_injective h1
  have h2 : a.η _ = (y : ℂ) := OnePoint.coe_injective h2
  have hlt := P.rmono hu' hv' huv
  obtain ⟨s, h3, h4, h5⟩ := h.simple.2.1 _ (lt_of_le_of_lt bot_le hlt) (P.val v hv').2 (by rw [h2]; simp)
  have h6 := h5 _ hlt (by rw [h1]; simp)
  rw [h2] at h4 h6
  rw [h1] at h6
  have h4 : 0 < s.sign * (y : ℂ).re := h4
  simp only [Complex.ofReal_re] at h4 h6
  cases s
  · simp only [Side.sign] at h6; linarith
  · simp only [Side.sign] at h4; linarith

/-- **A legal chord avoids a protected bank, its end, and visits the negative ray in order.** -/
theorem chordStep : ChordStep := by
  intro k w r m hk hw hr hm hcum
  have hJ : OpenReading w .left (Ioo (-r) 0) m := by
    refine ⟨isOpen_Ioo, ⟨nonempty_Ioo.2 (by linarith), isPreconnected_Ioo⟩, fun x hx => ?_, fun x hx => ?_⟩
    · show 0 < (-1 : ℝ) * x
      linarith [hx.2]
    · rw [abs_of_neg hx.2]; exact hcum _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  filter_upwards [n5_1 k w .left _ m hk (N5_2.ready_of_legal hw) hJ hm, N14_2.ordinary_polar hk hw (x := -r) (by linarith),
    N10_3Fin.ae_chord hk hw, N10_3Fin.ae_rdr hk hw] with c h1 h2 ⟨h3, h4⟩ ⟨h5, h6, h7⟩
  refine ⟨h4, h3.1, h3.2.1, h3.2.2, fun x hx hc => ?_, ?_⟩
  · rcases hx.1.eq_or_lt with h | h
    · exact h2 (by rw [h]; exact hc)
    · exact Set.disjoint_left.1 h1 hc ⟨h, hx.2⟩
  · have := chord_order h6 h7
    rwa [h5] at this

end IGBlueprint.Lib.N62_7Fin
