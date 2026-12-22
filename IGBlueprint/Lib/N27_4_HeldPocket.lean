import IGBlueprint.Lib.N27_4_HeldFiber
import IGBlueprint.Lib.N5_3GapEnds
import IGBlueprint.Lib.N27_4_ChartPrefix
import IGBlueprint.Lib.N4_5J

/-!
# Node 27.4: a sample with a held receiver gives the data of a held pocket

The branch in the pocket meets the real line only on the side of the receiver, because the incoming
curve does not return to the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem sign_opp (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]

/-- A real point of the branch, other than the root, lies on the side of the receiver. -/
theorem branch_real_side {e : Side} {c y : Curve} {p : Pocket} (hsp : SinglePocket e c p)
    (hy : Pasted c y e) (hthin : N5_3.SideThin e c) (h0 : y.start = pt 0)
    (hin : MapsTo y.run (Ioo 0 1) half) (hfin : y.finish = pole) {x : ℝ} (hx : x ≠ 0)
    (hb : realPt x ∈ (p.branch y).trace) : 0 < e.opp.sign * x := by
  by_contra hneg
  have hxr : x ∈ e.ray := by
    change 0 < e.sign * x
    rw [sign_opp] at hneg
    have h1 : e.sign * x ≠ 0 := mul_ne_zero (by cases e <;> simp [Side.sign]) hx
    exact lt_of_le_of_ne (by linarith) h1.symm
  have hcl : realPt x ∈ closure half := N4_5J.realPt_mem_closure x
  have h1 : p.chart (realPt x) ∈ y.trace :=
    (N5_3.chart_branch_mem_iff ⟨hsp.simple, hsp.chord⟩ hthin hy hsp.of hsp.side hcl).2 hb
  have h2 : p.chart (realPt x) ∈ p.side.physicalRay :=
    hsp.of.2.2.2.2.2.1 ⟨realPt x, ⟨x, by rw [hsp.side]; exact hxr, rfl⟩, rfl⟩
  obtain ⟨v, hv, hve⟩ := h2
  obtain ⟨u, hu, hue⟩ := h1
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h3 : 0 < p.side.sign * (0 : ℝ) := hv
    rw [mul_zero] at h3
    exact lt_irrefl _ h3
  have hrun : y.run u = realPt v := hue.trans hve.symm
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · have h3 : realPt v = pt 0 := hrun.symm.trans h0
    have h4 : (v : ℂ) = 0 := OnePoint.coe_injective h3
    exact hv0 (by exact_mod_cast h4)
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · exact OnePoint.coe_ne_infty (v : ℂ) (hrun.symm.trans hfin)
  · obtain ⟨z, hz, hze⟩ := hin ⟨hu0, hu1⟩
    have h3 : z = (v : ℂ) := OnePoint.coe_injective (hze.trans hrun)
    have h4 : 0 < z.im := hz
    rw [h3, Complex.ofReal_im] at h4
    exact lt_irrefl _ h4

/-- The held curve does not meet the real line outside its ends. -/
theorem SinglePocket.sideThin {e : Side} {c : Curve} {p : Pocket} (h : SinglePocket e c p) :
    N5_3.SideThin e c := by
  rintro x hx ⟨u, hu, hue⟩
  have hx0 : (x : ℝ) ≠ 0 := by
    intro h0
    have h1 : 0 < e.sign * (x : ℝ) := hx
    rw [h0, mul_zero] at h1
    exact lt_irrefl _ h1
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · have h3 : realPt (x : ℝ) = pt 0 := hue.symm.trans h.chord.1
    have h4 : ((x : ℝ) : ℂ) = 0 := OnePoint.coe_injective h3
    exact hx0 (by exact_mod_cast h4)
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · exact OnePoint.coe_ne_infty ((x : ℝ) : ℂ) (hue.symm.trans h.chord.2.1)
  · obtain ⟨z, hz, hze⟩ := h.inner ⟨hu0, hu1⟩
    have h3 : z = ((x : ℝ) : ℂ) := OnePoint.coe_injective (hze.trans hue)
    have h4 : 0 < z.im := hz
    rw [h3, Complex.ofReal_im] at h4
    exact lt_irrefl _ h4

theorem heldPocket_of_heldAt {k d : ℝ} {e : Side} {c : Curve} {p : Pocket} {h : HField}
    {A B : Stage} (hsp : SinglePocket e c p) (hh : HeldAt k d e c p h) (hA : InnerStage A)
    (hB : InnerStage B) (hAc : A.path = heldCurve k d e h) (hBc : B.path = incCurve k d e h) :
    HeldPocket k (d / lam k - 2) e p A B (heldPair k d e p h).1 := by
  have hAc' : A.path = c := hAc.trans hh.held
  have hbr : p.branch B.path = (heldPair k d e p h).1.path := by rw [hBc]; exact hh.branch.symm
  have hpast : Pasted c B.path e := by rw [hBc]; exact hh.pasted
  refine ⟨hA, hB, by rw [hAc']; exact hsp.of, hsp.side, hsp.first, hsp.last,
    hpast.2.2.2.1 p hsp.of hsp.side, hbr, hh.gen, hh.cont, hh.zero, hh.life, hh.simple,
    hh.path_simple, hh.path_chord, fun t ht him => ?_, hh.sle⟩
  set Q := (heldPair k d e p h).1 with hQ
  have hgQ : Q.generated := hh.gen
  have hWQ : Continuous Q.W := hh.cont
  have h0Q : Q.W 0 = 0 := hh.zero
  have hlQ : Q.life = ⊤ := hh.life
  have hsQ : N2_8.SimpleStage Q := hh.simple
  have hl : ∀ s : ℝ≥0, (s : ℝ≥0∞) < Q.life := fun s => by rw [hlQ]; exact ENNReal.coe_lt_top
  have hreal : Q.η t = ((Q.η t).re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hne : (Q.η t).re ≠ 0 := by
    intro h0
    have h1 : Q.η t = Q.η 0 := by
      rw [hreal, h0, Complex.ofReal_zero]
      exact (hgQ.1.1).symm
    exact ht.ne' (hsQ.1 (hl t) (hl 0) h1)
  have hmem : realPt (Q.η t).re ∈ Q.path.trace := by
    have h1 : pt (Q.η t) ∈ Q.path.trace :=
      ⟨StrongMarkov.cl Q t, StrongMarkov.cl_mem Q t,
        run_cl_eq_pt_eta_alive hgQ hWQ h0Q (hl 0) (hl t)⟩
    rw [hreal] at h1
    exact h1
  have hB2 := hB.2.2.2.2
  exact branch_real_side hsp hpast hsp.sideThin hB2.2.1.1 hB2.2.2 hB2.2.1.2.1 hne (hbr ▸ hmem)

end IGBlueprint.Lib.N27_4
