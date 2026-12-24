import IGBlueprint.Lib.N69_2FinGapEvt
import IGBlueprint.Lib.N62_6FinRea

/-!
# Node 69.2, `GapStep`: the data of the event for a copy

`datC K w u i g`: the lifted path, the chord and the walks of the copy, the lap of the old pole and the slit chart at a dense sequence.
**`dat_meas`**: these data are measurable on the event of a regular landing. `draw_of`, `gap_of`: the event of `um_draw'` is the property `GapAt` for the lifts
of the slit chart.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N47_2Fin (gaps)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)
open IGBlueprint.Lib.N62_7Fin (Slit)

attribute [-instance] IGBlueprint.curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {i : ℕ}

/-- **The slit chart in the coordinate of a copy is measurable.** -/
theorem hyd_meas {P : Measure HField} (hr : AEMeasurable (fun g => (low K w u g).record) P)
    (hS : ∀ᵐ g ∂P, Slit (low K w u g).stem (low K w u g).z (low K w u g).x (low K w u g).port (low K w u g).seam) (i : ℕ) {z : ℂ} (hz : z ∈ H) :
    AEMeasurable (fun g => (low K w u g).stem.hydroChart (Rm (low K w u g) (cpyN (low K w u g) i) (pt z))) P := by
  classical
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨G, hG, hGm, hGs⟩ := (hS.and hr.ae_eq_mk).exists_measurable_mem
  have hrcm : Measurable (hr.mk _) := hr.measurable_mk
  have hS' : ∀ g ∈ G, Slit (low K w u g).stem (low K w u g).z (low K w u g).x (low K w u g).port (low K w u g).seam ∧ (low K w u g).stem = (hr.mk _ g).1 ∧
      (low K w u g).index = (hr.mk _ g).2.1 ∧ (low K w u g).seam = (hr.mk _ g).2.2 := fun g hg => by
    obtain ⟨h1, h2⟩ := hGs g hg
    have h2 : (low K w u g).record = hr.mk _ g := h2
    exact ⟨h1, congrArg Prod.fst h2, congrArg (fun y => y.2.1) h2, congrArg (fun y => y.2.2) h2⟩
  have hc := measurable_fst.comp hrcm
  have hp := (measurable_snd.comp measurable_snd).comp hrcm
  have hn := (measurable_fst.comp measurable_snd).comp hrcm
  obtain ⟨l, r, hl, hrr, hlr, -⟩ := N62_7Fin.rnd_slit (h := centeredOut (dual K)) (N47_2Fin.outerSteps_valid K w) hGm hc hp hS'
  obtain ⟨Φ, hΦ, hΦe⟩ := N62_6Fin.exists_chart
  let n : HField → ℤ := fun g => (hr.mk _ g).2.1
  let p : HField → ℝ := fun g => (hr.mk _ g).2.2
  let W : ℤ → HField → ℂ := fun m g => (if min i m.natAbs = m.natAbs then z else ((gapR m (min i m.natAbs) (l g) (r g) (p g) : ℝ) : ℂ) * z /
    (((gapR m (min i m.natAbs) (l g) (r g) (p g) : ℝ) : ℂ) + z)) + ((srcR m (min i m.natAbs) (l g) (r g) (p g) : ℝ) : ℂ)
  have hW : ∀ m, Measurable (W m) := fun m => by
    have h1 := Complex.measurable_ofReal.comp (meas_gapR m (min i m.natAbs) hl hrr hp)
    have h2 := Complex.measurable_ofReal.comp (meas_srcR m (min i m.natAbs) hl hrr hp)
    refine Measurable.add ?_ h2
    split_ifs
    · exact measurable_const
    · exact (h1.mul_const _).div (h1.add_const _)
  have hWn : Measurable fun g => W (n g) g := N62_7Fin.glue hn hW
  refine ⟨fun g => pt (Φ ((hr.mk _ g).1, W (n g) g)), OnePoint.continuous_coe.measurable.comp (hΦ.comp (hc.prodMk hWn)), ?_⟩
  filter_upwards [hG] with g hg
  obtain ⟨s1, s2, s3, s4⟩ := hS' g hg
  obtain ⟨p1, p2⟩ := hlr g hg
  have hgap := gap_ne (i := cpyN (low K w u g) i) s1.mid
  have hin : cpyN (low K w u g) i = min i (n g).natAbs := by unfold cpyN; rw [s3]
  have e1 : localCoord (Rm (low K w u g) (cpyN (low K w u g) i)) z = W (n g) g := by
    have q1 : (low K w u g).port .left = l g := p1
    have q2 : (low K w u g).port .right = r g := p2
    rw [Rm_coord hgap hz, N33_1FinBd.coord_target hz, srcV_R s3, gapV_R s3, s3, hin, s4, q1, q2]
  obtain ⟨m1, m2⟩ := (Rm_mob hgap).at hz
  have h0 : (0 : ℝ) ≤ (W (n g) g).im := by rw [← e1]; exact (show (0 : ℝ) < _ from m2).le
  show (low K w u g).stem.hydroChart (Rm (low K w u g) (cpyN (low K w u g) i) (pt z)) = _
  rw [m1, s1.f_pt (show (0 : ℝ) ≤ _ from (show (0 : ℝ) < _ from m2).le), e1, ← hΦe _ _ _ _ _ s1 _ h0, s2]

/-- The data of the event. -/
def datC (K : ℝ) (w : Word) (u : ℂ) (i : ℕ) (g : HField) : Wd :=
  ((fullLift K w u g, outC K (low K w u g) (cpyN (low K w u g) i)), wkC K w u i g, lapP (low K w u g) (cpyN (low K w u g) i),
    fun k => (low K w u g).stem.hydroChart (Rm (low K w u g) (cpyN (low K w u g) i) (pt (zz k))))

/-- **The data are measurable.** -/
theorem dat_meas (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hX : AEMeasurable (fullLift K w u) (w.field K)) (i : ℕ) :
    AEMeasurable (datC K w u i) ((w.field K).restrict (Reg K w u)) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨-, h2, κ, h3⟩ := low_rdm hK hu (w := w) i
  obtain ⟨-, -, -, hW, -⟩ := vee_good hK hw hu i
  have hr : AEMeasurable (fun g => (low K w u g).record) ((w.field K).restrict (Reg K w u)) := h3.given.1
  have hO : AEMeasurable (fun g => outC K (low K w u g) (cpyN (low K w u g) i)) ((w.field K).restrict (Reg K w u)) :=
    (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp_aemeasurable (h3.chord hK.1)
  have hL : AEMeasurable (fun g => lapP (low K w u g) (cpyN (low K w u g) i)) ((w.field K).restrict (Reg K w u)) := by
    have h : Measurable fun m : ℤ => m + if m < 0 then ((min i m.natAbs : ℕ) : ℤ) else -((min i m.natAbs : ℕ) : ℤ) := measurable_of_countable _
    exact h.comp_aemeasurable (measurable_snd.fst.comp_aemeasurable hr)
  exact (hX.restrict.prodMk hO).prodMk (hW.prodMk (hL.prodMk (aemeasurable_pi_iff.2 fun k => hyd_meas hr (h2.mono fun g h => h.slit) i (zz_mem k))))

end IGBlueprint.Lib.N69_2Fin
