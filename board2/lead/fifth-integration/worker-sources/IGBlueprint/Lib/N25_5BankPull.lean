import IGBlueprint.Lib.N25_5BankHyp
import QuantumZipper.Proofs.GFF.K3.Conformal

/-! Compactly localized pullback of a genuine smooth Dirichlet test
through a prime-end bank chart. Compact support in the original
window and the frozen bank-chart clearance imply smooth zero
extension across every point of the straight diameter. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open QuantumZipper QuantumZipper.K3 IGBlueprint

open scoped N25Bank

namespace IGBlueprint.Lib.N25_5BankPull

/-- Cut off the pulled-back smooth function in the interior disk and
extend by zero across the straight bank. -/
def bankPullCut (r : ℝ) (f : ℂ → ℂ) (ζ u : ℂ → ℝ) : ℂ → ℝ :=
  (halfDisk r).indicator (fun w => ζ w*u (f w))

/-- The fixed compact smooth Dirichlet approximants vanish near every
true bank point, so their pulled-back cutoff extends smoothly across
that diameter even if the physical boundary is irregular. -/
theorem smooth_bankPullCut {A : Set ℂ} {r : ℝ} {f : ℂ → ℂ} (hf : BankChartHyp[A, r, f])
    {ζ u : ℂ → ℝ} (hζ : smooth ζ) (hζS : tsupport ζ ⊆ ball 0 r)
    (hu : u ∈ zeroSpace A) : smooth (bankPullCut r f ζ u) := by
  classical
  have hD : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball
  have hfC : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (halfDisk r) :=
    (hf.2.1.contDiffOn hD).restrict_scalars ℝ
  unfold smooth
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hwζ : w ∈ tsupport ζ
  · have hwB := hζS hwζ
    by_cases hwD : w ∈ halfDisk r
    · have hm : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => ζ w*u (f w)) w :=
        hζ.contDiffAt.mul (hu.1.contDiffAt.comp w (hfC.contDiffAt (hD.mem_nhds hwD)))
      exact hm.congr_of_eventuallyEq ((show ∀ᶠ v in 𝓝 w, v ∈ halfDisk r from hD.mem_nhds hwD).mono
        fun v hv => indicator_of_mem hv _)
    · have hwi : w.im ≤ 0 := by
        by_contra! h
        exact hwD ⟨h,hwB⟩
      by_cases hz : w.im = 0
      · have he : (w.re:ℂ) = w := Complex.ext (by simp) (by simp [hz])
        have hbase : w.re ∈ Ioo (-r) r := by
          have hn : ‖w‖ < r := by simpa only [mem_ball,dist_zero_right] using hwB
          exact abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hn)
        have ha := hf.2.2.2.2 w.re hbase (tsupport u) hu.2.2 hu.2.1.isCompact
        rw [he] at ha
        have hav := eventually_nhdsWithin_iff.1 ha
        apply contDiffAt_const.congr_of_eventuallyEq
        filter_upwards [hav] with v hv
        by_cases hvD : v ∈ halfDisk r
        · change bankPullCut r f ζ u v = 0
          rw [bankPullCut,indicator_of_mem hvD,image_eq_zero_of_notMem_tsupport (hv hvD),mul_zero]
        · exact indicator_of_notMem hvD _
      · have hlow : w.im < 0 := lt_of_le_of_ne hwi hz
        have hav : ∀ᶠ v in 𝓝 w, v.im < 0 := (Complex.continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds hlow
        exact contDiffAt_const.congr_of_eventuallyEq (hav.mono fun v hv => indicator_of_notMem
          (fun hd : v ∈ halfDisk r => (not_lt_of_ge hv.le) hd.1) _)
  · have hζ0 : ζ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.1 hwζ
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hζ0] with v hv
    change ((halfDisk r).indicator (fun w => ζ w*u (f w))) v = 0
    by_cases hvD : v ∈ halfDisk r <;> simp [hvD,hv]

/-- The genuine pullback cutoff has compact support inherited from the
smooth disk cutoff. -/
theorem hasCompactSupport_bankPullCut {r : ℝ} {f : ℂ → ℂ} {ζ u : ℂ → ℝ} (hζK : HasCompactSupport ζ) :
    HasCompactSupport (bankPullCut r f ζ u) := by
  refine hζK.mono ?_
  intro z hz hzero
  apply hz
  unfold bankPullCut
  by_cases hd : z ∈ halfDisk r <;> simp [hd,hzero]

/-- The pullback cutoff is pointwise zero on the whole real axis. -/
theorem bankPullCut_real (r : ℝ) (f : ℂ → ℂ) (ζ u : ℂ → ℝ) (x : ℝ) : bankPullCut r f ζ u (x:ℂ) = 0 := by
  exact indicator_of_notMem (fun h : (x:ℂ) ∈ halfDisk r => by have hi := h.1; change 0 < (x:ℂ).im at hi; simp at hi) _

end IGBlueprint.Lib.N25_5BankPull
