import IGBlueprint.Lib.N4_1BVGeneral
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N4_1Pull

/-!
# Node 27.6: the corridor comparison with an additive harmonic term

`comparison_add`: the second clause of 4.1 for a field to which any harmonic function is added in the chart. The
argument of the chart plays no role. This is what a conical seed needs: its insertions are not multiples of the argument
of the derivative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N4_1

/-- The boundary values of the pulled mean and of the word agree near the contacts. -/
def MatchedAdd (C : Corridor) (q : ℝ) (w : Word) (m t : ℂ → ℝ) : Prop :=
  ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Ioo (x - r) (x + r),
    Tendsto (fun z => m (C.f z) + t z - w.mean q z) (𝓝[H] (y : ℂ)) (𝓝 0)

theorem comparison_add {C : Corridor} {V : Window} {q : ℝ} {w : Word} {m t : ℂ → ℝ} (hfit : C.fits V)
    (hm : Harmonic (points V) m) (ht : Harmonic (points C.outer) t) (hmat : MatchedAdd C q w m t) :
    Equivalent ((gffLaw V m).map (pullAdd C.obs C.f t)) ((w.field q).map (restrictField C.obs)) := by
  have hfit' := hfit
  obtain ⟨hG, -, hOH, hObreg, hObc, hclO, hObO, -, -, -, hfd, hfi, hfmaps, hlift, hcont⟩ := hfit'
  have hne : (points C.obs).Nonempty := hObreg.2.nonempty
  have hMc : ContinuousOn (w.mean q) H := N2_2Integrand.continuousOn_mean w q
  have hM : LocallyIntegrableOn (w.mean q) (points hWin) :=
    hMc.locallyIntegrableOn hWin.isOpen.measurableSet
  have hcon : ∀ x : ℝ, (x : ℂ) ∈ closure (points C.obs) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points C.outer := fun x hx => by
    obtain ⟨r, hr, hsub, -⟩ := hcont x hx
    exact ⟨r, hr, hsub⟩
  have h1 := equivalent_restrict_half (O := C.outer) hM hOH hObO hObc hclO hne hcon
  have hOopen : IsOpen (points C.outer) := C.outer.isOpen
  have hmc : ContinuousOn m (points V) := hm.continuousOn
  have htc : ContinuousOn t (points C.outer) := ht.continuousOn
  have e1 : ∀ z, m (C.f z) - 1 * -t z = m (C.f z) + t z := fun z => by ring
  have h2 := equivalent_pull (a := fun z => -t z) (σ := 1) hG.2 hmc hOH hObO hObc hclO hne hcon hfd hfi hfmaps
    (fun z hz => (hlift.2 z hz).1) htc.neg (N4_1BVGeneral.corridor_BV C V hfit hfd hfi)
  have e2 : coordField C.obs C.f (fun z => -t z) 1 = (pullAdd C.obs C.f t : Fld V → Fld C.obs) := by
    unfold coordField
    have e3 : (fun z => -(1 : ℝ) * -t z) = t := by funext z; ring
    rw [e3]
  rw [e2] at h2
  simp only [e1] at h2
  have hs₁ : ContinuousOn (fun z => m (C.f z) + t z) (points C.outer) :=
    (hmc.comp hfd.continuousOn hfmaps).add htc
  have hd : InnerProductSpace.HarmonicOnNhd
      (fun z => (m (C.f z) + t z) - w.mean q z) (points C.outer) := by
    intro z hz
    have hfz : AnalyticAt ℂ C.f z := hfd.analyticAt (hOopen.mem_nhds hz)
    exact ((harmonicAt_comp (hm (C.f z) (hfmaps hz)) hfz).add (ht z hz)).sub ((N2_2Integrand.mean_ext w q).1 z (hOH hz))
  have hloc : ∀ x : ℝ, (x : ℂ) ∈ closure (points C.obs) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points C.outer ∧ ∀ y ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => (m (C.f z) + t z) - w.mean q z) (𝓝[H] (y : ℂ)) (𝓝 0) := by
    intro x hx
    obtain ⟨r₁, hr₁, hsub, -⟩ := hcont x hx
    obtain ⟨r₂, hr₂, hlim⟩ := hmat x hx
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz => hsub ⟨ball_subset_ball (min_le_left _ _) hz.1,
      hz.2⟩, fun y hy => hlim y ⟨?_, ?_⟩⟩
    · linarith [hy.1, min_le_right r₁ r₂]
    · linarith [hy.2, min_le_right r₁ r₂]
  have h3 := equivalent_ref_shift hOH hObO hObc hclO (hne.mono hObO) (hs₁.mono hObO)
    (hMc.mono (hObO.trans hOH)) hd hloc
  exact ⟨(h2.1.trans h3.1).trans h1.2, (h1.1.trans h3.2).trans h2.2⟩

end IGBlueprint.Lib.N27_6Fin
