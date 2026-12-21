import IGBlueprint.Lib.N27_5SelectedMean
import IGBlueprint.Lib.N27_5CommonBoundaryEscape
import IGBlueprint.Lib.N27_5GateCorridor
import IGBlueprint.Lib.N27_5GateFieldRead

/-! Comparison with the one common step-field law, using the
actual conditional harmonic representative on the original full
survivor and the genuine boundary clearance of its two old traces. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_5ActualCorridorLaw
open N27_5SelectedMean N27_5CommonBoundaryEscape N27_5CorridorShape N27_5GateCorridor
open N27_5GateData N27_5GateChartRead N27_5GateFieldRead

/-- Both physical real bank approaches and the calibrated mean
are sufficient on every sufficiently small rational corridor shape.
All the field quantities are from the same actual survivor B. -/
theorem equivalent_of_matched {S B : Window} {F : ℂ→ℂ} {m : ℂ→ℝ} {k θ φ : ℝ}
    {T₁ T₂ : ℂ→ℂ} {b₁ b₂ : ℂ→ℝ} (hk : 0<k) (d : Matched S F m k θ φ T₁ T₂ b₁ b₂)
    (hSB : S≤B) (hB : Greenian B) (hm : Harmonic (points B) m)
    {e₀ e₁ : ℝ} (he₀ : 0<e₀) (he₁ : 0<e₁)
    (hE₀ : ∀ t∈Ioo (-e₀) e₀,∀ L⊆points B,IsCompact L→∀ᶠ z in 𝓝[H] (t:ℂ),F z∉L)
    (hE₁ : ∀ t∈Ioo (1-e₁) (1+e₁),∀ L⊆points B,IsCompact L→∀ᶠ z in 𝓝[H] (t:ℂ),F z∉L) :
    ∃ ε : ℝ,0<ε ∧ ε<1/2 ∧
      ∀ (r a : ℚ) (N : ℕ),0<(r:ℝ)→(r:ℝ)<ε→0<(a:ℝ)→(a:ℝ)<(r:ℝ)/2→2≤(N:ℝ)→
        let C := corridor r a N F (fun z=>turnRead F z z)
        let J := gateSteps k (θ-(d.leftTurn:ℝ)*fullTurn) (φ-(d.rightTurn:ℝ)*fullTurn)
        C.fits B ∧ Equivalent ((gffLaw B m).map (coordField C.obs C.f C.a (chi k)))
          (J.law.map (restrictField C.obs)) := by
  let ε := min (1/4:ℝ) (min (min e₀ e₁) (min d.r₀ d.r₁))/4
  have hε : 0<ε := by dsimp [ε];positivity
  have hε₂ : ε<1/2 := by
    dsimp [ε];linarith [min_le_left (1/4:ℝ) (min (min e₀ e₁) (min d.r₀ d.r₁))]
  have hεE : 2*ε≤min e₀ e₁ := by
    dsimp [ε]
    have h := (min_le_right (1/4:ℝ) (min (min e₀ e₁) (min d.r₀ d.r₁))).trans
      (min_le_left (min e₀ e₁) (min d.r₀ d.r₁))
    linarith
  have hεM : 2*ε≤min d.r₀ d.r₁ := by
    dsimp [ε]
    have h := (min_le_right (1/4:ℝ) (min (min e₀ e₁) (min d.r₀ d.r₁))).trans
      (min_le_right (min e₀ e₁) (min d.r₀ d.r₁))
    linarith
  refine ⟨ε,hε,hε₂,fun r a N hr hre ha har hN=>?_⟩
  let C := corridor r a N F (fun z=>turnRead F z z)
  let J := gateSteps k (θ-(d.leftTurn:ℝ)*fullTurn) (φ-(d.rightTurn:ℝ)*fullTurn)
  have hMap : MapsTo F H (points B) := fun z hz=>hSB (d.conformal.2.mapsTo hz)
  have hPhase := (turnRead_full_spec d.conformal.1 d.conformal.2.injOn).1
  have hFit : C.fits B := corridor_fits_into hr (hre.trans hε₂) ha har hN hB
    d.conformal.1 d.conformal.2.injOn hMap hPhase (by
      intro t ht K hK hCompact
      rcases ht with ht|ht
      · exact hE₀ t ⟨by linarith [ht.1,hεE.trans (min_le_left e₀ e₁)],by linarith [ht.2,hεE.trans (min_le_left e₀ e₁)]⟩ K hK hCompact
      · exact hE₁ t ⟨by linarith [ht.1,hεE.trans (min_le_right e₀ e₁)],by linarith [ht.2,hεE.trans (min_le_right e₀ e₁)]⟩ K hK hCompact)
  have hL : ∀ t∈Ioo (-(2*(r:ℝ))) (2*(r:ℝ)),
      Tendsto (fun z=>m (F z)-chi k*turnRead F z z-J.mean z) (𝓝[H] (t:ℂ)) (𝓝 0) := by
    intro t ht
    exact d.leftMean t ⟨by linarith [ht.1,hεM.trans (min_le_left d.r₀ d.r₁)],
      by linarith [ht.2,hεM.trans (min_le_left d.r₀ d.r₁)]⟩
  have hR : ∀ t∈Ioo (1-2*(r:ℝ)) (1+2*(r:ℝ)),
      Tendsto (fun z=>m (F z)-chi k*turnRead F z z-J.mean z) (𝓝[H] (t:ℂ)) (𝓝 0) := by
    intro t ht
    have h := d.rightMean (t-1) ⟨by linarith [ht.1,hεM.trans (min_le_right d.r₀ d.r₁)],
      by linarith [ht.2,hεM.trans (min_le_right d.r₀ d.r₁)]⟩
    have hShift : Tendsto (fun z : ℂ=>z-1) (𝓝[H] (t:ℂ)) (𝓝[H] ((t-1:ℝ):ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      · push_cast
        exact ((continuous_id.sub_const (1:ℂ)).tendsto _).mono_left nhdsWithin_le_nhds
      · exact self_mem_nhdsWithin.mono fun z hz=>by change 0<(z-1).im;simpa using hz
    simpa [Function.comp_def,sub_add_cancel] using h.comp hShift
  exact ⟨hFit,corridor_gate_equivalent hk J (gateSteps_valid _ _ _) C B m hFit hm
    (corridor_mean_matches hr ha hL hR)⟩

/-- Push the actual original conditional field through the very
same fixed corridor coordinates. The equality of the conditional
field law survives this deterministic observation. -/
theorem conditional_observation {Ω : Type} [MeasurableSpace Ω] {W B : Window}
    {Q : Measure Ω} {h : Ω→Fld W} (hh : Measurable h) {m : ℂ→ℝ}
    {C : Corridor} {k : ℝ} {J : Steps} (hFit : C.fits B)
    (hLaw : Q.map (restrictDist B∘h)=gffLaw B m)
    (hEq : Equivalent ((gffLaw B m).map (coordField C.obs C.f C.a (chi k)))
      (J.law.map (restrictField C.obs))) :
    Equivalent (Q.map (coordField C.obs C.f C.a (chi k)∘restrictDist B∘h))
      (J.law.map (restrictField C.obs)) := by
  obtain ⟨_,_,_,_,_,_,hSub,_,_,_,hD,hI,hM,hA,_⟩ := hFit
  have hRead : Measurable (coordField C.obs C.f C.a (chi k) : Fld B→Fld C.obs) := by
    simpa [localRead,coordField] using measurable_localRead (hD.mono hSub) (hI.mono hSub)
      (hM.mono_left hSub) (hA.1.mono hSub) k 0
  rw [←Measure.map_map hRead ((measurable_restrictDist B).comp hh),hLaw]
  exact hEq

end IGBlueprint.Lib.N27_5ActualCorridorLaw

#print axioms IGBlueprint.Lib.N27_5ActualCorridorLaw.equivalent_of_matched
#print axioms IGBlueprint.Lib.N27_5ActualCorridorLaw.conditional_observation
