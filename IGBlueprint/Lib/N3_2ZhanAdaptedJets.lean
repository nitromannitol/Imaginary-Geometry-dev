import IGBlueprint.Lib.N3_2ZhanFixedParameter
import InteractingSLE.Spec.ZhanGT4.DualSeedMeas

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The three actual raw parameters entering the one-time log and
its first two own-space derivatives are adapted on the protected
alive event. All conformal terms are the native measurable frozen
reads, with genuine clear neighborhoods at the two physical marks. -/
theorem intermediate_adapted_raw_jets {Ω : Type} [MeasurableSpace Ω]
    {W W' a V Q J : Ω→ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : Ω→ℝ} {G : Set Ω} {s : ℝ}
    (hs : 0≤s) (hM : ∀ t∈Icc (0:ℝ) s,FrzMeas W W' a K φ T G t)
    (hV : Measurable (G.indicator fun ω=>V ω s))
    (hQ : Measurable (G.indicator fun ω=>Q ω s))
    (hJ : Measurable (G.indicator fun ω=>J ω s))
    (hclear : ∀ ω∈G,∃ r>0,Disjoint (ball (V ω s:ℂ) r) (imgHull (W ω) K s))
    {ζ ζ₀ : ℝ}
    (hζ : ∀ ω∈G,∃ z,IsForwardSol (W' ω) (ζ:ℂ) (a ω (T ω)) z)
    (hζ₀ : ∀ ω∈G,∃ z,IsForwardSol (W' ω) (ζ₀:ℂ) (a ω (T ω)) z) :
    let m ω := intermediateFixedParameter (W ω) (W' ω) (a ω) (V ω) (Q ω) (J ω) φ ζ ζ₀ s
    let F (j : ℕ) ω := frzA (W ω) (W' ω) (a ω) φ j s
    let v ω := Fin.append (m ω) ![F 0 ω,F 1 ω,W ω s]
    let v₁ ω := Fin.append (fun _ : Fin 10=>0) ![F 1 ω,F 2 ω,1]
    let v₂ ω := Fin.append (fun _ : Fin 10=>0) ![F 2 ω,F 3 ω,0]
    Measurable (G.indicator v) ∧ Measurable (G.indicator v₁) ∧ Measurable (G.indicator v₂) := by
  intro m F v v₁ v₂
  have h := hM s ⟨hs,le_rfl⟩
  have hF (j : ℕ) : Measurable (G.indicator (F j)) := h.measurable_frzA j
  have hW := h.drv.indicator h.meas
  have hB (j : ℕ) : Measurable (G.indicator fun ω=>
      (deriv^[j] (ownExt (W ω) (W' ω) (a ω) φ s) (V ω s)).re) := by
    have hread := h.measurable_iterDeriv_ownExt_at j hV hclear
    convert Complex.continuous_re.measurable.comp hread using 1
    funext ω
    by_cases hω : ω∈G <;> simp [indicator_of_mem,indicator_of_notMem,hω]
  have hC := h.measurable_frzImg hζ
  have hC1 := h.measurable_frzImgD hζ
  have hO := h.measurable_frzImg hζ₀
  have hO1 := h.measurable_frzImgD hζ₀
  have hLog := measurable_frzLogF hs hM
  have hDet : Measurable (G.indicator fun ω=>
      (deriv (ownExt (W ω) (W' ω) (a ω) φ s) (V ω s)).re*
        frzImgD (W' ω) (a ω) ζ s/
        ((ownExt (W ω) (W' ω) (a ω) φ s (V ω s)).re-frzImg (W' ω) (a ω) ζ s)^2) := by
    convert ((hB 1).mul hC1).div (((hB 0).sub hC).pow_const 2) using 1
    funext ω
    by_cases hω : ω∈G <;> simp [indicator_of_mem,indicator_of_notMem,hω]
  have hGap : Measurable (G.indicator fun ω=>V ω s-Q ω s) := by
    convert hV.sub hQ using 1
    funext ω
    by_cases hω : ω∈G <;> simp [indicator_of_mem,indicator_of_notMem,hω]
  have hm : Measurable (G.indicator m) := by
    apply measurable_pi_iff.2
    intro i
    have he : (fun ω=>G.indicator m ω i)=G.indicator (fun ω=>m ω i) := by
      funext ω
      by_cases hω : ω∈G <;> simp [indicator_of_mem,indicator_of_notMem,hω]
    rw [he]
    fin_cases i <;> simp only [m,intermediateFixedParameter,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
    · exact hV
    · exact hQ
    · exact hGap
    · exact hJ
    · exact hDet
    · exact hO
    · exact hO1
    · exact hC
    · exact hB 0
    · exact hLog
  have hAppend {m : Ω→Fin 10→ℝ} {u : Ω→Fin 3→ℝ}
      (hm : Measurable (G.indicator m)) (hu : Measurable (G.indicator u)) :
      Measurable (G.indicator fun ω=>Fin.append (m ω) (u ω)) := by
    have he : (G.indicator fun ω=>Fin.append (m ω) (u ω))=
        fun ω=>Fin.append (G.indicator m ω) (G.indicator u ω) := by
      funext ω i
      by_cases hω : ω∈G
      · simp [indicator_of_mem hω]
      · simp only [indicator_of_notMem hω,Pi.zero_apply]
        refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp
    rw [he]
    apply measurable_pi_iff.2
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [Fin.append_left] using (measurable_pi_iff.1 hm j)
    · simpa only [Fin.append_right] using (measurable_pi_iff.1 hu j)
  have hTuple {u₀ u₁ u₂ : Ω→ℝ}
      (h₀ : Measurable (G.indicator u₀)) (h₁ : Measurable (G.indicator u₁))
      (h₂ : Measurable (G.indicator u₂)) :
      Measurable (G.indicator fun ω=>![u₀ ω,u₁ ω,u₂ ω]) := by
    apply measurable_pi_iff.2
    intro i
    have he : (fun ω=>(G.indicator fun ω=>![u₀ ω,u₁ ω,u₂ ω]) ω i)=
        G.indicator (fun ω=>![u₀ ω,u₁ ω,u₂ ω] i) := by
      funext ω
      by_cases hω : ω∈G <;> simp [indicator_of_mem,indicator_of_notMem,hω]
    rw [he]
    fin_cases i <;> assumption
  have hzero : Measurable (G.indicator fun _ : Ω=>(0:Fin 10→ℝ)) :=
    measurable_const.indicator h.meas
  exact ⟨hAppend hm (hTuple (hF 0) (hF 1) hW),
    hAppend hzero (hTuple (hF 1) (hF 2) (measurable_const.indicator h.meas)),
    hAppend hzero (hTuple (hF 2) (hF 3) (measurable_const.indicator h.meas))⟩

end IGBlueprint.Lib.N3_2
