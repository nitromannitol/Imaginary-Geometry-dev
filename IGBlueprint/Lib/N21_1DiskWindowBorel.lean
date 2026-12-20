import IGBlueprint.Lib.N21_1DiskWindowSquare

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.SW IGBlueprint.Lib.RadSew IGBlueprint.Lib.N2_2Green

/-- The Poisson factor on an actual radial window has a jointly Borel,
nonnegative version which agrees everywhere on the window. -/
theorem window_poisson_borel {r : Radial} {T : ℝ} {θ A C u : ℝ → ℝ}
    (hw : IsWindow r.W T θ A C u) : ∃ K : ℝ × ℂ → ℝ,Measurable K ∧ (∀ p,0≤K p) ∧
      ∀ v∈Icc 0 T,∀ z,K (v,z)=r.poisson v.toNNReal z := by
  let u₀ := (Icc 0 T).piecewise u (fun _ => 0)
  let d₀ := (Icc 0 T).piecewise (udot A θ r.W) (fun _ => 0)
  have hum : Measurable u₀ := hw.continuousOn_u.measurable_piecewise continuousOn_const measurableSet_Icc
  have hdm : Measurable d₀ := hw.continuousOn_udot.measurable_piecewise continuousOn_const measurableSet_Icc
  let f := mob (A 0) (C 0) (cis (θ 0))
  have hfm : Measurable f := by unfold f mob;fun_prop
  let W' := chordDriver A C θ r.W u T
  let M (p : ℝ × ℂ) := Real.sqrt (d₀ p.1)*(-pkP W' (u₀ p.1) (f p.2))
  have hMm : Measurable M := (Real.continuous_sqrt.measurable.comp (hdm.comp measurable_fst)).mul
    ((measurable_pkP hw.continuous_chordDriver).comp ((hum.comp measurable_fst).prodMk (hfm.comp measurable_snd))).neg
  let K := (Icc 0 T ×ˢ D).indicator M
  have hKm : Measurable K := hMm.indicator (measurableSet_Icc.prod RadGen.isOpen_D.measurableSet)
  have he (v : ℝ) (hv : v∈Icc 0 T) (z : ℂ) : K (v,z)=r.poisson v.toNNReal z := by
    by_cases hz : z∈D
    · have hmem : (v,z)∈Icc 0 T ×ˢ D := ⟨hv,hz⟩
      have hcoe := Real.coe_toNNReal v hv.1
      have hvt : ((v.toNNReal:ℝ≥0):ℝ)≤T := by rw [hcoe];exact hv.2
      have hp := window_poisson_pkP hw (W' := W') (b := u v.toNNReal+1) (fun _ _ => rfl) hvt (by linarith) hz
      rw [hcoe] at hp
      change (Icc 0 T ×ˢ D).indicator M (v,z)=_
      rw [indicator_of_mem hmem]
      change Real.sqrt (d₀ v)*(-pkP W' (u₀ v) (f z))=_
      rw [show d₀ v=udot A θ r.W v from piecewise_eq_of_mem _ _ _ hv,
        show u₀ v=u v from piecewise_eq_of_mem _ _ _ hv]
      exact hp.symm
    · have hmem : (v,z)∉Icc 0 T ×ˢ D := fun h => hz h.2
      change (Icc 0 T ×ˢ D).indicator M (v,z)=_
      rw [indicator_of_notMem hmem]
      exact (show r.poisson v.toNNReal z=0 from if_neg (fun h => hz (radialDomain_subset_D h))).symm
  refine ⟨K,hKm,fun p => ?_,he⟩
  rcases p with ⟨v,z⟩
  by_cases hp : v∈Icc 0 T
  · rw [he v hp z]
    exact radial_poisson_nonneg r _ _
  · rw [show K (v,z)=0 from indicator_of_notMem (fun h => hp h.1) _]

/-- The original-clock Poisson factor of a restarted window is jointly
Borel on the time interval, with a nonnegative modification vanishing
outside the old survivor domain. -/
theorem window_sewn_poisson_borel {r : Radial} (hc : Continuous r.W) {s : ℝ≥0}
    {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow (r.rest s).W T θ A C u) :
    ∃ K : ℝ × ℂ → ℝ,Measurable K ∧ (∀ p,0≤K p) ∧ (∀ p,p.2∉r.dom s → K p=0) ∧
      ∀ v∈Icc 0 T,∀ z,K (v,z)=r.poisson (s+v.toNNReal) z := by
  obtain ⟨F,hFm,hF0,hFe⟩ := window_poisson_borel hw
  let O := r.dom s
  have hO := RadGen.isOpen_radialDomain (contW hc s)
  let g₀ := O.piecewise (r.g s) (fun _ => 0)
  have hgm : Measurable g₀ := (RadGen.continuousOn_radialMap (contW hc s)).measurable_piecewise continuousOn_const hO.measurableSet
  let K := (univ ×ˢ O).indicator (fun p : ℝ × ℂ => F (p.1,g₀ p.2))
  have hKm : Measurable K := (hFm.comp (measurable_fst.prodMk (hgm.comp measurable_snd))).indicator
    (MeasurableSet.univ.prod hO.measurableSet)
  have hKz (p : ℝ × ℂ) (hp : p.2∉O) : K p=0 := indicator_of_notMem (fun h => hp h.2) _
  have hKe (v : ℝ) {z : ℂ} (hz : z∈O) : K (v,z)=F (v,r.g s z) := by
    change (univ ×ˢ O).indicator (fun p : ℝ × ℂ => F (p.1,g₀ p.2)) (v,z)=_
    rw [indicator_of_mem (show (v,z)∈univ ×ˢ O from ⟨mem_univ _,hz⟩)]
    change F (v,g₀ z)=_
    rw [show g₀ z=r.g s z from piecewise_eq_of_mem _ _ _ hz]
  refine ⟨K,hKm,fun p => ?_,hKz,fun v hv z => ?_⟩
  · rcases p with ⟨v,z⟩
    by_cases hp : z∈O
    · rw [hKe v hp]
      exact hF0 _
    · rw [hKz (v,z) hp]
  · by_cases hz : z∈O
    · rw [hKe v hz,hFe v hv,radial_poisson_sew hz]
    · rw [hKz (v,z) hz,radial_poisson_sew_zero hz]

end IGBlueprint.Lib.N21_1Pair
