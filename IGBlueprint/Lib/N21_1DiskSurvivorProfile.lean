import IGBlueprint.Lib.N21_1DiskSurvivorBumpAE

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology Metric MeasureTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)
open InteractingSLE.GFF (bumpTest bumpMass)
open InteractingSLE.WangWu (ratPt)
open IGBlueprint.Lib.RadSew

/-- Weak continuity extends the countable surviving bump identities to
all live clocks and identifies the distribution on the surviving domain. -/
theorem ae_disk_survivor_of_bumps {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Radial} {a : CircleWord} {q b C : ℝ} {A : Radial × ℝ≥0 → DiskField}
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hvalid : ∀ᵐ ω ∂P,(X ω).valid)
    (hWeak : ∀ᵐ ω ∂P,∀ φ : DiskTest,ContinuousOn (fun t => A (X ω,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<(X ω).life})
    (hH : ∀ᵐ ω ∂P,∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life → HarmonicDist (A (X ω,t)) ((X ω).residual t))
    (hBump : ∀ m k : ℕ,∀ i : ℚ×ℚ×ℚ,
      ∀ᵐ ω ∂P, (dyad m k:ℝ≥0∞)<(X ω).life → 0<(i.2.2:ℝ) →
        closedBall (ratPt i.1 i.2.1) i.2.2⊆(X ω).dom (dyad m k) →
        A (X ω,dyad m k) (diskRationalBump i)=
          (X ω).survivorMean a q b C (dyad m k) (ratPt i.1 i.2.1)*((i.2.2:ℝ)^2*bumpMass)) :
    ∀ᵐ ω ∂P,∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life →
      Represents (A (X ω,t)) ((X ω).dom t) ((X ω).survivorMean a q b C t) := by
  have hAll := ae_all_iff.2 (fun m => ae_all_iff.2 (fun k => ae_all_iff.2 (hBump m k)))
  filter_upwards [hAll,hWeak,hH,hvalid] with ω hb hw hh hv t ht
  let r := X ω
  have hO : IsOpen (r.dom t) := RadGen.isOpen_radialDomain (contW (hc ω).1 t)
  have hOD : r.dom t⊆(dWin:Set ℂ) := by
    rw [show (dWin:Set ℂ)=D from points_diskWin]
    exact fun _ hz => radialDomain_subset_D hz
  have hsub : r.dom t⊆r.residual t := by
    change radialDomain r.W t⊆D\r.trace t
    rw [(hv.2 t ht).2.2.2.2.2]
    exact connectedComponentIn_subset _ _
  have hHd : HarmonicDist (A (r,t)) (r.dom t) := by
    obtain ⟨g,hg,hr⟩ := hh t ht
    exact ⟨g,hg.mono hsub,fun φ hp => hr φ (hp.trans hsub)⟩
  apply disk_represents_of_rationalBump hO hOD hHd (survivorMean_harmonic r (hc ω).1 a q b C t)
  intro i hδ hi
  let z := ratPt i.1 i.2.1
  let δ : ℝ := i.2.2
  have hBD := hi.trans hOD
  have he : diskRationalBump i=bumpTest z hδ hBD := dif_pos ⟨hδ,hBD⟩
  have hz := hi (mem_closedBall_self hδ.le)
  rw [he,radial_survivorMean_bump r (hc ω).1 a q b C t hδ hBD hi,← he]
  let ns : ℕ → ℝ≥0 := fun m => dyad m (flr m t)
  have hns : Tendsto ns atTop (𝓝 t) := tendsto_dyad_flr t
  have hnl (m : ℕ) : (ns m:ℝ≥0∞)<r.life := (ENNReal.coe_le_coe.2 (dyad_flr_le m t)).trans_lt ht
  have hnI (m : ℕ) : ns m∈Icc (0:ℝ≥0) t := ⟨zero_le,dyad_flr_le m t⟩
  have hnsL : Tendsto ns atTop (𝓝[{u : ℝ≥0 | (u:ℝ≥0∞)<r.life}] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hns,Eventually.of_forall hnl⟩
  have hnsI : Tendsto ns atTop (𝓝[Icc 0 t] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hns,Eventually.of_forall hnI⟩
  have hA : Tendsto (fun u => A (r,u) (diskRationalBump i))
      (𝓝[{u : ℝ≥0 | (u:ℝ≥0∞)<r.life}] t) (𝓝 (A (r,t) (diskRationalBump i))) := hw (diskRationalBump i) t ht
  have hM : Tendsto (fun u => r.survivorMean a q b C u z)
      (𝓝[Icc 0 t] t) (𝓝 (r.survivorMean a q b C t z)) :=
    radial_survivorMean_continuousOn r a q b C (hc ω) t hz t ⟨zero_le,le_rfl⟩
  have hlimA := hA.comp hnsL
  have hlimM := (hM.comp hnsI).mul_const (δ^2*bumpMass)
  apply tendsto_nhds_unique hlimA
  apply hlimM.congr
  intro m
  exact (hb m (flr m t) i (hnl m) hδ (hi.trans (radial_dom_subset_before (dyad_flr_le m t)))).symm

end IGBlueprint.Lib.N21_1Pair
