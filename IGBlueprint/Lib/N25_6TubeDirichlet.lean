import IGBlueprint.Lib.N25_6TubeDifference
import IGBlueprint.Lib.N25_6TubeCutoff
import IGBlueprint.Lib.N2_2PTest
import InteractingSLE.GFF.LocalSets.Truncation
import InteractingSLE.GFF.LocalSets.AbsContBoundary

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.GFF LQGMetric

/-- The Dirichlet truncation theorem applies to any valid cap, using
an open buffer that stays inside that cap on the upper side. The
grounded correction is zero on every relevant frontier point. -/
theorem cap_dirichlet_approx {C : Cap} (hC : C.valid) {u χ : ℂ→ℝ} {O : Set ℂ}
    (hu : Harmonic (points C.inside) u)
    (huc : ContinuousOn u (closure (points C.inside)))
    (hu0 : ∀ x∈C.flat,u x=0)
    (hO : IsOpen O) (hOV : O∩H⊆points C.inside)
    (hχ : smooth χ) (hχK : HasCompactSupport χ) (hχO : tsupport χ⊆O) :
    ∃ g : ℕ→HTest,
      (∃ v : ℝ,Tendsto (fun n=>energy H (g n)) atTop (𝓝 v)) ∧
      Tendsto (fun p : ℕ×ℕ=>energy H (fun z=>g p.1 z-g p.2 z)) atTop (𝓝 0) ∧
      (∀ φ : HTest,Tendsto (fun n=>∫ z,g n z*φ z) atTop (𝓝 (∫ z,χ z*u z*φ z))) ∧
      ∀ φ : HTest,Tendsto (fun n=>dirPair H (g n) φ) atTop (𝓝 (∫ z,χ z*u z*dirTest φ z)) := by
  let V := points C.inside
  have hV : IsOpen V := C.inside.isOpen
  have hVH : V⊆H := N4_1.inside_le_hWin hC
  have hbd : ∀ z∈frontier V∩O,Tendsto u (𝓝[V] z) (𝓝 0) := by
    intro z hz
    have hcl := frontier_subset_closure hz.1
    have him : 0≤z.im := cap_closure_Hbar hC hcl
    have hz0 : z.im=0 := by
      by_contra hne
      have hp : 0<z.im := lt_of_le_of_ne him (Ne.symm hne)
      exact (hV.frontier_eq ▸ hz.1).2 (hOV ⟨hz.2,hp⟩)
    have he : z=(z.re:ℂ) := Complex.ext rfl (by simp [hz0])
    have hx : z.re∈C.flat := N4_1.cap_real_mem_flat_of_closure hC (he ▸ hcl)
    have huz : u z=0 := by rw [he];exact hu0 z.re hx
    rw [←huz]
    exact (huc z hcl).mono subset_closure
  have hcu : ContinuousOn u V := huc.mono subset_closure
  let g (n : ℕ) : HTest :=
    ⟨truncCutoff V u χ (epsSeq n),
      contDiff_truncCutoff hV hu hbd hχO hχ (epsSeq_pos n),
      hasCompactSupport_truncCutoff hχK _,
      (tsupport_truncCutoff_subset hV hcu hbd hχO (epsSeq_pos n)).trans hVH⟩
  obtain ⟨v,hv,hw,hpair⟩ := exists_dirichlet_approx hV hu hbd hχO hχ hχK
  have hsupp (n : ℕ) : tsupport (g n : ℂ→ℝ)⊆V :=
    tsupport_truncCutoff_subset hV hcu hbd hχO (epsSeq_pos n)
  have henergy (n : ℕ) : energy H (g n)=energy V (g n) :=
    (N2_2Integrand.energy_eq (hsupp n) hVH).symm
  have henergySub (p : ℕ×ℕ) :
      energy H (fun z=>g p.1 z-g p.2 z)=energy V (fun z=>g p.1 z-g p.2 z) :=
    (N2_2Integrand.energy_eq ((tsupport_sub (g p.1 : ℂ→ℝ) (g p.2 : ℂ→ℝ)).trans
      (union_subset (hsupp p.1) (hsupp p.2))) hVH).symm
  have hind (φ : HTest) : (∫ z,χ z*V.indicator u z*φ z)=∫ z,χ z*u z*φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z=>?_ )
    by_cases hχz : χ z=0
    · simp [hχz]
    · by_cases hφz : φ z=0
      · simp [hφz]
      · have hzV := hOV ⟨hχO (subset_tsupport _ hχz),φ.tsupport_subset (subset_tsupport _ hφz)⟩
        show χ z*V.indicator u z*φ z=χ z*u z*φ z
        rw [Set.indicator_of_mem hzV]
  have hpairH (φ : HTest) : Tendsto (fun n=>∫ z,g n z*φ z) atTop (𝓝 (∫ z,χ z*u z*φ z)) := by
    rw [←hind φ]
    exact hpair φ φ.continuous φ.hasCompactSupport
  refine ⟨g,⟨v,by simp only [henergy]; exact hv⟩,by simp only [henergySub]; exact hw,hpairH,?_⟩
  intro φ
  have hp (n : ℕ) : dirPair H (g n) φ=∫ z,g n z*dirTest φ z := by
    have h1 := N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
      (g n).tsupport_subset φ.tsupport_subset
    have h2 := N2_2Integrand.inner_covVec_dirTest_left QuantumZipper.isOpen_H subset_rfl
      (g n).tsupport_subset (dirTest φ)
    exact h1.symm.trans h2
  simp_rw [hp]
  exact hpairH (dirTest φ)

/-- The actual arbitrary nest yields a harmonic target correction
and precisely the Dirichlet approximation required by the initial
positive whole-field tilt. -/
theorem tube_dirichlet_shift (o : Opening) (N : Nest) (hu : o.usable N) (q b : ℝ) :
    ∃ L : ℂ→ℂ,∃ χ : ℂ→ℝ,∃ g : ℕ→HTest,
      ContinuousOn L (closure (points N.outer.inside)) ∧ DifferentiableOn ℂ L (points N.outer.inside) ∧
      (∀ z∈closure (points N.outer.inside),Complex.exp (L z)=I*(z-o.z)) ∧
      (∀ x∈N.outer.flat,L x=Complex.log (I*((x:ℂ)-o.z))) ∧ smooth χ ∧ HasCompactSupport χ ∧
      (∀ z∈closure (points N.middle.inside),χ z=1) ∧
      (∃ ε>0,EqOn χ 1 (thickening ε (closure (points N.middle.inside)))) ∧
      tsupport χ∩H⊆points N.outer.inside ∧
      (∀ z∈closure (points N.outer.inside),
        o.windowTerm N q b z-tubeTargetDiff (o.a.strength q) b o.z L z=
          -2*(o.a.strength q-chi q)*(lowerTargetLog o.z z).im+openingMeanConstant o q) ∧
      LocallyIntegrableOn (fun z=>χ z*tubeTargetDiff (o.a.strength q) b o.z L z) H ∧
      (∃ v : ℝ,Tendsto (fun n=>energy H (g n)) atTop (𝓝 v)) ∧
      Tendsto (fun p : ℕ×ℕ=>energy H (fun z=>g p.1 z-g p.2 z)) atTop (𝓝 0) ∧
      (∀ φ : HTest,Tendsto (fun n=>∫ z,g n z*φ z) atTop
        (𝓝 (∫ z,χ z*tubeTargetDiff (o.a.strength q) b o.z L z*φ z))) ∧
      ∀ φ : HTest,Tendsto (fun n=>dirPair H (g n) φ) atTop
        (𝓝 (∫ z,χ z*tubeTargetDiff (o.a.strength q) b o.z L z*dirTest φ z)) := by
  obtain ⟨L,hLc,hLd,hLe,hLreal,hEq⟩ := windowTerm_targetDiff o N hu q b
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  obtain ⟨hcu,hharm,hzero⟩ := tubeTargetDiff_harmonic hu.2.1.2.2.1 hz hu.2.2
    hLc hLd hLe hLreal (o.a.strength q) b
  obtain ⟨r,hr,hcap,-,-⟩ := tube_buffer hu
  let K := closure (points N.middle.inside)
  let W : Window := ⟨thickening r K,isOpen_thickening⟩
  obtain ⟨χ,hχ,hOne,hSupp⟩ := N22_1.exists_supported_seam_plateau
    (N4_1.isCompact_closure_cap hu.2.1.2.1)
      (L:=K) (U:=W) subset_rfl (show 0<r/2 by linarith)
      (show r/2<r by linarith) (show thickening r K ⊆ points W from subset_rfl)
  obtain ⟨g,hg⟩ := cap_dirichlet_approx hu.2.1.2.2.1 hharm hcu hzero isOpen_thickening
    hcap hχ.1 hχ.2.1 hSupp
  have hcont : ContinuousOn (fun z=>χ z*tubeTargetDiff (o.a.strength q) b o.z L z) H := by
    intro z hz
    by_cases hs : z∈tsupport χ
    · have hzO : z∈points N.outer.inside := hcap ⟨hSupp hs,hz⟩
      exact ((hχ.1.continuous.continuousAt).mul
        ((hcu.mono subset_closure).continuousAt (N.outer.inside.isOpen.mem_nhds hzO))).continuousWithinAt
    · have he : χ=ᶠ[𝓝 z] (fun _=>0) := notMem_tsupport_iff_eventuallyEq.1 hs
      have hzero : (fun z=>χ z*tubeTargetDiff (o.a.strength q) b o.z L z)=ᶠ[𝓝 z] (fun _=>0) :=
        he.mono fun w hw=>by simp [hw]
      exact (continuousAt_const.congr_of_eventuallyEq hzero).continuousWithinAt
  exact ⟨L,χ,g,hLc,hLd,hLe,hLreal,hχ.1,hχ.2.1,fun z hz=>hOne (self_subset_thickening (show 0<r/2 by linarith) K hz),
    ⟨r/2,half_pos hr,hOne⟩,fun z hz=>hcap ⟨hSupp hz.1,hz.2⟩,hEq,
    hcont.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet,hg⟩

end IGBlueprint.Lib.N25_6
