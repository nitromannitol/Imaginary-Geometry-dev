import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_6GenuineBank
import IGBlueprint.Lib.N4_6ComponentSC

/-! The stopped inverse Loewner chart, expressed in a receiving physical
bank chart, contains a genuine half-plane neighborhood of the opening.
The interior image avoids the actual stopped trace, even if the original
stage has a finite lifetime or swallowed pockets outside the receiving cap. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6PostPhys

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6Zip IGBlueprint.Lib.N4_6ClearArc
open IGBlueprint.Lib.N4_6BankNhd IGBlueprint.Lib.N4_6GenuineBank IGBlueprint.Lib.N4_6Component
open QuantumZipper (Hbar fwdMapInv fwdMap fwdHull)

/-- The stopped spherical chart is continuous on the closed half-plane and
has the actual tip as its value at the opening. -/
theorem zipChart_geom {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) :
    ContinuousOn (a.zipChart t) (closure half) ∧
    MapsTo (a.zipChart t) (closure half) (closure half) ∧
    (∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z)) ∧
    a.zipChart t (pt 0) = pt (a.η t) := by
  obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,hγE⟩ := exists_global_prefix hg hW h0 ht
  have hZ := zipChart_of_global ht0 hγ hV hV0 hr hVE
  have hInv : fwdMapInv V t = a.unzip t := fwdMapInv_eq_of_eqOn t.coe_nonneg hr hVE
  have hmap (z : ℂ) (hz : z ∈ H) : a.zipChart t (pt z) = pt (a.unzip t z) := by
    rw [hZ.2 (subset_closure ⟨z,hz,rfl⟩),N6_3Inv.uzChart_pt hV hV0 t.coe_nonneg hz,hInv]
  have hm : MapsTo (a.zipChart t) half half := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hmap z hz,← hInv]
    exact ⟨_,QuantumZipper.RS.fwdMapInv_mem_H hV hV0 t.coe_nonneg hz,rfl⟩
  have hγLT : IsLoewnerTraceLT V r γ := ⟨hγ.1,hγ.2.1.mono Ico_subset_Ici_self,fun s hs _ => hγ.2.2 s hs⟩
  have hzero : pt (0 : ℂ) ∈ closure half := IGBlueprint.Lib.N1_1.pt_mem_cl (by simp)
  refine ⟨hZ.1,hm.closure_of_continuousOn hZ.1,hmap,?_⟩
  rw [hZ.2 hzero,uzChart_coe_of_mem (by simp [Hbar] : (0 : ℂ) ∈ Hbar),
    hγLT.extendFrom_zero hV hV0 t.coe_nonneg hr,hγE ⟨t.coe_nonneg,hr.le⟩]
  simp only [Real.toNNReal_coe]

/-- The post-stop physical image in the common receiving coordinate. -/
def postPhys (C : Cap) (A : BankView) (a : Stage) (t : ℝ≥0) (z : ℂ) : ℂ :=
  value (InverseOn A.f (closure (onSphere C.inside)) (a.zipChart t (pt z)))

/-- In every prescribed physical neighborhood of the cleared bank point, the
post-stop half-plane has a small conformal collar. Its interior is a subset
of the local complement of the actual stopped prefix. -/
theorem exists_postPhys_collar {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {O : Set Sph}
    (hO : IsOpen O) (hxO : realPt x ∈ O) {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (hcontact : pt (a.η t) = A.f (realPt x)) :
    ∃ r > 0, ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar) ∧
      postPhys C A a t 0 = (x : ℂ) ∧
      (∀ z ∈ ball (0 : ℂ) r ∩ Hbar, pt (postPhys C A a t z) ∈ O ∩ closure (onSphere C.inside) ∧
        A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z)) ∧
      MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ H)
        (localOff (points C.inside ∩ pt ⁻¹' O) A (a.segment t)) := by
  let K := closure (onSphere C.inside)
  let f := InverseOn A.f K
  let Z := a.zipChart t
  obtain ⟨hZc,hZm,hZH,hZ0⟩ := zipChart_geom hg hW h0 ht0 ht
  have h0cl : pt (0 : ℂ) ∈ closure half := IGBlueprint.Lib.N1_1.pt_mem_cl (by simp)
  have hZx : Z (pt 0) = A.f (realPt x) := hZ0.trans hcontact
  have hxK : realPt x ∈ K := IGBlueprint.Lib.N4_1.realPt_mem_closure hC ⟨hx.1.le,hx.2.le⟩
  have hf0 : f (Z (pt 0)) = realPt x := by rw [hZx]; exact inverse_left hA hxK
  obtain ⟨U,hUo,hUx,hUs⟩ := relative_nhd hC hA hx
  have hZU : Tendsto Z (𝓝[closure half] (pt 0)) (𝓝 (A.f (realPt x))) := by
    rw [← hZx]
    exact (hZc _ h0cl).tendsto
  have hZmem : ∀ᶠ z in 𝓝[closure half] (pt 0), Z z ∈ A.neighborhood C := by
    filter_upwards [hZU.eventually (hUo.mem_nhds hUx),self_mem_nhdsWithin] with z hzu hz
    exact hUs ⟨hzu,hZm hz⟩
  have hZmem0 : Z (pt 0) ∈ A.neighborhood C := ⟨realPt x,hxK,hZx.symm⟩
  have hZ' : Tendsto Z (𝓝[closure half] (pt 0)) (𝓝[A.neighborhood C] (Z (pt 0))) :=
    tendsto_nhdsWithin_iff.2 ⟨hZx ▸ hZU,hZmem⟩
  have hfZ : Tendsto (f ∘ Z) (𝓝[closure half] (pt 0)) (𝓝 (realPt x)) := by
    rw [← hf0]
    exact ((continuousOn_inverse hA _ hZmem0).tendsto.comp hZ')
  obtain ⟨B,hBo,hBx,hBgeom⟩ := bank_neighborhood hC hx
  have hevt : ∀ᶠ z in 𝓝[closure half] (pt 0), Z z ∈ A.neighborhood C ∧ f (Z z) ∈ O ∩ B := by
    filter_upwards [hZmem,hfZ.eventually ((hO.inter hBo).mem_nhds ⟨hxO,hBx⟩)] with z hz hfb
    exact ⟨hz,hfb⟩
  have hpt : Tendsto pt (𝓝[Hbar] (0 : ℂ)) (𝓝[closure half] (pt 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => IGBlueprint.Lib.N1_1.pt_mem_cl hz⟩
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hpt.eventually hevt))
  have hphys (z : ℂ) (hz : z ∈ ball (0 : ℂ) r ∩ Hbar) :
      f (Z (pt z)) ∈ O ∩ B ∧ f (Z (pt z)) ∈ K ∧ A.f (f (Z (pt z))) = Z (pt z) := by
    obtain ⟨hz1,hz2⟩ := hball hz.1 hz.2
    have h := inverse_spec hA hz1
    exact ⟨hz2,h.1,h.2⟩
  have hno (z : ℂ) (hz : z ∈ ball (0 : ℂ) r ∩ Hbar) : f (Z (pt z)) ≠ pole :=
    fun he => hC.2.2.2.2.2.2.2 (he ▸ (hphys z hz).2.1)
  have hcoe (z : ℂ) (hz : z ∈ ball (0 : ℂ) r ∩ Hbar) : pt (postPhys C A a t z) = f (Z (pt z)) :=
    N4_5.pt_value' (hno z hz)
  have hcontZ : ContinuousOn (Z ∘ pt) (ball (0 : ℂ) r ∩ Hbar) :=
    hZc.comp OnePoint.continuous_coe.continuousOn fun z hz => IGBlueprint.Lib.N1_1.pt_mem_cl hz.2
  have hcontF : ContinuousOn (f ∘ Z ∘ pt) (ball (0 : ℂ) r ∩ Hbar) :=
    (continuousOn_inverse hA).comp hcontZ fun z hz => (hball hz.1 hz.2).1
  have hcont : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar) := by
    intro z hz
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ Z ∘ pt)
      (N4_5.continuousAt_value (hno z hz)) (hcontF z hz)
  have hP0 : postPhys C A a t 0 = (x : ℂ) := by
    change value (f (Z (pt 0))) = _
    rw [hf0]
    rfl
  refine ⟨r,hr,hcont,hP0,fun z hz => ?_,?_⟩
  · rw [hcoe z hz]
    exact ⟨⟨(hphys z hz).1.1,(hphys z hz).2.1⟩,(hphys z hz).2.2⟩
  · intro z hz
    have hz' : z ∈ ball (0 : ℂ) r ∩ Hbar := ⟨hz.1,show 0 ≤ z.im from le_of_lt (show 0 < z.im from hz.2)⟩
    have hq := hphys z hz'
    have hco := hcoe z hz'
    have hinside : f (Z (pt z)) ∈ onSphere C.inside := by
      rcases hBgeom _ ⟨hq.1.2,hq.2.1⟩ with h | ⟨y,hy,he⟩
      · exact h
      · obtain ⟨w,hw,hwe,-⟩ := hA.2.2.2.2.2.2.2.2 y hy
        have he' : A.f (realPt y) = pt (a.unzip t z) := by
          rw [← he,hq.2.2]
          exact hZH z hz.2
        have hE : a.unzip t z = (w : ℂ) := OnePoint.coe_injective (he'.symm.trans hwe)
        have hH := QuantumZipper.RS.fwdMapInv_mem_H (hW.comp continuous_real_toNNReal)
          (show a.toDrive.realDriver 0 = 0 by simpa [Drive.realDriver] using h0) t.coe_nonneg hz.2
        change 0 < (a.unzip t z).im at hH
        rw [hE] at hH
        simpa using hH
    obtain ⟨w,hw,hwe⟩ := hinside
    have hw' : w = postPhys C A a t z := OnePoint.coe_injective (hwe.trans hco.symm)
    have hwC : postPhys C A a t z ∈ points C.inside := hw' ▸ hw
    refine ⟨⟨hwC,?_⟩,?_⟩
    · change pt (postPhys C A a t z) ∈ O
      rw [hco]
      exact hq.1.1
    · change A.f (pt (postPhys C A a t z)) ∉ (a.segment t).trace
      rw [hco,hq.2.2,show Z (pt z) = pt (a.unzip t z) from hZH z hz.2,N4_6PrefixGeom.trace_segment_generated hg]
      rintro ⟨w,hw,he⟩
      have hw' : w = a.unzip t z := OnePoint.coe_injective he
      have hmem : a.unzip t z ∈ H \ fwdHull a.toDrive.realDriver t := by
        change fwdMapInv (a.W ∘ Real.toNNReal) t z ∈ QuantumZipper.H \ fwdHull (a.W ∘ Real.toNNReal) t
        rw [← QuantumZipper.RS.image_fwdMapInv_H (hW.comp continuous_real_toNNReal)
          (show a.toDrive.realDriver 0 = 0 by simpa [Drive.realDriver] using h0) t.coe_nonneg]
        exact ⟨z,hz.2,rfl⟩
      have hhull := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 ht
      exact hmem.2 (hhull.symm ▸ ⟨hmem.1,Or.inl (subset_closure (hw' ▸ hw))⟩)

end IGBlueprint.Lib.N4_6PostPhys
