import IGBlueprint.Lib.N28_2UniformFiniteBankGraph

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- One fixed countable list of reference observations covers every
pair of already eligible record windows. The receiving chart itself
can subsequently be chosen at any common contact, with no conditioning
on that contact, including accumulation points. -/
theorem ae_uniform_record_pairs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {k v : ℝ} (hk : flowing k)
    {s : Side} {w w' : Word} (hw : w.ready) (hw' : w'.ready) (hO : hCap 2≤hWin)
    (D E : ℕ→Set Ω) (hDm : ∀ i,MeasurableSet (D i)) (hEm : ∀ i,MeasurableSet (E i))
    (F G : ℕ→Ω→Curve×Fld (hCap 2))
    (hF : ∀ i,AEMeasurable (F i) (P.restrict (D i)))
    (hG : ∀ j,AEMeasurable (G j) (P.restrict (E j)))
    (hFAC : ∀ i,(P.restrict (D i)).map (F i)≪localReference k w)
    (hGAC : ∀ j,(P.restrict (E j)).map (G j)≪localReference k w') :
    ∀ᵐ z∂P,∀ i j,z∈D i → z∈E j →
      ∀ C : Cap,∀ A B : BankView,C.valid → A.w=w → B.w=w' →
      A.good C v s → B.good C v s →
      (∀ x∈Ioo C.l C.r,∃ l,Tendsto A.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l) ∧
        Tendsto B.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l)) →
      MapsTo (localCoord A.f) (points C.inside) (points (hCap 2)) →
      MapsTo (localCoord B.f) (points C.inside) (points (hCap 2)) →
      coordField C.inside (localCoord A.f) A.a (chi k) (F i z).2 =
        coordField C.inside (localCoord B.f) B.a (chi k) (G j z).2 →
      BankView.agreesPast C A B (F i z).1 (G j z).1 := by
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro j
  let μ := P.restrict (D i∩E j)
  let H := fun z=>(F i z,G j z)
  have hFD : μ≤P.restrict (D i) := Measure.restrict_mono inter_subset_left le_rfl
  have hGE : μ≤P.restrict (E j) := Measure.restrict_mono inter_subset_right le_rfl
  have hFm := (hF i).mono_measure hFD
  have hGm := (hG j).mono_measure hGE
  have hH : AEMeasurable H μ := hFm.prodMk hGm
  have hJA : (μ.map H).map Prod.fst≪localReference k w := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hH]
    exact (Measure.absolutelyContinuous_of_le (Measure.map_mono_of_aemeasurable hFD (hF i))).trans (hFAC i)
  have hJB : (μ.map H).map Prod.snd≪localReference k w' := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hH]
    exact (Measure.absolutelyContinuous_of_le (Measure.map_mono_of_aemeasurable hGE (hG j))).trans (hGAC j)
  have h := ae_of_ae_map hH (ae_uniform_finite_bank_continuation (v:=v) (s:=s) hk hw hw' hO hJA hJB)
  filter_upwards [(ae_restrict_iff' ((hDm i).inter (hEm j))).1 h] with z hz hD hE
  exact hz ⟨hD,hE⟩

end IGBlueprint.Lib.N28_2
