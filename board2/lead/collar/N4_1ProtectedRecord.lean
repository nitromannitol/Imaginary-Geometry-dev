import IGBlueprint.Lib.N4_1DirectedRead
import IGBlueprint.Lib.N4_1SegmentMap
import IGBlueprint.Lib.N4_1ReferenceCap
import IGBlueprint.Lib.N4_1StoppedRecordRead

/-! The domain of finite generated original-coordinate observations
inside the closed cap is Borel, and carries a measurable stage whose
driver and trace remain continuous on the entire closed record. -/
set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint N4_1DirectedRead PathMeasurable N4_5ZF

theorem exists_protected_record_reader {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    ∃ (G : Set Curve) (R : Curve → Stage), MeasurableSet G ∧ Measurable R ∧
      (∀ d, Continuous (R d).W ∧ Continuous (R d).η) ∧
      (∀ d∈G, (R d).generated ∧ (R d).W 0=0 ∧ 0<(R d).life ∧ (R d).life≠⊤ ∧
        (R d).path=launchRecordMap N A d ∧
        ∀ t : ℝ≥0, (R d).η t∈launchClosedCap N A) ∧
      ∀ (a : Stage) (d : Curve), a.generated → Continuous a.W → a.W 0=0 →
        0<a.life → a.life≠⊤ → (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) →
        a.path=launchRecordMap N A d → a.path.trace⊆pt '' launchClosedCap N A →
        d∈G ∧ (R d).life=a.life ∧ (R d).W=a.W ∧ (R d).η=a.η := by
  obtain ⟨G₀,R₀,hG₀,hR₀,hc,hgood,he⟩ := exists_directed_stage_read
  let m := launchRecordMap N A
  let R := R₀ ∘ m
  have hm : Measurable m := measurable_launchRecordMap hA
  have hR : Measurable R := hR₀.comp hm
  have hL : Measurable (fun d => (R d).life) :=
    IGBlueprint.Lib.N2_3.measurable_drive_life.comp (IGBlueprint.Lib.N2_3.measurable_toDrive.comp hR)
  let G := m ⁻¹' G₀ ∩ {d | 0<(R d).life} ∩ {d | (R d).life≠⊤} ∩
    {d | (m d).trace⊆pt '' launchClosedCap N A}
  have hK : IsCompact (pt '' launchClosedCap N A) := by
    rw [launchClosedCap_pt hN hA]
    exact isCompact_F hN hA
  have hG : MeasurableSet G := (((hm hG₀).inter (measurableSet_lt measurable_const hL)).inter
    (measurableSet_eq_fun hL measurable_const).compl).inter
    (hm (N17_2Chart.isClosed_traceIn hK.isClosed).measurableSet)
  refine ⟨G,R,hG,hR,fun d => hc _,?_,?_⟩
  · intro d hd
    obtain ⟨hg,hW0,hpath'⟩ := hgood (m d) hd.1.1.1
    have hpath : (R d).path=m d := hpath'
    have hg' : (R d).generated := hg
    refine ⟨hg',hW0,hd.1.1.2,hd.1.2,hpath,?_⟩
    intro t
    have hmem : pt ((R d).η t)∈(R d).path.trace := by
      rw [path_eq_raw (good_of_generated hg'),N4_7Dim.trace_ofRaw]
      exact ⟨par t,raw_par hg' t⟩
    rw [hpath] at hmem
    exact OnePoint.coe_injective.mem_set_image.1 (hd.2 hmem)
  · intro a d ha hW hW0 hpos hfin hfr hpath htrace
    obtain ⟨hG,hl,hW',hη'⟩ := he a ha hW hW0 hfr
    have hm' : m d=a.path := hpath.symm
    have hl' : (R d).life=a.life := by change (R₀ (m d)).life=a.life; rwa [hm']
    have hp' : 0<(R d).life := by rw [hl']; exact hpos
    have hf' : (R d).life≠⊤ := by rw [hl']; exact hfin
    have hG' : m d∈G₀ := by rw [hm']; exact hG
    have ht' : (m d).trace⊆pt '' launchClosedCap N A := by rw [hm']; exact htrace
    refine ⟨⟨⟨⟨hG',hp'⟩,hf'⟩,ht'⟩,hl',?_,?_⟩
    · change (R₀ (m d)).W=a.W
      rwa [hm']
    · change (R₀ (m d)).η=a.η
      rwa [hm']

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_protected_record_reader
