import IGBlueprint.Lib.N4_6LandingCompare
import IGBlueprint.Lib.N4_6MatchedLanding
import IGBlueprint.Lib.N4_6ProperTail
import IGBlueprint.Lib.N28_2UniformLanding
import IGBlueprint.Lib.N28_2UniversalRecordCarrier
import IGBlueprint.S04Local

/-! The second clause of 4.6, conditional only on the local launch graph
of 4.1. A limit contact is handled by restarting at a common genuine
landing end slightly before the prescribed contact and retaining both
compact observed futures past that contact. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N28_2

open IGBlueprint N62_4ChartLaw N62_4 IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6ReceiverSample IGBlueprint.Lib.N4_6LandingCompare
open IGBlueprint.Lib.N4_6MatchedLanding IGBlueprint.Lib.N4_6RationalWindow
open IGBlueprint.Lib.N4_6PhysicalRun IGBlueprint.Lib.N4_6ProperTail
open IGBlueprint.Lib.N4_6CommonPrefix IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_8

/-- Deterministic continuation at every later-selected common receiving
chart follows from the chart-independent ready-word and actual
genuine-landing tests. -/
theorem agreesPast_uniform_samples {C : Cap} (hC : C.valid) {A B : BankView} {k v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s)
    (hangle : ∀ x∈Ioo C.l C.r,∃ l,Tendsto A.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l) ∧
      Tendsto B.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l))
    {a b : Stage} {h h' : HField}
    (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0) (hla : 0<a.life) (hlb : 0<b.life)
    (hSimpleA : SimpleStage a) (hSimpleB : SimpleStage b)
    {Ba Bb : ℝ≥0→ℝ}
    (hpa : InteractingSLE.IsIntegratedSLEPath k A.w.xL A.w.xR A.w.ρL A.w.ρR a.W
      (fun i=>a.toDrive.left A.w i) (fun j=>a.toDrive.right A.w j) Ba a.life)
    (hpb : InteractingSLE.IsIntegratedSLEPath k B.w.xL B.w.xR B.w.ρL B.w.ρR b.W
      (fun i=>b.toDrive.left B.w i) (fun j=>b.toDrive.right B.w j) Bb b.life)
    {U : Set (Word×(Curve×HField))}
    (hReady : ∀ p∈U,p.1.ready)
    (hLandA : ∀ t : ℝ≥0,a.landingEnd A.w s v t → ∃ a' : Stage,
      a'.generated ∧ Continuous a'.W ∧ a'.W 0=0 ∧ a'.life=a.life-t ∧
      (∀ u : ℝ≥0,(u:ℝ≥0∞)<a'.life → a'.W u=a.W (t+u)-a.W t) ∧
      (a.reword A.w t,(a'.path,a.active k h t))∈U)
    (hLandB : ∀ t : ℝ≥0,b.landingEnd B.w s v t → ∃ b' : Stage,
      b'.generated ∧ Continuous b'.W ∧ b'.W 0=0 ∧ b'.life=b.life-t ∧
      (∀ u : ℝ≥0,(u:ℝ≥0∞)<b'.life → b'.W u=b.W (t+u)-b.W t) ∧
      (b.reword B.w t,(b'.path,b.active k h' t))∈U)
    {G : ∀ i : DiskRadii,Word×Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ)×Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ)×HField→Fld (diskRadiiNest i).middle.inside}
    (hTest : ∀ p∈U,∀ᵐ X∂gauss,∀ i,(p.1,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord p.1,E i (X,p.2.2))=S i (X,p.2.1))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈QuantumZipper.Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
      ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    (hfield : A.read C k h=B.read C k h') :
    BankView.agreesPast C A B a.path b.path := by
  intro x hx u t r q hc hd he
  obtain ⟨O,hO,hxO,hland⟩ := exists_matched_landing_with_tail hC hA hB hx ha hb hWa hWb
    ha0 hb0 hla hlb hSimpleA hSimpleB hc hd he
  obtain ⟨j,hj,hxj,hjO,hVeq,hbase,-⟩ := exists_rational_window hC hx hO hxO
  let i : WindowIndex C := ⟨j,hj,fun z hz => (hVeq.symm ▸ hz).1⟩
  obtain ⟨y,hy,hyj,a₀,b₀,ha₀,hb₀,hAt,hBq,htu,htv,hpast,hobsA,hobsB⟩ :=
    hland (rationalNeighborhood j) (rationalNeighborhood_open j) hxj
  have htraceA : a.path.trace ⊆ closure half := by
    rw [path_eq_raw (good_of_generated ha)]
    exact N3_2.trace_raw ha
  have htraceB : b.path.trace ⊆ closure half := by
    rw [path_eq_raw (good_of_generated hb)]
    exact N3_2.trace_raw hb
  obtain ⟨d,htd,hd1,hdobs⟩ := exists_continuation_in_open hC hA hx htraceA hc (rationalNeighborhood_open j) hxj
  obtain ⟨e,hqe,he1,heobs⟩ := exists_continuation_in_open hC hB hx htraceB hd (rationalNeighborhood_open j) hxj
  have hAobs (τ : ℝ) (hτ : τ ∈ Icc (cl a a₀) d) : a.path.run τ ∈ A.neighborhood C ∧
      InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ) ∈ rationalNeighborhood j := by
    rcases le_or_gt τ t with hh | hh
    · have h := hobsA τ ⟨hτ.1,hh⟩
      exact ⟨h.1,h.2.1.2⟩
    · have h := hdobs τ ⟨hh.le,hτ.2⟩
      exact ⟨h.1,h.2.1⟩
  have hBobs (τ : ℝ) (hτ : τ ∈ Icc (cl b b₀) e) : b.path.run τ ∈ B.neighborhood C ∧
      InverseOn B.f (closure (onSphere C.inside)) (b.path.run τ) ∈ rationalNeighborhood j := by
    rcases le_or_gt τ q with hh | hh
    · have h := hobsB τ ⟨hτ.1,hh⟩
      exact ⟨h.1,h.2.1.2⟩
    · have h := heobs τ ⟨hh.le,hτ.2⟩
      exact ⟨h.1,h.2.1⟩
  obtain ⟨A',hA'gen,hA'W,hA'0,hA'life,hA'shift,hA'E⟩ := hLandA a₀ ha₀
  obtain ⟨B',hB'gen,hB'W,hB'0,hB'life,hB'shift,hB'E⟩ := hLandB b₀ hb₀
  obtain ⟨d',hd',e',he',hdIn,heIn,hpiece⟩ :=
    uniform_landing_pieces hC hA hB hangle ha hb hA'gen hB'gen hWa hWb ha0 hb0 hA'W hB'W hA'0 hB'0
      hla hlb hSimpleA hSimpleB hpa hpb hy i hyj.2 hVeq hbase ha₀ hb₀ hAt hBq
      hA'life hB'life hA'shift hB'shift (fun z hz=>hpast z ⟨hjO hz.1,hz.2⟩)
      (htu.trans_lt htd) hd1 (htv.trans_lt hqe) he1 hAobs hBobs hfield
      (hReady _ hA'E) (hReady _ hB'E) (hTest _ hA'E) (hTest _ hB'E) hCode
  have htd' := htd.trans_le hd'.1
  have hqe' := hqe.trans_le he'.1
  have hca : InjOn a.path.run (Ico (cl a a₀) d') :=
    (injOn_run_before_end ha hWa ha0 hla hSimpleA).mono (show Ico (cl a a₀) d' ⊆ Ico (0 : ℝ) 1 from fun z hz => ⟨(cl_mem a a₀).1.trans hz.1,hz.2.trans_le hd'.2⟩)
  have hcb : InjOn b.path.run (Ico (cl b b₀) e') :=
    (injOn_run_before_end hb hWb hb0 hlb hSimpleB).mono (show Ico (cl b b₀) e' ⊆ Ico (0 : ℝ) 1 from fun z hz => ⟨(cl_mem b b₀).1.trans hz.1,hz.2.trans_le he'.2⟩)
  have htail := equal_tail_after_proper_contact hC hA hB hx (cl_mem a a₀).1 htu htd' hd'.2
    (cl_mem b b₀).1 htv hqe' he'.2 hdIn heIn hca hcb hc.2.2.2.1 hd.2.2.2.1 hpiece
  exact ⟨d',e',htd',hd'.2,hqe',he'.2,
    (image_mono (Icc_subset_Icc_left htu)).trans hdIn,(image_mono (Icc_subset_Icc_left htv)).trans heIn,htail⟩

/-- Two given full paired reference marginals give a simultaneous
comparison for every common receiving cap and its two genuine bank
charts. In particular the charts may be chosen using the two samples
after this conull event has been imposed. -/
theorem ae_uniform_bank_continuation {k : ℝ} (hk : ordinary k)
    {w w' : Word} (hw : w.ready) (hw' : w'.ready) (s : Side) (v : ℝ)
    {J : Measure ((Curve×HField)×(Curve×HField))}
    (hJA : J.map Prod.fst≪paired k w) (hJB : J.map Prod.snd≪paired k w') :
    ∀ᵐ p∂J,∀ C : Cap,∀ A B : BankView,C.valid → A.w=w → B.w=w' →
      A.good C v s → B.good C v s →
      (∀ x∈Ioo C.l C.r,∃ l,Tendsto A.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l) ∧
        Tendsto B.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l)) →
      A.read C k p.1.2=B.read C k p.2.2 → BankView.agreesPast C A B p.1.1 p.2.1 := by
  obtain ⟨G,S,E,U,hUm,hReady,hFull,hTest,hCode⟩ :=
    exists_chart_uniform hk.1 (n4_1 k hk.1).1
  have hA := ae_of_ae_map measurable_fst.aemeasurable
    (hJA.ae_le (ae_return_reference_carrier hk hw hUm hFull s v))
  have hB := ae_of_ae_map measurable_snd.aemeasurable
    (hJB.ae_le (ae_return_reference_carrier hk hw' hUm hFull s v))
  filter_upwards [hA,hB] with p hp hp'
  obtain ⟨a,haPath,ha,hWa,ha0,hla,hsa,⟨Ba,hpa⟩,hU₁,hLandA⟩ := hp
  obtain ⟨b,hbPath,hb,hWb,hb0,hlb,hsb,⟨Bb,hpb⟩,hU₂,hLandB⟩ := hp'
  intro C A B hC hAw hBw hA hB hangle hfield
  have hLA : ∀ t : ℝ≥0,a.landingEnd A.w s v t → ∃ a' : Stage,
      a'.generated ∧ Continuous a'.W ∧ a'.W 0=0 ∧ a'.life=a.life-t ∧
      (∀ u : ℝ≥0,(u:ℝ≥0∞)<a'.life → a'.W u=a.W (t+u)-a.W t) ∧
      (a.reword A.w t,(a'.path,a.active k p.1.2 t))∈U := by
    rw [hAw]
    intro t ht
    obtain ⟨K,a',_,_,hg,hW,h0,hl,hs,_,hE⟩ := hLandA t ht
    exact ⟨a',hg,hW,h0,hl,hs,hE⟩
  have hLB : ∀ t : ℝ≥0,b.landingEnd B.w s v t → ∃ b' : Stage,
      b'.generated ∧ Continuous b'.W ∧ b'.W 0=0 ∧ b'.life=b.life-t ∧
      (∀ u : ℝ≥0,(u:ℝ≥0∞)<b'.life → b'.W u=b.W (t+u)-b.W t) ∧
      (b.reword B.w t,(b'.path,b.active k p.2.2 t))∈U := by
    rw [hBw]
    intro t ht
    obtain ⟨K,b',_,_,hg,hW,h0,hl,hs,_,hE⟩ := hLandB t ht
    exact ⟨b',hg,hW,h0,hl,hs,hE⟩
  rw [←haPath,←hbPath]
  exact agreesPast_uniform_samples hC hA hB hangle ha hb hWa hWb ha0 hb0 hla hlb hsa hsb
    (hAw.symm ▸ hpa) (hBw.symm ▸ hpb) hReady hLA hLB hTest hCode hfield

end IGBlueprint.Lib.N28_2
