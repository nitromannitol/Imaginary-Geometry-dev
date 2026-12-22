import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N29_1GivenBank
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N22_1MaxGraph
import IGBlueprint.S24Window
import IGBlueprint.S21Radial
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N21_2Inward
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskMarginal
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N21_2GivenRecode
import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Lib.N21_2EntranceWindow
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N21_3Center
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N20_0TraceRead
import IGBlueprint.Lib.N21_2SequenceUnique
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.S04Path
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N34_2_Angles
import IGBlueprint.Lib.N34_2_Reader
import IGBlueprint.Lib.N34_2_Inverse
import IGBlueprint.Lib.N34_2_InvertedChart
import IGBlueprint.Lib.N34_2_ChartLaw
import IGBlueprint.Lib.N34_2_WholeRegular
import IGBlueprint.Lib.N34_2_EarlyKernel
import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N34_2_Tail
import IGBlueprint.Lib.N34_2_Phase
import IGBlueprint.Lib.N34_2_VisitLevels
import IGBlueprint.Lib.N34_2_SurveyProbability
import IGBlueprint.Lib.N34_2_LevelRead
import IGBlueprint.Lib.N34_2_TailRead
import IGBlueprint.Lib.N34_2_DiskKernel
import IGBlueprint.Lib.N34_2_KernelMarginal
import IGBlueprint.Lib.N34_2_KernelPaths
import IGBlueprint.Lib.N34_2_Winner
import IGBlueprint.Lib.N34_2_WinnerLimit
import IGBlueprint.Lib.N34_2_Compose
import IGBlueprint.Lib.N34_2_Rechart
import IGBlueprint.Lib.N34_2_InteriorBV
import IGBlueprint.Lib.N34_2_ItoBound
import IGBlueprint.Lib.N34_2_Occupation
import IGBlueprint.Lib.N34_2_NoEndpointDrift
import IGBlueprint.Lib.N34_2_First
import IGBlueprint.Lib.N34_2_Retune

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib
variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Card 31 with card 30 applied. -/
theorem EarlyKernel (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (hR : d.restarts P) (s : ℝ) (n i : ℕ) (hi : i ≤ n) :
    let H₀ := fun (s : ℝ) (x : Ω) (u : ℝ) =>
      let v := min u s
      (cis (-(d.e x).w v),(d.e x).w v - (d.e x).v v)
    let Y₀ := fun (s : ℝ) (x : Ω) =>
      let e := d.e x
      let c := -fracTurn (-e.w s) - e.w s
      let r : Radial := ⟨fun t => e.w (s+t)+c,
        fun i t => if i = 0 then e.v (s+t)+c else 0,⊤⟩
      diskReduction p.r (r, shift (e.diskField p s (d.h x).rep) (-p.P))
    Given (P.restrict {x | x ∈ d.active i ∧ d.s i x < s ∧ ∀ l ≤ n, x ∈ d.active l →
      d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)}) (H₀ s) (Y₀ s) (fun z => (diskK p.q p.b p.C (CircleWord.reciprocal (-(z s).1.arg) (-(z s).1.arg-(z s).2) p.ρ)).map (diskReduction p.r)) := by
  exact IGBlueprint.Lib.N34_2.early_kernel_of_retune hp hK hr P d hd hR s n i hi
    (fun w v hw k => Retune hp w v hw k)

set_option maxHeartbeats 1000000 in
/-- Card 32: the fixed-time kernel. -/
theorem FixedKernel (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (hR : d.restarts P) :
    let H₀ := fun (s : ℝ) (x : Ω) (u : ℝ) =>
      let v := min u s
      (cis (-(d.e x).w v),(d.e x).w v - (d.e x).v v)
    let Y₀ := fun (s : ℝ) (x : Ω) =>
      let e := d.e x
      let c := -fracTurn (-e.w s) - e.w s
      let r : Radial := ⟨fun t => e.w (s+t)+c,
        fun i t => if i = 0 then e.v (s+t)+c else 0,⊤⟩
      diskReduction p.r (r, shift (e.diskField p s (d.h x).rep) (-p.P))
    ∀ s : ℝ, Given (P) (H₀ s) (Y₀ s) (fun z => (diskK p.q p.b p.C (CircleWord.reciprocal (-(z s).1.arg) (-(z s).1.arg-(z s).2) p.ρ)).map (diskReduction p.r)) := by
  intro H₀ Y₀ s
  let E := fun (n i : ℕ) => {x | x ∈ d.active i ∧ d.s i x < s ∧ ∀ l ≤ n, x ∈ d.active l →
      d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)}
  have hfirst : ∀ n i, i ≤ n → Known (d.law P i) (observed (d.Z i)) (E n i) ∧
      ∀ᵐ x ∂P, ∀ᶠ m in atTop, ∃! l, l ≤ m ∧ x ∈ E m l :=
    fun n i hi => First P d hd 0 s n i hi
  have hconv : ∀ᵐ x ∂P, ∀ᶠ m in atTop, ∃! l, l ≤ m ∧ x ∈ E m l := (hfirst 0 0 le_rfl).2
  have hnull : ∀ n i, i ≤ n → NullMeasurableSet (E n i) P := by
    intro n i hi
    obtain ⟨B, hB, hEB⟩ := (hfirst n i hi).1
    obtain ⟨C, hC, hCB⟩ := hB
    have ha : NullMeasurableSet (d.active i) P := (hd.2.2 i).1
    have hZ : AEMeasurable (d.Z i) (P.restrict (d.active i)) := (hd.2.2 i).2.1
    have h1 : ∀ᵐ x ∂P.restrict (d.active i), (x ∈ E n i ↔ x ∈ (hZ.mk (d.Z i)) ⁻¹' C) := by
      filter_upwards [show ∀ᵐ x ∂P.restrict (d.active i), (x ∈ E n i ↔ x ∈ B) from hEB,
        hZ.ae_eq_mk] with x h1 h2
      rw [h1, ← hCB]
      simp only [mem_preimage, h2]
    have h2 : E n i =ᵐ[P] ((hZ.mk (d.Z i)) ⁻¹' C ∩ d.active i : Set Ω) := by
      filter_upwards [(ae_restrict_iff'₀ ha).1 h1] with x h
      refine propext ⟨fun he => ?_, fun hc => ?_⟩
      · have hx : x ∈ E n i := he
        exact ⟨(h hx.1).1 hx, hx.1⟩
      · exact (h hc.2).2 hc.1
    exact ((hZ.measurable_mk hC).nullMeasurableSet.inter ha).congr h2.symm
  have hdisj : ∀ n i i', i ≤ n → i' ≤ n → ∀ x, x ∈ E n i → x ∈ E n i' → i = i' := by
    intro n i i' hi hi' x h h'
    rcases h.2.2 i' hi' h'.1 with a | ⟨a, b⟩
    · rcases h'.2.2 i hi h.1 with c | ⟨c, e⟩
      · exact absurd (a.trans c) (lt_irrefl _)
      · rw [c] at a
        exact absurd a (lt_irrefl _)
    · rcases h'.2.2 i hi h.1 with c | ⟨c, e⟩
      · rw [a] at c
        exact absurd c (lt_irrefl _)
      · exact le_antisymm b e
  let I := {q : ℕ × ℕ // q.2 ≤ q.1}
  have hG := fun q : I => EarlyKernel hp hK hr P d hd hR s q.1.1 q.1.2 q.2
  have hcov : ∀ᵐ x ∂P, x ∈ ⋃ q : I, E q.1.1 q.1.2 := by
    filter_upwards [hconv] with x h
    obtain ⟨m, hm⟩ := h.exists
    obtain ⟨l, hl, -⟩ := hm
    exact mem_iUnion.2 ⟨⟨(m,l), hl.1⟩, hl.2⟩
  have hres : P.restrict (⋃ q : I, E q.1.1 q.1.2) = P := Measure.restrict_eq_self_of_ae_mem hcov
  have hF : AEMeasurable (H₀ s) P := by
    rw [← hres]
    exact aemeasurable_iUnion_iff.2 fun q => (hG q).1
  have hY : AEMeasurable (Y₀ s) P := by
    rw [← hres]
    exact aemeasurable_iUnion_iff.2 fun q => (hG q).2.1
  have hsum : P ≤ Measure.sum (fun q : I => P.restrict (E q.1.1 q.1.2)) := by
    conv_lhs => rw [← hres]
    exact Measure.restrict_iUnion_le
  have hFs : AEMeasurable (H₀ s) (Measure.sum fun q : I => P.restrict (E q.1.1 q.1.2)) :=
    AEMeasurable.sum_measure fun q => (hG q).1
  have hle : P.map (H₀ s) ≤
      Measure.sum (fun q : I => (P.restrict (E q.1.1 q.1.2)).map (H₀ s)) := by
    rw [← Measure.map_sum hFs]
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.map_apply_of_aemeasurable (hFs.mono_measure hsum) hS,
      Measure.map_apply_of_aemeasurable hFs hS]
    exact hsum _
  have hK' := (AEMeasurable.sum_measure fun q : I => (hG q).2.2.1).mono_measure hle
  refine ⟨hF, hY, hK', ae_mono hle (Measure.ae_sum_iff.2 fun q => (hG q).2.2.2.1), ?_⟩
  intro A B hA hB
  let Fn := fun n => ⋃ i ∈ Finset.range (n+1), E n i
  let W := fun n => {x | ∀ m ≥ n, x ∈ Fn m}
  set R := {x | H₀ s x ∈ A ∧ Y₀ s x ∈ B} with hRdef
  set S := (H₀ s) ⁻¹' A with hSdef
  have hRn : NullMeasurableSet R P := (hF.nullMeasurable hA).inter (hY.nullMeasurable hB)
  have hmem : ∀ n i, i ∈ Finset.range (n+1) → i ≤ n := fun n i h =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 h)
  have hFn : ∀ n, NullMeasurableSet (Fn n) P := fun n =>
    (Finset.range (n+1)).nullMeasurableSet_biUnion fun i h => hnull n i (hmem n i h)
  have hWn : ∀ n, NullMeasurableSet (W n) P := by
    intro n
    have e : W n = ⋂ m, ⋂ (_ : n ≤ m), Fn m := by
      ext x
      simp [W]
    rw [e]
    exact NullMeasurableSet.iInter fun m => NullMeasurableSet.iInter fun _ => hFn m
  have hWm : Monotone W := fun a b h x hx m hm => hx m (h.trans hm)
  have hWF : ∀ n, W n ⊆ Fn n := fun n x h => h n le_rfl
  have hW : ∀ᵐ x ∂P, x ∈ ⋃ n, W n := by
    filter_upwards [hconv] with x h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine mem_iUnion.2 ⟨N, fun m hm => ?_⟩
    obtain ⟨l, hl, -⟩ := hN m hm
    exact mem_iUnion₂.2 ⟨l, Finset.mem_range.2 (Nat.lt_succ_of_le hl.1), hl.2⟩
  have hae : ∀ n, Set.Pairwise (↑(Finset.range (n+1)) : Set ℕ)
      (Function.onFun (AEDisjoint P) (E n)) := by
    intro n i hi i' hi' hne
    refine (Set.disjoint_left.2 fun x h h' => hne ?_).aedisjoint
    exact hdisj n i i' (hmem n i hi) (hmem n i' hi') x h h'
  set g : Ω → ℝ≥0∞ := fun x => (diskK p.q p.b p.C (CircleWord.reciprocal (-(H₀ s x s).1.arg)
      (-(H₀ s x s).1.arg-(H₀ s x s).2) p.ρ)).map (diskReduction p.r) B with hg
  have hn : ∀ n, P (R ∩ Fn n) = ∫⁻ x in S ∩ Fn n, g x ∂P := by
    intro n
    have hcell : ∀ i ∈ Finset.range (n+1), P (R ∩ E n i) = ∫⁻ x in S ∩ E n i, g x ∂P := by
      intro i hi
      have h := (hG ⟨(n,i), hmem n i hi⟩).2.2.2.2 A B hA hB
      rw [Measure.restrict_apply₀' (hnull n i (hmem n i hi)),
        Measure.restrict_restrict₀' (hnull n i (hmem n i hi))] at h
      exact h
    have e1 : R ∩ Fn n = ⋃ i ∈ Finset.range (n+1), R ∩ E n i := by
      simp only [Fn, inter_iUnion]
    have e2 : S ∩ Fn n = ⋃ i ∈ Finset.range (n+1), S ∩ E n i := by
      simp only [Fn, inter_iUnion]
    have hSn : NullMeasurableSet S P := hF.nullMeasurable hA
    rw [e1, e2, measure_biUnion_finset₀
        (fun i hi i' hi' h => (hae n hi hi' h).mono inter_subset_right inter_subset_right)
        (fun i hi => hRn.inter (hnull n i (hmem n i hi))),
      lintegral_biUnion_finset₀
        (fun i hi i' hi' h => (hae n hi hi' h).mono inter_subset_right inter_subset_right)
        (fun i hi => hSn.inter (hnull n i (hmem n i hi)))]
    exact Finset.sum_congr rfl hcell
  have hgm : AEMeasurable g P :=
    (Measure.measurable_coe hB).comp_aemeasurable (hK'.comp_aemeasurable hF)
  have h1 : Tendsto (fun n => P (R ∩ Fn n)) atTop (𝓝 (P R)) := by
    have ha : Tendsto (fun n => P (R ∩ W n)) atTop (𝓝 (P (⋃ n, R ∩ W n))) :=
      tendsto_measure_iUnion_atTop fun a b h => inter_subset_inter_right _ (hWm h)
    have hb : P (⋃ n, R ∩ W n) = P R := by
      rw [← inter_iUnion]
      exact measure_inter_conull (mem_ae_iff.1 hW)
    rw [hb] at ha
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha tendsto_const_nhds
      (fun n => measure_mono (inter_subset_inter_right _ (hWF n)))
      (fun n => measure_mono inter_subset_left)
  have h2 : Tendsto (fun n => ∫⁻ x in S ∩ Fn n, g x ∂P) atTop (𝓝 (∫⁻ x in S, g x ∂P)) := by
    have ha : Tendsto (fun n => ∫⁻ x in S ∩ W n, g x ∂P) atTop (𝓝 (∫⁻ x in S, g x ∂P)) := by
      have e : ∀ n, ∫⁻ x in S ∩ W n, g x ∂P = ∫⁻ x, (W n).indicator g x ∂P.restrict S := by
        intro n
        have hm : NullMeasurableSet (W n) (P.restrict S) :=
          (hWn n).mono_ac Measure.absolutelyContinuous_restrict
        rw [lintegral_indicator₀ hm, Measure.restrict_restrict₀ hm, Set.inter_comm]
      simp only [e]
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n => (hgm.mono_measure Measure.restrict_le_self).indicator₀
          ((hWn n).mono_ac Measure.absolutelyContinuous_restrict))
        (ae_of_all _ fun x a b h =>
          indicator_le_indicator_of_subset (hWm h) (fun _ => zero_le) x) ?_
      filter_upwards [ae_restrict_of_ae hW] with x hx
      obtain ⟨N, hN⟩ := mem_iUnion.1 hx
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      exact indicator_of_mem (hWm hn hN) g
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha tendsto_const_nhds
      (fun n => lintegral_mono_set (inter_subset_inter_right _ (hWF n)))
      (fun n => lintegral_mono_set inter_subset_left)
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hn n).symm)

end IGBlueprint.Lib.N34_2
