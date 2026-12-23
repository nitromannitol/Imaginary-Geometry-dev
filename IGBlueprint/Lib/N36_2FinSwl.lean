import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N36_2FinTarAbs
import IGBlueprint.Lib.ExtRohdeSchrammSwallow
import IGBlueprint.Lib.N16_1FinFold
import IGBlueprint.Lib.N33_1FinHoDet
import IGBlueprint.Lib.N36_2FinMks
import IGBlueprint.Lib.N17_2Close

/-!
# Node 36.2, step `PoleStep`: the chord separates each point from infinity

`ae_swallow`: for `K > 4` almost every chord is the path of a complete stage whose hull contains the given point at some time.
`split_off`: then the point is not in the component of infinity at a time before the end. `graph_split`: the same for the graph.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice nice_of_goodSt)
open QuantumZipper (fwdHull)

local notation "I" => unitInterval

/-- **Almost every chord swallows a given point**, for `K > 4`. -/
theorem ae_swallow {K : ℝ} (hK : 4 < K) {y : ℂ} (hy : y ∈ H) :
    ∀ᵐ c ∂chordal K .bare, ∃ a : Stage, Nice a ∧ a.path = c ∧ ∃ n : ℕ, y ∈ fwdHull a.realDriver n := by
  have hK0 : 0 < K := by linarith
  have hw : Word.bare.ordered := bare_legal.1
  have := N2_3.standardBorelSpace_stageCode
  obtain ⟨e, X, hR, hXa, hlaw⟩ : IsStageLaw K .bare (stageLaw K .bare) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK0 hw)
  have hch := N6_3.chordal_eq_raw hK0 hw hR
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  have hp : IsProbabilityMeasure e.law := hE.1
  have hp' : IsProbabilityMeasure (e.law.map X) := (Measure.isProbabilityMeasure_map_iff hXa).2 hp
  have hm := PathMeasurable.measurable_path'
  have hlife : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ :=
    InteractingSLE.Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hw (fun j => j.elim0) (fun j => j.elim0) hE.2
  set M : Set Stage := StrongMarkov.goodM ∩ ⋃ n : ℕ, {a : Stage | y ∈ fwdHull (QuantumZipper.drive 1 StrongMarkov.wP a) n} with hM
  have hMm : MeasurableSet M := StrongMarkov.measurableSet_goodM.inter (MeasurableSet.iUnion fun n =>
    InteractingSLE.measurableSet_mem_fwdHull_drive StrongMarkov.continuous_wP 1 n.cast_nonneg (fun r _ => StrongMarkov.measurable_wP r) y)
  have hd : ∀ a ∈ StrongMarkov.goodM, QuantumZipper.drive 1 StrongMarkov.wP a = a.realDriver := by
    rintro a ⟨h1, -⟩
    funext s
    simp [QuantumZipper.drive, StrongMarkov.wP, ite_eq_left h1, Drive.realDriver]
  have h1 : ∀ᵐ a ∂e.law.map X, a ∈ M := by
    refine (ae_map_iff hXa hMm).2 ?_
    filter_upwards [hae, hE.2.2.2.2.2, hlife, ExtRohdeSchramm.ae_exists_mem_fwdHull hE.2.1.1 hK hy] with ω h1 h2 h3 ⟨n, h4⟩
    have h5 : X ω ∈ StrongMarkov.goodM := StrongMarkov.mem_goodM ⟨h1.2, h3, ⟨h1.1.1, h1.1.2.1⟩, h2.1⟩
    refine ⟨h5, mem_iUnion.2 ⟨n, ?_⟩⟩
    show y ∈ fwdHull (QuantumZipper.drive 1 StrongMarkov.wP (X ω)) n
    rw [hd _ h5]
    have h6 : (X ω).realDriver = QuantumZipper.drive K B ω := by
      funext s
      have h7 := h2.2.2.2.2.2.2.2.2.2.2.2.2.1 s.toNNReal (by
        show _ < (X ω).life
        rw [h3]; exact ENNReal.coe_lt_top)
      have e1 : (Finset.univ : Finset (Fin Word.bare.left.length)) = ∅ := rfl
      have e2 : (Finset.univ : Finset (Fin Word.bare.right.length)) = ∅ := rfl
      rw [e1, e2] at h7
      simpa [Drive.realDriver, QuantumZipper.drive] using h7
    rw [h6]; exact h4
  have h2 : chordal K .bare = (e.law.map X).map fun a => Curve.ofRaw (PathMeasurable.raw a) := by
    rw [hch, Measure.map_map hm hXm]; rfl
  have hdc : ∀ᵐ a ∂e.law.map X, N2_3.decode (N2_3.code a) = a := by
    rw [hlaw]; exact StrongMarkov.ae_decode_stage hK0 hw
  rw [h2, ← AeFactor.map_code N2_3.measurable_code N2_3.measurable_decode hdc hm]
  refine AeFactor.ae_map_of_ae (hm.comp N2_3.measurable_decode) ?_
  refine AeFactor.ae_map_code N2_3.measurable_code N2_3.measurable_decode hdc
    (p := fun a : Stage => ∃ b : Stage, Nice b ∧ b.path = Curve.ofRaw (PathMeasurable.raw a) ∧ ∃ n : ℕ, y ∈ fwdHull b.realDriver n) ?_
  filter_upwards [h1] with a ha
  have h3 := nice_of_goodSt (StrongMarkov.goodM_sub ha.1)
  obtain ⟨n, hn⟩ := mem_iUnion.1 ha.2
  exact ⟨a, h3, h3.path_eq, n, by rw [← hd a ha.1]; exact hn⟩

/-- **A swallowed point is not in the component of infinity**, at a time before the end. -/
theorem split_off {a : Stage} (ha : Nice a) {y : ℂ} {n : ℕ} (hn : y ∈ fwdHull a.realDriver n) :
    ∃ ρ ∈ Ico (0:ℝ) 1, pt y ∉ Sv (Past a.path ρ) pole := by
  obtain ⟨φ, h⟩ := N33_1FinHo.clocked ha
  set u : ℝ := usr n with hu
  have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
  obtain ⟨hu0, hu1⟩ : u ∈ I ∧ u < 1 := usr_mem hn0
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  set A : Set ℂ := a.η '' Icc 0 (n : ℝ≥0) with hA
  have hP : Past a.path (φ u) = pt '' A := by
    have h1 := h.image h0 hu0 hu0.1
    have h2 := h.image' h0 hu0
    rw [N33_1FinHo.clock_zero h] at h1 h2
    show a.path.run '' Icc 0 (φ u) = _
    rw [h1.antisymm h2, N33_1FinHo.from_image le_rfl hu0.1 hu1, zero_div, show u/(1-u) = n from usr_inv hn0]
    congr 1
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t.toNNReal, ⟨bot_le, ?_⟩, rfl⟩
      rw [Real.toNNReal_le_iff_le_coe]; exact_mod_cast ht.2
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ⟨t.2, by exact_mod_cast ht.2⟩, ?_⟩
      show a.η (t:ℝ).toNNReal = _
      rw [Real.toNNReal_coe]
  have hne : ∀ w : ℂ, w ∈ A → pt w ≠ pole := fun w _ => OnePoint.coe_ne_infty _
  have hoff : pole ∉ Past a.path (φ u) := by
    rw [hP]; rintro ⟨w, h1, h2⟩; exact hne w h1 h2
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  refine ⟨φ u, ⟨(h.maps hu0).1, lt_of_le_of_ne (h.maps hu0).2 fun e => hoff ?_⟩, fun hy => ?_⟩
  · refine ⟨1, ⟨zero_le_one, e.ge⟩, ?_⟩
    rw [← N33_1FinHo.clock_one h, h.run 1 h1I]; exact N33_1FinHo.from_one ha
  -- the unbounded component
  obtain ⟨⟨z, hz, hz1⟩, hz2⟩ := ha.trace.2.2 (n : ℝ≥0) ENNReal.coe_lt_top
  set F : Set ℂ := fwdHull (fun s : ℝ => a.W s.toNNReal) ((n:ℝ≥0):ℝ) with hF
  have hyF : y ∈ F := by rw [hF, NNReal.coe_natCast]; exact hn
  have c := exists_cell (isClosed_past a.path (φ u)) N1_1.pole_mem_closure_half hoff
  obtain ⟨N, n1, n2, n3⟩ := c.near
  obtain ⟨w, hw, hwN⟩ : ∃ w ∈ H \ F, pt w ∈ N := by
    by_contra hcon
    push Not at hcon
    refine hz2 ?_
    have h1 := (OnePoint.isOpen_iff_of_mem' n2).1 n1
    exact h1.1.isBounded.subset fun w hw => hcon w hw
  have hwW : pt w ∈ Sv (Past a.path (φ u)) pole := n3 ⟨hwN, w, hw.1, rfl⟩
  have h2 : IsPreconnected (pt ⁻¹' Sv (Past a.path (φ u)) pole) := c.conn.preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap fun x hx => by obtain ⟨w, -, e⟩ := (c.sub hx).1; exact ⟨w, e⟩
  have h3 : pt ⁻¹' Sv (Past a.path (φ u)) pole ⊆ H \ A := fun x hx => by
    obtain ⟨h4, h5⟩ := c.sub hx
    exact ⟨half_mem.1 h4, fun h6 => h5 (by rw [hP]; exact ⟨x, h6, rfl⟩)⟩
  have h4 : y ∈ connectedComponentIn (H \ A) w := h2.subset_connectedComponentIn hwW h3 hy
  have h5 : w ∈ connectedComponentIn (H \ A) z := by rw [show connectedComponentIn (H \ A) z = H \ F from hz1]; exact hw
  rw [← connectedComponentIn_eq h5, show connectedComponentIn (H \ A) z = H \ F from hz1] at h4
  exact h4.2 hyF

/-- **The graph separates a given point from infinity before the end.** -/
theorem graph_split (h : Open35_3) {K : ℝ} (hK : 4 < K) {y : ℂ} (hy : y ∈ H) :
    ∀ᵐ g ∂J K, ∃ ρ ∈ Ico (0:ℝ) 1, pt y ∉ Sv (Past (graphPath K .bare g) ρ) pole := by
  have hK0 : 0 < K := by linarith
  have hG : FieldGraph K .bare (graphPath K .bare) := (h K .bare hK (bare_branching hK) half (pt 0) pole id N17_2Close.stripChart_id).1
  have h1 : ∀ᵐ c ∂chordal K .bare, ∃ ρ ∈ Ico (0:ℝ) 1, pt y ∉ Sv (Past c ρ) pole := by
    filter_upwards [ae_swallow hK hy] with c ⟨a, ha, e, n, hn⟩
    rw [← e]; exact split_off ha hn
  set M := toMeasurable (chordal K .bare) {c | ¬ ∃ ρ ∈ Ico (0:ℝ) 1, pt y ∉ Sv (Past c ρ) pole} with hM
  have h2 : ∀ᵐ c ∂chordal K .bare, c ∈ Mᶜ := by
    rw [ae_iff]
    simp only [mem_compl_iff, not_not]
    exact (measure_toMeasurable _).trans (ae_iff.1 h1)
  have hMm : MeasurableSet Mᶜ := (measurableSet_toMeasurable _ _).compl
  rw [← N15_6.paired_fst hK0 bare_legal.1] at h2
  have h3 : ∀ᵐ g ∂J K, graphPath K .bare g ∈ Mᶜ := by
    show ∀ᵐ g ∂Word.bare.field K, _
    rw [← N37_3.paired_snd hK0 bare_legal.1]
    refine (ae_map_iff measurable_snd.aemeasurable (hG.1 hMm)).2 ?_
    filter_upwards [hG.2, ae_of_ae_map measurable_fst.aemeasurable h2] with p h2 h3
    rw [h2]; exact h3
  filter_upwards [h3] with g hg
  by_contra hn
  exact hg (subset_toMeasurable _ _ hn)

end IGBlueprint.Lib.N36_2Fin
