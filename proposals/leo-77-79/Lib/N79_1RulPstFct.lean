import IGBlueprint.Lib.N79_1RulPstStp
import IGBlueprint.Lib.N79_1RulPstWlk
import IGBlueprint.Lib.N14_4ChartLaw

/-!
# `PastRun`: what one field knows

`back D C`: the rest of the curve `C` after the entrance of `D`, read back to the half-plane by the inverse of the chart. It is a Borel function of `C`.
`Known`: the facts on the stops of one field which the assembly uses. `known_of_tr`, `known_of_none`: they hold if the line enters `D`, and if not.
`exitSet`: the closed set of the half-plane which the path meets first at the end of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll
open IGBlueprint.Lib.N29_8Fin (hcurve)
open IGBlueprint.Lib.N60_4Fin (part_all part_start part_finish part_tr run_cont)
open IGBlueprint.Lib.N79_1RulWst (runTo firstAt)
open N14_4 (mapOnTrace)

/-- The rest of `C` in `D`, read in the half-plane. -/
def back (D : Chamber) (C : Curve) : Curve := mapOnTrace (D.chart '' closure half) (InverseOn D.chart (closure half)) (onward D C)

theorem measurable_onward (D : Chamber) : Measurable (onward D) :=
  N17_2Step.measurable_part (N37_3.measurable_firstTime isClosed_singleton) measurable_const

theorem measurable_back {D : Chamber} (hD : D.marked) : Measurable (back D) := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  exact (N14_4.measurable_mapOnTrace (hK.image_of_continuousOn (chart_cont hD))
    (N14_1.continuousOn_inverseOn hK (chart_cont hD) (chart_inj hD))).comp (measurable_onward D)

theorem runTo_half {X : HalfPath} (hX : X.valid) (s : ℝ≥0) : (runTo X s).trace ⊆ closure half := by
  rw [runTo_coe, N5_2.trace_ofFun (runTo_cont hX s).continuousOn]
  rintro _ ⟨u, -, rfl⟩; exact pt_half hX _

theorem back_eq {D : Chamber} (hD : D.marked) {X : HalfPath} (hX : X.valid) {s : ℝ≥0} {C : Curve} (h : onward D C = (runTo X s).map D.chart) :
    back D C = runTo X s := by
  have h1 := (N14_4.mapOnTrace_inverse (chart_strip hD)).1 (runTo X s) (runTo_half hX s)
  unfold back
  rw [h, ← N14_4.mapOnTrace_apply (runTo_half hX s)]
  exact h1

theorem isClosed_level (I : AnnularCut) (n : ℕ) : IsClosed (insert pole (level I n)) := by
  refine (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).2 ?_
  have : ((↑) : ℂ → Sph) ⁻¹' (insert pole (level I n)) = {z : ℂ | z.re = I.modulus - 1 / ((n : ℝ) + 1)} := by
    ext z
    constructor
    · rintro (h | ⟨w, hw, e⟩)
      · exact absurd h (OnePoint.coe_ne_infty _)
      · rw [← OnePoint.coe_injective e]; exact hw
    · exact fun h => Or.inr ⟨z, h, rfl⟩
  show IsClosed (((↑) : ℂ → Sph) ⁻¹' (insert pole (level I n)))
  rw [this]
  exact isClosed_eq Complex.continuous_re continuous_const

theorem measurableSet_level (I : AnnularCut) (n : ℕ) : MeasurableSet (level I n) := by
  have : level I n = insert pole (level I n) \ {pole} := by
    ext x
    refine ⟨fun h => ⟨Or.inr h, ?_⟩, fun h => h.1.resolve_left h.2⟩
    rintro rfl
    obtain ⟨z, -, e⟩ := h
    exact OnePoint.coe_ne_infty _ e
  rw [this]
  exact (isClosed_level I n).measurableSet.diff (measurableSet_singleton _)

theorem measurableSet_meets (z : Sph) : MeasurableSet {C : Curve | z ∈ C.trace} := by
  have : {C : Curve | z ∈ C.trace} = (fun C : Curve => (C.through {z}).finish) ⁻¹' {z} := by
    ext C
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show (C.through {z}).finish = z
      rw [through_finish]; exact (N17_2Step.firstTime_spec h).2
    · have h1 : (C.through {z}).finish = z := h
      rw [through_finish] at h1
      exact ⟨_, first_mem C _, h1⟩
  rw [this]
  exact (N1_1.measurable_finish.comp (N37_3.measurable_through isClosed_singleton)) (measurableSet_singleton z)

theorem measurableSet_live (I : AnnularCut) (D : Chamber) (n i : ℕ) : MeasurableSet (Live I D n i) := by
  have hf : Measurable fun C : Curve => C.finish := N1_1.measurable_finish
  refine (measurableSet_meets D.enter).inter (((hf (measurableSet_singleton D.enter)).compl).inter
    (((measurable_onward D (measurableSet_meets D.leave)).compl).inter ((hf (isClosed_ball i).measurableSet).inter
      (((hf (measurableSet_level I n)).compl).inter ?_))))
  have : {C : Curve | ∀ j < i, C.finish ∈ ball j → C.through (ball j) ≠ C} =
      ⋂ j : ℕ, ⋂ _ : j < i, (((fun C : Curve => C.finish) ⁻¹' ball j)ᶜ ∪ {C : Curve | C.through (ball j) = C}ᶜ) := by
    ext C; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
  show MeasurableSet {C : Curve | ∀ j < i, C.finish ∈ ball j → C.through (ball j) ≠ C}
  rw [this]
  exact .iInter fun j => .iInter fun _ => (hf (isClosed_ball j).measurableSet).compl.union
    (measurableSet_eq_fun (N37_3.measurable_through (isClosed_ball j)) measurable_id).compl

/-- The points of the closed half-plane which are read at the level. -/
def exitSet (I : AnnularCut) (D : Chamber) (n : ℕ) : Set ℂ := {z | 0 ≤ z.im ∧ D.chart (pt z) ∈ insert pole (level I n)}

theorem isClosed_exitSet (I : AnnularCut) {D : Chamber} (hD : D.marked) (n : ℕ) : IsClosed (exitSet I D n) := by
  have h1 : ContinuousOn (fun z : ℂ => D.chart (pt z)) {z : ℂ | 0 ≤ z.im} :=
    (chart_cont hD).comp OnePoint.continuous_coe.continuousOn fun z hz => N59_2Fin.pt_mem_closure hz
  exact h1.preimage_isClosed_of_isClosed (isClosed_le continuous_const Complex.continuous_im) (isClosed_level I n)

/-- The facts on the stops of one field: `S i` is the stop at the ball `i`, `clk` the clock on curves. -/
structure Facts (I : AnnularCut) (D : Chamber) (n : ℕ) (L : Curve) (X : HalfPath) (c : ℝ≥0∞) (clk : Curve → ℝ≥0) : Prop where
  time : ∀ i, L.through (ball i) ∈ Live I D n i → (clk (L.through (ball i)) : ℝ≥0∞) < c ∧
    onward D (L.through (ball i)) = (runTo X (clk (L.through (ball i)))).map D.chart ∧ back D (L.through (ball i)) = runTo X (clk (L.through (ball i)))
  inj : ∀ i j, L.through (ball i) ∈ Live I D n i → L.through (ball j) ∈ Live I D n j → clk (L.through (ball i)) = clk (L.through (ball j)) → i = j
  dense : ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ c → ∃ i, L.through (ball i) ∈ Live I D n i ∧ s < clk (L.through (ball i)) ∧ clk (L.through (ball i)) < t
  nest : ∀ i j, L.through (ball j) ∈ Live I D n j → L.through (ball i) ∈ Live I D n i → clk (L.through (ball i)) < clk (L.through (ball j)) →
    (L.through (ball j)).through (ball i) = L.through (ball i)
  exit : c = 0 ∨ c = firstAt (exitSet I D n) X

/-- **The line enters the disk.** -/
theorem facts_of_tr {I : AnnularCut} {D : Chamber} {n : ℕ} {L : Curve} {X : HalfPath} {c : ℝ≥0∞} {r₀ : ℝ} {ρ : ℝ≥0 → ℝ} (T : Tr I D n L X c r₀ ρ)
    {κ : Curve → ℝ≥0} (hκ : ∀ s : ℝ≥0, κ (runTo X s) = s) : Facts I D n L X c fun C => κ (back D C) := by
  have key : ∀ i, L.through (ball i) ∈ Live I D n i → ((κ (back D (L.through (ball i))) : ℝ≥0) : ℝ≥0∞) < c ∧
      ρ (κ (back D (L.through (ball i)))) = L.firstTime (ball i) ∧
      onward D (L.through (ball i)) = (runTo X (κ (back D (L.through (ball i))))).map D.chart ∧
      back D (L.through (ball i)) = runTo X (κ (back D (L.through (ball i)))) := fun i hi => by
    obtain ⟨s, -, h1, h2, -, h3⟩ := T.live_time hi
    have h4 := back_eq T.chart T.valid h3
    have h5 : κ (back D (L.through (ball i))) = s := by rw [h4, hκ]
    rw [h5]; exact ⟨h1, h2, h3, h4⟩
  have mono : ∀ s t : ℝ≥0, (s : ℝ≥0∞) < c → (t : ℝ≥0∞) < c → ρ s = ρ t → s = t := fun s t hs ht e => by
    rcases lt_trichotomy s t with h | h | h
    · exact absurd e (T.walk.mono s t h ht.le).ne
    · exact h
    · exact absurd e.symm (T.walk.mono t s h hs.le).ne
  refine ⟨fun i hi => ⟨(key i hi).1, (key i hi).2.2⟩, fun i j hi hj e => ?_, fun s t hst ht => ?_, fun i j hj hi h => ?_, Or.inr ?_⟩
  · refine Tr.stop_inj hi hj ?_
    rw [← (key i hi).2.1, ← (key j hj).2.1]; exact congrArg ρ e
  · obtain ⟨i, hi, s', h1, h2, h3⟩ := T.exists_stop hst ht
    have h4 : κ (back D (L.through (ball i))) = s' :=
      mono _ _ (key i hi).1 ((ENNReal.coe_lt_coe.2 h2).trans_le ht) ((key i hi).2.1.trans h3.symm)
    refine ⟨i, hi, ?_⟩
    show s < κ (back D (L.through (ball i))) ∧ κ (back D (L.through (ball i))) < t
    rw [h4]; exact ⟨h1, h2⟩
  · refine Tr.stop_nest hi ?_
    rw [← (key i hi).2.1, ← (key j hj).2.1]
    exact (T.walk.mono _ _ h (key j hj).1.le).le
  · -- the end of the path
    have hrun : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ c → D.chart (pt (X.η s)) = L.run (ρ s) := fun s hs => by
      have h1 := congrArg Curve.finish (T.walk.part s hs)
      rw [part_finish] at h1
      rw [h1]
      have h2 := (N7_4Fin.map_facts' ((chart_cont T.chart).mono (runTo_half T.valid s))).2.1
      refine Eq.trans ?_ h2.symm
      have h3 : (runTo X s).run 1 = pt (X.η s) := by
        rw [runTo_coe]
        obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (runTo_cont T.valid s).continuousOn
        have h4 := hφ.run 1 ⟨zero_le_one, le_rfl⟩
        rw [hφ.one] at h4
        rw [h4, mul_one, Real.toNNReal_coe]
      rw [h3]
    have hnot : ∀ s : ℝ≥0, (s : ℝ≥0∞) < c → X.η s ∉ exitSet I D n := fun s hs h => by
      have h1 := T.rho_mem hs
      have h2 : ρ s ∈ Ico (0 : ℝ) 1 := ⟨T.walk.nonneg.trans h1.1, h1.2.trans_le T.walk.le⟩
      have h3 := h.2
      rw [hrun s hs.le] at h3
      exact h3.elim (T.finite _ (Ico_subset_Icc_self h2)) (T.below _ h2)
    unfold firstAt
    refine le_antisymm (le_sInf ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact not_lt.1 fun h => hnot s h hs
    · induction c with
      | top => exact le_top
      | coe b =>
        refine sInf_le ⟨b, ⟨T.valid.2.2.1 b, Or.inr ?_⟩, rfl⟩
        rw [hrun b le_rfl, T.walk.last b rfl, T.whole ENNReal.coe_ne_top]
        exact T.atLevel

/-- **The line does not enter the disk.** -/
theorem facts_of_none {I : AnnularCut} {D : Chamber} {n : ℕ} {L : Curve} {X : HalfPath} {clk : Curve → ℝ≥0}
    (h : ∀ i, L.through (ball i) ∉ Live I D n i) : Facts I D n L X 0 clk :=
  ⟨fun i hi => absurd hi (h i), fun i _ hi => absurd hi (h i), fun _ _ hst ht => absurd ht (not_le.2 (ENNReal.coe_pos.2 (pos_of_gt hst))),
    fun i _ _ hi => absurd hi (h i), Or.inl rfl⟩

/-- A line which stops at the entrance, or does not come there, has no stop which counts. -/
theorem none_of_simple {I : AnnularCut} {D : Chamber} {n : ℕ} {L : Curve} (hL : L.Simple) (h : D.enter ∈ L.trace → L.finish = D.enter) (i : ℕ) :
    L.through (ball i) ∉ Live I D n i := fun hi => by
  obtain ⟨h1, h2, -⟩ := hi
  have hf := first_mem L (ball i)
  rw [through_trace] at h1
  rw [through_finish] at h2
  obtain ⟨u, hu, e⟩ := h1
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hf.2⟩
  have h3 : L.run 1 = D.enter := h ⟨u, hu1, e⟩
  have h4 : u = 1 := hL hu1 ⟨zero_le_one, le_rfl⟩ (e.trans h3.symm)
  have h5 : L.firstTime (ball i) = 1 := le_antisymm hf.2 (h4 ▸ hu.2)
  exact h2 (by rw [h5]; exact h3)

theorem none_of_const {I : AnnularCut} {D : Chamber} {n : ℕ} (z : Sph) (i : ℕ) : (Curve.const z).through (ball i) ∉ Live I D n i := fun hi => by
  obtain ⟨h1, h2, -⟩ := hi
  have hf := first_mem (Curve.const z) (ball i)
  rw [through_trace] at h1
  rw [through_finish, N79_1Gwg.run_const z hf] at h2
  obtain ⟨u, hu, e⟩ := h1
  rw [N79_1Gwg.run_const z ⟨hu.1, hu.2.trans hf.2⟩] at e
  exact h2 e

end IGBlueprint.Lib.N79_1RulPst
