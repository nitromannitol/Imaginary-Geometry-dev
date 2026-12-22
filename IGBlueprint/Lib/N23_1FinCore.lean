import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! The real comparison between the backward gap of a boundary access and
the gap of the force. All topological input is in the hypotheses on the
two gaps; the conclusion is a contradiction. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N23_1Fin

/-- A continuous function with no value `c` on a half-open interval that is
below `c` at one place stays below `c`. -/
theorem lt_of_ne {Y : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected) (hY : ContinuousOn Y S) {c p : ℝ}
    (hp : p ∈ S) (hpc : Y p < c) (hne : ∀ u ∈ S, Y u ≠ c) : ∀ u ∈ S, Y u < c := by
  intro u hu
  by_contra! h
  have h2 := hS.isPreconnected.intermediate_value hp hu hY
  obtain ⟨v,hv,he⟩ := h2 ⟨hpc.le,h⟩
  exact hne v hv he

theorem gt_of_ne {Y : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected) (hY : ContinuousOn Y S) {c p : ℝ}
    (hp : p ∈ S) (hpc : c < Y p) (hne : ∀ u ∈ S, Y u ≠ c) : ∀ u ∈ S, c < Y u := by
  intro u hu
  by_contra! h
  have h2 := hS.isPreconnected.intermediate_value hu hp hY
  obtain ⟨v,hv,he⟩ := h2 ⟨h,hpc.le⟩
  exact hne v hv he

/-- The backward gap `Y` of a boundary access starts at the driver at time
`s`. It ends strictly beyond the force gap `X`. The difference `Y - X` can
only decrease while `X < Y < 2π`, the only other contact of `Y` with the
driver forces the force to be there too. This is impossible. -/
theorem core_false {s r : ℝ} (hsr : s < r) {X Y : ℝ → ℝ}
    (hXc : ContinuousOn X (Icc s r)) (hYc : ContinuousOn Y (Icc s r))
    (hX0 : ∀ u ∈ Icc s r, 0 ≤ X u) (hYs : Y s = 0) (hXY : X r < Y r) (hYr : Y r < 2*π)
    (hY0 : ∀ u ∈ Ioc s r, Y u ≠ 0)
    (hY1 : ∀ u ∈ Icc s r, ∀ v ∈ Icc s r, Y u = 2*π → Y v = 2*π → u = v)
    (hhit : ∀ u ∈ Ioo s r, Y u = 2*π → (∀ v ∈ Ioo s u, 0 < Y v ∧ Y v < 2*π) → 2*π ≤ X u)
    (hmono : ∀ a ∈ Icc s r, ∀ b ∈ Icc s r, a ≤ b →
      (∀ u ∈ Icc a b, X u < Y u ∧ Y u < 2*π) → Y b - X b ≤ Y a - X a) : False := by
  have hpi := Real.pi_pos
  have hs : s ∈ Icc s r := ⟨le_rfl,hsr.le⟩
  have hr : r ∈ Icc s r := ⟨hsr.le,le_rfl⟩
  have hpos : ∀ u ∈ Ioc s r, 0 < Y u := gt_of_ne ordConnected_Ioc (hYc.mono Ioc_subset_Icc_self)
    (p := r) ⟨hsr,le_rfl⟩ ((hX0 r hr).trans_lt hXY) hY0
  let A := Icc s r ∩ {u | Y u - X u ≤ 0}
  have hAc : IsClosed A := (hYc.sub hXc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAk : IsCompact A := isCompact_Icc.of_isClosed_subset hAc inter_subset_left
  have hsA : s ∈ A := ⟨hs,by change Y s-X s ≤ 0; rw [hYs]; linarith [hX0 s hs]⟩
  obtain ⟨m,hmA,hmax⟩ := hAk.exists_isMaxOn ⟨s,hsA⟩ continuousOn_id
  have hmS : m ∈ Icc s r := hmA.1
  have hm0 : Y m - X m ≤ 0 := hmA.2
  have hmr : m < r := lt_of_le_of_ne hmS.2 (fun h => by rw [h] at hm0; linarith)
  have hout : ∀ u ∈ Ioc m r, X u < Y u := by
    intro u hu
    by_contra! h
    have huA : u ∈ A := ⟨⟨hmS.1.trans hu.1.le,hu.2⟩,by change Y u-X u ≤ 0; linarith⟩
    exact (not_lt_of_ge (hmax huA)) hu.1
  have hne : ∀ u ∈ Ioc m r, Y u ≠ 2*π := by
    intro u hu he
    have hus : s < u := hmS.1.trans_lt hu.1
    have hur : u < r := lt_of_le_of_ne hu.2 (fun h => by rw [h] at he; linarith)
    have hlow : ∀ v ∈ Ico s u, Y v < 2*π :=
      lt_of_ne ordConnected_Ico (hYc.mono fun v hv => ⟨hv.1,hv.2.le.trans hu.2⟩)
        (p := s) ⟨le_rfl,hus⟩ (by rw [hYs]; positivity) (fun v hv hv2 => by
          have h := hY1 v ⟨hv.1,hv.2.le.trans hu.2⟩ u ⟨hus.le,hu.2⟩ hv2 he
          exact hv.2.ne h)
    have h := hhit u ⟨hus,hur⟩ he (fun v hv => ⟨hpos v ⟨hv.1,hv.2.le.trans hu.2⟩,hlow v ⟨hv.1.le,hv.2⟩⟩)
    linarith [hout u hu]
  have hlt : ∀ u ∈ Ioc m r, Y u < 2*π :=
    lt_of_ne ordConnected_Ioc (hYc.mono fun v hv => ⟨hmS.1.trans hv.1.le,hv.2⟩)
      (p := r) ⟨hmr,le_rfl⟩ hYr hne
  have hD : ∀ u ∈ Ioc m r, Y r - X r ≤ Y u - X u := by
    intro u hu
    exact hmono u ⟨hmS.1.trans hu.1.le,hu.2⟩ r hr hu.2 (fun v hv =>
      ⟨hout v ⟨hu.1.trans_le hv.1,hv.2⟩,hlt v ⟨hu.1.trans_le hv.1,hv.2⟩⟩)
  have hlim : Tendsto (fun u => Y u - X u) (𝓝[Ioc m r] m) (𝓝 (Y m - X m)) :=
    ((hYc.sub hXc) m hmS).mono_left (nhdsWithin_mono _ fun u hu => ⟨hmS.1.trans hu.1.le,hu.2⟩)
  have : (𝓝[Ioc m r] m).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hmr]
    infer_instance
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hD)
  linarith

end IGBlueprint.Lib.N23_1Fin
