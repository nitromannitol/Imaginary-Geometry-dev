import IGBlueprint.Lib.N50_2FinGrf
import IGBlueprint.Lib.N4_1AdaptTime
import IGBlueprint.Lib.N11_1FinStpMarHit
import InteractingSLE.Foundations.Loewner.HullRightCont

/-!
# Node 50.2: the restart at the time a point is swallowed

`swE y a`: the first time, before the lifetime, at which the hull of the stage `a` contains `y`. Capped at `N` it is a stopping time
(`isStoppingTime_swE`), so these times form a restart family (`sw_hyp`), and the lifted future at that time is the joint graph of the restarted word
and the active field (`ae_graph_sw`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_6 InteractingSLE IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.StageMarkov
open IGBlueprint (jointGraph)

/-- The times at which `y` is swallowed. -/
def swS (y : ℂ) (a : Stage) : Set ℝ≥0 := {t | (t : ℝ≥0∞) < a.life ∧ y ∈ a.toDrive.hull t}

/-- The first of them. -/
def swE (y : ℂ) (a : Stage) : ℝ≥0∞ := sInf ((↑) '' swS y a)

theorem hull_mono' (a : Drive) {s t : ℝ≥0} (h : s ≤ t) : a.hull s ⊆ a.hull t :=
  (QuantumZipper.fwdHull_mono (W := a.realDriver)).1 (NNReal.coe_le_coe.2 h)

theorem contRd {a : Drive} (h : Continuous a.W) : Continuous a.realDriver := h.comp continuous_real_toNNReal

/-- The first time is attained. -/
theorem swE_mem {y : ℂ} (hy : y ∈ H) {a : Stage} (hW : Continuous a.W) (h : swE y a ≠ ⊤) : ∃ s ∈ swS y a, swE y a = s := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ≥0∞) = swE y a := ⟨_, ENNReal.coe_toNNReal h⟩
  have hne : ((↑) '' swS y a : Set ℝ≥0∞).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    exact h (by unfold swE; rw [hn, sInf_empty])
  obtain ⟨_, ⟨u, hu, rfl⟩⟩ := hne
  have hsu : s ≤ u := by exact_mod_cast hs.le.trans (sInf_le ⟨u, hu, rfl⟩)
  refine ⟨s, ⟨lt_of_le_of_lt (by exact_mod_cast hsu) hu.1, ?_⟩, hs.symm⟩
  by_contra hn
  obtain ⟨δ, hδ, hd⟩ := InteractingSLE.HullRightCont.exists_pos_disjoint_fwdHull (contRd hW) isCompact_singleton (singleton_subset_iff.2 hy)
    (disjoint_singleton_left.2 hn)
  have h1 : swE y a < ((s + δ.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [← hs]; exact_mod_cast lt_add_of_pos_right s (Real.toNNReal_pos.2 hδ)
  obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := sInf_lt_iff.1 h1
  have h2 := hull_mono' a.toDrive (show v ≤ s + δ.toNNReal by exact_mod_cast hlt.le) hv.2
  refine disjoint_singleton_left.1 hd ?_
  have h3 : ((s + δ.toNNReal : ℝ≥0) : ℝ) = s + δ := by rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
  rw [← h3]; exact h2

/-- Membership in the hull at a time before the lifetime is an event of the past. -/
theorem past_mem_hull (w : Word) (y : ℂ) (t : ℝ≥0) :
    PastMeasurable w t {a : Stage | (t : ℝ≥0∞) < a.life ∧ y ∈ QuantumZipper.fwdHull (fun s => StageLaw.reg (fun u => a.W (min u t)) s.toNNReal) t} := by
  have h1 : MeasurableSet {v : ℝ≥0 → ℝ | y ∈ QuantumZipper.fwdHull (fun s => StageLaw.reg (fun u => v (min u t)) s.toNNReal) t} := by
    have hm : Measurable fun v : ℝ≥0 → ℝ => StageLaw.reg fun u => v (min u t) :=
      StageLaw.measurable_reg (X := fun (u : ℝ≥0) (v : ℝ≥0 → ℝ) => v (min u t)) fun s => measurable_pi_apply _
    have := measurableSet_mem_fwdHull_drive (B := fun r (v : ℝ≥0 → ℝ) => StageLaw.reg (fun u => v (min u t)) r)
      (fun v => StageLaw.continuous_reg _) 1 t.coe_nonneg (fun r _ => (measurable_pi_apply r).comp hm) y
    have e : ∀ v : ℝ≥0 → ℝ, QuantumZipper.drive 1 (fun r (v : ℝ≥0 → ℝ) => StageLaw.reg (fun u => v (min u t)) r) v =
        fun s => StageLaw.reg (fun u => v (min u t)) s.toNNReal := fun v => by
      funext s; simp [QuantumZipper.drive]
    simpa only [e] using this
  have h2 := Supp8.Q3Stop.measurableSet_killedDrivingSigma_path (W := fun s (a : Stage) => a.W s)
    (VL := fun i s (a : Stage) => a.toDrive.left w i s) (VR := fun j s (a : Stage) => a.toDrive.right w j s)
    (V := fun a : Stage => a.life) t h1 (fun (v v' : ℝ≥0 → ℝ) he => by
      have : (fun u : ℝ≥0 => v (min u t)) = fun u : ℝ≥0 => v' (min u t) := funext fun u => he (min u t) (min_le_right _ _)
      simp only [mem_ofPred_eq, this])
  exact h2

theorem past_hull_iff {a : Stage} (hW : Continuous a.W) (y : ℂ) (t : ℝ≥0) :
    y ∈ QuantumZipper.fwdHull (fun s => StageLaw.reg (fun u => a.W (min u t)) s.toNNReal) t ↔ y ∈ a.toDrive.hull t := by
  have hc : Continuous fun u => a.W (min u t) := hW.comp (continuous_id.min continuous_const)
  rw [StageLaw.reg_eq hc]
  have := N4_1Adapt.hull_congr (a := ⟨fun u => a.W (min u t), a.V, a.life⟩) (b := a.toDrive) hc hW (t := t) fun u hu => by
    show a.W (min u t) = a.W u; rw [min_eq_left hu]
  rw [← this]; rfl

section
variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

theorem isStoppingTime_swE (hκ : 0 < κ) (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {y : ℂ} (hy : y ∈ H) (N : ℝ≥0) :
    IsStoppingTime (drivingFiltration P hX) fun ω => (((min (swE y (stageOfC w W VL VR ζ ω)) N).toNNReal : ℝ≥0) : WithTop ℝ≥0) := by
  have hWc : ∀ ω, Continuous (stageOfC w W VL VR ζ ω).W := fun ω => (StageLaw.continuous_driveOf ω).1
  obtain ⟨hWa, hLa, hRa⟩ := adapted_stage hκ hC hX
  have key : ∀ t, MeasurableSet[drivingFiltration P hX t] {ω | t ∈ swS y (stageOfC w W VL VR ζ ω)} := fun t => by
    have h1 := measurableSet_of_past hWa hLa hRa (past_mem_hull w y t)
    convert h1 using 1
    ext ω
    exact and_congr_right fun _ => (past_hull_iff (hWc ω) y t).symm
  have hs : IsStoppingTime (drivingFiltration P hX) fun ω => (swE y (stageOfC w W VL VR ζ ω) : WithTop ℝ≥0) := by
    intro t
    have e : {ω | swE y (stageOfC w W VL VR ζ ω) ≤ (t : ℝ≥0∞)} = {ω | t ∈ swS y (stageOfC w W VL VR ζ ω)} ∪
        ⋃ q : ℚ, ⋃ (_ : (q : ℝ).toNNReal ≤ t), {ω | (q : ℝ).toNNReal ∈ swS y (stageOfC w W VL VR ζ ω)} := by
      ext ω
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro hle
        obtain ⟨s, hs, e⟩ := swE_mem hy (hWc ω) (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)
        rw [e] at hle
        have hst : s ≤ t := by exact_mod_cast hle
        rcases hst.eq_or_lt with rfl | hlt
        · exact Or.inl hs
        · obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min (show (s : ℝ≥0∞) < t by exact_mod_cast hlt) hs.1)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (s : ℝ) < r by exact_mod_cast hr1)
          have hq0 : 0 ≤ (q : ℝ) := s.coe_nonneg.trans hq1.le
          have h1 : s ≤ (q : ℝ).toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le
          have h2 : (q : ℝ).toNNReal ≤ r := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq2.le
          have h3 := lt_min_iff.1 hr2
          exact Or.inr ⟨q, h2.trans (by exact_mod_cast h3.1.le), lt_of_le_of_lt (by exact_mod_cast h2) h3.2, hull_mono' _ h1 hs.2⟩
      · rintro (h1 | ⟨q, hq, h1⟩)
        · exact sInf_le ⟨t, h1, rfl⟩
        · exact (show swE y _ ≤ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) from sInf_le ⟨_, h1, rfl⟩).trans (ENNReal.coe_le_coe.2 hq)
    refine (congrArg _ e).mpr ((key t).union (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_))
    exact (drivingFiltration P hX).mono hq _ (key _)
  have h := hs.min_const N
  convert h using 1
  funext ω
  exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
end

/-- **The swallowing times are a restart family.** -/
theorem sw_hyp {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {y : ℂ} (hy : y ∈ H) :
    RestartHyp k w (fun a t => swE y a = t) Word.ordered := by
  refine N4_6RestartFamily.restartHyp_of_family hk hw (fun (N : ℕ) a => (min (swE y a) (N : ℝ≥0)).toNNReal) ?_ ?_
  · intro Ω _ P _ 𝓕 W VL VR B ζ h hC hX N
    exact isStoppingTime_swE hk hC hX hy N
  · intro a B hg hW hp t ht
    obtain ⟨s, hs, e⟩ := swE_mem hy hW (by rw [ht]; exact ENNReal.coe_ne_top)
    have hst : s = t := by rw [ht] at e; exact_mod_cast e.symm
    subst hst
    refine ⟨pos_iff_ne_zero.2 ?_, hs.1, ⌈(s : ℝ)⌉₊, ?_, (N15_1M.ready_reword_of_path hp hs.1).1⟩
    · rintro rfl
      have := hs.2
      unfold Drive.hull at this
      rw [NNReal.coe_zero, QuantumZipper.RS.fwdHull_zero_eq_empty (contRd hW)] at this
      exact this
    · show (min (swE y a) _).toNNReal = s
      rw [ht, min_eq_left (by
        have : s ≤ ((⌈(s : ℝ)⌉₊ : ℕ) : ℝ≥0) := by exact_mod_cast Nat.le_ceil (s : ℝ)
        exact_mod_cast this), ENNReal.toNNReal_coe]

/-- **The lifted future at the swallowing time.** -/
theorem ae_graph_sw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {y : ℂ} (hy : y ∈ H) :
    ∀ᵐ p ∂coupled k w, ∀ t : ℝ≥0, swE y p.1 = t →
      (p.1.reword w t).ordered ∧ jointGraph ((k, p.1.reword w t), p.1.active k p.2 t) = p.1.liftedFuture t :=
  ae_graph_of_hyp hk hw (sw_hyp hk hw hy)

end IGBlueprint.Lib.N50_2Fin
