import IGBlueprint.Lib.N77_5FinFstChdRib

/-!
# Node 77.5, `ChordStep`: the ribbon between the two end pieces

`Mid.ribbon`: the pushed middle piece is the model of a full ribbon between the two end pieces. `mid_support`: the consequence for
the support of a law which satisfies the second clause of 77.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (mem_half)
open IGBlueprint.Lib.SphereRiemann (LocConn)
open IGBlueprint.Lib.N77_3Fin (locConn_trace exists_chordChart)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {Z : Curve} {a b s : ℝ}

theorem ball_sub {O : Set Sph} (hO : IsOpen O) {v : Sph} (hv : v ∈ O) : ∃ ε > 0, sBall v ε ⊆ O := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO v hv
  refine ⟨ε, hε, fun p hp => h ?_⟩
  rw [mem_ball, dist_comm]
  exact (CurveBorel.dist_le_sdist v p).trans_lt hp

namespace Mid

/-- **The ribbon around the pushed middle piece.** -/
theorem ribbon (h : Mid Z a b) (hs : 0 < s) (hs1 : s < 1) :
    ∃ B : Ribbon, B.valid ∧ IGBlueprint.tipFull B (kp Z a b) ∧ B.entry = Z.run a ∧ B.exit = Z.run b ∧
      B.outer ⊆ half \ kp Z a b ∧ (Z.part a b).fd B.model ≤ Real.pi * s := by
  obtain ⟨ms, m0, m1, mo, mf⟩ := h.pushed hs hs1
  set m := (Z.part a b).map (Pus (pt ⁻¹' kp Z a b) s)
  set F : Region := halfᶜ ∪ kp Z a b with hF
  have hcl : IsClosed (halfᶜ : Region) := HydroBdry.isRegion_half'.1.isClosed_compl
  have hFc : IsClosed F := hcl.union (kp_closed Z a b)
  have p0 : pt 0 ∈ (halfᶜ : Region) := fun e => absurd (mem_half.1 e) (by simp)
  have p1 : pole ∈ (halfᶜ : Region) := N17_2Comp.pole_not_mem_half
  have q0 : pt 0 ∈ (Z.part 0 a).trace := h.trace_left ▸ ⟨0, ⟨le_rfl, h.pos.le⟩, h.start⟩
  have q1 : pole ∈ (Z.part b 1).rev.trace := h.trace_right ▸ ⟨1, ⟨h.one.le, le_rfl⟩, h.finish⟩
  have hcon : IsConnected F := by
    rw [hF, kp, ← union_assoc]
    exact (N15_3Acc.isConnected_compl_half.union ⟨_, p0, q0⟩ N74_1Full.isConnected_trace).union
      ⟨_, .inl p1, q1⟩ N74_1Full.isConnected_trace
  have hloc : LocConn F := HydroTrack.locConn_union hcl (kp_closed Z a b) N15_3Acc.locConn_compl_half
    (HydroTrack.locConn_union (N77_3Fin.Sup.trace_shut _) (N77_3Fin.Sup.trace_shut _) (locConn_trace _) (locConn_trace _))
  have hFco : Fᶜ = half \ kp Z a b := by
    ext p; simp only [hF, mem_compl_iff, mem_union, not_or, not_not, Set.mem_sdiff]
  have hmF : m.openTrace ⊆ Fᶜ := fun p hp => hFco ▸ ⟨hi_half hs (mo hp).1, (mo hp).2⟩
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  set x := m.run (1 / 2)
  have hx : x ∈ Fᶜ := hmF ⟨_, hmid, rfl⟩
  set U := connectedComponentIn Fᶜ x with hU
  have hmc := N17_2Window.continuous_run m
  have hmU : m.openTrace ⊆ U :=
    (isPreconnected_Ioo.image _ hmc.continuousOn).subset_connectedComponentIn ⟨_, hmid, rfl⟩ hmF
  have hUF : U ⊆ Fᶜ := connectedComponentIn_subset _ _
  have hUh : U ⊆ half \ kp Z a b := hFco ▸ hUF
  have hcU : ∀ u ∈ Icc (0 : ℝ) 1, m.run u ∈ closure U := fun u hu => by
    rw [← closure_Ioo (zero_ne_one' ℝ)] at hu
    exact closure_mono hmU (image_closure_subset_closure_image hmc ⟨u, hu, rfl⟩)
  have a1 : Z.run a ∈ closure U \ U := ⟨m0 ▸ hcU 0 ⟨le_rfl, zero_le_one⟩, fun k => (hUh k).2 h.mem_a⟩
  have a2 : Z.run b ∈ closure U \ U := ⟨m1 ▸ hcU 1 ⟨zero_le_one, le_rfl⟩, fun k => (hUh k).2 h.mem_b⟩
  have hne : Z.run a ≠ Z.run b := fun e => h.lt.ne
    (h.simple ⟨h.pos.le, (h.lt.trans h.one).le⟩ ⟨(h.pos.trans h.lt).le, h.one.le⟩ e)
  obtain ⟨f, hf⟩ := exists_chordChart hFc.isCompact hcon ⟨pt 0, .inl p0, pole, .inl p1, OnePoint.coe_ne_infty _⟩
    hloc ⟨x, hx, rfl⟩ a1 a2 hne
  have hUo : IsOpen U := hf.1.1.2.1.1
  -- a point of the closure of the component, off the end pieces and off the real line
  have hback : ∀ p ∈ closure U, p ∈ Fᶜ → p ∈ U := by
    intro p hp hpF
    have h1 : IsPreconnected (insert p U) := (isPreconnected_connectedComponentIn (F := Fᶜ) (x := x)).subset_closure
      (subset_insert _ _) (insert_subset hp subset_closure)
    exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (insert_subset hpF hUF) (mem_insert _ _)
  set W := U ∩ Hi Z a b s with hW
  have hWk : closure W \ U ⊆ kp Z a b := by
    rintro p ⟨h1, h2⟩
    by_contra h3
    exact h2 (hback p (closure_mono inter_subset_left h1) (hFco ▸ ⟨h.hi_closure hs inter_subset_right h1 h3, h3⟩))
  have full : ∀ v, v = Z.run a ∨ v = Z.run b → ∃ ε > 0, (sBall v ε \ kp Z a b) ∩ half ⊆ W := by
    intro v hv
    obtain ⟨O, hO, hvO, hc⟩ := h.tip hv
    have hv1 : v ∈ closure U ∧ v ∈ half ∧ v ∈ kp Z a b := by
      rcases hv with rfl | rfl
      · exact ⟨a1.1, h.ha, h.mem_a⟩
      · exact ⟨a2.1, h.hb, h.mem_b⟩
    obtain ⟨ε, hε, h1⟩ := ball_sub (hO.inter hi_open) ⟨hvO, hi_tip (s := s) hv1.2.1 hv1.2.2⟩
    refine ⟨ε, hε, fun p hp => ⟨?_, (h1 hp.1.1).2⟩⟩
    obtain ⟨y, hyO, hyU⟩ := _root_.mem_closure_iff.1 hv1.1 O hO hvO
    obtain ⟨D, d1, d2, d3, d4⟩ := hc y ⟨hyO, (hUh hyU).2⟩ p ⟨(h1 hp.1.1).1, hp.1.2⟩
    rw [hU, connectedComponentIn_eq hyU]
    exact d1.subset_connectedComponentIn d3 (hFco ▸ d2) d4
  obtain ⟨ε₁, hε₁, f1⟩ := full _ (.inl rfl)
  obtain ⟨ε₂, hε₂, f2⟩ := full _ (.inr rfl)
  refine ⟨⟨W, U, f, Z.run a, Z.run b, closure W \ U, m⟩, ⟨hf, inter_subset_left, ?_, ?_, ms, m0, m1,
    fun p hp => ⟨hmU hp, (mo hp).1⟩⟩, ⟨hUo.inter hi_open, hWk, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩, rfl, rfl, hUh, mf⟩
  · rintro p ⟨h1, h2⟩
    exact not_not.1 fun h3 => h2 ⟨h1, h3⟩
  · intro p hp
    rw [hUo.frontier_eq]
    exact ⟨closure_mono inter_subset_left hp.1, hp.2⟩
  · intro v hv p hp
    have mono : ∀ {r r' : ℝ}, r ≤ r' → p ∈ sBall v r → p ∈ sBall v r' := fun hr h => lt_of_lt_of_le h hr
    rcases hv with hv | hv
    · have hv : v = Z.run a := hv
      subst hv
      exact f1 ⟨⟨mono (min_le_left _ _) hp.1.1, hp.1.2⟩, hp.2⟩
    · have hv : v = Z.run b := hv
      subst hv
      exact f2 ⟨⟨mono (min_le_right _ _) hp.1.1, hp.1.2⟩, hp.2⟩

end Mid

/-- **Support along the middle piece**, which may touch the real line. -/
theorem mid_support (h : Mid Z a b) {M : Measure Curve}
    (hM : ∀ B : Ribbon, B.valid → IGBlueprint.tipFull B (kp Z a b) → B.entry = Z.run a → B.exit = Z.run b →
      B.outer ⊆ half \ kp Z a b → supportAt M B.model) : supportAt M (Z.part a b) := by
  intro ε hε
  have hpi := Real.pi_pos
  set s := min (1 / 2) (ε / (4 * Real.pi)) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsε : Real.pi * s ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hpi.le).trans (le_of_eq ?_)
    field_simp
  obtain ⟨B, h1, h2, h3, h4, h5, h6⟩ := h.ribbon hs0 hs1
  obtain ⟨S, hS, hSB, hpos⟩ := hM B h1 h2 h3 h4 h5 (ε / 2) (half_pos hε)
  refine ⟨S, hS, fun A hA => ?_, hpos⟩
  have h7 : B.model.fd A < ε / 2 := hSB hA
  have h8 := Lib.fd_triangle (Z.part a b) B.model A
  show (Z.part a b).fd A < ε
  linarith

end IGBlueprint.Lib.N77_5FinFst
