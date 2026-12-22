import IGBlueprint.Lib.N7_3GeomAux

/-! # Node 7.3, Module 3: terminal pass data `TermArc`

Split from `N7_3Geometry`, same namespace and statements. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3Geometry

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H
set_option maxHeartbeats 1600000 in
/-- Any `TermArc` whose `arc` satisfies `PieceSpec` and finishes at `pole` is `TermArc.good`. -/
theorem termArc_good_of_pieceSpec {k : ℝ} (hk : ordinary k) {p : TermArc}
    (hfin : p.arc.finish = pole) (hpc : PieceSpec p.side p.data p.arc) : p.good := by
  have hpc_simp : p.arc.Simple := hpc.simple.resolve_left fun hconst => by
    have : p.arc.finish = pt 0 := by rw [hconst]; simp [Curve.finish, N7_3Base.curve_const_run]
    exact OnePoint.coe_ne_infty 0 (this.symm.trans hfin)
  have hchord : halfChord p.arc := ⟨hpc.start_eq, hfin, hpc.in_cl⟩
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hpc_simp hchord hpc.disj_opp
  have hbank : bank p.retained.chart p.side = p.arc.openTrace :=
    retained_bank hpc_simp hchord hpc.disj_opp
  have hexp_nonpos : ∀ r : ℝ, 0 < r → p.exposed r ≤ 0 := fun r hr => by
    unfold TermArc.exposed
    split_ifs with horig
    · have hsr : p.side.sign * r ∈ p.side.ray := by
        show 0 < p.side.sign * (p.side.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr
      have hm : p.retained.chart (realPt (p.side.sign * r)) ∈ p.arc.openTrace := by
        rw [← hbank]; exact ⟨realPt _, ⟨_, hsr, rfl⟩, rfl⟩
      obtain ⟨t, ht, htr⟩ := hm
      have hnbhd := eventually_run_mem_of_original hfp.2.1 hpc_simp hbank hsr ht htr horig
      have hval := hpc.exposed_nonpos t ht hnbhd
      rwa [htr] at hval
    · exact le_rfl
  have hdesc_ex : ∃ w_rem : Wall, p.describes w_rem ∧ (∀ x : ℝ, 0 ≤ x → w_rem.val x ≤ 0) := by
    obtain ⟨m, b, v, hbm, hbpos, h0, hmid⟩ :=
      exposed_piecewise_const_of_pieces_termArc (p := p) hfp.2.1 hpc_simp
        hbank
        (by
          have h0' : (incident p.arc p.side.opp.sign).first = 0 := hfp.2.2.2.2.1
          have := hfp.2.1.2.2.2.2.1.1.2.1; rwa [h0'] at this)
        (by
          have h1' : (incident p.arc p.side.opp.sign).last = 1 := hfp.2.2.2.2.2.1
          have := hfp.2.1.2.2.2.2.1.1.2.2; rwa [h1'] at this)
        hpc.finite_pieces
    obtain ⟨w_rem, hval, hdiff, hae, hle0, _⟩ := exists_wall_of_piecewise_const hbm hbpos h0 hmid
    exact ⟨w_rem, ⟨hval, hdiff, hae⟩, hle0 hexp_nonpos⟩
  have hrem_desc : p.describes p.remaining := Classical.epsilon_spec (let ⟨w, hw, _⟩ := hdesc_ex; ⟨w, hw⟩)
  have hwall_eq : ∀ u₁ u₂ : Wall, u₁.valid → u₂.valid →
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u₁.val r = u₂.val r) →
      ∀ x : ℝ, 0 ≤ x → u₁.val x = u₂.val x := fun u₁ u₂ _ _ hae x hx => by
    let S_bad : Set ℝ := Set.range u₁.pos ∪ Set.range u₂.pos
    have habove : (S_bad ∩ Ioi x).Finite := ((Set.finite_range _).union (Set.finite_range _)).subset inter_subset_left
    let x₁ : ℝ := if h : (S_bad ∩ Ioi x).Nonempty then sInf (S_bad ∩ Ioi x) else x + 1
    have hx₁_gt : x < x₁ := by dsimp only [x₁]; split_ifs with hne; exact (habove.isClosed.csInf_mem hne habove.bddBelow).2; linarith
    have hex : ∃ r ∈ Ioo x x₁, u₁.val r = u₂.val r := by
      by_contra hnone; push_neg at hnone
      have hpos_m : 0 < volume (Ioo x x₁) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
      have hle : volume (Ioo x x₁) ≤ (volume.restrict (Ioi (0 : ℝ))) {r | u₁.val r ≠ u₂.val r} := by
        rw [Measure.restrict_apply' measurableSet_Ioi]
        exact measure_mono fun r hr => ⟨hnone r hr, lt_of_le_of_lt hx hr.1⟩
      exact hpos_m.ne' (le_antisymm (hle.trans (ae_iff.1 hae).le) (bot_le))
    obtain ⟨r, hr, hreq⟩ := hex
    have hconst : ∀ u : Wall, Set.range u.pos ⊆ S_bad → u.val r = u.val x := fun u huS => by
      unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : u.pos i ≤ r ↔ u.pos i ≤ x :=
        ⟨fun hle => by
          by_contra hgt; push_neg at hgt
          have hm : u.pos i ∈ S_bad ∩ Ioi x := ⟨huS ⟨i, rfl⟩, hgt⟩
          dsimp only [x₁] at hr; split_ifs at hr with hne
          · linarith [csInf_le habove.bddBelow hm, hr.2]
          · exact hne ⟨u.pos i, hm⟩,
         fun hle => hle.trans hr.1.le⟩
      simp [hiff]
    rw [← hconst u₁ subset_union_left, ← hconst u₂ subset_union_right, hreq]
  obtain ⟨w_rem, hw_desc, hw_le0⟩ := hdesc_ex
  have hae_eq : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), p.remaining.val r = w_rem.val r := by
    filter_upwards [hrem_desc.2.2, hw_desc.2.2] with r h1 h2; exact h1.trans h2.symm
  have hrem_eq := hwall_eq p.remaining w_rem hrem_desc.1 hw_desc.1 hae_eq
  exact ⟨trivial, hchord, hpc_simp, hpc.disj_opp, hfp.2.1, hfp.2.2.2.1, hrem_desc, fun x hx => hrem_eq x hx ▸ hw_le0 x hx⟩

end IGBlueprint.Lib.N7_3Geometry
