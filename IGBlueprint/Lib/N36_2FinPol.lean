import IGBlueprint.Lib.N36_2FinSwl
import IGBlueprint.Lib.N36_2FinTarMain

/-!
# Node 36.2, step `PoleStep`: the end point is visited once

The projection to infinity is the graph of the chord. If the curve is at infinity before its end, take a mark which is visited afterwards. The
chord separates the mark from infinity, so at an earlier time the mark is not in the component of infinity. The curve visits this component
before and after the mark, against the block property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- Visits of an open set which contains the point at time `s`, near `s`. -/
theorem visit_in {a : Curve} (hd : I ⊆ closure {t | t ∈ I ∧ a.run t ∈ half}) {s : ℝ} {N : Set Sph} (hN : IsOpen N)
    (h : a.run s ∈ N) {O : Set ℝ} (hO : IsOpen O) (hs' : s ∈ closure (O ∩ I)) : ∃ r ∈ O, r ∈ I ∧ a.run r ∈ N ∩ half := by
  have h1 : IsOpen (a.run ⁻¹' N) := hN.preimage (N17_2Window.continuous_run a)
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 hs' _ h1 h
  obtain ⟨x, ⟨hx1, hx2⟩, hx3, hx4⟩ := mem_closure_iff.1 (hd hr'.2) _ (h1.inter hO) ⟨hr, hr'.1⟩
  exact ⟨x, hx2, hx3, hx1, hx4⟩

theorem poleStep : PoleStep := by
  intro h K hK S hSH hSc hS
  have hv : pole ∈ closure half := N1_1.pole_mem_closure_half
  have hv0 : pole ≠ pt 0 := OnePoint.infty_ne_coe _
  obtain ⟨-, -, -, a4⟩ := h K .bare hK (bare_branching hK) half (pt 0) pole id N17_2Close.stripChart_id
  have hy0 : ∀ y ∈ S, pt y ≠ pt 0 := fun y hy e => by
    have h1 : (0 : ℝ) < y.im := hSH hy
    rw [OnePoint.coe_injective e] at h1; simp at h1
  have hyc : ∀ y ∈ S, pt y ∈ closure half := fun y hy => subset_closure ⟨y, hSH hy, rfl⟩
  have hag : ∀ᵐ g ∂J K, ∀ y ∈ S, (targetBranch K .bare pole g).toSplit half pole (pt y) =
      (targetBranch K .bare (pt y) g).toSplit half pole (pt y) := by
    refine (ae_ball_iff hSc).2 fun y hy => ?_
    filter_upwards [a4 pole hv (pt y) (hyc y hy) (OnePoint.coe_ne_infty _)] with g hg
    have h1 : (targetBranch K .bare pole g).map id = _ := N1_1.map_id _
    have h2 : (targetBranch K .bare (pt y) g).map id = _ := N1_1.map_id _
    rw [h1, h2] at hg
    exact hg
  have eb : ∀ g, targetBranch K .bare pole g = graphPath K .bare g := fun g => by
    unfold targetBranch
    rw [ite_eq_right hv0, ite_eq_left rfl]
  filter_upwards [hag, branch_end h hK hv hv0, (ae_ball_iff hSc).2 fun y hy => graph_split h hK (hSH hy)] with g h4 h5 h6
  intro A hF hSp hp
  have hst : A.run 0 = pt 0 := hF.1
  have htr : A.trace = closure half := hF.2.2.1
  have hdn : I ⊆ closure {t | t ∈ I ∧ A.run t ∈ half} := by
    refine hSp.2.trans (closure_mono ?_)
    rintro t ⟨w, hw, ht⟩
    have : t ∈ A.times (pt w) := by rw [ht]; rfl
    exact ⟨this.1, by rw [this.2]; exact ⟨w, hw, rfl⟩⟩
  have hq : ∀ y, ∃ Q, y ∈ S → Prj A (targetBranch K .bare (pt y) g) (pt y) (A.firstTime {pt y}) Q := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨Q, hQ⟩ := (projects_iff (by rw [htr]; exact hyc y hy) (by rw [hF.1]; exact hy0 y hy)).1 (hp y hy).2
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hy⟩
  choose Qy hQy using hq
  have hl : ∀ y, ∃ σ σ', y ∈ S → Link (targetBranch K .bare pole g) (targetBranch K .bare (pt y) g) pole (pt y) σ σ' := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨σ, σ', hσ⟩ := exists_link (h4 y hy)
      exact ⟨σ, σ', fun _ => hσ⟩
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose σ σ' hσ using hl
  have hS' : Setup A (targetBranch K .bare pole g) (fun y => targetBranch K .bare (pt y) g) S pole Qy σ σ' :=
    ⟨hst, htr, hdn, hSH, hS, hv, hv0, hQy, hσ, h5.1, h5.2⟩
  obtain ⟨Q, P⟩ := hS'.det
  set t₀ := A.firstTime {pole} with ht₀
  have hfin : A.run 1 = pole := hF.2.1
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  suffices ht1 : t₀ = 1 by
    ext t
    constructor
    · rintro ⟨ht, e⟩
      exact le_antisymm ht.2 (ht1 ▸ N16_1Fin.firstTime_le ht e)
    · rintro rfl; exact ⟨h1I, hfin⟩
  by_contra hne
  have hlt : t₀ < 1 := lt_of_le_of_ne P.le hne
  -- a mark which is visited afterwards
  obtain ⟨y, hyS, hy1⟩ : ∃ y ∈ S, pt y ∈ (Past A t₀)ᶜ ∩ half := by
    have h7 : (t₀ + 1)/2 ∈ I := ⟨by linarith [P.pos], by linarith⟩
    obtain ⟨t, ht, w, hw, ht'⟩ := mem_closure_iff.1 (hSp.2 h7) (Ioo t₀ 1) isOpen_Ioo ⟨by linarith, by linarith⟩
    refine pick hS ((isClosed_past A t₀).isOpen_compl.inter isOpen_half) ⟨pt w, ?_, w, hw, rfl⟩ inter_subset_right
    rintro ⟨s, hs, e⟩
    have : s ∈ A.times (pt w) := ⟨⟨hs.1, hs.2.trans P.le⟩, e⟩
    rw [ht'] at this
    exact absurd hs.2 (by rw [show s = t from this]; exact not_le.2 ht.1)
  obtain ⟨-, τI, hτ, -⟩ := first_facts (a := A) (x := pt y) (by rw [htr]; exact hyc y hyS) (by rw [hF.1]; exact hy0 y hyS)
  set τ := A.firstTime {pt y} with hτd
  have hτ0 : t₀ < τ := by
    by_contra hn
    exact hy1.1 ⟨τ, ⟨τI.1, not_lt.1 hn⟩, hτ⟩
  have hτ1 : τ < 1 := lt_of_le_of_ne τI.2 fun e => by
    rw [e, hfin] at hτ; exact OnePoint.infty_ne_coe _ hτ
  -- the time of the separation
  obtain ⟨ρ, hρ, h7⟩ := h6 y hyS
  rw [← eb g] at h7
  have hz : t₀ ∈ Icc 0 t₀ := ⟨P.pos.le, le_rfl⟩
  have hQ1 : Q t₀ = 1 := by
    obtain ⟨t', ht', e'⟩ := P.img.symm.subset h1I
    exact le_antisymm (P.img.subset ⟨t₀, hz, rfl⟩).2 (e' ▸ P.mono ht' hz ht'.2)
  obtain ⟨t, ht, e⟩ := P.img.symm.subset (show ρ ∈ I from ⟨hρ.1, hρ.2.le⟩)
  have htt : t < t₀ := lt_of_le_of_ne ht.2 fun e' => by
    rw [e', hQ1] at e; exact hρ.2.ne e.symm
  have hoff : pole ∉ Past A t := P.not_mem htt
  have hyW : pt y ∉ Sv (Past A t) pole := by rw [P.sv t ht, e]; exact h7
  have hCl := isClosed_past A t
  have c := exists_cell hCl hv hoff
  obtain ⟨N, n1, n2, n3⟩ := c.near
  have hyo : pt y ∉ Past A t := fun h => hy1.1 (past_mono A htt.le h)
  have d := exists_cell hCl (hyc y hyS) hyo
  obtain ⟨N', n1', n2', n3'⟩ := d.near
  have hyU : pt y ∈ Sv (Past A t) (pt y) := n3' ⟨n2', hy1.2⟩
  have hdis : Disjoint (Sv (Past A t) (pt y)) (Sv (Past A t) pole) := by
    rw [disjoint_left]
    intro p h8 h9
    exact hyW (by rw [c.comp_eq h9, ← d.comp_eq h8]; exact hyU)
  -- the visits
  have cl1 : t₀ ∈ closure (Ioo t₀ τ ∩ I) := by
    have : Ioo t₀ τ ∩ I = Ioo t₀ τ := inter_eq_left.2 fun x hx => ⟨P.pos.le.trans hx.1.le, hx.2.le.trans τI.2⟩
    rw [this, closure_Ioo hτ0.ne]; exact ⟨le_rfl, hτ0.le⟩
  have cl2 : (1:ℝ) ∈ closure (Ioo τ 1 ∩ I) := by
    have : Ioo τ 1 ∩ I = Ioo τ 1 := inter_eq_left.2 fun x hx => ⟨τI.1.trans hx.1.le, hx.2.le⟩
    rw [this, closure_Ioo hτ1.ne]; exact ⟨hτ1.le, le_rfl⟩
  obtain ⟨s₂, h8, h8', h9⟩ := visit_in hdn n1 (by rw [P.at_]; exact n2) isOpen_Ioo cl1
  obtain ⟨s₃, h10, h10', h11⟩ := visit_in hdn n1 (by rw [hfin]; exact n2) isOpen_Ioo cl2
  have htI : t ∈ I := ⟨ht.1, ht.2.trans P.le⟩
  have hcomp : IsComp (A.remaining half t) (Sv (Past A t) pole) := by
    obtain ⟨z, hz1, hz2⟩ := c.comp
    have e3 : A.remaining half t = half \ Past A t := by
      show half \ (A.part 0 t).trace = _
      rw [N15_1.trace_part A le_rfl ht.1 htI.2]; rfl
    rw [e3]
    exact ⟨z, c.sub hz1, hz2⟩
  obtain ⟨⟨-, hbl, -⟩, -⟩ := hF.2.2.2.1 t htI _ hcomp
  have m2 : s₂ ∈ Icc (A.firstIn (Sv (Past A t) pole)) (A.lastIn (Sv (Past A t) pole)) := hbl ▸ subset_closure ⟨h8', n3 h9⟩
  have m3 : s₃ ∈ Icc (A.firstIn (Sv (Past A t) pole)) (A.lastIn (Sv (Past A t) pole)) := hbl ▸ subset_closure ⟨h10', n3 h11⟩
  have m1 : τ ∈ closure (A.inRegion (Sv (Past A t) pole)) := by
    rw [hbl]; exact ⟨m2.1.trans h8.2.le, h10.1.le.trans m3.2⟩
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 m1 _ ((d.isOpen hCl).preimage (N17_2Window.continuous_run A))
    (show A.run τ ∈ _ by rw [hτ]; exact hyU)
  exact disjoint_left.1 hdis hx1 hx2.2

end IGBlueprint.Lib.N36_2Fin
