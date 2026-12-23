import IGBlueprint.Lib.N51_3FinPol
import IGBlueprint.Lib.N51_3FinTwb
import IGBlueprint.Lib.N36_2FinPol
import IGBlueprint.Lib.N44_1FinCod

/-!
# Node 51.3: the closing is visited once

`swallow`: the branch to infinity separates each interior point from infinity before its end. `pole_times`: a filling with blocks which projects to this
branch is at infinity only at its end.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc part_zero_one)
open IGBlueprint.Lib.N36_2Fin (Past Sv isClosed_past exists_cell past_mono projects_iff first_facts visit_in isOpen_half)
open IGBlueprint.Lib.N51_1Fin.Tre (Av trace_past)

local notation "I" => unitInterval

/-- A label is separated from the closing before the end. -/
theorem BTree.sep_pole {S : Set Sph} {B : Sph → Curve} (h : BTree S B) (hp : pole ∈ S) {j : Sph} (hj : j ∈ S) (hj0 : j ≠ pt 0) (hjp : j ≠ pole) :
    ∃ t ∈ Ico (0:ℝ) 1, ¬ Av j pole ((B pole).part 0 t) := by
  have hp0 : pole ≠ pt 0 := OnePoint.infty_ne_coe _
  have t := h.two hp hj hp0 hj0 hjp.symm
  have hL := h.len hp hp0
  set κ := Lc ((B pole).toSplit half pole j)
  refine ⟨κ / Lc (B pole), ⟨div_nonneg t.pos.le hL.le, (div_lt_one hL).2 (lt_of_le_of_ne t.lc fun e => ?_)⟩, fun h' => t.not (av_symm h')⟩
  have h1 : pole ∈ (B j).trace := by
    have h2 : bg (B pole) κ = B pole := by unfold bg; rw [e, div_self hL.ne', part_zero_one]
    have h3 : (B pole).Prefix (B j) := by
      rw [← h2, t.eq]; exact bg_prefix (h.len hj hj0) t.pos.le t.ld
    exact N49_3Fin.trace_prefix h3 ⟨1, ⟨zero_le_one, le_rfl⟩, (h.runs pole hp hp0).1.1⟩
  obtain ⟨a1, a2⟩ := h.miss pole hp j hj hp0 hj0 hjp.symm h1
  rw [sg_pole] at a1 a2
  have h4 : sg j ≠ 0 := by
    have := h.sg_ne (u := ⟨j, hj, hj0⟩) (v := ⟨pole, hp, hp0⟩) fun e => hjp (congrArg Subtype.val e)
    rwa [sg_pole] at this
  rcases lt_or_gt_of_ne h4 with h5 | h5
  · rcases a1 h5 with h6 | h6
    · linarith
    · exact lt_irrefl _ h6
  · rcases a2 h5 with h6 | h6
    · linarith
    · exact lt_irrefl _ h6

/-- **The branch to infinity separates each interior point from infinity** before its end. -/
theorem BTree.swallow {S : Set Sph} {B : Sph → Curve} (h : BTree S B) (hp : pole ∈ S) (hd : frontier half ⊆ closure S) {y : ℂ} (hy : y ∈ H) :
    ∃ ρ ∈ Ico (0:ℝ) 1, pt y ∉ Sv (Past (B pole) ρ) pole := by
  have hp0 : pole ≠ pt 0 := OnePoint.infty_ne_coe _
  have hE := (h.runs pole hp hp0).1
  -- labels in an open set of the plane which contains a real number
  have lab : ∀ (O : Set ℂ) (x : ℝ), IsOpen O → (x : ℂ) ∈ O → (0 : ℂ) ∉ O → ∃ r : ℝ, (r : ℂ) ∈ O ∧ ∃ t ∈ Ico (0:ℝ) 1, ¬ Av (pt r) pole ((B pole).part 0 t) := by
    intro O x hO hx h0
    have h1 : pt (x : ℂ) ∈ frontier half := by
      rw [isOpen_half.frontier_eq]
      exact ⟨N9_8.realPt_mem_closure_half x, N7_3Fin.realPt_not_half x⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, h3⟩ := mem_closure_iff.1 (hd h1) _ (OnePoint.isOpenEmbedding_coe.isOpenMap O hO) ⟨_, hx, rfl⟩
    rcases N17_2Far.frontier_half_cases (h.sub h3) with h4 | ⟨r, h4⟩
    · exact absurd h4 (OnePoint.coe_ne_infty z)
    · have h5 : z = r := OnePoint.coe_injective h4
      rw [h5] at hz
      refine ⟨r, hz, h.sep_pole hp (h4 ▸ h3) (fun e => h0 ?_) (OnePoint.coe_ne_infty _)⟩
      rwa [OnePoint.coe_injective e] at hz
  refine pole_split (h.trace pole hp hp0) hE.1 (fun t ht e => ht.2.ne (hE.2 t ⟨ht.1, ht.2.le⟩ e)) (fun R => ?_) hy
  obtain ⟨a, ha, ha'⟩ := lab {z | z.re < -|R|} (-(|R| + 1)) (isOpen_lt Complex.continuous_re continuous_const)
    (by show ((-(|R| + 1) : ℝ) : ℂ).re < _; rw [Complex.ofReal_re]; linarith) (by show ¬ (0:ℂ).re < _; simp)
  obtain ⟨b, hb, hb'⟩ := lab {z | |R| < z.re} (|R| + 1) (isOpen_lt continuous_const Complex.continuous_re)
    (by show _ < ((|R| + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith) (by show ¬ _ < (0:ℂ).re; simp)
  have ha2 : a < -|R| := by have : ((a : ℝ) : ℂ).re < -|R| := ha; rwa [Complex.ofReal_re] at this
  have hb2 : |R| < b := by have : |R| < ((b : ℝ) : ℂ).re := hb; rwa [Complex.ofReal_re] at this
  exact ⟨a, b, by linarith [le_abs_self R], by linarith [le_abs_self R], ha', hb'⟩

/-- **The closing is visited only at the end.** -/
theorem pole_times {A b : Curve} (h0 : A.start = pt 0) (hfin : A.finish = pole) (htr : A.trace = closure half) (hbl : A.blocks half) {z : SeedList}
    (hz : inHalf z) (hv : A.denseVisits z) (hp : A.projectsTo half pole b) (hsw : ∀ y ∈ H, ∃ ρ ∈ Ico (0:ℝ) 1, pt y ∉ Sv (Past b ρ) pole) :
    A.times pole = {1} := by
  have hdn : I ⊆ closure {t | t ∈ I ∧ A.run t ∈ half} := by
    refine hv.2.trans (closure_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨N44_1Fin.Cod.visit_mem A (z i), by rw [N44_1Fin.Cod.visit_run hv i]; exact ⟨z i, hz.1.1 (mem_range_self i), rfl⟩⟩
  have hpm : pole ∈ closure half := N17_2Chart.pole_mem
  obtain ⟨Q, P⟩ := (projects_iff (by rw [htr]; exact hpm) (by rw [h0]; exact OnePoint.infty_ne_coe _)).1 hp
  set t₀ := A.firstTime {pole} with ht₀
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hfin' : A.run 1 = pole := hfin
  suffices ht1 : t₀ = 1 by
    ext t
    constructor
    · rintro ⟨ht, e⟩
      exact le_antisymm ht.2 (ht1 ▸ N16_1Fin.firstTime_le ht e)
    · rintro rfl; exact ⟨h1I, hfin'⟩
  by_contra hne
  have hlt : t₀ < 1 := lt_of_le_of_ne P.le hne
  -- a seed which is visited afterwards
  obtain ⟨_, ⟨hτ0, hτ1⟩, i, rfl⟩ := mem_closure_iff.1 (hv.2 (show (t₀ + 1)/2 ∈ I from ⟨by linarith [P.pos], by linarith⟩)) (Ioo t₀ 1) isOpen_Ioo
    ⟨by linarith, by linarith⟩
  set τ := A.firstTime {pt (z i)} with hτd
  have τI : τ ∈ I := N44_1Fin.Cod.visit_mem A (z i)
  have hτ : A.run τ = pt (z i) := N44_1Fin.Cod.visit_run hv i
  have hyH : z i ∈ H := hz.1.1 (mem_range_self i)
  have hyh : pt (z i) ∈ half := ⟨z i, hyH, rfl⟩
  have hyP : pt (z i) ∉ Past A t₀ := by
    rintro ⟨s, hs, e⟩
    have := (hv.1 i).unique (y₁ := s) (y₂ := τ) ⟨⟨hs.1, hs.2.trans P.le⟩, e⟩ ⟨τI, hτ⟩
    exact absurd hs.2 (not_le.2 (this ▸ hτ0))
  -- the time of the separation
  obtain ⟨ρ, hρ, h7⟩ := hsw (z i) hyH
  have hzz : t₀ ∈ Icc 0 t₀ := ⟨P.pos.le, le_rfl⟩
  have hQ1 : Q t₀ = 1 := by
    obtain ⟨t', ht', e'⟩ := P.img.symm.subset h1I
    exact le_antisymm (P.img.subset ⟨t₀, hzz, rfl⟩).2 (e' ▸ P.mono ht' hzz ht'.2)
  obtain ⟨t, ht, e⟩ := P.img.symm.subset (show ρ ∈ I from ⟨hρ.1, hρ.2.le⟩)
  have htt : t < t₀ := lt_of_le_of_ne ht.2 fun e' => by
    rw [e', hQ1] at e; exact hρ.2.ne e.symm
  have hyW : pt (z i) ∉ Sv (Past A t) pole := by rw [P.sv t ht, e]; exact h7
  have hCl := isClosed_past A t
  have c := exists_cell hCl hpm (P.not_mem htt)
  obtain ⟨N, n1, n2, n3⟩ := c.near
  have d := exists_cell hCl (subset_closure hyh) fun h => hyP (past_mono A htt.le h)
  obtain ⟨N', n1', n2', n3'⟩ := d.near
  have hyU : pt (z i) ∈ Sv (Past A t) (pt (z i)) := n3' ⟨n2', hyh⟩
  have hdis : Disjoint (Sv (Past A t) (pt (z i))) (Sv (Past A t) pole) := by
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
  obtain ⟨s₃, h10, h10', h11⟩ := visit_in hdn n1 (by rw [hfin']; exact n2) isOpen_Ioo cl2
  have htI : t ∈ I := ⟨ht.1, ht.2.trans P.le⟩
  have hcomp : IsComp (A.remaining half t) (Sv (Past A t) pole) := by
    obtain ⟨p, hz1, hz2⟩ := c.comp
    have e3 : A.remaining half t = half \ Past A t := by
      show half \ (A.part 0 t).trace = _
      rw [trace_past A htI]
    rw [e3]
    exact ⟨p, c.sub hz1, hz2⟩
  obtain ⟨⟨-, hbl', -⟩, -⟩ := hbl t htI _ hcomp
  have m2 : s₂ ∈ Icc (A.firstIn (Sv (Past A t) pole)) (A.lastIn (Sv (Past A t) pole)) := hbl' ▸ subset_closure ⟨h8', n3 h9⟩
  have m3 : s₃ ∈ Icc (A.firstIn (Sv (Past A t) pole)) (A.lastIn (Sv (Past A t) pole)) := hbl' ▸ subset_closure ⟨h10', n3 h11⟩
  have m1 : τ ∈ closure (A.inRegion (Sv (Past A t) pole)) := by
    rw [hbl']; exact ⟨m2.1.trans h8.2.le, h10.1.le.trans m3.2⟩
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 m1 _ ((d.isOpen hCl).preimage (N17_2Window.continuous_run A))
    (show A.run τ ∈ _ by rw [hτ]; exact hyU)
  exact disjoint_left.1 hdis hx1 hx2.2

end IGBlueprint.Lib.N51_3Fin
