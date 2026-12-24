import IGBlueprint.Lib.CoverDeck
import IGBlueprint.Lib.N69_4FinDefs
import IGBlueprint.Lib.N69_1FinGeo
import IGBlueprint.Lib.N69_2FinAsm
import IGBlueprint.Lib.N67_1FinImg
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N5_2L

/-!
# Node 69.4: the seam is a common contact of the two banks (deterministic part)

`Z` are the banks of the lift `X`, `S` is the first part of the lower bank up to the genuine boundary, `T` its translate, `y` the last common point of `S` and `T`,
and `U₀` the region bounded by the parts of `S` and `T` after `y` and by one lap. The lift comes to `y` through `closure U₀`.

If `y` is no contact, then it is on the open right side of a disk `B`. The lift is in `closure B.U` before `y`, and visits `B.U` in every interval of times. So `B.U`
meets `U₀`. No translate of a bank meets `B.U`, so `B.U ⊆ U₀`. Then the part of `S` just before `y` is in `closure U₀`. But this part starts at the target, and does
not meet the frontier of `U₀`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem ft_inj run_cont)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run disk_ne contact_on)
open IGBlueprint.Lib.N69_1Fin (ord_bk ord_once ord_gap)

local notation "I" => unitInterval

/-- A connected set which does not meet the frontier of an open set is inside or outside. -/
theorem conn_in {A U : Set Sph} (hA : IsPreconnected A) (hU : IsOpen U) (hd : Disjoint A (frontier U)) (h : (A ∩ U).Nonempty) : A ⊆ U := by
  refine hA.subset_left_of_subset_union hU (isClosed_closure (s := U)).isOpen_compl ?_ ?_ h
  · exact disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)
  · intro x hx
    by_cases h1 : x ∈ U
    · exact Or.inl h1
    · exact Or.inr fun h2 => disjoint_left.1 hd hx (by rw [hU.frontier_eq]; exact ⟨h2, h1⟩)

theorem lap_nz (t : ℝ) : lapAt t ≠ pt 0 := by
  by_cases h : t = 0
  · rw [h, N69_2Fin.lap_zero]; exact OnePoint.infty_ne_coe _
  · rw [show lapAt t = realPt (-(fullTurn * t)⁻¹) from N64_6Fin.lapAt_ne h]
    intro e
    have h1 : (((-(fullTurn * t)⁻¹ : ℝ)) : ℂ) = 0 := OnePoint.coe_injective e
    have h2 : fullTurn * t ≠ 0 := mul_ne_zero (by unfold fullTurn; positivity) h
    exact neg_ne_zero.2 (inv_ne_zero h2) (by exact_mod_cast h1)

theorem lap_half (t : ℝ) : lapAt t ∉ half := fun h => by
  have : lapAt t ∈ frontier half := N64_6Fin.lapAt_front t
  rw [N1_1.isOpen_half.frontier_eq] at this; exact this.2 h

/-- The first part of a simple curve up to a point, in the times of the curve. -/
theorem time_le {c : Curve} (hc : c.Simple) {a t : ℝ} (ha : a ∈ I) (ht : t ∈ I) (h : c.precedes (c.run a) (c.run t)) : a ≤ t := by
  have := h.2.2
  rwa [N15_1.firstTime_run hc ha, N15_1.firstTime_run hc ht] at this

section Contact

variable {Z : BankPair} {X S : Curve} {u : ℂ} {U₀ : Region} {y c : Sph} {b : ℝ}

/-- No translate of a bank meets a disk of the band. -/
theorem disk_off (hO : Z.occupiedAt u X) {B : Chamber} (hB : B ∈ Z.disks) {s : Side} {q z : Sph} (hz : z ∈ (Z s).trace)
    (e : coverDisk u q = coverDisk u z) : q ∉ B.U := fun hq => by
  obtain ⟨v, -, h⟩ := hO.2.2.2.1 B hB
  have h1 : coverDisk u q ∈ coverDisk u '' B.U := mem_image_of_mem _ hq
  rw [h] at h1
  refine (connectedComponentIn_subset _ _ h1).2 ⟨z, ?_, e.symm⟩
  cases s; exacts [Or.inl hz, Or.inr hz]

/-- **The seam is a common contact.** -/
theorem contact_det (hO : Z.occupiedAt u X) (hfin : X.finish = pt 0)
    (hv : ∀ C ∈ Z.disks, ∀ s t, ft X C.enter ≤ s → s < t → t ≤ ft X C.leave → ∃ x ∈ Ioo s t, X.run x ∈ C.U)
    (hS : S = (Z .right).through (frontier half \ {pt 0})) (hs : S.Simple)
    (hUo : IsOpen U₀) (hUh : U₀ ⊆ half)
    (hfr : frontier U₀ = (S.between y (lapAt b)).trace ∪ ((S.map (coverShift 1)).between y (lapAt (b+1))).trace ∪ lapAt '' Icc b (b+1))
    (hf : S.finish = lapAt b) (hy : y ∈ S.trace ∩ (S.map (coverShift 1)).trace)
    (hl : ∀ z ∈ S.trace ∩ (S.map (coverShift 1)).trace, S.precedes z y ∧ (S.map (coverShift 1)).precedes z y)
    (hcy : c ≠ y) (hp : X.precedes c y) (hch : (X.between c y).trace ⊆ closure U₀) :
    y ∈ Z.contacts ∧ (y = pt 0 ∨ y ∈ half ∧ beforeGenuine (Z .right) y) := by
  have hord := hO.1.1
  have hb := ord_bk hord
  have hcl := hO.1.2.2.1
  set R := Z .right with eR
  have hR : R.Simple := hb.simple .right
  have hR0 : R.run 0 = pt 0 := (hord.1 .right).2.1.trans hfin
  set σ := R.firstTime (frontier half \ {pt 0}) with eσ
  have hσ : σ ∈ I := N4_1.firstTime_mem _ _
  have hSt : S.trace = R.run '' Icc 0 σ := by rw [hS]; exact N15_1.trace_part R le_rfl hσ.1 hσ.2
  have hSf : R.run σ = lapAt b := by rw [← hf, hS]; exact (N60_4Fin.part_finish R 0 σ).symm
  have hRc : ∀ t ∈ I, R.run t ∈ closure half := fun t ht => hcl (Or.inr (Or.inr (run_mem R ht)))
  have hin : ∀ t ∈ I, t < σ → R.run t = pt 0 ∨ R.run t ∈ half := fun t ht h => by
    by_contra h1
    push Not at h1
    have h2 : R.run t ∈ frontier half \ {pt 0} := ⟨by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨hRc t ht, h1.2⟩, h1.1⟩
    exact absurd (N4_1.firstTime_le ht h2) (not_le.2 h)
  -- the seam in the time of the bank
  obtain ⟨t₀, ht₀, e₀⟩ : ∃ t ∈ Icc 0 σ, R.run t = y := by have := hy.1; rwa [hSt] at this
  have ht₀I : t₀ ∈ I := ⟨ht₀.1, ht₀.2.trans hσ.2⟩
  have hTt : (S.map (coverShift 1)).trace = coverShift 1 '' S.trace := N59_2Fin.map_shift_trace S 1
  have hlt : t₀ < σ := by
    refine lt_of_le_of_ne ht₀.2 fun e => ?_
    obtain ⟨z, hz, e1⟩ := by have := hy.2; rwa [hTt] at this
    have e2 : z = lapAt (b - 1) := by
      have h1 : coverShift 1 z = coverShift 1 (lapAt (b-1)) := by
        rw [e1, N69_2Fin.shift_lap, ← e₀, e, hSf]; congr 1; push_cast; ring
      exact N59_2Fin.shift_inj 1 h1
    rw [hSt] at hz
    obtain ⟨t, ht, e3⟩ := hz
    rw [e2] at e3
    rcases ht.2.eq_or_lt with h | h
    · rw [h, hSf] at e3
      have := congrArg lapOf e3
      rw [N69_2Fin.lapOf_lap, N69_2Fin.lapOf_lap] at this; linarith
    · rcases hin t ⟨ht.1, ht.2.trans hσ.2⟩ h with h1 | h1
      · exact lap_nz _ (e3.symm.trans h1)
      · exact lap_half _ (e3 ▸ h1)
  have hyR : y ∈ R.trace := ⟨t₀, ht₀I, e₀⟩
  -- the claim on the lower bank
  have hsec : y = pt 0 ∨ y ∈ half ∧ beforeGenuine R y := by
    rcases hin t₀ ht₀I hlt with h | h
    · exact Or.inl (e₀.symm.trans h)
    · refine Or.inr ⟨e₀ ▸ h, hyR, disjoint_left.2 fun q hq hq' => ?_⟩
      have h0 : 0 < t₀ := ht₀.1.lt_of_ne fun e => N57_2Fin.half_ne h (e ▸ hR0)
      unfold Curve.through at hq
      rw [← e₀, N15_1.firstTime_run hR ht₀I, N15_1.openTrace_part' hR le_rfl h0 ht₀I.2] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      have htI : t ∈ I := ⟨ht.1.le, ht.2.le.trans ht₀I.2⟩
      rcases hin t htI (ht.2.trans hlt) with h1 | h1
      · exact ht.1.ne' (hR htI ⟨le_rfl, zero_le_one⟩ (h1.trans hR0.symm))
      · rw [N1_1.isOpen_half.frontier_eq] at hq'; exact hq'.2 h1
  refine ⟨?_, hsec⟩
  by_cases hy0 : y = pt 0
  · rw [hy0, ← hfin]
    exact ⟨(hord.1 .left).2.1 ▸ run_mem _ ⟨le_rfl, zero_le_one⟩, (hord.1 .right).2.1 ▸ run_mem _ ⟨le_rfl, zero_le_one⟩⟩
  by_contra hyc
  obtain ⟨B, ⟨hB, hyB⟩, -⟩ := hord.2.2.2.1 .right y ⟨hyR, hyc⟩
  have hBy := (hb.mem_edge (s := .right) hB).1 hyB
  have hBo := N57_2Fin.disk_open hB
  have hBc : IsPreconnected B.U := (N60_4Fin.disk_conn hB).2
  have hyX := hb.sub hyR
  -- the parts after the seam
  have hTs : (S.map (coverShift 1)).Simple := N67_1Fin.simple_map hs (N59_2Fin.continuous_coverShift 1) (N59_2Fin.shift_inj 1)
  have hyS : S.precedes y (lapAt b) := by
    rw [← hf]
    refine ⟨hy.1, run_mem S ⟨zero_le_one, le_rfl⟩, ?_⟩
    show _ ≤ S.firstTime {S.run 1}
    rw [N15_1.firstTime_run hs ⟨zero_le_one, le_rfl⟩]; exact (N4_1.firstTime_mem _ _).2
  have hTf : (S.map (coverShift 1)).finish = lapAt (b+1) := by
    rw [N59_2Fin.map_shift_finish, hf, N69_2Fin.shift_lap]; push_cast; rfl
  have hyT : (S.map (coverShift 1)).precedes y (lapAt (b+1)) := by
    rw [← hTf]
    refine ⟨hy.2, run_mem _ ⟨zero_le_one, le_rfl⟩, ?_⟩
    show _ ≤ (S.map (coverShift 1)).firstTime {(S.map (coverShift 1)).run 1}
    rw [N15_1.firstTime_run hTs ⟨zero_le_one, le_rfl⟩]; exact (N4_1.firstTime_mem _ _).2
  -- the disk does not meet the frontier of the region
  have hBf : Disjoint B.U (frontier U₀) := by
    refine disjoint_left.2 fun q hq hq' => ?_
    have hSR : ∀ z ∈ S.trace, z ∈ (Z .right).trace := fun z hz => by
      rw [hSt] at hz; obtain ⟨t, ht, rfl⟩ := hz; exact run_mem R ⟨ht.1, ht.2.trans hσ.2⟩
    rw [hfr] at hq'
    rcases hq' with (h | h) | h
    · exact disk_off hO hB (hSR q ((N47_2Fin.mem_arc hs hyS).1 h).1.2.1) rfl hq
    · have h1 := ((N47_2Fin.mem_arc hTs hyT).1 h).1.2.1
      rw [hTt] at h1
      obtain ⟨z, hz, rfl⟩ := h1
      exact disk_off hO hB (hSR z hz) (CoverDeck.coverDisk_shift u 1 z) hq
    · obtain ⟨t, -, rfl⟩ := h
      exact lap_half t (hO.1.2.2.2 B hB hq)
  -- the disk meets the region
  have hBU : B.U ⊆ U₀ := by
    refine conn_in hBc hUo hBf ?_
    have hcX : c ∈ X.trace := hp.1
    have h1 : ft X c < ft X y := lt_of_le_of_ne hp.2.2 fun e => hcy (ft_inj hcX hyX e)
    obtain ⟨x, hx, hxB⟩ := hv B hB (max (ft X c) (ft X B.enter)) (ft X y) (le_max_right _ _) (max_lt h1 hBy.2.1) hBy.2.2.le
    have h2 : X.run x ∈ closure U₀ := hch (by
      show _ ∈ (X.part (ft X c) (ft X y)).trace
      rw [N15_1.trace_part X (ft_mem _ _).1 h1.le (ft_mem _ _).2]
      exact ⟨x, ⟨(le_max_left _ _).trans hx.1.le, hx.2.le⟩, rfl⟩)
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 h2 _ hBo hxB
    exact ⟨z, hz, hz'⟩
  -- the part of the bank before the seam
  have ht₀0 : 0 < t₀ := ht₀.1.lt_of_ne fun e => hy0 (by rw [← e₀, ← e]; exact hR0)
  set A := R.run '' Ico 0 t₀ with eA
  have hAp : IsPreconnected A := isPreconnected_Ico.image _ (run_cont R).continuousOn
  have hAf : Disjoint A (frontier U₀) := by
    refine disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨t, ht, rfl⟩ := hq
    have htI : t ∈ I := ⟨ht.1, ht.2.le.trans ht₀I.2⟩
    have hqS : R.run t ∈ S.trace := by rw [hSt]; exact ⟨t, ⟨ht.1, (ht.2.trans hlt).le⟩, rfl⟩
    have hne : R.run t ≠ y := fun e => ht.2.ne (hR htI ht₀I (e.trans e₀.symm))
    rw [hfr] at hq'
    rcases hq' with (h | h) | h
    · have h1 := ((N47_2Fin.mem_arc hs hyS).1 h).1.2.2
      have h2 := (N47_2Fin.prefix_first (X := R) hσ (x := R.run t) (by rw [hS] at hqS; exact hqS)).2
      have h3 := (N47_2Fin.prefix_first (X := R) hσ (x := y) (by have := hy.1; rw [hS] at this; exact this)).2
      have hS' : S = R.part 0 σ := hS
      rw [← hS', N15_1.firstTime_run hR htI] at h2
      rw [← hS', ← e₀, N15_1.firstTime_run hR ht₀I, e₀] at h3
      have := mul_le_mul_of_nonneg_left h1 hσ.1
      rw [← h2, ← h3] at this
      exact absurd ht.2 (not_lt.2 this)
    · have h1 := ((N47_2Fin.mem_arc hTs hyT).1 h).1
      have h2 := (hl _ ⟨hqS, h1.2.1⟩).2
      exact hne (ft_inj h1.2.1 hy.2 (le_antisymm h2.2.2 h1.2.2))
    · obtain ⟨v, -, e⟩ := h
      rcases hin t htI (ht.2.trans hlt) with h1 | h1
      · exact lap_nz v (e.trans h1)
      · exact lap_half v (e ▸ h1)
  have hAU : Disjoint A U₀ := by
    refine disjoint_left.2 fun q hq hq' => ?_
    exact N57_2Fin.half_ne (hUh (conn_in hAp hUo hAf ⟨q, hq, hq'⟩ ⟨0, ⟨le_rfl, ht₀0⟩, rfl⟩)) hR0
  obtain ⟨l, hlI, e, heI, hle, -, -, h3⟩ := N47_2Fin.edge_times (Z := Z) (s := .right) hR hB
  have h4 := hyB
  rw [h3] at h4
  obtain ⟨t₁, ht₁, e₁⟩ := h4
  have e₂ : t₁ = t₀ := hR ⟨hlI.1.trans ht₁.1.le, ht₁.2.le.trans heI.2⟩ ht₀I (e₁.trans e₀.symm)
  subst e₂
  have h5 : R.run ((l + t₁)/2) ∈ (Z.across B .right).openTrace := by
    rw [h3]; exact ⟨_, ⟨by linarith [ht₁.1], by linarith [ht₁.1, ht₁.2]⟩, rfl⟩
  have h6 : R.run ((l + t₁)/2) ∈ closure U₀ := by
    obtain ⟨f, hf1, hf2⟩ := hB.2.2.2
    rw [← hf2 .right] at h5
    refine closure_mono hBU ?_
    rw [(N38_1Fin.frontier_strip hf1).2.1]
    obtain ⟨p, hp, e⟩ := h5
    obtain ⟨v, -, rfl⟩ := hp
    exact ⟨_, frontier_subset_closure (N47_2Fin.realPt_front v), e⟩
  have h7 : R.run ((l + t₁)/2) ∈ A := ⟨_, ⟨by linarith [hlI.1], by linarith [ht₁.1]⟩, rfl⟩
  rw [closure_eq_self_union_frontier] at h6
  exact h6.elim (disjoint_left.1 hAU h7) (disjoint_left.1 hAf h7)

end Contact

end IGBlueprint.Lib.N69_4Fin
