import IGBlueprint.Lib.N49_4FinIns

/-!
# Node 49.4: the disks of the filling are inserted into the chord

`chordStep`: the cut of a seed is a beginning of a boundary branch, hence of the chord (`targetStep`); it ends before the chord does, since the
filling is at the pole at its end only. So each cell is born at the time of its cut, and the clock of the projection has the clauses of
`Lib/N49_4FinIns.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N49_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (Cut trace_past atPoint_sub atPoint_open)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_self_part)

local notation "I" => unitInterval

/-- The faces of a chord with all cuts. -/
theorem Chd.faces {c : Curve} (h : Chd c) {z : ℕ → ℂ} (hz : denseList hWin z) {V : ℕ → Set Sph}
    (hV : ∀ i, ∃ t ∈ Ico (0:ℝ) 1, Cut c (c.part 0 t) (z i) ∧ V i = (c.part 0 t).atPoint (z i)) :
    c.singleBirths ∧ c.faces = range V := by
  have h1 : ∀ i, ∃ t, c.born (V i) t := fun i => by
    obtain ⟨t, ht, hc, e⟩ := hV i
    exact ⟨t, e ▸ h.born ht hc⟩
  have h2 : ∀ U ∈ c.faces, ∃ i, V i = U := fun U hU => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := N36_2Fin.pick (show H ⊆ closure (range z) from hz.2) (N49_3Fin.face_open hU) (N49_3Fin.face_ne hU) fun x hx => by
      obtain ⟨y, -, rfl⟩ := hU; exact (connectedComponentIn_subset _ _ hx).1
    obtain ⟨t, ht, hc, e⟩ := hV i
    obtain ⟨t', h3⟩ := h1 i
    exact ⟨i, N49_3Fin.face_unique h3.2.1 hU (e ▸ hc.mem) hi⟩
  refine ⟨⟨fun U hU => ?_, fun U V t hU hV => h.born_cell hU hV⟩, Subset.antisymm (fun U hU => h2 U hU) ?_⟩
  · obtain ⟨i, rfl⟩ := h2 U hU
    obtain ⟨t, ht⟩ := h1 i
    exact ⟨t, ht, fun t' ht' => h.born_time ht' ht⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨t, ht⟩ := h1 i
    exact ht.2.1

/-- **The step `ChordStep`.** -/
theorem chordStep : ChordStep := by
  intro h35 K w G e z hK hw hG he hz hT
  have hb := filling_branching hK hw
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  filter_upwards [hT, chd_ae hK hw, area_ae hK hw.1.1, hG.2.2.1, hG.2.2.2.2 z hz, hG.2.2.2.1 pole pole_cl,
    ae_all_iff.2 fun i => targetStep h35 K w hK hw (e i) (he.1 (mem_range_self i)),
    ae_all_iff.2 fun i => N51_1Fin.Tre.cut_ae h35 hK hb (hzH i)] with g ⟨Z, v, T', _, _, _, _, h1, _, _⟩ hc ha hs hd hp hi hcut
  set c := graphPath K w g with hcd
  set a := G g with had
  obtain ⟨-, s2, s3, s4, s5, s6⟩ := hs
  have honce : ∀ t ∈ I, a.run t = pole → t = 1 := fun t ht h => by
    have : t ∈ a.times pole := ⟨ht, h⟩
    rw [s3] at this; exact this
  -- the cuts
  have hV : ∀ i, ∃ t ∈ Ico (0:ℝ) 1, Cut c (c.part 0 t) (z i) ∧ c.part 0 t = Fusion.past (fusedAt K w g (z i)) := by
    intro i
    obtain ⟨d1, d2, -, -⟩ := h1 i
    have hci := (hcut i).2.2
    set A := Fusion.past (fusedAt K w g (z i)) with hA
    have hpre : A.Prefix c := N51_1Fin.Tre.prefix_of_strict hci.len fun t ht => by
      obtain ⟨j, hj⟩ := d1.2.2.2 _ (N51_1Fin.Tre.strict_part hci.len ht)
      have hj' : (A.part 0 t).Prefix (targetBranch K w (e j) g) := hj
      rw [hi j] at hj'
      exact prefix_trans hj' (prefix_self_part (N37_3.firstTime_mem _ _))
    obtain ⟨t, ht, hte⟩ := hpre
    refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun h => ?_⟩, ⟨hci.hq, ⟨t, ht, rfl⟩, ?_, ?_, ?_, ?_⟩, hte⟩
    · -- the block starts at the end of the cut
      obtain ⟨-, b1, b2, b3, -⟩ := d2
      have b4 : (a.inBlock (Fusion.cell (fusedAt K w g (z i)))).start = A.finish := (congrArg Curve.start b2).trans b3
      rw [show (a.inBlock (Fusion.cell (fusedAt K w g (z i)))).start = _ from N31_6.start_part a _ _, ← hte, N31_6.finish_part, h,
        hc.runs.1.1] at b4
      have hE := Fil.ends (show IsOpen (Fusion.cell (fusedAt K w g (z i))) from atPoint_open) b1
      exact absurd (honce _ hE.1 b4) (hE.2.2.trans_le hE.2.1.2).ne
    · rw [hte]; exact hci.side
    · rw [hte]; exact hci.mem
    · rw [hte]; exact hci.no
    · rw [hte]; exact hci.yes
  have hcell : ∀ i t, c.part 0 t = Fusion.past (fusedAt K w g (z i)) → Fusion.cell (fusedAt K w g (z i)) = (c.part 0 t).atPoint (z i) :=
    fun i t h => by rw [h]; rfl
  obtain ⟨f1, f2⟩ := hc.faces hz.1 (V := fun i => Fusion.cell (fusedAt K w g (z i))) fun i => by
    obtain ⟨t, ht, h2, h3⟩ := hV i
    exact ⟨t, ht, h2, hcell i t h3⟩
  -- the clock
  obtain ⟨T, hcol⟩ : ∃ T, a.collapse half pole c T := by
    have hst : pole ≠ a.start := fun h => by
      have := honce 0 ⟨le_rfl, zero_le_one⟩ h.symm
      norm_num at this
    have h3 := hp.2
    rw [ite_eq_right hst, through_pole ⟨s2, honce⟩] at h3
    unfold targetBranch at h3
    rwa [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl] at h3
  have hF : Fil c a T := ⟨hc, hcol, s4, honce, s6⟩
  refine ⟨f1, hc.bd, ha, f2, T, hcol, fun i => ?_⟩
  obtain ⟨-, d2, -, -⟩ := h1 i
  obtain ⟨t, ht, h2, h3⟩ := hV i
  have e0 := hcell i t h3
  have hB : a.singleBlock ((c.part 0 t).atPoint (z i)) := e0 ▸ d2.2.1
  refine ⟨d2, t, ?_, h3, fun s hs => ?_⟩
  · show c.born (Fusion.cell (fusedAt K w g (z i))) t
    rw [e0]; exact hc.born ht h2
  · show T s = t ↔ s ∈ Icc (a.firstIn (Fusion.cell (fusedAt K w g (z i)))) (a.lastIn (Fusion.cell (fusedAt K w g (z i))))
    rw [e0]
    refine ⟨fun h => hF.only ht h2 hB hd (fun j => ?_) hs h, fun h => hF.const ht h2 hB h⟩
    obtain ⟨t', ht', h2', h3'⟩ := hV j
    exact ⟨t', ht', h2', hcell j t' h3' ▸ (h1 j).2.1.2.1⟩

end IGBlueprint.Lib.N49_4Fin
