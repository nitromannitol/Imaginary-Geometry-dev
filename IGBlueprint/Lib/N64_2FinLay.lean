import IGBlueprint.Lib.N64_2FinFrm

/-!
# Node 64.2: the branch in the cell

`frm_of`: the facts on the frame. `frameStep`: the step `FrameStep`. `exists_lay`: the branch to the boundary target runs through the cell as
the image of the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (pole_cdisc Seen exists_seen first_run run_mem part_of)
open IGBlueprint.Lib.N57_2Fin (Rest exists_rest)

local notation "I" => unitInterval

variable {d : TargetFrame} {C : Chamber} {D₀ : RoundCell} {u : ℂ}

theorem frm_of (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) (hB : Banded d) (hC : d.surrounds C u) (hc : Celled d C D₀) : Frm d C D₀ :=
  ⟨he, h0, hB, hC.1, hc.data.1.1⟩

theorem target_pt (h : Frm d C D₀) (hC : d.surrounds C u) : ∃ z, pt z ∈ C.U ∧ d.toParent (pt z) = pt u := by
  obtain ⟨x, hx, e⟩ := hC.2
  induction x using OnePoint.rec with
  | infty => exact absurd (h.cl_sub (subset_closure hx)) pole_cdisc
  | coe z => exact ⟨z, hx, e⟩

/-- **The step `FrameStep`.** -/
theorem frameStep : FrameStep := fun d C D₀ u _ he h0 _ hB hC hc => by
  have h := frm_of he h0 hB hC hc
  have h1 := h.target (target_pt h hC)
  exact ⟨h.cell_zero, h1.1, h1.2, by rw [h.lead_finish]; exact h.cell_strip⟩

/-- The chord in the cell. -/
def chord (d : TargetFrame) (D₀ : RoundCell) := jointGraph ((d.K, D₀.b.innerWord d.K), d.gapField D₀)

/-- **The branch in the cell.** -/
theorem exists_lay (h : Frm d C D₀) (hc : Celled d C D₀) (hs : (chord d D₀).trace ⊆ closure half) (h0 : (chord d D₀).start = pt 0) :
    ∃ a b θ, Lay (X d) (chord d D₀) (d.toCell D₀) a b θ ∧ lead d D₀ = (X d).part 0 a := by
  obtain ⟨σ, hσ⟩ := h.x_eq
  have hS := h.cell_strip
  obtain ⟨c1, c2, c3, c4, c5⟩ := h.tiled
  have m1 : C.first d.Y ∈ I := N4_1.firstTime_mem d.Y {C.enter}
  have m2 : C.last d.Y ∈ I := N4_1.firstTime_mem d.Y {C.leave}
  have hF := hS.1.1.2
  have hFi := hS.2
  have hzero : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hone : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hcl : d.toCell D₀ '' closure half = d.toParent '' closure C.U := by
    rw [← (N38_1Fin.frontier_strip hS).2.1]
    refine Subset.antisymm ?_ ?_
    · refine closure_minimal (image_mono subset_closure) ?_
      exact (isClosed_closure.isCompact.image (par_cont h.he h.h0)).isClosed
    · exact (par_cont h.he h.h0).continuousOn.image_closure
  -- the piece
  have hp : (X d).part (σ (C.first d.Y)) (σ (C.last d.Y)) = (chord d D₀).map (d.toCell D₀) := by
    rw [hσ.part m1 m2 c3.le]
    show (C.piece d.Y).map d.toParent = _
    rw [hc.drawn.1]
    have h1 : StripChart (D₀.f ∘ exchange) C.U C.enter C.leave := N15_7Fin.chart_exchange h.strip
    exact N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hs h1.1.1.2
      (fun z hz => (N38_1Fin.frontier_strip h1).2.1 ▸ mem_image_of_mem _ hz) (par_cont h.he h.h0).continuousOn
  have hab : σ (C.first d.Y) < σ (C.last d.Y) := hσ.mono m1 m2 c3
  have ha := hσ.mem m1
  have hb := hσ.mem m2
  have ra : (X d).run (σ (C.first d.Y)) = d.toCell D₀ (pt 0) := by
    rw [hσ.run _ m1, show d.Y.run (C.first d.Y) = C.enter from first_run c1, h.cell_zero]
  have rb : (X d).run (σ (C.last d.Y)) = d.toCell D₀ pole := by
    rw [hσ.run _ m2, show d.Y.run (C.last d.Y) = C.leave from first_run c2, h.cell_pole]
  have hne : ∃ t ∈ I, (X d).run t ≠ (X d).run 0 := by
    by_contra hn
    push Not at hn
    have h1 := (hn _ ha).trans (hn _ hb).symm
    rw [ra, rb] at h1
    exact OnePoint.coe_ne_infty _ (hFi N17_2Chart.pt_zero_mem N17_2Chart.pole_mem h1)
  obtain ⟨τ, hτ⟩ := exists_rest hne ha hb hab
  rw [hp] at hτ
  obtain ⟨ρ, hρ⟩ := exists_seen (c := chord d D₀) (Φ := d.toCell D₀) (hF.mono hs) (hFi.mono hs)
  -- the clock
  have hex : ∀ s : ℝ, ∃ t, s ∈ I → t ∈ Icc (σ (C.first d.Y)) (σ (C.last d.Y)) ∧ τ t = ρ s := fun s => by
    by_cases h1 : s ∈ I
    · obtain ⟨t, ht, e⟩ := hτ.surj (hρ.mem h1); exact ⟨t, fun _ => ⟨ht, e⟩⟩
    · exact ⟨0, fun h2 => absurd h2 h1⟩
  choose θ hθ using hex
  have t0 : θ 0 = σ (C.first d.Y) := hτ.mono.injOn (hθ 0 hzero).1 hτ.memA (by rw [(hθ 0 hzero).2, hρ.zero, hτ.zero])
  have t1 : θ 1 = σ (C.last d.Y) := hτ.mono.injOn (hθ 1 hone).1 hτ.memB (by rw [(hθ 1 hone).2, hρ.one, hτ.one])
  refine ⟨σ (C.first d.Y), σ (C.last d.Y), θ, ⟨ha.1, hb.2, hF, hFi, ?_, ?_, ?_, hs, h0, ?_, ?_, t0, t1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hy, e⟩ := hS.1.1.1.2.2.1.mapsTo hx
    rw [← e, ← par_open h.he h.h0]; exact mem_image_of_mem _ (h.sub_disc hy)
  · intro x hx
    obtain ⟨y, hy, e⟩ := hcl.subset (mem_image_of_mem _ hx)
    rw [← e, ← par_image h.he h.h0]; exact mem_image_of_mem _ (h.cl_sub hy)
  · rw [hS.1.1.1.2.2.1.image_eq]; exact hS.1.1.1.2.1.1
  · intro s hs' t ht hst
    rw [← hτ.lt_iff (hθ s hs').1 (hθ t ht).1, (hθ s hs').2, (hθ t ht).2]
    exact hρ.mono hs' ht hst
  · intro t ht
    obtain ⟨s, hs', e⟩ := hρ.surj (hτ.mem ht)
    exact ⟨s, hs', hτ.mono.injOn (hθ s hs').1 ht ((hθ s hs').2.trans e)⟩
  · intro s hs'
    rw [← hτ.run _ (hθ s hs').1, (hθ s hs').2, hρ.run s hs']
  · intro s hs'
    have h1 := (hθ s hs').1
    have h2 : ((chord d D₀).part 0 s).map (d.toCell D₀) = (X d).part (σ (C.first d.Y)) (θ s) := by
      rw [← hρ.part hzero hs' hs'.1, hρ.zero, ← hτ.zero, ← (hθ s hs').2]
      exact part_of (G := (X d).run) h1.1 (hτ.cont.mono (Icc_subset_Icc_right h1.2)) (hτ.mono.monotoneOn.mono (Icc_subset_Icc_right h1.2))
        fun t ht => hτ.run t ⟨ht.1, ht.2.trans h1.2⟩
    rw [h2]
    exact N60_4Fin.join_adj _ ha.1 h1.1
  · intro r hr hx
    obtain ⟨r', hr', rfl⟩ := hσ.surj ⟨hr.1, hr.2.trans ha.2⟩
    rw [hσ.run r' hr'] at hx ⊢
    rw [hcl] at hx
    obtain ⟨y, hy, e⟩ := hx
    have h1 := par_inj h.he h.h0 (h.cl_sub hy) (h.y_sub (run_mem _ hr')) e
    rw [h.enter_only hr' ((hσ.mono.le_iff_le hr' m1).1 hr.2) (h1 ▸ hy), h.cell_zero]
  · intro r hr hx
    obtain ⟨r', hr', rfl⟩ := hσ.surj ⟨hr.1, hr.2.le.trans hb.2⟩
    rw [hσ.run r' hr', h.cell_pole] at hx
    have h1 := par_inj h.he h.h0 (h.y_sub (run_mem _ hr')) (h.y_sub c2) hx
    exact absurd (N4_1.firstTime_le hr' h1) (not_le.2 ((hσ.mono.lt_iff_lt hr' m2).1 hr.2))
  · show (X d).part 0 ((X d).firstTime {d.toCell D₀ (pt 0)}) = _
    rw [h.cell_zero, hσ.first c1]; rfl

end IGBlueprint.Lib.N64_2Fin
