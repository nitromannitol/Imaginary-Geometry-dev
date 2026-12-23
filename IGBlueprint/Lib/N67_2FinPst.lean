import IGBlueprint.Lib.N67_2FinEqv
import IGBlueprint.Lib.N67_2FinBnd
import IGBlueprint.Lib.N62_6FinLnk
import IGBlueprint.Lib.N44_1FinCod

/-!
# Node 67.2: the step `PastStep`

The clock of the collapse sends the visit of a seed to the birth time of its cell. Before the birth time of the cell of `u` the seed is in the occupied region
(`Cho.early`), after it not (`Cho.late`). In the cell of `u` itself the order is that of the block of `u` (`Sit.past_cell`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (rim_of)
open IGBlueprint.Lib.N64_5Fin (Base)

local notation "I" => unitInterval

/-- The marked point is in the cell. -/
theorem mark_mem {d : Fusion} (h : Fusion.marked d) : pt d.u ∈ Fusion.cell d := by
  rw [← h.2.2.2.1]
  exact h.2.1.1.2.2.1.mapsTo ⟨Complex.I, N65_2Fin.I_mem, rfl⟩

theorem mem_block {a : Curve} {V : Region} {v : ℝ} (hv : v ∈ I) (h : a.run v ∈ V) : v ∈ Icc (a.firstIn V) (a.lastIn V) :=
  ⟨csInf_le ⟨0, fun _ hx => hx.1.1⟩ ⟨hv, h⟩, le_csSup ⟨1, fun _ hx => hx.1.2⟩ ⟨hv, h⟩⟩

/-- The trace of a block before a point visited once. -/
theorem label_trace {a : Curve} {V : Region} {q : ℂ} {τ : ℝ} (hτ : τ ∈ I) (hq : a.run τ = pt q) (hV : pt q ∈ V) (h1 : ∀ t ∈ I, a.run t = pt q → t = τ) :
    ((a.inBlock V).byLabel q).trace = a.run '' Icc (a.firstIn V) τ := by
  have hb := mem_block hτ (hq ▸ hV)
  have h0 : 0 ≤ a.firstIn V := le_csInf ⟨τ, hτ, hq ▸ hV⟩ fun _ hx => hx.1.1
  have h2 : a.lastIn V ≤ 1 := csSup_le ⟨τ, hτ, hq ▸ hV⟩ fun _ hx => hx.1.2
  have hab := hb.1.trans hb.2
  set B := a.inBlock V with hB
  have htr : B.trace = a.run '' Icc (a.firstIn V) (a.lastIn V) := N60_4Fin.part_tr a h0 hab h2
  have hmem : pt q ∈ B.trace := by rw [htr]; exact ⟨τ, hb, hq⟩
  obtain ⟨s, hs, e⟩ := hmem
  obtain ⟨t, ht, hB'⟩ := N2_9.exists_first (isClosed_singleton (x := pt q)) B ⟨⟨s, hs⟩, by rw [← N17_2Chart.run_coe]; exact e⟩
  have hrun : B.run (B.firstTime {pt q}) = pt q := by rw [← ht, N17_2Chart.run_coe]; exact hB'
  have hf := N37_3.firstTime_mem B {pt q}
  obtain ⟨v, hv, e1, e2⟩ := N62_6Fin.part_run a (a.firstIn V) (a.lastIn V) hab hf
  have hvI : v ∈ I := ⟨h0.trans hv.1, hv.2.trans h2⟩
  obtain rfl := h1 v hvI (e1.symm.trans hrun)
  show (B.part 0 (B.firstTime {pt q})).trace = _
  rw [N60_4Fin.part_tr B le_rfl hf.1 hf.2]
  exact e2

variable {R : Rooting} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {z : SeedList} {A : Curve}

/-- **The past of `u` at the seeds.** -/
theorem Sit.pastSeed (h : Sit R K w u g z A) (hB : Base (fusedAt K w g u)) (i : ℕ) (hr : pt (z i) ∉ coverIn u '' (geometricBanks K w u g).rim)
    {v : ℝ} (hv : v ∈ A.times (pt (z i))) :
    v < A.firstTime {pt u} ↔ pt (z i) ∈ coverIn u '' (geometricBanks K w u g).occupied := by
  obtain ⟨t, hb, -, hC⟩ := h.core
  obtain ⟨j, hj⟩ := h.mem
  obtain ⟨-, -, -, -, Θ, ⟨⟨-, hmono, -⟩, -⟩, hins⟩ := h.ins
  obtain ⟨hIi, ti, hbi, -, hΘi⟩ := hins i
  obtain ⟨hIj, tj, hbj, -, hΘj⟩ := hins j
  have hf : (fusedAt K w g ∘ z) j = fusedAt K w g u := congrArg _ hj
  rw [hf] at hIj hbj hΘj
  obtain rfl := N49_4Fin.Chd.born_time h.chd hb hbj
  set Z := geometricBanks K w u g with hZ
  set τ := A.firstTime {pt u} with hτ
  have hτI : τ ∈ I := N37_3.firstTime_mem A {pt u}
  have hrτ : A.run τ = pt u := by rw [hτ, ← hj]; exact N44_1Fin.Cod.visit_run h.dense j
  have huniq : ∀ s ∈ I, A.run s = pt u → s = τ := fun s hs e => by
    have h1 := (h.dense.1 j).unique (y₁ := s) (y₂ := τ)
    rw [hj] at h1
    exact h1 ⟨hs, e⟩ ⟨hτI, hrτ⟩
  have hpi : pt (z i) ∈ Fusion.cell (fusedAt K w g (z i)) := mark_mem (d := fusedAt K w g (z i)) hIi.1
  have hpu : pt u ∈ Fusion.cell (fusedAt K w g u) := mark_mem (d := fusedAt K w g u) hIj.1
  have hΘv : Θ v = ti := (hΘi v hv.1).2 (mem_block hv.1 (by rw [hv.2]; exact hpi))
  have hΘτ : Θ τ = t := (hΘj τ hτI).2 (mem_block hτI (by rw [hrτ]; exact hpu))
  have hcl : Z.closed = coverFill (N57_2Fin.liftC (Fusion.r (fusedAt K w g u))).trace := hC.occ.1.2.1
  rcases lt_trichotomy ti t with hlt | heq | hlt
  · refine iff_of_true ?_ ?_
    · by_contra h1
      have h2 := hmono hτI hv.1 (not_lt.1 h1)
      rw [hΘv, hΘτ] at h2
      exact absurd hlt h2.not_gt
    · obtain ⟨x, -, e, hx⟩ := hC.cho.early hbi hlt hpi
      rw [← hcl] at hx
      exact ⟨x, hx.resolve_right fun h1 => hr ⟨x, h1, e⟩, e⟩
  · subst heq
    have hcell := N49_4Fin.Chd.born_cell h.chd hbi hb
    rw [show (fusedAt K w g ∘ z) i = fusedAt K w g (z i) from rfl] at hcell
    rw [← h.past_cell hB (hcell ▸ hpi) hr, ← hIj.2.2.1, label_trace hτI hrτ hpu huniq]
    constructor
    · intro h1
      exact ⟨v, ⟨(mem_block hv.1 (by rw [hv.2, ← hcell]; exact hpi)).1, h1.le⟩, hv.2⟩
    · rintro ⟨s, hs, e⟩
      have hf0 : 0 ≤ A.firstIn (Fusion.cell (fusedAt K w g u)) := le_csInf ⟨τ, hτI, by rw [hrτ]; exact hpu⟩ fun _ hx => hx.1.1
      have hsI : s ∈ I := ⟨hf0.trans hs.1, hs.2.trans hτI.2⟩
      have h1 : s = v := (h.dense.1 i).unique (y₁ := s) (show s ∈ A.times (pt (z i)) from ⟨hsI, e⟩) hv
      subst h1
      refine lt_of_le_of_ne hs.2 fun h2 => hr ?_
      have h0 := hC.mem0' .left
      refine ⟨pt 0, rim_of (s := .left) (by rw [← h0]; exact N47_2Fin.run_mem _ N47_2Fin.mem0), ?_⟩
      rw [N56_9Fin.coverIn_zero, ← hrτ, ← h2, e]
  · refine iff_of_false ?_ ?_
    · intro h1
      have h2 := hmono hv.1 hτI h1.le
      rw [hΘv, hΘτ] at h2
      exact absurd hlt h2.not_gt
    · rintro ⟨x, hx, e⟩
      refine hC.cho.late hbi hlt hpi ((occ_facts h.pos hC.occ).1 hx) e ?_
      rw [← hcl]; exact Or.inl hx

end IGBlueprint.Lib.N67_2Fin
