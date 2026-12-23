import IGBlueprint.Lib.N68_3FinFot
import IGBlueprint.Lib.N67_2FinEqv
import IGBlueprint.Lib.N67_2FinPst
import IGBlueprint.Lib.N51_3FinUnq

/-!
# Node 68.3: two seeds in one cell (`cellStep`)

In the cell of `u` the order of the visits is the order in the block of `u`. The curve in this block before `u` covers the occupied region of the changed band
(64.7), and over the cell this is the occupied region of the geometric banks (64.5).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (rim_of)
open IGBlueprint.Lib.N64_5Fin (Base)
open IGBlueprint.Fusion (oldBanks changed joined)
open IGBlueprint.Lib.N67_2Fin (mark_mem label_trace mem_block no_old changed_rim)

local notation "I" => unitInterval

variable {R : Rooting} {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {A : Curve}

/-- The lifted path. -/
theorem lift_eq {u : ℂ} (h : N65_2Fin.Good (fusedAt K w g u)) : N56_9Fin.fullLift K w u g = N57_2Fin.liftC (Fusion.r (fusedAt K w g u)) :=
  N57_2Fin.trace_eq h.run.whole h.run.gen u h.start

/-- The joined band and the geometric banks have the same rim and the same closed set. -/
theorem Sit.same (h : Sit R K w g e z A) (j : ℕ) : (joined (fusedAt K w g (z j))).closed = (geometricBanks K w (z j) g).closed ∧
    (joined (fusedAt K w g (z j))).rim = (geometricBanks K w (z j) g).rim := by
  obtain ⟨-, -, -, -, -, -, hX, hbd, -⟩ := h.glue j
  have h1 := (h.shape j).2.2.2.2.1
  have e : (joined (fusedAt K w g (z j))).closed = (geometricBanks K w (z j) g).closed := hbd.2.2.1.trans h1.2.1.symm
  refine ⟨e, ?_⟩
  rw [← hbd.2.2.2.1, e]
  exact h1.1.2.2.2.2.2.2.2.2.2.2.2.2

/-- **The past of `u` in its block, over the cell.** -/
theorem Sit.past_cell (h : Sit R K w g e z A) (j : ℕ) {p : Sph} (hp : p ∈ Fusion.cell (fusedAt K w g (z j)))
    (hr : p ∉ coverIn (z j) '' (geometricBanks K w (z j) g).rim) (hx : p ∈ ((block R (fusedAt K w g (z j))).byLabel (z j)).trace) :
    p ∈ coverIn (z j) '' (geometricBanks K w (z j) g).occupied := by
  obtain ⟨-, -, hlap, -, -, -, -, -, -, -, hun, -⟩ := h.glue j
  obtain ⟨hcl, hrim⟩ := h.same j
  have hB := bks_of (h.good j).pos (h.shape j)
  set d := fusedAt K w g (z j) with hd
  set Z := geometricBanks K w (z j) g with hZ
  have h0r : pt 0 ∈ Z.rim := rim_of (s := .left) (by have := hB.run0 .left; rw [← this]; exact N47_2Fin.run_mem _ N47_2Fin.mem0)
  have hold : ∀ x, coverIn (z j) x = p → x ∉ (oldBanks d).closed := fun x e' hx' => no_old (h.good j) hlap hx' (fun h1 => hr ⟨x, h1 ▸ h0r, e'⟩) (by
    show coverIn (z j) x ∈ _; rw [e']; exact hp)
  have hrV : p ∉ coverIn (z j) '' (changed d).rim := by
    rintro ⟨x, hx', e'⟩
    rcases changed_rim (h.base j) hx' with h1 | h1
    · rw [hrim] at h1; exact hr ⟨x, h1, e'⟩
    · exact hold x e' h1
  obtain ⟨⟨x, hx', e'⟩, -⟩ := (h.past j).1.subset ⟨hx, hp, hrV⟩
  have h3 : x ∈ Z.closed := by rw [← hcl, hun]; exact Or.inl (Or.inl hx')
  exact ⟨x, h3.resolve_right fun h4 => hr ⟨x, h4, e'⟩, e'⟩

/-- **The step `CellStep`.** -/
theorem cellStep : CellStep := by
  intro R K w g e z A _ h i j hij hp hlt
  refine h.past_cell j hp (h.off i j hij).1 ?_
  obtain ⟨_, _, _, -, -, -, -, hins, -⟩ := h.tour
  obtain ⟨-, ⟨hm, -, hb, -⟩, -⟩ := hins j
  have hτ : A.firstTime {pt (z j)} ∈ I := N37_3.firstTime_mem A _
  have hq : A.run (A.firstTime {pt (z j)}) = pt (z j) := N44_1Fin.Cod.visit_run h.dense j
  have hpj : pt (z j) ∈ Fusion.cell (fusedAt K w g (z j)) := mark_mem (d := fusedAt K w g (z j)) hm
  show _ ∈ ((block R ((fusedAt K w g ∘ z) j)).byLabel (z j)).trace
  rw [← hb]
  show _ ∈ ((A.inBlock (Fusion.cell (fusedAt K w g (z j)))).byLabel (z j)).trace
  rw [label_trace hτ hq hpj fun t ht e' => (h.dense.1 j).unique (y₁ := t) ⟨ht, e'⟩ ⟨hτ, hq⟩]
  have hτ' : A.firstTime {pt (z i)} ∈ I := N37_3.firstTime_mem A _
  have hq' : A.run (A.firstTime {pt (z i)}) = pt (z i) := N44_1Fin.Cod.visit_run h.dense i
  exact ⟨_, ⟨(mem_block hτ' (by rw [hq']; exact hp)).1, le_of_lt hlt⟩, hq'⟩

end IGBlueprint.Lib.N68_3Fin
