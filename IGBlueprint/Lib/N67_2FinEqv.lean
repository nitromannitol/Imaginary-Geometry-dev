import IGBlueprint.Lib.N67_2FinSit
import IGBlueprint.Lib.N64_5FinBan
import IGBlueprint.Lib.N63_7FinOut

/-!
# Node 67.2: the changed band and the geometric banks over the cell of `u`

`no_old`: the old band has no point over the cell of the fusion. `Sit.past_cell`: over this cell, and off the image of the geometric rim, the curve in the
block of `u` before `u` has the point in its trace if and only if the point is in the image of the occupied region of the geometric banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N57_2Fin (Ph Ph_zero Ph_ne Ph_half rim_of of_rim)
open IGBlueprint.Lib.N65_2Fin (Good)
open IGBlueprint.Fusion (inclusion)
open IGBlueprint.Lib.N64_5Fin (Base)
open IGBlueprint.Fusion (oldBanks back)

section

variable {d : Fusion}

theorem cell_open (d : Fusion) : IsOpen (Fusion.cell d) := N51_1Fin.Tre.atPoint_open

/-- The points over the cell are the points of the included half-plane. -/
theorem over_cell (hG : Good d) {x : Sph} (hx : x ≠ pt 0) (h : coverIn d.u x ∈ Fusion.cell d) : ∃ y ∈ half, inclusion d y = x := by
  have hbij := hG.marked.2.1.1.2.2.1
  obtain ⟨q, hq, e⟩ := hbij.surjOn h
  obtain ⟨y, hy, rfl⟩ := N63_7Fin.cover_surj N65_2Fin.I_mem (subset_closure hq)
  have hy0 : y ≠ pt 0 := fun e' => by
    subst e'
    have h1 : coverIn d.u x = pt d.u := by rw [← e, ← hG.over hy, Ph_zero]; exact N56_9Fin.coverIn_zero _
    exact hx (N64_8Fin.P_eq_u hG.pos h1)
  have hyh : y ∈ half := (N65_2Fin.out_real hy hy0).1 hq
  have hP0 : Ph (Fusion.r d).W (Fusion.time d) y ≠ pt 0 := fun e' => hy0 (Ph_ne.1 e')
  obtain ⟨n, hn⟩ := N65_2Fin.fibre_in hG.pos hx hP0 (e.symm.trans (hG.over hy).symm)
  have hw : 0 < (wc y).im := N57_2Fin.half_wc hyh
  have hw' : 0 < (wc y + 2 * π * n).im := by
    have : (wc y + 2 * π * n).im = (wc y).im := by simp
    rw [this]; exact hw
  have hy' : N57_2Fin.wp (wc y + 2 * π * n) ∈ half := N57_2Fin.wp_half hw'
  refine ⟨_, hy', ?_⟩
  rw [hG.incl (subset_closure hy')]
  have e1 : wc (Ph (Fusion.r d).W (Fusion.time d) y) = N57_2Fin.ph (Fusion.r d).W (Fusion.time d) (wc y) := by
    unfold Ph; rw [ite_eq_right hy0, N57_2Fin.wc_wp]
  unfold Ph
  rw [ite_eq_right (N57_2Fin.wp_ne _), N57_2Fin.wc_wp, hG.ph_shift, ← e1, ← hn, N57_2Fin.wp_wc hx]

/-- **The old band has no point over the cell.** -/
theorem no_old (hG : Good d) {J T : Curve} (hl : N64_5Fin.oldLap d (Fusion.side d) J T) {x : Sph} (hx : x ∈ (oldBanks d).closed) (h0 : x ≠ pt 0) :
    coverIn d.u x ∉ Fusion.cell d := by
  intro h
  obtain ⟨y, hy, e⟩ := over_cell hG h0 h
  have h1 : x ∈ (oldBanks d).closed ∩ inclusion d '' closure half := ⟨hx, y, subset_closure hy, e⟩
  rw [N64_5Fin.old_inter hG hl, ← hl.2.2.2.2.2.2.2.2.2] at h1
  have h2 : coverIn d.u x ∈ frontier (Fusion.cell d) := h1.2.2
  rw [(cell_open d).frontier_eq] at h2
  exact h2.2 h

/-- The rim of the changed band is in the rim of the joined band and the old band. -/
theorem changed_rim (hB : Base d) : (changed d).rim ⊆ (joined d).rim ∪ (oldBanks d).closed := by
  obtain ⟨R, τ, r₀, r₁, w₀, hS, hb⟩ := N64_5Fin.exists_setup hB
  obtain ⟨J, T, hl⟩ := hB.lap
  intro x hx
  obtain ⟨s, hs⟩ := of_rim hx
  have hcase : s = Fusion.side d ∨ s = (Fusion.side d).opp := by cases s <;> cases Fusion.side d <;> simp [Side.opp]
  rcases hcase with rfl | rfl
  · rw [hS.tP] at hs
    rcases hs with hs | ⟨y, hy, rfl⟩
    · exact Or.inl (rim_of (s := Fusion.side d) (by rw [hS.tJ]; exact Or.inl hs))
    · right
      have h1 : R.run '' Icc r₀ 1 ⊆ R.run '' Icc r₁ 1 := image_mono (Icc_subset_Icc_left hS.hr₁.2)
      have h2 : inclusion d y ∈ (oldBanks d).closed ∩ inclusion d '' closure half := by rw [hS.lap]; exact ⟨y, h1 hy, rfl⟩
      exact h2.1
  · rw [hS.tP'] at hs
    exact Or.inl (rim_of (s := (Fusion.side d).opp) (by rw [hS.tJ']; exact Or.inl hs))

end

variable {R : Rooting} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {z : SeedList} {A : Curve}

/-- The joined band and the geometric banks have the same rim and the same closed set. -/
theorem Sit.same (h : Sit R K w u g z A) : (joined (fusedAt K w g u)).closed = (geometricBanks K w u g).closed ∧
    (joined (fusedAt K w g u)).rim = (geometricBanks K w u g).rim := by
  obtain ⟨t, -, -, hC⟩ := h.core
  obtain ⟨-, -, -, -, -, -, hX, hbd, -⟩ := h.glue
  have hL : (fusedAt K w g u).X = N57_2Fin.liftC (Fusion.r (fusedAt K w g u)) := h.lift
  rw [hL] at hbd
  have h1 := hC.occ.1
  have e : (joined (fusedAt K w g u)).closed = (geometricBanks K w u g).closed := hbd.2.2.1.trans h1.2.1.symm
  refine ⟨e, ?_⟩
  rw [← hbd.2.2.2.1, e]
  exact h1.1.2.2.2.2.2.2.2.2.2.2.2.2

/-- **The past of `u` in its block, over the cell.** -/
theorem Sit.past_cell (h : Sit R K w u g z A) (hB : Base (fusedAt K w g u)) {p : Sph} (hp : p ∈ Fusion.cell (fusedAt K w g u))
    (hr : p ∉ coverIn u '' (geometricBanks K w u g).rim) :
    p ∈ ((block R (fusedAt K w g u)).byLabel u).trace ↔ p ∈ coverIn u '' (geometricBanks K w u g).occupied := by
  obtain ⟨t, -, -, hC⟩ := h.core
  obtain ⟨-, -, hlap, -, -, -, -, -, -, -, hun, -⟩ := h.glue
  obtain ⟨hcl, hrim⟩ := h.same
  set d := fusedAt K w g u with hd
  set Z := geometricBanks K w u g with hZ
  have h0r : pt 0 ∈ Z.rim := rim_of (s := .left) (by have := hC.mem0' .left; rw [← this]; exact N47_2Fin.run_mem _ N47_2Fin.mem0)
  have hx0 : ∀ x, coverIn u x = p → x ≠ pt 0 := fun x e e' => hr ⟨x, e' ▸ h0r, e⟩
  have hold : ∀ x, coverIn u x = p → x ∉ (oldBanks d).closed := fun x e hx => no_old h.good hlap hx (hx0 x e) (by
    show coverIn u x ∈ _; rw [e]; exact hp)
  have hrV : p ∉ coverIn u '' (changed d).rim := by
    rintro ⟨x, hx, e⟩
    rcases changed_rim hB hx with h1 | h1
    · rw [hrim] at h1; exact hr ⟨x, h1, e⟩
    · exact hold x e h1
  have h1 := h.past.1
  have h2 : p ∈ ((block R d).byLabel u).trace ↔ p ∈ coverIn u '' (changed d).occupied := by
    constructor
    · intro hx; exact (h1.subset ⟨hx, hp, hrV⟩).1
    · intro hx; exact (h1.superset ⟨hx, hp, hrV⟩).1
  rw [h2]
  constructor
  · rintro ⟨x, hx, e⟩
    have h3 : x ∈ Z.closed := by rw [← hcl, hun]; exact Or.inl (Or.inl hx)
    exact ⟨x, h3.resolve_right fun h4 => hr ⟨x, h4, e⟩, e⟩
  · rintro ⟨x, hx, e⟩
    have h3 : x ∈ (joined d).closed := by rw [hcl]; exact Or.inl hx
    rw [hun] at h3
    have h4 := h3.resolve_right (hold x e)
    exact ⟨x, h4.resolve_right fun h5 => hrV ⟨x, h5, e⟩, e⟩

end IGBlueprint.Lib.N67_2Fin
