import IGBlueprint.Lib.N68_1FinShp
import IGBlueprint.Lib.N68_1FinDefs
import IGBlueprint.Lib.N64_2FinLay

/-!
# Node 68.1: the lift of the cell in the situation of the last step

`exists_lft`: the lifted path of `u` is cut at the entrance of the cell, and the chart of the cell has a lift.
`inner_banks`: the geometric banks of the place `q` of `u` in the cell are the banks of `u`, cut there and pulled back.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (first_run)
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N64_2Fin (Frm)

local notation "I" => unitInterval

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell}

/-- What the lift of the cell uses. -/
structure Pre (d : TargetFrame) (u : ℂ) (C : Chamber) (D₀ : RoundCell) : Prop where
  hu : u ∈ H
  he : d.e ∈ frontier half
  he0 : d.e ≠ pt 0
  shape : properShape d.K d.w u d.g (geometricBanks d.K d.w u d.g)
  band : N64_2Fin.Banded d
  sur : d.surrounds C u
  red : reduces d u C D₀

/-- The radial path in the cell, from the root and in the closed disc. -/
abbrev DiscOK (d : TargetFrame) (D₀ : RoundCell) (u : ℂ) : Prop :=
  let R := N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)
  R.trace ⊆ closure disc ∧ R.start = cpt (2 * (d.relative D₀ u).arg)

/-- The lifted path is at the lifted entrance only once. -/
abbrev OnceOK (d : TargetFrame) (D₀ : RoundCell) (u : ℂ) : Prop := let L := fullLift d.K d.w u d.g
  ∀ t ∈ unitInterval, ∀ r ∈ unitInterval, L.run t = L.run r → t = L.firstTime {x | coverIn u x = d.toCell D₀ (pt 0)} → r = t

namespace Pre

variable (S : Pre d u C D₀)
include S

theorem frm : Frm d C D₀ := ⟨S.he, S.he0, S.band, S.sur.1, S.red.1.1.1⟩

theorem cht : Cht (d.toCell D₀) (d.toParent '' C.U) (d.relative D₀ u) u := by
  have h := S.frm
  have h1 := h.target (N64_2Fin.target_pt h S.sur)
  refine ⟨by rw [h.cell_zero, h.cell_pole]; exact h.cell_strip, ?_, h1.1, S.hu, h1.2⟩
  rw [← N64_2Fin.par_open S.he S.he0]; exact image_mono h.sub_disc

theorem lifted : (fullLift d.K d.w u d.g).liftsFrom u (N56_9Fin.radialPath d.K d.w u d.g) := S.shape.1

theorem proj : (fullLift d.K d.w u d.g).map (coverIn u) = interiorTarget d.K d.w u d.g := by
  have h := S.lifted
  have hK : IsCompact (fullLift d.K d.w u d.g).trace := (N9_8.isClosed_trace _).isCompact
  have h1 := N17_2Chart.map_map (h := coverDisk u) (g := diskToHalf u) hK (isClosed_closure (s := disc)).isCompact Subset.rfl h.2.2.2.2.1
    (fun x hx => dcl u (h.2.2.1 hx)) (N59_2Fin.continuous_diskToHalf u S.hu).continuousOn
  rw [h.2.2.2.2.2] at h1
  exact h1.symm

/-- The path up to the entrance is at the entrance only at its end. -/
theorem lead_times : let A := N64_2Fin.entered d C
    (A.start = A.finish → ∀ t ∈ I, A.run t = A.finish) ∧ (A.start ≠ A.finish → ∀ t ∈ I, A.run t = A.finish → t = 1) := by
  intro A
  have h := S.frm
  set τ := (X d).firstTime {d.toParent C.enter} with hτ
  have hI : τ ∈ I := N4_1.firstTime_mem _ _
  have hr : ∀ t ∈ I, A.run t = (X d).run (τ * t) := fun t ht => N17_1Fin.part_run _ hI ht
  have hf : A.finish = d.toParent C.enter := h.lead_finish
  have h01 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h0 : A.start = A.finish → τ = 0 := fun e => by
    have h1 : (X d).run 0 = d.toParent C.enter := by rw [← hf, ← e, show A.start = A.run 0 from rfl, hr 0 h01, mul_zero]
    exact le_antisymm (N4_1.firstTime_le h01 h1) hI.1
  refine ⟨fun e t ht => ?_, fun e t ht h1 => ?_⟩
  · rw [hr t ht, h0 e, zero_mul, ← e, show A.start = A.run 0 from rfl, hr 0 h01, mul_zero]
  · rw [hr t ht, hf] at h1
    have h2 : τ ≤ τ * t := N4_1.firstTime_le ⟨mul_nonneg hI.1 ht.1, (mul_le_of_le_one_right hI.1 ht.2).trans hI.2⟩ h1
    have h3 : 0 < τ := hI.1.lt_of_ne fun h4 => e (by
      rw [show A.start = A.run 0 from rfl, show A.finish = A.run 1 from rfl, hr 0 h01, hr 1 ⟨zero_le_one, le_rfl⟩, ← h4, zero_mul, zero_mul])
    exact le_antisymm ht.2 (by nlinarith)

/-- The path up to the entrance meets the closed cell only at the entrance. -/
theorem lead_cell {x : Sph} (hx : x ∈ (N64_2Fin.entered d C).trace) (hx' : x ∈ d.toCell D₀ '' closure half) : x = d.toCell D₀ (pt 0) := by
  have h := S.frm
  obtain ⟨σ, hσ⟩ := h.x_eq
  set τ := (X d).firstTime {d.toParent C.enter} with hτ
  have hI : τ ∈ I := N4_1.firstTime_mem _ _
  have hx1 : x ∈ (X d).run '' Icc 0 τ := by rw [← N15_1.trace_part _ le_rfl hI.1 hI.2]; exact hx
  obtain ⟨r', hr', rfl⟩ := hx1
  have hs : r' ∈ Icc (σ 0) (σ 1) := by rw [hσ.zero, hσ.one]; exact ⟨hr'.1, hr'.2.trans hI.2⟩
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc zero_le_one hσ.cont.continuousOn hs
  have m1 := N4_1.firstTime_mem d.Y {C.enter}
  have hle : r ≤ C.first d.Y := by
    by_contra hn
    have h1 := hσ.mono m1 hr (not_le.1 hn)
    have h2 : τ ≤ σ (C.first d.Y) := N4_1.firstTime_le (by
      have := hσ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ m1 m1.1
      have h3 := hσ.mono.monotoneOn m1 ⟨zero_le_one, le_rfl⟩ m1.2
      rw [hσ.zero] at this; rw [hσ.one] at h3; exact ⟨this, h3⟩) (by
        show (X d).run (σ (d.Y.firstTime {C.enter})) = _
        rw [hσ.run _ m1]; exact congrArg _ (first_run h.tiled.1))
    exact absurd (h1.trans_le (hr'.2.trans h2)) (lt_irrefl _)
  rw [hσ.run r hr] at hx' ⊢
  rw [h.cell_zero]
  have hcl : d.toCell D₀ '' closure half = d.toParent '' closure C.U := by
    have h1 := (N38_1Fin.frontier_strip h.cell_strip).2.1
    rw [← h1]
    have hKc : IsCompact (closure C.U) := isClosed_closure.isCompact
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) (hKc.image (N64_2Fin.par_cont S.he S.he0)).isClosed)
      (N64_2Fin.par_cont S.he S.he0).continuousOn.image_closure
  rw [hcl] at hx'
  obtain ⟨y, hy, e⟩ := hx'
  have h1 := N64_2Fin.par_inj S.he S.he0 (h.cl_sub hy) (h.y_sub ⟨r, hr, rfl⟩) e
  exact congrArg _ (h.enter_only hr hle (h1 ▸ hy))

/-- The cut of the lifted path at the entrance. -/
theorem exists_at (hD : DiscOK d D₀ u) : ∃ a P, At u (fullLift d.K d.w u d.g) (N64_2Fin.entered d C)
      ((N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)).map (d.toCell D₀ ∘ diskToHalf (d.relative D₀ u))) a ∧
    CellLift (d.toCell D₀) (d.relative D₀ u) u ((fullLift d.K d.w u d.g).run a) P ∧
    a = (fullLift d.K d.w u d.g).firstTime {x | coverIn u x = d.toCell D₀ (pt 0)} := by
  have h := S.frm
  have hc := S.cht
  obtain ⟨hdc, hds⟩ := hD
  obtain ⟨l1, l2⟩ := S.lead_times
  set F := d.toCell D₀
  set q := d.relative D₀ u
  set A := N64_2Fin.entered d C
  set L := fullLift d.K d.w u d.g
  set R := N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) q (d.gapField D₀)
  have hL := S.lifted
  have hf : L.finish = pt 0 := S.shape.2.1
  have hdq := N59_2Fin.continuous_diskToHalf q hc.hq
  have hK : IsCompact (closure disc) := isClosed_closure.isCompact
  have eB : (interiorTarget d.K (D₀.b.innerWord d.K) q (d.gapField D₀)).map F = R.map (F ∘ diskToHalf q) :=
    N17_2Chart.map_map hK cpt_half hdc hdq.continuousOn (dth_maps hc.hq) hc.strip.1.1.2
  have hFc : ContinuousOn (F ∘ diskToHalf q) (closure disc) := hc.strip.1.1.2.comp hdq.continuousOn (dth_maps hc.hq)
  have he := N59_2.map_endpoints (hFc.mono hdc)
  have hAf : A.finish = F (pt 0) := h.lead_finish.trans h.cell_zero.symm
  have hAB : A.finish = (R.map (F ∘ diskToHalf q)).start := by
    rw [he.1, hds, hAf]
    show _ = F (diskToHalf q (cpt (2 * q.arg)))
    have h1 : coverDisk q pole = cpt (2 * q.arg) := by
      rw [← N57_2Fin.wp_zero, N57_2Fin.cover_wp, mul_zero, Complex.exp_zero, mul_one]; rfl
    rw [← h1, ← N56_9Fin.coverIn_pole hc.hq]; rfl
  have heq : L.map (coverIn u) = A.join (R.map (F ∘ diskToHalf q)) := by
    rw [S.proj, ← eB]; exact S.red.2.2.2.2.2.2.2.2.2.2
  have hu0 : pt u ≠ F (pt 0) := by
    rw [← hc.at']
    refine fun e => ?_
    have h1 := hc.strip.2 (subset_closure (N57_2Fin.pt_half.2 hc.hq)) (N47_2Fin.mem_chalf.2 (by simp)) e
    have h2 := hc.hq
    rw [OnePoint.coe_injective h1] at h2; exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from h2)
  have hBf : (R.map (F ∘ diskToHalf q)).finish = pt u := by
    have h1 : ContinuousOn (coverIn u) L.trace := (N59_2Fin.continuous_diskToHalf u S.hu).comp_continuousOn hL.2.2.2.2.1
    rw [← N31_6.finish_join hAB, ← heq, (N59_2.map_endpoints h1).2, hf, N56_9Fin.coverIn_zero]
  obtain ⟨a, ha⟩ := exists_cut S.hu hL hf heq hAB (by rw [hBf, ← hAB, hAf]; exact hu0.symm) l1 l2
  have haI : a ∈ I := ⟨ha.mem.1, ha.mem.2.le⟩
  have hat := ha.at'
  rw [hAf] at hat
  obtain ⟨P, hP⟩ := lift_exists hc (hL.2.2.1 ⟨a, haI, rfl⟩) (run_ne hL ha.mem) hat
  have hfirst : a = L.firstTime {x | coverIn u x = F (pt 0)} := by
    refine le_antisymm (le_csInf (insert_nonempty _ _) ?_) (N4_1.firstTime_le haI hat)
    rintro t (rfl | ⟨ht, h1⟩)
    · exact haI.2
    · by_contra hn
      exact ha.before t ⟨ht.1, not_le.1 hn⟩ (h1.trans hAf.symm)
  exact ⟨a, P, ha, hP, hfirst⟩

/-- **The lift of the cell.** -/
theorem exists_lft (hD : DiscOK d D₀ u) (hO : OnceOK d D₀ u) : ∃ a P, Lft (d.toCell D₀) (d.toParent '' C.U) (d.relative D₀ u) u (fullLift d.K d.w u d.g)
    (N64_2Fin.entered d C) (N56_9Fin.radialPath d.K d.w u d.g) (N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)) a P := by
  obtain ⟨a, P, ha, hP, hfirst⟩ := S.exists_at hD
  have h := S.frm
  have hc := S.cht
  obtain ⟨hdc, hds⟩ := hD
  have hFc : ContinuousOn (d.toCell D₀ ∘ diskToHalf (d.relative D₀ u)) (closure disc) :=
    hc.strip.1.1.2.comp (N59_2Fin.continuous_diskToHalf _ hc.hq).continuousOn (dth_maps hc.hq)
  have hAf : (N64_2Fin.entered d C).finish = d.toCell D₀ (pt 0) := h.lead_finish.trans h.cell_zero.symm
  have haI : a ∈ I := ⟨ha.mem.1, ha.mem.2.le⟩
  refine ⟨a, P, hc, S.lifted, S.shape.2.1, S.shape.2.2.1, ha, ?_, hP, hds, hdc⟩
  rcases ha.mem.1.eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  · refine Or.inr ⟨⟨h0, ha.mem.2⟩, fun s hs r hr e => ?_⟩
    have hsI : s ∈ I := ⟨hs.1, hs.2.trans ha.mem.2.le⟩
    have hrI : r ∈ I := ⟨ha.mem.1.trans hr.1, hr.2⟩
    have h1 := ha.pre s hs
    have h2 := ha.suf r hr
    rw [N54_1Fin.trace_map_on (hFc.mono hdc)] at h2
    obtain ⟨y, hy, ey⟩ := h2
    have h3 : coverIn u ((fullLift d.K d.w u d.g).run s) = d.toCell D₀ (pt 0) := S.lead_cell h1 (by rw [e, ← ey]; exact ⟨_, dth_maps hc.hq (hdc hy), rfl⟩)
    have hsa : s = a := by
      by_contra hne
      exact ha.before s ⟨hs.1, hs.2.lt_of_ne hne⟩ (h3.trans hAf.symm)
    exact ⟨hsa, (hO a haI r hrI (by rw [← hsa]; exact e) hfirst)⟩

/-- **The geometric banks in the cell.** -/
theorem inner_banks {a : ℝ} {P : SphereMap} (h : Lft (d.toCell D₀) (d.toParent '' C.U) (d.relative D₀ u) u (fullLift d.K d.w u d.g) (N64_2Fin.entered d C)
      (N56_9Fin.radialPath d.K d.w u d.g) (N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)) a P) :
    let Z' := geometricBanks d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)
    properShape d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) Z' ∧
      fullLift d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) = ((fullLift d.K d.w u d.g).part a 1).map (Qi P) ∧
      Z' = (Tb' (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a).projected (Qi P) ∧
      Z'.closed ⊆ closure half ∧ ∀ s, (Z' s).map P = (geometricBanks d.K d.w u d.g s).part 0 (bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s) := by
  intro Z'
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.inner S.shape.2.2.2.2
  set Y := ((fullLift d.K d.w u d.g).part a 1).map (Qi P)
  set B := (Tb' (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a).projected (Qi P)
  have e1 : fullLift d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) = Y :=
    (p4 _ (Classical.epsilon_spec (p := fun X : Curve => X.liftsFrom (d.relative D₀ u) _) ⟨Y, p1⟩)).symm
  have h1 : properShape d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) B := by
    unfold N56_9Fin.properShape
    simp only []
    rw [e1]; exact ⟨p1, p2, p3, p4, p5⟩
  have h2 : properShape d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) Z' := Classical.epsilon_spec ⟨B, h1⟩
  have e2 : Z' = B := by
    have h3 := h2.2.2.2.2
    rw [e1] at h3
    exact (is_of h3).uniq (is_of p5)
  exact ⟨h2, e1, e2, by rw [e2]; exact p6, by rw [e2]; exact p7⟩

end Pre

namespace Sit

variable (S : Sit d u C D₀)
include S

theorem pre : Pre d u C D₀ := ⟨S.hu, S.he, S.he0, S.gd.shape, S.frame.band, S.sur, S.red⟩

theorem frm : Frm d C D₀ := S.pre.frm

theorem cht : Cht (d.toCell D₀) (d.toParent '' C.U) (d.relative D₀ u) u := S.pre.cht

theorem lifted : (fullLift d.K d.w u d.g).liftsFrom u (N56_9Fin.radialPath d.K d.w u d.g) := S.gd.shape.1

theorem proj : (fullLift d.K d.w u d.g).map (coverIn u) = interiorTarget d.K d.w u d.g := S.pre.proj

theorem lead_times : let A := N64_2Fin.entered d C
    (A.start = A.finish → ∀ t ∈ I, A.run t = A.finish) ∧ (A.start ≠ A.finish → ∀ t ∈ I, A.run t = A.finish → t = 1) := S.pre.lead_times

theorem lead_cell {x : Sph} (hx : x ∈ (N64_2Fin.entered d C).trace) (hx' : x ∈ d.toCell D₀ '' closure half) : x = d.toCell D₀ (pt 0) :=
  S.pre.lead_cell hx hx'

/-- **The lift of the cell.** -/
theorem exists_lft : ∃ a P, Lft (d.toCell D₀) (d.toParent '' C.U) (d.relative D₀ u) u (fullLift d.K d.w u d.g) (N64_2Fin.entered d C)
    (N56_9Fin.radialPath d.K d.w u d.g) (N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)) a P :=
  S.pre.exists_lft S.cel.disc S.cel.once

/-- **The geometric banks in the cell.** -/
theorem inner_banks {a : ℝ} {P : SphereMap} (h : Lft (d.toCell D₀) (d.toParent '' C.U) (d.relative D₀ u) u (fullLift d.K d.w u d.g) (N64_2Fin.entered d C)
      (N56_9Fin.radialPath d.K d.w u d.g) (N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)) a P) :
    let Z' := geometricBanks d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)
    properShape d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) Z' ∧
      fullLift d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) = ((fullLift d.K d.w u d.g).part a 1).map (Qi P) ∧
      Z' = (Tb' (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a).projected (Qi P) ∧
      Z'.closed ⊆ closure half ∧ ∀ s, (Z' s).map P = (geometricBanks d.K d.w u d.g s).part 0 (bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s) :=
  S.pre.inner_banks h

end Sit

end IGBlueprint.Lib.N68_1Fin
