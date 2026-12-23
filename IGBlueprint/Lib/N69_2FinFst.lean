import IGBlueprint.Lib.N69_2FinHit
import IGBlueprint.Lib.N67_1FinBeg
import IGBlueprint.Lib.N69_2FinAsm

/-!
# Node 69.2: the first landing of a lifted bank (deterministic)

`first_lift`: `c` is a simple curve in the closed half-plane from `0` to the pole, whose image under the outward cover meets the pole only at the end. If `c`
meets the frontier before its end, then the first time `t₀` at the frontier is the first time of the image at the real line, and `c.run t₀ = lapAt l`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N67_1Fin (Pic run_p1)

variable {u : ℂ} {c : Curve} {φ : ℝ → ℝ}

theorem frontier_iff {x : Sph} (hx : x ∈ closure half) : x ∈ frontier half ↔ x ∉ half := by
  rw [N36_2Fin.isOpen_half.frontier_eq]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem exists_lap {x : Sph} (hx : x ∈ frontier half) (h0 : x ≠ pt 0) : ∃ l : ℝ, x = lapAt l := by
  rcases N17_2Far.frontier_half_cases hx with rfl | ⟨r, rfl⟩
  · exact ⟨0, lap_zero.symm⟩
  · refine ⟨_, (N64_5Fin.lapAt_of hx ?_).symm⟩
    have hr : r ≠ 0 := fun e => h0 (by rw [e, Complex.ofReal_zero])
    show -1 / (fullTurn * r) ≠ 0
    exact div_ne_zero (by norm_num) (mul_ne_zero (by unfold fullTurn; positivity) hr)

theorem first_lift (hu : u ∈ H) (hc : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole) (hs : c.trace ⊆ closure half)
    (p : Pic (coverOut u) c φ) (sp : StrictMonoOn φ (Icc 0 1))
    (hn : (c.through (frontier half \ {pt 0})).finish ≠ pole) : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ l : ℝ, c.run t₀ = lapAt l ∧ (∀ r ∈ Ioo 0 t₀, c.run r ∈ half) ∧
      c.through (frontier half \ {pt 0}) = c.part 0 t₀ ∧ (c.map (coverOut u)).through (frontier half) = (c.part 0 t₀).map (coverOut u) ∧
      (c.map (coverOut u)).through (frontier half) = (c.map (coverOut u)).part 0 (φ t₀) := by
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have cl : ∀ r ∈ Icc (0 : ℝ) 1, c.run r ∈ closure half := fun r hr => hs (mem_image_of_mem _ hr)
  have nz : ∀ r ∈ Ioc (0 : ℝ) 1, c.run r ≠ pt 0 := N67_1Fin.ne_of_start hc h0
  set X := c.map (coverOut u) with hX
  have x1 : X.run 1 = pole := by rw [(N67_1Fin.map_ends p.cont).2, h1, N65_4Fin.out_pole hu]
  have x0 : X.run 0 ∈ half := by rw [(N67_1Fin.map_ends p.cont).1, h0, N67_1Fin.out_zero hu]; exact ⟨_, N67_1Fin.inv_uh hu, rfl⟩
  have off : ∀ {x : Sph}, x ∈ half → x ∉ frontier half := fun {x} h1 h2 => by
    rw [N36_2Fin.isOpen_half.frontier_eq] at h2; exact h2.2 h1
  -- the two first times
  have key : ∀ r ∈ Ioc (0 : ℝ) 1, X.run (φ r) ∈ frontier half ↔ c.run r ∈ frontier half := fun r hr => by
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
    rw [p.run r hr', frontier_iff (cl r hr'), frontier_iff (N59_2Fin.coverOut_half hu (cl r hr') (nz r hr)), N49_5Fin.cover_half hu (cl r hr') (nz r hr)]
  obtain ⟨f2, f1, -, f4⟩ := N47_4Fin.run_firstTime_mem (Y := X) (A := frontier half) isClosed_frontier I1 (by rw [x1]; exact N17_2Far.pole_mem_frontier)
  have hth : X.through (frontier half) = X.part 0 (X.firstTime (frontier half)) := rfl
  set τ := X.firstTime (frontier half) with hτ
  obtain ⟨t₀, ht₀, e⟩ := p.surj le_rfl zero_le_one le_rfl (x := τ) (by rw [p.zero, p.one]; exact f1)
  have h0' : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun e0 => off x0 (by rw [← p.zero, e0, e]; exact f2)
  have hfr : c.run t₀ ∈ frontier half := (key t₀ ⟨h0', ht₀.2⟩).1 (e ▸ f2)
  have hbef : ∀ r ∈ Ioo 0 t₀, c.run r ∉ frontier half := fun r hr h2 => by
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans ht₀.2⟩
    exact absurd (f4 _ (p.mem hr1) ((key r ⟨hr.1, hr1.2⟩).2 h2)) (not_le.2 (e ▸ sp hr1 ht₀ hr.2))
  have hft : c.firstTime (frontier half \ {pt 0}) = t₀ := by
    refine le_antisymm (csInf_le ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩ (Or.inr ⟨ht₀, hfr, nz t₀ ⟨h0', ht₀.2⟩⟩)) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    rintro x (rfl | ⟨hx, h2, h3⟩)
    · exact ht₀.2
    · by_contra h4
      rcases hx.1.eq_or_lt with h5 | h5
      · exact h3 (by rw [← h5]; exact h0)
      · exact hbef x ⟨h5, not_le.1 h4⟩ h2
  have hS : c.through (frontier half \ {pt 0}) = c.part 0 t₀ := by unfold Curve.through; rw [hft]
  have h1' : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun e0 => hn (by
    rw [hS]; show (c.part 0 t₀).run 1 = _; rw [run_p1, e0]; exact h1)
  have hl : ∃ l : ℝ, c.run t₀ = lapAt l := exists_lap hfr (nz t₀ ⟨h0', ht₀.2⟩)
  obtain ⟨l, hl⟩ := hl
  refine ⟨t₀, ⟨h0', h1'⟩, l, hl, fun r hr => ?_, hS, ?_, ?_⟩
  · have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans ht₀.2⟩
    by_contra h2
    exact hbef r hr ((frontier_iff (cl r hr1)).2 h2)
  · rw [hth, ← e]
    have := p.part 0 t₀ le_rfl ht₀.1 ht₀.2
    rwa [p.zero] at this
  · rw [hth, e]

end IGBlueprint.Lib.N69_2Fin
