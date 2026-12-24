import IGBlueprint.Lib.N69_2FinPgmPrb
import IGBlueprint.Lib.N65_4FinT7

/-!
# Node 69.2, `PortGerm`: a walk which meets a boundary line goes on with it

**`probe_go`**: a walk `A` at a real point (`Spot`) and a boundary line `Y` of the same data, field and angle, which arrive together, go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open IGBlueprint.Lib.N65_4Fin (Spot Same twin_flow)

variable {k : ℝ} {C : Set Sample} {b : Steps} {φ r y₀ y : ℝ} {g : HField} {S A Y : Curve} {t v : ℝ} {σ : Side} {F : SphereMap}
  {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0}
variable {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ _i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}

/-- **The walk goes on with the line.** -/
theorem probe_go (hL : Loaded k C G Q E) (hb : b.valid) (hSp : Spot C k φ b g r S A σ t y)
    (hF : Flw k C b (lnT φ) y₀ g (Curve.const (realPt y₀)) Y 0 1 F q w l f θ X κ) (hv : v ∈ Ioo (0 : ℝ) 1) (hy : Y.run v = realPt y)
    (hσ : 0 < σ.sign * (y - y₀)) (hyc : y ∉ b.changes) (hm : Meet A Y t v) :
    Near b k φ σ y (fun v => -2 < v) ∧ Ahead A Y t v := by
  obtain ⟨m1, p, hp, m2, m3⟩ := hF.go hyc hb hv hy hσ
  have hv1 : v ∈ Ioc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  have harr := hF.arr hv1 hv.2
  refine ⟨m1, ?_⟩
  have hA := hSp.simple
  have hB := hF.simple
  have h1 := hSp.time.2.le
  have h2 := hv.2.le
  have hoff : Y.run v ∉ (Curve.const (realPt y₀)).trace := by
    rw [cst_trace, hy]
    intro h
    rw [N7_3Fin.realPt_inj h, sub_self, mul_zero] at hσ
    exact lt_irrefl _ hσ
  rcases hSp.go with ⟨l1, -⟩ | ⟨-, q, hq, l2, l3⟩
  · exact (near_absurd (fun v h1 h2 => absurd h1 (not_le.2 h2)) l1 m1).elim
  refine twin_flow (b := b) hF.hk.1 hL isOpen_univ (show Same univ g g from rfl) (mem_univ _) hA hB hSp.time hv (by rw [hSp.real]; exact hSp.off) hoff hm hSp.real hSp.side hσ
    hq hp fun a ha => ?_
  have same : (LandsAt A t ∨ LineAt A r t y) → (LandsAt Y v ∨ LineAt Y y₀ v y) →
      ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = Y.part e v ∧ (u = t ∧ e = v ∨ y ∉ b.changes) ∧
          Restart C k b g r S A σ u x q ∧ Restart C k b g y₀ (Curve.const (realPt y₀)) Y σ e x p := fun h1 h2 =>
    ⟨t, ⟨ha, le_rfl⟩, v, ⟨hv.1, le_rfl⟩, y, arc_point hm.run, Or.inl ⟨rfl, rfl⟩, l2 h1, m2 h2⟩
  rcases hSp.arr with hl | hl | hl
  · exact same (Or.inl hl) (Or.inl (lands_of_meet hA hB h1 h2 hm hl))
  · rcases harr with hl' | hl'
    · exact same (Or.inr hl) (Or.inl hl')
    · exact absurd (acc_symm hB hA h2 h1 hm.symm hl') (line_not_acc hA h1 hl)
  · obtain ⟨n1, a₁, ha₁, n2⟩ := l3 hl
    obtain ⟨-, b₁, hb₁, n4⟩ := m3 (acc_symm hA hB h1 h2 hm hl)
    obtain ⟨u, hu, e, he, hu0, he0, n5, hmm, hlu, hle, x, hx⟩ := acc_of_meet hA hB h1 h2 hm hl (max a a₁) (max_lt ha ha₁) b₁ hb₁
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, hu.2.le⟩, e, ⟨he0, he.2.le⟩, x, n5, Or.inr n1,
      n2 u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hlu x hx, n4 e he hle x (hmm.run ▸ hx)⟩

end IGBlueprint.Lib.N69_2Fin
