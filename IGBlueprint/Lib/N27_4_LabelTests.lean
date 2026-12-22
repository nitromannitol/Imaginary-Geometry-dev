import IGBlueprint.Lib.N27_4_GateSupply
import IGBlueprint.Lib.N27_4_LabelLaunch
import IGBlueprint.Lib.N27_4_LabelRadius
import IGBlueprint.Lib.N27_4_RefCutData
import IGBlueprint.Lib.N27_4_SlotDefs

/-! The gate tests hold on almost every label (Node 27.4, card 209). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

structure RefCut.LabelCase {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
    (G : Set HField) (h : HField) (Q : Measure HField) : Prop where
  mem : h ∈ G
  stable : ∀ᵐ y ∂Q, y ∈ G ∧ z.f y = z.f h ∧ z.angle y = z.angle h
  left : LabelLaunch k 0 z.s z.A (z.A h) Q
  right : LabelLaunch k (-(e.sign * g.height k)) z.t z.B (z.B h) Q
  bx : SlotBoundary (z.A h) z.s (e.select g.y g.x) (z.f h) (z.angle h)
  byGate : SlotBoundary (z.B h) z.t (e.select g.x g.y) (z.f h) (z.angle h)
  comparison : ∃ ε > 0, ∀ δ ∈ Ioo 0 ε, ∀ p : CorridorNestSpec g δ,
    AEMeasurable (refVisible k e g p z.f z.angle) Q ∧
    Equivalent (Q.map (refVisible k e g p z.f z.angle)) (g.steps.law.map (restrictField p.obsWin))

theorem RefCut.centers {k : ℝ} {e : Side} {g : GatePair} (hg : g.ordered k e) :
    let d := e.sign * g.height k
    let c := e.select (-g.β * chi k) (-d - g.β * chi k)
    c + (e.select g.β g.α) * chi k = 0 ∧ c + (e.select g.α g.β) * chi k = -d ∧
      g.freeAt k (e.select g.y g.x) (e.select g.β g.α) ∧
      g.freeAt k (e.select g.x g.y) (e.select g.α g.β) := by
  have hr := shift_boundary_calibration hg
  have f1 := hg.1.2.2.1
  have f2 := hg.1.2.2.2
  cases e
  · intro d c
    obtain ⟨h1, h2⟩ := hr.2 rfl
    have h1' : c = -g.β * chi k := h1
    have h2' : d + c = -g.α * chi k := h2
    refine ⟨?_, ?_, f2, f1⟩
    · change c + g.β * chi k = 0
      linarith
    · change c + g.α * chi k = -d
      linarith
  · intro d c
    obtain ⟨h1, h2⟩ := hr.1 rfl
    have h1' : c = -g.α * chi k := h1
    have h2' : d + c = -g.β * chi k := h2
    refine ⟨?_, ?_, f1, f2⟩
    · change c + g.α * chi k = 0
      linarith
    · change c + g.β * chi k = -d
      linarith

theorem RefCut.label_tests {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
    (hk : flowing k) (hg : g.ordered k e) {G : Set HField} {L R : HField → Curve}
    (hc : z.Carrier G L R) {h : HField} {Q : Measure HField} (hl : z.LabelCase G h Q) :
    ∃ ε > 0, ∀ δ ∈ Ioo 0 ε, ∀ {p : CorridorNestSpec g δ} (b : z.Tests G L R p),
      (∀ᵐ y ∂Q, y ∈ b.E ∩ b.D) ∧ AEMeasurable (refVisible k e g p z.f z.angle) Q ∧
        g.steps.law.map (restrictField p.obsWin) ≪ Q.map (refVisible k e g p z.f z.angle) := by
  have h41 : N4_6.Launch41 k := (n4_1 k hk.1).1
  obtain ⟨c1, c2, c3, c4⟩ := RefCut.centers hg
  have hv := z.view hg hc hl.mem
  obtain ⟨iA, iB, -⟩ := hc.good h hl.mem
  have gA : ∀ᵐ y ∂Q, y ∈ G ∧ L y = (z.A y).liftedFuture z.s ∧ z.f y = z.f h ∧
      z.angle y = z.angle h :=
    hl.stable.mono fun y hy => ⟨hy.1, (hc.good y hy.1).2.2.2.2.1, hy.2.1, hy.2.2⟩
  have gB : ∀ᵐ y ∂Q, y ∈ G ∧ R y = (z.B y).liftedFuture z.t ∧ z.f y = z.f h ∧
      z.angle y = z.angle h :=
    hl.stable.mono fun y hy => ⟨hy.1, (hc.good y hy.1).2.2.2.2.2.1, hy.2.1, hy.2.2⟩
  obtain ⟨ε₁, h₁, H₁⟩ := label_radius hk.1 h41 hg.1.1 c3 c1 iA z.times.1 hl.left
    hv.diff hv.inj hv.lift hl.bx gA
  obtain ⟨ε₂, h₂, H₂⟩ := label_radius hk.1 h41 hg.1.1 c4 c2 iB z.times.2 hl.right
    hv.diff hv.inj hv.lift hl.byGate gB
  obtain ⟨ε₃, h₃, H₃⟩ := hl.comparison
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min h₁ (lt_min h₂ h₃), fun δ hδ p b => ?_⟩
  have d1 : δ ∈ Ioo 0 ε₁ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have d2 : δ ∈ Ioo 0 ε₂ :=
    ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have d3 : δ ∈ Ioo 0 ε₃ :=
    ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hT, hab⟩ := H₃ δ d3 p
  have hW : p.obsWin ≤ hWin := p.obsWin_sub_H
  have fx : p.nx.toNest.outer.flat ⊆ Ioo (-δ) δ := fun u hu => by
    have h5 : -(p.nx.m₃.δ : ℝ) ≤ u ∧ u ≤ (p.nx.m₃.δ : ℝ) := hu
    exact ⟨by linarith [p.hx_col, h5.1], by linarith [p.hx_col, h5.2]⟩
  have fy : p.ny.toNest.outer.flat ⊆ Ioo (-δ) δ := fun u hu => by
    have h5 : -(p.ny.m₃.δ : ℝ) ≤ u ∧ u ≤ (p.ny.m₃.δ : ℝ) := hu
    exact ⟨by linarith [p.hy_col, h5.1], by linarith [p.hy_col, h5.2]⟩
  have sx : (fun w : ℂ => w + (g.x : ℂ)) '' points p.nx.toNest.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]
    exact p.hsub_x
  have sy : (fun w : ℂ => w + (g.y : ℂ)) '' points p.ny.toNest.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]
    exact p.hsub_y
  have key : (∀ᵐ y ∂Q, y ∈ b.E) ∧ ∀ᵐ y ∂Q, y ∈ b.D := by
    have ex := b.ex
    have ey := b.ey
    cases e
    · exact ⟨H₂ δ d2 p.nx p.obsWin hW fx sx hT hab.1 b.X b.E b.mx b.ax b.lx ex,
        H₁ δ d1 p.ny p.obsWin hW fy sy hT hab.1 b.Y b.D b.my b.ay b.ly ey⟩
    · exact ⟨H₁ δ d1 p.nx p.obsWin hW fx sx hT hab.1 b.X b.E b.mx b.ax b.lx ex,
        H₂ δ d2 p.ny p.obsWin hW fy sy hT hab.1 b.Y b.D b.my b.ay b.ly ey⟩
  exact ⟨key.1.and key.2, hT, hab.2⟩

end IGBlueprint.Lib.N27_4
