import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.Lib.N27_4_FixedComparison
import IGBlueprint.Lib.N27_4_JointSet
import IGBlueprint.Lib.N27_4_JointView

/-! Comparison of the joint chart with the gate (Node 27.4, card 201). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def GateLimit (g : GatePair) (k x c : ℝ) (m : ℂ → ℝ) (f : ℂ → ℂ) (α : ℂ → ℝ) : Prop :=
  ∃ ε > 0, ∀ t ∈ Ioo (x-ε) (x+ε),
    Tendsto (fun z => m (f z) + c - chi k * α z - (g.steps.word k 0 0).mean k z)
      (𝓝[H] (t : ℂ)) (𝓝 0)

theorem joint_compare {k c : ℝ} (hk : flowing k) {g : GatePair} (hg : g.valid k)
    {a b : Stage} {s t : ℝ≥0} {x y : ℝ} {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hj : JointView a b s t x y f α) {U : Window} (hu : points U = H \ jointSet a b s t)
    {m : ℂ → ℝ} (hm : Harmonic (points U) m) {Q : Measure HField}
    (hq : Q.map (restrictField U) = gffLaw U m)
    (hx : GateLimit g k g.x c m f α) (hy : GateLimit g k g.y c m f α) :
    ∃ ε > 0, ∀ δ ∈ Ioo 0 ε, ∀ p : CorridorNestSpec g δ, ∀ T : HField → Fld p.obsWin,
      (∀ᵐ h ∂Q, T h = coordField p.obsWin f α (chi k) (shift h c)) →
      AEMeasurable T Q ∧ Equivalent (Q.map T) (g.steps.law.map (restrictField p.obsWin)) := by
  obtain ⟨ε₁, h₁, H₁⟩ := hx
  obtain ⟨ε₂, h₂, H₂⟩ := hy
  refine ⟨min ε₁ ε₂, lt_min h₁ h₂, fun δ hδ p T hT => ?_⟩
  have l1 : δ ≤ ε₁ := hδ.2.le.trans (min_le_left _ _)
  have l2 : δ ≤ ε₂ := hδ.2.le.trans (min_le_right _ _)
  have hUH : points U ⊆ H := by
    rw [hu]
    exact diff_subset
  have hmaps : MapsTo f H (points U) := fun w hw => by
    rw [hu]
    refine ⟨(hj.left hw).1, ?_⟩
    rintro (h3 | h3)
    · exact (hj.left hw).2 (inter_subset_fillH ⟨(hj.left hw).1, h3⟩)
    · exact (hj.right hw).2 (inter_subset_fillH ⟨(hj.left hw).1, h3⟩)
  have hgreen : Greenian U := by
    refine ⟨⟨f Complex.I, hmaps ?_⟩, LQGMetric.zbAdmissible_of_subset_H hUH⟩
    change 0 < Complex.I.im
    rw [Complex.I_im]
    exact one_pos
  have hout : p.b.outerSet g.x g.y ⊆ H := p.b.outerSet_subset_H p.hb
  have hzero : ∀ t : ℝ, Tendsto (fun z => m (f z) - m (f z)) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t => by
    simp only [sub_self]
    exact tendsto_const_nhds
  obtain ⟨hfit, hmat⟩ := bridgeCorridor_fits_and_matched (M_u := m) (M_x := m) (M_y := m)
    (c_shift := c) (k := k) hg.2.1 hδ.1 p.hb hgreen (hj.diff.mono hout) (hj.inj.mono hout)
    (fun w hw => hmaps (hout hw)) ⟨hj.lift.1.mono hout, fun w hw => hj.lift.2 w (hout hw)⟩
    (fun t _ K hK hc => hj.proper t K (by rw [← hu]; exact hK) hc)
    (fun t _ => hzero t) (fun t _ => hzero t)
    (fun t ht => H₁ t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => H₂ t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hobs : (⟨p.b.obsSet g.x g.y, p.b.isOpen_obsSet g.x g.y⟩ : Window) = p.obsWin :=
    TopologicalSpace.Opens.ext p.obsWin_points.symm
  have hC : p.b.toCorridor g.x g.y f α =
      (⟨⟨p.b.outerSet g.x g.y, p.b.isOpen_outerSet g.x g.y⟩, p.obsWin, g.x, g.y, f, α⟩ : Corridor) :=
    congrArg (fun W : Window =>
      (⟨⟨p.b.outerSet g.x g.y, p.b.isOpen_outerSet g.x g.y⟩, W, g.x, g.y, f, α⟩ : Corridor)) hobs
  rw [hC] at hfit hmat
  exact fixed_comparison hk hg.1 hUH hm hfit hmat hq hT

end IGBlueprint.Lib.N27_4
