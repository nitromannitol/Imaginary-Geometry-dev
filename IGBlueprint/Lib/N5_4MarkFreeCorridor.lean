import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N7_1Heights

/-! The real contacts of the Jordan corridor can be made mark-free
apart from the launch, with the receiving contacts lying in the
specified reading interval. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N5_4

theorem exists_markFree_corridor {w : Word} {J : Set ℝ} {r x : ℝ}
    (hJ : OpenReading w .right J r) (hmarks : Disjoint J w.marks) (hx : x ∈ J)
    {c : Curve} {T : Region} (hc : Crosscut half c) (h0 : c.start = pt 0)
    (h1 : c.finish = realPt x) (hT : IsOpen T) (ht : c.trace ⊆ T) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      g (-1) = 0 ∧ g 1 = (x : ℂ) ∧ pt '' (g '' closedBall 0 1) ⊆ T ∧
      IsOpen (g '' ball 0 1) ∧ g '' ball 0 1 ⊆ H ∧
      (∀ t : ℝ, (t : ℂ) ∈ g '' closedBall 0 1 →
        (t = 0 ∨ t ∉ w.marks) ∧ (|t| < x/3 ∨ t ∈ J ∧ 2*x/3 < t)) ∧
      (∀ u ∈ ({0,x} : Set ℝ), ∃ δ > 0, ball (u : ℂ) δ ∩ H ⊆ g '' ball 0 1) ∧
      g '' ball 0 1 = jordanIn (g '' sphere 0 1) := by
  have hxpos : 0 < x := by simpa [Side.ray,Side.sign] using hJ.2.2.1 hx
  let K := w.marks \ {0}
  have hK : IsClosed K := ((N7_1H.finite_marks w).subset sdiff_subset).isClosed
  let O₀ : Set ℂ := Complex.re ⁻¹' (Kᶜ ∩ Ioo (-x/3) (x/3))
  let O₁ : Set ℂ := Complex.re ⁻¹' (J ∩ Ioi (2*x/3))
  have hO₀ : IsOpen O₀ := (hK.isOpen_compl.inter isOpen_Ioo).preimage Complex.continuous_re
  have hO₁ : IsOpen O₁ := (hJ.1.inter isOpen_Ioi).preimage Complex.continuous_re
  have ha : (0 : ℂ) ∈ O₀ := by
    change (0:ℝ) ∉ K ∧ (0:ℝ) ∈ Ioo (-x/3) (x/3)
    refine ⟨fun h => h.2 rfl,⟨by linarith,by linarith⟩⟩
  have hb : (x : ℂ) ∈ O₁ := by
    change (x : ℂ).re ∈ J ∩ Ioi (2*x/3)
    rw [Complex.ofReal_re]
    exact ⟨hx,by change 2*x/3 < x; linarith⟩
  obtain ⟨g,hgc,hgi,hg0,hg1,hgT,hgo,hgH,hgR,hgC,hgj⟩ :=
    actual_crosscut_corridor hc h0 h1 hxpos.ne' hT ht hO₀ hO₁ ha hb
  refine ⟨g,hgc,hgi,hg0,hg1,hgT,hgo,hgH,?_,hgC,hgj⟩
  intro t ht
  rcases hgR ⟨ht,⟨t,mem_univ _,rfl⟩⟩ with h | h
  · have ht' : t ∉ K ∧ t ∈ Ioo (-x/3) (x/3) := by simpa [O₀] using h
    refine ⟨?_,Or.inl (abs_lt.2 (by constructor <;> linarith [ht'.2.1,ht'.2.2]))⟩
    by_cases he : t = 0
    · exact Or.inl he
    · exact Or.inr fun hm => ht'.1 ⟨hm,he⟩
  · have ht' : t ∈ J ∧ 2*x/3 < t := by simpa [O₁] using h
    exact ⟨Or.inr (fun hm => Set.disjoint_left.1 hmarks ht'.1 hm),Or.inr ht'⟩

end IGBlueprint.Lib.N5_4
