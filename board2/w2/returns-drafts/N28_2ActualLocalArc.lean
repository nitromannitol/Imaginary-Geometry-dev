import IGBlueprint.Lib.N28_2ActualLogLine
import IGBlueprint.Lib.N28_2MaximalGeometry

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Every actual live visit of a consistent geometric maximal ray
has the exact local-arc property, including its normalized secants
at a physical return and the prescribed deck index. -/
theorem localArc_of_live_exit {V : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ : ℝ} (j : ℤ)
    (hE : Exhausts (around V z) (exhauster (around V z)))
    (hc : Ray.consistent (exhauster (around V z)) γ)
    (hg : ∀ n, (γ n).geometricTo (Ray.endTime (around V z) γ n))
    (hl : ∀ n, (γ n).simpleLiftTo (Ray.endTime (around V z) γ n))
    {t : ℝ} (ht : Ray.live (around V z) γ t) : (Passage.fromRay V z γ p θ j).localArc t := by
  let U := around V z
  let a := Passage.logLine U γ p θ j
  have hI : IsOpen a.I := isOpen_live_clock hE hc hg
  have haC : ContinuousOn a.pos a.I :=
    (by unfold deck; fun_prop : Continuous (deck j)).comp_continuousOn
      (continuousOn_logPath_live hE hc hg hl)
  have haI : InjOn a.pos a.I := by
    intro s hs t ht he
    apply injOn_logPath_live hE hc hg hl hs ht
    exact add_right_cancel he
  have hdown : ∀ s ∈ a.I, Iic s ⊆ a.I := by
    intro s hs t ht
    obtain ⟨n,hn⟩ := hs
    exact ⟨n,ht.trans hn⟩
  have haL : Tendsto (Complex.re ∘ a.pos) atBot atBot := by
    have he : Complex.re ∘ a.pos = Complex.re ∘ Ray.logPath U γ := by
      funext t
      simp [a,Passage.logLine,deck]
    rw [he]
    exact logPath_re_atBot hE hc hg hl
  have hS := (logSecants_spec_on_initial hI hdown ⟨t,ht⟩ haC haI haL).1
  exact project_localArc_of_initial_secants hI haC haI hS z ht

/-- All live visits of a genuine proper reference sampler have local
arcs simultaneously, with no restriction on the chosen index. -/
theorem ae_maximal_localArc {p : Seed} {V : Window} {z : ℂ} {m : ℂ → ℝ}
    (hp : p.good) (hk : p.q < 4) (hU : properData (around V z) m) (θ : ℝ) :
    ∀ᵐ x ∂maximal p (around V z) m, ∀ j : ℤ, ∀ t,
      Ray.live (around V z) x.1 t → (Passage.fromRay V z x.1 p θ j).localArc t := by
  have hE : Exhausts (around V z) (exhauster (around V z)) :=
    Classical.epsilon_spec (n22_1 p (around V z) m hp hU).2.1
  filter_upwards [ae_maximal_geometry hp hk hU] with x hx
  intro j t ht
  exact localArc_of_live_exit j hE hx.1 (fun n => (hx.2 n).1) (fun n => (hx.2 n).2.2.1) ht

end IGBlueprint.Lib.N28_2
