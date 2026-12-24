import IGBlueprint.Lib.N79_1DlpInv
import IGBlueprint.Lib.N79_1DlsFib
import IGBlueprint.Lib.N79_1SndGraphBack
import IGBlueprint.Lib.N79_1SndRayCarried

/-!
# Node 79.1, change of coordinates in a pocket: the reading map of a grown cut

`rdg_of`: the reading map of a grown cut has the properties which `N79_1DlpInv.inverse` asks, with the translates of the grown piece as the set `Z`.
`turn_of`: the argument of its derivative.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Lib.N79_1RingEdge

variable {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

/-- The translates of the grown piece. -/
def Zt (A : Curve) (T : ℝ) : Set ℂ := {z | ∃ u ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, value ((A.part 0 T).run u) + n * τ = z}

theorem rdg_of (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) : Rdg J.modulus I.modulus Φ Φc (Zt A T) := by
  have RD := read_facts I J Φ g.markI g.markJ g.outer g.reads.1 g.reads.2.1
  have sI := strip_facts I g.markI
  have sJ := strip_facts J g.markJ
  have hm : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨-, -, -, -, hre, -, -, htr, -, -⟩ := line_facts I J A T g.markI g.line g.time g.stub
  refine ⟨hm, RD.differentiableOn, RD.injOn, fun w hw => (g.reads.2.1 w hw).1, hc.cont, hc.eq, fun w hw => hc.edge w hw,
    hc.near, ?_, fun w hw => N79_1Dls.base_on g hc hw, ?_⟩
  · rintro w hw ⟨u, hu, n, e⟩
    have h1 : J.logPoint w ∈ J.stub.trace := by
      rw [htr]
      refine Or.inr ⟨u, hu, ?_⟩
      show I.logPoint _ = _
      rw [← (g.reads.2.1 w hw).2, ← e, sI.per]
    exact (sJ.mem w hw).2 fun h3 => connectedComponentIn_subset _ _ h3 h1
  · intro y y' hy
    refine Root79Back.not_const g hc (z := fun s : ℝ => (s : ℂ) * Complex.I) hy (by fun_prop) ?_ ?_
    · intro a _ b _ e
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero e)
    · intro s _
      show ((s : ℂ) * Complex.I).re ∈ Ico 0 J.modulus
      rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]; exact ⟨le_rfl, hm⟩

theorem lifting_of (g : Grown I J A T Φ) : Carried.Lifting I J Φ := ⟨g.reads.1, g.reads.2.1, g.reads.2.2.1⟩

/-- The argument of the derivative of the reading map. -/
theorem turn_of (g : Grown I J A T Φ) :
    Lift (Sr J.modulus) Φ (fun w => J.diskTurn w - I.diskTurn (Φ w)) ∧
      Tendsto (fun w => J.diskTurn w - I.diskTurn (Φ w)) (𝓝[Sr J.modulus] (J.modulus : ℂ)) (𝓝 0) := by
  have RD := read_facts I J Φ g.markI g.markJ g.outer g.reads.1 g.reads.2.1
  obtain ⟨-, -, -, hIL, hI0, -, -⟩ := IGBlueprint.QLines.cut_lift g.markI
  obtain ⟨-, -, -, hJL, hJ0, -, -⟩ := IGBlueprint.QLines.cut_lift g.markJ
  have hm : MapsTo Φ J.openStrip I.openStrip := fun w hw => (g.reads.2.1 w hw).1
  refine ⟨⟨hJL.1.sub (hIL.1.comp g.reads.1 hm), Carried.turn_read g.markI g.markJ g.outer (lifting_of g) RD.differentiableOn⟩, ?_⟩
  have h2 : Tendsto (fun w => I.diskTurn (Φ w)) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) :=
    Tendsto.comp hI0 (tendsto_nhdsWithin_iff.2 ⟨(lifting_of g).2.2, eventually_nhdsWithin_of_forall hm⟩)
  have h3 := hJ0.sub h2
  rw [sub_zero] at h3
  exact h3

end IGBlueprint.Lib.N79_1Dlp
