import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.PrintedP5Carry
import IGBlueprint.Lib.N28_4FinDimD
import IGBlueprint.Lib.N53_3FinKnB

/-!
# IG IV, Theorem 1.7, last part: the dimension of the line (piece A9)

`dimH_continuation`: almost surely every continuation has a trace of Hausdorff dimension at
most `1 + κ/8`. The backgrounds are those of `Bgd`: the ones which fit `p`, and the whole plane modulo `2πχ`.
The null set is the same for all continuations. It is not asked that `exp u` lies in the domain.

`dimH_offLine` is what piece A6 asks for and is derived here: at every size the stopped line has dimension smaller
than `7/4`. If the line never has the size `s`, `offTime` is `0` and the stopped line is its start.

The trace is `range a.pos`, the points which the line visits. Nothing is said about its closure, so limit points at the
end of a whole line (at the boundary of the domain, or at the last point) are not covered.

Proof: every disk away from `0` carries a good plane field (`Bgd.lift` with `ae_gst`), and there every continuation
is locally a piece of a ray from a version of the plane graph with thin rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N53_3Fin

/-- **A9.** Every continuation has dimension at most `1 + κ/8`. -/
theorem dimH_continuation {b : Background} {p : Seed} (hb : Bgd b p) (hp : p.good) (hk : p.q < 4)
    (u : ℂ) (v : ℝ) :
    ∀ᵐ f ∂b.law, ∀ a : OffRay, a.continuation p u v f →
      dimH (range a.pos) ≤ ENNReal.ofReal (1 + p.q / 8) := by
  have hf := flowing_of hp hk
  obtain ⟨hG, ⟨F₀, hF₀⟩, -⟩ := graph28_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hf
  obtain ⟨F, hF, hd⟩ := thin_version hf hF₀
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  filter_upwards [hb.lift hp hf (ae_gst hf hG hF (v / (sd p.q).σ) (Complex.exp u))] with f g1 a ha
  have gh : Gh hf hG F (v / (sd p.q).σ) (Complex.exp u) f := fun L hL =>
    (g1 L hL).imp fun g hg => ⟨hg.1.1, hg.2⟩
  refine dim_local (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨L, g', j, s, s', -, -, -, -, -, -, -, ε, hε, σ, -, hσ⟩ :=
      fl_of_cont (div_mul_cancel₀ v hσ) gh ha ht
    refine ⟨Icc (t - ε) (t + ε), Icc_mem_nhds (by linarith) (by linarith),
      (dimH_mono ?_).trans (dim_ln hd (v / (sd p.q).σ) (rs j) g')⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨σ x, hσ.pos x hx⟩
  · show Complex.exp _ = Complex.exp _
    rw [ha.1.2.1 t ht, ha.1.2.1 0 le_rfl]

/-- The line stopped at any size has dimension smaller than `7/4`. -/
theorem dimH_offLine {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    {u : ℂ} {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F) :
    ∀ᵐ f ∂b.law, dimH (range (F f).pos) ≤ ENNReal.ofReal (1 + p.q / 8) ∧
      ∀ s : ℝ, dimH (offSet (offStopped (F f) s)) < ENNReal.ofReal (7 / 4 : ℝ) := by
  filter_upwards [dimH_continuation (hb.imp_left And.left) hp hk u v, hF.2] with f h1 h2
  have h3 := h1 (F f) h2.1
  refine ⟨h3, fun s => ((dimH_mono ?_).trans h3).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith))⟩
  have e : (offStopped (F f) s).finiteTrace = (F f).u '' Icc 0 (offTime (F f) s) := by
    unfold Curve.finiteTrace offStopped
    rw [N46_1.trace_liftedPart (F f) h2.1.1.1 (offTime_nonneg (F f) s)]
    exact preimage_image_eq _ (OnePoint.coe_injective)
  unfold offSet
  rw [e]
  rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩
  exact ⟨t, rfl⟩

end IGBlueprint.PrintedP5

#print axioms IGBlueprint.PrintedP5.dimH_continuation
#print axioms IGBlueprint.PrintedP5.dimH_offLine
