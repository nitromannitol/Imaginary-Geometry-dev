import IGBlueprint.Lib.N48_4FinFrn
import IGBlueprint.Lib.N48_4FinDkr
import IGBlueprint.Lib.N42_4FinCpt
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.S46DualData

/-!
# Node 48.4: the packed inward path

The strip path of the inverted ray is its packed inward path, and both have the same physical image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap

variable {x : PlaneRay} {S : ℝ → ℂ}

/-- The packed inward path is the strip path. -/
theorem packed_strip (x : PlaneRay) (j : ℤ) : (x.logInward j).packedPath = strip fun s => deck j (-x.tipLog s) := by
  refine N1_2.ofFun_congr fun t ht => ?_
  rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
  · rw [stp_zero]; simp
  · rw [stp_one]; simp
  · rw [stp_mid _ h]
    rw [ite_eq_right (not_le.2 h.1), ite_eq_left h.2]
    rfl

/-- The physical path of the strip. -/
theorem phys_cont (cS : Continuous S) (top : Tendsto (Complex.re ∘ S) atBot atTop) (bot : Tendsto (Complex.re ∘ S) atTop atBot) :
    ContinuousOn (fun t => expPacked (pt (stp S t))) (Icc 0 1) := by
  refine N42_4Fin.expPacked_cont.comp (stp_cont cS top bot) fun t ht => ?_
  rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
  · rw [stp_zero]; exact .inr (.inl rfl)
  · rw [stp_one]; exact .inr (.inr rfl)
  · rw [stp_mid _ h]; exact .inl (pk_mem _)

/-- **The physical image of the strip path is the inverted ray.** -/
theorem strip_phys (cx : Continuous x.tipLog) (lo : Tendsto (Complex.re ∘ x.tipLog) atBot atBot)
    (hi : Tendsto (Complex.re ∘ x.tipLog) atTop atTop) (hx : ∀ s, Complex.exp (x.tipLog s) = x.η s) (j : ℤ) {g : SphereMap} (hg : Continuous g) :
    (strip fun s => deck j (-x.tipLog s)).map (g ∘ expPacked) = x.path.map (g ∘ invert) := by
  set S : ℝ → ℂ := fun s => deck j (-x.tipLog s) with hS
  have hre : Complex.re ∘ S = fun s => -(x.tipLog s).re := funext fun s => by
    show (deck j (-x.tipLog s)).re = _
    rw [deck_reE, Complex.neg_re]
  have cS : Continuous S := (deck_cont j).comp cx.neg
  have top : Tendsto (Complex.re ∘ S) atBot atTop := by rw [hre]; exact tendsto_neg_atBot_atTop.comp lo
  have bot : Tendsto (Complex.re ∘ S) atTop atBot := by rw [hre]; exact tendsto_neg_atTop_atBot.comp hi
  have hE := phys_cont cS top bot
  have e1 : x.path = Curve.ofFun fun t => invert (expPacked (pt (stp S t))) := by
    refine N1_2.ofFun_congr fun t ht => ?_
    rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
    · rw [stp_zero, N42_4Fin.expPacked_one]; simp only [le_refl, ite_true]; rfl
    · rw [stp_one, N42_4Fin.expPacked_neg]
      show _ = if (0:ℂ) = 0 then pole else pt (0:ℂ)⁻¹
      simp
    · rw [stp_mid _ h, N34_5FinPrj.expPacked_pk]
      beta_reduce
      rw [ite_eq_right (not_le.2 h.1), ite_eq_left h.2]
      show _ = if Complex.exp (S (lt t)) = 0 then pole else pt (Complex.exp (S (lt t)))⁻¹
      rw [ite_eq_right (Complex.exp_ne_zero _), hS]
      beta_reduce
      rw [N29_1.exp_deck, Complex.exp_neg, inv_inv, hx]
      rfl
  have h1 : ContinuousOn (fun t => pt (stp S t)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (stp_cont cS top bot)
  have e2 : (strip S).map (g ∘ expPacked) = Curve.ofFun fun t => g (expPacked (pt (stp S t))) :=
    N62_7Fin.map_ofFun h1 (hg.comp_continuousOn hE)
  rw [e2, e1, N5_2.map_ofFun (F := fun t => invert (expPacked (pt (stp S t)))) (SphereTopology.continuous_invert.comp_continuousOn hE)
    (hg.comp SphereTopology.continuous_invert)]
  refine N1_2.ofFun_congr fun t ht => ?_
  show _ = g (invert (invert _))
  rw [SphereTopology.invert_invert]

end IGBlueprint.Lib.N48_4Fin
