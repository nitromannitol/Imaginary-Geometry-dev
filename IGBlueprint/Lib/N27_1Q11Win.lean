import IGBlueprint.Lib.N27_1Q11Law
import IGBlueprint.Lib.N28_4FinWin
import IGBlueprint.Lib.N28_2FinAC

/-!
# Node 27.1, piece Q11: windows of a chart, and fields read in a chart

`exists_windows`: countably many windows `cw (s m)` exhaust the image of a chart. `win_back`: a window is the image of
its preimage. `move_sub`: moving and cutting a field. `pull_shift`: the field read in the chart, moved to the seed
and read back, is the field moved to the image of the seed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q11

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N28_4Fin (cw)
open IGBlueprint.Lib.N28_2Fin (moveField_apply bk bk_apply mass_bk around_maps)

/-! ### Windows -/

section Windows

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ}

/-- Windows of the countable family which exhaust the image `V` of a chart. -/
structure Win (U V : Window) (f g : ℂ → ℂ) (s : ℕ → Finset (ℕ × ℕ)) : Prop where
  zero : ∀ m, (0 : ℂ) ∈ points (cw (s m))
  conn : ∀ m, IsConnected (points (cw (s m)))
  succ : ∀ m, insideCompactly (cw (s m)) (cw (s (m + 1)))
  sub : ∀ m, insideCompactly (cw (s m)) V
  cover : ∀ K : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K → K ⊆ points U →
    ∃ m, K ⊆ points (win (g '' points (cw (s m))))

theorem exists_windows (c : Ch (points U) (points V) f g a) : ∃ s, Win U V f g s := by
  obtain ⟨W, hW⟩ := N25_1Fin.exists_wins (O := V) (z := 0) c.zV
  have hsub : ∀ k, closure (points (W k)) ⊆ points V := fun k w hw => by
    have := hW.sub k w hw
    rwa [add_zero] at this
  choose s h1 h2 h3 using fun k => N28_4Fin.exists_cw (hW.cpt k) (hW.conn k).closure (W (k + 1)).isOpen (hW.succ k)
  have hV : ∀ k, points (cw (s k)) ⊆ points V := fun k =>
    subset_closure.trans ((h3 k).trans (subset_closure.trans (hsub _)))
  refine ⟨s, fun m => h1 m (subset_closure (hW.zero m)), h2, fun m => ⟨N28_4Fin.compact_cw _, ?_⟩,
    fun m => ⟨N28_4Fin.compact_cw _, (h3 m).trans (subset_closure.trans (hsub _))⟩, fun K hK hKc h0 hKU => ?_⟩
  · exact (h3 m).trans (subset_closure.trans (h1 (m + 1)))
  · have hfc := c.fd.continuousOn.mono hKU
    obtain ⟨k, hk⟩ := hW.cover (f '' K) (hK.image_of_continuousOn hfc) (hKc.image _ hfc) ⟨0, h0, c.f0⟩ fun w hw => by
      rw [add_zero]; exact c.image_sub hKU hw
    refine ⟨k, fun z hz => ?_⟩
    rw [img_points c.symm (hV k)]
    exact ⟨f z, h1 k (subset_closure (hk ⟨z, hz, rfl⟩)), c.gf (hKU hz)⟩

/-- The image of the preimage of a window. -/
theorem win_back (c : Ch (points U) (points V) f g a) {W : Window} (hW : W ≤ V) :
    win (f '' points (win (g '' points W))) = W := by
  rw [img_points c.symm hW, c.symm.image_image (show points W ⊆ points V from hW)]
  exact TopologicalSpace.Opens.ext W.isOpen.interior_eq

end Windows

/-! ### Fields -/

section Fields

variable {U O O₀ : Window} {z : ℂ} {c : ℝ}

/-- Moving and cutting a field. -/
theorem move_sub (hO : O ≤ around U z) (h1 : ∀ w ∈ points O, w + z ∈ points O₀) (hO₀ : O₀ ≤ U) (h : Fld U) :
    restrictField O (moveField (around U z) z c h) = moveField O z c (restrictField O₀ h) := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply hO, moveField_apply around_maps, moveField_apply h1,
    N2_3R.restrictField_apply hO₀]
  have e1 : bk z around_maps (asTest (around U z) φ) = asTest U (bk z h1 φ) := DFunLike.ext _ _ fun w => by
    rw [bk_apply, N4_7.asTest_apply hO, N4_7.asTest_apply hO₀, bk_apply]
  have e2 : mass (asTest (around U z) φ : Test (around U z)) = mass φ := by
    unfold mass
    exact integral_congr_ae (ae_of_all _ fun w => N4_7.asTest_apply hO φ w)
  rw [e1, e2]

/-- **The field read in a chart, moved to the seed and read back.** -/
theorem pull_shift {A Q W : Window} {f g : ℂ → ℂ} {α a : ℂ → ℝ} {ζ z : ℂ} (hfd : DifferentiableOn ℂ f (points A))
    (hfi : InjOn f (points A)) (hfm : MapsTo f (points A) (points U)) (hα : ContinuousOn α (points A))
    (hQ : ∀ w ∈ points Q, w + ζ ∈ points A) (hgd : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points Q)) (hac : ContinuousOn a (points W))
    (ha : ∀ w ∈ points W, a w = -α (g w + ζ)) (hfg : ∀ w ∈ points W, f (g w + ζ) = w + z) (θ σ : ℝ) (u : Fld U) :
    pullAdd W g (fun w => -σ * a w) (moveField Q ζ 0 (coordField A f (fun w => α w - θ) σ u)) =
      moveField W z (θ * σ) u := by
  have ht : DifferentiableOn ℂ (fun w => w + ζ) (points Q) := (differentiable_id.add_const ζ).differentiableOn
  have hti : InjOn (fun w => w + ζ) (points Q) := fun _ _ _ _ h => add_left_injective ζ h
  have hb : ContinuousOn (fun w => -σ * (α w - θ)) (points A) := continuousOn_const.mul (hα.sub continuousOn_const)
  have hb' : ContinuousOn (fun w => -σ * (α (w + ζ) - θ) + 0) (points Q) :=
    (hb.comp (continuous_id.add continuous_const).continuousOn hQ).add continuousOn_const
  have e1 : moveField Q ζ 0 (coordField A f (fun w => α w - θ) σ u) =
      pullAdd Q (f ∘ fun w => w + ζ) (fun w => -σ * (α (w + ζ) - θ) + 0) u :=
    N4_6FieldCompose.pullAdd_comp hfd hfi hfm hb ht hti hQ continuousOn_const u
  rw [e1]
  refine (N4_6FieldCompose.pullAdd_comp (hfd.comp ht hQ) (hfi.comp hti hQ) (hfm.comp hQ) hb' hgd hgi hgm
    (continuousOn_const.mul hac) u).trans ?_
  refine N14_1.pullAdd_congrOn (fun w hw => hfg w hw) (fun w hw => ?_) u
  show -σ * (α (g w + ζ) - θ) + 0 + -σ * a w = θ * σ
  rw [ha w hw]; ring

end Fields

end IGBlueprint.Lib.N27_1Q11
