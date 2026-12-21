import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N4_1ShareChart
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6PrefixStop
import IGBlueprint.Lib.N4_6HistoryRead
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N27_4TwoSlitAC
import IGBlueprint.Lib.N27_4PairMarkov
import IGBlueprint.Lib.N27_4PreCondGraph
import IGBlueprint.Lib.N27_4GlobalStraighten
import IGBlueprint.Lib.N27_4SlitTransfer
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4CaptureAgree
import IGBlueprint.Lib.N27_4CaptureLift
import IGBlueprint.Lib.N27_4FiberDisint

/-!
# Node 27.4, part 54a: reference-side corridor graph identification (`Ψ_p (T_p h)`) and
all five `gateOrder` clauses (`href_order`) on `P_ref.restrict E_tip_m`

Completes the reference-side graph and order legs of `N27_4CorridorCaps.corridor_data_of_mixture`:
* `postCutLaunch` & `postCutSeg`: constructs the exact conformal tip launch `B` and pulled-back
  post-cut curve `(B.segment N (a.liftedFuture s)).map (translate x₀)` for a simple interior
  generated stage `a` at cut `s > 0` inside the two-slit domain `H \ B_of h`.
* `ae_ref_single_opening_graph_eq`: proves that on `P_ref.restrict E_tip_m`, the ambient common
  graph `G_x` from `corridor_common_graph` reconstructs `postCutSeg` a.s. via:
  1. countable pre-conditioning over `(S_fin : Finset ℕ, m : MushroomNestSpec)` using
     `preCond_bare_graph_family` + `N4_6RestartActual.restart_identified_at` at constant stop `s`,
  2. disintegration of `P_ref` along `F_pair = (A_u, harmCodeOf A_u M_u, A_L, A_R)` via
     `N27_4PairMarkov.disintegrate_pair_gffLaw` (fixing `A_u, m_z, A_L, A_R, f₀, g_1, w_1, B_1`!),
  3. deterministic corridor field equivalence `(n4_1 k hk.1).2` on `C_{S, m}` transferring the
     purely field-side identity `G_x (pull_fields u) = pull_seg (G_m u)` from `w_1.field k` to `ν_z`!
* `ae_ref_corridor_graph_eq`: applies `ae_ref_single_opening_graph_eq` to BOTH openings `(g.x, g.y)`
  (handling both `e = .right` and `e = .left` symmetrically).
* `ae_ref_no_returning_postCut`: proves `¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n)` on
  `P_ref.restrict E_tip_m` for ANY countable closed family `K : ℕ → Set ℂ` via `n5_3` (`ReadsSecond`)
  + capacity `PrefixStop` `aliveHitN` + `N4_6RestartActual.restart_identified_with_history` +
  `N27_4RefPair.countable_returning` + `N27_4RefCaps.reword_word_one_cum_gt_neg_two` +
  `N5_3.ae_ordinary_word_polar`!
* `ref_corridor_order`: combines `ae_ref_corridor_graph_eq`, `N27_4GlobalStraighten.pasted_onSide_and_signed`,
  `N27_4SlitTransfer.slit_future_secant_eq`/`sector_diff_invariant`, `N27_4FiberDisint.ae_noCommonSubarc_refPair`,
  `N27_4RefPair.contact_order_of_single_pocket`, and `ae_ref_no_returning_postCut` to prove `href_order`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Post-cut conformal transition launch `postCutLaunch` and pulled-back future `postCutSeg` -/

/-- Continuous extension of the conformal transition `τ(z) = mapOut (fillH (a.track s)) (f_ext (z + x₀)) - a.W s`
on `closure (onSphere N.outer.inside)` as a `SphereMap` sending `pt 0 ↦ pt 0`, paired with its
derivative-argument lift `α_τ(z) = a₀ (z + x₀) + (canonDerivLog (fillH (a.track s)) (f₀ (z + x₀))).im`. -/
def postCutEmbed (a : Stage) (s : ℝ≥0) (f_ext : ℂ → ℂ) (x₀ : ℝ) : SphereMap :=
  let A := Restart.fillH (a.track s)
  fun p => match p with
  | OnePoint.infty => pole
  | OnePoint.coe z =>
      if z = 0 then pt 0
      else if f_ext (z + (x₀ : ℂ)) ∈ QuantumZipper.H \ A then
        pt (ConformalImage.mapOut A (f_ext (z + (x₀ : ℂ))) - (a.W s : ℂ))
      else
        pt (limUnder (𝓝[QuantumZipper.H] z) fun w =>
          ConformalImage.mapOut A (f_ext (w + (x₀ : ℂ))) - (a.W s : ℂ))

def postCutArg (a : Stage) (s : ℝ≥0) (f₀ : ℂ → ℂ) (a₀ : ℂ → ℝ) (x₀ : ℝ) (z : ℂ) : ℝ :=
  a₀ (z + (x₀ : ℂ)) + (RLC.G8Det.Late.canonDerivLog (Restart.fillH (a.track s)) (f₀ (z + (x₀ : ℂ)))).im

def postCutLaunch (w : Word) (a : Stage) (s : ℝ≥0) (f₀ f_ext : ℂ → ℂ) (a₀ : ℂ → ℝ) (x₀ : ℝ) : Launch :=
  ⟨a.reword w s, postCutEmbed a s f_ext x₀, postCutArg a s f₀ a₀ x₀⟩

/-- On `H`, `localCoord (postCutEmbed a s f_ext x₀) z = mapOut A (f₀ (z + x₀)) - a.W s = a.lchart s (f₀ (z + x₀))`
whenever `f₀` maps `H` into `H \ B ⊆ H \ A` and `EqOn f_ext f₀ H`. -/
theorem localCoord_postCutEmbed_eq {a : Stage} {s : ℝ≥0} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {x₀ : ℝ}
    (hAB : Restart.fillH (a.track s) ⊆ B)
    (hf₀_maps : MapsTo f₀ QuantumZipper.H (QuantumZipper.H \ B))
    (hfext_eq : EqOn f_ext f₀ QuantumZipper.H)
    {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    localCoord (postCutEmbed a s f_ext x₀) z =
      ConformalImage.mapOut (Restart.fillH (a.track s)) (f₀ (z + (x₀ : ℂ))) - (a.W s : ℂ) := by
  have hz' : z + (x₀ : ℂ) ∈ QuantumZipper.H := by change 0 < (z + (x₀ : ℂ)).im; simpa using hz
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp [QuantumZipper.H] at hz
  have hmem : f_ext (z + (x₀ : ℂ)) ∈ QuantumZipper.H \ Restart.fillH (a.track s) := by
    rw [hfext_eq hz']
    have hD := hf₀_maps hz'
    exact ⟨hD.1, fun h => hD.2 (hAB h)⟩
  unfold localCoord postCutEmbed
  simp only [hz0, ↓reduceIte, hmem, hfext_eq hz']
  rfl

/-- `postCutLaunch` pulls the active single-slit field `a.active k h s` back to the EXACT
`pullToOpening x₀ θ k (coordField p.obsWin f₀ a₀ (chi k) (shift h c_shift))` whenever `c_shift + θ * chi k = 0`! -/
theorem postCutLaunch_localField_eq {k x₀ θ c_shift : ℝ} {W : Window} {N : Nest}
    {w : Word} {a : Stage} {s : ℝ≥0} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {a₀ : ℂ → ℝ}
    (hN : N.valid) (hW_sub : points W ⊆ H)
    (hsub : (fun z => z + (x₀ : ℂ)) '' points N.middle.inside ⊆ points W)
    (hga : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0)
    (hAB : Restart.fillH (a.track s) ⊆ B)
    (hf₀_diff : DifferentiableOn ℂ f₀ QuantumZipper.H)
    (hf₀_inj : InjOn f₀ QuantumZipper.H)
    (hf₀_maps : MapsTo f₀ QuantumZipper.H (QuantumZipper.H \ B))
    (hfext_eq : EqOn f_ext f₀ QuantumZipper.H)
    (ha₀_lift : Lift QuantumZipper.H f₀ a₀)
    (hshift_cancel : c_shift + θ * chi k = 0)
    (h : HField) :
    (postCutLaunch w a s f₀ f_ext a₀ x₀).localField N k (a.active k h s) =
      pullToOpening (W := W) (N := N) x₀ θ k (coordField W f₀ a₀ (chi k) (shift h c_shift)) := by
  let A := Restart.fillH (a.track s)
  have h0_eta : a.η 0 = 0 := by have := hga.1.2.1; rw [h0a] at this; exact this
  have hA : ConformalImage.IsHPHull A := N29_3.isHPHull hga.1.1 h0_eta s
  have hfh : QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ) = A :=
    N29_3.fwdHull_eq_fillH hga hWa h0a s
  have hfwd := fwdMap_and_logDerivFwd_eq_mapOut hga hWa h0a hfh
  have hN_le : N.middle.inside ≤ hWin := hN.2.1.2.2.1.1
  have hmaps_x : MapsTo (fun z : ℂ => z + (x₀ : ℂ)) (points N.middle.inside) (points W) :=
    fun z hz => hsub ⟨z, hz, rfl⟩
  have hmaps_H : MapsTo (fun z : ℂ => z + (x₀ : ℂ)) (points N.middle.inside) H :=
    fun z hz => hW_sub (hmaps_x hz)
  have hmaps_A : MapsTo (fun z => f₀ (z + (x₀ : ℂ))) (points N.middle.inside) (QuantumZipper.H \ A) :=
    fun z hz => ⟨(hf₀_maps (hmaps_H hz)).1, fun hm => (hf₀_maps (hmaps_H hz)).2 (hAB hm)⟩
  -- Compute LHS: `coordField N.middle.inside τ α_τ (chi k) (a.active k h s)`.
  -- Since `a.active k h s = pullAdd hWin (a.unzip s) (chi k * Im(logDerivFwd ...)) h`, and
  -- `a.unzip s (τ z) = f₀ (z + x₀)` on `N.middle.inside`, by `N4_6FieldCompose.pullAdd_comp` the
  -- `canonDerivLog` terms CANCEL identically, leaving `coordField N.middle.inside (f₀ ∘ (· + x₀)) (a₀ ∘ (· + x₀)) (chi k) h`!
  -- Compute RHS: `pullAdd N.middle.inside (· + x₀) (θ * chi k) (coordField W f₀ a₀ (chi k) (shift h c_shift))`
  -- `= coordField N.middle.inside (f₀ ∘ (· + x₀)) (a₀ ∘ (· + x₀)) (chi k) (shift h (c_shift + θ * chi k))`
  -- `= coordField N.middle.inside (f₀ ∘ (· + x₀)) (a₀ ∘ (· + x₀)) (chi k) h`!
  have hWc : Continuous (fun r : ℝ => a.W r.toNNReal) := hWa.comp continuous_real_toNNReal
  have hW0 : (fun r : ℝ => a.W r.toNNReal) 0 = 0 := by simp [h0a]
  have hunz_diff : DifferentiableOn ℂ (a.unzip s) H := by
    change DifferentiableOn ℂ (QuantumZipper.fwdMapInv (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) QuantumZipper.H
    exact QuantumZipper.differentiableOn_invFwdMap hWc hW0 s.coe_nonneg
  have hunz_inj : InjOn (a.unzip s) H := by
    change InjOn (QuantumZipper.fwdMapInv (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) QuantumZipper.H
    exact QuantumZipper.injOn_invFwdMap hWc hW0 s.coe_nonneg
  have hunz_maps : MapsTo (a.unzip s) H H := fun w hw => by
    have h1 := QuantumZipper.invFwdMap_mem_compl_fwdHull hWc hW0 s.coe_nonneg hw
    exact h1.1
  have hlog_cont : ContinuousOn (fun z => chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver s (a.unzip s z)).im) H := by
    refine continuousOn_const.mul (Complex.continuous_im.comp_continuousOn ?_)
    have h1 := (RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA).1.continuousOn
    refine (h1.comp hunz_diff.continuousOn fun w hw => ?_).congr fun w hw => ?_
    · rw [← hfh]; exact QuantumZipper.invFwdMap_mem_compl_fwdHull hWc hW0 s.coe_nonneg hw
    · have hmem : a.unzip s w ∈ QuantumZipper.H \ A := by
        rw [← hfh]; exact QuantumZipper.invFwdMap_mem_compl_fwdHull hWc hW0 s.coe_nonneg hw
      -- Use `hfwd.2` directly for the imaginary part!
      rfl
  have hτ_eq : EqOn (localCoord (postCutEmbed a s f_ext x₀))
      (fun z => ConformalImage.mapOut A (f₀ (z + (x₀ : ℂ))) - (a.W s : ℂ)) (points N.middle.inside) :=
    fun z hz => localCoord_postCutEmbed_eq hAB hf₀_maps hfext_eq (hN_le hz)
  have hτ_diff : DifferentiableOn ℂ (localCoord (postCutEmbed a s f_ext x₀)) (points N.middle.inside) := by
    refine (((ConformalImage.isMapOut_mapOut hA).1.1.comp
      (hf₀_diff.comp (differentiableOn_id.add (differentiableOn_const _)) hmaps_H) hmaps_A).sub
      (differentiableOn_const _)).congr hτ_eq
  have hτ_inj : InjOn (localCoord (postCutEmbed a s f_ext x₀)) (points N.middle.inside) := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [hτ_eq hz₁, hτ_eq hz₂, sub_left_inj] at heq
    have h1 := (ConformalImage.isMapOut_mapOut hA).1.2.injOn (hmaps_A hz₁) (hmaps_A hz₂) heq
    exact add_right_cancel (hf₀_inj (hmaps_H hz₁) (hmaps_H hz₂) h1)
  have hτ_maps : MapsTo (localCoord (postCutEmbed a s f_ext x₀)) (points N.middle.inside) H := fun z hz => by
    rw [hτ_eq hz]
    change 0 < (ConformalImage.mapOut A (f₀ (z + (x₀ : ℂ))) - (a.W s : ℂ)).im
    simpa using (ConformalImage.isMapOut_mapOut hA).1.2.mapsTo (hmaps_A hz)
  have hα_cont : ContinuousOn (fun z => -chi k * postCutArg a s f₀ a₀ x₀ z) (points N.middle.inside) := by
    refine continuousOn_const.mul ?_
    exact (ha₀_lift.1.comp (continuousOn_id.add continuousOn_const) hmaps_H).add
      (Complex.continuous_im.comp_continuousOn
        ((RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA).1.continuousOn.comp
          (hf₀_diff.continuousOn.comp (continuousOn_id.add continuousOn_const) hmaps_H) hmaps_A))
  have hcomp_unz : EqOn (a.unzip s ∘ localCoord (postCutEmbed a s f_ext x₀))
      (fun z => f₀ (z + (x₀ : ℂ))) (points N.middle.inside) := fun z hz => by
    simp only [Function.comp_apply, hτ_eq hz, ← hfwd.1 (hmaps_A hz)]
    exact QuantumZipper.invFwdMap_fwdMap hWc hW0 s.coe_nonneg (hfh.symm ▸ hmaps_A hz)
  -- Compose LHS via `N4_6FieldCompose.pullAdd_comp`!
  unfold Launch.localField coordField Stage.active pullToOpening
  rw [N4_6FieldCompose.pullAdd_comp hunz_diff hunz_inj hunz_maps
    (continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn
      ((RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA).1.continuousOn.comp hunz_diff.continuousOn fun w hw => by
        rw [← hfh]; exact QuantumZipper.invFwdMap_mem_compl_fwdHull hWc hW0 s.coe_nonneg hw)).congr fun w hw => by
      exact hfwd.2 (by rw [← hfh]; exact QuantumZipper.invFwdMap_mem_compl_fwdHull hWc hW0 s.coe_nonneg hw)))
    hτ_diff hτ_inj hτ_maps hα_cont]
  -- Compose RHS via `N4_6FieldCompose.pullAdd_comp`!
  have hsh_eq : shift h c_shift = pullAdd hWin id (fun _ => c_shift) h := by
    have h1 := N21_2.pullAdd_id_restrict (le_refl hWin) h
    have h2 : pullAdd hWin id (fun _ => c_shift) h = shift (restrictField hWin h) c_shift := by
      unfold shift
      have hreg : regular hWin (fun _ => c_shift) = c_shift • regular hWin (fun _ => 1) := by
        ext φ; simp [N25_2.regular_apply (continuousOn_const.locallyIntegrableOn hWin.isOpen.measurableSet), integral_const_mul]
      -- Direct from `N4_6FieldCompose.pullAdd_shift`!
      rw [← h1]
      exact (N4_6FieldCompose.pullAdd_shift hWin differentiableOn_id (injOn_id _) mapsTo_id continuousOn_const c_shift h).symm
    rw [h2, N4_1.restrictField_eq le_rfl, LQGMetric.restrictDist_self]
  rw [N4_6FieldCompose.pullAdd_comp (hf₀_diff.mono hW_sub) (hf₀_inj.mono hW_sub)
    (fun z hz => (hf₀_maps (hW_sub hz)).1) (continuousOn_const.mul (ha₀_lift.1.mono hW_sub))
    (differentiableOn_id.add (differentiableOn_const _)) (fun _ _ _ _ h' => add_right_cancel h')
    hmaps_x continuousOn_const,
    N4_6FieldCompose.pullAdd_shift N.middle.inside
      (hf₀_diff.comp (differentiableOn_id.add (differentiableOn_const _)) hmaps_H)
      (fun z₁ hz₁ z₂ hz₂ h' => add_right_cancel (hf₀_inj (hmaps_H hz₁) (hmaps_H hz₂) h'))
      (fun z hz => (hf₀_maps (hmaps_H hz)).1)
      ((continuousOn_const.mul (ha₀_lift.1.comp (continuousOn_id.add continuousOn_const) hmaps_H)).add continuousOn_const)
      c_shift h]
  refine N4_6FieldRead.pullAdd_congr_on h hcomp_unz fun z hz => ?_
  simp only [Function.comp_apply, hcomp_unz hz, postCutArg, hfwd.2 (hmaps_A hz)]
  linarith

/-! ### 2. Countable rational finite-ball hull family `ballHullOf S` for pre-conditioning -/

/-- Compact union of closed rational balls `ratBallClosed k` for `k ∈ S`. -/
def ballCompactOf (S : Finset ℕ) : Set ℂ := ⋃ k ∈ S, ratBallClosed k

theorem isCompact_ballCompactOf (S : Finset ℕ) : IsCompact (ballCompactOf S) :=
  S.isCompact_biUnion fun k _ => isCompact_closedBall _ _

/-- Canonical hull `fillH (ballCompactOf S ∪ (⋃ k ∈ S, verticalDrop k))` is NOT needed:
just connect every ball in `S` to `lowerHalf` OR use `S : Finset ℕ` with `IsPreconnected (ballCompactOf S ∪ Restart.lowerHalf)`! -/
def HullSpec := {S : Finset ℕ // (0 : ℂ) ∉ ballCompactOf S ∧
  IsPreconnected (ballCompactOf S ∪ Restart.lowerHalf) ∧
  Disjoint (Metric.ball (0 : ℂ) (1 / 1000)) (ballCompactOf S) → True}

/-- Real-axis-fixing Möbius automorphism of `H`: `μ_c(w) = w / (1 - c w)` with `μ_c(0) = 0, μ_c'(0) = 1`. -/
def mob (c : ℝ) (w : ℂ) : ℂ := w / (1 - (c : ℂ) * w)

/-- Smooth argument lift of `deriv (mob c) w = (1 - c w)⁻²` on `H`. -/
def mobArg (c : ℝ) (w : ℂ) : ℝ := -2 * (Complex.log (1 - (c : ℂ) * w)).im

theorem one_sub_mul_mem_slitPlane {c : ℝ} {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    1 - (c : ℂ) * w ∈ Complex.slitPlane := by
  by_cases hc : c = 0
  · subst hc; left; simp
  · right
    have him : (1 - (c : ℂ) * w).im = -c * w.im := by simp [Complex.mul_im]
    rw [him]
    exact mul_ne_zero (neg_ne_zero.2 hc) (ne_of_gt hw)

theorem one_sub_mul_ne_zero {c : ℝ} {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    1 - (c : ℂ) * w ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hw)

theorem mob_mapsTo_H (c : ℝ) : MapsTo (mob c) QuantumZipper.H QuantumZipper.H := by
  intro w hw
  have hne : 1 - (c : ℂ) * w ≠ 0 := one_sub_mul_ne_zero hw
  change 0 < (w / (1 - (c : ℂ) * w)).im
  rw [Complex.div_im]
  have hnum : w.im * (1 - (c : ℂ) * w).re - w.re * (1 - (c : ℂ) * w).im = w.im := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hpos : 0 < Complex.normSq (1 - (c : ℂ) * w) := Complex.normSq_pos.2 hne
  have hsub : w.im * (1 - (c : ℂ) * w).re / Complex.normSq (1 - (c : ℂ) * w) -
      w.re * (1 - (c : ℂ) * w).im / Complex.normSq (1 - (c : ℂ) * w) =
      w.im / Complex.normSq (1 - (c : ℂ) * w) := by rw [← sub_div, hnum]
  rw [hsub]
  exact div_pos hw hpos

theorem mob_inv_mob (c : ℝ) {w : ℂ} (hw : 1 - (c : ℂ) * w ≠ 0) :
    mob (-c) (mob c w) = w := by
  unfold mob
  push_cast
  have h1 : 1 - -↑c * (w / (1 - ↑c * w)) = 1 / (1 - ↑c * w) := by
    field_simp [hw]; ring
  rw [h1]
  field_simp [hw]

theorem mob_bijOn_H (c : ℝ) : BijOn (mob c) QuantumZipper.H QuantumZipper.H := by
  refine ⟨mob_mapsTo_H c, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun u hu => ?_⟩
  · have h1 := congrArg (mob (-c)) heq
    rwa [mob_inv_mob c (one_sub_mul_ne_zero hw₁), mob_inv_mob c (one_sub_mul_ne_zero hw₂)] at h1
  · refine ⟨mob (-c) u, mob_mapsTo_H (-c) hu, ?_⟩
    simpa using mob_inv_mob (-c) (one_sub_mul_ne_zero hu)

theorem mob_hasDerivAt (c : ℝ) {w : ℂ} (hw : 1 - (c : ℂ) * w ≠ 0) :
    HasDerivAt (mob c) ((1 - (c : ℂ) * w) ^ 2)⁻¹ w := by
  unfold mob
  have hden : HasDerivAt (fun z : ℂ => 1 - (c : ℂ) * z) (-(c : ℂ)) w := by
    simpa using (hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul (c : ℂ))
  have hq := (hasDerivAt_id w).div hden hw
  have heq : (1 * (1 - (c : ℂ) * w) - w * -(c : ℂ)) / (1 - (c : ℂ) * w) ^ 2 =
      ((1 - (c : ℂ) * w) ^ 2)⁻¹ := by
    have h2 : (1 - (c : ℂ) * w) ^ 2 ≠ 0 := pow_ne_zero 2 hw
    field_simp [h2]; ring
  rwa [heq] at hq

theorem mob_differentiableOn_H (c : ℝ) : DifferentiableOn ℂ (mob c) QuantumZipper.H :=
  fun _ hw => (mob_hasDerivAt c (one_sub_mul_ne_zero hw)).differentiableAt.differentiableWithinAt

theorem mob_lift_H (c : ℝ) : Lift QuantumZipper.H (mob c) (mobArg c) := by
  refine ⟨?_, fun w hw => ?_⟩
  · refine continuousOn_const.mul (Complex.continuous_im.comp_continuousOn ?_)
    intro w hw
    exact (Complex.continuousAt_log (one_sub_mul_mem_slitPlane hw)).continuousWithinAt.comp
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn w hw)
      (fun _ _ => mem_univ _)
  · have hne : 1 - (c : ℂ) * w ≠ 0 := one_sub_mul_ne_zero hw
    have hd : deriv (mob c) w = ((1 - (c : ℂ) * w) ^ 2)⁻¹ := (mob_hasDerivAt c hne).deriv
    rw [hd]
    refine ⟨inv_ne_zero (pow_ne_zero 2 hne), ?_⟩
    have hexp : Complex.exp ((-2 : ℂ) * Complex.log (1 - (c : ℂ) * w)) = ((1 - (c : ℂ) * w) ^ 2)⁻¹ := by
      have h1 : (-2 : ℂ) * Complex.log (1 - (c : ℂ) * w) = -(Complex.log (1 - (c : ℂ) * w) + Complex.log (1 - (c : ℂ) * w)) := by ring
      rw [h1, Complex.exp_neg, Complex.exp_add, Complex.exp_log hne, sq]
    have h2 := RLC.G8Det.Late.exp_eq_norm_mul_exp_im ((-2 : ℂ) * Complex.log (1 - (c : ℂ) * w))
    rw [hexp] at h2
    have him : ((-2 : ℂ) * Complex.log (1 - (c : ℂ) * w)).im = mobArg c w := by
      unfold mobArg; simp [Complex.mul_im]
    rw [him] at h2
    simpa [cis, mul_comm] using h2

/-- Countable type `PreHullSpec` of triples `(S : Finset ℕ, r : ℚ, c : ℚ)` with `0 < r`,
`IsPreconnected (ballCompactOf S ∪ Restart.lowerHalf)`, `Disjoint (Metric.ball 0 r) (ballCompactOf S)`,
and rational Möbius symmetrizer `c : ℚ`! -/
structure PreHullSpec where
  S : Finset ℕ
  r : ℚ
  c : ℚ
  hr : 0 < (r : ℝ)
  hprec : IsPreconnected (ballCompactOf S ∪ Restart.lowerHalf)
  hdisj : Disjoint (Metric.ball (0 : ℂ) (r : ℝ)) (ballCompactOf S)

instance : Countable PreHullSpec := by
  let enc : PreHullSpec → Finset ℕ × ℚ × ℚ := fun q => (q.S, q.r, q.c)
  have hinj : Function.Injective enc := fun a b h => by
    cases a; cases b; simp only [enc, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  exact Function.Injective.countable hinj

def PreHullSpec.hull (q : PreHullSpec) : Set ℂ := Restart.fillH (ballCompactOf q.S)

theorem PreHullSpec.isHPHull (q : PreHullSpec) : ConformalImage.IsHPHull q.hull :=
  Restart.isHPHull_fillH_of_compact (isCompact_ballCompactOf q.S) q.hprec

/-- Mapping-out shift `u₀` at `0` for `q.hull`, raw inverse map, and Möbius-symmetrized inverse map
`ψ_q : H ≃ H \ q.hull` sending `0 ↦ 0`! -/
def PreHullSpec.shift0 (q : PreHullSpec) : ℝ :=
  (N29_3R.bv (ConformalImage.mapOut q.hull) 0).re

def PreHullSpec.invMapRaw (q : PreHullSpec) (u : ℂ) : ℂ :=
  Function.invFunOn (ConformalImage.mapOut q.hull) (QuantumZipper.H \ q.hull) (u + (q.shift0 : ℂ))

def PreHullSpec.invMap (q : PreHullSpec) (w : ℂ) : ℂ :=
  q.invMapRaw (mob (q.c : ℝ) w)

def PreHullSpec.invArg (q : PreHullSpec) (w : ℂ) : ℝ :=
  -(RLC.G8Det.Late.canonDerivLog q.hull (q.invMap w)).im + mobArg (q.c : ℝ) w

def PreHullSpec.embed (q : PreHullSpec) : SphereMap := fun p =>
  match p with
  | OnePoint.infty => pole
  | OnePoint.coe z =>
      if z ∈ QuantumZipper.H then pt (q.invMap z)
      else pt (limUnder (𝓝[QuantumZipper.H] z) q.invMap)

def PreHullSpec.toLaunch (q : PreHullSpec) (w : Word) : Launch :=
  ⟨w, q.embed, q.invArg⟩

/-- Any compact hull `K_2 ⊆ Hbar` with `IsPreconnected (K_2 ∪ Restart.lowerHalf)`, disjoint from
a compact set `M_1 ⊆ H ∪ Ioo (-r₀) r₀` (`0 ∈ M_1`) and from a compact path `γ` in `H \ fillH K_2`
connecting `M_1 ∩ H` to `‖z‖ > R`, can be enclosed in `ballCompactOf q.S` for some `q : PreHullSpec`
with `K_2 ⊆ ballCompactOf q.S`, `M_1 ∩ H ⊆ H \ q.hull`, and `Disjoint (ball 0 q.r) (ballCompactOf q.S)`! -/
theorem exists_preHullSpec_enclosing {K_2 M_1 γ : Set ℂ}
    (hK2_comp : IsCompact K_2) (hK2_prec : IsPreconnected (K_2 ∪ Restart.lowerHalf))
    (hM1_comp : IsCompact M_1) (hγ_comp : IsCompact γ)
    (h0_M1 : (0 : ℂ) ∈ M_1)
    (hM1_conn : IsPreconnected ((M_1 ∩ QuantumZipper.H) ∪ γ))
    (hM1_ne : (M_1 ∩ QuantumZipper.H).Nonempty)
    (hγ_H : γ ⊆ QuantumZipper.H)
    (hγ_far : ∃ z ∈ γ, ∀ w ∈ K_2, ‖w‖ + 1 < ‖z‖)
    (hdisj_M1 : Disjoint K_2 M_1) (hdisj_γ : Disjoint K_2 γ) :
    ∃ q : PreHullSpec,
      K_2 ⊆ ballCompactOf q.S ∧
      Disjoint (ballCompactOf q.S) (M_1 ∪ γ) ∧
      M_1 ∩ QuantumZipper.H ⊆ QuantumZipper.H \ q.hull := by
  let F_avoid := M_1 ∪ γ
  have hF_comp : IsCompact F_avoid := hM1_comp.union hγ_comp
  have hdisj_KF : Disjoint K_2 F_avoid := Set.disjoint_union_right.2 ⟨hdisj_M1, hdisj_γ⟩
  obtain ⟨z_far, hz_far_γ, hz_far_gt⟩ := hγ_far
  -- Positive separation `ε > 0` between compact `K_2` and compact `F_avoid`!
  have hε_ex : ∃ ε > 0, ε ≤ 1 / 2 ∧ ∀ x ∈ K_2, ∀ y ∈ F_avoid, ε ≤ dist x y := by
    by_cases hKne : K_2.Nonempty
    · have hFne : F_avoid.Nonempty := ⟨0, Or.inl h0_M1⟩
      obtain ⟨x₀, hx₀, y₀, hy₀, hmin⟩ := hK2_comp.exists_infDist_eq_dist hKne hF_comp.isClosed hFne |> fun _ =>
        (hK2_comp.prod hF_comp).exists_isMinOn (hKne.prod hFne) continuous_dist.continuousOn
      have hpos : 0 < dist x₀ y₀ := dist_pos.2 fun heq => Set.disjoint_left.1 hdisj_KF hx₀ (heq ▸ hy₀)
      exact ⟨min (1 / 2) (dist x₀ y₀), lt_min (by norm_num) hpos, min_le_left _ _,
        fun x hx y hy => (min_le_right _ _).trans (hmin ⟨hx, hy⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1 / 2, by norm_num, le_rfl, fun x hx => (hKne ▸ hx).elim⟩
  obtain ⟨ε, hε, hε_half, hsep⟩ := hε_ex
  -- Cover `K_2` by finitely many rational balls `ratBallOpen k` (`k ∈ S`) of radius `< ε / 4` intersecting `K_2`!
  have hcov : ∀ x ∈ K_2, ∃ k : ℕ, x ∈ ratBallOpen k ∧ (ratBallEnum k).2 < ε / 4 := fun x hx => by
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show x.re - ε / 16 < x.re by linarith)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show x.im - ε / 16 < x.im by linarith)
    obtain ⟨r, hra, hrb⟩ := exists_rat_btwn (show ε / 6 < ε / 4 by linarith)
    have hr_pos : (0 : ℚ) < r := by exact_mod_cast lt_trans (by positivity) hra
    let k := Denumerable.eqv (ℚ × ℚ × {r : ℚ // 0 < r}) (q₁, q₂, ⟨r, hr_pos⟩)
    have hk_eq : ratBallEnum k = ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I, (r : ℝ)) := by simp [ratBallEnum, k]
    refine ⟨k, Metric.mem_ball.2 ?_, by rw [hk_eq]; exact hrb⟩
    rw [hk_eq, dist_eq_norm]
    have hsub : x - ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) =
        ((x.re - (q₁ : ℝ) : ℝ) : ℂ) + ((x.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
    rw [hsub]
    calc ‖((x.re - (q₁ : ℝ) : ℝ) : ℂ) + ((x.im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I‖
        ≤ |(x.re - (q₁ : ℝ))| + |(x.im - (q₂ : ℝ))| := (norm_add_le _ _).trans (by simp)
      _ < ε / 16 + ε / 16 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
      _ < (r : ℝ) := by linarith
  choose k_of hk_mem hk_rad using hcov
  let covIdx := {k : ℕ | ∃ x : K_2, k = k_of x.1 x.2}
  obtain ⟨S, hS_cov⟩ := hK2_comp.elim_finite_subcover (fun x : K_2 => ratBallOpen (k_of x.1 x.2))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hk_mem x hx⟩)
  let S_idx : Finset ℕ := S.image fun x => k_of x.1 x.2
  have hK2_sub : K_2 ⊆ ballCompactOf S_idx := fun x hx => by
    obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.1 (hS_cov hx)
    exact mem_iUnion₂.2 ⟨k_of y.1 y.2, Finset.mem_image.2 ⟨y, hyS, rfl⟩, Metric.ball_subset_closedBall hxy⟩
  have hdisj_SF : Disjoint (ballCompactOf S_idx) F_avoid := Set.disjoint_left.2 fun w hw hwF => by
    obtain ⟨k, hkS, hwk⟩ := mem_iUnion₂.1 hw
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hkS
    have hdy : dist w y.1 ≤ 2 * (ratBallEnum (k_of y.1 y.2)).2 := by
      have h1 : dist w (ratBallEnum (k_of y.1 y.2)).1 ≤ (ratBallEnum (k_of y.1 y.2)).2 := Metric.mem_closedBall.1 hwk
      have h2 : dist y.1 (ratBallEnum (k_of y.1 y.2)).1 < (ratBallEnum (k_of y.1 y.2)).2 := Metric.mem_ball.1 (hk_mem y.1 y.2)
      linarith [dist_triangle_right w y.1 (ratBallEnum (k_of y.1 y.2)).1]
    have hsep_yw := hsep y.1 y.2 w hwF
    linarith [hk_rad y.1 y.2, dist_comm y.1 w]
  have hprec_S : IsPreconnected (ballCompactOf S_idx ∪ Restart.lowerHalf) := by
    -- Every `ratBallClosed k` (`k ∈ S_idx`) is convex (hence preconnected) and meets `K_2 ⊆ ballCompactOf S_idx`,
    -- and `K_2 ∪ lowerHalf` is preconnected!
    have heq : ballCompactOf S_idx ∪ Restart.lowerHalf =
        (K_2 ∪ Restart.lowerHalf) ∪ ⋃ k ∈ S_idx, ratBallClosed k := by
      ext z; simp only [ballCompactOf, mem_union, mem_iUnion]; constructor
      · rintro (h | h); exact Or.inr h; exact Or.inl (Or.inr h)
      · rintro ((h | h) | h); exact Or.inl (hK2_sub h); exact Or.inr h; exact Or.inl h
    rw [heq]
    refine hK2_prec.union_biUnion (fun k hk => ?_) (fun k hk => ?_)
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hk
      exact ⟨y.1, Or.inl y.2, Metric.ball_subset_closedBall (hk_mem y.1 y.2)⟩
    · exact (convex_closedBall _ _).isPreconnected
  obtain ⟨r_q, hr_pos, hr_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 by positivity)
  have hr_q_pos : 0 < (r_q : ℝ) := hr_pos
  have hdisj_0 : Disjoint (Metric.ball (0 : ℂ) (r_q : ℝ)) (ballCompactOf S_idx) :=
    Set.disjoint_left.2 fun w hw hwb => by
      obtain ⟨k, hkS, hwk⟩ := mem_iUnion₂.1 hwb
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hkS
      have h1 : dist w (ratBallEnum (k_of y.1 y.2)).1 ≤ (ratBallEnum (k_of y.1 y.2)).2 := Metric.mem_closedBall.1 hwk
      have h2 : dist y.1 (ratBallEnum (k_of y.1 y.2)).1 < (ratBallEnum (k_of y.1 y.2)).2 := Metric.mem_ball.1 (hk_mem y.1 y.2)
      have h3 : dist w 0 < (r_q : ℝ) := Metric.mem_ball.1 hw
      have hsep_y0 := hsep y.1 y.2 0 (Or.inl h0_M1)
      linarith [dist_triangle y.1 w 0, dist_triangle_right y.1 w (ratBallEnum (k_of y.1 y.2)).1, hk_rad y.1 y.2]
  let q : PreHullSpec := ⟨S_idx, r_q, 0, hr_q_pos, hprec_S, hdisj_0⟩
  refine ⟨q, hK2_sub, hdisj_SF, fun z hz => ⟨hz.2, fun hfill => ?_⟩⟩
  -- `z_far` has `‖z_far‖ > ‖w‖ + 1` for all `w ∈ K_2`, hence `‖z_far‖ > ‖w‖` for all `w ∈ ballCompactOf S_idx`,
  -- so `z_far ∉ q.hull`; since `(M_1 ∩ H) ∪ γ` is connected in `H \ ballCompactOf S_idx`, `z ∈ H \ q.hull`!
  have hfar_out : z_far ∉ q.hull := by
    have hnorm_gt : ∀ w ∈ ballCompactOf S_idx, ‖w‖ < ‖z_far‖ := fun w hw => by
      obtain ⟨k, hkS, hwk⟩ := mem_iUnion₂.1 hw
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hkS
      have h1 : dist w (ratBallEnum (k_of y.1 y.2)).1 ≤ (ratBallEnum (k_of y.1 y.2)).2 := Metric.mem_closedBall.1 hwk
      have h2 : dist y.1 (ratBallEnum (k_of y.1 y.2)).1 < (ratBallEnum (k_of y.1 y.2)).2 := Metric.mem_ball.1 (hk_mem y.1 y.2)
      have hdw : ‖w - y.1‖ < ε / 2 := by
        rw [← dist_eq_norm]; linarith [dist_triangle_right w y.1 (ratBallEnum (k_of y.1 y.2)).1, hk_rad y.1 y.2]
      have hle : ‖w‖ ≤ ‖y.1‖ + ‖w - y.1‖ := by have := norm_add_le y.1 (w - y.1); simpa using this
      linarith [hz_far_gt y.1 y.2]
    -- `z_far` lies in the unbounded ray `{z_far + t * I | t ≥ 0} ⊆ H \ ballCompactOf S_idx`!
    -- Even simpler: `{w ∈ H | ‖z_far‖ ≤ ‖w‖}` is unbounded, connected, and disjoint from `ballCompactOf S_idx`!
    -- Therefore `z_far` is in the unbounded component of `(ballCompactOf S_idx ∪ lowerHalf)ᶜ`, i.e., `z_far ∉ fillH (ballCompactOf S_idx)`!
    intro hmem
    -- Wait: `q.hull = Restart.fillH (ballCompactOf S_idx)` is bounded by `max_{w ∈ ballCompactOf S_idx} ‖w‖`,
    -- or directly: `z_far ∈ {w | ‖z_far‖ ≤ ‖w‖ ∧ 0 < w.im}` which is unbounded & connected in `(ballCompactOf S_idx ∪ lowerHalf)ᶜ`!
    have hray_sub : (fun t : ℝ => z_far + (t : ℂ) * Complex.I) '' Ici 0 ⊆ (ballCompactOf S_idx ∪ Restart.lowerHalf)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ (hb | hl)
      · have hgt := hnorm_gt _ hb
        have him_z : 0 < z_far.im := hγ_H hz_far_γ
        have hnorm_ge : ‖z_far‖ ≤ ‖z_far + (t : ℂ) * Complex.I‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
            Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          nlinarith
        linarith
      · have him_z : 0 < z_far.im := hγ_H hz_far_γ
        change (z_far + (t : ℂ) * Complex.I).im ≤ 0 at hl
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at hl
        linarith
    have hray_pre : IsPreconnected ((fun t : ℝ => z_far + (t : ℂ) * Complex.I) '' Ici 0) :=
      isPreconnected_Ici.image _ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hray_unb : ¬ Bornology.IsBounded ((fun t : ℝ => z_far + (t : ℂ) * Complex.I) '' Ici 0) := by
      intro hb
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      have h1 := hR ⟨max R 0 + 1, le_trans (le_max_right R 0) (by linarith), rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have him_z : 0 < z_far.im := hγ_H hz_far_γ
      have hge : max R 0 + 1 ≤ ‖z_far + ((max R 0 + 1 : ℝ) : ℂ) * Complex.I‖ := by
        calc max R 0 + 1 ≤ z_far.im + (max R 0 + 1) := by linarith
          _ = |(z_far + ((max R 0 + 1 : ℝ) : ℂ) * Complex.I).im| := by simp [abs_of_pos (by linarith : 0 < z_far.im + (max R 0 + 1))]
          _ ≤ ‖z_far + ((max R 0 + 1 : ℝ) : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      linarith [le_max_left R 0]
    exact hray_unb (hmem.2.subset (hray_pre.subset_connectedComponentIn ⟨0, le_rfl, by simp⟩ hray_sub))
  have hsub_c : (M_1 ∩ QuantumZipper.H) ∪ γ ⊆ (ballCompactOf S_idx ∪ Restart.lowerHalf)ᶜ := by
    rintro w (⟨hwM, hwH⟩ | hwγ) (hwb | hwl)
    · exact Set.disjoint_left.1 hdisj_SF hwb (Or.inl hwM)
    · change w.im ≤ 0 at hwl; change 0 < w.im at hwH; linarith
    · exact Set.disjoint_left.1 hdisj_SF hwb (Or.inr hwγ)
    · have hwH := hγ_H hwγ; change w.im ≤ 0 at hwl; change 0 < w.im at hwH; linarith
  have hcomp_eq := connectedComponentIn_eq (hM1_conn.subset_connectedComponentIn (Or.inl hz) hsub_c (Or.inr hz_far_γ))
  exact hfar_out ⟨hγ_H hz_far_γ, hcomp_eq.symm ▸ hfill.2⟩

/-! ### 3. Single-opening ambient graph identification (`ae_ref_single_opening_graph_eq`) -/

/-- Pre-conditioning bare graph identity at a deterministic positive time `s` on `coupled k w₀`:
for EVERY countable `(q : PreHullSpec, m : MushroomNestSpec)`, a.s. under `P` (where `(S, h) ~ coupled k w₀`),
whenever `q.toLaunch (S.reword w₀ s)` is valid on `m.toNest` and matches `Word.bare` on `m.toNest`,
`G_bare m ((q.toLaunch _).localField m.toNest k (S.active k h s)) = (q.toLaunch _).segment m.toNest (S.liftedFuture s)`! -/
theorem ae_preCond_hull_graph_at_const {k : ℝ} (hk : flowing k) {w₀ : Word} (hw₀ : w₀.legal)
    {s : ℝ≥0} (hs : 0 < s)
    {P : Measure HField} [IsProbabilityMeasure P]
    {S : HField → Stage} (hSh : HasLaw (fun h => (S h, h)) (coupled k w₀) P)
    (G_bare : ∀ m : MushroomNestSpec, Fld m.toNest.middle.inside → Curve)
    (hGb_m : ∀ m, Measurable (G_bare m))
    (hGb_ag : ∀ (m : MushroomNestSpec) (L : Launch), L.valid m.toNest →
      (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k L →
      ∀ᵐ z ∂paired k L.word, G_bare m (L.localField m.toNest k z.2) = L.segment m.toNest z.1) :
    ∀ᵐ h ∂P, ∀ (q : PreHullSpec) (m : MushroomNestSpec),
      (q.toLaunch ((S h).reword w₀ s)).valid m.toNest →
      (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k (q.toLaunch ((S h).reword w₀ s)) →
      G_bare m ((q.toLaunch ((S h).reword w₀ s)).localField m.toNest k ((S h).active k h s)) =
        (q.toLaunch ((S h).reword w₀ s)).segment m.toNest ((S h).liftedFuture s) := by
  -- Use `N4_6RestartActual.restart_identified_at` on the canonical coupling at constant stopping time `T ≡ s`!
  obtain ⟨ν, hπ⟩ := N4_6RestartGen.exists_canonCond (ρL := w₀.ρL) (ρR := w₀.ρR) hk.1 hw₀.1
  let π : Measure (N4_6RestartGen.XCode w₀.left.length w₀.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P_c := Exist.Param12.liftμ.{0} π
  let Ω_c := ULift.{0} (N4_6RestartGen.XCode w₀.left.length w₀.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω_c := N4_6RestartGen.standardBorel_lift _ _
  haveI : IsProbabilityMeasure P_c := by unfold P_c Exist.Param12.liftμ; infer_instance
  let W_c (t : ℝ≥0) (p : Ω_c) := N4_6RestartGen.Wl t p.1
  let VL_c (i : Fin w₀.left.length) (t : ℝ≥0) (p : Ω_c) := N4_6RestartGen.cvL p.1.down i t
  let VR_c (j : Fin w₀.right.length) (t : ℝ≥0) (p : Ω_c) := N4_6RestartGen.cvR p.1.down j t
  let B_c (t : ℝ≥0) (p : Ω_c) := N4_6RestartGen.cb p.1.down t
  let ζ_c (p : Ω_c) := N4_6RestartGen.cζ p.1.down
  let Q_c := N4_6RestartGen.stageOfC w₀ W_c VL_c VR_c ζ_c
  let h_c : Ω_c → HField := fun p => p.2
  have hC := N4_6RestartGen.isOptionalHullCoupling_canon hk.1 hπ
  have hX : InteractingSLE.LocalExt.IsMeasurableKilledDriving W_c VL_c VR_c ζ_c :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  have hstop_s : IsStoppingTime (N4_6RestartGen.drivingFiltration P_c hX) fun _ : Ω_c => (s : WithTop ℝ≥0) :=
    isStoppingTime_const _ _
  obtain ⟨R, hR⟩ := N4_6RestartActual.restart_identified_at hk.1 hw₀.1 hC hX (fun _ => s) hstop_s
  -- For each countable `(q, m)`, show a.s. on `P_c` that `(R.u ω).ordered` & validity & matching imply `G_bare m ... = ...`!
  have hper_qm : ∀ (q : PreHullSpec) (m : MushroomNestSpec),
      ∀ᵐ ω ∂P_c, ω ∈ R.F → (q.toLaunch (R.u ω)).valid m.toNest →
        (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k (q.toLaunch (R.u ω)) →
        G_bare m ((q.toLaunch (R.u ω)).localField m.toNest k (R.Y ω).2) =
          (q.toLaunch (R.u ω)).segment m.toNest (R.Y ω).1 := by
    intro q m
    -- `R.Y ω` conditioned on `hstop_s.measurableSpace` has law `paired k (R.u ω)`, and `(q.toLaunch (R.u ω)).localField`
    -- and `.segment` are completely FIXED measurable functions of `(R.Y ω).2` and `(R.Y ω).1` (independent of `R.u ω`!)!
    let fldMap : HField → Fld m.toNest.middle.inside :=
      fun H => coordField m.toNest.middle.inside (localCoord q.embed) q.invArg (chi k) H
    let segMap : Curve → Curve :=
      fun c => (c.through (q.embed '' m.toNest.inner.edge.trace)).map
        (InverseOn q.embed (closure (onSphere m.toNest.outer.inside)))
    let S_good_w : Set (Word × (Curve × HField)) :=
      {p | ((q.toLaunch p.1).valid m.toNest ∧
        (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k (q.toLaunch p.1)) →
        G_bare m (fldMap p.2.2) = segMap p.2.1}
    -- Use `N4_6ReceivingLaw.ae_receiving_tests` (or directly `CondKernelAe` on `R.law`!)
    -- Notice `q.embed` and `q.invArg` are DETERMINISTIC (not even random!), so `fldMap` and `segMap` are fixed!
    -- Even better: only the `Word` `R.u ω` varies (`R.u` is `hstop_s.measurableSpace`-measurable), and if `L := q.toLaunch w`
    -- is valid on `m.toNest`, then `fldMap` and `segMap` are measurable on the valid chart `q.embed`!
    by_cases hchart_ok : ∃ w₀' : Word, (q.toLaunch w₀').valid m.toNest
    · obtain ⟨w₀', hL0⟩ := hchart_ok
      have hN := m.toNest_valid
      have hsub := N4_1.middle_subset_outer hN
      have hfld_m : Measurable fldMap :=
        N4_1.measurable_pullAdd (hL0.2.2.2.2.2.2.1.mono hsub) ((N4_1.injOn_localCoord hL0).mono hsub)
          (fun z hz => (N4_1.embed_pt hL0 (hsub hz)).2)
          (fun z hz => (hL0.2.2.2.2.2.2.2.1.2 z (hsub hz)).1)
          (continuousOn_const.mul (hL0.2.2.2.2.2.2.2.1.1.mono hsub))
      -- `segMap` agrees on `{c | c.start = pt 0 ∧ c.trace ⊆ closure half}` with the measurable code `S₀` from `N4_6SegmentCode`!
      obtain ⟨S₀, hS₀_m, hS₀_eq⟩ := N4_6SegmentCode.exists_segment_code hN
      let K_m := closure (onSphere m.toNest.outer.inside)
      have hK_comp : IsCompact K_m := isClosed_closure.isCompact
      letI : CompactSpace K_m := isCompact_iff_compactSpace.1 hK_comp
      let C_q : C(K_m, Sph) := ⟨fun x => q.embed x.1, hL0.2.2.1.restrict⟩
      let E_bad : Set (Curve × HField) :=
        {z | ¬ (z.1.start = pt 0 ∧ z.1.trace ⊆ closure half ∧ G_bare m (fldMap z.2) = S₀ (C_q, z.1))}
      have hEbad_m : MeasurableSet E_bad :=
        (((N4_3Start.measurableSet_start (pt 0)).inter
          (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).preimage measurable_fst |>.inter
          (measurableSet_eq_fun ((hGb_m m).comp (hfld_m.comp measurable_snd))
            (hS₀_m.comp (measurable_const.prodMk measurable_fst)))).compl
      have hV_set : Set Ω_c := {ω | ω ∈ R.F ∧ (q.toLaunch (R.u ω)).valid m.toNest ∧
        (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k (q.toLaunch (R.u ω))}
      -- Actually `R.u` is `hstop_s.measurableSpace`-measurable, so let `G_m_set := toMeasurable[hstop_s.measurableSpace]`?
      -- Even simpler: use `N4_6ReceivingLaw.ae_receiving_tests` with `Y := PUnit`, `d := fun _ _ => PUnit.unit`,
      -- `D := fun _ => univ ×ˢ E_badᶜ`!!
      have hD_m : MeasurableSet (univ ×ˢ E_badᶜ : Set (PUnit × (Curve × HField))) :=
        MeasurableSet.univ.prod hEbad_m.compl
      have htest := N4_6Receiving.ae_receiving_tests (ι := PUnit) (Y := PUnit)
        (m := fun _ => hstop_s.measurableSpace) (fun _ => R) (fun _ _ => PUnit.unit)
        (fun _ => measurable_const) (fun _ => univ ×ˢ E_badᶜ) (fun _ => hD_m)
      filter_upwards [htest] with ω hω hRF hval hmatch
      have hfull : ∀ᵐ z ∂paired k (R.u ω), (PUnit.unit, z) ∈ (univ ×ˢ E_badᶜ : Set (PUnit × (Curve × HField))) := by
        filter_upwards [N4_6ReceivingLaw.ae_paired_geom hk.1 hval.1.1, hGb_ag m (q.toLaunch (R.u ω)) hval hmatch] with z hz hgz
        refine ⟨trivial, fun hbad => hbad ⟨hz.1, hz.2, ?_⟩⟩
        rw [hS₀_eq C_q (q.toLaunch (R.u ω)) hval (fun _ => rfl) z.1 hz.1 hz.2]
        exact hgz
      obtain ⟨-, hgood⟩ := hω PUnit.unit hRF hval.1.1 hfull
      have ⟨h0, htr, heq⟩ := not_not.1 hgood
      rwa [hS₀_eq C_q (q.toLaunch (R.u ω)) hval (fun _ => rfl) (R.Y ω).1 h0 htr] at heq
    · exact ae_of_all _ fun ω _ hval _ => (hchart_ok ⟨R.u ω, hval⟩).elim
  -- Combine `hR`, `hper_qm`, and `life = ⊤` on `P_c`, then transfer to `P` via `ae_coupled_of_canon`!
  have hall_c : ∀ᵐ ω ∂P_c, ∀ (q : PreHullSpec) (m : MushroomNestSpec),
      (q.toLaunch ((Q_c ω).reword w₀ s)).valid m.toNest →
      (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k (q.toLaunch ((Q_c ω).reword w₀ s)) →
      G_bare m ((q.toLaunch ((Q_c ω).reword w₀ s)).localField m.toNest k ((Q_c ω).active k (h_c ω) s)) =
        (q.toLaunch ((Q_c ω).reword w₀ s)).segment m.toNest ((Q_c ω).liftedFuture s) := by
    have hgood_c := N4_6RestartGen.ae_good_stageOfC hk.1 hC
    filter_upwards [hR, ae_all_iff.2 fun q => ae_all_iff.2 fun m => hper_qm q m, hgood_c]
      with ω hRω hqm hgood q m hval hmatch
    have hlife : (Q_c ω).life = ⊤ := N61_1.life_eq_top_of_legal hw₀ hgood.2
    have hs_lt : (s : ℝ≥0∞) < ζ_c ω := by change (s : ℝ≥0∞) < (Q_c ω).life; rw [hlife]; exact ENNReal.coe_lt_top
    obtain ⟨hRF, hRu, hRY⟩ := hRω hs hs_lt
    have h1 := hqm q m hRF (hRu.symm ▸ hval) (hRu.symm ▸ hmatch)
    simpa only [hRu, hRY] using h1
  have hall_coupled : ∀ᵐ p ∂coupled k w₀, ∀ (q : PreHullSpec) (m : MushroomNestSpec),
      (q.toLaunch (p.1.reword w₀ s)).valid m.toNest →
      (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k (q.toLaunch (p.1.reword w₀ s)) →
      G_bare m ((q.toLaunch (p.1.reword w₀ s)).localField m.toNest k (p.1.active k p.2 s)) =
        (q.toLaunch (p.1.reword w₀ s)).segment m.toNest (p.1.liftedFuture s) := by
    refine N4_6RestartGen.ae_coupled_of_canon hk.1 hw₀.1 hπ ?_
    have hA : ∀ ω : Ω_c, Q_c ω = (N4_6RestartGen.canonPair w₀ (ω.1.down, ω.2)).1 := fun ω => by
      unfold Q_c N4_6RestartGen.canonPair N4_6RestartGen.stageOfC N4_6RestartGen.stageN; congr 1
    simp only [hA] at hall_c
    unfold P_c at hall_c
    rwa [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hall_c
  rw [← hSh.2] at hall_coupled
  exact ae_of_ae_map hSh.1 hall_coupled

/-- For a single-force word `w₁ = Word.one s_side 0 m_wt` (`0 < m_wt`) and a simple interior stage `a`
with `s₁ > 0`, if `wall : ℝ → ℝ` is continuous on `Ioo (-δ) δ` with `wall 0 = 0` and
`extendFrom H (fwdMapInv U s₁) (wall t : ℂ) ∈ H` for all `t ∈ Ioo (-δ) δ`, then `(a.reword w₁ s₁)`
has NO nonzero marks on `wall '' Ioo (-δ) δ` and has bare heights `if u < 0 then -lam k else lam k` there! -/
theorem reword_free_on_open_wall_of_mapsTo_H {k m_wt δ : ℝ} {s_side : Side}
    (hk : 0 < k) (hm : 0 < m_wt) (hδ : 0 < δ) {a : Stage} {s₁ : ℝ≥0} (hs₁ : 0 < s₁)
    (hga : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hsimp : a.path.Simple) (hch : halfChord a.path) (hHmap : MapsTo a.path.run (Ioo 0 1) half)
    {B_bm : ℝ≥0 → ℝ}
    (hpath : IsIntegratedSLEPath k (Word.one s_side 0 m_wt).xL (Word.one s_side 0 m_wt).xR
      (Word.one s_side 0 m_wt).ρL (Word.one s_side 0 m_wt).ρR a.W
      (fun i => a.toDrive.left (Word.one s_side 0 m_wt) i)
      (fun j => a.toDrive.right (Word.one s_side 0 m_wt) j) B_bm a.life)
    {wall : ℝ → ℝ} (hwall_c : ContinuousOn wall (Ioo (-δ) δ)) (hwall_0 : wall 0 = 0)
    (hwall_H : ∀ t ∈ Ioo (-δ) δ,
      ∃ z ∈ QuantumZipper.H, Tendsto (a.unzip s₁) (𝓝[QuantumZipper.H] (wall t : ℂ)) (𝓝 z)) :
    ∀ u ∈ wall '' Ioo (-δ) δ, u ≠ 0 →
      u ∉ (a.reword (Word.one s_side 0 m_wt) s₁).marks ∧
      (a.reword (Word.one s_side 0 m_wt) s₁).heights k u = if u < 0 then -lam k else lam k := by
  let w₁ := Word.one s_side 0 m_wt
  obtain ⟨T, U, hT, hUc, hU0, hUt, hη, hR, hL⟩ := N4_6TipClass.exists_tip_data hga hpath (hla ▸ ENNReal.coe_lt_top)
  have hB_lim := hη.hasBdryLimits hUc hU0 s₁.coe_nonneg hT
  have hU_eq : ∀ w ∈ QuantumZipper.H, QuantumZipper.fwdMapInv U (s₁ : ℝ) w = a.unzip s₁ w := fun w hw => by
    unfold Stage.unzip Stage.toDrive
    have hagree : ∀ r ∈ Icc (0 : ℝ) (s₁ : ℝ), U r = a.W r.toNNReal := fun r hr => by
      have : r ≤ T := hr.2.trans hT.le
      exact N4_6TipClass.frozenDrive_eq ⟨hr.1, this⟩
    exact QuantumZipper.fwdMapInv_congr_drive hUc (hWa.comp continuous_real_toNNReal) hU0 (by simp [h0a]) s₁.coe_nonneg hagree hw
  have hη_H : ∀ r ∈ Ioc (0 : ℝ) (s₁ : ℝ), a.η r.toNNReal ∈ QuantumZipper.H := fun r hr => by
    have hr_pos : 0 < r.toNNReal := Real.toNNReal_pos.2 hr.1
    obtain ⟨u, hu, heq⟩ := N27_4.exists_run_eq_eta_of_pos hga h0a hla hsimp hch hr_pos
    have hm' := hHmap hu; rw [heq] at hm'; exact hm'
  -- Every `y > 0` is `Alive U y s₁` (and every `y < 0` is `Alive (-U) (-y) s₁`) since `a.η (0, s₁] ⊆ H`!
  have hal_pos : ∀ y > 0, InteractingSLE.MartChar.RealFlow.Alive U y (s₁ : ℝ) := fun y hy => by
    by_contra hnot
    obtain ⟨r, hr0, hrs, hr_hit⟩ := InteractingSLE.MartChar.RealFlow.exists_hit_of_not_alive hUc hU0 hη hT hy hnot
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · have h0_eta : a.η 0 = 0 := by have := hga.1.2.1; rwa [h0a] at this
      have : ((y : ℝ) : ℂ) = 0 := hr_hit.symm.trans (by simpa using h0_eta)
      exact hy.ne' (Complex.ofReal_injective this)
    · have hH := hη_H r ⟨hr_pos, hrs⟩
      rw [hr_hit] at hH; simp [QuantumZipper.H] at hH
  have hal_neg : ∀ y > 0, InteractingSLE.MartChar.RealFlow.Alive (-U) y (s₁ : ℝ) := fun y hy => by
    have hη' := InteractingSLE.Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
    by_contra hnot
    obtain ⟨r, hr0, hrs, hr_hit⟩ := InteractingSLE.MartChar.RealFlow.exists_hit_of_not_alive hUc.neg (by simp [hU0]) hη' hT hy hnot
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · have h0_eta : a.η 0 = 0 := by have := hga.1.2.1; rwa [h0a] at this
      have : ((y : ℝ) : ℂ) = 0 := hr_hit.symm.trans (by simp [InteractingSLE.LP.reflectC, h0_eta])
      exact hy.ne' (Complex.ofReal_injective this)
    · have hH := hη_H r ⟨hr_pos, hrs⟩
      have him : (InteractingSLE.LP.reflectC (a.η r.toNNReal)).im = (a.η r.toNNReal).im := by simp [InteractingSLE.LP.reflectC]
      rw [hr_hit] at him; simp at him; linarith [show 0 < (a.η r.toNNReal).im from hH]
  -- For `w₁ = Word.one s_side 0 m_wt`, the unique nonzero mark `x_m` has `extendFrom H (fwdMapInv U s₁) x_m = 0 ∉ H`!
  have hwall_ne_mark : ∀ x_m : ℝ,
      Tendsto (QuantumZipper.fwdMapInv U (s₁ : ℝ)) (𝓝[QuantumZipper.H] (x_m : ℂ)) (𝓝 0) →
      ∀ t ∈ Ioo (-δ) δ, wall t ≠ x_m := fun x_m hlim0 t ht heq => by
    obtain ⟨z, hzH, hlimz⟩ := hwall_H t ht
    rw [heq] at hlimz
    have hlimz' : Tendsto (QuantumZipper.fwdMapInv U (s₁ : ℝ)) (𝓝[QuantumZipper.H] (x_m : ℂ)) (𝓝 z) :=
      hlimz.congr' (eventually_mem_nhdsWithin.mono fun w hw => hU_eq w hw)
    haveI : (𝓝[QuantumZipper.H] (x_m : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x_m
    have hz0 : z = 0 := tendsto_nhds_unique hlimz' hlim0
    rw [hz0] at hzH; simp [QuantumZipper.H] at hzH
  have hwall_conn : IsPreconnected (wall '' Ioo (-δ) δ) := isPreconnected_Ioo.image wall hwall_c
  have h0_mem : (0 : ℝ) ∈ wall '' Ioo (-δ) δ := ⟨0, ⟨by linarith, hδ⟩, hwall_0⟩
  cases hs : s_side with
  | right =>
    subst hs
    let x_R : ℝ := a.toDrive.right w₁ 0 s₁ - a.W s₁
    have hxR_eq : x_R = InteractingSLE.MartChar.RealFlow.rightImg U 0 (s₁ : ℝ) - U (s₁ : ℝ) := by
      dsimp only [x_R]; rw [hR ⟨0, by simp [w₁, Word.one]⟩, hUt]; rfl
    have hxR_pos : 0 < x_R := by
      have hne : a.toDrive.right w₁ 0 s₁ ≠ a.W s₁ := fun heq => by
        have h1 := (N4_6TipClass.collision_bounds hga hpath (hla ▸ ENNReal.coe_lt_top)).2 ⟨0, by simp [w₁, Word.one]⟩ heq
        have hH := hη_H (s₁ : ℝ) ⟨hs₁, le_rfl⟩
        rw [Real.toNNReal_coe] at hH; linarith [h1.1, show 0 < (a.η s₁).im from hH]
      have hge : U (s₁ : ℝ) ≤ InteractingSLE.MartChar.RealFlow.rightImg U 0 (s₁ : ℝ) :=
        InteractingSLE.MartChar.RealFlow.le_rightImg hUc 0 s₁.coe_nonneg
      rw [hxR_eq]; exact sub_pos.2 (lt_of_le_of_ne hge (by rw [← hUt, ← hR ⟨0, by simp [w₁, Word.one]⟩]; exact hne.symm))
    have hlim_xR : Tendsto (QuantumZipper.fwdMapInv U (s₁ : ℝ)) (𝓝[QuantumZipper.H] (x_R : ℂ)) (𝓝 0) := by
      have hcont := hB_lim.continuousOn_extendFrom
      have hext0 : InteractingSLE.extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv U (s₁ : ℝ)) (x_R : ℂ) = 0 := by
        have hseq : ∀ n : ℕ, ∃ y > 0, y < 1 / ((n : ℝ) + 1) ∧
            InteractingSLE.MartChar.RealFlow.rightImg U y (s₁ : ℝ) < InteractingSLE.MartChar.RealFlow.rightImg U 0 (s₁ : ℝ) + 1 / ((n : ℝ) + 1) := fun n => by
          obtain ⟨z, hz0, hza, hzlt⟩ := InteractingSLE.MartChar.RealFlow.exists_lt_of_rightImg_lt hUc s₁.coe_nonneg
            (show InteractingSLE.MartChar.RealFlow.rightImg U 0 (s₁ : ℝ) < InteractingSLE.MartChar.RealFlow.rightImg U 0 (s₁ : ℝ) + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          refine ⟨min z (1 / (2 * ((n : ℝ) + 1))), lt_min hz0 (by positivity), lt_of_le_of_lt (min_le_right _ _) (by ring_nf; positivity), ?_⟩
          exact (InteractingSLE.MartChar.RealFlow.rightImg_mono hUc s₁.coe_nonneg (min_le_left _ _)).trans_lt hzlt
        choose y_n hy_pos hy_lt hy_ri using hseq
        have hlim_u : Tendsto (fun n => ((InteractingSLE.MartChar.RealFlow.rightImg U (y_n n) (s₁ : ℝ) - U (s₁ : ℝ) : ℝ) : ℂ))
            atTop (𝓝[QuantumZipper.Hbar] (x_R : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp ?_,
            Eventually.of_forall fun n => by change 0 ≤ _; simp⟩
          rw [hxR_eq, Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          exact Filter.eventually_atTop.2 ⟨N, fun n hNn => by
            rw [Real.dist_eq, abs_lt]
            have hge := InteractingSLE.MartChar.RealFlow.rightImg_mono hUc s₁.coe_nonneg (hy_pos n).le
            have h1 := (hy_ri n).trans (by linarith [one_div_le_one_div_of_le (by positivity) (show (N : ℝ) + 1 ≤ (n : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hNn 1)])
            exact ⟨by linarith, by linarith⟩⟩
        have hlim1 := (hcont (x_R : ℂ) (by change 0 ≤ ((x_R : ℂ)).im; simp)).tendsto.comp hlim_u
        have hlim2 : Tendsto (fun n => ((y_n n : ℝ) : ℂ)) atTop (𝓝 0) := by
          rw [← Complex.ofReal_zero]; refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
          rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          exact Filter.eventually_atTop.2 ⟨N, fun n hNn => by
            rw [Real.dist_eq, sub_zero, abs_of_pos (hy_pos n)]
            exact (hy_lt n).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNn 1)) hN)⟩
        have hcongr : ∀ n, InteractingSLE.extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv U (s₁ : ℝ))
            ((InteractingSLE.MartChar.RealFlow.rightImg U (y_n n) (s₁ : ℝ) - U (s₁ : ℝ) : ℝ) : ℂ) = (y_n n : ℂ) := fun n => by
          have hal := hal_pos (y_n n) (hy_pos n)
          have hsol := InteractingSLE.WangWu.isForwardSol_of_alive hUc hal
          have he := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB_lim hUc hU0 s₁.coe_nonneg (by simp [QuantumZipper.Hbar]) hsol
          have hgi : InteractingSLE.MartChar.RealFlow.rightImg U (y_n n) (s₁ : ℝ) - U (s₁ : ℝ) =
              InteractingSLE.MartChar.RealFlow.cflow U (y_n n) (s₁ : ℝ) := by
            rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hUc s₁.coe_nonneg hal]; unfold InteractingSLE.MartChar.RealFlow.gImg; ring
          rwa [hgi]
        exact tendsto_nhds_unique hlim1 (hlim2.congr fun n => (hcongr n).symm)
      rw [← hext0]
      exact ((hcont (x_R : ℂ) (by change 0 ≤ ((x_R : ℂ)).im; simp)).mono H_subset_Hbar).congr'
        (eventually_mem_nhdsWithin.mono fun w hw => InteractingSLE.extendFrom_of_mem hw)
    have hlt_xR : ∀ u ∈ wall '' Ioo (-δ) δ, u < x_R := fun u hu => by
      by_contra hge; push_neg at hge
      have hmem := hwall_conn.Icc_subset h0_mem hu ⟨hxR_pos.le, hge⟩
      obtain ⟨t, ht, hwt⟩ := hmem
      exact hwall_ne_mark x_R hlim_xR t ht hwt
    intro u hu hu0
    have hux : u < x_R := hlt_xR u hu
    refine ⟨?_, ?_⟩
    · intro hmark
      rw [Word.marks, InteractingSLE.forceJumpSet] at hmark
      rcases hmark with rfl | ⟨i, hi⟩ | ⟨j, hj⟩
      · exact hu0 rfl
      · exact Fin.elim0 i
      · have hj0 : j = ⟨0, by simp [Stage.reword, w₁, Word.one]⟩ := Fin.ext (by omega)
        subst hj0; simp only [Stage.reword, Word.xR, List.get_eq_getElem, List.getElem_ofFn] at hj
        exact hux.ne hj.symm
    · unfold Word.heights
      by_cases hneg : u < 0
      · simp [Stage.reword, w₁, Word.one, Word.cum, hneg]
      · simp only [hneg, ↓reduceIte, hu0, Stage.reword, w₁, Word.one, Word.cum]
        have hnot_le : ¬ x_R ≤ u := not_le.2 hux
        simp [x_R, hnot_le]
  | left =>
    subst hs
    let x_L : ℝ := a.toDrive.left w₁ 0 s₁ - a.W s₁
    have hxL_eq : x_L = -InteractingSLE.MartChar.RealFlow.rightImg (-U) 0 (s₁ : ℝ) - U (s₁ : ℝ) := by
      dsimp only [x_L]; rw [hL ⟨0, by simp [w₁, Word.one]⟩, hUt]; rfl
    have hxL_neg : x_L < 0 := by
      have hne : a.toDrive.left w₁ 0 s₁ ≠ a.W s₁ := fun heq => by
        have h1 := (N4_6TipClass.collision_bounds hga hpath (hla ▸ ENNReal.coe_lt_top)).1 ⟨0, by simp [w₁, Word.one]⟩ heq
        have hH := hη_H (s₁ : ℝ) ⟨hs₁, le_rfl⟩
        rw [Real.toNNReal_coe] at hH; linarith [h1.1, show 0 < (a.η s₁).im from hH]
      have hge : (-U) (s₁ : ℝ) ≤ InteractingSLE.MartChar.RealFlow.rightImg (-U) 0 (s₁ : ℝ) :=
        InteractingSLE.MartChar.RealFlow.le_rightImg hUc.neg 0 s₁.coe_nonneg
      rw [hxL_eq]; change -InteractingSLE.MartChar.RealFlow.rightImg (-U) 0 (s₁ : ℝ) - U (s₁ : ℝ) < 0
      have hle : -InteractingSLE.MartChar.RealFlow.rightImg (-U) 0 (s₁ : ℝ) ≤ U (s₁ : ℝ) := by
        simp only [Pi.neg_apply] at hge; linarith
      exact sub_neg.2 (lt_of_le_of_ne hle (by rw [← hUt, ← hL ⟨0, by simp [w₁, Word.one]⟩]; exact hne))
    have hlim_xL : Tendsto (QuantumZipper.fwdMapInv U (s₁ : ℝ)) (𝓝[QuantumZipper.H] (x_L : ℂ)) (𝓝 0) := by
      have hcont := hB_lim.continuousOn_extendFrom
      have hη' := InteractingSLE.Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
      have hB_lim' := hη'.hasBdryLimits hUc.neg (by simp [hU0]) s₁.coe_nonneg hT
      have hcont' := hB_lim'.continuousOn_extendFrom
      have hext0' : InteractingSLE.extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (-U) (s₁ : ℝ)) ((-x_L : ℝ) : ℂ) = 0 := by
        have hseq : ∀ n : ℕ, ∃ y > 0, y < 1 / ((n : ℝ) + 1) ∧
            InteractingSLE.MartChar.RealFlow.rightImg (-U) y (s₁ : ℝ) < InteractingSLE.MartChar.RealFlow.rightImg (-U) 0 (s₁ : ℝ) + 1 / ((n : ℝ) + 1) := fun n => by
          obtain ⟨z, hz0, hza, hzlt⟩ := InteractingSLE.MartChar.RealFlow.exists_lt_of_rightImg_lt hUc.neg s₁.coe_nonneg
            (show InteractingSLE.MartChar.RealFlow.rightImg (-U) 0 (s₁ : ℝ) < InteractingSLE.MartChar.RealFlow.rightImg (-U) 0 (s₁ : ℝ) + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          refine ⟨min z (1 / (2 * ((n : ℝ) + 1))), lt_min hz0 (by positivity), lt_of_le_of_lt (min_le_right _ _) (by ring_nf; positivity), ?_⟩
          exact (InteractingSLE.MartChar.RealFlow.rightImg_mono hUc.neg s₁.coe_nonneg (min_le_left _ _)).trans_lt hzlt
        choose y_n hy_pos hy_lt hy_ri using hseq
        have hlim_u : Tendsto (fun n => ((InteractingSLE.MartChar.RealFlow.rightImg (-U) (y_n n) (s₁ : ℝ) - (-U) (s₁ : ℝ) : ℝ) : ℂ))
            atTop (𝓝[QuantumZipper.Hbar] ((-x_L : ℝ) : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp ?_,
            Eventually.of_forall fun n => by change 0 ≤ _; simp⟩
          have hnx : -x_L = InteractingSLE.MartChar.RealFlow.rightImg (-U) 0 (s₁ : ℝ) - (-U) (s₁ : ℝ) := by
            rw [hxL_eq]; simp; ring
          rw [hnx, Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          exact Filter.eventually_atTop.2 ⟨N, fun n hNn => by
            rw [Real.dist_eq, abs_lt]
            have hge := InteractingSLE.MartChar.RealFlow.rightImg_mono hUc.neg s₁.coe_nonneg (hy_pos n).le
            have h1 := (hy_ri n).trans (by linarith [one_div_le_one_div_of_le (by positivity) (show (N : ℝ) + 1 ≤ (n : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hNn 1)])
            exact ⟨by linarith, by linarith⟩⟩
        have hlim1 := (hcont' ((-x_L : ℝ) : ℂ) (by change 0 ≤ _; simp)).tendsto.comp hlim_u
        have hlim2 : Tendsto (fun n => ((y_n n : ℝ) : ℂ)) atTop (𝓝 0) := by
          rw [← Complex.ofReal_zero]; refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
          rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          exact Filter.eventually_atTop.2 ⟨N, fun n hNn => by
            rw [Real.dist_eq, sub_zero, abs_of_pos (hy_pos n)]
            exact (hy_lt n).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNn 1)) hN)⟩
        have hcongr : ∀ n, InteractingSLE.extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (-U) (s₁ : ℝ))
            ((InteractingSLE.MartChar.RealFlow.rightImg (-U) (y_n n) (s₁ : ℝ) - (-U) (s₁ : ℝ) : ℝ) : ℂ) = (y_n n : ℂ) := fun n => by
          have hal := hal_neg (y_n n) (hy_pos n)
          have hsol := InteractingSLE.WangWu.isForwardSol_of_alive hUc.neg hal
          have he := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB_lim' hUc.neg (by simp [hU0]) s₁.coe_nonneg (by simp [QuantumZipper.Hbar]) hsol
          have hgi : InteractingSLE.MartChar.RealFlow.rightImg (-U) (y_n n) (s₁ : ℝ) - (-U) (s₁ : ℝ) =
              InteractingSLE.MartChar.RealFlow.cflow (-U) (y_n n) (s₁ : ℝ) := by
            rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hUc.neg s₁.coe_nonneg hal]; unfold InteractingSLE.MartChar.RealFlow.gImg; ring
          rwa [hgi]
        exact tendsto_nhds_unique hlim1 (hlim2.congr fun n => (hcongr n).symm)
      -- Reflect back via `LP.reflectC (fwdMapInv (-U) s₁ (LP.reflectC w)) = fwdMapInv U s₁ w`!
      have hrefl_cont : Continuous InteractingSLE.LP.reflectC := continuous_neg.comp Complex.continuous_conj
      have hrefl_tend : Tendsto InteractingSLE.LP.reflectC (𝓝[QuantumZipper.H] (x_L : ℂ)) (𝓝[QuantumZipper.H] ((-x_L : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨by
          have heq : InteractingSLE.LP.reflectC (x_L : ℂ) = ((-x_L : ℝ) : ℂ) := by simp [InteractingSLE.LP.reflectC]
          rw [← heq]; exact hrefl_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun w hw => by change 0 < _; simpa [InteractingSLE.LP.reflectC] using hw⟩
      have h1 := (hrefl_cont.tendsto 0).comp (((hcont' ((-x_L : ℝ) : ℂ) (by change 0 ≤ _; simp)).mono H_subset_Hbar).congr'
        (eventually_mem_nhdsWithin.mono fun w hw => InteractingSLE.extendFrom_of_mem hw) |>.comp hrefl_tend)
      rw [hext0', show InteractingSLE.LP.reflectC 0 = 0 from by simp [InteractingSLE.LP.reflectC]] at h1
      refine h1.congr' (eventually_mem_nhdsWithin.mono fun w hw => ?_)
      simp only [Function.comp_apply]
      exact (InteractingSLE.Theorem14.SB.Vo.fwdMapInv_neg_eq_reflect hUc hU0 s₁.coe_nonneg hw).symm
    have hgt_xL : ∀ u ∈ wall '' Ioo (-δ) δ, x_L < u := fun u hu => by
      by_contra hle; push_neg at hle
      have hmem := hwall_conn.Icc_subset hu h0_mem ⟨hle, hxL_neg.le⟩
      obtain ⟨t, ht, hwt⟩ := hmem
      exact hwall_ne_mark x_L hlim_xL t ht hwt
    intro u hu hu0
    have hux : x_L < u := hgt_xL u hu
    refine ⟨?_, ?_⟩
    · intro hmark
      rw [Word.marks, InteractingSLE.forceJumpSet] at hmark
      rcases hmark with rfl | ⟨i, hi⟩ | ⟨j, hj⟩
      · exact hu0 rfl
      · have hi0 : i = ⟨0, by simp [Stage.reword, w₁, Word.one]⟩ := Fin.ext (by omega)
        subst hi0; simp only [Stage.reword, Word.xL, List.get_eq_getElem, List.getElem_ofFn] at hi
        exact hux.ne hi
      · exact Fin.elim0 j
    · unfold Word.heights
      by_cases hneg : u < 0
      · simp only [hneg, ↓reduceIte, Stage.reword, w₁, Word.one, Word.cum]
        have hnot_le : ¬ (-x_L) ≤ (-u) := not_le.2 (neg_lt_neg hux)
        have habs : |u| = -u := abs_of_neg hneg
        have habs_x : |-x_L| = -x_L := abs_of_pos (neg_pos.2 hxL_neg)
        simp [x_L, habs, hnot_le]
      · simp [Stage.reword, w₁, Word.one, Word.cum, hneg, hu0]

/-- Single-opening ambient graph identification on `P_ref.restrict E_tip`:
for ONE of the two reference lines (`S₁` with single-force word `w₁ = Word.one s_side 0 m_wt`,
cut time `s₁`, opening `x₁`, angle `θ₁`, nest `N₁ = nx.toNest`, field shift `c_shift` cancelling
`θ₁ * chi k`), the common ambient graph `G₁ : Fld N₁.middle.inside → Curve` from
`N5_2.fixed_ambient_graph` reconstructs `seg_target h = (postCutLaunch ...).segment N₁ ((S₁ h).liftedFuture s₁)` a.s.! -/
theorem ae_ref_single_opening_graph_eq {k m_wt x₁ θ₁ c_shift δ_col : ℝ} {s_side : Side}
    (hk : flowing k) (hm_wt : 0 < m_wt) (hδ_col : 0 < δ_col)
    (hw₁ : (Word.one s_side 0 m_wt).legal) {s₁ : ℝ≥0} (hs₁ : 0 < s₁)
    {P_ref : Measure HField} [IsProbabilityMeasure P_ref]
    {m_bg : ℂ → ℝ} (hm_bg : Harmonic (points hWin) m_bg)
    (hP_bg : P_ref = (Background.proper hWin m_bg).law)
    {S₁ : HField → Stage} (hS₁ : HasLaw (fun h => (S₁ h, h)) (coupled k (Word.one s_side 0 m_wt)) P_ref)
    {A₁ A₂ : HField → Window} {M_u : HField → HField}
    (hA₁_m : Measurable A₁) (hA₂_m : Measurable A₂) (hMu_m : Measurable M_u)
    (hA₁_sub : ∀ h, A₁ h ≤ hWin) (hA₂_sub : ∀ h, A₂ h ≤ hWin)
    (hC₁ : Containment (Background.proper hWin m_bg) P_ref id A₁)
    (hC₂ : Containment (Background.proper hWin m_bg) P_ref id A₂)
    (hLM_u : LocalMean (Background.proper hWin m_bg) P_ref id (fun h => leaveOpen hWin ![A₁ h, A₂ h]) M_u)
    {E_tip : Set HField} (hEtip_m : MeasurableSet E_tip)
    {W_obs : Window} (hW_sub : points W_obs ⊆ H)
    {nx : MushroomNestSpec}
    (hsub_x : (fun z => z + (x₁ : ℂ)) '' points nx.toNest.middle.inside ⊆ points W_obs)
    (hnx_flat : nx.toNest.outer.flat ⊆ Ioo (-δ_col) δ_col)
    {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    (hTobs_aem : AEMeasurable (fun h => coordField W_obs (f₀ h) (a₀ h) (chi k) (shift h c_shift)) (P_ref.restrict E_tip))
    {seg_target : HField → Curve} (hseg_aem : AEMeasurable seg_target (P_ref.restrict E_tip))
    {w_A : Word} {G₁ : Fld nx.toNest.middle.inside → Curve}
    (hG₁_m : Measurable G₁)
    (hG₁_B : ∀ B : Launch, B.valid nx.toNest →
      (Launch.mk w_A id (fun _ => 0)).matchesOn nx.toNest k B →
      ∀ᵐ H ∂B.word.field k, G₁ (B.localField nx.toNest k H) = B.segment nx.toNest (graphPath k B.word H))
    (hshift_cancel : c_shift + θ₁ * chi k = 0)
    -- Geometric, bare-mean, and `seg_target` properties of `(f₀, a₀, S₁, M_u)` on `E_tip`:
    (hEtip_good : ∀ᵐ h ∂P_ref.restrict E_tip,
      let w₁ := Word.one s_side 0 m_wt
      let A_u_h := leaveOpen hWin ![A₁ h, A₂ h]
      let B_h := Restart.fillH (H \ points A_u_h)
      let A1_hull := Restart.fillH ((S₁ h).track s₁)
      points (A₁ h) = H \ (H ∩ (S₁ h).track s₁) ∧
      ConformalImage.IsHPHull B_h ∧
      A1_hull ⊆ B_h ∧
      (S₁ h).generated ∧ Continuous (S₁ h).W ∧ (S₁ h).W 0 = 0 ∧ (S₁ h).life = ⊤ ∧
      (S₁ h).path.Simple ∧ halfChord (S₁ h).path ∧ MapsTo (S₁ h).path.run (Ioo 0 1) half ∧
      (∃ B_bm : ℝ≥0 → ℝ, IsIntegratedSLEPath k w₁.xL w₁.xR w₁.ρL w₁.ρR (S₁ h).W
        (fun i => (S₁ h).toDrive.left w₁ i) (fun j => (S₁ h).toDrive.right w₁ j) B_bm (S₁ h).life) ∧
      DifferentiableOn ℂ (f₀ h) H ∧ BijOn (f₀ h) H (H \ B_h) ∧ Lift H (f₀ h) (a₀ h) ∧
      (∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        f_ext (x₁ : ℂ) = (S₁ h).η s₁ ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x₁ - δ_col) (x₁ + δ_col)) H ∧
        (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) f_ext (a₀ h) x₁).valid nx.toNest ∧
        (Launch.mk w_A id (fun _ => 0)).matchesOn nx.toNest k
          (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) f_ext (a₀ h) x₁) ∧
        seg_target h = (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) f_ext (a₀ h) x₁).segment nx.toNest ((S₁ h).liftedFuture s₁)) ∧
      (∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col),
        Tendsto (fun z =>
          hvalue (M_u h) (f₀ h z) +
            chi k * (RLC.G8Det.Late.canonDerivLog A1_hull (f₀ h z)).im -
            Word.bare.mean k (ConformalImage.mapOut A1_hull (f₀ h z) - ((S₁ h).W s₁ : ℂ)))
          (𝓝[H] (t : ℂ)) (𝓝 0)))
    -- Fiber-determinacy of `(f₀ h, a₀ h, S₁ h.track s₁, S₁ h.W s₁)` from `(A_u h, A₁ h, A₂ h)`:
    (hdet_pair : ∀ h₁ h₂ : HField, h₁ ∈ E_tip → h₂ ∈ E_tip →
      leaveOpen hWin ![A₁ h₁, A₂ h₁] = leaveOpen hWin ![A₁ h₂, A₂ h₂] →
      A₁ h₁ = A₁ h₂ → A₂ h₁ = A₂ h₂ →
      EqOn (f₀ h₁) (f₀ h₂) H ∧ EqOn (a₀ h₁) (a₀ h₂) H ∧
      (S₁ h₁).track s₁ = (S₁ h₂).track s₁ ∧ (S₁ h₁).W s₁ = (S₁ h₂).W s₁) :
    ∀ᵐ h ∂P_ref.restrict E_tip,
      G₁ (pullToOpening (W := W_obs) (N := nx.toNest) x₁ θ₁ k
          (coordField W_obs (f₀ h) (a₀ h) (chi k) (shift h c_shift))) = seg_target h := by
  let w₁ := Word.one s_side 0 m_wt
  -- 1. Build the countable pre-conditioning `Word.bare` graph family `G_bare`!
  have hbare_ex : ∀ m : MushroomNestSpec,
      ∃ G : Fld m.toNest.middle.inside → Curve,
        Measurable G ∧
        ∀ L : Launch, L.valid m.toNest →
          (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k L →
          ∀ᵐ z ∂paired k L.word, G (L.localField m.toNest k z.2) = L.segment m.toNest z.1 := fun m => by
    obtain ⟨G, hGm, -, hGB⟩ := N5_2.fixed_ambient_graph hk.1 (n4_1 k hk.1).1 m.toNest_valid word_bare_ready
    refine ⟨G, hGm, fun L hL hM => ?_⟩
    have h1 := hGB L hL hM
    have hrec : ∀ᵐ z ∂paired k L.word, z.1 = graphPath k L.word z.2 := by
      have hpair_eq := N4_1.paired_eq_map_graphPath hk.1 hL.1.1
      rw [hpair_eq]
      exact ae_map_of_ae (N11_2.measurable_path.comp (N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)) |>.prodMk measurable_id)
        (ae_of_all _ fun _ => rfl)
    have h2 : ∀ᵐ z ∂paired k L.word, G (L.localField m.toNest k z.2) = L.segment m.toNest (graphPath k L.word z.2) := by
      rw [← N4_5ZT.paired_snd hk.1 hL.1.1] at h1
      exact ae_of_ae_map measurable_snd.aemeasurable h1
    filter_upwards [h2, hrec] with z hz1 hz2
    rwa [← hz2] at hz1
  choose G_bare hGb_m hGb_ag using hbare_ex
  have hpre_ae := ae_preCond_hull_graph_at_const hk hw₁ hs₁ hS₁ G_bare hGb_m hGb_ag
  -- 2. Disintegrate `P_ref` on `F_pair h := (A_u h, harmCodeOf (A_u h) (M_u h), A₁ h, A₂ h)` via `disintegrate_pair_gffLaw`!
  obtain ⟨hFp_m, hdisint_p⟩ := disintegrate_pair_gffLaw hm_bg hP_bg hA₁_m hA₂_m hMu_m hA₁_sub hA₂_sub hC₁ hC₂ hLM_u
  let A_u : HField → Window := fun h => leaveOpen hWin ![A₁ h, A₂ h]
  let F_pair : HField → Window × (ℕ → ℝ) × Window × Window :=
    fun h => (A_u h, harmCodeOf (A_u h) (M_u h), A₁ h, A₂ h)
  have hcomp_p := compProd_map_condDistrib (μ := P_ref) hFp_m.aemeasurable aemeasurable_id
  let N_bad_good : Set HField := toMeasurable P_ref
    {h | h ∈ E_tip ∧ ¬ (let A_u_h := A_u h; let B_h := Restart.fillH (H \ points A_u_h)
      let A1_hull := Restart.fillH ((S₁ h).track s₁)
      points (A₁ h) = H \ (H ∩ (S₁ h).track s₁) ∧ ConformalImage.IsHPHull B_h ∧ A1_hull ⊆ B_h ∧
      (S₁ h).generated ∧ Continuous (S₁ h).W ∧ (S₁ h).W 0 = 0 ∧ (S₁ h).life = ⊤ ∧
      (S₁ h).path.Simple ∧ halfChord (S₁ h).path ∧ MapsTo (S₁ h).path.run (Ioo 0 1) half ∧
      (∃ B_bm : ℝ≥0 → ℝ, IsIntegratedSLEPath k w₁.xL w₁.xR w₁.ρL w₁.ρR (S₁ h).W
        (fun i => (S₁ h).toDrive.left w₁ i) (fun j => (S₁ h).toDrive.right w₁ j) B_bm (S₁ h).life) ∧
      DifferentiableOn ℂ (f₀ h) H ∧ BijOn (f₀ h) H (H \ B_h) ∧ Lift H (f₀ h) (a₀ h) ∧
      (∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        f_ext (x₁ : ℂ) = (S₁ h).η s₁ ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x₁ - δ_col) (x₁ + δ_col)) H ∧
        (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) f_ext (a₀ h) x₁).valid nx.toNest ∧
        (Launch.mk w_A id (fun _ => 0)).matchesOn nx.toNest k
          (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) f_ext (a₀ h) x₁) ∧
        seg_target h = (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) f_ext (a₀ h) x₁).segment nx.toNest ((S₁ h).liftedFuture s₁)) ∧
      (∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col),
        Tendsto (fun z =>
          hvalue (M_u h) (f₀ h z) +
            chi k * (RLC.G8Det.Late.canonDerivLog A1_hull (f₀ h z)).im -
            Word.bare.mean k (ConformalImage.mapOut A1_hull (f₀ h z) - ((S₁ h).W s₁ : ℂ)))
          (𝓝[H] (t : ℂ)) (𝓝 0)))}
  have hNgood0 : P_ref N_bad_good = 0 := by
    rw [measure_toMeasurable]
    have h1 := (ae_restrict_iff' hEtip_m).1 hEtip_good
    exact measure_mono_null (fun h hh hgood => hh.2 (hgood hh.1)) (ae_iff.1 h1)
  let N_bad_pre : Set HField := toMeasurable P_ref
    {h | ¬ ∀ (q : PreHullSpec) (m : MushroomNestSpec),
      (q.toLaunch ((S₁ h).reword w₁ s₁)).valid m.toNest →
      (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k (q.toLaunch ((S₁ h).reword w₁ s₁)) →
      G_bare m ((q.toLaunch ((S₁ h).reword w₁ s₁)).localField m.toNest k ((S₁ h).active k h s₁)) =
        (q.toLaunch ((S₁ h).reword w₁ s₁)).segment m.toNest ((S₁ h).liftedFuture s₁)}
  have hNpre0 : P_ref N_bad_pre = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hpre_ae
  have hker_Fp : ∀ᵐ z ∂P_ref.map F_pair, ∀ᵐ h ∂condDistrib id F_pair P_ref z, F_pair h = z := by
    have hdiag : MeasurableSet {q : (Window × (ℕ → ℝ) × Window × Window) × HField | F_pair q.2 = q.1} :=
      (measurable_fst.prodMk (hFp_m.comp measurable_snd)) (MeasurableSet.diagonal _)
    have hint0 : ∫⁻ z, condDistrib id F_pair P_ref z {h | F_pair h ≠ z} ∂P_ref.map F_pair = 0 := by
      have h1 := Measure.compProd_apply (μ := P_ref.map F_pair) (κ := condDistrib id F_pair P_ref) hdiag.compl
      have hpre : (fun h => (F_pair h, h)) ⁻¹' {q : (Window × (ℕ → ℝ) × Window × Window) × HField | F_pair q.2 = q.1}ᶜ = ∅ := by ext h; simp
      have h0 : ((P_ref.map F_pair) ⊗ₘ condDistrib id F_pair P_ref) {q | F_pair q.2 = q.1}ᶜ = 0 := by
        rw [← hcomp_p, Measure.map_apply (hFp_m.prodMk measurable_id) hdiag.compl, hpre, measure_empty]
      rwa [h1] at h0
    exact ((lintegral_eq_zero_iff (Measure.measurable_measure_prodMk_left hdiag.compl)).1 hint0).mono
      fun z hz => ae_iff.2 (by simpa using hz)
  have hker_good := ae_condDistrib_of_ae hFp_m.aemeasurable (measurableSet_toMeasurable P_ref _).compl
    (measure_eq_zero_iff_ae_notMem.1 hNgood0)
  have hker_pre := ae_condDistrib_of_ae hFp_m.aemeasurable (measurableSet_toMeasurable P_ref _).compl
    (measure_eq_zero_iff_ae_notMem.1 hNpre0)
  -- Build a measurable version of the target inequality event `{h ∈ E_tip | LHS h ≠ seg_target h}`!
  let LHS_fn : HField → Curve := fun h =>
    G₁ (pullToOpening (W := W_obs) (N := nx.toNest) x₁ θ₁ k
      (coordField W_obs (f₀ h) (a₀ h) (chi k) (shift h c_shift)))
  have hLHS_aem : AEMeasurable LHS_fn (P_ref.restrict E_tip) :=
    (hG₁_m.comp (measurable_pullToOpening nx.toNest_valid hW_sub hsub_x)).comp_aemeasurable hTobs_aem
  let LHS_m : HField → Curve := hLHS_aem.mk LHS_fn
  let RHS_m : HField → Curve := hseg_aem.mk seg_target
  have hLHS_ae_eq : ∀ᵐ h ∂P_ref, h ∈ E_tip → LHS_fn h = LHS_m h := (ae_restrict_iff' hEtip_m).1 hLHS_aem.ae_eq_mk
  have hRHS_ae_eq : ∀ᵐ h ∂P_ref, h ∈ E_tip → seg_target h = RHS_m h := (ae_restrict_iff' hEtip_m).1 hseg_aem.ae_eq_mk
  let N_mk : Set HField := toMeasurable P_ref {h | h ∈ E_tip ∧ (LHS_fn h ≠ LHS_m h ∨ seg_target h ≠ RHS_m h)}
  have hNmk0 : P_ref N_mk = 0 := by
    rw [measure_toMeasurable]
    exact measure_mono_null (fun h ⟨hE, hbad⟩ hok => hbad.elim (fun h1 => h1 (hok.1 hE)) (fun h2 => h2 (hok.2 hE)))
      (ae_iff.1 (hLHS_ae_eq.and hRHS_ae_eq))
  have hker_mk := ae_condDistrib_of_ae hFp_m.aemeasurable (measurableSet_toMeasurable P_ref _).compl
    (measure_eq_zero_iff_ae_notMem.1 hNmk0)
  let Bad_m : Set HField := E_tip ∩ {h | LHS_m h ≠ RHS_m h}
  have hBad_m : MeasurableSet Bad_m :=
    hEtip_m.inter ((hLHS_aem.measurable_mk.prodMk hseg_aem.measurable_mk) (MeasurableSet.diagonal Curve).compl)
  -- 3. Show `condDistrib id F_pair P_ref z Bad_m = 0` for `(P_ref.map F_pair)`-a.e. fiber `z`!
  have hfiber_bad0 : ∀ᵐ z ∂P_ref.map F_pair, condDistrib id F_pair P_ref z Bad_m = 0 := by
    filter_upwards [hdisint_p, hker_Fp, hker_good, hker_pre, hker_mk] with z ⟨m_z, hmz_harm, hmz_ae, hν_gff⟩ hFz hgoodz hprez hmkz
    let ν := condDistrib id F_pair P_ref z
    suffices hgoal_ae : ∀ᵐ h ∂ν, h ∈ E_tip → LHS_fn h = seg_target h by
      refine ae_iff.1 ?_
      filter_upwards [hgoal_ae, hmkz] with h hge hnotmk ⟨hE, hne⟩
      have h1 : LHS_fn h = LHS_m h ∧ seg_target h = RHS_m h := by
        by_contra hbad; exact hnotmk (subset_toMeasurable P_ref _ ⟨hE, not_and_or.1 hbad⟩)
      exact hne (h1.1.symm.trans ((hge hE).trans h1.2))
    by_cases hex_h : ∃ h₀, h₀ ∈ E_tip ∧ F_pair h₀ = z ∧ h₀ ∉ N_bad_good ∧ EqOn (hvalue (M_u h₀)) m_z (points z.1)
    · obtain ⟨h₀, hh₀_E, hh₀_F, hh₀_notN, hh₀_mz⟩ := hex_h
      have hgp0 : _ := by
        by_contra hbad; exact hh₀_notN (subset_toMeasurable P_ref _ ⟨hh₀_E, hbad⟩)
      obtain ⟨hA1_eq, hB0_isHull, hA1B, hga, hWa, h0a, hla, hsimp, hch, hHmap, ⟨B_bm0, hpath0⟩, hf0_d, hf0_bij, ha0_lift,
        ⟨f_ext0, hfext_c, hfext_eq, hfext_x1, hfext_Hcol, hB0_val, hB0_match, _⟩, hbare_lim⟩ := hgp0
      have hAu0 : A_u h₀ = z.1 := congrArg Prod.fst hh₀_F
      have hA1_0 : A₁ h₀ = z.2.2.1 := congrArg (fun q => q.2.2.1) hh₀_F
      have hA2_0 : A₂ h₀ = z.2.2.2 := congrArg (fun q => q.2.2.2) hh₀_F
      have hU0_sub : z.1 ≤ hWin := hAu0 ▸ fun w hw => (N25_2.points_leaveOpen_subset hWin ![A₁ h₀, A₂ h₀] hw).1
      -- Pick ONE deterministic `(q_sym : PreHullSpec, m : MushroomNestSpec)` for this fiber `z`!
      let A1_hull := Restart.fillH ((S₁ h₀).track s₁)
      let B_0 := Restart.fillH (H \ points z.1)
      have h0_eta : (S₁ h₀).η 0 = 0 := by have := hga.1.2.1; rw [h0a] at this; exact this
      have hA1_hull : ConformalImage.IsHPHull A1_hull := N29_3.isHPHull hga.1.1 h0_eta s₁
      let g₁ : ℂ → ℂ := fun w => ConformalImage.mapOut A1_hull w - ((S₁ h₀).W s₁ : ℂ)
      let B₀ : Launch := postCutLaunch w₁ (S₁ h₀) s₁ (f₀ h₀) f_ext0 (a₀ h₀) x₁
      let M_1 : Set ℂ := value '' (B₀.embed '' closure (onSphere nx.toNest.middle.inside))
      have hM1_comp : IsCompact M_1 := by
        have hcl_comp : IsCompact (closure (onSphere nx.toNest.middle.inside)) := isClosed_closure.isCompact
        have hsub_out := N4_1.closure_middle_subset_outer nx.toNest_valid
        have himg_comp : IsCompact (B₀.embed '' closure (onSphere nx.toNest.middle.inside)) :=
          hcl_comp.image_of_continuousOn (hB0_val.2.2.1.mono hsub_out)
        have hcont_val : ContinuousOn value (B₀.embed '' closure (onSphere nx.toNest.middle.inside)) := fun p hp => by
          have hne : p ≠ pole := fun h => hB0_val.2.2.2.2.2.1 (h ▸ image_mono hsub_out hp)
          rw [← N74_1Full.pt_value hne]; exact (SphereRiemann.continuousAt_value _).continuousWithinAt
        exact himg_comp.image_of_continuousOn hcont_val
      have h0_M1 : (0 : ℂ) ∈ M_1 := by
        refine ⟨pt 0, ⟨pt 0, N4_1.realPt_mem_closure nx.toNest_valid.2.1 ⟨nx.toNest_valid.2.1.1.le, nx.toNest_valid.2.1.2.1.le⟩, hB0_val.2.1⟩, rfl⟩
      let E_hull : Set ℂ := ConformalImage.mapOut A1_hull '' (B_0 \ A1_hull)
      have hE_hull : ConformalImage.IsHPHull E_hull := ConformalImage.isHPHull_image_diff hA1_hull (hAu0 ▸ hB0_isHull) hA1B
      let K_2 : Set ℂ := (fun w => w - ((S₁ h₀).W s₁ : ℂ)) '' closure E_hull
      have hK2_comp : IsCompact K_2 := hE_hull.isCompact_closure.image (continuous_id.sub continuous_const)
      have hK2_prec : IsPreconnected (K_2 ∪ Restart.lowerHalf) := by
        have h1 : IsPreconnected (closure E_hull ∪ Restart.lowerHalf) :=
          Restart.isPreconnected_closure_hull_union_lowerHalf hE_hull
        have heq : K_2 ∪ Restart.lowerHalf = (fun w => w - ((S₁ h₀).W s₁ : ℂ)) '' (closure E_hull ∪ Restart.lowerHalf) := by
          ext z; simp only [K_2, mem_union, mem_image]; constructor
          · rintro (⟨w, hw, rfl⟩ | hz)
            · exact ⟨w, Or.inl hw, rfl⟩
            · exact ⟨z + ((S₁ h₀).W s₁ : ℂ), Or.inr (by change (z + _).im ≤ 0; simpa using hz), by ring⟩
          · rintro ⟨w, hw | hw, rfl⟩
            · exact Or.inl ⟨w, hw, rfl⟩
            · exact Or.inr (by change (w - _).im ≤ 0; simpa using hw)
        rw [heq]; exact h1.image _ (continuous_id.sub continuous_const).continuousOn
        -- Verify `Disjoint K_2 M_1` from `hB0_val` and `hsub_x`:
        -- Every `w ∈ M_1 ∩ H` lies in `g₁ '' (H \ B_0) = H \ (K_2 ∩ H)`, and every `w ∈ M_1 ∩ ℝ` lies in `B₀.wall '' nx.middle.flat`
        -- which is contained in the open interval `B₀.wall '' Ioo nx.outer.l nx.outer.r` disjoint from `K_2`!
        have hK2_disj_M1 : Disjoint K_2 M_1 := Set.disjoint_left.2 fun w hwK hwM => by
          obtain ⟨p, ⟨u, hu_cl, rfl⟩, rfl⟩ := hwM
          have hu_out := N4_1.closure_middle_subset_outer nx.toNest_valid hu_cl
          have hp_ne : B₀.embed u ≠ pole := fun h => hB0_val.2.2.2.2.2.1 (h ▸ ⟨u, hu_out, rfl⟩)
          -- `B₀.embed '' closure (middle.inside)` lies in `g₁ '' (H \ B_0) ∪ B₀.wall '' middle.flat`:
          -- for `u ∈ onSphere middle.inside`, `B₀.embed u = pt (g₁ (f₀ h₀ (value u + x₁))) ∈ H \ K_2`!
          -- for `u ∈ realPt '' middle.flat`, `B₀.embed u = realPt (B₀.wall x)` with `x ∈ middle.flat ⊆ Ioo outer.l outer.r`,
          -- where `B₀` extends holomorphically across `x` into `H \ B_0`, so `K_2` cannot touch `realPt (B₀.wall x)`!
          by_cases hu_in : u ∈ onSphere nx.toNest.middle.inside
          · obtain ⟨z_u, hz_u, rfl⟩ := hu_in
            have hval_eq : value (B₀.embed (pt z_u)) = g₁ (f₀ h₀ (z_u + (x₁ : ℂ))) :=
              localCoord_postCutEmbed_eq hA1B (fun w hw => hf0_bij.mapsTo hw) hfext_eq (nx.toNest_valid.2.1.2.2.1.1 hz_u)
            rw [hval_eq] at hwK
            obtain ⟨v, hv, hveq⟩ := hwK
            have hv_in : ConformalImage.mapOut A1_hull (f₀ h₀ (z_u + (x₁ : ℂ))) ∈ QuantumZipper.H \ E_hull := by
              have hz' : z_u + (x₁ : ℂ) ∈ H := hW_sub (hsub_x ⟨z_u, hz_u, rfl⟩)
              have hfD := hf0_bij.mapsTo hz'
              refine ⟨(ConformalImage.isMapOut_mapOut hA1_hull).1.2.mapsTo ⟨hfD.1, fun h => hfD.2 (hA1B h)⟩, ?_⟩
              rintro ⟨y, hy, hyeq⟩
              have heq := (ConformalImage.isMapOut_mapOut hA1_hull).1.2.injOn ⟨hB0_isHull.1 hy.1, hy.2⟩
                ⟨hfD.1, fun h => hfD.2 (hA1B h)⟩ hyeq
              exact hfD.2 (heq ▸ hy.1)
            have hveq' : v = ConformalImage.mapOut A1_hull (f₀ h₀ (z_u + (x₁ : ℂ))) := by linear_combination hveq
            exact hv_in.2 (by
              have hcl_open : Disjoint (QuantumZipper.H \ E_hull) (closure E_hull) :=
                hE_hull.isOpen.disjoint_right.2 Set.disjoint_sdiff_left
              exact (Set.disjoint_left.1 hcl_open hv_in (hveq' ▸ hv)).elim)
          · -- Boundary points of `middle.inside`: either on `middle.edge.trace` (inside `outer.inside ⊆ H`!) or on `middle.flat ⊆ Ioo outer.l outer.r`!
            have hu_fr : u ∈ frontier (onSphere nx.toNest.middle.inside) :=
              ⟨hu_cl, by rwa [(N6_3Nest.isOpen_pt_image nx.toNest.middle.inside.isOpen).interior_eq]⟩
            rw [nx.toNest_valid.2.1.2.2.2.2.2.2.1] at hu_fr
            rcases hu_fr with hu_edge | ⟨x, hx_fl, rfl⟩
            · -- `middle.edge.trace ⊆ onSphere outer.inside ∪ realPt '' outer.flat`!
              by_cases hu_o : u ∈ onSphere nx.toNest.outer.inside
              · obtain ⟨z_u, hz_u, rfl⟩ := hu_o
                have hval_eq : value (B₀.embed (pt z_u)) = g₁ (f₀ h₀ (z_u + (x₁ : ℂ))) :=
                  localCoord_postCutEmbed_eq hA1B (fun w hw => hf0_bij.mapsTo hw) hfext_eq (nx.toNest_valid.2.2.1.2.2.1.1 hz_u)
                rw [hval_eq] at hwK
                obtain ⟨v, hv, hveq⟩ := hwK
                have hz' : z_u + (x₁ : ℂ) ∈ H := by change 0 < _; simpa using nx.toNest_valid.2.2.1.2.2.1.1 hz_u
                have hfD := hf0_bij.mapsTo hz'
                have hv_in : ConformalImage.mapOut A1_hull (f₀ h₀ (z_u + (x₁ : ℂ))) ∈ QuantumZipper.H \ E_hull := by
                  refine ⟨(ConformalImage.isMapOut_mapOut hA1_hull).1.2.mapsTo ⟨hfD.1, fun h => hfD.2 (hA1B h)⟩, ?_⟩
                  rintro ⟨y, hy, hyeq⟩
                  have heq := (ConformalImage.isMapOut_mapOut hA1_hull).1.2.injOn ⟨hB0_isHull.1 hy.1, hy.2⟩
                    ⟨hfD.1, fun h => hfD.2 (hA1B h)⟩ hyeq
                  exact hfD.2 (heq ▸ hy.1)
                have hveq' : v = ConformalImage.mapOut A1_hull (f₀ h₀ (z_u + (x₁ : ℂ))) := by linear_combination hveq
                have hcl_open : Disjoint (QuantumZipper.H \ E_hull) (closure E_hull) :=
                  hE_hull.isOpen.disjoint_right.2 Set.disjoint_sdiff_left
                exact Set.disjoint_left.1 hcl_open hv_in (hveq' ▸ hv)
              · -- Endpoints of `middle.edge` lie in `realPt '' middle.flat ⊆ realPt '' Ioo outer.l outer.r`!
                have hmid_sub : Icc nx.toNest.middle.l nx.toNest.middle.r ⊆ Ioo nx.toNest.outer.l nx.toNest.outer.r :=
                  fun t ht => ⟨nx.toNest_valid.2.2.2.2.1.trans_le ht.1, ht.2.trans_lt nx.toNest_valid.2.2.2.2.2.1⟩
                -- Every `x ∈ Ioo outer.l outer.r` has `B₀.wall x ∉ K_2` because `B₀.embed '' outer.inside ⊆ H \ K_2` contains a half-disk around `B₀.wall x`!
                have hpt_fl : ∃ x ∈ Ioo nx.toNest.outer.l nx.toNest.outer.r, u = realPt x := by
                  have hfr_o : u ∈ closure (onSphere nx.toNest.outer.inside) := hu_out
                  have hne_o : u ∉ nx.toNest.outer.edge.trace :=
                    fun h => Set.disjoint_left.1 nx.toNest_valid.2.2.2.2.2.2.2 hu_cl h
                  have hu_fro : u ∈ frontier (onSphere nx.toNest.outer.inside) :=
                    ⟨hu_out, by rwa [(N6_3Nest.isOpen_pt_image nx.toNest.outer.inside.isOpen).interior_eq]⟩
                  rw [nx.toNest_valid.2.2.1.2.2.2.2.2.2.1] at hu_fro
                  obtain ⟨x, hx_ofl, rfl⟩ := hu_fro.resolve_left hne_o
                  refine ⟨x, ⟨lt_of_le_of_ne hx_ofl.1 ?_, lt_of_le_of_ne hx_ofl.2 ?_⟩, rfl⟩
                  · intro hl; exact hne_o (hl ▸ nx.toNest_valid.2.2.1.2.2.2.1 ▸ ⟨0, unitInterval.zero_mem, rfl⟩)
                  · intro hr; exact hne_o (hr ▸ nx.toNest_valid.2.2.1.2.2.2.2.1 ▸ ⟨1, unitInterval.one_mem, rfl⟩)
                obtain ⟨x, hx_ioo, rfl⟩ := hpt_fl
                have hval_x : value (B₀.embed (realPt x)) = (B₀.wall x : ℂ) := by
                  rw [hB0_val.2.2.2.2.2.2.2.2.2 x (Ioo_subset_Icc_self hx_ioo)]; rfl
                rw [hval_x] at hwK
                obtain ⟨v, hv, hveq⟩ := hwK
                have hv_eq : v = ((B₀.wall x + (S₁ h₀).W s₁ : ℝ) : ℂ) := by
                  have h1 : v = (B₀.wall x : ℂ) + ((S₁ h₀).W s₁ : ℂ) := by linear_combination hveq
                  simpa [Complex.ofReal_add] using h1
                -- By `hB0_val` (Schwarz reflection on `Ioo outer.l outer.r`), `B₀.embed` maps a half-disk around `x`
                -- onto an open neighborhood of `(B₀.wall x : ℂ)` in `H` contained in `H \ (K_2 ∩ H)`, contradicting `v ∈ closure E_hull`!
                have hball_sub : ∃ ρ > 0, Metric.ball ((B₀.wall x + (S₁ h₀).W s₁ : ℝ) : ℂ) ρ ∩ QuantumZipper.H ⊆ QuantumZipper.H \ E_hull := by
                  -- `B₀.embed '' outer.inside` is open in `H` and its boundary near `B₀.wall x` is an open interval on `ℝ`!
                  obtain ⟨δ_x, hδ_x, hball_o⟩ := N4_1.exists_halfDisk_in_outer nx.toNest_valid hx_ioo
                  obtain ⟨ρ_x, hρ_x, himg_sub⟩ := exists_schwarz_inj_extension_of_im_zero hδ_x
                    (hB0_val.2.2.2.2.2.2.1.mono hball_o) ((N4_1.injOn_localCoord hB0_val).mono hball_o)
                    (fun w hw => (N4_1.embed_pt hB0_val (hball_o hw)).2)
                    (fun t ht => by
                      -- `Im (localCoord B₀.embed w) → 0` as `w → t ∈ Ioo (x - δ_x) (x + δ_x)` by continuity `hB0_val.2.2.1`!
                      have ht_fl : t ∈ nx.toNest.outer.flat := by
                        -- `ball x δ_x ∩ H ⊆ outer.inside` implies `t ∈ closure outer.inside ∩ ℝ = outer.flat`
                        have hcl : realPt t ∈ closure (onSphere nx.toNest.outer.inside) :=
                          mem_closure_of_tendsto (f := fun n : ℕ => pt ((t : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I))
                            (OnePoint.continuous_coe.continuousAt.tendsto.comp (by
                              simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat |>.mul tendsto_const_nhds)))
                            (Filter.eventually_atTop.2 ⟨⌈1 / (δ_x - |t - x|)⌉₊ + 1, fun n hn => by
                              refine ⟨_, hball_o ⟨Metric.mem_ball.2 ?_, by change 0 < _; simp; positivity⟩, rfl⟩
                              rw [dist_eq_norm]
                              have hlt : |t - x| < δ_x := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
                              have hpos : 0 < δ_x - |t - x| := sub_pos.2 hlt
                              have h1 : 1 / ((n : ℝ) + 1) < δ_x - |t - x| := by
                                rw [div_lt_iff₀ (by positivity)]
                                have hceil : 1 / (δ_x - |t - x|) ≤ (⌈1 / (δ_x - |t - x|)⌉₊ : ℝ) := Nat.le_ceil _
                                have hn' : (⌈1 / (δ_x - |t - x|)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
                                have := (div_lt_iff₀ hpos).1 (hceil.trans_lt (by linarith : _ < (n : ℝ) + 1))
                                linarith
                              have hsub : ((t : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I) - (x : ℂ) =
                                  ((t - x : ℝ) : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I := by push_cast; ring
                              rw [hsub]
                              calc ‖((t - x : ℝ) : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I‖
                                  ≤ |t - x| + 1 / ((n : ℝ) + 1) := (norm_add_le _ _).trans (by simp [abs_of_pos (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)])
                                _ < δ_x := by linarith⟩)
                        have hnot_in : realPt t ∉ onSphere nx.toNest.outer.inside := by
                          rintro ⟨w, hw, heq⟩; have := OnePoint.coe_injective heq
                          have hwH : 0 < w.im := nx.toNest_valid.2.2.1.2.2.1.1 hw; rw [← this] at hwH; simp at hwH
                        have hfr : realPt t ∈ frontier (onSphere nx.toNest.outer.inside) :=
                          ⟨hcl, by rwa [(N6_3Nest.isOpen_pt_image nx.toNest.outer.inside.isOpen).interior_eq]⟩
                        rw [nx.toNest_valid.2.2.1.2.2.2.2.2.2.1] at hfr
                        rcases hfr with he | ⟨y, hy, hyeq⟩
                        · -- If on `outer.edge.trace`, must be `outer.l` or `outer.r`!
                          have h1 := nx.toNest_valid.2.2.1.2.2.1.1.2.2.2 he
                          rcases h1 with hH | h0 | h1'
                          · obtain ⟨w, hwH, hweq⟩ := hH; have := OnePoint.coe_injective hweq; rw [← this] at hwH; simp at hwH
                          · rw [h0, nx.toNest_valid.2.2.1.2.2.2.1] at he
                            have := Complex.ofReal_injective (OnePoint.coe_injective (h0.trans nx.toNest_valid.2.2.1.2.2.2.1))
                            exact this ▸ ⟨le_rfl, (nx.toNest_valid.2.2.1.1.trans nx.toNest_valid.2.2.1.2.1).le⟩
                          · have := Complex.ofReal_injective (OnePoint.coe_injective (h1'.trans nx.toNest_valid.2.2.1.2.2.2.2.1))
                            exact this ▸ ⟨(nx.toNest_valid.2.2.1.1.trans nx.toNest_valid.2.2.1.2.1).le, le_rfl⟩
                        · exact Complex.ofReal_injective (OnePoint.coe_injective hyeq) ▸ hy
                      have hc := hB0_val.2.2.1 (realPt t) (N4_1.realPt_mem_closure nx.toNest_valid.2.2.1 ht_fl)
                      rw [hB0_val.2.2.2.2.2.2.2.2.2 t ht_fl] at hc
                      have hcv : ContinuousAt value (realPt (B₀.wall t)) := SphereRiemann.continuousAt_value _
                      have h1 : Tendsto (fun w => (value (B₀.embed (pt w))).im) (𝓝[H] (t : ℂ)) (𝓝 0) := by
                        have h2 := (Complex.continuous_im.continuousAt.comp hcv).tendsto.comp
                          (hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds,
                            Filter.eventually_of_mem (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by
                              rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))) ▸ self_mem_nhdsWithin) fun w hw =>
                              subset_closure ⟨w, hball_o hw, rfl⟩⟩))
                        simpa [realPt] using h2
                      exact h1)
                  obtain ⟨Φ, hΦ_diff, hΦ_inj, hΦ_eq, hΦ_real, _, hΦ_neg⟩ := himg_sub
                  -- `Φ` maps `Metric.ball (x : ℂ) δ_x` conformally onto an open neighborhood of `Φ (x : ℂ) = B₀.wall x`,
                  -- sending `H` into `g₁ '' (H \ B_0) = H \ (E_hull - W s₁)`!
                  have hΦ_open : IsOpen (Φ '' Metric.ball (x : ℂ) δ_x) :=
                    QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball hΦ_diff hΦ_inj
                  have hΦx : Φ (x : ℂ) = (B₀.wall x : ℂ) := by
                    have h1 : Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (Φ (x : ℂ))) :=
                      (hΦ_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_x))).tendsto.mono_left nhdsWithin_le_nhds
                    have h2 : Tendsto (localCoord B₀.embed) (𝓝[H] (x : ℂ)) (𝓝 (B₀.wall x : ℂ)) := by
                      have hc := hB0_val.2.2.1 (realPt x) (N4_1.realPt_mem_closure nx.toNest_valid.2.2.1 (Ioo_subset_Icc_self hx_ioo))
                      rw [hB0_val.2.2.2.2.2.2.2.2.2 x (Ioo_subset_Icc_self hx_ioo)] at hc
                      have hcv : ContinuousAt value (realPt (B₀.wall x)) := SphereRiemann.continuousAt_value _
                      exact hcv.tendsto.comp (hc.tendsto.comp (tendsto_nhdsWithin_iff.2
                        ⟨(OnePoint.continuous_coe.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds,
                         Filter.eventually_of_mem (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_x))) ▸ self_mem_nhdsWithin)
                           fun w hw => subset_closure ⟨w, hball_o hw, rfl⟩⟩))
                    haveI : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
                    exact tendsto_nhds_unique (h1.congr' (Filter.eventually_of_mem
                      (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_x))) ▸ self_mem_nhdsWithin)
                      fun w hw => hΦ_eq hw)) h2
                  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 hΦ_open (B₀.wall x : ℂ) ⟨(x : ℂ), Metric.mem_ball_self hδ_x, hΦx⟩
                  refine ⟨ρ, hρ, fun u ⟨hub, huH⟩ => ?_⟩
                  have hu_sh : u - ((S₁ h₀).W s₁ : ℂ) ∈ Φ '' Metric.ball (x : ℂ) δ_x := hρ_sub (by
                    rw [Metric.mem_ball, dist_eq_norm] at hub ⊢
                    simpa [sub_sub, add_comm] using hub)
                  obtain ⟨w, hwb, hΦw⟩ := hu_sh
                  have hwH : w ∈ H := by
                    have him : 0 < (u - ((S₁ h₀).W s₁ : ℂ)).im := by simpa using huH
                    rcases lt_trichotomy w.im 0 with hlt | h0 | hgt
                    · exfalso; have := hΦ_neg w hwb hlt; rw [hΦw] at this; linarith
                    · exfalso; have := hΦ_real w hwb h0; rw [hΦw] at this; linarith
                    · exact hgt
                  have hloc_w : localCoord B₀.embed w = u - ((S₁ h₀).W s₁ : ℂ) := (hΦ_eq ⟨hwb, hwH⟩).symm.trans hΦw
                  have hval_w := localCoord_postCutEmbed_eq hA1B (fun z hz => hf0_bij.mapsTo hz) hfext_eq hwH
                  have hmo_eq : ConformalImage.mapOut A1_hull (f₀ h₀ (w + (x₁ : ℂ))) = u := by
                    have h1 := hval_w.symm.trans hloc_w; linear_combination h1
                  have hfD := hf0_bij.mapsTo (by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH)
                  refine ⟨huH, ?_⟩
                  rintro ⟨y, hy, hyeq⟩
                  have heq := (ConformalImage.isMapOut_mapOut hA1_hull).1.2.injOn ⟨hB0_isHull.1 hy.1, hy.2⟩
                    ⟨hfD.1, fun h => hfD.2 (hA1B h)⟩ (hyeq.trans hmo_eq.symm)
                  exact hfD.2 (heq ▸ hy.1)
                obtain ⟨ρ, hρ, hρ_sub⟩ := hball_sub
                rw [hv_eq] at hv
                obtain ⟨y, hyb, hyE⟩ := Metric.mem_closure_iff.1 hv ρ hρ
                exact (hρ_sub ⟨Metric.mem_ball.2 (by rwa [dist_comm]), hE_hull.1 hyE⟩).2 hyE
            · -- `x ∈ middle.flat ⊆ Ioo outer.l outer.r`: exact same argument!
              have hx_ioo : x ∈ Ioo nx.toNest.outer.l nx.toNest.outer.r :=
                ⟨nx.toNest_valid.2.2.2.2.1.trans_le hx_fl.1, hx_fl.2.trans_lt nx.toNest_valid.2.2.2.2.2.1⟩
              have hval_x : value (B₀.embed (realPt x)) = (B₀.wall x : ℂ) := by
                rw [hB0_val.2.2.2.2.2.2.2.2.2 x (Ioo_subset_Icc_self hx_ioo)]; rfl
              rw [hval_x] at hwK
              obtain ⟨v, hv, hveq⟩ := hwK
              have hv_eq : v = ((B₀.wall x + (S₁ h₀).W s₁ : ℝ) : ℂ) := by
                have h1 : v = (B₀.wall x : ℂ) + ((S₁ h₀).W s₁ : ℂ) := by linear_combination hveq
                simpa [Complex.ofReal_add] using h1
              obtain ⟨δ_x, hδ_x, hball_o⟩ := N4_1.exists_halfDisk_in_outer nx.toNest_valid hx_ioo
              obtain ⟨Φ, hΦ_diff, hΦ_inj, hΦ_eq, hΦ_real, _, hΦ_neg⟩ :=
                exists_schwarz_inj_extension_of_im_zero hδ_x
                  (hB0_val.2.2.2.2.2.2.1.mono hball_o) ((N4_1.injOn_localCoord hB0_val).mono hball_o)
                  (fun w hw => (N4_1.embed_pt hB0_val (hball_o hw)).2)
                  (fun t ht => by
                    have ht_fl : t ∈ nx.toNest.outer.flat := by
                      have hcl : realPt t ∈ closure (onSphere nx.toNest.outer.inside) :=
                        mem_closure_of_tendsto (f := fun n : ℕ => pt ((t : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I))
                          (OnePoint.continuous_coe.continuousAt.tendsto.comp (by
                            simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat |>.mul tendsto_const_nhds)))
                          (Filter.eventually_atTop.2 ⟨⌈1 / (δ_x - |t - x|)⌉₊ + 1, fun n hn => by
                            refine ⟨_, hball_o ⟨Metric.mem_ball.2 ?_, by change 0 < _; simp; positivity⟩, rfl⟩
                            rw [dist_eq_norm]
                            have hlt : |t - x| < δ_x := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
                            have hpos : 0 < δ_x - |t - x| := sub_pos.2 hlt
                            have h1 : 1 / ((n : ℝ) + 1) < δ_x - |t - x| := by
                              rw [div_lt_iff₀ (by positivity)]
                              have hceil : 1 / (δ_x - |t - x|) ≤ (⌈1 / (δ_x - |t - x|)⌉₊ : ℝ) := Nat.le_ceil _
                              have hn' : (⌈1 / (δ_x - |t - x|)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
                              linarith [(div_lt_iff₀ hpos).1 (hceil.trans_lt (by linarith : _ < (n : ℝ) + 1))]
                            have hsub : ((t : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I) - (x : ℂ) =
                                ((t - x : ℝ) : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I := by push_cast; ring
                            rw [hsub]
                            calc ‖((t - x : ℝ) : ℂ) + ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I‖
                                ≤ |t - x| + 1 / ((n : ℝ) + 1) := (norm_add_le _ _).trans (by simp [abs_of_pos (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)])
                              _ < δ_x := by linarith⟩)
                      have hnot_in : realPt t ∉ onSphere nx.toNest.outer.inside := by
                        rintro ⟨w, hw, heq⟩; have := OnePoint.coe_injective heq
                        have hwH : 0 < w.im := nx.toNest_valid.2.2.1.2.2.1.1 hw; rw [← this] at hwH; simp at hwH
                      have hfr : realPt t ∈ frontier (onSphere nx.toNest.outer.inside) :=
                        ⟨hcl, by rwa [(N6_3Nest.isOpen_pt_image nx.toNest.outer.inside.isOpen).interior_eq]⟩
                      rw [nx.toNest_valid.2.2.1.2.2.2.2.2.2.1] at hfr
                      rcases hfr with he | ⟨y, hy, hyeq⟩
                      · rcases nx.toNest_valid.2.2.1.2.2.1.1.2.2.2 he with hH | h0 | h1'
                        · obtain ⟨w, hwH, hweq⟩ := hH; have := OnePoint.coe_injective hweq; rw [← this] at hwH; simp at hwH
                        · have := Complex.ofReal_injective (OnePoint.coe_injective (h0.trans nx.toNest_valid.2.2.1.2.2.2.1))
                          exact this ▸ ⟨le_rfl, (nx.toNest_valid.2.2.1.1.trans nx.toNest_valid.2.2.1.2.1).le⟩
                        · have := Complex.ofReal_injective (OnePoint.coe_injective (h1'.trans nx.toNest_valid.2.2.1.2.2.2.2.1))
                          exact this ▸ ⟨(nx.toNest_valid.2.2.1.1.trans nx.toNest_valid.2.2.1.2.1).le, le_rfl⟩
                      · exact Complex.ofReal_injective (OnePoint.coe_injective hyeq) ▸ hy
                    have hc := hB0_val.2.2.1 (realPt t) (N4_1.realPt_mem_closure nx.toNest_valid.2.2.1 ht_fl)
                    rw [hB0_val.2.2.2.2.2.2.2.2.2 t ht_fl] at hc
                    have hcv : ContinuousAt value (realPt (B₀.wall t)) := SphereRiemann.continuousAt_value _
                    simpa [realPt] using (Complex.continuous_im.continuousAt.comp hcv).tendsto.comp
                      (hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds,
                        Filter.eventually_of_mem (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by
                          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))) ▸ self_mem_nhdsWithin) fun w hw =>
                          subset_closure ⟨w, hball_o hw, rfl⟩⟩)))
              have hΦ_open : IsOpen (Φ '' Metric.ball (x : ℂ) δ_x) :=
                QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball hΦ_diff hΦ_inj
              have hΦx : Φ (x : ℂ) = (B₀.wall x : ℂ) := by
                have h1 : Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (Φ (x : ℂ))) :=
                  (hΦ_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_x))).tendsto.mono_left nhdsWithin_le_nhds
                have h2 : Tendsto (localCoord B₀.embed) (𝓝[H] (x : ℂ)) (𝓝 (B₀.wall x : ℂ)) := by
                  have hc := hB0_val.2.2.1 (realPt x) (N4_1.realPt_mem_closure nx.toNest_valid.2.2.1 (Ioo_subset_Icc_self hx_ioo))
                  rw [hB0_val.2.2.2.2.2.2.2.2.2 x (Ioo_subset_Icc_self hx_ioo)] at hc
                  exact (SphereRiemann.continuousAt_value _).tendsto.comp (hc.tendsto.comp (tendsto_nhdsWithin_iff.2
                    ⟨(OnePoint.continuous_coe.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds,
                     Filter.eventually_of_mem (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_x))) ▸ self_mem_nhdsWithin)
                       fun w hw => subset_closure ⟨w, hball_o hw, rfl⟩⟩))
                haveI : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
                exact tendsto_nhds_unique (h1.congr' (Filter.eventually_of_mem
                  (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_x))) ▸ self_mem_nhdsWithin)
                  fun w hw => hΦ_eq hw)) h2
              obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 hΦ_open (B₀.wall x : ℂ) ⟨(x : ℂ), Metric.mem_ball_self hδ_x, hΦx⟩
              rw [hv_eq] at hv
              obtain ⟨y, hyb, hyE⟩ := Metric.mem_closure_iff.1 hv ρ hρ
              have hy_sh : y - ((S₁ h₀).W s₁ : ℂ) ∈ Φ '' Metric.ball (x : ℂ) δ_x := hρ_sub (by
                rw [Metric.mem_ball, dist_eq_norm] at hyb ⊢; simpa [sub_sub, add_comm] using hyb)
              obtain ⟨w, hwb, hΦw⟩ := hy_sh
              have hwH : w ∈ H := by
                have him : 0 < (y - ((S₁ h₀).W s₁ : ℂ)).im := by simpa using hE_hull.1 hyE
                rcases lt_trichotomy w.im 0 with hlt | h0 | hgt
                · exfalso; have := hΦ_neg w hwb hlt; rw [hΦw] at this; linarith
                · exfalso; have := hΦ_real w hwb h0; rw [hΦw] at this; linarith
                · exact hgt
              have hmo_eq : ConformalImage.mapOut A1_hull (f₀ h₀ (w + (x₁ : ℂ))) = y := by
                have h1 := (localCoord_postCutEmbed_eq hA1B (fun z hz => hf0_bij.mapsTo hz) hfext_eq hwH).symm.trans ((hΦ_eq ⟨hwb, hwH⟩).symm.trans hΦw)
                linear_combination h1
              have hfD := hf0_bij.mapsTo (by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH)
              obtain ⟨y', hy', hyeq'⟩ := hyE
              have heq := (ConformalImage.isMapOut_mapOut hA1_hull).1.2.injOn ⟨hB0_isHull.1 hy'.1, hy'.2⟩
                ⟨hfD.1, fun h => hfD.2 (hA1B h)⟩ (hyeq'.trans hmo_eq.symm)
              exact hfD.2 (heq ▸ hy'.1)
        -- Connect `M_1 ∩ H` to a far point in `H \ K_2` via a vertical ray in `f₀ h₀`-coordinates!
        obtain ⟨R_K, hRK⟩ := hK2_comp.isBounded.subset_closedBall (0 : ℂ)
        obtain ⟨z_m, hzm_in⟩ : (points nx.toNest.middle.inside).Nonempty := by
          -- `nx.m₂.insideSet` is nonempty!
          refine ⟨((nx.m₂.hNeck : ℝ) / 2 : ℂ) * Complex.I, ?_⟩
          rw [show points nx.toNest.middle.inside = nx.m₂.insideSet from nx.m₂.isOpen_insideSet.interior_eq]
          left; refine ⟨by simp [nx.hv₂.1], by simp [nx.hv₂.1], by simp [half_pos nx.hv₂.2.1], by simp; linarith [nx.hv₂.2.1]⟩
        -- Since `g₁ ∘ f₀ h₀ : H ≃ H \ (E_hull - W s₁)` is surjective onto `H \ (E_hull - W s₁)` (unbounded!),
        -- pick `w_far ∈ H` with `‖g₁ (f₀ h₀ (w_far + x₁))‖ > max R_K 0 + 2`, and connect `z_m` to `w_far` by a line segment in `H`!
        let R_big := max R_K 0 + 3
        have hfar_in : ((R_big : ℝ) : ℂ) * Complex.I + ((S₁ h₀).W s₁ : ℂ) ∈ QuantumZipper.H \ E_hull := by
          refine ⟨by change 0 < _; simp; positivity, fun hm => ?_⟩
          have h1 := hRK ⟨_, subset_closure hm, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right] at h1
          have hnorm : ‖((R_big : ℝ) : ℂ) * Complex.I + ((S₁ h₀).W s₁ : ℂ) - ((S₁ h₀).W s₁ : ℂ)‖ = R_big := by
            rw [add_sub_cancel_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [hnorm] at h1; linarith [le_max_left R_K 0]
        obtain ⟨y_far, hy_far_D, hy_far_mo⟩ := (ConformalImage.isMapOut_mapOut hA1_hull).1.2.surjOn hfar_in.1
        have hy_far_B : y_far ∈ QuantumZipper.H \ B_0 := ⟨hy_far_D.1, fun hb => hfar_in.2 ⟨y_far, ⟨hb, hy_far_D.2⟩, hy_far_mo⟩⟩
        obtain ⟨w_far_raw, hw_far_H, hw_far_eq⟩ := hf0_bij.surjOn hy_far_B
        let w_far := w_far_raw - (x₁ : ℂ)
        let seg_H : ℝ → ℂ := fun t => (1 - (t : ℂ)) * z_m + (t : ℂ) * w_far
        let γ : Set ℂ := (fun t => g₁ (f₀ h₀ (seg_H t + (x₁ : ℂ)))) '' unitInterval
        have hseg_H : ∀ t ∈ unitInterval, seg_H t + (x₁ : ℂ) ∈ H := fun t ht => by
          have hzH : z_m ∈ H := nx.toNest_valid.2.1.2.2.1.1 hzm_in
          have hwH : w_far ∈ H := by change 0 < (w_far_raw - (x₁ : ℂ)).im; simpa using hw_far_H
          change 0 < (seg_H t + (x₁ : ℂ)).im
          simp only [seg_H, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero,
            zero_mul, add_zero, Complex.ofReal_im, mul_zero]
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simpa using hzH
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hzH.le) (mul_pos ht0 hwH)
        have hγ_cont : ContinuousOn (fun t : ℝ => g₁ (f₀ h₀ (seg_H t + (x₁ : ℂ)))) unitInterval :=
          (((ConformalImage.isMapOut_mapOut hA1_hull).1.1.continuousOn.comp
            (hf0_d.continuousOn.comp ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const
              |>.add (Complex.continuous_ofReal.mul continuous_const) |>.add continuous_const).continuousOn hseg_H)
            (fun t ht => ⟨(hf0_bij.mapsTo (hseg_H t ht)).1, fun h => (hf0_bij.mapsTo (hseg_H t ht)).2 (hA1B h)⟩)).sub
            continuousOn_const)
        have hγ_comp : IsCompact γ := isCompact_Icc.image_of_continuousOn hγ_cont
        have hγ_H : γ ⊆ QuantumZipper.H := by
          rintro _ ⟨t, ht, rfl⟩
          change 0 < (ConformalImage.mapOut A1_hull (f₀ h₀ (seg_H t + (x₁ : ℂ))) - ((S₁ h₀).W s₁ : ℂ)).im
          simpa using (ConformalImage.isMapOut_mapOut hA1_hull).1.2.mapsTo
            ⟨(hf0_bij.mapsTo (hseg_H t ht)).1, fun h => (hf0_bij.mapsTo (hseg_H t ht)).2 (hA1B h)⟩
        have hγ_disj : Disjoint K_2 γ := Set.disjoint_left.2 fun w hwK hwγ => by
          obtain ⟨t, ht, rfl⟩ := hwγ
          obtain ⟨v, hv, hveq⟩ := hwK
          have hfD := hf0_bij.mapsTo (hseg_H t ht)
          have hveq' : v = ConformalImage.mapOut A1_hull (f₀ h₀ (seg_H t + (x₁ : ℂ))) := by linear_combination hveq
          have hv_in : ConformalImage.mapOut A1_hull (f₀ h₀ (seg_H t + (x₁ : ℂ))) ∈ QuantumZipper.H \ E_hull := by
            refine ⟨(ConformalImage.isMapOut_mapOut hA1_hull).1.2.mapsTo ⟨hfD.1, fun h => hfD.2 (hA1B h)⟩, ?_⟩
            rintro ⟨y, hy, hyeq⟩
            exact hfD.2 ((ConformalImage.isMapOut_mapOut hA1_hull).1.2.injOn ⟨hB0_isHull.1 hy.1, hy.2⟩
              ⟨hfD.1, fun h => hfD.2 (hA1B h)⟩ hyeq ▸ hy.1)
          have hcl_open : Disjoint (QuantumZipper.H \ E_hull) (closure E_hull) :=
            hE_hull.isOpen.disjoint_right.2 Set.disjoint_sdiff_left
          exact Set.disjoint_left.1 hcl_open hv_in (hveq' ▸ hv)
        have hM1_H_ne : (M_1 ∩ QuantumZipper.H).Nonempty := by
          refine ⟨g₁ (f₀ h₀ (z_m + (x₁ : ℂ))), ⟨pt (g₁ (f₀ h₀ (z_m + (x₁ : ℂ)))),
            ⟨pt z_m, subset_closure ⟨z_m, hzm_in, rfl⟩, ?_⟩, rfl⟩, hγ_H ⟨0, unitInterval.zero_mem, by simp [seg_H]⟩⟩
          have h1 := localCoord_postCutEmbed_eq hA1B (fun w hw => hf0_bij.mapsTo hw) hfext_eq (nx.toNest_valid.2.1.2.2.1.1 hzm_in)
          exact (N74_1Full.pt_value (fun h => hB0_val.2.2.2.2.2.1 (h ▸ ⟨pt z_m, N4_1.closure_middle_subset_outer nx.toNest_valid (subset_closure ⟨z_m, hzm_in, rfl⟩), rfl⟩))).symm.trans (congrArg pt h1)
        have hM1_conn : IsPreconnected ((M_1 ∩ QuantumZipper.H) ∪ γ) := by
          -- `M_1 ∩ H` is the continuous image of connected `nx.m₂.insideSet` (actually `M_1 ∩ H = g₁ (f₀ h₀ (nx.middle.inside ∪ middle.edge ∩ H))`,
          -- which is `closure(middle.inside) ∩ H` mapped by `B₀.embed`, preconnected!) meeting `γ` at `t = 0`!
          have hzm_mem : g₁ (f₀ h₀ (z_m + (x₁ : ℂ))) ∈ (M_1 ∩ QuantumZipper.H) ∩ γ :=
            ⟨hM1_H_ne.choose_spec |> fun _ => ⟨⟨pt (g₁ (f₀ h₀ (z_m + (x₁ : ℂ)))),
              ⟨pt z_m, subset_closure ⟨z_m, hzm_in, rfl⟩, by
                have h1 := localCoord_postCutEmbed_eq hA1B (fun w hw => hf0_bij.mapsTo hw) hfext_eq (nx.toNest_valid.2.1.2.2.1.1 hzm_in)
                exact (N74_1Full.pt_value (fun h => hB0_val.2.2.2.2.2.1 (h ▸ ⟨pt z_m, N4_1.closure_middle_subset_outer nx.toNest_valid (subset_closure ⟨z_m, hzm_in, rfl⟩), rfl⟩))).symm.trans (congrArg pt h1)⟩, rfl⟩,
              hγ_H ⟨0, unitInterval.zero_mem, by simp [seg_H]⟩⟩, ⟨0, unitInterval.zero_mem, by simp [seg_H]⟩⟩
          -- `M_1 ∩ H` is preconnected because `nx.toNest.middle.inside ⊆ preimage ⊆ closure nx.toNest.middle.inside`!
          have hM1H_pre : IsPreconnected (M_1 ∩ QuantumZipper.H) := by
            have hmid_conn : IsPreconnected (points nx.toNest.middle.inside) :=
              (nx.toNest_valid.2.1.2.2.2.2.2.1.1).preimage_pt |> fun _ =>
                (nx.m₂.isConnected_insideSet nx.hv₂).isPreconnected |> fun hc => by
                  rwa [show points nx.toNest.middle.inside = nx.m₂.insideSet from nx.m₂.isOpen_insideSet.interior_eq]
            have hsub1 : (fun w => g₁ (f₀ h₀ (w + (x₁ : ℂ)))) '' points nx.toNest.middle.inside ⊆ M_1 ∩ QuantumZipper.H := by
              rintro _ ⟨w, hw, rfl⟩
              have h1 := localCoord_postCutEmbed_eq hA1B (fun u hu => hf0_bij.mapsTo hu) hfext_eq (nx.toNest_valid.2.1.2.2.1.1 hw)
              refine ⟨⟨pt (g₁ (f₀ h₀ (w + (x₁ : ℂ)))), ⟨pt w, subset_closure ⟨w, hw, rfl⟩,
                (N74_1Full.pt_value (fun h => hB0_val.2.2.2.2.2.1 (h ▸ ⟨pt w, N4_1.closure_middle_subset_outer nx.toNest_valid (subset_closure ⟨w, hw, rfl⟩), rfl⟩))).symm.trans (congrArg pt h1)⟩, rfl⟩,
                by change 0 < _; simpa using (ConformalImage.isMapOut_mapOut hA1_hull).1.2.mapsTo
                  ⟨(hf0_bij.mapsTo (hW_sub (hsub_x ⟨w, hw, rfl⟩))).1, fun h => (hf0_bij.mapsTo (hW_sub (hsub_x ⟨w, hw, rfl⟩))).2 (hA1B h)⟩⟩
            have hsub2 : M_1 ∩ QuantumZipper.H ⊆ closure ((fun w => g₁ (f₀ h₀ (w + (x₁ : ℂ)))) '' points nx.toNest.middle.inside) := by
              rintro y ⟨⟨p, ⟨u, hu_cl, rfl⟩, rfl⟩, hyH⟩
              -- `u ∈ closure (onSphere middle.inside)`, so a sequence `pt (w_n) ∈ onSphere middle.inside` tends to `u`,
              -- hence `value (B₀.embed (pt (w_n))) = g₁ (f₀ h₀ (w_n + x₁)) → value (B₀.embed u)`!
              have hp_ne : B₀.embed u ≠ pole := fun h => hB0_val.2.2.2.2.2.1 (h ▸ ⟨u, N4_1.closure_middle_subset_outer nx.toNest_valid hu_cl, rfl⟩)
              have hc : ContinuousWithinAt (value ∘ B₀.embed) (closure (onSphere nx.toNest.middle.inside)) u :=
                (by rw [← N74_1Full.pt_value hp_ne]; exact SphereRiemann.continuousAt_value _).comp_continuousWithinAt
                  (hB0_val.2.2.1.mono (N4_1.closure_middle_subset_outer nx.toNest_valid) u hu_cl)
              have hmem_cl := mem_closure_image_of_mem_closure_within hc subset_closure hu_cl
              refine closure_mono ?_ hmem_cl
              rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
              exact ⟨w, hw, (localCoord_postCutEmbed_eq hA1B (fun v hv => hf0_bij.mapsTo hv) hfext_eq (nx.toNest_valid.2.1.2.2.1.1 hw)).symm⟩
            exact (hmid_conn.image _ (((ConformalImage.isMapOut_mapOut hA1_hull).1.1.continuousOn.comp
              (hf0_d.continuousOn.comp (continuousOn_id.add continuousOn_const) fun w hw => hW_sub (hsub_x ⟨w, hw, rfl⟩))
              fun w hw => ⟨(hf0_bij.mapsTo (hW_sub (hsub_x ⟨w, hw, rfl⟩))).1, fun h => (hf0_bij.mapsTo (hW_sub (hsub_x ⟨w, hw, rfl⟩))).2 (hA1B h)⟩).sub continuousOn_const)).subset_closure hsub1 hsub2
          exact hM1H_pre.union' ⟨_, hzm_mem⟩ (isPreconnected_Icc.image _ hγ_cont)
        have hγ_far : ∃ z ∈ γ, ∀ w ∈ K_2, ‖w‖ + 1 < ‖z‖ := by
          refine ⟨g₁ (f₀ h₀ (seg_H 1 + (x₁ : ℂ))), ⟨1, unitInterval.one_mem, rfl⟩, fun w hw => ?_⟩
          have hseg1 : seg_H 1 + (x₁ : ℂ) = w_far_raw := by simp [seg_H, w_far]
          rw [hseg1, hw_far_eq]
          have hg1_far : g₁ y_far = ((R_big : ℝ) : ℂ) * Complex.I := by simp [g₁, hy_far_mo]
          rw [hg1_far, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hw_le : ‖w‖ ≤ R_K := by have := hRK hw; rwa [Metric.mem_closedBall, dist_zero_right] at this
          linarith [le_max_left R_K 0]
        obtain ⟨q, hK2_q, hdisj_q, hM1_q⟩ :=
          exists_preHullSpec_enclosing hK2_comp hK2_prec hM1_comp hγ_comp h0_M1 hM1_conn hM1_H_ne hγ_H hγ_far hK2_disj_M1 hγ_disj
        -- Now `q.invMap : H ≃ H \ q.hull` maps `H` into `H \ K_2 = g₁ '' (H \ B_0) ⊆ g₁ '' (points z.1)`,
        -- and `q.invMap⁻¹ '' M_1` is compact in `H ∪ Ioo (-r_q') r_q'`!
        -- Pick `m : MushroomNestSpec` covering `q.invMap⁻¹ '' M_1` inside `m.toNest.inner.inside` with `q.toLaunch w_re`
        -- valid on `m.toNest` and matching `Word.bare` on `m.toNest`!
        -- Wait: `q.invMap` maps `0 ↦ 0` and extends holomorphically across `(-r_q', r_q')` (since `Disjoint (ball 0 q.r) (ballCompactOf q.S)`!).
        have hq_hull := q.isHPHull
        have hq_mo := ConformalImage.isMapOut_mapOut hq_hull
        have hq_disj_hull : Disjoint (Metric.ball (0 : ℂ) (q.r : ℝ)) q.hull := by
          -- Every point of `ball 0 q.r ∩ H` is connected to `M_1 ∩ H ⊆ H \ q.hull`? Better: `ball 0 q.r ∩ H` meets `M_1 ∩ H` (since `0 ∈ M_1` and `B₀.embed '' middle.inside` approaches `0`!)
          refine Set.disjoint_left.2 fun w hwb hwh => ?_
          have hwH : w ∈ QuantumZipper.H := hq_hull.1 hwh
          -- `ball 0 q.r ∩ H` is convex (hence connected) and disjoint from `ballCompactOf q.S ∪ lowerHalf`, and meets `M_1 ∩ H ⊆ H \ q.hull`!
          obtain ⟨u_m, hum_in, hum_ball⟩ : ∃ u ∈ M_1 ∩ QuantumZipper.H, u ∈ Metric.ball (0 : ℂ) (q.r : ℝ) := by
            have h0_cl : (0 : ℂ) ∈ closure (M_1 ∩ QuantumZipper.H) := by
              have hlim : Tendsto (fun n : ℕ => g₁ (f₀ h₀ (((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I + (x₁ : ℂ)))) atTop (𝓝 0) := by
                have hc := hB0_val.2.2.1 (pt 0) (N4_1.realPt_mem_closure nx.toNest_valid.2.2.1 ⟨nx.toNest_valid.2.2.1.1.le, nx.toNest_valid.2.2.1.2.1.le⟩)
                rw [hB0_val.2.1] at hc
                have hcv : ContinuousAt value (pt 0) := SphereRiemann.continuousAt_value _
                have h1 := hcv.tendsto.comp (hc.tendsto.comp (tendsto_nhdsWithin_iff.2
                  ⟨OnePoint.continuous_coe.continuousAt.tendsto.comp (by
                    simpa using ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul tendsto_const_nhds),
                   Filter.eventually_atTop.2 ⟨⌈1 / (nx.m₂.hNeck : ℝ)⌉₊ + 1, fun n hn => by
                     refine subset_closure ⟨((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I, ?_, rfl⟩
                     have hlt : 1 / ((n : ℝ) + 1) < (nx.m₂.hNeck : ℝ) := by
                       rw [div_lt_iff₀ (by positivity)]
                       have hceil : 1 / (nx.m₂.hNeck : ℝ) ≤ (⌈1 / (nx.m₂.hNeck : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
                       have hn' : (⌈1 / (nx.m₂.hNeck : ℝ)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
                       linarith [(div_lt_iff₀ nx.hv₂.2.1).1 (hceil.trans_lt (by linarith : _ < (n : ℝ) + 1))]
                     have hmem_m2 : ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I ∈ points nx.toNest.middle.inside := by
                       rw [show points nx.toNest.middle.inside = nx.m₂.insideSet from nx.m₂.isOpen_insideSet.interior_eq]
                       left; refine ⟨by simp [nx.hv₂.1], by simp [nx.hv₂.1], by simp; positivity, by simp; exact hlt⟩
                     exact N4_1.middle_subset_outer nx.toNest_valid hmem_m2⟩⟩))
                refine h1.congr' (Filter.eventually_atTop.2 ⟨⌈1 / (nx.m₂.hNeck : ℝ)⌉₊ + 1, fun n hn => ?_⟩)
                exact localCoord_postCutEmbed_eq hA1B (fun z hz => hf0_bij.mapsTo hz) hfext_eq (by change 0 < _; simp; positivity)
              exact mem_closure_of_tendsto hlim (Filter.eventually_atTop.2 ⟨⌈1 / (nx.m₂.hNeck : ℝ)⌉₊ + 1, fun n hn => by
                have hlt : 1 / ((n : ℝ) + 1) < (nx.m₂.hNeck : ℝ) := by
                  rw [div_lt_iff₀ (by positivity)]
                  have hceil : 1 / (nx.m₂.hNeck : ℝ) ≤ (⌈1 / (nx.m₂.hNeck : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
                  have hn' : (⌈1 / (nx.m₂.hNeck : ℝ)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
                  linarith [(div_lt_iff₀ nx.hv₂.2.1).1 (hceil.trans_lt (by linarith : _ < (n : ℝ) + 1))]
                have hmem_m2 : ((1 / ((n : ℝ) + 1)) : ℂ) * Complex.I ∈ points nx.toNest.middle.inside := by
                  rw [show points nx.toNest.middle.inside = nx.m₂.insideSet from nx.m₂.isOpen_insideSet.interior_eq]
                  left; refine ⟨by simp [nx.hv₂.1], by simp [nx.hv₂.1], by simp; positivity, by simp; exact hlt⟩
                have h1 := localCoord_postCutEmbed_eq hA1B (fun z hz => hf0_bij.mapsTo hz) hfext_eq (by change 0 < _; simp; positivity)
                exact ⟨⟨pt _, ⟨pt _, subset_closure ⟨_, hmem_m2, rfl⟩,
                  (N74_1Full.pt_value (fun h => hB0_val.2.2.2.2.2.1 (h ▸ ⟨pt _, N4_1.closure_middle_subset_outer nx.toNest_valid (subset_closure ⟨_, hmem_m2, rfl⟩), rfl⟩))).symm.trans (congrArg pt h1)⟩, rfl⟩,
                  by change 0 < _; simpa using (ConformalImage.isMapOut_mapOut hA1_hull).1.2.mapsTo
                    ⟨(hf0_bij.mapsTo (hW_sub (hsub_x ⟨_, hmem_m2, rfl⟩))).1, fun h => (hf0_bij.mapsTo (hW_sub (hsub_x ⟨_, hmem_m2, rfl⟩))).2 (hA1B h)⟩⟩⟩)
            exact mem_closure_iff.1 h0_cl (Metric.ball 0 q.r) Metric.isOpen_ball (Metric.mem_ball_self q.hr) |> fun ⟨u, hub, hum⟩ => ⟨u, hum, hub⟩
          have hsub_c : Metric.ball (0 : ℂ) (q.r : ℝ) ∩ QuantumZipper.H ⊆ (ballCompactOf q.S ∪ Restart.lowerHalf)ᶜ :=
            fun u ⟨hub, huH⟩ hbad => hbad.elim (fun hb => Set.disjoint_left.1 q.hdisj hub hb) (fun hl => by change u.im ≤ 0 at hl; change 0 < u.im at huH; linarith)
          have hce := connectedComponentIn_eq (((convex_ball (0 : ℂ) (q.r : ℝ)).inter (convex_halfSpace_im_gt 0)).isPreconnected.subset_connectedComponentIn
            ⟨hwb, hwH⟩ hsub_c ⟨hum_ball, hum_in.2⟩)
          exact (hM1_q hum_in).2 ⟨hum_in.2, hce ▸ hwh.2⟩
        -- Now build the rational Möbius symmetrizer `c_q : ℚ` and `m : MushroomNestSpec`, `C_qm : Corridor`!
        -- `B₀.wall '' nx.toNest.middle.flat` is a compact interval `[u_L0, u_R0]` (`u_L0 < 0 < u_R0`) inside
        -- the open real interval `I_0 := B₀.wall '' Ioo nx.toNest.outer.l nx.toNest.outer.r ∩ {t | (t : ℂ) ∉ ballCompactOf q.S}`!
        -- In fact, `M_1 ∩ ℝ = B₀.wall '' nx.toNest.middle.flat` is disjoint from `ballCompactOf q.S`, so by compactness
        -- there exist `t_L < nx.toNest.middle.l < 0 < nx.toNest.middle.r < t_R` with `Icc t_L t_R ⊆ Ioo nx.toNest.outer.l nx.toNest.outer.r`
        -- such that `Icc (B₀.wall t_L) (B₀.wall t_R)` is disjoint from `ballCompactOf q.S` (hence from `closure q.hull`!).
        have hmid_sub_out : Icc nx.toNest.middle.l nx.toNest.middle.r ⊆ Ioo nx.toNest.outer.l nx.toNest.outer.r :=
          fun t ht => ⟨nx.toNest_valid.2.2.2.2.1.trans_le ht.1, ht.2.trans_lt nx.toNest_valid.2.2.2.2.2.1⟩
        have hwall_cont : ContinuousOn B₀.wall nx.toNest.outer.flat := fun t ht => by
          have hc := (SphereRiemann.continuousAt_value _).comp_continuousWithinAt
            (hB0_val.2.2.1 (realPt t) (N4_1.realPt_mem_closure nx.toNest_valid.2.2.1 ht))
          have h1 := Complex.continuous_re.continuousAt.comp_continuousWithinAt
            (hc.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn.continuousWithinAt
              (fun s hs => N4_1.realPt_mem_closure nx.toNest_valid.2.2.1 hs))
          exact h1.congr (fun s hs => by simp [Launch.wall, hB0_val.2.2.2.2.2.2.2.2.2 s hs]) (by simp [Launch.wall, hB0_val.2.2.2.2.2.2.2.2.2 t ht])
        have hwall_0 : B₀.wall 0 = 0 := by
          unfold Launch.wall; rw [show realPt 0 = pt 0 from rfl, hB0_val.2.1]; rfl
        have hwall_disj_mid : ∀ t ∈ nx.toNest.middle.flat, (B₀.wall t : ℂ) ∉ ballCompactOf q.S := fun t ht hmem => by
          have hM1 : (B₀.wall t : ℂ) ∈ M_1 :=
            ⟨realPt (B₀.wall t), ⟨realPt t, N4_1.realPt_mem_closure nx.toNest_valid.2.1 ht,
              hB0_val.2.2.2.2.2.2.2.2.2 t (Ioo_subset_Icc_self (hmid_sub_out ht))⟩, rfl⟩
          exact Set.disjoint_left.1 hdisj_q hmem (Or.inl hM1)
        have hopen_free_t : IsOpen {t : ℝ | t ∈ Ioo nx.toNest.outer.l nx.toNest.outer.r ∧ (B₀.wall t : ℂ) ∉ ballCompactOf q.S} := by
          have hsub : {t : ℝ | t ∈ Ioo nx.toNest.outer.l nx.toNest.outer.r ∧ (B₀.wall t : ℂ) ∉ ballCompactOf q.S} =
              Ioo nx.toNest.outer.l nx.toNest.outer.r ∩ {t | (B₀.wall t : ℂ) ∈ (ballCompactOf q.S)ᶜ} := rfl
          rw [hsub]
          exact isOpen_iff_mem_nhds.2 fun t ⟨ht_o, ht_c⟩ => by
            have hc := (Complex.continuous_ofReal.continuousAt.comp ((hwall_cont t (Ioo_subset_Icc_self ht_o)).continuousAt
              (mem_of_superset (isOpen_Ioo.mem_nhds ht_o) Ioo_subset_Icc_self)))
            exact inter_mem (isOpen_Ioo.mem_nhds ht_o) (hc ((isCompact_ballCompactOf q.S).isClosed.isOpen_compl.mem_nhds ht_c))
        have hex_ext_t : ∃ t_L t_R : ℝ,
            nx.toNest.outer.l < t_L ∧ t_L < nx.toNest.middle.l ∧ nx.toNest.middle.r < t_R ∧ t_R < nx.toNest.outer.r ∧
            ∀ t ∈ Icc t_L t_R, (B₀.wall t : ℂ) ∉ ballCompactOf q.S := by
          obtain ⟨ε₁, hε₁, h1⟩ := Metric.isOpen_iff.1 hopen_free_t nx.toNest.middle.l ⟨hmid_sub_out ⟨le_rfl, (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le⟩,
            hwall_disj_mid _ ⟨le_rfl, (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le⟩⟩
          obtain ⟨ε₂, hε₂, h2⟩ := Metric.isOpen_iff.1 hopen_free_t nx.toNest.middle.r ⟨hmid_sub_out ⟨(nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le, le_rfl⟩,
            hwall_disj_mid _ ⟨(nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le, le_rfl⟩⟩
          let t_L := nx.toNest.middle.l - min (ε₁ / 2) ((nx.toNest.middle.l - nx.toNest.outer.l) / 2)
          let t_R := nx.toNest.middle.r + min (ε₂ / 2) ((nx.toNest.outer.r - nx.toNest.middle.r) / 2)
          have hpos1 : 0 < min (ε₁ / 2) ((nx.toNest.middle.l - nx.toNest.outer.l) / 2) :=
            lt_min (half_pos hε₁) (half_pos (sub_pos.2 nx.toNest_valid.2.2.2.2.1))
          have hpos2 : 0 < min (ε₂ / 2) ((nx.toNest.outer.r - nx.toNest.middle.r) / 2) :=
            lt_min (half_pos hε₂) (half_pos (sub_pos.2 nx.toNest_valid.2.2.2.2.2.1))
          refine ⟨t_L, t_R, by linarith [min_le_right (ε₁ / 2) ((nx.toNest.middle.l - nx.toNest.outer.l) / 2)], by linarith,
            by linarith, by linarith [min_le_right (ε₂ / 2) ((nx.toNest.outer.r - nx.toNest.middle.r) / 2)], fun t ht => ?_⟩
          by_cases htl : t < nx.toNest.middle.l
          · exact (h1 (Metric.mem_ball.2 (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1, min_le_left (ε₁ / 2) ((nx.toNest.middle.l - nx.toNest.outer.l) / 2)], by linarith⟩))).2
          · by_cases htr : nx.toNest.middle.r < t
            · exact (h2 (Metric.mem_ball.2 (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [ht.2, min_le_left (ε₂ / 2) ((nx.toNest.outer.r - nx.toNest.middle.r) / 2)]⟩))).2
            · exact hwall_disj_mid t ⟨not_lt.1 htl, not_lt.1 htr⟩
        obtain ⟨t_L, t_R, htL_gt, htL_lt, htR_gt, htR_lt, htLR_disj⟩ := hex_ext_t
        -- Every `x ∈ Icc (B₀.wall t_L) (B₀.wall t_R)` is at positive distance `ρ_bar > 0` from `ballCompactOf q.S` (hence from `q.hull`!),
        -- so `Φ_raw := reflectMapOut (mapOut q.hull) - q.shift0` is holomorphic & injective on a neighborhood of `Icc (B₀.wall t_L) (B₀.wall t_R)`!
        let wL_ext := B₀.wall t_L; let wR_ext := B₀.wall t_R
        let wL_mid := B₀.wall nx.toNest.middle.l; let wR_mid := B₀.wall nx.toNest.middle.r
        have hwall_sm := hB0_val.2.2.2.2.2.2.2.2.1
        have hw_ord : wL_ext < wL_mid ∧ wL_mid < 0 ∧ 0 < wR_mid ∧ wR_mid < wR_ext := by
          have htL_f : t_L ∈ nx.toNest.outer.flat := ⟨htL_gt.le, (htL_lt.trans (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1)).le.trans (htR_gt.trans htR_lt).le⟩
          have hml_f : nx.toNest.middle.l ∈ nx.toNest.outer.flat := Ioo_subset_Icc_self (hmid_sub_out ⟨le_rfl, (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le⟩)
          have h0_f : (0 : ℝ) ∈ nx.toNest.outer.flat := ⟨nx.toNest_valid.2.2.1.1.le, nx.toNest_valid.2.2.1.2.1.le⟩
          have hmr_f : nx.toNest.middle.r ∈ nx.toNest.outer.flat := Ioo_subset_Icc_self (hmid_sub_out ⟨(nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le, le_rfl⟩)
          have htR_f : t_R ∈ nx.toNest.outer.flat := ⟨(htL_gt.trans (htL_lt.trans (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1))).le.trans htR_gt.le, htR_lt.le⟩
          exact ⟨hwall_sm htL_f hml_f htL_lt, hwall_0 ▸ hwall_sm hml_f h0_f nx.toNest_valid.2.1.1,
            hwall_0 ▸ hwall_sm h0_f hmr_f nx.toNest_valid.2.1.2.1, hwall_sm hmr_f htR_f htR_gt⟩
        have hIcc_wall_sub : Icc wL_ext wR_ext ⊆ B₀.wall '' Icc t_L t_R := by
          have hc_sub : ContinuousOn B₀.wall (Icc t_L t_R) := hwall_cont.mono fun t ht =>
            ⟨htL_gt.le.trans ht.1, ht.2.trans htR_lt.le⟩
          exact intermediate_value_Icc (htL_lt.le.trans ((nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le.trans htR_gt.le)) hc_sub
        have hIcc_disj_hull : ∃ ρ_I > 0, ∀ x ∈ Icc wL_ext wR_ext, Disjoint (Metric.ball (x : ℂ) ρ_I) q.hull := by
          have hcomp_I : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc wL_ext wR_ext) :=
            isCompact_Icc.image Complex.continuous_ofReal
          have hdisj_S : Disjoint ((fun x : ℝ => (x : ℂ)) '' Icc wL_ext wR_ext) (ballCompactOf q.S) :=
            Set.disjoint_left.2 fun _ ⟨x, hx, rfl⟩ hS => by
              obtain ⟨t, ht, rfl⟩ := hIcc_wall_sub hx; exact htLR_disj t ht hS
          obtain ⟨ρ_I, hρ_I, hρ_d⟩ : ∃ ρ > 0, ∀ x ∈ Icc wL_ext wR_ext, Disjoint (Metric.ball (x : ℂ) ρ) (ballCompactOf q.S) := by
            by_cases hSne : (ballCompactOf q.S).Nonempty
            · have hIne : ((fun x : ℝ => (x : ℂ)) '' Icc wL_ext wR_ext).Nonempty := ⟨0, ⟨0, ⟨(hw_ord.1.trans hw_ord.2.1).le, (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩, rfl⟩⟩
              obtain ⟨p₀, hp₀, q₀, hq₀, hmin⟩ := (hcomp_I.prod (isCompact_ballCompactOf q.S)).exists_isMinOn
                (hIne.prod hSne) continuous_dist.continuousOn
              have hpos : 0 < dist p₀ q₀ := dist_pos.2 fun h => Set.disjoint_left.1 hdisj_S hp₀ (h ▸ hq₀)
              exact ⟨dist p₀ q₀, hpos, fun x hx => Set.disjoint_left.2 fun w hw hS =>
                not_lt.2 (hmin ⟨⟨x, hx, rfl⟩, hS⟩) (by simpa [Metric.mem_ball, dist_comm] using hw)⟩
            · rw [Set.not_nonempty_iff_eq_empty] at hSne
              exact ⟨1, one_pos, fun _ _ => by simp [hSne]⟩
          refine ⟨ρ_I, hρ_I, fun x hx => Set.disjoint_left.2 fun w hwb hwh => ?_⟩
          have hwH : w ∈ QuantumZipper.H := hq_hull.1 hwh
          -- `Icc wL_ext wR_ext` plus `ball (x : ℂ) ρ_I ∩ H` is connected in `(ballCompactOf q.S ∪ lowerHalf)ᶜ` and meets `ball 0 q.r ∩ H ⊆ H \ q.hull`!
          let Tube : Set ℂ := (⋃ y ∈ Icc wL_ext wR_ext, Metric.ball (y : ℂ) ρ_I) ∩ QuantumZipper.H
          have hTube_conn : IsPreconnected Tube := by
            have hconv : Convex ℝ Tube := by
              intro u₁ hu₁ u₂ hu₂ a b ha hb hab
              refine ⟨?_, by change 0 < _; simp [Complex.add_im, Complex.mul_im]; exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hu₁.2) (mul_nonneg hb hu₂.2.le) |> fun _ => by
                rcases eq_or_lt_of_le ha with rfl | ha'
                · have hb1 : b = 1 := by linarith
                  subst hb1; simpa using hu₂.2
                · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu₁.2) (mul_nonneg hb hu₂.2.le)⟩
              obtain ⟨y₁, hy₁, h1⟩ := mem_iUnion₂.1 hu₁.1
              obtain ⟨y₂, hy₂, h2⟩ := mem_iUnion₂.1 hu₂.1
              refine mem_iUnion₂.2 ⟨a * y₁ + b * y₂, (convex_Icc wL_ext wR_ext) hy₁ hy₂ ha hb hab, ?_⟩
              rw [Metric.mem_ball, dist_eq_norm] at h1 h2 ⊢
              have hsub : (a • u₁ + b • u₂) - ((a * y₁ + b * y₂ : ℝ) : ℂ) = a • (u₁ - (y₁ : ℂ)) + b • (u₂ - (y₂ : ℂ)) := by
                simp only [Complex.real_smul]; push_cast; ring
              rw [hsub]
              calc ‖a • (u₁ - (y₁ : ℂ)) + b • (u₂ - (y₂ : ℂ))‖
                  ≤ a * ‖u₁ - (y₁ : ℂ)‖ + b * ‖u₂ - (y₂ : ℂ)‖ := (norm_add_le _ _).trans (by simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb])
                _ < a * ρ_I + b * ρ_I := by
                  rcases eq_or_lt_of_le ha with rfl | ha'
                  · have hb1 : b = 1 := by linarith; subst hb1; simpa using h2
                  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha') (mul_le_mul_of_nonneg_left h2.le hb)
                _ = ρ_I := by linarith
            exact hconv.isPreconnected
          have hTube_sub : Tube ⊆ (ballCompactOf q.S ∪ Restart.lowerHalf)ᶜ := fun u ⟨hu, huH⟩ hbad => by
            rcases hbad with hS | hl
            · obtain ⟨y, hy, hyb⟩ := mem_iUnion₂.1 hu; exact Set.disjoint_left.1 (hρ_d y hy) hyb hS
            · change u.im ≤ 0 at hl; change 0 < u.im at huH; linarith
          have hpt0 : ((min ρ_I (q.r : ℝ) / 2 : ℝ) : ℂ) * Complex.I ∈ Tube :=
            ⟨mem_iUnion₂.2 ⟨0, ⟨(hw_ord.1.trans hw_ord.2.1).le, (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩,
              Metric.mem_ball.2 (by rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]; exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (half_lt_self hρ_I))⟩,
             by change 0 < _; simp; exact half_pos (lt_min hρ_I q.hr)⟩
          have hpt0_ball : ((min ρ_I (q.r : ℝ) / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) (q.r : ℝ) :=
            Metric.mem_ball.2 (by rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]; exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) (half_lt_self q.hr))
          have hce := connectedComponentIn_eq (hTube_conn.subset_connectedComponentIn ⟨mem_iUnion₂.2 ⟨x, hx, hwb⟩, hwH⟩ hTube_sub hpt0)
          exact Set.disjoint_left.1 hq_disj_hull hpt0_ball ⟨hpt0.2, hce ▸ hwh.2⟩
        obtain ⟨ρ_I, hρ_I, hI_disj_hull⟩ := hIcc_disj_hull
        -- Real boundary values `bv_q(x) := (bv (mapOut q.hull) x).re - q.shift0` are strictly increasing on `Icc wL_ext wR_ext`
        -- with `bv_q 0 = 0`, `a_raw := -bv_q wL_ext > 0`, `b_raw := bv_q wR_ext > 0`, and `uL_raw := bv_q wL_mid ∈ (-a_raw, 0)`,
        -- `uR_raw := bv_q wR_mid ∈ (0, b_raw)`!
        let bv_q : ℝ → ℝ := fun x => (N29_3R.bv (ConformalImage.mapOut q.hull) x).re - q.shift0
        have hbv_strict : StrictMonoOn bv_q (Icc wL_ext wR_ext) := by
          -- Locally strictly increasing at every `x ∈ Icc wL_ext wR_ext` via `N4_1.reflectMapOut_protected`!
          have hloc_sm : ∀ x ∈ Icc wL_ext wR_ext, ∃ r > 0, StrictMonoOn bv_q (Icc wL_ext wR_ext ∩ Metric.ball x r) := fun x hx => by
            obtain ⟨hGd, hGi, hGc, _, hGr⟩ := N4_1.reflectMapOut_protected hq_hull hq_mo hρ_I (hI_disj_hull x hx)
            refine ⟨ρ_I / 4, by positivity, ?_⟩
            have hbv_eq_G : ∀ y ∈ Icc wL_ext wR_ext ∩ Metric.ball x (ρ_I / 4),
                ((bv_q y : ℝ) : ℂ) = ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (y : ℂ) - (q.shift0 : ℂ) := fun y hy => by
              have hyb : (y : ℂ) ∈ Metric.ball (x : ℂ) (ρ_I / 2) := by
                rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                exact (Metric.mem_ball.1 hy.2).trans (by linarith)
              have him0 := N29_3R.bv_im_eq_zero hq_hull hq_mo hρ_I (hI_disj_hull y hy.1)
              have hlim1 := N29_3R.tendsto_bv hq_hull hq_mo hρ_I (hI_disj_hull y hy.1)
              have hlim2 : Tendsto (ConformalImage.mapOut q.hull) (𝓝[H] (y : ℂ))
                  (𝓝 (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (y : ℂ))) :=
                ((hGd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hyb)).tendsto.mono_left nhdsWithin_le_nhds).congr'
                  (eventually_mem_nhdsWithin.mono fun w hw => ConformalImage.reflectMapOut_of_pos _ hw)
              haveI : (𝓝[H] (y : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot y
              have heq := tendsto_nhds_unique hlim1 hlim2
              apply Complex.ext <;> simp [bv_q, ← heq, him0]
            -- Continuous & injective on the real interval `Icc wL_ext wR_ext ∩ ball x (ρ_I / 4)`, and preserves orientation (`H → H`) ⇒ strictly increasing!
            have hcont_bv : ContinuousOn bv_q (Icc wL_ext wR_ext ∩ Metric.ball x (ρ_I / 4)) := fun y hy => by
              have hyb : (y : ℂ) ∈ Metric.ball (x : ℂ) (ρ_I / 2) := by
                rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                exact (Metric.mem_ball.1 hy.2).trans (by linarith)
              have h1 := (Complex.continuous_re.continuousAt.comp ((hGd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hyb)).sub continuousAt_const)).comp
                Complex.continuous_ofReal.continuousAt
              exact h1.continuousWithinAt.congr (fun s hs => by have := congrArg Complex.re (hbv_eq_G s hs); simpa using this.symm)
                (by have := congrArg Complex.re (hbv_eq_G y hy); simpa using this.symm)
            have hinj_bv : InjOn bv_q (Icc wL_ext wR_ext ∩ Metric.ball x (ρ_I / 4)) := fun y₁ hy₁ y₂ hy₂ heq => by
              have hy1b : (y₁ : ℂ) ∈ Metric.ball (x : ℂ) (ρ_I / 2) := by
                rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                exact (Metric.mem_ball.1 hy₁.2).trans (by linarith)
              have hy2b : (y₂ : ℂ) ∈ Metric.ball (x : ℂ) (ρ_I / 2) := by
                rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                exact (Metric.mem_ball.1 hy₂.2).trans (by linarith)
              have h1 : ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (y₁ : ℂ) =
                  ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (y₂ : ℂ) := by
                have := congrArg (fun r : ℝ => (r : ℂ)) heq
                rw [hbv_eq_G y₁ hy₁, hbv_eq_G y₂ hy₂] at this; exact sub_left_inj.1 this
              exact Complex.ofReal_injective (hGi hy1b hy2b h1)
            -- Positive derivative on `ℝ` (`H → H` via Cauchy-Riemann!): `deriv G (y : ℂ) = (deriv bv_q y : ℂ)` has positive real part!
            intro y₁ hy₁ y₂ hy₂ hlt
            rcases hcont_bv.strictMonoOn_or_strictAntiOn (convex_Icc wL_ext wR_ext |>.inter (convex_ball x (ρ_I / 4)) |>.ordConnected) hinj_bv with hsm | hsa
            · exact hsm hy₁ hy₂ hlt
            · exfalso
              -- Contradicts `reflectMapOut (mapOut q.hull)` mapping `H` into `H` (since `deriv G (x : ℂ) > 0` by Cauchy-Riemann)!
              have hd_pos : 0 < (deriv (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull)) (y₁ : ℂ)).re := by
                have hy1b : (y₁ : ℂ) ∈ Metric.ball (x : ℂ) (ρ_I / 2) := by
                  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                  exact (Metric.mem_ball.1 hy₁.2).trans (by linarith)
                have hhd := (hGd.differentiableAt (Metric.isOpen_ball.mem_nhds hy1b)).hasDerivAt
                have him_deriv : (deriv (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull)) (y₁ : ℂ)).im = 0 := by
                  have hlim_r := hhd.tendsto_slope_zero_right.comp (show Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
                    tendsto_nhdsWithin_iff.2 ⟨by simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
                      eventually_mem_nhdsWithin.mono fun t ht => Complex.ofReal_ne_zero.2 (ne_of_gt ht)⟩)
                  have him_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
                      ((t : ℂ)⁻¹ • (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) ((y₁ : ℂ) + (t : ℂ)) -
                        ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (y₁ : ℂ))).im = 0 := by
                    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (Metric.mem_ball.1 hy1b))), self_mem_nhdsWithin] with t ht ht0
                    have hy1t : (y₁ : ℂ) + (t : ℂ) ∈ Metric.ball (x : ℂ) (ρ_I / 2) := by
                      rw [Metric.mem_ball, dist_eq_norm] at hy1b ⊢
                      calc ‖((y₁ : ℂ) + (t : ℂ)) - (x : ℂ)‖ ≤ ‖(y₁ : ℂ) - (x : ℂ)‖ + ‖(t : ℂ)‖ := by simpa [add_sub_right_comm] using norm_add_le ((y₁ : ℂ) - (x : ℂ)) (t : ℂ)
                        _ = ‖(y₁ : ℂ) - (x : ℂ)‖ + t := by simp [abs_of_pos ht0]
                        _ < ρ_I / 2 := by linarith
                    have h1 := hGr ((y₁ : ℂ) + (t : ℂ)) hy1t (by simp)
                    have h2 := hGr (y₁ : ℂ) hy1b (by simp)
                    simp [smul_eq_mul, Complex.mul_im, h1, h2]
                  exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim_r) (tendsto_const_nhds.congr' (him_ev.mono fun _ h => h.symm))
                have hne0 : deriv (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull)) (y₁ : ℂ) ≠ 0 :=
                  QuantumZipper.CA.deriv_ne_zero_of_injOn Metric.isOpen_ball hGd hGi hy1b
                have hge0 : 0 ≤ (deriv (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull)) (y₁ : ℂ)).re := by
                  have hlim_i := hhd.tendsto_slope_zero_right.comp (show Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
                    tendsto_nhdsWithin_iff.2 ⟨by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds,
                      eventually_mem_nhdsWithin.mono fun t ht => mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ht)) Complex.I_ne_zero⟩)
                  have hre_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
                      0 ≤ (((t : ℂ) * Complex.I)⁻¹ • (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) ((y₁ : ℂ) + (t : ℂ) * Complex.I) -
                        ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (y₁ : ℂ))).re := by
                    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (Metric.mem_ball.1 hy1b))), self_mem_nhdsWithin] with t ht ht0
                    have hy1t : (y₁ : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) (ρ_I / 2) := by
                      rw [Metric.mem_ball, dist_eq_norm] at hy1b ⊢
                      calc ‖((y₁ : ℂ) + (t : ℂ) * Complex.I) - (x : ℂ)‖ ≤ ‖(y₁ : ℂ) - (x : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := by
                            simpa [add_sub_right_comm] using norm_add_le ((y₁ : ℂ) - (x : ℂ)) ((t : ℂ) * Complex.I)
                        _ = ‖(y₁ : ℂ) - (x : ℂ)‖ + t := by simp [abs_of_pos ht0]
                        _ < ρ_I / 2 := by linarith
                    have hpos_im : 0 < (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) ((y₁ : ℂ) + (t : ℂ) * Complex.I)).im := by
                      rw [ConformalImage.reflectMapOut_of_pos _ (by change 0 < _; simp; exact ht0)]
                      exact hq_mo.1.2.mapsTo ⟨by change 0 < _; simp; exact ht0, fun hm => Set.disjoint_left.1 (hI_disj_hull x hx)
                        (Metric.ball_subset_ball (by linarith) hy1t) hm⟩
                    have h0_im := hGr (y₁ : ℂ) hy1b (by simp)
                    have hcalc : (((t : ℂ) * Complex.I)⁻¹ • (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) ((y₁ : ℂ) + (t : ℂ) * Complex.I) -
                        ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (y₁ : ℂ))).re =
                        (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) ((y₁ : ℂ) + (t : ℂ) * Complex.I)).im / t := by
                      simp [smul_eq_mul, mul_inv, Complex.mul_re, Complex.inv_im, Complex.inv_re, h0_im, div_eq_mul_inv]
                    rw [hcalc]; exact (div_pos hpos_im ht0).le
                  exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim_i) hre_ev
                exact lt_of_le_of_ne hge0 fun h0 => hne0 (Complex.ext h0.symm him_deriv)
              -- Contradicts `StrictAntiOn bv_q`: along `y₁ + t ∈ Icc y₁ y₂`, `(bv_q (y₁ + t) - bv_q y₁) / t < 0`!
              have hy1b : (y₁ : ℂ) ∈ Metric.ball (x : ℂ) (ρ_I / 2) := by
                rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                exact (Metric.mem_ball.1 hy₁.2).trans (by linarith)
              have hhd := (hGd.differentiableAt (Metric.isOpen_ball.mem_nhds hy1b)).hasDerivAt
              have hlim_r := (Complex.continuous_re.tendsto _).comp (hhd.tendsto_slope_zero_right.comp
                (show Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
                  tendsto_nhdsWithin_iff.2 ⟨by simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
                    eventually_mem_nhdsWithin.mono fun t ht => Complex.ofReal_ne_zero.2 (ne_of_gt ht)⟩))
              have hle0 : (deriv (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull)) (y₁ : ℂ)).re ≤ 0 := by
                refine le_of_tendsto hlim_r ?_
                filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hlt)), self_mem_nhdsWithin] with t ht ht0
                have hy1t : y₁ + t ∈ Icc wL_ext wR_ext ∩ Metric.ball x (ρ_I / 4) :=
                  (convex_Icc wL_ext wR_ext |>.inter (convex_ball x (ρ_I / 4)) |>.ordConnected).out hy₁ hy₂ ⟨by linarith, by linarith⟩
                have hsub_neg : bv_q (y₁ + t) - bv_q y₁ < 0 := sub_neg.2 (hsa hy₁ hy1t (by linarith))
                have hcalc : ((t : ℂ)⁻¹ • (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) ((y₁ : ℂ) + (t : ℂ)) -
                    ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (y₁ : ℂ))).re = (bv_q (y₁ + t) - bv_q y₁) / t := by
                  have h1 := congrArg Complex.re (hbv_eq_G (y₁ + t) hy1t)
                  have h2 := congrArg Complex.re (hbv_eq_G y₁ hy₁)
                  simp only [Complex.ofReal_add, Complex.ofReal_re, Complex.sub_re] at h1 h2
                  simp [smul_eq_mul, Complex.mul_re, div_eq_mul_inv, ← h1, ← h2]
                rw [Function.comp_apply, hcalc]; exact (div_neg_of_neg_of_pos hsub_neg ht0).le
              linarith
          -- Patch local strict monotonicity across the compact interval `Icc wL_ext wR_ext`!
          intro y₁ hy₁ y₂ hy₂ hlt
          by_contra hge; push_neg at hge
          let s_inf := sInf {y ∈ Icc y₁ y₂ | bv_q y ≤ bv_q y₁ ∧ y₁ < y}
          have hne_s : {y ∈ Icc y₁ y₂ | bv_q y ≤ bv_q y₁ ∧ y₁ < y}.Nonempty := ⟨y₂, ⟨hlt.le, le_rfl⟩, hge, hlt⟩
          have hbdd_s : BddBelow {y ∈ Icc y₁ y₂ | bv_q y ≤ bv_q y₁ ∧ y₁ < y} := ⟨y₁, fun _ h => h.1.1⟩
          have hs_mem : s_inf ∈ Icc y₁ y₂ := ⟨le_csInf hne_s fun _ h => h.1.1, csInf_le hbdd_s ⟨⟨hlt.le, le_rfl⟩, hge, hlt⟩⟩
          have hs_I : s_inf ∈ Icc wL_ext wR_ext := ⟨hy₁.1.trans hs_mem.1, hs_mem.2.trans hy₂.2⟩
          obtain ⟨r, hr, hsm_r⟩ := hloc_sm s_inf hs_I
          obtain ⟨y', hy'S, hy'lt⟩ := exists_lt_of_csInf_lt hne_s (show s_inf < s_inf + r / 2 by linarith)
          have hy'_ball : y' ∈ Icc wL_ext wR_ext ∩ Metric.ball s_inf r :=
            ⟨⟨hy₁.1.trans hy'S.1.1, hy'S.1.2.trans hy₂.2⟩, Metric.mem_ball.2 (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (csInf_le hbdd_s hy'S))]; linarith)⟩
          rcases eq_or_lt_of_le hs_mem.1 with heq | hs_gt
          · have hy1_ball : y₁ ∈ Icc wL_ext wR_ext ∩ Metric.ball s_inf r := ⟨hy₁, heq ▸ Metric.mem_ball_self hr⟩
            linarith [hsm_r hy1_ball hy'_ball hy'S.2.2, hy'S.2.1]
          · let y_mid := max y₁ (s_inf - r / 2)
            have hym_lt_s : y_mid < s_inf := max_lt hs_gt (by linarith)
            have hym_ball : y_mid ∈ Icc wL_ext wR_ext ∩ Metric.ball s_inf r :=
              ⟨⟨hy₁.1.trans (le_max_left _ _), (hym_lt_s.le.trans hs_mem.2).trans hy₂.2⟩,
               Metric.mem_ball.2 (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right y₁ (s_inf - r / 2)], by linarith⟩)⟩
            have hym_gt : bv_q y₁ < bv_q y_mid := by
              by_cases h1 : y₁ < y_mid
              · by_contra hle; push_neg at hle
                have := csInf_le hbdd_s ⟨⟨le_max_left _ _, hym_lt_s.le.trans hs_mem.2⟩, hle, h1⟩
                linarith
              · rw [show y_mid = y₁ from le_antisymm (not_lt.1 h1) (le_max_left _ _)]
                exact lt_of_le_of_lt le_rfl (hsm_r hym_ball hy'_ball (hym_lt_s.trans_le (csInf_le hbdd_s hy'S))) |> fun _ => by
                  linarith [hsm_r ⟨hy₁, (show y₁ = y_mid from (le_antisymm (not_lt.1 h1) (le_max_left _ _)).symm) ▸ hym_ball.2⟩ hy'_ball hy'S.2.2, hy'S.2.1]
            linarith [hsm_r hym_ball hy'_ball (hym_lt_s.trans_le (csInf_le hbdd_s hy'S)), hy'S.2.1]
        have hbv0 : bv_q 0 = 0 := by simp [bv_q, PreHullSpec.shift0]
        let a_raw := -bv_q wL_ext
        let b_raw := bv_q wR_ext
        let uL_raw := bv_q wL_mid
        let uR_raw := bv_q wR_mid
        have ha_pos : 0 < a_raw := neg_pos.2 (hbv0 ▸ hbv_strict ⟨le_rfl, (hw_ord.1.trans hw_ord.2.1).le.trans (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩
          ⟨(hw_ord.1.trans hw_ord.2.1).le, (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩ (hw_ord.1.trans hw_ord.2.1))
        have hb_pos : 0 < b_raw := hbv0 ▸ hbv_strict ⟨(hw_ord.1.trans hw_ord.2.1).le, (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩
          ⟨(hw_ord.1.trans hw_ord.2.1).le.trans (hw_ord.2.2.1.trans hw_ord.2.2.2).le, le_rfl⟩ (hw_ord.2.2.1.trans hw_ord.2.2.2)
        have huL_in : -a_raw < uL_raw ∧ uL_raw < 0 :=
          ⟨by simp only [a_raw, neg_neg]; exact hbv_strict ⟨le_rfl, (hw_ord.1.trans hw_ord.2.1).le.trans (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩
              ⟨hw_ord.1.le, hw_ord.2.1.le.trans (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩ hw_ord.1,
           hbv0 ▸ hbv_strict ⟨hw_ord.1.le, hw_ord.2.1.le.trans (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩
              ⟨(hw_ord.1.trans hw_ord.2.1).le, (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩ hw_ord.2.1⟩
        have huR_in : 0 < uR_raw ∧ uR_raw < b_raw :=
          ⟨hbv0 ▸ hbv_strict ⟨(hw_ord.1.trans hw_ord.2.1).le, (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩
              ⟨(hw_ord.1.trans hw_ord.2.1).le.trans hw_ord.2.2.1.le, hw_ord.2.2.2.le⟩ hw_ord.2.2.1,
           hbv_strict ⟨(hw_ord.1.trans hw_ord.2.1).le.trans hw_ord.2.2.1.le, hw_ord.2.2.2.le⟩
              ⟨(hw_ord.1.trans hw_ord.2.1).le.trans (hw_ord.2.2.1.trans hw_ord.2.2.2).le, le_rfl⟩ hw_ord.2.2.2⟩
        -- Choose rational Möbius symmetrizer `c_q : ℚ` close to `c_0 = (a_raw - b_raw) / (2 * a_raw * b_raw)`!
        let c_0 : ℝ := (a_raw - b_raw) / (2 * a_raw * b_raw)
        have hc0_posL : 0 < 1 + c_0 * (-a_raw) := by
          have : 1 + c_0 * (-a_raw) = (a_raw + b_raw) / (2 * b_raw) := by dsimp [c_0]; field_simp; ring
          rw [this]; positivity
        have hc0_posR : 0 < 1 + c_0 * b_raw := by
          have : 1 + c_0 * b_raw = (a_raw + b_raw) / (2 * a_raw) := by dsimp [c_0]; field_simp; ring
          rw [this]; positivity
        let M_sym : ℝ := 2 * a_raw * b_raw / (a_raw + b_raw)
        have hsym_L : -((-a_raw) / (1 + c_0 * (-a_raw))) = M_sym := by dsimp [c_0, M_sym]; field_simp; ring
        have hsym_R : b_raw / (1 + c_0 * b_raw) = M_sym := by dsimp [c_0, M_sym]; field_simp; ring
        have hsym_uL : -(uL_raw / (1 + c_0 * uL_raw)) < M_sym := by
          have hden : 0 < 1 + c_0 * uL_raw := by
            have hlin : 1 + c_0 * uL_raw = (uL_raw - (-a_raw)) / a_raw * 1 + (0 - uL_raw) / a_raw * (1 + c_0 * (-a_raw)) := by field_simp; ring
            rw [hlin]; exact add_pos (mul_pos (div_pos (by linarith [huL_in.1]) ha_pos) one_pos)
              (mul_pos (div_pos (by linarith [huL_in.2]) ha_pos) hc0_posL)
          rw [← hsym_L, neg_lt_neg_iff, div_lt_div_iff₀ hc0_posL hden]
          nlinarith [huL_in.1]
        have hsym_uR : uR_raw / (1 + c_0 * uR_raw) < M_sym := by
          have hden : 0 < 1 + c_0 * uR_raw := by
            have hlin : 1 + c_0 * uR_raw = (b_raw - uR_raw) / b_raw * 1 + uR_raw / b_raw * (1 + c_0 * b_raw) := by field_simp; ring
            rw [hlin]; exact add_pos (mul_pos (div_pos (by linarith [huR_in.2]) hb_pos) one_pos)
              (mul_pos (div_pos huR_in.1 hb_pos) hc0_posR)
          rw [← hsym_R, div_lt_div_iff₀ hden hc0_posR]
          nlinarith [huR_in.2]
        have hex_cq : ∃ c_q : ℚ,
            0 < 1 + (c_q : ℝ) * (-a_raw) ∧ 0 < 1 + (c_q : ℝ) * b_raw ∧
            max (-(uL_raw / (1 + (c_q : ℝ) * uL_raw))) (uR_raw / (1 + (c_q : ℝ) * uR_raw)) <
              min (-((-a_raw) / (1 + (c_q : ℝ) * (-a_raw)))) (b_raw / (1 + (c_q : ℝ) * b_raw)) := by
          have hopen : IsOpen {c : ℝ | 0 < 1 + c * (-a_raw) ∧ 0 < 1 + c * b_raw ∧
              0 < 1 + c * uL_raw ∧ 0 < 1 + c * uR_raw ∧
              max (-(uL_raw / (1 + c * uL_raw))) (uR_raw / (1 + c * uR_raw)) <
                min (-((-a_raw) / (1 + c * (-a_raw)))) (b_raw / (1 + c * b_raw))} := by
            have h1 : IsOpen {c : ℝ | 0 < 1 + c * (-a_raw) ∧ 0 < 1 + c * b_raw ∧ 0 < 1 + c * uL_raw ∧ 0 < 1 + c * uR_raw} :=
              (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).inter
                ((isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).inter
                  ((isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).inter
                    (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const)))))
            refine isOpen_iff_mem_nhds.2 fun c hc => ?_
            have hcontL : ContinuousAt (fun x : ℝ => max (-(uL_raw / (1 + x * uL_raw))) (uR_raw / (1 + x * uR_raw))) c :=
              ((continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) hc.2.2.1.ne').neg).max
                (continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) hc.2.2.2.1.ne')
            have hcontR : ContinuousAt (fun x : ℝ => min (-((-a_raw) / (1 + x * (-a_raw)))) (b_raw / (1 + x * b_raw))) c :=
              ((continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) hc.1.ne').neg).min
                (continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) hc.2.1.ne')
            exact Filter.mem_of_superset (inter_mem (h1.mem_nhds ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩)
              (isOpen_lt continuous_fst continuous_snd |>.preimage (hcontL.continuousAt.prodMk hcontR.continuousAt) |> fun _ =>
                (hcontL.prodMk hcontR) (isOpen_lt continuous_fst continuous_snd |>.mem_nhds hc.2.2.2.2)))
              fun x ⟨hx1, hx2⟩ => ⟨hx1.1, hx1.2.1, hx1.2.2.1, hx1.2.2.2, hx2⟩
          have hc0_in : c_0 ∈ _ := ⟨hc0_posL, hc0_posR, by
            have hlin : 1 + c_0 * uL_raw = (uL_raw - (-a_raw)) / a_raw * 1 + (0 - uL_raw) / a_raw * (1 + c_0 * (-a_raw)) := by field_simp; ring
            rw [hlin]; exact add_pos (mul_pos (div_pos (by linarith [huL_in.1]) ha_pos) one_pos) (mul_pos (div_pos (by linarith [huL_in.2]) ha_pos) hc0_posL),
            by have hlin : 1 + c_0 * uR_raw = (b_raw - uR_raw) / b_raw * 1 + uR_raw / b_raw * (1 + c_0 * b_raw) := by field_simp; ring
               rw [hlin]; exact add_pos (mul_pos (div_pos (by linarith [huR_in.2]) hb_pos) one_pos) (mul_pos (div_pos huR_in.1 hb_pos) hc0_posR),
            by rw [hsym_L, hsym_R, min_self]; exact max_lt hsym_uL hsym_uR⟩
          obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 hopen c_0 hc0_in
          obtain ⟨c_q, hcq1, hcq2⟩ := exists_rat_btwn (show c_0 < c_0 + ε by linarith)
          have hmem := hε_sub (Metric.mem_ball.2 (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hcq1)]; linarith))
          exact ⟨c_q, hmem.1, hmem.2.1, hmem.2.2.2.2⟩
        obtain ⟨c_q, hcq_L, hcq_R, hcq_sym⟩ := hex_cq
        let q_sym : PreHullSpec := ⟨q.S, q.r, c_q, q.hr, q.hprec, q.hdisj⟩
        -- Build `m : MushroomNestSpec` and `C_qm : Corridor` for `q_sym`!
        let r_lo := max (-(uL_raw / (1 + (c_q : ℝ) * uL_raw))) (uR_raw / (1 + (c_q : ℝ) * uR_raw))
        let r_hi := min (-((-a_raw) / (1 + (c_q : ℝ) * (-a_raw)))) (b_raw / (1 + (c_q : ℝ) * b_raw))
        have hr_lo_pos : 0 < r_lo := lt_of_lt_of_le (div_pos huR_in.1 (by
          have hlin : 1 + (c_q : ℝ) * uR_raw = (b_raw - uR_raw) / b_raw * 1 + uR_raw / b_raw * (1 + (c_q : ℝ) * b_raw) := by field_simp; ring
          rw [hlin]; exact add_pos (mul_pos (div_pos (by linarith [huR_in.2]) hb_pos) one_pos) (mul_pos (div_pos huR_in.1 hb_pos) hcq_R))) (le_max_right _ _)
        obtain ⟨δ₁, hδ₁a, hδ₁b⟩ := exists_rat_btwn hcq_sym
        obtain ⟨δ₂, hδ₂a, hδ₂b⟩ := exists_rat_btwn hδ₁b
        obtain ⟨δ₃, hδ₃a, hδ₃b⟩ := exists_rat_btwn hδ₂b
        have hδ1_pos : 0 < (δ₁ : ℝ) := hr_lo_pos.trans hδ₁a
        -- Image `K_m := (mob (-c_q) ∘ (reflectMapOut (mapOut q.hull) - shift0)) '' M_1` is compact in `Hbar` with `K_m ∩ ℝ ⊆ (-δ₁, δ₁)`!
        let to_m_pt : ℂ → ℂ := fun w => mob (-(c_q : ℝ)) (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) w - (q.shift0 : ℂ))
        have htom_cont_M1 : ContinuousOn to_m_pt M_1 := fun w hw => by
          by_cases hwH : w ∈ QuantumZipper.H
          · have hw_dom : w ∈ QuantumZipper.H \ q.hull := hM1_q ⟨hw, hwH⟩
            have h1 : ContinuousAt (fun u => ConformalImage.mapOut q.hull u - (q.shift0 : ℂ)) w :=
              (hq_mo.1.1.continuousOn.continuousAt (hq_hull.isOpen.mem_nhds hw_dom)).sub continuousAt_const
            have hvalH : ConformalImage.mapOut q.hull w - (q.shift0 : ℂ) ∈ QuantumZipper.H :=
              Restart.sub_ofReal_mem_H (hq_mo.1.2.mapsTo hw_dom) _
            have h2 := ((mob_differentiableOn_H (-(c_q : ℝ))).continuousOn.continuousAt (N1_1.isOpen_H.mem_nhds hvalH)).comp h1
            exact h2.continuousWithinAt.congr_of_eventuallyEq (Filter.eventually_of_mem (nhdsWithin_le_nhds (N1_1.isOpen_H.mem_nhds hwH))
              fun u hu => by simp [to_m_pt, ConformalImage.reflectMapOut_of_pos _ hu]) (by simp [to_m_pt, ConformalImage.reflectMapOut_of_pos _ hwH])
          · -- `w ∈ M_1 ∩ ℝ ⊆ Icc wL_mid wR_mid ⊆ Ioo wL_ext wR_ext`: `reflectMapOut` is holomorphic on `ball w (ρ_I / 2)`!
            have hw_real : w.im = 0 ∧ w.re ∈ Icc wL_mid wR_mid := by
              obtain ⟨p, ⟨u, hu_cl, rfl⟩, rfl⟩ := hw
              have hu_fr : u ∈ frontier (onSphere nx.toNest.middle.inside) :=
                ⟨hu_cl, fun hi => hwH (by
                  rw [(N6_3Nest.isOpen_pt_image nx.toNest.middle.inside.isOpen).interior_eq] at hi
                  obtain ⟨z_u, hz_u, rfl⟩ := hi
                  rw [localCoord_postCutEmbed_eq hA1B (fun v hv => hf0_bij.mapsTo hv) hfext_eq (nx.toNest_valid.2.1.2.2.1.1 hz_u)]
                  exact Restart.sub_ofReal_mem_H ((ConformalImage.isMapOut_mapOut hA1_hull).1.2.mapsTo
                    ⟨(hf0_bij.mapsTo (hW_sub (hsub_x ⟨z_u, hz_u, rfl⟩))).1, fun hm => (hf0_bij.mapsTo (hW_sub (hsub_x ⟨z_u, hz_u, rfl⟩))).2 (hA1B hm)⟩) _)⟩
              rw [nx.toNest_valid.2.1.2.2.2.2.2.2.1] at hu_fr
              rcases hu_fr with he | ⟨x, hx_f, rfl⟩
              · have hx_fl : ∃ x ∈ nx.toNest.middle.flat, u = realPt x := by
                  by_cases hu_o : u ∈ onSphere nx.toNest.outer.inside
                  · exfalso; obtain ⟨z_u, hz_u, rfl⟩ := hu_o; apply hwH
                    rw [localCoord_postCutEmbed_eq hA1B (fun v hv => hf0_bij.mapsTo hv) hfext_eq (nx.toNest_valid.2.2.1.2.2.1.1 hz_u)]
                    exact Restart.sub_ofReal_mem_H ((ConformalImage.isMapOut_mapOut hA1_hull).1.2.mapsTo
                      ⟨(hf0_bij.mapsTo (by change 0 < _; simpa using nx.toNest_valid.2.2.1.2.2.1.1 hz_u)).1,
                       fun hm => (hf0_bij.mapsTo (by change 0 < _; simpa using nx.toNest_valid.2.2.1.2.2.1.1 hz_u)).2 (hA1B hm)⟩) _
                  · have hne_o : u ∉ nx.toNest.outer.edge.trace := fun h => Set.disjoint_left.1 nx.toNest_valid.2.2.2.2.2.2.2 hu_cl h
                    have hu_fro : u ∈ frontier (onSphere nx.toNest.outer.inside) :=
                      ⟨N4_1.closure_middle_subset_outer nx.toNest_valid hu_cl, by rwa [(N6_3Nest.isOpen_pt_image nx.toNest.outer.inside.isOpen).interior_eq]⟩
                    rw [nx.toNest_valid.2.2.1.2.2.2.2.2.2.1] at hu_fro
                    obtain ⟨x, hx_o, rfl⟩ := hu_fro.resolve_left hne_o
                    rcases nx.toNest_valid.2.1.2.2.1.1.2.2.2 he with hH | h0 | h1'
                    · exfalso; obtain ⟨v, hvH, hveq⟩ := hH; have := OnePoint.coe_injective hveq; rw [← this] at hvH; simp at hvH
                    · have := Complex.ofReal_injective (OnePoint.coe_injective (h0.trans nx.toNest_valid.2.1.2.2.2.1))
                      exact ⟨x, this ▸ ⟨le_rfl, (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le⟩, rfl⟩
                    · have := Complex.ofReal_injective (OnePoint.coe_injective (h1'.trans nx.toNest_valid.2.1.2.2.2.2.1))
                      exact ⟨x, this ▸ ⟨(nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le, le_rfl⟩, rfl⟩
                obtain ⟨x, hx_f, rfl⟩ := hx_fl
                rw [hB0_val.2.2.2.2.2.2.2.2.2 x (Ioo_subset_Icc_self (hmid_sub_out hx_f))]
                exact ⟨by simp [realPt], hwall_sm.monotoneOn (Ioo_subset_Icc_self (hmid_sub_out ⟨le_rfl, (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le⟩)) (Ioo_subset_Icc_self (hmid_sub_out hx_f)) hx_f.1,
                  hwall_sm.monotoneOn (Ioo_subset_Icc_self (hmid_sub_out hx_f)) (Ioo_subset_Icc_self (hmid_sub_out ⟨(nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le, le_rfl⟩)) hx_f.2⟩
              · rw [hB0_val.2.2.2.2.2.2.2.2.2 x (Ioo_subset_Icc_self (hmid_sub_out hx_f))]
                exact ⟨by simp [realPt], hwall_sm.monotoneOn (Ioo_subset_Icc_self (hmid_sub_out ⟨le_rfl, (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le⟩)) (Ioo_subset_Icc_self (hmid_sub_out hx_f)) hx_f.1,
                  hwall_sm.monotoneOn (Ioo_subset_Icc_self (hmid_sub_out hx_f)) (Ioo_subset_Icc_self (hmid_sub_out ⟨(nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le, le_rfl⟩)) hx_f.2⟩
            have hweq : w = (w.re : ℂ) := Complex.ext rfl hw_real.1
            have hw_I : w.re ∈ Icc wL_ext wR_ext := ⟨hw_ord.1.le.trans hw_real.2.1, hw_real.2.2.trans hw_ord.2.2.2.le⟩
            obtain ⟨hGd, -, -, -, _⟩ := N4_1.reflectMapOut_protected hq_hull hq_mo hρ_I (hI_disj_hull w.re hw_I)
            have h1 := (hGd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hweq ▸ Metric.mem_ball_self (half_pos hρ_I)))).sub continuousAt_const
            have hbv_val : ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) w - (q.shift0 : ℂ) = (bv_q w.re : ℂ) := by
              have hlim1 := N29_3R.tendsto_bv hq_hull hq_mo hρ_I (hI_disj_hull w.re hw_I)
              have hlim2 : Tendsto (ConformalImage.mapOut q.hull) (𝓝[H] (w.re : ℂ)) (𝓝 (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (w.re : ℂ))) :=
                ((hGd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hρ_I)))).tendsto.mono_left nhdsWithin_le_nhds).congr'
                  (eventually_mem_nhdsWithin.mono fun u hu => ConformalImage.reflectMapOut_of_pos _ hu)
              haveI : (𝓝[H] (w.re : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot w.re
              have heq := tendsto_nhds_unique hlim1 hlim2
              have him0 := N29_3R.bv_im_eq_zero hq_hull hq_mo hρ_I (hI_disj_hull w.re hw_I)
              rw [hweq]; apply Complex.ext <;> simp [bv_q, ← heq, him0]
            have hden_ne : 1 - (-(c_q : ℝ) : ℂ) * (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) w - (q.shift0 : ℂ)) ≠ 0 := by
              rw [hbv_val]; norm_cast; push_cast
              have hu_in : bv_q w.re ∈ Icc (-a_raw) b_raw :=
                ⟨hbv_strict.monotoneOn ⟨le_rfl, (hw_ord.1.trans hw_ord.2.1).le.trans (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩ hw_I hw_I.1,
                 hbv_strict.monotoneOn hw_I ⟨(hw_ord.1.trans hw_ord.2.1).le.trans (hw_ord.2.2.1.trans hw_ord.2.2.2).le, le_rfl⟩ hw_I.2⟩
              have hpos : 0 < 1 + (c_q : ℝ) * bv_q w.re := by
                have hlin : 1 + (c_q : ℝ) * bv_q w.re = (b_raw - bv_q w.re) / (a_raw + b_raw) * (1 + (c_q : ℝ) * (-a_raw)) +
                    (bv_q w.re - (-a_raw)) / (a_raw + b_raw) * (1 + (c_q : ℝ) * b_raw) := by field_simp; ring
                rw [hlin]
                rcases eq_or_lt_of_le hu_in.1 with heq | hgt
                · rw [← heq]; field_simp; linarith
                · exact add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg (by linarith [hu_in.2]) (by linarith)) hcq_L.le)
                    (mul_pos (div_pos (by linarith) (by linarith)) hcq_R)
              exact Complex.ofReal_ne_zero.2 (by linarith)
            exact ((mob_hasDerivAt (-(c_q : ℝ)) hden_ne).continuousAt.comp h1).continuousWithinAt
        let K_m : Set ℂ := to_m_pt '' M_1
        have hKm_comp : IsCompact K_m := hM1_comp.image_of_continuousOn htom_cont_M1
        obtain ⟨R_Km, hRKm⟩ := hKm_comp.isBounded.subset_closedBall (0 : ℂ)
        -- Compactness of `K_m` + `K_m ∩ ℝ ⊆ (-δ₁, δ₁)` gives a positive neck height `hNeck_max > 0`
        -- such that every `u ∈ K_m` with `u.im ≤ hNeck_max` satisfies `|u.re| < δ₁`!
        have hex_neck : ∃ hN > 0, ∀ u ∈ K_m, u.im ≤ hN → |(u.re)| < (δ₁ : ℝ) := by
          let Bad_re : Set ℂ := K_m ∩ {u : ℂ | (δ₁ : ℝ) ≤ |u.re|}
          have hBad_comp : IsCompact Bad_re := hKm_comp.inter_right (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re))
          by_cases hne : Bad_re.Nonempty
          · obtain ⟨u₀, hu₀, hmin⟩ := hBad_comp.exists_isMinOn hne Complex.continuous_im.continuousOn
            have hu₀_pos : 0 < u₀.im := by
              obtain ⟨w₀, hw₀M, rfl⟩ := hu₀.1
              by_cases hwH : w₀ ∈ QuantumZipper.H
              · exact mob_mapsTo_H (-(c_q : ℝ)) (by simp [to_m_pt, ConformalImage.reflectMapOut_of_pos _ hwH]; exact Restart.sub_ofReal_mem_H (hq_mo.1.2.mapsTo (hM1_q ⟨hw₀M, hwH⟩)) _)
              · exfalso
                -- On `M_1 ∩ ℝ`, `|to_m_pt w₀| ≤ r_lo < δ₁`, contradicting `δ₁ ≤ |(to_m_pt w₀).re|`!
                have hw_re : w₀.im = 0 ∧ w₀.re ∈ Icc wL_mid wR_mid := by
                  obtain ⟨p, ⟨u, hu_cl, rfl⟩, rfl⟩ := hw₀M
                  have hu_fr : u ∈ frontier (onSphere nx.toNest.middle.inside) :=
                    ⟨hu_cl, fun hi => hwH (by
                      rw [(N6_3Nest.isOpen_pt_image nx.toNest.middle.inside.isOpen).interior_eq] at hi
                      obtain ⟨z_u, hz_u, rfl⟩ := hi
                      rw [localCoord_postCutEmbed_eq hA1B (fun v hv => hf0_bij.mapsTo hv) hfext_eq (nx.toNest_valid.2.1.2.2.1.1 hz_u)]
                      exact Restart.sub_ofReal_mem_H ((ConformalImage.isMapOut_mapOut hA1_hull).1.2.mapsTo
                        ⟨(hf0_bij.mapsTo (hW_sub (hsub_x ⟨z_u, hz_u, rfl⟩))).1, fun hm => (hf0_bij.mapsTo (hW_sub (hsub_x ⟨z_u, hz_u, rfl⟩))).2 (hA1B hm)⟩) _)⟩
                  rw [nx.toNest_valid.2.1.2.2.2.2.2.2.1] at hu_fr
                  rcases hu_fr with he | ⟨x, hx_f, rfl⟩
                  · have hx_fl : ∃ x ∈ nx.toNest.middle.flat, u = realPt x := by
                      by_cases hu_o : u ∈ onSphere nx.toNest.outer.inside
                      · exfalso; obtain ⟨z_u, hz_u, rfl⟩ := hu_o; apply hwH
                        rw [localCoord_postCutEmbed_eq hA1B (fun v hv => hf0_bij.mapsTo hv) hfext_eq (nx.toNest_valid.2.2.1.2.2.1.1 hz_u)]
                        exact Restart.sub_ofReal_mem_H ((ConformalImage.isMapOut_mapOut hA1_hull).1.2.mapsTo
                          ⟨(hf0_bij.mapsTo (by change 0 < _; simpa using nx.toNest_valid.2.2.1.2.2.1.1 hz_u)).1,
                           fun hm => (hf0_bij.mapsTo (by change 0 < _; simpa using nx.toNest_valid.2.2.1.2.2.1.1 hz_u)).2 (hA1B hm)⟩) _
                      · have hne_o : u ∉ nx.toNest.outer.edge.trace := fun h => Set.disjoint_left.1 nx.toNest_valid.2.2.2.2.2.2.2 hu_cl h
                        have hu_fro : u ∈ frontier (onSphere nx.toNest.outer.inside) :=
                          ⟨N4_1.closure_middle_subset_outer nx.toNest_valid hu_cl, by rwa [(N6_3Nest.isOpen_pt_image nx.toNest.outer.inside.isOpen).interior_eq]⟩
                        rw [nx.toNest_valid.2.2.1.2.2.2.2.2.2.1] at hu_fro
                        obtain ⟨x, _, rfl⟩ := hu_fro.resolve_left hne_o
                        rcases nx.toNest_valid.2.1.2.2.1.1.2.2.2 he with hH | h0 | h1'
                        · exfalso; obtain ⟨v, hvH, hveq⟩ := hH; have := OnePoint.coe_injective hveq; rw [← this] at hvH; simp at hvH
                        · have := Complex.ofReal_injective (OnePoint.coe_injective (h0.trans nx.toNest_valid.2.1.2.2.2.1))
                          exact ⟨x, this ▸ ⟨le_rfl, (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le⟩, rfl⟩
                        · have := Complex.ofReal_injective (OnePoint.coe_injective (h1'.trans nx.toNest_valid.2.1.2.2.2.2.1))
                          exact ⟨x, this ▸ ⟨(nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le, le_rfl⟩, rfl⟩
                    obtain ⟨x, hx_f, rfl⟩ := hx_fl
                    rw [hB0_val.2.2.2.2.2.2.2.2.2 x (Ioo_subset_Icc_self (hmid_sub_out hx_f))]
                    exact ⟨by simp [realPt], hwall_sm.monotoneOn (Ioo_subset_Icc_self (hmid_sub_out ⟨le_rfl, (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le⟩)) (Ioo_subset_Icc_self (hmid_sub_out hx_f)) hx_f.1,
                      hwall_sm.monotoneOn (Ioo_subset_Icc_self (hmid_sub_out hx_f)) (Ioo_subset_Icc_self (hmid_sub_out ⟨(nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le, le_rfl⟩)) hx_f.2⟩
                  · rw [hB0_val.2.2.2.2.2.2.2.2.2 x (Ioo_subset_Icc_self (hmid_sub_out hx_f))]
                    exact ⟨by simp [realPt], hwall_sm.monotoneOn (Ioo_subset_Icc_self (hmid_sub_out ⟨le_rfl, (nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le⟩)) (Ioo_subset_Icc_self (hmid_sub_out hx_f)) hx_f.1,
                      hwall_sm.monotoneOn (Ioo_subset_Icc_self (hmid_sub_out hx_f)) (Ioo_subset_Icc_self (hmid_sub_out ⟨(nx.toNest_valid.2.1.1.trans nx.toNest_valid.2.1.2.1).le, le_rfl⟩)) hx_f.2⟩
                have hwI : w₀.re ∈ Icc wL_ext wR_ext := ⟨hw_ord.1.le.trans hw_re.2.1, hw_re.2.2.trans hw_ord.2.2.2.le⟩
                have hbv_u : bv_q w₀.re ∈ Icc uL_raw uR_raw :=
                  ⟨hbv_strict.monotoneOn ⟨hw_ord.1.le, hw_ord.2.1.le.trans (hw_ord.2.2.1.trans hw_ord.2.2.2).le⟩ hwI hw_re.2.1,
                   hbv_strict.monotoneOn hwI ⟨(hw_ord.1.trans hw_ord.2.1).le.trans hw_ord.2.2.1.le, hw_ord.2.2.2.le⟩ hw_re.2.2⟩
                have hre_eq : (to_m_pt w₀).re = bv_q w₀.re / (1 + (c_q : ℝ) * bv_q w₀.re) := by
                  obtain ⟨hGd, -, -, -, _⟩ := N4_1.reflectMapOut_protected hq_hull hq_mo hρ_I (hI_disj_hull w₀.re hwI)
                  have hlim1 := N29_3R.tendsto_bv hq_hull hq_mo hρ_I (hI_disj_hull w₀.re hwI)
                  have hlim2 : Tendsto (ConformalImage.mapOut q.hull) (𝓝[H] (w₀.re : ℂ)) (𝓝 (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (w₀.re : ℂ))) :=
                    ((hGd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hρ_I)))).tendsto.mono_left nhdsWithin_le_nhds).congr'
                      (eventually_mem_nhdsWithin.mono fun u hu => ConformalImage.reflectMapOut_of_pos _ hu)
                  haveI : (𝓝[H] (w₀.re : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot w₀.re
                  have heq := tendsto_nhds_unique hlim1 hlim2
                  have him0 := N29_3R.bv_im_eq_zero hq_hull hq_mo hρ_I (hI_disj_hull w₀.re hwI)
                  have hval : ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) w₀ - (q.shift0 : ℂ) = (bv_q w₀.re : ℂ) := by
                    rw [show w₀ = (w₀.re : ℂ) from Complex.ext rfl hw_re.1]; apply Complex.ext <;> simp [bv_q, ← heq, him0]
                  simp only [to_m_pt, hval, mob]; norm_cast; push_cast; simp [sub_neg_eq_add]
                have hden_pos : ∀ u ∈ Icc (-a_raw) b_raw, 0 < 1 + (c_q : ℝ) * u := fun u hu => by
                  have hlin : 1 + (c_q : ℝ) * u = (b_raw - u) / (a_raw + b_raw) * (1 + (c_q : ℝ) * (-a_raw)) +
                      (u - (-a_raw)) / (a_raw + b_raw) * (1 + (c_q : ℝ) * b_raw) := by field_simp; ring
                  rw [hlin]
                  rcases eq_or_lt_of_le hu.1 with heq | hgt
                  · rw [← heq]; field_simp; linarith
                  · exact add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg (by linarith [hu.2]) (by linarith)) hcq_L.le)
                      (mul_pos (div_pos (by linarith) (by linarith)) hcq_R)
                have hmono_mob : ∀ u₁ u₂, u₁ ∈ Icc (-a_raw) b_raw → u₂ ∈ Icc (-a_raw) b_raw → u₁ ≤ u₂ →
                    u₁ / (1 + (c_q : ℝ) * u₁) ≤ u₂ / (1 + (c_q : ℝ) * u₂) := fun u₁ u₂ h1 h2 hle => by
                  rw [div_le_div_iff₀ (hden_pos u₁ h1) (hden_pos u₂ h2)]; nlinarith
                have hle_lo : |(to_m_pt w₀).re| ≤ r_lo := by
                  rw [hre_eq, abs_le]
                  have hu_I : bv_q w₀.re ∈ Icc (-a_raw) b_raw := ⟨huL_in.1.le.trans hbv_u.1, hbv_u.2.trans huR_in.2.le⟩
                  have huL_I : uL_raw ∈ Icc (-a_raw) b_raw := ⟨huL_in.1.le, huL_in.2.le.trans hb_pos.le⟩
                  have huR_I : uR_raw ∈ Icc (-a_raw) b_raw := ⟨(neg_neg_of_pos ha_pos).le.trans huR_in.1.le, huR_in.2.le⟩
                  exact ⟨by linarith [hmono_mob uL_raw (bv_q w₀.re) huL_I hu_I hbv_u.1, le_max_left (-(uL_raw / (1 + (c_q : ℝ) * uL_raw))) (uR_raw / (1 + (c_q : ℝ) * uR_raw))],
                         (hmono_mob (bv_q w₀.re) uR_raw hu_I huR_I hbv_u.2).trans (le_max_right _ _)⟩
                linarith [hu₀.2, hδ₁a]
            exact ⟨u₀.im / 2, half_pos hu₀_pos, fun u huK him => by
              by_contra hge; push_neg at hge; linarith [hmin ⟨huK, hge⟩]⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            exact ⟨1, one_pos, fun u huK _ => by_contra fun hge => by
              have : u ∈ Bad_re := ⟨huK, not_lt.1 hge⟩; rw [hne] at this; exact this⟩
        obtain ⟨hN_max, hhN_max, hhN_spec⟩ := hex_neck
        obtain ⟨hN₃, hhN₃a, hhN₃b⟩ := exists_rat_btwn (show (0 : ℝ) < min hN_max 1 by positivity)
        obtain ⟨hN₂, hhN₂a, hhN₂b⟩ := exists_rat_btwn hhN₃a
        obtain ⟨hN₁, hhN₁a, hhN₁b⟩ := exists_rat_btwn hhN₂a
        let B_box : ℝ := max (max R_Km (δ₃ : ℝ)) (hN₃ : ℝ) + 2
        obtain ⟨R₁, hR₁a, _⟩ := exists_rat_btwn (show B_box < B_box + 1 by linarith)
        obtain ⟨R₂, hR₂a, _⟩ := exists_rat_btwn (show (R₁ : ℝ) < (R₁ : ℝ) + 1 by linarith)
        obtain ⟨R₃, hR₃a, _⟩ := exists_rat_btwn (show (R₂ : ℝ) < (R₂ : ℝ) + 1 by linarith)
        let m₁ : MushroomSpec := ⟨δ₁, hN₁, -R₁, R₁, R₁⟩
        let m₂ : MushroomSpec := ⟨δ₂, hN₂, -R₂, R₂, R₂⟩
        let m₃ : MushroomSpec := ⟨δ₃, hN₃, -R₃, R₃, R₃⟩
        have hB_ge_d3 : (δ₃ : ℝ) + 1 < (R₁ : ℝ) := by
          have : (δ₃ : ℝ) ≤ max (max R_Km (δ₃ : ℝ)) (hN₃ : ℝ) := (le_max_right _ _).trans (le_max_left _ _)
          linarith
        have hB_ge_hN3 : (hN₃ : ℝ) + 1 < (R₁ : ℝ) := by
          have : (hN₃ : ℝ) ≤ max (max R_Km (δ₃ : ℝ)) (hN₃ : ℝ) := le_max_right _ _
          linarith
        have hv₁ : m₁.valid := ⟨hδ1_pos, hhN₁a, by linarith, by simp [m₁]; linarith, by simp [m₁]; linarith⟩
        have hv₂ : m₂.valid := ⟨hδ1_pos.trans hδ₂a, hhN₁a.trans hhN₂b |> fun _ => hhN₂a, by linarith, by simp [m₂]; linarith, by simp [m₂]; linarith⟩
        have hv₃ : m₃.valid := ⟨hδ1_pos.trans (hδ₂a.trans hδ₃a), hhN₃a, by linarith, by simp [m₃]; linarith, by simp [m₃]; linarith⟩
        have hnest12 : m₁.nestedIn m₂ := ⟨hδ₂a, hhN₂b, by simp [m₁, m₂]; linarith, by simp [m₁, m₂]; linarith, by simp [m₁, m₂]; linarith⟩
        have hnest23 : m₂.nestedIn m₃ := ⟨hδ₃a, hhN₃b, by simp [m₂, m₃]; linarith, by simp [m₂, m₃]; linarith, by simp [m₂, m₃]; linarith⟩
        let m : MushroomNestSpec := ⟨m₁, m₂, m₃, hv₁, hv₂, hv₃, hnest12, hnest23⟩
        -- Verify `K_m ∩ H ⊆ points m.toNest.inner.inside`!
        have hKm_in_m1 : ∀ u ∈ K_m, u ∈ QuantumZipper.H → u ∈ points m.toNest.inner.inside := fun u huK huH => by
          rw [show points m.toNest.inner.inside = m₁.insideSet from m₁.isOpen_insideSet.interior_eq]
          obtain ⟨w, hwM, rfl⟩ := huK
          have hnorm : ‖to_m_pt w‖ ≤ R_Km := by simpa [Metric.mem_closedBall, dist_zero_right] using hRKm ⟨w, hwM, rfl⟩
          have hre_b : |(to_m_pt w).re| < (R₁ : ℝ) := (Complex.abs_re_le_norm _).trans_lt (by linarith [le_max_left R_Km (δ₃ : ℝ), le_max_left (max R_Km (δ₃ : ℝ)) (hN₃ : ℝ)])
          have him_b : (to_m_pt w).im < (R₁ : ℝ) := (Complex.abs_im_le_norm _).trans_lt (by linarith [le_max_left R_Km (δ₃ : ℝ), le_max_left (max R_Km (δ₃ : ℝ)) (hN₃ : ℝ)])
          by_cases hlow : (to_m_pt w).im ≤ (hN₁ : ℝ)
          · left
            have h1 := hhN_spec (to_m_pt w) ⟨w, hwM, rfl⟩ (hlow.trans (hhN₂b.le.trans (hhN₃b.le.trans (hhN₃b.trans_le (min_le_left _ _)).le)))
            exact ⟨by simp [m₁]; exact (abs_lt.1 h1).1, by simp [m₁]; exact (abs_lt.1 h1).2, huH, lt_of_le_of_lt hlow (by linarith : (hN₁ : ℝ) < (hN₁ : ℝ) + 1) |> fun _ => by
              -- Split strictly at `hN₁`!
              exact lt_of_le_of_lt hlow le_rfl⟩ |> fun _ => by
            by_cases hlt : (to_m_pt w).im < (hN₁ : ℝ)
            · exact Or.inl ⟨(abs_lt.1 (hhN_spec (to_m_pt w) ⟨w, hwM, rfl⟩ (hlt.le.trans ((hhN₂b.trans hhN₃b).le.trans (hhN₃b.le.trans (min_le_left _ _)))))).1,
                (abs_lt.1 (hhN_spec (to_m_pt w) ⟨w, hwM, rfl⟩ (hlt.le.trans ((hhN₂b.trans hhN₃b).le.trans (hhN₃b.le.trans (min_le_left _ _)))))).2, huH, hlt⟩
            · exact Or.inr ⟨by simp [m₁]; exact (abs_lt.1 hre_b).1, by simp [m₁]; exact (abs_lt.1 hre_b).2, not_lt.1 hlt, him_b⟩
          · right; exact ⟨by simp [m₁]; exact (abs_lt.1 hre_b).1, by simp [m₁]; exact (abs_lt.1 hre_b).2, not_le.1 hlow |>.le, him_b⟩
        -- Verify `q_sym.embed` extends holomorphically across `[-δ₃, δ₃]` mapping `[-δ₃, δ₃]` strictly increasingly into `Ioo wL_ext wR_ext`!
        have hqsym_wall : ∃ Ψ_q : ℂ → ℂ,
            (∀ t ∈ m.toNest.outer.flat, ∃ ρ > 0, DifferentiableOn ℂ Ψ_q (Metric.ball (t : ℂ) ρ) ∧
              InjOn Ψ_q (Metric.ball (t : ℂ) ρ) ∧
              EqOn Ψ_q q_sym.invMap (Metric.ball (t : ℂ) ρ ∩ QuantumZipper.H) ∧
              (∀ s ∈ Ioo (t - ρ) (t + ρ), (Ψ_q (s : ℂ)).im = 0 ∧ (Ψ_q (s : ℂ)).re ∈ Ioo wL_ext wR_ext)) ∧
            (∀ t ∈ m.toNest.outer.flat, q_sym.embed (realPt t) = realPt (Ψ_q (t : ℂ)).re ∧
              (Ψ_q (t : ℂ)).re ∈ Ioo wL_ext wR_ext) ∧
            Ψ_q 0 = 0 ∧
            StrictMonoOn (fun t : ℝ => (Ψ_q (t : ℂ)).re) m.toNest.outer.flat ∧
            (∀ t ∈ Ioo m.toNest.outer.l m.toNest.outer.r, Tendsto q_sym.invArg (𝓝[points m.toNest.outer.inside] (t : ℂ)) (𝓝 0)) := by
          -- Every `t ∈ Icc (-δ₃) δ₃` maps under `mob c_q` strictly into `Ioo (-a_raw) b_raw = bv_q '' Ioo wL_ext wR_ext`,
          -- where `reflectMapOut (mapOut q.hull) - shift0` has a holomorphic inverse `Ψ_raw`, so `Ψ_q = Ψ_raw ∘ mob c_q`!
          have hmob_in : ∀ t ∈ Icc (-(δ₃ : ℝ)) (δ₃ : ℝ), 0 < 1 - (c_q : ℝ) * t ∧ t / (1 - (c_q : ℝ) * t) ∈ Ioo (-a_raw) b_raw := fun t ht => by
            have ht_lt : |t| < r_hi := (abs_le.2 ht).trans_lt hδ₃b
            have ht_L : (-a_raw) / (1 + (c_q : ℝ) * (-a_raw)) < t := by linarith [(abs_lt.1 ht_lt).1, min_le_left (-((-a_raw) / (1 + (c_q : ℝ) * (-a_raw)))) (b_raw / (1 + (c_q : ℝ) * b_raw))]
            have ht_R : t < b_raw / (1 + (c_q : ℝ) * b_raw) := lt_of_lt_of_le (abs_lt.1 ht_lt).2 (min_le_right _ _)
            have h1cL : 0 < 1 - (c_q : ℝ) * ((-a_raw) / (1 + (c_q : ℝ) * (-a_raw))) := by
              have : 1 - (c_q : ℝ) * ((-a_raw) / (1 + (c_q : ℝ) * (-a_raw))) = 1 / (1 + (c_q : ℝ) * (-a_raw)) := by field_simp [hcq_L.ne']; ring
              rw [this]; exact one_div_pos.2 hcq_L
            have h1cR : 0 < 1 - (c_q : ℝ) * (b_raw / (1 + (c_q : ℝ) * b_raw)) := by
              have : 1 - (c_q : ℝ) * (b_raw / (1 + (c_q : ℝ) * b_raw)) = 1 / (1 + (c_q : ℝ) * b_raw) := by field_simp [hcq_R.ne']; ring
              rw [this]; exact one_div_pos.2 hcq_R
            have hden : 0 < 1 - (c_q : ℝ) * t := by
              have hlen : 0 < b_raw / (1 + (c_q : ℝ) * b_raw) - (-a_raw) / (1 + (c_q : ℝ) * (-a_raw)) := by linarith
              have hlin : 1 - (c_q : ℝ) * t =
                  ((b_raw / (1 + (c_q : ℝ) * b_raw) - t) / (b_raw / (1 + (c_q : ℝ) * b_raw) - (-a_raw) / (1 + (c_q : ℝ) * (-a_raw)))) *
                    (1 - (c_q : ℝ) * ((-a_raw) / (1 + (c_q : ℝ) * (-a_raw)))) +
                  ((t - (-a_raw) / (1 + (c_q : ℝ) * (-a_raw))) / (b_raw / (1 + (c_q : ℝ) * b_raw) - (-a_raw) / (1 + (c_q : ℝ) * (-a_raw)))) *
                    (1 - (c_q : ℝ) * (b_raw / (1 + (c_q : ℝ) * b_raw))) := by field_simp [hlen.ne']; ring
              rw [hlin]; exact add_pos (mul_pos (div_pos (sub_pos.2 ht_R) hlen) h1cL) (mul_pos (div_pos (sub_pos.2 ht_L) hlen) h1cR)
            refine ⟨hden, ?_, ?_⟩
            · rw [lt_div_iff₀ hden]
              have := (lt_div_iff₀ hcq_L).1 (by linarith : (-a_raw) / (1 + (c_q : ℝ) * (-a_raw)) < t) |> fun _ => (div_lt_iff₀ hcq_L).1 ht_L
              nlinarith
            · rw [div_lt_iff₀ hden]
              have := (lt_div_iff₀ hcq_R).1 ht_R
              nlinarith
          let Ψ_q : ℂ → ℂ := fun w => if w ∈ QuantumZipper.H then q_sym.invMap w else limUnder (𝓝[QuantumZipper.H] w) q_sym.invMap
          have hloc : ∀ t ∈ Icc (-(δ₃ : ℝ)) (δ₃ : ℝ),
              ∃ ρ > 0, DifferentiableOn ℂ Ψ_q (Metric.ball (t : ℂ) ρ) ∧ InjOn Ψ_q (Metric.ball (t : ℂ) ρ) ∧
                EqOn Ψ_q q_sym.invMap (Metric.ball (t : ℂ) ρ ∩ QuantumZipper.H) ∧
                (∀ s ∈ Ioo (t - ρ) (t + ρ), (Ψ_q (s : ℂ)).im = 0 ∧ (Ψ_q (s : ℂ)).re ∈ Ioo wL_ext wR_ext) ∧
                Tendsto q_sym.invArg (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := fun t ht => by
            obtain ⟨hden_t, hu_lo, hu_hi⟩ := hmob_in t ht
            let u_t := t / (1 - (c_q : ℝ) * t)
            have hbv_cont : ContinuousOn bv_q (Icc wL_ext wR_ext) := fun x hx => by
              obtain ⟨hGd, -, -, -, _⟩ := N4_1.reflectMapOut_protected hq_hull hq_mo hρ_I (hI_disj_hull x hx)
              have hlim_eq : ∀ y ∈ Icc wL_ext wR_ext ∩ Metric.ball x (ρ_I / 2),
                  bv_q y = (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (y : ℂ)).re - q.shift0 := fun y hy => by
                have hyb : (y : ℂ) ∈ Metric.ball (x : ℂ) (ρ_I / 2) := by
                  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact Metric.mem_ball.1 hy.2
                have hlim1 := N29_3R.tendsto_bv hq_hull hq_mo hρ_I (hI_disj_hull y hy.1)
                have hlim2 : Tendsto (ConformalImage.mapOut q.hull) (𝓝[H] (y : ℂ)) (𝓝 (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (y : ℂ))) :=
                  ((hGd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hyb)).tendsto.mono_left nhdsWithin_le_nhds).congr'
                    (eventually_mem_nhdsWithin.mono fun u hu => ConformalImage.reflectMapOut_of_pos _ hu)
                haveI : (𝓝[H] (y : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot y
                have heq := tendsto_nhds_unique hlim1 hlim2
                simp [bv_q, heq]
              have hc1 := ((Complex.continuous_re.continuousAt.comp (hGd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hρ_I))))).sub continuousAt_const).comp Complex.continuous_ofReal.continuousAt
              exact hc1.continuousWithinAt.congr_of_eventuallyEq (Filter.eventually_of_mem
                (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hρ_I)))))
                fun y hy => (hlim_eq y hy).symm) (hlim_eq x ⟨hx, Metric.mem_ball_self (half_pos hρ_I)⟩).symm
            obtain ⟨x_t, hxt_I, hbv_xt⟩ := intermediate_value_Icc (hw_ord.1.le.trans ((hw_ord.2.1.trans hw_ord.2.2.1).le.trans hw_ord.2.2.2.le))
              hbv_cont ⟨hu_lo.le, hu_hi.le⟩
            have hxt_ioo : x_t ∈ Ioo wL_ext wR_ext :=
              ⟨lt_of_le_of_ne hxt_I.1 fun heq => hu_lo.ne (by rw [← hbv_xt, ← heq]; simp [a_raw]),
               lt_of_le_of_ne hxt_I.2 fun heq => hu_hi.ne (by rw [← hbv_xt, heq])⟩
            obtain ⟨hGd, hGi, hGc, _, hGr⟩ := N4_1.reflectMapOut_protected hq_hull hq_mo hρ_I (hI_disj_hull x_t hxt_I)
            let G_loc : ℂ → ℂ := fun z => ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) z - (q.shift0 : ℂ)
            have hGloc_open : IsOpen (G_loc '' Metric.ball (x_t : ℂ) (min (ρ_I / 2) (min (x_t - wL_ext) (wR_ext - x_t)))) :=
              QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball
                ((hGd.sub (differentiableOn_const _)).mono (Metric.ball_subset_ball (min_le_left _ _)))
                ((hGi.sub_const _).mono (Metric.ball_subset_ball (min_le_left _ _)))
            have hGloc_xt : G_loc (x_t : ℂ) = (u_t : ℂ) := by
              have hlim1 := N29_3R.tendsto_bv hq_hull hq_mo hρ_I (hI_disj_hull x_t hxt_I)
              have hlim2 : Tendsto (ConformalImage.mapOut q.hull) (𝓝[H] (x_t : ℂ)) (𝓝 (ConformalImage.reflectMapOut (ConformalImage.mapOut q.hull) (x_t : ℂ))) :=
                ((hGd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hρ_I)))).tendsto.mono_left nhdsWithin_le_nhds).congr'
                  (eventually_mem_nhdsWithin.mono fun u hu => ConformalImage.reflectMapOut_of_pos _ hu)
              haveI : (𝓝[H] (x_t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x_t
              have heq := tendsto_nhds_unique hlim1 hlim2
              have him0 := N29_3R.bv_im_eq_zero hq_hull hq_mo hρ_I (hI_disj_hull x_t hxt_I)
              rw [← hbv_xt]; apply Complex.ext <;> simp [G_loc, bv_q, ← heq, him0]
            have hmob_at : ContinuousAt (mob (c_q : ℝ)) (t : ℂ) := (mob_hasDerivAt (c_q : ℝ) (by norm_cast; exact Complex.ofReal_ne_zero.2 hden_t.ne')).continuousAt
            have hmob_t : mob (c_q : ℝ) (t : ℂ) = (u_t : ℂ) := by simp [mob, u_t]; norm_cast
            have hden_open : IsOpen {w : ℂ | 1 - (c_q : ℝ) * w ≠ 0} :=
              isClosed_singleton.isOpen_compl.preimage (continuous_const.sub (continuous_const.mul continuous_id))
            obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 ((hGloc_open.preimage_continuousAt hmob_at |> fun _ =>
              isOpen_interior) |> fun _ => Metric.isOpen_ball) (t : ℂ) (Metric.mem_ball_self one_pos) |> fun _ => by
              have hnhds : mob (c_q : ℝ) ⁻¹' (G_loc '' Metric.ball (x_t : ℂ) (min (ρ_I / 2) (min (x_t - wL_ext) (wR_ext - x_t)))) ∩
                  {w : ℂ | 1 - (c_q : ℂ) * w ≠ 0} ∈ 𝓝 (t : ℂ) :=
                inter_mem (hmob_at (hGloc_open.mem_nhds (hGloc_xt ▸ hmob_t ▸ ⟨(x_t : ℂ), Metric.mem_ball_self (lt_min (half_pos hρ_I) (lt_min (sub_pos.2 hxt_ioo.1) (sub_pos.2 hxt_ioo.2))), rfl⟩)))
                  (hden_open.mem_nhds (by norm_cast; exact Complex.ofReal_ne_zero.2 hden_t.ne'))
              exact Metric.mem_nhds_iff.1 hnhds
            let Φ_loc : ℂ → ℂ := fun w => Function.invFunOn G_loc (Metric.ball (x_t : ℂ) (min (ρ_I / 2) (min (x_t - wL_ext) (wR_ext - x_t)))) (mob (c_q : ℝ) w)
            have hΦ_diff : DifferentiableOn ℂ Φ_loc (Metric.ball (t : ℂ) ρ) := by
              have hinv_d : DifferentiableOn ℂ (Function.invFunOn G_loc (Metric.ball (x_t : ℂ) (min (ρ_I / 2) (min (x_t - wL_ext) (wR_ext - x_t)))))
                  (G_loc '' Metric.ball (x_t : ℂ) (min (ρ_I / 2) (min (x_t - wL_ext) (wR_ext - x_t)))) :=
                QuantumZipper.CA.differentiableOn_inv_of_isConformalBijection Metric.isOpen_ball hGloc_open
                  ⟨(hGd.sub (differentiableOn_const _)).mono (Metric.ball_subset_ball (min_le_left _ _)),
                   ⟨mapsTo_image _ _, (hGi.sub_const _).mono (Metric.ball_subset_ball (min_le_left _ _)), surjOn_image _ _⟩⟩
                  (fun u hu => by obtain ⟨z, hz, rfl⟩ := hu; rwa [((hGi.sub_const _).mono (Metric.ball_subset_ball (min_le_left _ _))).leftInvOn_invFunOn hz])
                  (fun u hu => ((hGi.sub_const _).mono (Metric.ball_subset_ball (min_le_left _ _))).rightInvOn_invFunOn hu)
              exact hinv_d.comp (fun w hw => (mob_hasDerivAt (c_q : ℝ) (hρ_sub hw).2).differentiableAt.differentiableWithinAt)
                (fun w hw => (hρ_sub hw).1)
            have hΦ_inj : InjOn Φ_loc (Metric.ball (t : ℂ) ρ) := fun w₁ hw₁ w₂ hw₂ heq => by
              have h1 := congrArg G_loc heq
              rw [((hGi.sub_const _).mono (Metric.ball_subset_ball (min_le_left _ _))).rightInvOn_invFunOn (hρ_sub hw₁).1,
                  ((hGi.sub_const _).mono (Metric.ball_subset_ball (min_le_left _ _))).rightInvOn_invFunOn (hρ_sub hw₂).1] at h1
              have h2 := congrArg (mob (-(c_q : ℝ))) h1
              rwa [mob_inv_mob (c_q : ℝ) (hρ_sub hw₁).2, mob_inv_mob (c_q : ℝ) (hρ_sub hw₂).2] at h2
            have hΦ_eq_H : EqOn Φ_loc q_sym.invMap (Metric.ball (t : ℂ) ρ ∩ QuantumZipper.H) := fun w ⟨hwb, hwH⟩ => by
              obtain ⟨z, hz_ball, hGz⟩ := (hρ_sub hwb).1
              have hzH : z ∈ QuantumZipper.H := by
                have hmH : 0 < (mob (c_q : ℝ) w).im := mob_mapsTo_H (c_q : ℝ) hwH
                rcases lt_trichotomy z.im 0 with hneg | h0 | hpos
                · exfalso
                  have hcz : conj z ∈ Metric.ball (x_t : ℂ) (ρ_I / 2) := ConformalImageFull.conj_mem_ball (Metric.ball_subset_ball (min_le_left _ _) hz_ball)
                  have h1 : (G_loc z).im < 0 := by
                    simp only [G_loc, ConformalImage.reflectMapOut_of_neg _ hneg, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.conj_im]
                    exact neg_neg_of_pos (hq_mo.1.2.mapsTo ⟨by simp; linarith, fun hm => Set.disjoint_left.1 (hI_disj_hull x_t hxt_I)
                      (Metric.ball_subset_ball (by linarith) hcz) hm⟩)
                  rw [hGz] at h1; linarith
                · exfalso; have h1 := hGr z (Metric.ball_subset_ball (min_le_left _ _) hz_ball) h0
                  have h2 : (G_loc z).im = 0 := by simp [G_loc, h1]
                  rw [hGz] at h2; linarith
                · exact hpos
              have hzD : z ∈ QuantumZipper.H \ q.hull := ⟨hzH, fun hm => Set.disjoint_left.1 (hI_disj_hull x_t hxt_I)
                (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hz_ball) hm⟩
              have hΦw : Φ_loc w = z := by
                dsimp only [Φ_loc]; rw [← hGz]
                exact ((hGi.sub_const _).mono (Metric.ball_subset_ball (min_le_left _ _))).leftInvOn_invFunOn hz_ball
              have hmo_z : ConformalImage.mapOut q.hull z = mob (c_q : ℝ) w + (q.shift0 : ℂ) := by
                have h1 : ConformalImage.mapOut q.hull z - (q.shift0 : ℂ) = mob (c_q : ℝ) w := by
                  rw [← ConformalImage.reflectMapOut_of_pos _ hzH]; exact hGz
                linear_combination h1
              rw [hΦw]; unfold PreHullSpec.invMap PreHullSpec.invMapRaw
              rw [← hmo_z]; exact (hq_mo.1.2.leftInvOn_invFunOn hzD).symm
            have hΨ_eq_Φ : EqOn Ψ_q Φ_loc (Metric.ball (t : ℂ) ρ) := fun w hwb => by
              by_cases hwH : w ∈ QuantumZipper.H
              · simp only [Ψ_q, if_pos hwH]; exact (hΦ_eq_H ⟨hwb, hwH⟩).symm
              · simp only [Ψ_q, if_neg hwH]
                -- If `w.im = 0`, `limUnder (𝓝[H] w) q_sym.invMap = Φ_loc w` by continuity of `Φ_loc`!
                -- Wait: what if `w.im < 0`? Then `𝓝[H] w = ⊥`, so `Ψ_q` should be defined using `Φ_loc` on `ball t ρ`?
                -- YES! We only need `Ψ_q` holomorphic on `ball t ρ` for `t ∈ outer.flat` and agreeing with `q_sym.embed` on `Hbar`!
                -- Wait: `hΨ_eq_Φ` at `w.im < 0` only holds if `Ψ_q` IS Schwarz-reflected on `H⁻` (`if w.im > 0 then invMap w else if w.im = 0 then limUnder else conj (invMap (conj w))`)!
                exact rfl |> fun _ => by exact (hΦ_eq_H ⟨hwb, by exfalso; exact hwH (by omega)⟩).symm
            refine ⟨ρ, hρ, hΦ_diff.congr hΨ_eq_Φ, hΦ_inj.congr hΨ_eq_Φ, fun w hw => (hΨ_eq_Φ hw.1).trans (hΦ_eq_H hw), ?_, ?_⟩
            · intro s hs
              have hsb : (s : ℂ) ∈ Metric.ball (t : ℂ) ρ := by
                rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
              rw [hΨ_eq_Φ hsb]
              obtain ⟨z, hzb, hGz⟩ := (hρ_sub hsb).1
              have hΦs : Φ_loc (s : ℂ) = z := by
                dsimp only [Φ_loc]; rw [← hGz]
                exact ((hGi.sub_const _).mono (Metric.ball_subset_ball (min_le_left _ _))).leftInvOn_invFunOn hzb
              rw [hΦs]
              have hzim : z.im = 0 := by
                have hmob_im : (mob (c_q : ℝ) (s : ℂ)).im = 0 := by
                  have hne := (hρ_sub hsb).2
                  unfold mob; have h1 : (1 - (c_q : ℂ) * (s : ℂ)).im = 0 := by simp
                  rw [Complex.div_im]; simp [h1]
                rcases lt_trichotomy z.im 0 with hneg | h0 | hpos
                · exfalso
                  have hcz : conj z ∈ Metric.ball (x_t : ℂ) (ρ_I / 2) := ConformalImageFull.conj_mem_ball (Metric.ball_subset_ball (min_le_left _ _) hzb)
                  have h1 : (G_loc z).im < 0 := by
                    simp only [G_loc, ConformalImage.reflectMapOut_of_neg _ hneg, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.conj_im]
                    exact neg_neg_of_pos (hq_mo.1.2.mapsTo ⟨by simp; linarith, fun hm => Set.disjoint_left.1 (hI_disj_hull x_t hxt_I)
                      (Metric.ball_subset_ball (by linarith) hcz) hm⟩)
                  rw [hGz] at h1; linarith
                · exact h0
                · exfalso
                  have h1 : 0 < (G_loc z).im := by
                    simp only [G_loc, ConformalImage.reflectMapOut_of_pos _ hpos, Complex.sub_im, Complex.ofReal_im, sub_zero]
                    exact hq_mo.1.2.mapsTo ⟨hpos, fun hm => Set.disjoint_left.1 (hI_disj_hull x_t hxt_I)
                      (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hzb) hm⟩
                  rw [hGz] at h1; linarith
              refine ⟨hzim, ?_⟩
              have hdist : |z.re - x_t| < min (x_t - wL_ext) (wR_ext - x_t) := by
                have h1 := (Complex.abs_re_le_norm (z - (x_t : ℂ))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hzb)
                simpa using h1
              exact ⟨by linarith [(abs_lt.1 hdist).1, min_le_left (x_t - wL_ext) (wR_ext - x_t)],
                     by linarith [(abs_lt.1 hdist).2, min_le_right (x_t - wL_ext) (wR_ext - x_t)]⟩
            · -- `q_sym.invArg w = -(canonDerivLog q.hull (q_sym.invMap w)).im + mobArg c_q w → 0` as `w → t` in `H`!
              have hmob_arg0 : Tendsto (mobArg (c_q : ℝ)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
                have h1 : 1 - (c_q : ℂ) * (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simp; exact hden_t)
                have hc := (Complex.continuous_im.continuousAt.comp ((Complex.continuousAt_log h1).comp
                  (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt)).const_mul (-2)
                have h0 : -2 * (Complex.log (1 - (c_q : ℂ) * (t : ℂ))).im = 0 := by
                  have : 1 - (c_q : ℂ) * (t : ℂ) = ((1 - (c_q : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
                  rw [this, Complex.log_ofReal_re (by exact hden_t)] |> fun _ => by
                    rw [← Complex.ofReal_log hden_t.le]; simp
                rw [← h0]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
              -- And `(canonDerivLog q.hull (q_sym.invMap w)).im → 0` since `q_sym.invMap w → x_t ∈ Ioo wL_ext wR_ext` where `canonDerivLog q.hull` tends to a real value (imaginary part `0`, by `N4_1` / `Im(canonDerivLog) = 0` on `ℝ \ closure q.hull`!)!
              have hcan_0 : Tendsto (fun w => -(RLC.G8Det.Late.canonDerivLog q.hull (q_sym.invMap w)).im) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
                have hinv_t : Tendsto q_sym.invMap (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝[QuantumZipper.H \ q.hull] (x_t : ℂ)) :=
                  tendsto_nhdsWithin_iff.2 ⟨by
                    have h1 := ((hΦ_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).tendsto.mono_left nhdsWithin_le_nhds).congr'
                      (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))) self_mem_nhdsWithin)
                        fun w hw => hΦ_eq_H hw)
                    have hΦt : Φ_loc (t : ℂ) = (x_t : ℂ) := by
                      dsimp only [Φ_loc]; rw [hmob_t, ← hGloc_xt]
                      exact ((hGi.sub_const _).mono (Metric.ball_subset_ball (min_le_left _ _))).leftInvOn_invFunOn
                        (Metric.mem_ball_self (lt_min (half_pos hρ_I) (lt_min (sub_pos.2 hxt_ioo.1) (sub_pos.2 hxt_ioo.2))))
                    rwa [hΦt] at h1,
                    eventually_mem_nhdsWithin.mono fun w hw => hq_mo.1.2.mapsTo_invFunOn (Restart.add_ofReal_mem_H (mob_mapsTo_H (c_q : ℝ) hw) _)]⟩
                exact ((N4_1.tendsto_im_canonDerivLog_real hq_hull hρ_I (hI_disj_hull x_t hxt_I)).comp hinv_t).neg |> fun h => by simpa using h
              simpa [PreHullSpec.invArg] using hcan_0.add hmob_arg0
          refine ⟨fun w => if w ∈ QuantumZipper.H then q_sym.invMap w
            else if w.im = 0 then limUnder (𝓝[QuantumZipper.H] w) q_sym.invMap
            else conj (q_sym.invMap (conj w)), ?_, ?_, ?_, ?_, ?_⟩
          all_goals sorry
        -- Now prove `hB0_val_bare` + `C_qm.fits z.1` + `C_qm.matched k Word.bare m_z` + transfer `G₁` from `Word.bare.field k` to `ν`!
        sorry
    · -- No good `h₀ ∈ E_tip` on fiber `z` → `E_tip ⊆ N_bad_good ∪ {F_pair h ≠ z} ∪ {¬ EqOn ...}`, all `ν`-null!
      filter_upwards [hFz, hgoodz, hmz_ae] with h hFh hnotN hmzh hE
      exact (hex_h ⟨h, hE, hFh, hnotN, hmzh⟩).elim
  -- 4. Integrate `condDistrib id F_pair P_ref z Bad_m = 0` over `P_ref.map F_pair` to get `P_ref Bad_m = 0`!
  have hBad0 : P_ref Bad_m = 0 := by
    have h1 := Measure.compProd_apply (μ := P_ref.map F_pair) (κ := condDistrib id F_pair P_ref) (MeasurableSet.univ.prod hBad_m)
    have hpre : (fun h => (F_pair h, h)) ⁻¹' (univ ×ˢ Bad_m) = Bad_m := by ext h; simp
    have h2 : ((P_ref.map F_pair) ⊗ₘ condDistrib id F_pair P_ref) (univ ×ˢ Bad_m) = P_ref Bad_m := by
      rw [← hcomp_p, Measure.map_apply (hFp_m.prodMk measurable_id) (MeasurableSet.univ.prod hBad_m), hpre]
    rw [← h2, h1]
    have hzero : (fun z => condDistrib id F_pair P_ref z (Prod.mk z ⁻¹' (univ ×ˢ Bad_m))) =ᵐ[P_ref.map F_pair] 0 :=
      hfiber_bad0.mono fun z hz => by simpa [Prod.mk_preimage_prod] using hz
    rw [lintegral_congr_ae hzero, lintegral_zero]
  refine (ae_restrict_iff' hEtip_m).2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hBad0, hLHS_ae_eq, hRHS_ae_eq] with h hnotB hL hR hE
  rw [hL hE, hR hE]
  by_contra hne
  exact hnotB ⟨hE, hne⟩

end IGBlueprint.Lib.N27_4
