import IGBlueprint.Lib.N79_1FedFilSec
import IGBlueprint.Lib.N79_1FedFilIdx
import IGBlueprint.Lib.N79_1FedFilLaw
import IGBlueprint.Lib.N27_6Fin
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N26_1FinBank
import IGBlueprint.Lib.N5_3CellMatchData

/-!
# `FieldStep` of node 79.1

`collar_law`: one conditional law `κ` of the half-plane field given the ray serves all rational collars: in each of them it has the property of
`N27_6Fin.finalField`, by uniqueness of conditional laws. **`fieldStep : FieldStep`**: at a landing one takes a collar so small that it does not contain the
point of the time `u`; then a sector of 27.6 on the side of the arc is the chart of the corner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedFil

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_6Fin
open IGBlueprint.Lib.N79_1FedRch (Corn CornLaw FieldStep corner)
open IGBlueprint.Lib.N43_3Fin (colr good_colr mz gap_of_arm frontier_around colr_slit)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N43_2Fin (Xr Lv lands_iff ae_fine_half version isProb_law)

variable {k : ℝ} {b : Steps} {z : ℂ}

/-- The radii of the collars. -/
def rad (z : ℂ) (n : ℕ) : ℝ := min (1 / ((n : ℝ) + 1)) z.im

theorem rad_pos (hz : z ∈ H) (n : ℕ) : 0 < rad z n := lt_min (by positivity) hz

/-- The field of the half-plane, seen from the seed. -/
def seen (k : ℝ) (z : ℂ) : HField → Fld (around hWin z) := moveField (around hWin z) z (0 * (Seed.flow k 0 0).σ)

theorem seen_facts (z : ℂ) : DifferentiableOn ℂ (fun w : ℂ => w + z) (points (around hWin z)) ∧ InjOn (fun w : ℂ => w + z) (points (around hWin z)) ∧
    MapsTo (fun w : ℂ => w + z) (points (around hWin z)) (points hWin) :=
  ⟨by fun_prop, fun _ _ _ _ h => add_right_cancel h, fun _ hw => N25_6Fin.mem_around_hWin.1 hw⟩

theorem measurable_seen (k : ℝ) (z : ℂ) : Measurable (seen k z) := by
  obtain ⟨h1, h2, h3⟩ := seen_facts z
  exact N25_6.measurable_pullAdd_window h1 h2 h3 continuousOn_const

/-- What one conditional law does in the collar of `q`. -/
def ColAt (k : ℝ) (b : Steps) (z : ℂ) (γ : Ray) (μ : Measure HField) (q : ℚ) (n : ℕ) : Prop :=
  ∀ j x, (colr b z (0 * chi k) q (rad z n)).lands (around hWin z) (.flow k 0 0) γ j x → ∀ e : Side,
    (∃ d, ((colr b z (0 * chi k) q (rad z n)).arm (around hWin z) (.flow k 0 0) γ j).wallGap k x (colr b z (0 * chi k) q (rad z n)).value e d) ∧
    (∃ S α, (colr b z (0 * chi k) q (rad z n)).sector (around hWin z) (.flow k 0 0) γ j x e S α) ∧
    ∀ d, ((colr b z (0 * chi k) q (rad z n)).arm (around hWin z) (.flow k 0 0) γ j).wallGap k x (colr b z (0 * chi k) q (rad z n)).value e d →
      ∀ S α, (colr b z (0 * chi k) q (rad z n)).sector (around hWin z) (.flow k 0 0) γ j x e S α →
        (μ.map (seen k z)).map ((colr b z (0 * chi k) q (rad z n)).reflectedField (.flow k 0 0) d e S α) ≪
          ((outW k e d).field k).map (restrictField (hCap 2))

/-- **One conditional law for all collars.** -/
theorem collar_law (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∃ κ : Ray → Measure HField, Given b.law (halfRay k 0 b z) id κ ∧
    ∀ᵐ G ∂b.law, ∀ (q : ℚ) (n : ℕ), Disjoint (ball (q : ℝ) (2 * rad z n)) (b.changes : Set ℝ) → ColAt k b z (halfRay k 0 b z G) (κ (halfRay k 0 b z G)) q n := by
  have hP := isProb_law hk hb
  have hs := N43_1Fin.sample_proper (h := id) N43_1Fin.half_greenian.2.1 (version (θ := 0) hk hb hz).2
  have hp : properData (around hWin z) (mz b z (0 * chi k)) :=
    N30_2Around.properData_around (0 * chi k) N43_1Fin.half_greenian.1 N43_1Fin.half_greenian.2.1 N43_1Fin.half_greenian.2.2.1
      (N25_6Fin.mean_spec hb).1 hz
  have hsm : b.law.map (fun h => (halfRay k 0 b z h, seen k z h)) = maximal (.flow k 0 0) (around hWin z) (mz b z (0 * chi k)) := hs.2
  have hsa : AEMeasurable (fun h => (halfRay k 0 b z h, seen k z h)) b.law := hs.1
  have hF : AEMeasurable (halfRay k 0 b z) b.law := measurable_fst.comp_aemeasurable hsa
  obtain ⟨κ, -, -, hκ⟩ := N30_4Fin.given_condF (D := (id : HField → HField)) hF aemeasurable_id
  refine ⟨κ, hκ, ae_all_iff.2 fun q => ae_all_iff.2 fun n => ?_⟩
  by_cases hd : Disjoint (ball (q : ℝ) (2 * rad z n)) (b.changes : Set ℝ)
  swap
  · exact Eventually.of_forall fun _ h => absurd h hd
  have hr := rad_pos hz n
  have hgood := good_colr (c := 0 * chi k) hk.1 hb hr (min_le_right _ _) (by linarith) hd
  obtain ⟨K, hK, hK2⟩ := finalField _ _ _ _ (N28_4Fin.good hk) hk.2 hp hgood
  have hG := geometry _ _ _ _ (N28_4Fin.good hk) hk.2 hp hgood
  have hmap : ∀ {R : Ray → Prop}, (∀ᵐ γ ∂(maximal (.flow k 0 0) (around hWin z) (mz b z (0 * chi k))).map Prod.fst, R γ) →
      ∀ᵐ h ∂b.law, R (halfRay k 0 b z h) := fun {R} hR => by
    have h1 := ae_of_ae_map measurable_fst.aemeasurable hR
    rw [← hsm] at h1
    exact ae_of_ae_map hsa h1
  -- the two conditional laws agree
  have hK' : Given b.law (halfRay k 0 b z) (seen k z) K := by
    rw [← hsm] at hK
    exact N73_1Fin.given_pull hsa hK
  have hκ' : Given b.law (halfRay k 0 b z) (seen k z) fun γ => (κ γ).map (seen k z) := N73_1Fin.given_map_right hκ (measurable_seen k z)
  have s1 : StandardBorelSpace (Fld (around hWin z)) := LQGMetric.standardBorelSpace_distOn _
  have hu := N27_1Fin.given_unique hκ' hK' (N26_1Fin.stdAe_std _)
  filter_upwards [hmap hK2, hmap hG, hu] with G g1 g2 g3 _ j x hl e
  refine ⟨(g2 j x hl e).1, (g2 j x hl e).2, fun d hd S α hS => ?_⟩
  have h1 := (g1 j x hl e d hd S α hS).1
  rw [← g3] at h1
  exact h1

/-- The field in the chart of the corner is the field of 27.6, up to a constant. -/
theorem read_corner (hk : flowing k) {q : ℚ} {n : ℕ} {γ : Ray} {j : ℤ} {x d : ℝ} {e : Side} {S : Sector} {α : ℂ → ℝ}
    (hS : (colr b z (0 * chi k) q (rad z n)).sector (around hWin z) (.flow k 0 0) γ j x e S α) :
    Measurable ((colr b z (0 * chi k) q (rad z n)).reflectedField (.flow k 0 0) d e S α : Fld (around hWin z) → Fld (hCap 2)) ∧
    ∀ h : HField, coordField (hCap 2) (fun ζ => S.f ζ + ((q : ℝ) : ℂ)) α (chi k) h =
      shift ((colr b z (0 * chi k) q (rad z n)).reflectedField (.flow k 0 0) d e S α (seen k z h)) (-(e.sign * lam k - d - b.value q)) := by
  obtain ⟨hr, hα, -, hSi, -, -, hSd, hSm, -⟩ := hS
  have hsub : points (hCap 2) ⊆ halfDisk S.r := by rw [hCap_pts]; exact fun z hz => ⟨hz.1, ball_subset_ball hr.le hz.2⟩
  have hd1 : DifferentiableOn ℂ S.f (points (hCap 2)) := hSd.mono hsub
  have hi1 : InjOn S.f (points (hCap 2)) := hSi.mono (hsub.trans subset_closure)
  have hαc : ContinuousOn α (points (hCap 2)) := hα.1.1.mono hsub
  set W := colr b z (0 * chi k) q (rad z n) with hW
  have hWf : ∀ ζ, W.f ζ = ζ + ((q : ℝ) : ℂ) - z := fun _ => rfl
  have hfd : DifferentiableOn ℂ (W.f ∘ S.f) (points (hCap 2)) := (hd1.add_const ((q : ℝ) : ℂ)).sub_const z
  have hfi : InjOn (W.f ∘ S.f) (points (hCap 2)) := fun a ha c hc h => hi1 ha hc (add_right_cancel (sub_left_injective h))
  have hfm : MapsTo (W.f ∘ S.f) (points (hCap 2)) (points (around hWin z)) := fun ζ hζ => by
    refine N25_6Fin.mem_around_hWin.2 ?_
    have h1 : 0 < (S.f ζ).im := (hSm (hsub hζ)).1
    show 0 < (S.f ζ + ((q : ℝ) : ℂ) - z + z).im
    rw [sub_add_cancel, Complex.add_im, Complex.ofReal_im, add_zero]; exact h1
  have hg : (fun ζ => W.correction (.flow k 0 0) (S.f ζ) - (Seed.flow k 0 0).σ * α ζ + e.sign * lam (Seed.flow k 0 0).q - d - W.value) =
      fun ζ => -chi k * α ζ + (e.sign * lam k - d - b.value q) := funext fun ζ => by
    rw [N25_6Fin.correction_eq hk.1]
    show -chi k * 0 - chi k * α ζ + e.sign * lam k - d - (b.value q + 0 * chi k) = _
    ring
  have hgc : ContinuousOn (fun ζ => -chi k * α ζ + (e.sign * lam k - d - b.value q)) (points (hCap 2)) := (continuousOn_const.mul hαc).add continuousOn_const
  have hR : ∀ h : Fld (around hWin z), W.reflectedField (.flow k 0 0) d e S α h =
      pullAdd (hCap 2) (W.f ∘ S.f) (fun ζ => -chi k * α ζ + (e.sign * lam k - d - b.value q)) h := fun h => by
    show pullAdd (hCap 2) (W.f ∘ S.f) (fun ζ => W.correction (.flow k 0 0) (S.f ζ) - (Seed.flow k 0 0).σ * α ζ + e.sign * lam (Seed.flow k 0 0).q - d - W.value) h = _
    rw [hg]
  refine ⟨?_, fun h => ?_⟩
  · rw [show (W.reflectedField (.flow k 0 0) d e S α : Fld (around hWin z) → Fld (hCap 2)) = _ from funext hR]
    exact N25_6.measurable_pullAdd_window hfd hfi hfm hgc
  · obtain ⟨m1, m2, m3⟩ := seen_facts z
    have e1 : (fun w : ℂ => w + z) ∘ (W.f ∘ S.f) = fun ζ => S.f ζ + ((q : ℝ) : ℂ) := funext fun ζ => by
      show S.f ζ + ((q : ℝ) : ℂ) - z + z = _; ring
    have hΨd : DifferentiableOn ℂ (fun ζ => S.f ζ + ((q : ℝ) : ℂ)) (points (hCap 2)) := hd1.add_const _
    have hΨi : InjOn (fun ζ => S.f ζ + ((q : ℝ) : ℂ)) (points (hCap 2)) := fun a ha c hc h => hi1 ha hc (add_right_cancel h)
    have hΨm : MapsTo (fun ζ => S.f ζ + ((q : ℝ) : ℂ)) (points (hCap 2)) (points hWin) := by rw [← e1]; exact m3.comp hfm
    rw [hR]
    have h2 : pullAdd (hCap 2) (W.f ∘ S.f) (fun ζ => -chi k * α ζ + (e.sign * lam k - d - b.value q)) (seen k z h) =
        pullAdd (hCap 2) (fun ζ => S.f ζ + ((q : ℝ) : ℂ)) (fun ζ => -chi k * α ζ + (e.sign * lam k - d - b.value q)) h := by
      unfold seen moveField
      rw [N4_6FieldCompose.pullAdd_comp m1 m2 m3 continuousOn_const hfd hfi hfm hgc, e1]
      exact congrArg (fun g => pullAdd (hCap 2) (fun ζ => S.f ζ + ((q : ℝ) : ℂ)) g h) (funext fun ζ => by ring)
    have h3 := N21_2Fin.pullAdd_shift hΨd hΨi hΨm hgc 0 (e.sign * lam k - d - b.value q) (g' := fun ζ => -chi k * α ζ) (fun ζ _ => by ring) h
    rw [N25_2Pin.shift_zero, zero_sub] at h3
    rw [h2, ← h3]; rfl

/-- **The field in the corner, given the ray.** -/
theorem fieldStep : FieldStep := by
  intro k hk b hb z hz
  have hz0 : 0 < z.im := hz
  obtain ⟨κ, hκ, hC⟩ := collar_law hk hb hz
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hC, N79_1FedWgt.ae_good hk hb hz, ae_fine_half (θ := 0) hk hb hz] with G g1 g hf v u t x₀ w e hLa
  obtain ⟨hx, hval, hl, ⟨f, hfu, hfp, hfs⟩, hidx⟩ := g.land hk hz hLa
  have hut := hLa.lt
  set γ := halfRay k 0 b z G with hγ
  have hw := hf.walks
  have hP := N43_2Fin.path_of_fine hf
  have hvu : 0 < ‖v.pos u - x₀‖ := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have h1 : 0 < (posAt (around hWin z) γ (f u) + z).im := hP.maps hfu
    rw [← hfp u ⟨le_rfl, hut⟩, h, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  -- a collar around the landing point
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 b.changes.finite_toSet.isClosed.isOpen_compl x₀ hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < min (δ / 4) (‖v.pos u - x₀‖ / 2) from lt_min (by linarith) (by linarith))
  set r := rad z n with hrd
  have hr0 : 0 < r := rad_pos hz n
  have hrn : r < min (δ / 4) (‖v.pos u - x₀‖ / 2) := (min_le_left _ _).trans_lt hn
  have hr1 := hrn.trans_le (min_le_left _ _)
  have hr2 := hrn.trans_le (min_le_right _ _)
  have hrz : r ≤ z.im := min_le_right _ _
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x₀ < x₀ + r by linarith)
  have hdis : Disjoint (ball (q : ℝ) (2 * r)) (b.changes : Set ℝ) := disjoint_left.2 fun y hy hyb => by
    refine hball ?_ hyb
    rw [mem_ball, Real.dist_eq, abs_lt] at hy ⊢
    constructor <;> linarith [hy.1, hy.2]
  have hqv : b.value q = w := by
    rw [← hval]
    exact N43_2Fin.value_const hb (x₀ := x₀) (r := δ) (disjoint_left.2 fun y hy hyb => hball hy hyb) (x := q)
      (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hlim : Tendsto (fun t => posAt (around hWin z) γ t) (late (Alive (around hWin z) γ)) (𝓝 ((x₀ : ℂ) - z)) := by
    have h4 : Tendsto (Xr k 0 b z G) (late (Lv k 0 b z G)) (𝓝 (x₀ : ℂ)) :=
      (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 (lands_iff.1 hl)
    refine (h4.sub_const z).congr fun t => ?_
    show posAt _ _ t + z - z = _
    ring
  obtain ⟨j, hj⟩ := N25_6Fin.exists_lands (W := colr b z (0 * chi k) q r) (p := .flow k 0 0) (x := x₀ - q)
    (ψ := fun u => u + z - q) hw
    (fun ζ hζ => (ContinuousAt.comp (f := fun ζ : ℂ => ζ + ((q : ℝ) : ℂ) - z) (Complex.continuousAt_arg (colr_slit hrz hζ))
      (by fun_prop)).continuousWithinAt)
    (fun ζ hζ => N25_6Fin.argOf_arg (Complex.slitPlane_ne_zero (colr_slit hrz hζ)))
    (fun a _ b _ hab => add_right_cancel (sub_left_injective hab))
    (by fun_prop) ⟨by show -r < x₀ - q; linarith, by show x₀ - q < r; linarith⟩
    (by
      have h5 : ∀ᶠ t in late (Alive (around hWin z) γ), posAt (around hWin z) γ t + z - q ∈ ball (0 : ℂ) r := by
        refine ((hlim.add_const z).sub_const (q : ℂ)).eventually (isOpen_ball.mem_nhds ?_)
        rw [mem_ball_zero_iff, sub_add_cancel, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      filter_upwards [h5, N25_6Fin.late_mem hfu] with t h6 h7
      refine ⟨⟨?_, h6⟩, ?_⟩
      · have : 0 < (posAt (around hWin z) γ t + z).im := hP.maps h7.1
        show 0 < (_ - (q : ℂ)).im
        rw [Complex.sub_im, Complex.ratCast_im, sub_zero]; exact this
      · show posAt (around hWin z) γ t + z - q + ((q : ℝ) : ℂ) - z = _
        push_cast; ring)
    (by
      have := (hlim.add_const z).sub_const (q : ℂ)
      rw [sub_add_cancel] at this
      push_cast; exact this)
    ⟨pt ((x₀ : ℂ) - z), frontier_around x₀, N25_6Fin.lands_of_tendsto (by
      rw [N25_6Fin.around_zero]
      refine (OnePoint.continuous_coe.tendsto _).comp ?_
      simpa using hlim)⟩
  obtain ⟨⟨d, hd⟩, ⟨S, α, hS⟩, hE⟩ := g1 q n hdis j (x₀ - q) hj e.opp
  -- the gap
  have hdg : d = dgap k e w := by
    have h4 := gap_of_arm hk.1 hw hrz hj hd
    rw [sub_add_cancel, hqv] at h4
    obtain ⟨J, hJ, h5⟩ := h4
    have ho : (Passage.ray hWin z γ k 0).offset = 0 := by
      show -0 * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = 0; push_cast; ring
    rw [h5, ho, hidx J hJ]
    unfold dgap
    cases e
    · show 0 + ((0 : ℤ) : ℝ) * period k + _ - w = (0 : ℝ) * period k + _ - w
      push_cast; ring
    · show 0 + ((1 : ℤ) : ℝ) * period k + _ - w = (1 : ℝ) * period k + _ - w
      push_cast; ring
  have hE' := hE d hd S α hS
  obtain ⟨hm, hread⟩ := read_corner hk (d := d) hS
  refine ⟨fun ζ => S.f ζ + ((q : ℝ) : ℂ), α, S.r, ?_, ?_, ?_⟩
  · have := corn_of_sector hS
    rwa [sub_add_cancel] at this
  · -- the law
    have hsh : Measurable fun g : Fld (hCap 2) => shift g (-(e.opp.sign * lam k - d - b.value q)) :=
      N25_1Fin.measurable_shift.comp (measurable_id.prodMk measurable_const)
    have hsh' : Measurable fun g : HField => shift g (-(e.opp.sign * lam k - d - b.value q)) :=
      N25_1Fin.measurable_shift.comp (measurable_id.prodMk measurable_const)
    have hrm : Measurable (restrictField (hCap 2) : HField → Fld (hCap 2)) := N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)
    have h1 := hE'.map hsh
    rw [Measure.map_map hm (measurable_seen k z), Measure.map_map hsh (hm.comp (measurable_seen k z)), Measure.map_map hsh hrm] at h1
    have e1 : coordField (hCap 2) (fun ζ => S.f ζ + ((q : ℝ) : ℂ)) α (chi k) = (fun g : Fld (hCap 2) => shift g (-(e.opp.sign * lam k - d - b.value q))) ∘
        ((colr b z (0 * chi k) q r).reflectedField (.flow k 0 0) d e.opp S α ∘ seen k z) := funext hread
    have e2 : (fun g : Fld (hCap 2) => shift g (-(e.opp.sign * lam k - d - b.value q))) ∘ (restrictField (hCap 2) : HField → Fld (hCap 2)) =
        restrictField (hCap 2) ∘ fun g : HField => shift g (-(e.opp.sign * lam k - d - b.value q)) :=
      funext fun g => (N5_3.restrict_field_shift_H (N24_1Fin.hCap_le_hWin _) g _).symm
    rw [← e1, e2, ← Measure.map_map hrm hsh', hqv, hdg, out_law hk.1 e w] at h1
    exact h1
  · -- the arc
    rintro _ ⟨_, ⟨y, ⟨hy, hyr⟩, rfl⟩, rfl⟩
    have hoff : r ≤ ‖posAt (around hWin z) γ (f u) + z - ((q : ℝ) : ℂ)‖ := by
      rw [← hfp u ⟨le_rfl, hut⟩]
      have h1 := norm_sub_le_norm_sub_add_norm_sub (v.pos u) ((q : ℝ) : ℂ) (x₀ : ℂ)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
      linarith
    obtain ⟨t', ht', hlt, he⟩ := arc_of_sector hS hfu hoff y hy hyr
    obtain ⟨r', hr', he'⟩ := hfs t' ht' hlt
    exact ⟨r', hr', by rw [hfp r' ⟨hr'.1.le, hr'.2⟩, he']; exact he.symm⟩

end IGBlueprint.Lib.N79_1FedFil
