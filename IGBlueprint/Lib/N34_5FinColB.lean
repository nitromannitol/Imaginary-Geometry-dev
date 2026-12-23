import IGBlueprint.Lib.N34_5FinColA
import IGBlueprint.Lib.N34_5FinFra

/-!
# Node 34.5, `ColStep`: the transition map at a wall which survives

`wall_lim`: the transition map has a limit at a boundary point whose value lies on the boundary of the larger domain (`DiamStep`).
`flow_of_lim`: if the inverse transition map has limits on the circle along an arc, then the lines of the flow from this arc exist.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib

theorem mem_clos {ζ : ℂ} (h : ‖ζ‖ = 1) : ζ ∈ closure D := by
  rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, h]

theorem tendsto_pt_iff {α : Type*} {l : Filter α} {g : α → ℂ} {p : ℂ} : Tendsto (fun z => pt (g z)) l (𝓝 (pt p)) ↔ Tendsto g l (𝓝 p) :=
  (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.symm

/-- **The limit at a wall which survives.** -/
theorem wall_lim (DM : DiamStep) {f g A : ℂ → ℂ} {G : ℂ → Sph} {ζ p : ℂ} (hf : DifferentiableOn ℂ f D) (hi : InjOn f D)
    (hG : ContinuousOn G (closure D)) (hv : ∀ z ∈ D, G z = pt (f z)) (hA : MapsTo A D D) (hAc : ContinuousOn A D)
    (hg : ∀ z ∈ D, g z = f (A z)) (hζ : ‖ζ‖ = 1) (hp : Tendsto g (𝓝[D] ζ) (𝓝 p)) (hpf : p ∉ f '' D) :
    ∃ q, ‖q‖ = 1 ∧ Tendsto A (𝓝[D] ζ) (𝓝 q) ∧ G q = pt p := by
  have hne : (𝓝[D] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clos hζ)
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hD : IsOpen D := isOpen_ball
  have hp0 : 0 < ‖p - f 0‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hpf ⟨0, h0, h.symm⟩)
  have hC : Cauchy (map A (𝓝[D] ζ)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨ρ, hρ, h1⟩ := DM ‖deriv (fun z => f z - f 0) 0‖ ‖p - f 0‖ (ε / 2) hp0 (by positivity)
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hp (ball_mem_nhds p hρ))
    refine ⟨A '' (ball ζ r ∩ D), image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ζ hr)) self_mem_nhdsWithin), ?_⟩
    have h3 := h1 (fun z => f z - f 0) (fun z => translate (-f 0) (G z)) (A '' (ball ζ r ∩ D)) (p - f 0)
      (hf.sub_const _) (fun a ha b hb h => hi ha hb (sub_left_injective h)) (sub_self _) le_rfl le_rfl
      ((continuous_translate' _).comp_continuousOn hG) (fun z hz => by
        show translate (-f 0) (G z) = _
        rw [hv z hz]; show pt (f z + -f 0) = _; rw [← sub_eq_add_neg])
      (image_subset_iff.2 fun z hz => subset_closure (hA hz.2))
      ((((convex_ball ζ r).inter (convex_ball 0 1)).isPreconnected).image A (hAc.mono inter_subset_right)) (by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨g z - f 0, ?_, ?_⟩
        · show translate (-f 0) (G (A z)) = _
          rw [hv _ (hA hz.2), hg z hz.2]; show pt (f (A z) + -f 0) = _; rw [← sub_eq_add_neg]
        · have := h2 hz
          rw [mem_preimage, mem_ball, dist_eq_norm] at this
          rwa [sub_sub_sub_cancel_right])
    intro x hx y hy
    rw [dist_eq_norm]
    exact (h3 x hx y hy).trans_lt (by linarith)
  obtain ⟨q, hq⟩ := cauchy_map_iff_exists_tendsto.1 hC
  have hqc : q ∈ closure D := mem_closure_of_tendsto hq (eventually_mem_nhdsWithin.mono hA)
  have hGq : G q = pt p := by
    refine tendsto_nhds_unique (((hG q hqc).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hq, eventually_mem_nhdsWithin.mono fun z hz =>
      subset_closure (hA hz)⟩)) ((tendsto_pt_iff.2 hp).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Function.comp_apply, hv _ (hA hz), hg z hz]
  refine ⟨q, ?_, hq, hGq⟩
  rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hqc
  refine hqc.antisymm (not_lt.1 fun hlt => hpf ⟨q, mem_ball_zero_iff.2 hlt, ?_⟩)
  rw [hv q (mem_ball_zero_iff.2 hlt)] at hGq
  exact OnePoint.coe_injective hGq

variable {w : ℝ → ℝ} {s t : ℝ}

theorem rv_mem (hw : Continuous w) : MapsTo (Rv w s t) D D := fun z hz => by
  obtain ⟨y, hyT, hy⟩ := backward_exists (W := fun u => w (s + (u : ℝ))) (T := (t - s).toNNReal) (shift_cont hw _) hz
  have h5 : Rv w s t z = y 0 := radialInv_eq_of_solOn (shift_cont hw _) hz hy hyT
  rw [h5]
  exact (hy 0 ⟨le_rfl, NNReal.coe_nonneg _⟩).1

theorem rv_cont (hw : Continuous w) : ContinuousOn (Rv w s t) D :=
  (radialInv_differentiableOn (W := fun u => w (s + (u : ℝ))) (T := (t - s).toNNReal) (shift_cont hw _)).continuousOn

theorem rv_circle {ζ q : ℂ} (hζ : ‖ζ‖ = 1) (h : Tendsto (Rv w s t) (𝓝[D] ζ) (𝓝 q)) : Rv w s t ζ = q := by
  have hne : (𝓝[D] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clos hζ)
  have h1 : ζ ∉ D := fun h => by have := mem_ball_zero_iff.1 h; linarith
  unfold Rv radialInv
  rw [ite_eq_right h1]
  refine Tendsto.limUnder_eq (h.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  show radialInv _ _ z = _
  unfold radialInv
  rw [ite_eq_left hz]

/-- **Lines of the flow from an arc** along which the inverse transition map has limits on the circle. -/
theorem flow_of_lim (hst : s < t) (hw : Continuous w) {a b : ℝ}
    (h : ∀ x ∈ Ioo a b, ∃ q, ‖q‖ = 1 ∧ Tendsto (Rv w s t) (𝓝[D] (cis x)) (𝓝 q)) {x : ℝ} (hx : x ∈ Ioo a b)
    (hb : x ∈ Ioo (w t - 2 * π) (w t)) : ∃ θ, Flow w s t θ ∧ θ t = x := by
  have hI : {x | Side.right.sign * (x - (fun _ : ℝ => a) t) ∈ Ioo 0 (b - a)} = Ioo a b := by
    ext x
    simp only [Side.sign, one_mul, mem_ofPred_eq, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hc : ContinuousOn (Rv w s t) (D ∪ cis '' Ioo a b) := by
    have h1 : ∀ v ∈ D ∪ cis '' Ioo a b, v ∈ closure D ∧ ∃ q, Tendsto (Rv w s t) (𝓝[D] v) (𝓝 q) ∧ Rv w s t v = q := by
      rintro v (hv | ⟨x, hx, rfl⟩)
      · exact ⟨subset_closure hv, _, rv_cont hw v hv, rfl⟩
      · obtain ⟨q, -, h2⟩ := h x hx
        exact ⟨mem_clos (norm_cis x), q, h2, rv_circle (norm_cis x) h2⟩
    refine (continuousOn_extendFrom (fun v hv => (h1 v hv).1) fun v hv => (h1 v hv).2.imp fun q hq => hq.1).congr fun v hv => ?_
    obtain ⟨h2, q, h3, h4⟩ := h1 v hv
    rw [extendFrom_eq h2 h3, h4]
  have hm : MapsTo (Rv w s t) (cis '' Ioo a b) circle := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, h1, h2⟩ := h x hx
    rw [rv_circle (norm_cis x) h2]
    exact mem_sphere_zero_iff_norm.2 h1
  obtain ⟨κ, hκ, N, hN, hs⟩ := arc_separated w (fun _ => a) s t hst hw.continuousOn .right (b - a) (by linarith [hx.1, hx.2])
    (by rw [hI]; exact hc) (by rw [hI]; exact hm) x (by rw [← hI] at hx; exact hx) hb
  obtain ⟨θ, a1, a2, a3⟩ := arc_survives_of_sep w s t hst hw.continuousOn x hb hκ hN hs
  exact ⟨θ, ⟨fun r hr => (a3 r hr).continuousWithinAt, a2, a3⟩, a1⟩

/-- **The end points of the lines near a line** are a continuous increasing function of the starting points. -/
theorem Flow.ends {θ : ℝ → ℝ} (hst : s < t) (hw : Continuous w) (h : Flow w s t θ) :
    ∃ δ > 0, ∃ Y : ℝ → ℝ, ContinuousOn Y (Ioo (θ t - δ) (θ t + δ)) ∧ StrictMonoOn Y (Ioo (θ t - δ) (θ t + δ)) ∧ Y (θ t) = θ s ∧
      ∀ x ∈ Ioo (θ t - δ) (θ t + δ), Y x ∈ Ioo (w s - 2 * π) (w s) ∧ x ∈ Ioo (w t - 2 * π) (w t) ∧
        Tendsto (Rv w s t) (𝓝[D] (cis x)) (𝓝 (cis (Y x))) := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (h.near hst hw).2
  have h2 : ∀ x, ∃ θ', x ∈ Ioo (θ t - δ) (θ t + δ) → Flow w s t θ' ∧ θ' t = x := fun x => by
    by_cases hx : x ∈ Ioo (θ t - δ) (θ t + δ)
    · obtain ⟨θ', h3⟩ := @h1 x (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
      exact ⟨θ', fun _ => h3⟩
    · exact ⟨θ, fun h => absurd h hx⟩
  choose Θ hΘ using h2
  have hc : θ t ∈ Ioo (θ t - δ) (θ t + δ) := ⟨by linarith, by linarith⟩
  have htr : ∀ x ∈ Ioo (θ t - δ) (θ t + δ), Tendsto (fun z => (logRatio D (Rv w s t) (s - t) z).im) (𝓝[D] (cis x)) (𝓝 (Θ x s - x)) := by
    intro x hx
    obtain ⟨h3, h4⟩ := hΘ x hx
    have := (arc_tracking w s t hst hw.continuousOn x (Θ x) h4 h3.2.1 h3.2.2).sub_const x
    exact this.congr fun z => add_sub_cancel_left _ _
  refine ⟨δ, hδ, fun x => Θ x s, ?_, fun x hx y hy hxy => ?_, ?_, fun x hx => ?_⟩
  · have h3 := continuousOn_extendFrom (A := D) (B := cis '' Ioo (θ t - δ) (θ t + δ))
      (f := fun z => (logRatio D (Rv w s t) (s - t) z).im) (by rintro _ ⟨x, -, rfl⟩; exact mem_clos (norm_cis x))
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, htr x hx⟩)
    have hcis : Continuous cis := by unfold cis; fun_prop
    refine (continuousOn_id.add (h3.comp hcis.continuousOn (mapsTo_image _ _))).congr fun x hx => ?_
    show Θ x s = x + extendFrom D _ (cis x)
    rw [extendFrom_eq (mem_clos (norm_cis x)) (htr x hx)]
    ring
  · obtain ⟨h3, h4⟩ := hΘ x hx
    obtain ⟨h5, h6⟩ := hΘ y hy
    exact flow_order hst.le h3 h5 (by rw [h4, h6]; exact hxy)
  · obtain ⟨h3, h4⟩ := hΘ _ hc
    show Θ (θ t) s = θ s
    have h5 := arc_tracking w s t hst hw.continuousOn (θ t) (Θ (θ t)) h4 h3.2.1 h3.2.2
    have h6 := arc_tracking w s t hst hw.continuousOn (θ t) θ rfl h.2.1 h.2.2
    have hne : (𝓝[D] (cis (θ t))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clos (norm_cis _))
    exact tendsto_nhds_unique h5 h6
  · obtain ⟨h3, h4⟩ := hΘ x hx
    have h5 := h3.2.1 t ⟨hst.le, le_rfl⟩
    have h6 := (h3.near hst hw).1
    rw [h4] at h5 h6
    exact ⟨h3.2.1 s ⟨le_rfl, hst.le⟩, h5, h6⟩

end IGBlueprint.Lib.N34_5Fin
