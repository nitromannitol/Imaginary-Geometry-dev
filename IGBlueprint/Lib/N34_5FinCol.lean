import IGBlueprint.Lib.N34_5FinColB
import IGBlueprint.Lib.N34_5FinDiaS

/-!
# Node 34.5, step `ColStep`

`colStep`: near the end of a line of the flow, the walls of the disk of the later mark are walls of the disk of the earlier mark. A
common arc of walls of opposite families contradicts the rules. A common arc of two walls of one family shows that the rest of the later
wall is on the earlier ray, thus the lines of the flow from this wall exist.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib

/-- The inverse of a continuous increasing function on an interval. -/
theorem inv_Icc {τ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn τ (Icc a b)) (hm : StrictMonoOn τ (Icc a b)) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc (τ a) (τ b)) ∧ StrictMonoOn ρ (Icc (τ a) (τ b)) ∧
      ∀ y ∈ Icc (τ a) (τ b), ρ y ∈ Icc a b ∧ τ (ρ y) = y := by
  have h1 : ∀ y ∈ Icc (τ a) (τ b), Function.invFunOn τ (Icc a b) y ∈ Icc a b ∧ τ (Function.invFunOn τ (Icc a b) y) = y := fun y hy => by
    have := intermediate_value_Icc hab hc hy
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  refine ⟨Function.invFunOn τ (Icc a b), continuousOn_iff_isClosed.2 fun C hC => ⟨τ '' (C ∩ Icc a b), ?_, ?_⟩, fun y hy y' hy' h => ?_, h1⟩
  · exact ((isCompact_Icc.inter_left hC).image_of_continuousOn (hc.mono inter_subset_right)).isClosed
  · ext y
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨⟨_, ⟨h2, (h1 y h3).1⟩, (h1 y h3).2⟩, h3⟩
    · rintro ⟨⟨x, ⟨h2, h3⟩, rfl⟩, h4⟩
      refine ⟨?_, h4⟩
      rw [mem_preimage, hm.injOn (h1 _ h4).1 h3 (h1 _ h4).2]
      exact h2
  · rw [← hm.lt_iff_lt (h1 y hy).1 (h1 y' hy').1, (h1 y hy).2, (h1 y' hy').2]
    exact h

variable {τ ψ : ℝ → ℝ} {a b : ℝ} {y z : ℝ → ℂ}

/-- A common arc of two paths, as a change of the parameter. -/
theorem common (hab : a < b) (hc : ContinuousOn τ (Icc a b)) (hm : StrictMonoOn τ (Icc a b)) (hp : ContinuousOn ψ (Icc a b))
    (h : ∀ x ∈ Icc a b, y (τ x) = z (ψ x)) : τ a < τ b ∧ ∃ φ, ContinuousOn φ (Icc (τ a) (τ b)) ∧
      (StrictMonoOn ψ (Icc a b) → StrictMonoOn φ (Icc (τ a) (τ b))) ∧ (StrictAntiOn ψ (Icc a b) → StrictAntiOn φ (Icc (τ a) (τ b))) ∧
      ∀ t ∈ Icc (τ a) (τ b), y t = z (φ t) := by
  obtain ⟨ρ, h1, h2, h3⟩ := inv_Icc hab.le hc hm
  have hmap : MapsTo ρ (Icc (τ a) (τ b)) (Icc a b) := fun t ht => (h3 t ht).1
  exact ⟨hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab, ψ ∘ ρ, hp.comp h1 hmap, fun h4 => h4.comp h2 hmap, fun h4 => h4.comp_strictMonoOn h2 hmap,
    fun t ht => by rw [Function.comp_apply, ← h _ (h3 t ht).1, (h3 t ht).2]⟩

theorem common' (hab : a < b) (hc : ContinuousOn τ (Icc a b)) (hm : StrictAntiOn τ (Icc a b)) (hp : ContinuousOn ψ (Icc a b))
    (h : ∀ x ∈ Icc a b, y (τ x) = z (ψ x)) : τ b < τ a ∧ ∃ φ, ContinuousOn φ (Icc (τ b) (τ a)) ∧
      (StrictAntiOn ψ (Icc a b) → StrictMonoOn φ (Icc (τ b) (τ a))) ∧ (StrictMonoOn ψ (Icc a b) → StrictAntiOn φ (Icc (τ b) (τ a))) ∧
      ∀ t ∈ Icc (τ b) (τ a), y t = z (φ t) := by
  have hn : MapsTo (fun x : ℝ => -x) (Icc (-b) (-a)) (Icc a b) := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs : StrictAntiOn (fun x : ℝ => -x) (Icc (-b) (-a)) := fun x _ x' _ h => neg_lt_neg h
  obtain ⟨h1, φ, h2, h3, h4, h5⟩ := common (τ := fun x => τ (-x)) (ψ := fun x => ψ (-x)) (y := y) (z := z) (neg_lt_neg hab)
    (hc.comp continuousOn_neg hn) (hm.comp hs hn) (hp.comp continuousOn_neg hn) fun x hx => h _ (hn hx)
  simp only [neg_neg] at h1 h2 h3 h4 h5
  exact ⟨h1, φ, h2, fun h => h3 (h.comp hs hn), fun h => h4 (h.comp_strictAntiOn hs hn), h5⟩

section Two

variable {w : ℝ → ℝ} {s t : ℝ} {f : ℝ → ℂ → ℂ} {G G' : ℂ → Sph}

/-- **The boundary values of the later disk** near the end of a line of the flow. -/
theorem same_vals {θ : ℝ → ℝ} (hst : s ≤ t) (hw : Continuous w) (hf : s < t → ∀ z ∈ D, f t z = f s (Rv w s t z))
    (hG : ContinuousOn G (closure D)) (hv : ∀ z ∈ D, G z = pt (f s z)) (hG' : ContinuousOn G' (closure D))
    (hv' : ∀ z ∈ D, G' z = pt (f t z)) (h : Flow w s t θ) :
    ∃ δ > 0, ∃ Y : ℝ → ℝ, ContinuousOn Y (Ioo (θ t - δ) (θ t + δ)) ∧ StrictMonoOn Y (Ioo (θ t - δ) (θ t + δ)) ∧ Y (θ t) = θ s ∧
      ∀ x ∈ Ioo (θ t - δ) (θ t + δ), Y x ∈ Ioo (w s - 2 * π) (w s) ∧ x ∈ Ioo (w t - 2 * π) (w t) ∧ G' (cis x) = G (cis (Y x)) := by
  rcases hst.eq_or_lt with rfl | hlt
  · have h1 := h.2.1 s ⟨le_rfl, le_rfl⟩
    have h2 : EqOn G' G (closure D) := EqOn.of_subset_closure (fun z hz => by rw [hv z hz, hv' z hz]) hG' hG subset_closure subset_rfl
    obtain ⟨δ, hδ, h3⟩ := Metric.isOpen_iff.1 isOpen_Ioo _ h1
    rw [Real.ball_eq_Ioo] at h3
    exact ⟨δ, hδ, fun x => x, continuousOn_id, strictMonoOn_id, rfl, fun x hx => ⟨h3 hx, h3 hx, h2 (mem_clos (norm_cis x))⟩⟩
  · obtain ⟨δ, hδ, Y, h1, h2, h3, h4⟩ := h.ends hlt hw
    refine ⟨δ, hδ, Y, h1, h2, h3, fun x hx => ⟨(h4 x hx).1, (h4 x hx).2.1, ?_⟩⟩
    have hne : (𝓝[D] (cis x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clos (norm_cis x))
    have h5 : Tendsto G' (𝓝[D] (cis x)) (𝓝 (G' (cis x))) := (hG' _ (mem_clos (norm_cis x))).mono subset_closure
    refine tendsto_nhds_unique h5 (((hG _ (mem_clos (norm_cis (Y x)))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(h4 x hx).2.2,
      eventually_mem_nhdsWithin.mono fun z hz => subset_closure (rv_mem hw hz)⟩)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Function.comp_apply, hv _ (rv_mem hw hz), hv' z hz, hf hlt z hz]

/-- **The lines of the flow from a wall** of the later disk which lies off the earlier disk. -/
theorem flows_of_walls (hst : s ≤ t) (hw : Continuous w) (hf : s < t → ∀ z ∈ D, f t z = f s (Rv w s t z))
    (hd : DifferentiableOn ℂ (f s) D) (hi : InjOn (f s) D)
    (hG : ContinuousOn G (closure D)) (hv : ∀ z ∈ D, G z = pt (f s z)) (hG' : ContinuousOn G' (closure D))
    (hv' : ∀ z ∈ D, G' z = pt (f t z)) (h : ∀ x ∈ Ioo a b, ∃ p, G' (cis x) = pt p ∧ p ∉ f s '' D) {x : ℝ} (hx : x ∈ Ioo a b)
    (hb : x ∈ Ioo (w t - 2 * π) (w t)) : ∃ θ, Flow w s t θ ∧ θ t = x := by
  rcases hst.eq_or_lt with rfl | hlt
  · refine ⟨fun _ => x, ⟨continuousOn_const, fun r hr => ?_, fun r hr => ?_⟩, rfl⟩
    · rw [show r = s from le_antisymm hr.2 hr.1]; exact hb
    · rw [show r = s from le_antisymm hr.2 hr.1, Icc_self]
      rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]
      exact tendsto_bot
  · refine flow_of_lim hlt hw (fun x hx => ?_) hx hb
    obtain ⟨p, h1, h2⟩ := h x hx
    obtain ⟨q, h3, h4, -⟩ := wall_lim diamStep hd hi hG hv (rv_mem hw) (rv_cont hw) (hf hlt) (norm_cis x) (p := p) (by
      have h5 : Tendsto G' (𝓝[D] (cis x)) (𝓝 (G' (cis x))) := (hG' _ (mem_clos (norm_cis x))).mono subset_closure
      rw [h1] at h5
      refine tendsto_pt_iff.1 (h5.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz using hv' z hz) h2
    exact ⟨q, h3, h4⟩

end Two

/-- **The walls and the boundary flow.** -/
theorem colStep : ColStep := by
  intro ι w f s v G x y hw hR hd hf hW
  have hinj : ∀ {p q : ℂ}, pt p = pt q → p = q := fun h => OnePoint.coe_injective h
  have hf' : ∀ i j, s i < s j → ∀ z ∈ D, f (s j) z = f (s i) (Rv w (s i) (s j) z) := fun i j h => hf _ _ h
  constructor
  · intro i j θ hij hθ hlt
    obtain ⟨δ, hδ, Y, c1, c2, c3, c4⟩ := same_vals hij hw (hf' i j) (hW i).cont (hW i).val (hW j).cont (hW j).val hθ
    obtain ⟨τ, t1, t2, t3⟩ := (hW j).right
    have m0 : θ (s j) ∈ Ioo (θ (s j) - δ) (θ (s j) + δ) := ⟨by linarith, by linarith⟩
    have k0 := (c4 _ m0).2.1
    have first : θ (s i) ≤ v i := by
      by_contra hcon
      push Not at hcon
      obtain ⟨σ, u1, u2, u3⟩ := (hW i).left
      obtain ⟨b, b1, b2⟩ := exists_between (lt_min (show θ (s j) < θ (s j) + δ by linarith) hlt)
      have sub : Icc (θ (s j)) b ⊆ Ioo (θ (s j) - δ) (θ (s j) + δ) := fun q hq =>
        ⟨by linarith [hq.1], hq.2.trans_lt (b2.trans_le (min_le_left _ _))⟩
      have subτ : Icc (θ (s j)) b ⊆ Ioo (w (s j) - 2 * π) (v j) := fun q hq =>
        ⟨k0.1.trans_le hq.1, hq.2.trans_lt (b2.trans_le (min_le_right _ _))⟩
      have mY : MapsTo Y (Icc (θ (s j)) b) (Ioo (v i) (w (s i))) := fun q hq =>
        ⟨hcon.trans_le (by rw [← c3]; exact c2.monotoneOn m0 (sub hq) hq.1), (c4 q (sub hq)).1.2⟩
      obtain ⟨d1, φ, d2, -, d4, d5⟩ := common (τ := τ) (ψ := σ ∘ Y) (y := y j) (z := x i) b1 (t1.mono subτ) (t2.mono subτ)
        (u1.comp (c1.mono sub) mY) fun q hq => hinj (by rw [← t3 q (subτ hq), (c4 q (sub hq)).2.2, u3 _ (mY hq)]; rfl)
      exact hR.cross' i j _ _ φ d1 d2 (d4 (u2.comp_strictMonoOn (c2.mono sub) mY)) d5
    refine ⟨first, fun q hq => ?_⟩
    obtain ⟨σ, u1, u2, u3⟩ := (hW i).right
    obtain ⟨b, b1, b2⟩ := exists_between (show θ (s j) - δ < θ (s j) by linarith)
    obtain ⟨a, a1, a2⟩ := exists_between b1
    have sub : Icc a b ⊆ Ioo (θ (s j) - δ) (θ (s j) + δ) := fun q hq => ⟨a1.trans_le hq.1, by linarith [hq.2]⟩
    have subτ : Icc a b ⊆ Ioo (w (s j) - 2 * π) (v j) := fun q hq => ⟨(c4 q (sub hq)).2.1.1, by linarith [hq.2]⟩
    have mY : MapsTo Y (Icc a b) (Ioo (w (s i) - 2 * π) (v i)) := fun q hq =>
      ⟨(c4 q (sub hq)).1.1, (c2 (sub hq) m0 (hq.2.trans_lt b2)).trans_le (by rw [c3]; exact first)⟩
    obtain ⟨d1, φ, d2, d3, -, d5⟩ := common (τ := τ) (ψ := σ ∘ Y) (y := y j) (z := y i) a2 (t1.mono subτ) (t2.mono subτ)
      (u1.comp (c1.mono sub) mY) fun q hq => hinj (by rw [← t3 q (subτ hq), (c4 q (sub hq)).2.2, u3 _ (mY hq)]; rfl)
    have hr := hR.right i j _ _ φ d1 d2 (d3 (u2.comp (c2.mono sub) mY)) d5
    have ha := subτ ⟨le_rfl, a2.le⟩
    refine flows_of_walls hij hw (hf' i j) (hd _).1 (hd _).2 (hW i).cont (hW i).val (hW j).cont (hW j).val (a := a) (b := v j)
      (fun q hq => ⟨_, t3 q ⟨ha.1.trans hq.1, hq.2⟩, ?_⟩) ⟨by linarith [hq.1], hq.2⟩ ⟨k0.1.trans_le hq.1, hq.2.trans (hW j).gap.2⟩
    obtain ⟨r, h1⟩ := hr (τ q) (t2.monotoneOn ha ⟨ha.1.trans hq.1, hq.2⟩ hq.1.le)
    rw [← h1]
    exact ((hW i).miss r).2
  · intro i j θ hij hθ hlt
    obtain ⟨δ, hδ, Y, c1, c2, c3, c4⟩ := same_vals hij hw (hf' i j) (hW i).cont (hW i).val (hW j).cont (hW j).val hθ
    obtain ⟨τ, t1, t2, t3⟩ := (hW j).left
    have m0 : θ (s j) ∈ Ioo (θ (s j) - δ) (θ (s j) + δ) := ⟨by linarith, by linarith⟩
    have k0 := (c4 _ m0).2.1
    have first : v i ≤ θ (s i) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨σ, u1, u2, u3⟩ := (hW i).right
      obtain ⟨a, b2, b1⟩ := exists_between (max_lt (show θ (s j) - δ < θ (s j) by linarith) hlt)
      have sub : Icc a (θ (s j)) ⊆ Ioo (θ (s j) - δ) (θ (s j) + δ) := fun q hq =>
        ⟨((le_max_left _ _).trans_lt b2).trans_le hq.1, by linarith [hq.2]⟩
      have subτ : Icc a (θ (s j)) ⊆ Ioo (v j) (w (s j)) := fun q hq =>
        ⟨((le_max_right _ _).trans_lt b2).trans_le hq.1, hq.2.trans_lt k0.2⟩
      have mY : MapsTo Y (Icc a (θ (s j))) (Ioo (w (s i) - 2 * π) (v i)) := fun q hq =>
        ⟨(c4 q (sub hq)).1.1, lt_of_le_of_lt (by rw [← c3]; exact c2.monotoneOn (sub hq) m0 hq.2) hcon⟩
      obtain ⟨d1, φ, d2, -, d4, d5⟩ := common' (τ := τ) (ψ := σ ∘ Y) (y := x j) (z := y i) b1 (t1.mono subτ) (t2.mono subτ)
        (u1.comp (c1.mono sub) mY) fun q hq => hinj (by rw [← t3 q (subτ hq), (c4 q (sub hq)).2.2, u3 _ (mY hq)]; rfl)
      exact hR.cross i j _ _ φ d1 d2 (d4 (u2.comp (c2.mono sub) mY)) d5
    refine ⟨first, fun q hq => ?_⟩
    obtain ⟨σ, u1, u2, u3⟩ := (hW i).left
    obtain ⟨a, a1, a2⟩ := exists_between (show θ (s j) < θ (s j) + δ by linarith)
    obtain ⟨b, b1, b2⟩ := exists_between a2
    have sub : Icc a b ⊆ Ioo (θ (s j) - δ) (θ (s j) + δ) := fun q hq => ⟨by linarith [hq.1], hq.2.trans_lt b2⟩
    have subτ : Icc a b ⊆ Ioo (v j) (w (s j)) := fun q hq => ⟨by linarith [hq.1], (c4 q (sub hq)).2.1.2⟩
    have mY : MapsTo Y (Icc a b) (Ioo (v i) (w (s i))) := fun q hq =>
      ⟨lt_of_le_of_lt (by rw [c3]; exact first) (c2 m0 (sub hq) (a1.trans_le hq.1)), (c4 q (sub hq)).1.2⟩
    obtain ⟨d1, φ, d2, d3, -, d5⟩ := common' (τ := τ) (ψ := σ ∘ Y) (y := x j) (z := x i) b1 (t1.mono subτ) (t2.mono subτ)
      (u1.comp (c1.mono sub) mY) fun q hq => hinj (by rw [← t3 q (subτ hq), (c4 q (sub hq)).2.2, u3 _ (mY hq)]; rfl)
    have hr := hR.left i j _ _ φ d1 d2 (d3 (u2.comp_strictMonoOn (c2.mono sub) mY)) d5
    have hb := subτ ⟨b1.le, le_rfl⟩
    refine flows_of_walls hij hw (hf' i j) (hd _).1 (hd _).2 (hW i).cont (hW i).val (hW j).cont (hW j).val (a := v j) (b := b)
      (fun q hq => ⟨_, t3 q ⟨hq.1, hq.2.trans hb.2⟩, ?_⟩) ⟨hq.1, by linarith [hq.2]⟩ ⟨(hW j).gap.1.trans hq.1, hq.2.trans_lt k0.2⟩
    obtain ⟨r, h1⟩ := hr (τ q) (t2.antitoneOn ⟨hq.1, hq.2.trans hb.2⟩ hb hq.2.le)
    rw [← h1]
    exact ((hW i).miss r).1

end IGBlueprint.Lib.N34_5Fin
