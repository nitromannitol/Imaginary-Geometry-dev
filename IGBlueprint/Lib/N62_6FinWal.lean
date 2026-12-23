import IGBlueprint.Lib.N62_6FinInn
import IGBlueprint.Lib.N62_8Fin

/-!
# Node 62.6: the agreement goes on at a contact with the wall

`wall_step`: the image of `X` runs along `L` up to a contact of `X` with a wall which is a piece of an older ray. Node 62.8 compares `X` with the ray
on which `L` rides there, so the agreement goes on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fol Co neg LocArc arc arc_neg arc_of_fol fol_of_arc IsPath low_alive)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)

variable {ψ : SphereMap} {X L : Curve} {t u : ℝ}

/-- The common past, as functions into the plane. -/
theorem co_past (hL : L.Simple) (ht : 0 < t) (hu : u ≤ 1) (hc : ContinuousOn (ψ ∘ X.run) (Icc 0 t)) (hi : InjOn (ψ ∘ X.run) (Icc 0 t))
    (h : Lk (ψ ∘ X.run) L.run 0 0 t u) : Co (neg fun s => value (ψ (X.run s))) (neg fun s => value (L.run s)) (-t) (-u) := by
  obtain ⟨σ, h1, h2, -, h4, h5⟩ := h.sigma hc hi (run_c L).continuousOn (InjOn.mono (s₂ := Icc 0 1) (Icc_subset_Icc le_rfl hu) hL)
  have hm : MapsTo (fun r : ℝ => -r) (Icc (-t) 0) (Icc 0 t) := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨0, by linarith, fun r => -σ (-r), by simp only [neg_neg, h4], ?_, ?_, fun r hr => ?_⟩
  · exact (h1.comp continuousOn_neg hm).neg
  · exact fun x hx y hy hxy => neg_lt_neg (h2 (hm hy) (hm hx) (neg_lt_neg hxy))
  · show value (L.run (- -σ (-r))) = value (ψ (X.run (-r)))
    rw [neg_neg, (h5 _ (hm hr)).2]; rfl

theorem fin_open : IsOpen {p : Sph | p ≠ pole} := isOpen_ne

theorem pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

/-- The common future, back on the sphere. -/
theorem lk_future (ht : t < 1) (hu : u < 1) (hLu : L.run u = ψ (X.run t)) (hp : L.run u ≠ pole) {t₂ : ℝ} (ht₂ : t < t₂)
    (hc : ContinuousOn (ψ ∘ X.run) (Icc t t₂)) (h : Co (fun s => value (ψ (X.run s))) (fun s => value (L.run s)) t u) :
    ∃ t' ∈ Ioo t 1, ∃ u' ∈ Ioo u 1, Lk (ψ ∘ X.run) L.run t u t' u' := by
  obtain ⟨t₁, ht₁, σ, rfl, hσ⟩ := h
  set T := min t₁ t₂ with hT
  have hT1 : t < T := lt_min ht₁ ht₂
  have h1 : ∀ᶠ s in 𝓝[Icc t T] t, ψ (X.run s) ≠ pole :=
    (hc.mono (Icc_subset_Icc le_rfl (min_le_right _ _)) t ⟨le_rfl, hT1.le⟩).eventually (fin_open.mem_nhds (by show ψ (X.run t) ≠ pole; rw [← hLu]; exact hp))
  have h2 : ∀ᶠ s in 𝓝 (σ t), L.run s ≠ pole := (run_c L).continuousAt.preimage_mem_nhds (fin_open.mem_nhds hp)
  have h3 : Tendsto σ (𝓝[Icc t T] t) (𝓝 (σ t)) := hσ.cont.mono (Icc_subset_Icc le_rfl (min_le_left _ _)) t ⟨le_rfl, hT1.le⟩
  have h4 : ∀ᶠ s in 𝓝[Icc t T] t, ψ (X.run s) ≠ pole ∧ L.run (σ s) ≠ pole ∧ σ s < 1 :=
    h1.and ((h3.eventually h2).and (h3.eventually (eventually_lt_nhds hu)))
  obtain ⟨ε, hε, hw⟩ := Metric.mem_nhdsWithin_iff.1 h4
  set t' := min (t + ε / 2) (min T ((t + 1) / 2)) with ht'
  have b1 : t' ≤ t + ε / 2 := min_le_left _ _
  have b2 : t' ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have b3 : t' < 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have b4 : t < t' := lt_min (by linarith) (lt_min hT1 (by linarith))
  have hs : Icc t t' ⊆ Icc t t₁ := Icc_subset_Icc le_rfl (b2.trans (min_le_left _ _))
  have hg : ∀ s ∈ Icc t t', ψ (X.run s) ≠ pole ∧ L.run (σ s) ≠ pole ∧ σ s < 1 := fun s hs' =>
    hw ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs'.1, hs'.2], hs'.1, hs'.2.trans b2⟩
  have hmono := hσ.mono.mono hs
  refine ⟨t', ⟨b4, b3⟩, σ t', ⟨hmono ⟨le_rfl, b4.le⟩ ⟨b4.le, le_rfl⟩ b4, (hg t' ⟨b4.le, le_rfl⟩).2.2⟩,
    lk_of_time b4.le (hσ.cont.mono hs) hmono.monotoneOn fun s hs' => ?_⟩
  obtain ⟨h5, h6, -⟩ := hg s hs'
  rw [← pt_value h6, Function.comp_apply, ← pt_value h5]
  exact congrArg pt (hσ.pos s (hs hs'))

/-- A stretch of a curve off the pole is an arc in the plane. -/
theorem map_part_arc {f : SphereMap} {s r : ℝ} (hsr : s ≤ r) (hf : ContinuousOn f (X.run '' Icc s r)) (h : ∀ x ∈ Icc s r, f (X.run x) ≠ pole) :
    (X.part s r).map f = arc (fun x => value (f (X.run x))) s r := by
  have hl : ∀ x ∈ Icc (0:ℝ) 1, s + (r - s) * x ∈ Icc s r := fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hc : ContinuousOn (fun x => X.run (s + (r - s) * x)) (Icc 0 1) := ((run_c X).comp (by fun_prop)).continuousOn
  show (Curve.ofFun fun x => X.run (s + (r - s) * x)).map f = _
  have hfc : ContinuousOn (fun x => f (X.run (s + (r - s) * x))) (Icc 0 1) := hf.comp hc fun x hx => ⟨_, hl x hx, rfl⟩
  rw [N62_7Fin.map_ofFun hc hfc]
  exact N1_2.ofFun_congr fun x hx => (pt_value (h _ (hl x hx))).symm

variable {k θ : ℝ} {b : Steps} {z : ℂ} {h : HField} {τ : ℝ}

/-- **The agreement goes on at a contact with the wall.** -/
theorem wall_step (hf : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h)) (hXs : X.Simple) (hXc : X.trace ⊆ closure half) (hL : L.Simple)
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) (hr : Ride (fun s => value (L.run s)) (Xr k θ b z h) (Lv k θ b z h) u τ) {d : Receiver}
    (h8 : ∀ u ∈ (Passage.ray hWin z (halfRay k θ b z h) k θ).I, (Passage.ray hWin z (halfRay k θ b z h) k θ).localArc u →
      d.F (X.run t) = pt ((Passage.ray hWin z (halfRay k θ b z h) k θ).pos u) → d.continues X (Passage.ray hWin z (halfRay k θ b z h) k θ) t u)
    (hdc : ContinuousOn d.F d.rim) (hdi : InjOn d.F d.rim) (hF : ∀ p ∈ d.rim, d.F p = ψ p) (hrim : d.rim ∈ 𝓝[closure half] (X.run t))
    (hc : ContinuousOn (ψ ∘ X.run) (Icc 0 t)) (hi : InjOn (ψ ∘ X.run) (Icc 0 t)) (hp : L.run u ≠ pole)
    (hlk : Lk (ψ ∘ X.run) L.run 0 0 t u) : ∃ t' ∈ Ioo t 1, ∃ u' ∈ Ioo u 1, Lk (ψ ∘ X.run) L.run t u t' u' := by
  set β := Xr k θ b z h with hβ
  set a := Passage.ray hWin z (halfRay k θ b z h) k θ with ha
  have hpath : IsPath a := hf.isPath
  have hτ : τ ∈ Lv k θ b z h := hr.mem
  have hpos : ∀ s ∈ Lv k θ b z h, a.pos s = β s := fun s hs => N43_1Fin.ray_pos_eq hf hs
  have hLu : L.run u = ψ (X.run t) := hlk.top.symm
  have hXmem : ∀ s ∈ Icc (0:ℝ) 1, X.run s ∈ closure half := fun s hs => hXc ⟨s, hs, rfl⟩
  -- a time window in the receiver
  obtain ⟨ε, hε, hw⟩ : ∃ ε > 0, ∀ s ∈ Icc (t - ε) (t + ε), s ∈ Ioo (0:ℝ) 1 ∧ X.run s ∈ d.rim ∧ d.F (X.run s) ≠ pole := by
    have h1 : Tendsto X.run (𝓝[Icc 0 1] t) (𝓝[closure half] (X.run t)) :=
      tendsto_nhdsWithin_iff.2 ⟨(run_c X).continuousAt.continuousWithinAt, eventually_mem_nhdsWithin.mono hXmem⟩
    have h2 : 𝓝[Icc 0 1] t = 𝓝 t := nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht.1 ht.2)
    rw [h2] at h1
    have h3 : ∀ᶠ s in 𝓝 t, X.run s ∈ d.rim := h1.eventually hrim
    have h0 : X.run t ∈ d.rim := h3.self_of_nhds
    have h4 : ContinuousAt (fun s => d.F (X.run s)) t := by
      have h5 : ContinuousWithinAt d.F d.rim (X.run t) := hdc _ h0
      exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(run_c X).continuousAt, h3⟩)
    have h6 : ∀ᶠ s in 𝓝 t, d.F (X.run s) ≠ pole := h4.preimage_mem_nhds (fin_open.mem_nhds (by show d.F (X.run t) ≠ pole; rw [hF _ h0, ← hLu]; exact hp))
    obtain ⟨ε, hε, h7⟩ := Metric.mem_nhds_iff.1 (inter_mem (Ioo_mem_nhds ht.1 ht.2) (inter_mem h3 h6))
    rw [Real.ball_eq_Ioo] at h7
    exact ⟨ε / 2, by linarith, fun s hs => h7 ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  set x : ℝ → ℂ := fun s => value (ψ (X.run s)) with hx
  have hxF : ∀ s ∈ Icc (t - ε) (t + ε), value (d.F (X.run s)) = x s := fun s hs => by rw [hF _ (hw s hs).2.1]
  have hFc : ContinuousOn (fun s => d.F (X.run s)) (Icc (t - ε) (t + ε)) := hdc.comp (run_c X).continuousOn fun s hs => (hw s hs).2.1
  have hxc : ContinuousOn x (Icc (t - ε) (t + ε)) := by
    have h1 : ContinuousOn (fun s => value (d.F (X.run s))) (Icc (t - ε) (t + ε)) := fun s hs =>
      ContinuousAt.comp_continuousWithinAt (f := fun s => d.F (X.run s)) (N4_5.continuousAt_value (hw s hs).2.2) (hFc s hs)
    exact h1.congr fun s hs => (hxF s hs).symm
  have hxi : InjOn x (Icc (t - ε) (t + ε)) := fun s hs r hr e => by
    rw [← hxF s hs, ← hxF r hr] at e
    have e1 : d.F (X.run s) = d.F (X.run r) := by rw [← pt_value (hw s hs).2.2, ← pt_value (hw r hr).2.2, e]
    exact hXs ⟨(hw s hs).1.1.le, (hw s hs).1.2.le⟩ ⟨(hw r hr).1.1.le, (hw r hr).1.2.le⟩ (hdi (hw s hs).2.1 (hw r hr).2.1 e1)
  -- the past
  obtain ⟨s₁, hs₁, σ, hσ0, hσ⟩ := (co_past hL ht.1 hu.2.le hc hi hlk).trans hr.germ.co_neg
  set s' := min s₁ (-t + ε) with hs'
  have c1 : -t < s' := lt_min hs₁ (by linarith)
  have hσ' := hσ.mono' le_rfl (min_le_left s₁ (-t + ε))
  have hsub1 : Icc (-s') t ⊆ Icc (t - ε) (t + ε) := Icc_subset_Icc (by linarith [min_le_right s₁ (-t + ε)]) (by linarith)
  have c2 : σ (-t) < σ s' := hσ'.mono ⟨le_rfl, c1.le⟩ ⟨c1.le, le_rfl⟩ c1
  set v := -σ s' with hv
  have c3 : v < τ := by rw [hσ0] at c2; linarith
  have hIv : Icc v τ ⊆ Lv k θ b z h := fun s hs => low_alive hτ hs.2
  have hβc : ContinuousOn β (Lv k θ b z h) := (N43_2Fin.path_of_fine hf).cont
  have ha1 : arc x (-s') t = arc β v τ := by
    have h1 := arc_of_fol c1 (α := neg x) (β := neg β) (hxc.comp continuousOn_neg fun s hs => hsub1 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      ((hβc.mono hIv).comp continuousOn_neg fun s hs => ⟨by linarith [hs.2], by rw [hσ0] at hs; linarith [hs.1]⟩) hσ'
    have h2 := arc_neg (α := neg x) (β := neg β) c1.le c2.le (hxc.comp continuousOn_neg fun s hs => hsub1 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      ((hβc.mono hIv).comp continuousOn_neg fun s hs => ⟨by linarith [hs.2], by rw [hσ0] at hs; linarith [hs.1]⟩) h1
    have nn : ∀ f : ℝ → ℂ, neg (neg f) = f := fun f => funext fun r => by show f (- -r) = f r; rw [neg_neg]
    rwa [nn, nn, hσ0, neg_neg, neg_neg] at h2
  have m0 : -s' ∈ Icc (t - ε) (t + ε) := hsub1 ⟨le_rfl, by linarith⟩
  have ap : ∀ {p q : ℝ}, p ≤ q → q ∈ Lv k θ b z h → a.piece p q = arc β p q := fun {p q} hpq hq =>
    N43_1Fin.arc_congr hpq fun s hs => hpos s (low_alive hq hs.2)
  have hxA : ∀ {p q : ℝ}, p ≤ q → Icc p q ⊆ Icc (t - ε) (t + ε) → (X.part p q).map d.F = arc x p q := fun {p q} hpq hs => by
    rw [map_part_arc hpq (hdc.mono (by rintro _ ⟨r, hr, rfl⟩; exact (hw r (hs hr)).2.1)) fun r hr => (hw r (hs hr)).2.2]
    exact N43_1Fin.arc_congr hpq fun r hr => hxF r (hs hr)
  have hxt : x t = β τ := by
    show value (ψ (X.run t)) = β τ
    rw [← hLu]; exact hr.germ.pos.symm
  obtain ⟨r, hr1, y, hy, hτy, k1, k2⟩ := h8 τ hτ (hpath.arc τ hτ) (by
    rw [hpos τ hτ, ← hxt, ← hxF t ⟨by linarith, by linarith⟩, pt_value (hw t ⟨by linarith, by linarith⟩).2.2])
    (-s') ⟨(hw _ m0).1.1.le, by linarith⟩ v (low_alive hτ c3.le) c3
    (by rw [N15_1.trace_part X (hw _ m0).1.1.le (by linarith) ht.2.le]; rintro _ ⟨r, hr, rfl⟩; exact (hw r (hsub1 hr)).2.1)
    (by rw [hxA (by linarith) hsub1, ha1, ap c3.le hτ])
  -- the future
  have k3 : (X.part t r).trace = X.run '' Icc t r := N15_1.trace_part X ht.1.le hr1.1.le hr1.2.le
  have hsubI : Icc τ y ⊆ Lv k θ b z h := fun s hs => low_alive hy hs.2
  have k4 : ∀ s ∈ Icc t r, d.F (X.run s) ≠ pole := fun s hs => by
    have h1 : d.F (X.run s) ∈ ((X.part t r).map d.F).trace := by rw [trace_map' (hdc.mono k1), k3]; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [k2, ap hτy.le hy, N43_1Fin.trace_arc hτy.le (hβc.mono hsubI)] at h1
    obtain ⟨w, -, e⟩ := h1
    rw [← e]; exact OnePoint.coe_ne_infty _
  have k5 : ∀ s ∈ Icc t r, X.run s ∈ d.rim := fun s hs => k1 (k3 ▸ ⟨s, hs, rfl⟩)
  have k6 : (X.part t r).map d.F = arc x t r := by
    rw [map_part_arc hr1.1.le (hdc.mono (k3 ▸ k1)) k4]
    exact N43_1Fin.arc_congr hr1.1.le fun s hs => by show value (d.F (X.run s)) = x s; rw [hF _ (k5 s hs)]
  have k7 : ContinuousOn x (Icc t r) := by
    have h1 : ContinuousOn (fun s => value (d.F (X.run s))) (Icc t r) := fun s hs =>
      ContinuousAt.comp_continuousWithinAt (f := fun s => d.F (X.run s)) (N4_5.continuousAt_value (k4 s hs))
        ((hdc.comp (run_c X).continuousOn k5) s hs)
    exact h1.congr fun s hs => by show value (ψ (X.run s)) = value (d.F (X.run s)); rw [hF _ (k5 s hs)]
  obtain ⟨u', hu', ς, k8, -, k9⟩ := fol_of_arc ⟨ε, hε, hxc, hxi⟩ (N43_2Fin.locArc_of_fine hf τ hτ) hxt hr1.1 hτy k7 (hβc.mono hsubI)
    (k6.symm.trans (k2.trans (ap hτy.le hy)))
  refine lk_future ht.2 hu.2 hLu hp (show t < t + ε by linarith) ?_ ((show Co x β t τ from ⟨u', hu'.1, ς, k8, k9⟩).trans hr.germ.co.symm)
  exact (hFc.mono (Icc_subset_Icc (by linarith) le_rfl)).congr fun s hs => (hF _ (hw s ⟨by linarith [hs.1], hs.2⟩).2.1).symm

end IGBlueprint.Lib.N62_6Fin
