import IGBlueprint.Lib.N62_8FinPrShd
import IGBlueprint.Lib.N28_4FinTrace
import IGBlueprint.Lib.N29_1RadialInterior

/-!
# Node 62.8: rays without returns

`ae_inj_ray`: for `avoid k ≤ 2 - k` an ordinary ray of any background is injective, so all visits are fresh.
`shadow_short`: then the ray follows itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} {k : ℝ}

theorem ae_inj_exit {p : Seed} (hp : p.good) (hq : p.q < 4) (hav : avoid p.q ≤ p.ρ) {U V : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ x ∂exitJoint p m V U, InjOn x.1.η (Iic (x.1.exitTime V)) := by
  refine N29_6Fin.transfer hp hU hV (N22_1Fin.uniqueExit p hp U m hU V hV) (P := fun e => InjOn e.η (Iic (e.exitTime V)))
    (fun e hl => ?_) ((N29_1.ae_injective_rayLaw_of_avoid hp hq hav).mono fun e h => h.injOn)
  rw [N26_1Fin.bare_exit hl]
  have h1 : EqOn (N26_1Fin.bare V e).η e.η (Iic (e.exitTime V)) := fun u hu => by
    change e.η (min (e.exitTime V) u) = e.η u; rw [min_eq_right hu]
  exact h1.injOn_iff

theorem inj_of_levels {U : Window} {z : ℂ} {γ : Ray} (h : Fine (around U z) γ)
    (hi : ∀ n, InjOn (γ n).η (Iic (Ray.endTime (around U z) γ n))) (p : Seed) (θ : ℝ) (j : ℤ) :
    InjOn (Passage.fromRay U z γ p θ j).pos (Passage.fromRay U z γ p θ j).I := by
  have key : ∀ s ∈ N25_6Fin.Alive (around U z) γ, ∀ t ∈ N25_6Fin.Alive (around U z) γ, s ≤ t →
      (Passage.fromRay U z γ p θ j).pos s = (Passage.fromRay U z γ p θ j).pos t → s = t := fun s hs t ht hst he => by
    rw [h.pos_eq hs, h.pos_eq ht] at he
    obtain ⟨n, hn⟩ := ht
    have hn' : s ≤ Ray.endTime (around U z) γ n := hst.trans hn
    have h1 := add_right_cancel he
    rw [(h.walks.read hn').2, (h.walks.read hn).2] at h1
    exact hi n hn' hn h1
  intro s hs t ht he
  rcases le_total s t with h1 | h1
  · exact key s hs t ht h1 he
  · exact (key t ht s hs h1 he.symm).symm

/-- **Injective rays.** -/
theorem ae_inj_ray (hk : flowing k) (hav : avoid k ≤ (sd k).ρ) {b : Background} (hb : b.fits (sd k)) {z : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b (sd k) P z θ h γ) :
    ∀ᵐ x ∂P, InjOn (Passage.ray b.U z (γ x) k θ).pos (Passage.ray b.U z (γ x) k θ).I := by
  have hF := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (good hk) hk.2 hb hs
  obtain ⟨hz, -, hs⟩ := hs
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hp := N30_2Around.properData_around (z := z) (θ * (sd k).σ) h1 hU h3 h2 hz
    have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hp
    have h4 : ∀ᵐ x ∂maximal (sd k) (around U z) (fun w => m (w + z) + θ * (sd k).σ), ∀ i,
        InjOn (x.1 i).η (Iic ((x.1 i).exitTime (exhauster (around U z) i))) := ae_all_iff.2 fun i => by
      have h5 := hE.max.2.2 i
      exact ae_of_ae_map h5.1 (h5.2 ▸ ae_inj_exit (good hk) hk.2 hav hp (hE.ex.1 i).1)
    filter_upwards [hF, ae_of_ae_map (f := fun x => (γ x, _)) hs'.1 (hs'.2 ▸ h4)] with x x1 x2
    exact inj_of_levels x1 x2 _ _ _
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have h1 : ∀ᵐ y ∂entrance (sd k), Function.Injective y.1.η := by
      have := N29_1.ae_injective_rayLaw_of_avoid (good hk) hk.2 hav
      rw [← N24_5.Closed.map_fst_entrance (good hk)] at this
      exact ae_of_ae_map measurable_fst.aemeasurable this
    have h2 := (ae_nice (good hk) hk.2).and h1
    rw [← he.2] at h2
    filter_upwards [hal, ae_of_ae_map he.1 h2] with x ⟨j, _, hj⟩ ⟨x1, x2⟩ s _ t _ hst
    rw [hj] at hst
    have h3 : ∀ u, (Passage.ray ⊤ z ((e x).addIndex j).sequence k θ).pos u = pos (e x) z u := fun u => x1.pos_eq u
    have h4 : pos (e x) z s = pos (e x) z t := by rw [← h3, ← h3]; exact hst
    exact x2 (add_right_cancel h4)

theorem fresh_of_inj {U : Window} {z : ℂ} {γ : Ray} (h : Fine (around U z) γ) {θ : ℝ}
    (hi : InjOn (Passage.ray U z γ k θ).pos (Passage.ray U z γ k θ).I) {s : ℝ} (hs : s ∈ (Passage.ray U z γ k θ).I) :
    (Passage.ray U z γ k θ).fresh s := by
  have hsub : Iic s ⊆ (Passage.ray U z γ k θ).I := low_alive (V := around U z) (γ := γ) hs
  have hr : s - 1 ∈ (Passage.ray U z γ k θ).I := hsub (by show s - 1 ≤ s; linarith)
  refine fresh_of h.isPath (show s - 1 < s by linarith) hr hs (hi.mono fun y hy => hsub hy.2) fun he => ?_
  rcases h.earlier_subset hr he with h1 | ⟨y, hy, h1⟩
  · exact Fine.ray_ne h hs k θ h1
  · have hy' : y ≤ s := (show y ≤ s - 1 from hy).trans (by linarith)
    have := hi (hsub hy') hs h1
    have h2 : y ≤ s - 1 := hy
    linarith

theorem twin_refl {a : Passage} (h : IsPath a) {s : ℝ} (hs : s ∈ a.I) (hk : chi k ≠ 0) : Twin a a s s := by
  obtain ⟨d, hd, h1, -⟩ := h.arc s hs
  have hT : Track a a k (s - d) (s + d) id := ⟨continuousOn_id, strictMonoOn_id, fun _ _ => rfl, fun _ _ => Eventually.of_forall
    fun _ _ _ _ => rfl⟩
  exact Twin.ofInterior hk hT rfl ⟨by linarith, by linarith⟩ h h h1 h1

/-- **Rays without returns.** -/
theorem shadow_short (hk : flowing k) (hav : avoid k ≤ (sd k).ρ) (hP : IsProbabilityMeasure P) {b : Background}
    (hb : b.fits (sd k)) {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hh : HasLawOn P h b.law)
    (hs : RaySample b (sd k) P z θ h γ) {O : Window} (hO : O ≤ b.U) (E : Set Ω) (J₀ : Measure W) [IsProbabilityMeasure J₀]
    (X : W → Ω) (hX : Measurable X) (hJ₀ : J₀.map X = P) :
    ∃ (W' S : Type) (_ : MeasurableSpace W') (_ : MeasurableSpace S) (J : Measure W') (Z : W' → W) (Y : W' → S)
      (Λ : Measure S) (c : Background) (w : ℕ → ℂ) (g : S → Fld c.U) (δ : S → ℕ → Ray),
      Shadow J₀ X k b z θ h γ O E J Z Y Λ c w g δ := by
  have hd := (ae_inj_ray hk hav hb hs).and (ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (good hk) hk.2 hb hs)
  rw [← hJ₀] at hd
  refine ⟨W, Ω, inferInstance, inferInstance, J₀, id, X, P, b, fun _ => z, h, fun x _ => γ x, ⟨inferInstance, measurable_id, hX,
    Measure.map_id, hJ₀ ▸ Measure.AbsolutelyContinuous.rfl, fun q hq => hq.mono fun x hx => ⟨x, rfl, hx⟩, hP, hb, hh, fun _ => hs, hO,
    ae_of_all _ fun _ _ => rfl, ?_⟩⟩
  filter_upwards [ae_of_ae_map hX.aemeasurable hd] with e ⟨h1, h2⟩ _ s hsI _
  exact ⟨0, s, twin_refl h2.isPath hsI (chi_pos' hk).ne', fresh_of_inj h2 h1 hsI⟩

end IGBlueprint.Lib.N62_8Fin
