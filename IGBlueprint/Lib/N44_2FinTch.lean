import IGBlueprint.Lib.N44_2FinBpt

/-!
# Node 44.2, step `EdgeStep`: a chart which touches the first arc

`Touch.main`: the chart `F` of a part of the complement of the arc touches the arc at `u` and the real line at `v`. The
transition map to the slit chart gives the argument of `F'` at `u` from the one at `v`. `Touch.reach`: it gives the connected set of
`N44_2FinSid`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped Real

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_3Fin.Rst
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg)

variable {c : Curve} {z : ℂ} {x : ℝ} {Φ F : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot : ℝ} {u v e : ℝ} {b : ℂ}

theorem near_id (P : PlnC c z x Φ τ op sd ot) : NearId Φ := by
  refine ⟨P.conf.1, P.conf.2.injOn, P.cont, ?_⟩
  obtain ⟨M, hM⟩ := P.bdd
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun w hw => ?_⟩
  have hnb : (𝓝[H] w).NeBot := nhds_H_neBot hw
  have h1 : Tendsto (fun y => ‖Φ y - y‖) (𝓝[H] w) (𝓝 ‖Φ w - w‖) :=
    (((P.cont w hw).mono_left (nhdsWithin_mono w fun y (hy : 0 < y.im) => le_of_lt hy)).sub
      (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using (hM y hy).trans (le_max_left _ _)

/-- Off the banks the argument of the slit chart vanishes. -/
theorem tau_out (P : PlnC c z x Φ τ op sd ot) {t : ℝ} (ht : t < 0 ∨ ot < t) : Tendsto τ (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hN := near_id P
  have hm : MapsTo Φ H H := fun y hy => (P.conf.2.mapsTo hy).1
  obtain ⟨Λ, hΛ⟩ := hN.exists_secArg
  have h0 : Tendsto τ (cocompact ℂ ⊓ 𝓟 IGBlueprint.H) (𝓝 0) := by rw [← Metric.cobounded_eq_cocompact]; exact P.zero
  have hd := diag_eq hΛ P.lift h0
  have key : ∀ A B : ℝ, t ∈ Ioo A B → (∀ y ∈ Ioo A B, (Φ y).im = 0) → Tendsto τ (𝓝[H] (t : ℂ)) (𝓝 0) := fun A B h1 h2 =>
    ((outer hN hm hΛ h2).2 t h1).congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using hd y hy)
  rcases ht with ht | ht
  · exact key (t - 1) 0 ⟨by linarith, ht⟩ fun y hy => (P.realL y hy.2.le).1
  · exact key ot (t + 1) ⟨ht, by linarith⟩ fun y hy => (P.realR y hy.1.le).1

/-- The chart `F` touches the arc at `u`, in the point `b`, and the real line at `v`, in the point `e`. -/
structure Touch (c : Curve) (x : ℝ) (F : ℂ → ℂ) (u v : ℝ) (b : ℂ) (e : ℝ) : Prop where
  into : Into c F
  uv : u ≠ v
  nearu : ∀ᶠ y : ℝ in 𝓝 u, ∃ p ∈ c.finiteTrace, 0 < p.im ∧ Tendsto F (𝓝[H] (y : ℂ)) (𝓝 p)
  limu : Tendsto F (𝓝[H] (u : ℂ)) (𝓝 b)
  memb : b ∈ c.finiteTrace
  pos : 0 < b.im
  nearv : ∀ᶠ y : ℝ in 𝓝 v, ∃ r : ℝ, r ≠ x ∧ Tendsto F (𝓝[H] (y : ℂ)) (𝓝 (r : ℂ))
  limv : Tendsto F (𝓝[H] (v : ℂ)) (𝓝 (e : ℂ))
  ne : e ≠ x

/-- A limit in the half-plane which is real at all points of an interval gives the edge. -/
theorem slope_of {ζ : ℂ → ℂ} (hd : DifferentiableOn ℂ ζ H) (hm : MapsTo ζ H H) (hi : InjOn ζ H) {t : ℝ}
    (h : ∀ᶠ y : ℝ in 𝓝 t, ∃ r : ℝ, Tendsto ζ (𝓝[H] (y : ℂ)) (𝓝 (r : ℂ))) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (𝓝[H ×ˢ H] ((t : ℂ), (t : ℂ))) (𝓝 (c : ℂ)) := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 h
  obtain ⟨y, hy⟩ := N29_8Fin.exists_edge hd hm hi (a := t - δ) (b := t + δ) fun y hy => by
    obtain ⟨r, hr⟩ := h1 y (by rw [Real.ball_eq_Ioo]; exact hy)
    have h2 := (Complex.continuous_im.tendsto _).comp hr
    rw [Complex.ofReal_im] at h2
    exact h2
  exact hy.slope t ⟨by linarith, by linarith⟩

/-- **The two limits of the transition map.** -/
theorem Touch.exists_at (P : PlnC c z x Φ τ op sd ot) (hA : ArcC c z x) (h : Touch c x F u v b e) :
    ∃ u' ∈ Ioo 0 ot, ∃ v' : ℝ, Φ u' = b ∧ Φ v' = e ∧ At (back Φ F) u v u' v' := by
  obtain ⟨u', hu', h1, h2⟩ := back_bank P h.into h.limu h.memb h.pos
  obtain ⟨v', h3, h4⟩ := back_out P h.into hA h.limv h.ne
  refine ⟨u', hu', v', h1, h3, back_diff P h.into, fun w hw => back_mem P h.into hw, back_inj P h.into, h.uv, ?_, h2, h4, ?_, ?_⟩
  · rcases out_of_real P hA h3 h.ne with h5 | h5
    · have := hu'.1; intro e; linarith
    · have := hu'.2; intro e; linarith
  · refine slope_of (back_diff P h.into) (fun w hw => back_mem P h.into hw) (back_inj P h.into) (h.nearu.mono ?_)
    rintro y ⟨p, hp, hp0, hy⟩
    obtain ⟨y', -, -, h6⟩ := back_bank P h.into hy hp hp0
    exact ⟨y', h6⟩
  · refine slope_of (back_diff P h.into) (fun w hw => back_mem P h.into hw) (back_inj P h.into) (h.nearv.mono ?_)
    rintro y ⟨r, hr, hy⟩
    obtain ⟨y', -, h6⟩ := back_out P h.into hA hy hr
    exact ⟨y', h6⟩

/-- **The argument of the chart at the arc.** -/
theorem Touch.turn (P : PlnC c z x Φ τ op sd ot) (hA : ArcC c z x) (h : Touch c x F u v b e) (huv : u < v) {u' v' : ℝ} (hv : Φ v' = e)
    (hAt : At (back Φ F) u v u' v') {Θ : ℂ → ℝ} (hΘ : Lift H F Θ) {l : ℝ} (hl : Tendsto Θ (𝓝[H] (v : ℂ)) (𝓝 l)) :
    Tendsto (fun w => Θ w - τ (back Φ F w)) (𝓝[H] (u : ℂ)) (𝓝 (l + 2 * (sg (u' - v') - π))) := by
  have hF := h.into
  have hm : MapsTo (back Φ F) H H := fun w hw => back_mem P hF hw
  have hLift : Lift H (back Φ F) fun w => Θ w - τ (back Φ F w) := by
    refine ⟨hΘ.1.sub (P.lift.1.comp (back_diff P hF).continuousOn hm), fun w hw => ?_⟩
    have h1 := hΘ.2 w hw
    have h2 := P.lift.2 _ (hm hw)
    have h3 : F =ᶠ[𝓝 w] Φ ∘ back Φ F := by
      filter_upwards [N1_1.isOpen_H.mem_nhds hw] with y hy using (back_fwd P hF hy).symm
    have h4 : HasDerivAt (Φ ∘ back Φ F) (deriv Φ (back Φ F w) * deriv (back Φ F) w) w :=
      ((P.conf.1.differentiableAt (N1_1.isOpen_H.mem_nhds (hm hw))).hasDerivAt).comp w
        (((back_diff P hF).differentiableAt (N1_1.isOpen_H.mem_nhds hw)).hasDerivAt)
    have h5 : deriv F w = deriv Φ (back Φ F w) * deriv (back Φ F) w := by rw [h3.deriv_eq, h4.deriv]
    have h6 := argOf_div h1 h2
    rwa [h5, mul_div_cancel_left₀ _ h2.1] at h6
  have hτ : Tendsto (fun w => τ (back Φ F w)) (𝓝[H] (v : ℂ)) (𝓝 0) := by
    refine (tau_out P (out_of_real P hA hv h.ne)).comp (tendsto_nhdsWithin_iff.2 ⟨hAt.limv, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw using hm hw
  have h1 := two_lifts hAt.symm hLift (l := l) (by simpa using hl.sub hτ)
  have h2 : sg (u - v) = π := by unfold sg; rw [ite_eq_left (by linarith)]
  rwa [h2] at h1

/-- **The connected set in the slit chart.** -/
theorem Touch.reach (P : PlnC c z x Φ τ op sd ot) (h : Touch c x F u v b e) {u' v' : ℝ} (hu : Φ u' = b) (hv : Φ v' = e)
    (hAt : At (back Φ F) u v u' v') {J : Set ℂ} (h1 : ∀ w ∈ H, F w ∉ J) (h2 : b ∉ J) (h3 : (e : ℂ) ∉ J) :
    ∃ N, Reach Φ x e u' v' J N ∧ ∀ y ∈ N, Φ y = b ∨ Φ y = e ∨ ∃ w ∈ H, Φ y = F w := by
  set γ : ℝ → ℂ := fun s => u + s * (v - u) + (s * (1 - s) : ℝ) * I with hγ
  have hγc : Continuous γ := by fun_prop
  have hγm : MapsTo γ (Icc 0 1) (T1 u v) := fun s hs => by
    rcases hs.1.eq_or_lt with h4 | h4
    · left; rw [← h4]; simp [hγ]
    rcases hs.2.eq_or_lt with h5 | h5
    · right; left; rw [h5]; simp [hγ]
    · right; right
      show 0 < (γ s).im
      have h6 : (γ s).im = s * (1 - s) := by simp [hγ]
      rw [h6]; exact mul_pos h4 (by linarith)
  set g := upd (back Φ F) u v u' v' with hg
  have hgc : ContinuousOn (g ∘ γ) (Icc 0 1) := hAt.cont_upd.comp hγc.continuousOn hγm
  have hval : ∀ y ∈ (g ∘ γ) '' Icc 0 1, Φ y = b ∨ Φ y = e ∨ ∃ w ∈ H, Φ y = F w := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hγm hs with h4 | h4 | h4
    · left; show Φ (g (γ s)) = b; rw [h4, hg, upd_u, hu]
    · right; left; show Φ (g (γ s)) = e; rw [h4, hg, upd_v hAt.ne, hv]
    · right; right; exact ⟨_, h4, by show Φ (g (γ s)) = _; rw [hg, upd_H h4, back_fwd P h.into h4]⟩
  refine ⟨(g ∘ γ) '' Icc 0 1, ⟨isCompact_Icc.image_of_continuousOn hgc, isPreconnected_Icc.image _ hgc, ?_, ?_, ?_, hv, h.ne, ?_⟩, hval⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hAt.upd_im (hγm hs)
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    show g (γ 0) = _
    rw [show γ 0 = u by simp [hγ], hg, upd_u]
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    show g (γ 1) = _
    rw [show γ 1 = v by simp [hγ], hg, upd_v hAt.ne]
  · intro y hy
    rcases hval y hy with h4 | h4 | ⟨w, hw, h4⟩ <;> rw [h4]
    · exact h2
    · exact h3
    · exact h1 w hw

end IGBlueprint.Lib.N44_2Fin
