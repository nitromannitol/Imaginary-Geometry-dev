import IGBlueprint.Lib.N29_8FinSide
import IGBlueprint.Lib.N29_7FinPhase

/-!
# Node 29.8: the mean on the new banks

`side_arg`: at the points between the edges the argument of the lens, the argument of the hydrodynamic
chart and the canonical argument of the ray add up to zero, with no full turn. `mean_right`, `mean_left`:
the lens mean, read with the derivative argument, has the values `λ` and `-λ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_4Fin

variable {e : PlaneRay} {l : Lens} {X : HalfPath} {κ : ℝ≥0 → ℝ} {s : ℝ≥0} {W : ℝ≥0 → ℝ}
  {ζ : ℂ → ℂ} {z : ℝ → ℝ}

theorem ds_comp {f g : ℂ → ℂ} {y : ℂ} (y' : ℂ) (hf : DifferentiableAt ℂ f (g y)) (hg : DifferentiableAt ℂ g y) :
    dslope (f ∘ g) y y' = dslope g y y' * dslope f (g y) (g y') := by
  by_cases hne : y' = y
  · subst hne
    rw [dslope_same, dslope_same, dslope_same, deriv_comp _ hf hg]; ring
  · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field]
    have h0 : y' - y ≠ 0 := sub_ne_zero.2 hne
    by_cases h1 : g y' = g y
    · simp [h1]
    · have h2 : g y' - g y ≠ 0 := sub_ne_zero.2 h1
      rw [dslope_of_ne _ h1, slope_def_field]
      simp only [Function.comp_apply]
      field_simp

/-- A later tip is in the interior of the cover. -/
theorem om_pos (h : Fine e) {t : ℝ} {c : ℝ≥0} (hx : cexp (Psi e t (om e t c)) ∈ e.exterior t) :
    om e t c ∈ H := by
  have hv := vis_om h.gen h.ne t c
  refine lt_of_le_of_ne hv.1 fun h0 => ?_
  have hre := ofReal_re_of h0.symm
  rw [← hre] at hv hx
  obtain ⟨c', hc', he⟩ := bank_last h hv
  rw [← he] at hx
  exact N21_3.unboundedComp_subset _ hx ⟨_, mem_insert_of_mem _ ⟨c', hc'.1, rfl⟩, rfl⟩

theorem side_arg (h : Cross e l X κ) (hW : X.driven W) (hs : 0 < s) (hS : Side2 e l X κ W s ζ z)
    (hsH : X.η s ∈ H) {Λ : ℂ × ℂ → ℝ} (hΛ : SecArg (Fi X s) Λ) {x : ℝ}
    (hx : x ∈ Ioo (X.edge .left s) (X.edge .right s)) :
    Tendsto (fun y => l.argument (Fi X s y) + Λ (y, y) - Lam e (κ s) (ζ y, ζ y)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hWm := driver_mid h.val h.inj hW hsH
  have hL := Lam_spec h.fine.gen (κ s)
  have hFm : ∀ y ∈ H, Fi X s y ∈ H := fun y hy => ((Fi_conf h.val s).2.mapsTo hy).1
  have hFd := (Fi_conf h.val s).1
  have hFi := (Fi_conf h.val s).2.injOn
  have hpairH : PairLift H l.liftMap l.turn :=
    ⟨h.pair.1.mono fun p hp => ⟨H_sub_dom hp.1, H_sub_dom hp.2.1, hp.2.2⟩,
      fun p hp q hq hne => h.pair.2 p (H_sub_dom hp) q (H_sub_dom hq) hne⟩
  obtain ⟨Θ, hΘc, hΘa, hΘt⟩ := turn_diag h.diff (h.injL.mono fun _ hq => H_sub_dom hq) hpairH
  -- the combined argument
  set M : ℂ × ℂ → ℝ := fun p => Θ (Fi X s p.1, Fi X s p.2) + Λ p - Lam e (κ s) (ζ p.1, ζ p.2) with hM
  have hMc : ContinuousOn M (H ×ˢ H) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ (hΛ.cont.mono fun p hp => Or.inl hp)) ?_
    · exact hΘc.comp ((hFd.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hFd.continuousOn.comp continuousOn_snd fun p hp => hp.2)) fun p hp => ⟨hFm _ hp.1, hFm _ hp.2⟩
    · exact hL.cont.comp ((hS.diff.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hS.diff.continuousOn.comp continuousOn_snd fun p hp => hp.2)) fun p hp =>
          Or.inl ⟨hS.maps hp.1, hS.maps hp.2⟩
  have hMa : ∀ p ∈ H ×ˢ H, ArgOf (M p) (dslope ζ p.1 p.2) := by
    rintro ⟨y, y'⟩ ⟨hy, hy'⟩
    have hdat : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f H → ∀ y ∈ H, DifferentiableAt ℂ f y :=
      fun hf y hy => hf.differentiableAt (H_open.mem_nhds hy)
    have h1 : dslope (gl l X s) y y' = dslope (Fi X s) y y' * dslope l.liftMap (Fi X s y) (Fi X s y') := ds_comp y' (hdat h.diff _ (hFm y hy)) (hdat hFd y hy)
    have h2 : dslope (gl l X s) y y' = dslope ζ y y' * dslope (Psi e (κ s)) (ζ y) (ζ y') := by
      rw [← ds_comp y' (hdat (Psi_diff h.fine.gen (κ s)) _ (hS.maps hy)) (hdat hS.diff y hy)]
      by_cases hne : y' = y
      · subst hne
        rw [dslope_same, dslope_same]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [H_open.mem_nhds hy] with v hv using (hS.eq v hv).symm
      · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field]
        simp only [Function.comp_apply, hS.eq y hy, hS.eq y' hy']
    have ha1 := hΘa (Fi X s y, Fi X s y') ⟨hFm y hy, hFm y' hy'⟩
    have ha2 := hΛ.arg (y, y') (Or.inl ⟨hy, hy'⟩)
    have ha3 := hL.arg (ζ y, ζ y') (Or.inl ⟨hS.maps hy, hS.maps hy'⟩)
    have h4 := argOf_div (N27_3Fin.argOf_mul ha1 ha2) ha3
    have h5 : dslope l.liftMap (Fi X s y) (Fi X s y') * dslope (Fi X s) y y' /
        dslope (Psi e (κ s)) (ζ y) (ζ y') = dslope ζ y y' := by
      rw [div_eq_iff ha3.1, ← h2, h1]; ring
    rw [h5] at h4
    exact h4
  -- a later point of the path
  obtain ⟨s', hs'H, hss' : s < s'⟩ := h.val.2.2.2.2.exists_mem_open isOpen_Ioi (nonempty_Ioi (a := s))
  have hs'0 : 0 < s' := hs.trans hss'
  have hpole : Tendsto (fun t => ‖X.η t‖) atTop atTop := N29_3.tendsto_norm_of_pole h.val.2.2.2.1
  have hs'K : X.η s' ∈ H \ Kf X s :=
    ⟨hs'H, N29_3.notMem_fillH h.val.1 h.inj h.val.2.2.1 hpole hss' hs'H⟩
  obtain ⟨w, hw, hwe⟩ := (Fi_conf h.val s).2.surjOn hs'K
  have hκ : κ s < κ s' := h.mono hs hs'0 hss'
  set c : ℝ≥0 := (κ s' - κ s).toNNReal with hc
  have hc0 : 0 < c := Real.toNNReal_pos.2 (by linarith)
  have hce : κ s + (c : ℝ) = κ s' := by rw [hc, Real.coe_toNNReal _ (by linarith)]; ring
  have hPom := Psi_om h.fine.gen h.fine.ne (κ s) c
  rw [hce] at hPom
  have hPw : Psi e (κ s) (ζ w) = e.tipLog (κ s') := by
    rw [hS.eq w hw]; show l.liftMap (Fi X s w) = _
    rw [hwe, h.on s' hs'0]
  have homH : om e (κ s) c ∈ H := om_pos h.fine (by
    rw [hPom, ← hPw, hS.eq w hw]; exact gl_ext h hs hw)
  have hζw : ζ w = om e (κ s) c := Psi_inj h.fine.gen (κ s) (hS.maps hw) homH (hPw.trans hPom.symm)
  -- the value at the tip
  have hFW : Fi X s (W s) = X.η s := tip_eq h.val h.inj hW s
  have hne : X.η s ≠ X.η s' := fun h0 => hss'.ne (h.inj h0)
  obtain ⟨R, hRc, hRa, hR0, hRu⟩ := h.up s s' hs hss' hsH hs'H
  have hzero : (𝓝[H] ((W s : ℝ) : ℂ)).NeBot := nhds_H_neBot (by simp)
  have hWin : Tendsto (fun y : ℂ => y) (𝓝[H] ((W s : ℝ) : ℂ)) (𝓝[H] ((W s : ℝ) : ℂ)) := tendsto_id
  have hF1 : Tendsto (Fi X s) (𝓝[H] ((W s : ℝ) : ℂ)) (𝓝 (X.η s)) := by rw [← hFW]; exact Fi_lim h.val s _
  have hlim : Tendsto (fun y => M (y, w)) (𝓝[H] ((W s : ℝ) : ℂ)) (𝓝 ((ζ w - z (W s)).arg - (w - W s).arg)) := by
    have t1 : Tendsto (fun y => Θ (Fi X s y, Fi X s w)) (𝓝[H] ((W s : ℝ) : ℂ)) (𝓝 (l.turn (X.η s) (X.η s'))) := by
      rw [hΘt (X.η s, X.η s') ⟨hsH, hs'H⟩ hne]
      refine (hΘc (X.η s, X.η s') ⟨hsH, hs'H⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · rw [hwe]; exact hF1.prodMk_nhds tendsto_const_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hFm y hy, hFm w hw⟩
    have t2 : Tendsto (fun y => Λ (y, w)) (𝓝[H] ((W s : ℝ) : ℂ)) (𝓝 (Λ (((W s : ℝ) : ℂ), w))) := by
      have hT : (((W s : ℝ) : ℂ), w) ∈ Tq (Fi X s) :=
        Or.inr ⟨by simp, le_of_lt hw, by simp only [hFW, hwe]; exact hne⟩
      refine (hΛ.cont _ hT).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((Continuous.prodMk continuous_id continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy using Or.inl ⟨hy, hw⟩
    have t3 : Tendsto (fun y => Lam e (κ s) (ζ y, ζ w)) (𝓝[H] ((W s : ℝ) : ℂ))
        (𝓝 (Lam e (κ s) (((-e.U (κ s) : ℝ) : ℂ), om e (κ s) c))) := by
      have hT : (((-e.U (κ s) : ℝ) : ℂ), om e (κ s) c) ∈ Tp e (κ s) :=
        Or.inr ⟨vis_tip h.fine.gen h.fine.ne _, vis_om h.fine.gen h.fine.ne _ c, by
          simp only
          rw [Psi_tip, hPom]; exact fun h0 => hκ.ne (h.fine.line.inj h0)⟩
      refine (hL.cont _ hT).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · rw [hζw]
        have := hS.edge.lim _ hWm
        rw [hS.tip] at this
        exact this.prodMk_nhds tendsto_const_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy using Or.inl ⟨hS.maps hy, hS.maps hw⟩
    have hval : (ζ w - z (W s)).arg - (w - W s).arg = l.turn (X.η s) (X.η s') + Λ (((W s : ℝ) : ℂ), w) -
        Lam e (κ s) (((-e.U (κ s) : ℝ) : ℂ), om e (κ s) c) := by
      have t4 := sec_tip (Fi_nearId h.val s) hΛ (η := fun u => X.η u.toNNReal) (s := (s : ℝ)) (NNReal.coe_nonneg s)
        ((h.val.1.comp continuous_real_toNNReal).continuousOn)
        (by simp only [Real.toNNReal_zero]; rw [h.val.2.1]; simp) hFm
        (fun u hu v hv => fun h0 => by
          refine exterior_track ((Fi_conf h.val s).2.mapsTo hv) ?_
          rw [h0]; exact ⟨u.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hu.2⟩, rfl⟩)
        (W := W s) (by simp only [Real.toNNReal_coe]; exact hFW) hw (R := R) hRc
        (fun u hu => by rw [hwe]; exact hRa u hu) (by simp only [Real.toNNReal_zero]; rw [hwe]; exact hR0)
      rw [t4, Lam_next h.fine hc0, hce, hRu, hS.tip, hζw]; ring
    rw [hval]
    exact (t1.add t2).sub t3
  have hfin := arg_edge hS.edge hS.diff hS.maps hS.inj hMc hMa hWm hw hlim hx
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have : l.argument (Fi X s y) = Θ (Fi X s y, Fi X s y) := turn_lim hΘc hΘt (hFm y hy)
  rw [this]

/-- The lens reading of a mean in the plane. -/
def lmean (l : Lens) (p : Seed) (φ : ℝ) (J : ℂ → ℝ) (v : ℂ) : ℝ :=
  J (cexp (l.liftMap v)) + (φ * p.σ - (p.A + p.σ) * (l.liftMap v).im - p.b * (l.liftMap v).re -
    p.σ * l.argument v)

section
variable (h : Cross e l X κ) (hW : X.driven W) (hs : 0 < s) (hS : Side2 e l X κ W s ζ z)
    (hsH : X.η s ∈ H) {Λ : ℂ × ℂ → ℝ} (hΛ : SecArg (Fi X s) Λ) {p : Seed} (hp : p.good) {φ : ℝ} {J : ℂ → ℝ} {O : Set ℂ}
    (hO : ∀ v ∈ H, v ∉ X.track s → cexp (l.liftMap v) ∈ O)
    (hD : ∀ θ ρ : ℝ, 0 < ρ → (∀ v ∈ H ∩ ball (θ : ℂ) ρ, cexp (Psi e (κ s) v) ∈ O) →
      Tendsto (fun v => J (cexp (Psi e (κ s) v)) - (e.extMean p (κ s) (cexp (Psi e (κ s) v)) - φ * p.σ))
        (𝓝[H] (θ : ℂ)) (𝓝 0))
include h hW hs hS hsH hΛ hO hD

theorem mean_side {x : ℝ} (hx : x ∈ Ioo (X.edge .left s) (X.edge .right s)) {c : ℝ}
    (hr : Tendsto (reading e p (κ s)) (𝓝[H] ((z x : ℝ) : ℂ)) (𝓝 c)) :
    Tendsto (fun y => lmean l p φ J (Fi X s y) - p.σ * Λ (y, y)) (𝓝[H] (x : ℂ)) (𝓝 c) := by
  have hζ : Tendsto ζ (𝓝[H] (x : ℂ)) (𝓝[H] ((z x : ℝ) : ℂ)) := tendsto_nhdsWithin_iff.2
    ⟨hS.edge.lim x hx, by filter_upwards [self_mem_nhdsWithin] with y hy using hS.maps hy⟩
  obtain ⟨ρ, hρ, hon⟩ := hS.edge.onto x hx 1 one_pos
  have h1 := (hD (z x) ρ hρ fun v hv => by
    obtain ⟨y, hy, rfl⟩ := hon v hv
    rw [hS.eq y hy.1]
    exact hO _ ((Fi_conf h.val s).2.mapsTo hy.1).1 (exterior_track ((Fi_conf h.val s).2.mapsTo hy.1))).comp hζ
  have h2 := (h1.add (hr.comp hζ)).sub ((side_arg h hW hs hS hsH hΛ hx).const_mul p.σ)
  rw [zero_add, mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Function.comp_apply, reading, lmean, hS.eq y hy, gl]
  ring

include hp

theorem mean_right {x : ℝ} (hx : x ∈ Ioo (W s) (X.edge .right s)) :
    Tendsto (fun y => lmean l p φ J (Fi X s y) - p.σ * Λ (y, y)) (𝓝[H] (x : ℂ)) (𝓝 (lam p.q)) :=
  mean_side h hW hs hS hsH hΛ hO hD ⟨(driver_mid h.val h.inj hW hsH).1.trans hx.1, hx.2⟩
    (reading_right h.fine.gen hp (side_right' h hW hS hsH hx))

theorem mean_left {x : ℝ} (hx : x ∈ Ioo (X.edge .left s) (W s)) :
    Tendsto (fun y => lmean l p φ J (Fi X s y) - p.σ * Λ (y, y)) (𝓝[H] (x : ℂ)) (𝓝 (-lam p.q)) :=
  mean_side h hW hs hS hsH hΛ hO hD ⟨hx.1, hx.2.trans (driver_mid h.val h.inj hW hsH).2⟩
    (reading_left h.fine.gen hp (side_left' h hW hS hsH hx))

end

end IGBlueprint.Lib.N29_8Fin
