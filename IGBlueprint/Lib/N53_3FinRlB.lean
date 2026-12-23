import IGBlueprint.Lib.N53_3FinBaA

/-!
# Node 53.3: arguments along a tail

`Late X q α`: `α` is the argument of `X t - q`, principal for late times. `late_move`: an argument of `X 0 - g z`, continuous in `z`, differs from the
late argument by a constant. `sc2_gen`: a lift of the secants off the diagonal with the right diagonal limits is the lift of `Sc2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Ba

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H convex_H)

/-- An argument of `X t - q` which is principal for late times. -/
structure Late (X : ℝ → ℂ) (q : ℂ) (α : ℝ → ℝ) : Prop where
  cont : ContinuousOn α (Ici 0)
  arg : ∀ t, 0 ≤ t → ArgOf (α t) (X t - q)
  late : ∀ᶠ t in atTop, α t = (X t - q).arg

variable {X : ℝ → ℂ} {K : Set ℂ} {g : ℂ → ℂ} {N : ℂ → ℝ}

theorem late_exists (hX : ContinuousOn X (Ici 0)) (ht : Tendsto (fun t => (X t).re) atTop atTop) {q : ℂ} (hq : ∀ t, 0 ≤ t → X t ≠ q) : ∃ α, Late X q α := by
  have h1 : ∀ t ∈ Ici (0 : ℝ), X t - q ≠ 0 := fun t h => sub_ne_zero.2 (hq t h)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((ht.eventually_gt_atTop q.re).and (eventually_ge_atTop 0))
  have hT0 : 0 ≤ T := (hT T le_rfl).2
  obtain ⟨α, a1, a2, a3⟩ := N5_3LiftBase.exists_arg_lift_convex (convex_Ici (0 : ℝ)) (hX.sub continuousOn_const) h1 (z₀ := T) hT0 (N27_4Fin.argOf_arg (h1 T hT0))
  have hre : ∀ t ∈ Ici T, 0 < (X t - q).re := fun t h => by rw [Complex.sub_re]; linarith [(hT t h).1]
  have h2 := stay (isPreconnected_Ici (a := T)) (a := α) (v := fun t => X t - q) (a1.mono (Ici_subset_Ici.2 hT0)) (fun t h => a3 t (hT0.trans h)) hre
    (x₀ := T) self_mem_Ici (by rw [a2]; exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre T self_mem_Ici)))
  exact ⟨α, a1, a3, by filter_upwards [eventually_ge_atTop T] with t h using (h2 t h).2⟩

/-- **The change of the base point.** -/
theorem late_move (hX : ContinuousOn X (Ici 0)) (ht : Tendsto (fun t => (X t).re) atTop atTop) (hK : Convex ℝ K) (hg : ContinuousOn g K)
    (hne : ∀ t, 0 ≤ t → ∀ z ∈ K, X t ≠ g z) (hN : ContinuousOn N K) (hNa : ∀ z ∈ K, ArgOf (N z) (X 0 - g z)) {z z' : ℂ} (hz : z ∈ K) (hz' : z' ∈ K)
    {α α' : ℝ → ℝ} (hα : Late X (g z) α) (hα' : Late X (g z') α') : N z - α 0 = N z' - α' 0 := by
  have h00 : (0 : ℝ) ∈ Ici (0 : ℝ) := self_mem_Ici
  have hc : ContinuousOn (fun p : ℂ × ℝ => X p.2 - g p.1) (K ×ˢ Ici (0 : ℝ)) :=
    (hX.comp continuous_snd.continuousOn fun p hp => hp.2).sub (hg.comp continuous_fst.continuousOn fun p hp => hp.1)
  obtain ⟨b, b1, b2, b3⟩ := N5_3LiftBase.exists_arg_lift_convex (hK.prod (convex_Ici (0 : ℝ))) hc (fun p hp => sub_ne_zero.2 (hne _ hp.2 _ hp.1))
    (z₀ := (z, (0 : ℝ))) ⟨hz, h00⟩ (hNa z hz)
  have hb0 : ∀ w ∈ K, b (w, 0) = N w := fun w hw => by
    have h1 := N29_1.connected_turn_constant (d := fun w : ℂ => b (w, 0) - N w) hK.isPreconnected
      ((b1.comp (f := fun w : ℂ => (w, (0 : ℝ))) (by fun_prop) fun w hw => ⟨hw, h00⟩).sub hN)
      (fun w hw => N27_1Fin.argOf_diff (b3 (w, 0) ⟨hw, h00⟩) (hNa w hw)) hw hz
    rw [b2, sub_self] at h1; linarith
  have hbα : ∀ {w : ℂ} {γ : ℝ → ℝ}, w ∈ K → Late X (g w) γ → ∀ t, 0 ≤ t → b (w, t) = γ t + (N w - γ 0) := fun {w γ} hw hγ t h => by
    have h1 := N29_1.connected_turn_constant (d := fun t : ℝ => b (w, t) - γ t) (convex_Ici (0 : ℝ)).isPreconnected
      ((b1.comp (f := fun t : ℝ => (w, t)) (by fun_prop) fun t h => ⟨hw, h⟩).sub hγ.cont)
      (fun t h => N27_1Fin.argOf_diff (b3 (w, t) ⟨hw, h⟩) (hγ.arg t h)) h h00
    rw [hb0 w hw] at h1; linarith
  -- a late time
  have hseg : segment ℝ z z' ⊆ K := hK.segment_subset hz hz'
  have hsc : IsCompact (segment ℝ z z') := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  obtain ⟨M, hM⟩ := hsc.exists_bound_of_continuousOn (hg.mono hseg)
  obtain ⟨t, h1, h2, h3, h4⟩ := (hα.late.and (hα'.late.and ((ht.eventually_gt_atTop M).and (eventually_ge_atTop 0)))).exists
  have hre : ∀ w ∈ segment ℝ z z', 0 < (X t - g w).re := fun w hw => by
    rw [Complex.sub_re]; linarith [(Complex.abs_re_le_norm _).trans (hM w hw), le_abs_self (g w).re]
  have h5 := N29_1.connected_turn_constant (d := fun w : ℂ => b (w, t) - (X t - g w).arg) (convex_segment z z').isPreconnected
    ((b1.comp (f := fun w : ℂ => (w, t)) (by fun_prop) fun w hw => ⟨hseg hw, h4⟩).sub fun w hw =>
      ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun w => X t - g w)
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hre w hw)))) (((continuousOn_const.sub (hg.mono hseg))) w hw))
    (fun w hw => N27_1Fin.argOf_diff (b3 (w, t) ⟨hseg hw, h4⟩) (N27_4Fin.argOf_arg (sub_ne_zero.2 (hne t h4 w (hseg hw)))))
    (left_mem_segment ℝ z z') (right_mem_segment ℝ z z')
  rw [hbα hz hα t h4, hbα hz' hα' t h4, h1, h2] at h5
  linarith

variable {E : ℂ → ℂ} {θ : ℂ → ℝ} {x y : ℝ} {S L : ℂ × ℂ → ℝ}

/-- **The lift from its values off the diagonal.** -/
theorem sc2_gen (h : Adm E θ x y) (hS : Sc2 E θ x y S) (hLc : ContinuousOn L {p | p ∈ Hx x ×ˢ Hx y ∧ p.1 ≠ p.2})
    (hLa : ∀ p ∈ Hx x ×ˢ Hx y, p.1 ≠ p.2 → ArgOf (L p) ((E p.2 - E p.1) / (p.2 - p.1)))
    (hd : ∀ z ∈ H, Tendsto (fun w => L (z, w)) (𝓝[≠] z) (𝓝 (θ z))) : S (x, y) = L (x, y) := by
  set P : ℝ → ℝ → ℂ := fun u s => ((x + u * (y - x) : ℝ) : ℂ) + (s : ℂ) * Complex.I with hP
  have him : ∀ u s, (P u s).im = s := fun u s => by simp [hP]
  have hdx : ((y - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 h.ne.symm
  have hsub : ∀ u u' s, P u' s - P u s = ((u' - u : ℝ) : ℂ) * ((y - x : ℝ) : ℂ) := fun u u' s => by simp only [hP]; push_cast; ring
  have hPne : ∀ u u' s, u ≠ u' → P u s ≠ P u' s := fun u u' s hu e' => by
    have := hsub u u' s
    rw [← e', sub_self] at this
    rcases mul_eq_zero.1 this.symm with h1 | h1
    · exact hu (sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h1)).symm
    · exact hdx h1
  have hH : ∀ u s, 0 < s → P u s ∈ H := fun u s hs => by show 0 < (P u s).im; rwa [him]
  have p0 : P 0 0 = x := by simp [hP]
  have p1 : P 1 0 = y := by simp [hP]
  have n0 : ∀ s, 0 ≤ s → P 0 s ∈ Hx x := fun s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · left; exact p0
    · right; exact hH 0 s hs
  have n1 : ∀ s, 0 ≤ s → P 1 s ∈ Hx y := fun s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · left; exact p1
    · right; exact hH 1 s hs
  have hint : ∀ p : ℂ × ℂ, p ∈ Hx x ×ˢ Hx y → p.1 ≠ p.2 → ∃ n : ℤ, S p - L p = n * fullTurn := fun p hp hne => by
    have h1 := hS.arg p.1 hp.1 p.2 hp.2
    rw [dslope_of_ne _ hne.symm, slope_def_field] at h1
    exact N27_1Fin.argOf_diff h1 (hLa p hp hne)
  have hc : ∀ u, Continuous (P u) := fun u => by simp only [hP]; fun_prop
  have hcu : Continuous fun u => P u 1 := by simp only [hP]; fun_prop
  have k1 : S (P 0 0, P 1 0) - L (P 0 0, P 1 0) = S (P 0 1, P 1 1) - L (P 0 1, P 1 1) := by
    refine N29_1.connected_turn_constant (U := Ici 0) (d := fun s => S (P 0 s, P 1 s) - L (P 0 s, P 1 s)) (convex_Ici (0 : ℝ)).isPreconnected ?_
      (fun s hs => hint (P 0 s, P 1 s) ⟨n0 s hs, n1 s hs⟩ (hPne 0 1 s zero_ne_one)) self_mem_Ici (show (0 : ℝ) ≤ 1 from zero_le_one)
    refine ContinuousOn.sub ?_ ?_
    · exact hS.cont.comp ((hc 0).prodMk (hc 1)).continuousOn fun s hs => ⟨n0 s hs, n1 s hs⟩
    · exact hLc.comp ((hc 0).prodMk (hc 1)).continuousOn fun s hs => ⟨⟨n0 s hs, n1 s hs⟩, hPne 0 1 s zero_ne_one⟩
  set d : ℝ → ℝ := fun u => S (P 0 1, P u 1) - L (P 0 1, P u 1) with hdd
  have hm : ∀ u, (P 0 1, P u 1) ∈ Hx x ×ˢ Hx y := fun u => ⟨Or.inr (hH _ _ one_pos), Or.inr (hH _ _ one_pos)⟩
  have k2 : ∀ u ∈ Ioi (0 : ℝ), d u = d 1 := fun u hu => by
    refine N29_1.connected_turn_constant isPreconnected_Ioi ?_ (fun v hv => hint _ (hm v) (hPne 0 v 1 (ne_of_lt hv))) hu (show (0 : ℝ) < 1 from one_pos)
    refine ContinuousOn.sub ?_ ?_
    · exact hS.cont.comp (continuous_const.prodMk hcu).continuousOn fun v hv => hm v
    · exact hLc.comp (continuous_const.prodMk hcu).continuousOn fun v hv => ⟨hm v, hPne 0 v 1 (ne_of_lt hv)⟩
  have k3 : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have a1 : Tendsto (fun u => S (P 0 1, P u 1)) (𝓝[>] 0) (𝓝 (S (P 0 1, P 0 1))) :=
      ((hS.cont.comp_continuous (continuous_const.prodMk hcu) hm).tendsto 0).mono_left nhdsWithin_le_nhds
    have a2 : Tendsto (fun u => L (P 0 1, P u 1)) (𝓝[>] 0) (𝓝 (θ (P 0 1))) :=
      (hd _ (hH 0 1 one_pos)).comp (tendsto_nhdsWithin_iff.2 ⟨(hcu.tendsto 0).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with u hu using (hPne 0 u 1 (ne_of_lt hu)).symm⟩)
    have := a1.sub a2
    rwa [hS.diag _ (hH 0 1 one_pos), sub_self] at this
  have k4 : d 1 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) k3
    filter_upwards [self_mem_nhdsWithin] with u hu using (k2 u hu).symm
  have k5 := k1.trans k4
  rw [p0, p1] at k5
  linarith

end IGBlueprint.Lib.N53_3Fin.Ba
