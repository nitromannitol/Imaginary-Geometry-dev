import IGBlueprint.Lib.N37_4FinBnkIdxC
import IGBlueprint.Lib.N37_4FinBnkIdxD

/-!
# Node 37.4, `TwinRead`: the step `IndexStep`

`indexStep`: each nest of a view along the banks of a face is covered by the chart of an index, and the heights go to this chart.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N27_1Fin (hat hat_up kcap kcap_region)
open IGBlueprint.Lib.N29_7Fin (Psi exp_eq_period)

/-- The shift of an edge map by a real number. -/
theorem edge_shift {ψ : ℂ → ℂ} {J : Set ℝ} (E : Edge ψ J) (b : ℝ) : Edge (fun z => ψ z - b) J := by
  have him : ∀ z, (ψ z - b).im = (ψ z).im := fun z => by simp
  exact ⟨E.op, E.oc, E.diff.sub_const _, fun z hz z' hz' h => E.inj hz hz' (sub_left_injective h), fun z hz => by
    show 0 < (ψ z - b).im
    rw [him]; exact E.maps hz, fun x hx => (E.lim x hx).congr fun z => (him z).symm⟩

/-- **The step `IndexStep`.** -/
theorem indexStep : IndexStep := by
  intro U a r p d hd v hv N hN hNI w₁ w₂ hw
  have hO := hN.2.2.1
  have hl0 : N.outer.l < 0 := hO.1
  have hr0 : 0 < N.outer.r := hO.2.1
  -- a larger interval
  obtain ⟨x₁, hx₁, hl⟩ : ∃ x₁ ∈ v.I, x₁ < N.outer.l := by
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hv.1.2.1 _ (hNI ⟨le_rfl, (hl0.trans hr0).le⟩)
    exact ⟨N.outer.l - ε / 2, h1 (by rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε), by linarith⟩
  obtain ⟨x₂, hx₂, hr⟩ : ∃ x₂ ∈ v.I, N.outer.r < x₂ := by
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hv.1.2.1 _ (hNI ⟨(hl0.trans hr0).le, le_rfl⟩)
    exact ⟨N.outer.r + ε / 2, h1 (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; exact half_lt_self hε), by linarith⟩
  have h₁ : x₁ < 0 := hl.trans hl0
  have h₂ : 0 < x₂ := hr0.trans hr
  -- the stage and the transition map to the exterior chart
  obtain ⟨A, hA, bA, hAo, hAb⟩ := arm_of hv .right hx₂ (show 0 < (1 : ℝ) * x₂ by linarith)
  obtain ⟨B', hB, bB, hBo, hBb⟩ := arm_of hv .left hx₁ (show 0 < (-1 : ℝ) * x₁ by linarith)
  obtain ⟨q, e, s₀, t₀, hAq, hBq, S, ho⟩ := r.stage hd hA bA hB bB
  obtain ⟨ψ, g, E, hψ, gm, gp, gw, g0⟩ := exists_trans r hv ho S hx₁ hx₂ h₁ h₂ hA hAo hAq hAb hB hBo hBq hBb
  have hg : e.generated := S.m.ln.fine.gen
  have hJI : Ioo x₁ x₂ ⊆ v.I := Ioo_subset_Icc_self.trans (hv.1.2.2.1.out hx₁ hx₂)
  have htr : ∀ x ∈ Ioo x₁ x₂, ∃ z ∈ e.trace q, v.f (realPt x) = pt z := by
    intro x hx
    rcases le_total 0 x with h | h
    · obtain ⟨z, h3, -, h4⟩ := bank_pts r S hv.1 hA hAo hAq hx₂ hAb (x / x₂) ⟨div_nonneg h h₂.le, (div_le_one h₂).2 hx.2.le⟩
      rw [div_mul_cancel₀ _ h₂.ne'] at h4; exact ⟨z, h3, h4⟩
    · obtain ⟨z, h3, -, h4⟩ := bank_pts r S hv.1 hB hBo hBq hx₁ hBb (x / x₁) ⟨div_nonneg_of_nonpos h h₁.le, (div_le_one_of_neg h₁).2 hx.1.le⟩
      rw [div_mul_cancel₀ _ h₁.ne] at h4; exact ⟨z, h3, h4⟩
  have hval : ∀ x ∈ Ioo x₁ x₂, e.inv q (cpt (g x)) = v.f (realPt x) := fun x hx => edge_val hg hv.1 hψ E.maps (hJI hx) (gp x hx).1
  have hfrc : frc e q = g 0 := by unfold frc; linarith
  -- the chart of the family
  have hlim : ∀ x ∈ Ioo x₁ x₂, Tendsto (fun z => ψ z - (g 0 : ℝ)) (𝓝[H] (x : ℂ)) (𝓝 ((g x - g 0 : ℝ) : ℂ)) := fun x hx => by
    rw [Complex.ofReal_sub]; exact ((gp x hx).1.mono_right nhdsWithin_le_nhds).sub_const _
  obtain ⟨m, k, h, a₁, w, B, y, hmem, hh, ha, ha1, R, M, n, δ, h₃, b, hM, hh₃, hb0, hbδ, hin⟩ :=
    exists_cvr (edge_shift E (g 0)) hlim (sub_self _) hl hl0 hr0 hr (capQ_cpt hO) (capQ_dom hO)
  have ha1' : (a₁ : ℝ) < 1 := by exact_mod_cast ha1
  obtain ⟨a₂, h12, h2⟩ := exists_rat_btwn ha1'
  obtain ⟨a₃, h23, h3⟩ := exists_rat_btwn h2
  have Cm : N27_1Fin.CapChart m 1 k := chFam_spec.2.1 _ hmem
  -- the values of the chart
  have hatU : ∀ z ∈ H, (frc e q : ℂ) + hat m k z = ψ (w z) := fun z hz => by
    rw [hat_up hz, ← R.eqn z hz, hfrc]; ring
  have hatR : ∀ x ∈ Ioo (-1 : ℝ) 1, (frc e q : ℂ) + hat m k x = g (y x) := fun x hx => by
    rw [R.val x hx, hfrc]; push_cast; ring
  have hHi : ∀ z ∈ Hi, z ∈ H ∨ ∃ x ∈ Ioo (-1 : ℝ) 1, z = ((x : ℝ) : ℂ) := fun z hz => by
    rcases hz with hz | ⟨hz, hz'⟩
    · exact Or.inl hz
    · exact Or.inr ⟨z.re, abs_lt.1 hz', Complex.ext rfl (by simpa using hz)⟩
  have hF := view_conf hv.1
  have turn : InjOn (fun z => Complex.exp (Complex.I * hat m k z)) Hi := by
    intro z hz z' hz' he
    obtain ⟨j, hj⟩ := exp_eq_period he
    have hj' : (frc e q : ℂ) + hat m k z = (frc e q : ℂ) + hat m k z' + 2 * π * j := by rw [hj]; ring
    have him : ((frc e q : ℂ) + hat m k z' + 2 * π * j).im = ((frc e q : ℂ) + hat m k z').im := by simp
    rcases hHi z hz with h1 | ⟨x, hx, rfl⟩ <;> rcases hHi z' hz' with h1' | ⟨x', hx', rfl⟩
    · rw [hatU z h1, hatU z' h1'] at hj'
      have h4 : localCoord v.f (w z) = localCoord v.f (w z') := by
        rw [hψ _ (R.edge.maps h1), hψ _ (R.edge.maps h1'), hj']; exact epsi_period e q _ j
      exact R.edge.inj h1 h1' (hF.2.injOn (R.edge.maps h1) (R.edge.maps h1') h4)
    · have h4 := congrArg Complex.im hj'
      rw [him, hatU z h1, hatR x' hx', Complex.ofReal_im] at h4
      exact absurd h4 (show 0 < (ψ (w z)).im from E.maps (R.edge.maps h1)).ne'
    · have h4 := congrArg Complex.im hj'
      rw [him, hatU z' h1', hatR x hx, Complex.ofReal_im] at h4
      exact absurd h4 (show 0 < (ψ (w z')).im from E.maps (R.edge.maps h1')).ne
    · have h4 := hj'
      rw [hatR x hx, hatR x' hx'] at h4
      have h5 : g (y x) = g (y x') + 2 * π * j := by exact_mod_cast h4
      have b1 := gw _ (R.mem x hx)
      have b2 := gw _ (R.mem x' hx')
      have hp : (0 : ℝ) < 2 * π := by positivity
      have c1 : (j : ℝ) < 1 := by nlinarith [b1.1, b1.2, b2.1, b2.2]
      have c2 : (-1 : ℝ) < j := by nlinarith [b1.1, b1.2, b2.1, b2.2]
      have c3 : j = 0 := by
        have d1 : j < 1 := by exact_mod_cast c1
        have d2 : -1 < j := by exact_mod_cast c2
        omega
      rw [c3, Int.cast_zero, mul_zero, add_zero] at hj
      exact Cm.injS0 (hi_S0 hz) (hi_S0 hz') hj
  let i : Cix := ⟨q, m, k, h, a₁, a₂, a₃⟩
  have hi : i.Ok := ⟨hmem, by exact_mod_cast hh, by exact_mod_cast ha, h12, h23, h3, turn⟩
  have hphi : ∀ z ∈ H, i.phi e z = localCoord v.f (w z) := fun z hz => by
    show epsi e q ((frc e q : ℂ) + hat m k z) = _
    rw [hatU z hz, hψ _ (R.edge.maps hz)]; rfl
  have hVu : ∀ z ∈ H, (i.view e).f (pt z) = v.f (pt (w z)) := fun z hz => by
    rw [hi.view_val hg hz, hphi z hz, view_pt hv.1 (R.edge.maps hz)]
  have hVy : ∀ x ∈ Ioo (-1 : ℝ) 1, (i.view e).f (realPt x) = v.f (realPt (y x)) := fun x hx => by
    show e.inv q (pt (Complex.exp (Complex.I * ((frc e q : ℂ) + hat m k (x : ℂ))))) = _
    rw [hatR x hx, cexp_cpt]; exact hval _ (R.mem x hx)
  have hVr : ∀ x ∈ Ioo (-1 : ℝ) 1, (i.view e).f (realPt x) = v.f (pt (w x)) := fun x hx => by rw [hVy x hx, R.real x hx]; rfl
  have hone : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have hxHi : ∀ x ∈ Ioo (-1 : ℝ) 1, (x : ℂ) ∈ Hi := fun x hx => Or.inr ⟨Complex.ofReal_im x, by rw [Complex.ofReal_re]; exact abs_lt.2 hx⟩
  have hV : (i.view e).valid d.C := view_pre hv.1 isOpen_Ioo ordConnected_Ioo hone R.edge.diff R.edge.inj R.edge.maps (fun x hx => R.cont _ (hxHi x hx))
    (fun x hx => ⟨y x, hJI (R.mem x hx), R.real x hx⟩) hVu hVr (image_congr hphi)
  refine ⟨i, e, s₀, t₀, ⟨hi, S, ho, hV, ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩, fun {φ L α M'} hM' hL => ?_⟩
  · refine cvr_cov hN R hh ha ha1 (fun z hz => ?_) a₂ a₃ hw
    rcases hHi z hz with h1 | ⟨x, hx, rfl⟩
    exacts [hVu z h1, hVr x hx]
  · show (hat m k (x : ℂ)).re ∈ Ioo (e.X q - 2 * π) (e.X q)
    rw [R.val x hx, Complex.ofReal_re]
    have b1 := gw _ (R.mem x hx)
    exact ⟨by linarith [b1.1], by linarith [b1.2]⟩
  · obtain ⟨z, h1, h4⟩ := htr _ (R.mem x hx)
    exact ⟨z, h1, (hVy x hx).trans h4⟩
  · -- the closed cap which contains the region of the chart
    have hδ0 : 0 < δ := hb0.trans hbδ
    have hfl : (kc h₃ b).flat ⊆ Ioo (-δ) δ := fun x hx => ⟨by have := hx.1; show -δ < x; exact (neg_lt_neg hbδ).trans_le this, hx.2.trans_lt hbδ⟩
    refine ⟨⟨win ((fun z => localCoord v.f (M z)) '' H), Ioo (-δ) δ, fun x => v.f (pt (M (value x)))⟩, h₃, b,
      view_pre hv.1 isOpen_Ioo ordConnected_Ioo ⟨by linarith, hδ0⟩ (fun z hz => (hM.diff z hz).differentiableWithinAt)
        (fun z hz z' hz' he => by rw [← hM.left z hz, ← hM.left z' hz', he]) hM.maps (fun x hx => (hM.diffR x hx).continuousAt)
        (fun x hx => ?_) (fun z _ => rfl) (fun x _ => rfl) rfl, hh₃, hb0, hfl, fun x hx => ?_, ?_⟩
    · obtain ⟨t, ht, he⟩ := hM.real x hx
      exact ⟨t, hJI ht, he⟩
    · obtain ⟨t, ht, he⟩ := hM.real x (hfl hx)
      obtain ⟨z, h1, h4⟩ := htr t ht
      exact ⟨z, h1, by show v.f (pt (M (x : ℂ))) = _; rw [he]; exact h4⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨u, hu, -, he⟩ := hin z hz
      have hR := kcap_region hh₃ hb0
      have hcl : closure (onSphere (kc h₃ b).inside) = pt '' closure (kcap h₃ b) := by
        rw [show onSphere (kc h₃ b).inside = pt '' kcap h₃ b from hR.onS, hR.closure_pt]
      refine ⟨pt u, by rw [hcl]; exact mem_image_of_mem _ hu, ?_⟩
      show v.f (pt (M u)) = pt (i.phi e z)
      rw [← he, hphi z hz, view_pt hv.1 (R.edge.maps hz)]
  · refine idx_heights hv.1 hV R.edge R.lim (fun x hx => hJI (R.mem x hx)) R.mono R.zero (fun z hz => ?_) hM' hL
    show value ((i.view e).f (pt z)) = _
    rw [hi.view_val hg hz, hphi z hz]; rfl

end IGBlueprint.Lib.N37_4Fin
