import IGBlueprint.Lib.N24_5RayCore
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N27_5BankOpen

/-! A logarithm of a flow line about another point, read in the line's own curve clock. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_3Rep (Phi Phi_mono Phi_surj eq_of_Phi_eq)
open IGBlueprint.Lib.N24_5Ray (pathFun continuous_pathFun)

private theorem continuousAt_value_pt (x : ℂ) : ContinuousAt value (pt x) := by
  refine (OnePoint.continuousAt_coe (f := value) (x := x)).2 ?_
  exact continuousAt_id

theorem run_log {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) {w z : ℂ} (hmiss : ∀ v, e.η v + w ≠ z)
    (hwz : w ≠ z) {β : ℝ → ℂ} (hβ : Continuous β) (hexp : ∀ v, Complex.exp (β v) + z = e.η v + w) {l0 : ℂ}
    (hl0 : Tendsto β atBot (𝓝 l0)) (hl0e : Complex.exp l0 + z = w) {t : ℝ} (htI : t ∈ Icc (0:ℝ) 1)
    (htp : (Curve.ofFun (fun u => translate w (pathFun e u))).run t ≠ pole) :
    ∃ ℓ : ℝ → ℂ, ContinuousOn ℓ (Icc 0 t) ∧ ℓ 0 = l0 ∧
      (∀ r ∈ Icc 0 t, (Curve.ofFun (fun u => translate w (pathFun e u))).run r
        = pt (z + Complex.exp (ℓ r))) ∧ ∀ r ∈ Icc 0 t, ℓ r = l0 ∨ ℓ r ∈ range β := by
  set F : ℝ → Sph := fun u => translate w (pathFun e u) with hFdef
  set c := Curve.ofFun F with hcdef
  have hF : Continuous F := (N5_2.continuous_translate w).comp (continuous_pathFun hg ht)
  have htr : ∀ x : ℂ, translate w (pt x) = pt (x + w) := fun x => rfl
  have hF0 : ∀ u ≤ 0, F u = pt w := fun u hu => by
    have : pathFun e u = pt 0 := by unfold pathFun; rw [if_pos hu]
    show translate w (pathFun e u) = pt w
    rw [this, htr, zero_add]
  have hFm : ∀ u, 0 < u → u < 1 → F u = pt (e.η (Real.log (u/(1-u))) + w) := fun u h0 h1 => by
    have : pathFun e u = pt (e.η (Real.log (u/(1-u)))) := by
      unfold pathFun; rw [if_neg (not_le.2 h0), if_pos h1]
    show translate w (pathFun e u) = _
    rw [this, htr]
  have hF1 : F 1 = pole := by
    have : pathFun e 1 = pole := by
      unfold pathFun; rw [if_neg (not_le.2 one_pos), if_neg (lt_irrefl _)]
    show translate w (pathFun e 1) = pole
    rw [this]; rfl
  set R := N5_2.rawOf F with hR
  have hRF : ∀ u : unitInterval, R u = F u := N1_2.ofFun_spec hF.continuousOn
  have hL : 0 < Curve.clock R 1 := by
    refine N5_2.clock_pos_of_ne R (a := ⟨0, by simp⟩) (b := ⟨1, by simp⟩) ?_
    intro h
    have h1 : F 0 = F 1 := (hRF _).symm.trans (h.trans (hRF _))
    rw [hF0 0 le_rfl, hF1] at h1
    exact OnePoint.coe_ne_infty _ h1
  have hrun : ∀ u : unitInterval, c.run (Phi R u) = F u := fun u => N5_2.run_Phi hF.continuousOn hL u
  have hPhi0 : (Phi R ⟨0, by simp⟩ : ℝ) = 0 := by
    have := (N4_3Rep.Phi_zero R hL)
    exact congrArg Subtype.val this
  have hPhi1 : (Phi R ⟨1, by simp⟩ : ℝ) = 1 := by
    have := (N4_3Rep.Phi_one R hL)
    exact congrArg Subtype.val this
  -- the run up to time `t` avoids the pole and `z`
  have hpre : ∀ r ∈ Icc 0 t, ∃ u : unitInterval, (Phi R u : ℝ) = r ∧ F u ≠ pole := by
    intro r hr
    obtain ⟨u, hu⟩ := Phi_surj R hL ⟨r, hr.1, hr.2.trans htI.2⟩
    have hur : (Phi R u : ℝ) = r := congrArg Subtype.val hu
    refine ⟨u, hur, fun hp => htp ?_⟩
    have hu1 : (u : ℝ) = 1 := by
      by_contra hne
      have h1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hne
      rcases le_or_gt (u : ℝ) 0 with h0 | h0
      · rw [hF0 _ h0] at hp; exact OnePoint.coe_ne_infty _ hp
      · rw [hFm _ h0 h1] at hp; exact OnePoint.coe_ne_infty _ hp
    have hu' : u = ⟨1, by simp⟩ := Subtype.ext hu1
    rw [hu', hPhi1] at hur
    have ht1 : t = 1 := le_antisymm htI.2 (hur ▸ hr.2)
    have := hrun ⟨1, by simp⟩
    rw [hPhi1] at this
    rw [ht1, this]; exact hF1
  have hval : ∀ r ∈ Icc 0 t, ∃ x : ℂ, c.run r = pt x ∧ x ≠ z := by
    intro r hr
    obtain ⟨u, hur, hup⟩ := hpre r hr
    have h := hrun u
    rw [hur] at h
    rcases le_or_gt (u : ℝ) 0 with h0 | h0
    · exact ⟨w, h.trans (hF0 _ h0), hwz⟩
    have h1 : (u : ℝ) < 1 := by
      refine lt_of_le_of_ne u.2.2 fun h1 => hup ?_
      rw [h1, hF1]
    exact ⟨_, h.trans (hFm _ h0 h1), hmiss _⟩
  set g : ℝ → ℂ := fun r => value (c.run (max 0 (min t r))) - z with hgdef
  have hcl : ∀ r, max 0 (min t r) ∈ Icc 0 t := fun r =>
    ⟨le_max_left _ _, max_le htI.1 (min_le_left _ _)⟩
  have hcl' : ∀ r ∈ Icc 0 t, max 0 (min t r) = r := fun r hr => by
    rw [min_eq_right hr.2, max_eq_right hr.1]
  have hgc : Continuous g := by
    refine (continuous_iff_continuousAt.2 fun r => ?_).sub continuous_const
    obtain ⟨x, hx, -⟩ := hval _ (hcl r)
    have h1 : ContinuousAt (fun r => c.run (max 0 (min t r))) r :=
      ((N17_2Window.continuous_run c).comp
        (continuous_const.max (continuous_const.min continuous_id))).continuousAt
    refine ContinuousAt.comp (f := fun r => c.run (max 0 (min t r))) (g := value) ?_ h1
    rw [hx]
    exact continuousAt_value_pt x
  have hg0 : ∀ r, g r ≠ 0 := fun r => by
    obtain ⟨x, hx, hxz⟩ := hval _ (hcl r)
    simp only [hgdef, hx]
    exact sub_ne_zero.2 hxz
  have hgrun : ∀ r ∈ Icc 0 t, c.run r = pt (z + g r) := by
    intro r hr
    obtain ⟨x, hx, -⟩ := hval r hr
    simp only [hgdef, hcl' r hr, hx]
    exact congrArg pt (by show x = z + (x - z); ring)
  obtain ⟨L, hLc, hLe⟩ := N27_5.exists_continuous_log g hgc hg0
  set ℓ : ℝ → ℂ := fun r => L r - (L 0 - l0) with hℓ
  have hrun0 : c.run 0 = pt w := by
    have := hrun ⟨0, by simp⟩
    rw [hPhi0] at this
    exact this.trans (hF0 _ le_rfl)
  have hg00 : g 0 = w - z := by
    simp only [hgdef, hcl' 0 ⟨le_rfl, htI.1⟩, hrun0]
    rfl
  have hℓe : ∀ r, Complex.exp (ℓ r) = g r := by
    intro r
    have h1 : Complex.exp (L 0 - l0) = 1 := by
      rw [Complex.exp_sub, hLe, hg00, show Complex.exp l0 = w - z from eq_sub_of_add_eq hl0e,
        div_self (sub_ne_zero.2 hwz)]
    simp only [hℓ]
    rw [Complex.exp_sub, h1, div_one, hLe]
  have hℓ0 : ℓ 0 = l0 := by simp only [hℓ]; ring
  have hℓc : Continuous ℓ := hLc.sub continuous_const
  refine ⟨ℓ, hℓc.continuousOn, hℓ0, fun r hr => ?_, ?_⟩
  · rw [hℓe]; exact hgrun r hr
  intro r hr
  rcases eq_or_lt_of_le hr.1 with h0 | h0
  · exact Or.inl (h0 ▸ hℓ0)
  right
  obtain ⟨ut, hut, hutp⟩ := hpre t ⟨htI.1, le_rfl⟩
  have ht0 : 0 < t := h0.trans_le hr.2
  have hut0 : (0:ℝ) < ut := by
    refine lt_of_le_of_ne ut.2.1 fun h => ?_
    have : ut = ⟨0, by simp⟩ := Subtype.ext h.symm
    rw [this, hPhi0] at hut
    exact ht0.ne hut
  have hut1 : (ut:ℝ) < 1 := by
    refine lt_of_le_of_ne ut.2.2 fun h => hutp ?_
    rw [h, hF1]
  -- the two logarithms agree on the parameters up to `ut`
  set ρ : ℝ → ℝ := fun u => Phi R (projIcc 0 1 zero_le_one u) with hρ
  have hρc : Continuous ρ :=
    continuous_subtype_val.comp ((N4_3Rep.Phi_continuous R).comp continuous_projIcc)
  have hρv : ∀ u : unitInterval, ρ u = Phi R u := fun u => by
    simp only [hρ, projIcc_val]
  set J : Set ℝ := Ioc 0 (ut:ℝ) with hJ
  set lg : ℝ → ℝ := fun u => Real.log (u/(1-u)) with hlg
  have hlgc : ContinuousOn lg J := by
    refine ContinuousOn.log (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      fun u hu => ?_) fun u hu => ?_
    · exact (sub_pos.2 (hu.2.trans_lt hut1)).ne'
    · exact (div_pos hu.1 (sub_pos.2 (hu.2.trans_lt hut1))).ne'
  have hD : ∀ u ∈ J, Complex.exp (ℓ (ρ u)) = Complex.exp (β (lg u)) := by
    intro u hu
    have huI : u ∈ unitInterval := ⟨hu.1.le, hu.2.trans ut.2.2⟩
    have h1 : u < 1 := hu.2.trans_lt hut1
    have hmem : ρ u ∈ Icc 0 t := by
      rw [hρv ⟨u, huI⟩]
      refine ⟨(Phi R _).2.1, ?_⟩
      rw [← hut]
      exact Phi_mono R (show (⟨u, huI⟩ : unitInterval) ≤ ut from hu.2)
    have h2 := hgrun _ hmem
    rw [hρv ⟨u, huI⟩, hrun, hFm u hu.1 h1] at h2
    have h3 : e.η (lg u) + w = z + g (ρ u) := by
      rw [hρv ⟨u, huI⟩]
      exact OnePoint.coe_injective h2
    rw [hℓe]
    have h4 := hexp (lg u)
    rw [h3] at h4
    exact (add_right_cancel (h4.trans (add_comm _ _))).symm
  have : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Ioc
  have hAc : ContinuousOn (fun u => ℓ (ρ u)) J := (hℓc.comp hρc).continuousOn
  have hBc : ContinuousOn (fun u => β (lg u)) J := hβ.comp_continuousOn hlgc
  have hutJ : (ut:ℝ) ∈ J := ⟨hut0, le_rfl⟩
  have hconst : ∀ u ∈ J, ℓ (ρ u) - β (lg u) = ℓ (ρ ut) - β (lg ut) := fun u hu =>
    N27_5.log_sub_const (fun a : J => ℓ (ρ a)) (fun a : J => β (lg a))
      hAc.domRestrict hBc.domRestrict (fun a => hD a a.2) ⟨u, hu⟩ ⟨ut, hutJ⟩
  have hNB : (𝓝[J] (0:ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, hJ, closure_Ioc hut0.ne]
    exact left_mem_Icc.2 hut0.le
  have hρ0 : ρ 0 = 0 := by
    have h := hρv ⟨0, by simp⟩
    rw [hPhi0] at h
    exact h
  have h1 : Tendsto (fun u => ℓ (ρ u)) (𝓝[J] 0) (𝓝 l0) := by
    have h := ((hℓc.comp hρc).tendsto 0).mono_left (nhdsWithin_le_nhds (s := J))
    rwa [show (ℓ ∘ ρ) 0 = l0 by simp only [Function.comp, hρ0, hℓ0]] at h
  have h2 : Tendsto lg (𝓝[J] 0) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun u : ℝ => u/(1-u)) (𝓝 0) (𝓝 (0/(1-0))) :=
        tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_pos hu.1 (sub_pos.2 (hu.2.trans_lt hut1))
  have h3 : ℓ (ρ ut) - β (lg ut) = 0 := by
    have h4 : Tendsto (fun u => ℓ (ρ u) - β (lg u)) (𝓝[J] 0) (𝓝 (l0 - l0)) :=
      h1.sub (hl0.comp h2)
    rw [sub_self] at h4
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h4
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hconst u hu).symm
  -- conclude at `r`
  obtain ⟨u, hur, -⟩ := hpre r hr
  have key : ∃ v ∈ J, ρ v = r := by
    rcases eq_or_lt_of_le hr.2 with h | h
    · exact ⟨ut, hutJ, by rw [hρv, hut, h]⟩
    refine ⟨u, ⟨?_, ?_⟩, by rw [hρv, hur]⟩
    · refine lt_of_le_of_ne u.2.1 fun h' => ?_
      have : u = ⟨0, by simp⟩ := Subtype.ext h'.symm
      rw [this, hPhi0] at hur
      exact h0.ne hur
    · by_contra hc
      have hle := Phi_mono R (show ut ≤ u from (not_le.1 hc).le)
      have : (Phi R ut : ℝ) ≤ Phi R u := hle
      rw [hut, hur] at this
      exact absurd (h.trans_le this) (lt_irrefl _)
  obtain ⟨v, hv, hvr⟩ := key
  refine ⟨lg v, ?_⟩
  have := hconst v hv
  rw [h3, sub_eq_zero, hvr] at this
  exact this.symm

end IGBlueprint.Lib.N34_4
