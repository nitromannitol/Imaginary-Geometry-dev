import IGBlueprint.Lib.N63_1FinOsh

/-!
# Node 63.1: the walk along the old shore

`old_walk`: the outward map on the old shore of the side `s` goes along the arm of the side `s`, from the entry of the lower disk, and never back.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open Function (invFunOn invFunOn_mem invFunOn_eq)
open IGBlueprint.Lib.N28_4Fin (Nice pathX)
open IGBlueprint.Lib.N24_5Ray (sig sig_pos sig_lt_one sig_mem sig_strictMono log_sig)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero lineArc_one lineArc_mid)

local notation "I" => unitInterval

variable {d : Host} {s : Side} {E : Side → PlaneRay}

theorem old_walk (S : N50_2Fin.Site d) (R : resolved d) (hE : Ry d E) (s : Side) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ I ∧ MonotoneOn σ I ∧ MapsTo σ I (Ioo 0 1) ∧ σ 0 < σ 1 ∧ Lam d s (σ 0) = d.V.entry ∧
      ∀ r ∈ I, outD d ((olS (depth d) s).run r) = pathX (N28_4Fin.pos (E s) d.u) d.u (σ r) := by
  have he := depths R
  have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨o1, o2, o3, o4⟩ := olS_ok he s
  obtain ⟨T, hTm, hT⟩ := v_log S hE s
  have hI := phi_inc S R
  have hv := S.walls.1.1
  have hL := lam_cont hE s
  have hLi := lam_inj hE s
  have hinv : ContinuousOn (invFunOn (Lam d s) I) (Lam d s '' I) := N62_6Fin.cont_invFunOn isCompact_Icc hL hLi
  have k2 : ∀ y ∈ I, invFunOn (Lam d s) I (Lam d s y) = y := fun y hy =>
    hLi (invFunOn_mem ⟨y, hy, rfl⟩) hy (invFunOn_eq (⟨y, hy, rfl⟩ : ∃ a ∈ I, Lam d s a = Lam d s y))
  have sI : ∀ x, sig x ∈ I := fun x => ⟨(sig_pos x).le, (sig_lt_one x).le⟩
  set c := olS (depth d) s with hc
  have hcm : ∀ r ∈ I, c.run r ∈ closure half := fun r hr => o4 ⟨r, hr, rfl⟩
  set ζ : ℝ → Sph := fun r => d.V.chart (Phi d (c.run r)) with hζ
  have ζc : ContinuousOn ζ I := hv.2.2.1.comp (hI.cont.comp (N17_2Window.continuous_run c).continuousOn hcm) fun r hr => hI.maps (hcm r hr)
  -- inside, the walk is on the wall
  have hin : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ x p : ℝ, realPt x = c.run r ∧ (∀ᶠ x' in 𝓝 x, Phi d (realPt x') ∈ range realPt) ∧ Phi d (c.run r) = realPt p ∧ p ∈ s.ray ∧
      ζ r = Lam d s (sig (T p)) := fun r hr => by
    obtain ⟨x, h1, h2, h3⟩ := old_real he (show c.run r ∈ (olS (depth d) s).openTrace from ⟨r, hr, rfl⟩)
    obtain ⟨p, h4, h5⟩ := phi_old S he h2 h3
    refine ⟨x, p, h1, ?_, by rw [← h1]; exact h4, h5, by show d.V.chart (Phi d (c.run r)) = _; rw [← h1, h4]; exact hT p h5⟩
    have c1 : Continuous fun x' : ℝ => s.sign * x' := continuous_const.mul continuous_id
    by_cases hf : ft (depth d) s = pole
    · filter_upwards [(isOpen_lt continuous_const c1).mem_nhds h2] with x' hx'
      obtain ⟨p', h6, -⟩ := phi_old S he hx' (fun h => absurd hf h)
      exact ⟨p', h6.symm⟩
    · filter_upwards [(isOpen_lt continuous_const c1).mem_nhds h2, (isOpen_lt c1 continuous_const).mem_nhds (h3 hf)] with x' hx' hx''
      obtain ⟨p', h6, -⟩ := phi_old S he hx' (fun _ => hx'')
      exact ⟨p', h6.symm⟩
  have hmap : MapsTo ζ I (Lam d s '' I) := by
    have h1 : closure (Ioo (0 : ℝ) 1) = I := closure_Ioo zero_ne_one
    have h2 : IsClosed (Lam d s '' I) := (isCompact_Icc.image_of_continuousOn hL).isClosed
    rw [← h1] at ζc ⊢
    intro r hr
    refine closure_minimal ?_ (h1 ▸ h2) (ζc.image_closure ⟨r, hr, rfl⟩)
    rintro _ ⟨r', hr', rfl⟩
    obtain ⟨x, p, -, -, -, -, h7⟩ := hin r' hr'
    exact ⟨sig (T p), h1 ▸ sI _, h7.symm⟩
  set σ : ℝ → ℝ := fun r => invFunOn (Lam d s) I (ζ r) with hσ
  have σc : ContinuousOn σ I := hinv.comp ζc hmap
  have σI : ∀ r ∈ I, σ r ∈ I := fun r hr => invFunOn_mem (hmap hr)
  have σe : ∀ r ∈ I, Lam d s (σ r) = ζ r := fun r hr => invFunOn_eq (hmap hr)
  have σp : ∀ {r p}, ζ r = Lam d s (sig (T p)) → σ r = sig (T p) := fun {r p} h => by
    show invFunOn (Lam d s) I (ζ r) = _; rw [h]; exact k2 _ (sI _)
  have ζ0 : ζ 0 = d.V.entry := by
    show d.V.chart (Phi d c.start) = _
    rw [o2, phi_zero R]; rfl
  have σ0 : Lam d s (σ 0) = d.V.entry := (σe 0 z0).trans ζ0
  -- the walls start at the entry
  have low : ∀ p ∈ s.ray, σ 0 < sig (T p) := by
    have h1 : Tendsto (fun t : ℝ => d.V.chart (realPt (s.sign * t))) (𝓝[>] 0) (𝓝 (Lam d s (σ 0))) := by
      have h2 : ContinuousOn (fun t : ℝ => d.V.chart (realPt (s.sign * t))) univ :=
        hv.2.2.1.comp ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).continuousOn) fun t _ =>
          N7_3Fin.realPt_mem _
      have h3 := (continuousOn_univ.1 h2).tendsto 0
      have h4 : d.V.chart (realPt (s.sign * 0)) = Lam d s (σ 0) := by rw [σ0, mul_zero]; rfl
      rw [h4] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h5 : Tendsto (fun t : ℝ => sig (T (s.sign * t))) (𝓝[>] 0) (𝓝 (σ 0)) := by
      have h6 : Tendsto (invFunOn (Lam d s) I) (𝓝[Lam d s '' I] (Lam d s (σ 0))) (𝓝 (σ 0)) := by
        have := hinv _ ⟨σ 0, σI 0 z0, rfl⟩
        rwa [ContinuousWithinAt, k2 _ (σI 0 z0)] at this
      refine (h6.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)).congr' ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ⟨_, sI _, (hT _ (sgn_ray ht)).symm⟩
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show invFunOn (Lam d s) I (d.V.chart (realPt (s.sign * t))) = _
        rw [hT _ (sgn_ray ht)]; exact k2 _ (sI _)
    intro p hp
    have hp : 0 < s.sign * p := hp
    have h7 : σ 0 ≤ sig (T (s.sign * (s.sign * p / 2))) := by
      refine le_of_tendsto h5 ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hp)] with t ht
      exact (sig_strictMono (sgn_lt hTm ht.1 ht.2)).le
    refine h7.trans_lt (sig_strictMono ?_)
    have h8 := sgn_lt hTm (half_pos hp) (half_lt_self hp)
    rwa [sgn_eq] at h8
  -- no return
  have inj : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ r' ∈ Ioo (0 : ℝ) 1, σ r = σ r' → r = r' := fun r hr r' hr' e => by
    obtain ⟨x, p, a1, a2, a3, a4, a5⟩ := hin r hr
    obtain ⟨x', p', b1, b2, b3, b4, b5⟩ := hin r' hr'
    rw [σp a5, σp b5] at e
    have h1 := sig_strictMono.injective e
    have h2 : p = p' := hTm.injOn a4 b4 (congrArg (s.sign * ·) h1)
    have h3 : c.run r = c.run r' := by
      by_contra hne
      refine hI.sep b2 (hcm r ⟨hr.1.le, hr.2.le⟩) (by rw [b1]; exact hne) ?_
      rw [b1, a3, b3, h2]
    exact o1 ⟨hr.1.le, hr.2.le⟩ ⟨hr'.1.le, hr'.2.le⟩ h3
  have gt : ∀ r ∈ Ioo (0 : ℝ) 1, σ 0 < σ r := fun r hr => by
    obtain ⟨x, p, -, -, -, a4, a5⟩ := hin r hr
    rw [σp a5]; exact low p a4
  have str : ∀ a b, 0 ≤ a → a < b → b < 1 → σ a < σ b := fun a b ha hab hb => by
    have hb0 : 0 < b := ha.trans_lt hab
    have h1 : InjOn σ (Icc 0 b) := fun x hx y hy e => by
      rcases hx.1.eq_or_lt with rfl | hx0 <;> rcases hy.1.eq_or_lt with h5 | h5
      · exact h5
      · exact absurd e (gt y ⟨h5, hy.2.trans_lt hb⟩).ne
      · subst h5; exact absurd e.symm (gt x ⟨hx0, hx.2.trans_lt hb⟩).ne
      · exact inj x ⟨hx0, hx.2.trans_lt hb⟩ y ⟨h5, hy.2.trans_lt hb⟩ e
    rcases (σc.mono (Icc_subset_Icc_right hb.le)).strictMonoOn_of_injOn_Icc' hb0.le h1 with h | h
    · exact h ⟨ha, hab.le⟩ ⟨hb0.le, le_rfl⟩ hab
    · exact absurd (h ⟨le_rfl, hb0.le⟩ ⟨hb0.le, le_rfl⟩ hb0) (not_lt.2 (gt b ⟨hb0, hb⟩).le)
  have mon : MonotoneOn σ I := fun a ha b hb hab => by
    rcases hab.eq_or_lt with rfl | h
    · exact le_rfl
    rcases hb.2.eq_or_lt with rfl | h'
    · have h2 : Tendsto σ (𝓝[Ioo a 1] 1) (𝓝 (σ 1)) := (σc 1 z1).mono fun x hx => ⟨ha.1.trans hx.1.le, hx.2.le⟩
      have : (𝓝[Ioo a 1] (1 : ℝ)).NeBot := right_nhdsWithin_Ioo_neBot h
      refine ge_of_tendsto h2 ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (str a x ha.1 hx.1 hx.2).le
    · exact (str a b ha.1 h h').le
  refine ⟨σ, σc, mon, fun r hr => ?_, (gt (1 / 2) ⟨by norm_num, by norm_num⟩).trans_le (mon ⟨by norm_num, by norm_num⟩ z1 (by norm_num)), σ0, fun r hr => ?_⟩
  · have h1 := (N48_4Fin.lens_point hv S.cpt (hI.maps (hcm r hr))).1
    have h2 : pt (lineArc (Wl d s).pos (σ r)) = pt (N29_5Fin.pk (unpack (d.V.chart (Phi d (c.run r))))) := (σe r hr).trans h1.symm
    exact N29_5Fin.mem_Ioo_of_Diam (σI r hr) (by rw [OnePoint.coe_injective h2]; exact N29_5Fin.pk_mem _)
  · rw [← lam_proj hE s (σI r hr), σe r hr]; rfl

end IGBlueprint.Lib.N63_1Fin
