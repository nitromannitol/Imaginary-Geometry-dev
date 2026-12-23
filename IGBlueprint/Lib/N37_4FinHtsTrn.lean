import IGBlueprint.Lib.N37_4FinLawMeaD
import IGBlueprint.Lib.N37_4FinLawMeaE
import IGBlueprint.Lib.N29_7FinOld

/-!
# Node 37.4, heights at a tip: the turning of the transition between two times

`Edge.near_pos`: near a point of the interval the slopes of an edge map avoid the negative half line. `step_edge`: the transition between the
charts of two times is an edge map along the points which are drawn before the first time. `step_turn`: there the canonical arguments of
the two charts agree.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis Lam Lam_spec Tp Tp_ne Psi_diff Gm Gm_spec Psi_step Psi_step_int vis_Gm real_of_old arc Lam_old argOf_div argOf_principal arg_const eq_of_near_turn vis_of_pos convex_H)

variable {e : PlaneRay} {ψ : ℂ → ℂ} {J : Set ℝ} {x s : ℝ} {c : ℝ≥0} {τ : ℝ → ℝ}

theorem Edge.near_pos (E : Edge ψ J) (hx : x ∈ J) : ∃ r > 0, (∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → t ∈ J) ∧
    ∀ z ∈ ball (x : ℂ) r ∩ H, ∀ w ∈ ball (x : ℂ) r ∩ H, dslope ψ z w ∈ slitPlane := by
  obtain ⟨F, r, hr, hJ, hF, hFe, -, -⟩ := E.exists_ext hx
  obtain ⟨g, -, -, hg⟩ := E.exists_val
  obtain ⟨-, ⟨d, hd, hlim⟩, -⟩ := hg x hx
  have hxr := mem_ball_self (x := (x : ℂ)) hr
  have hNB := Lfa.neBot_real x
  have hd' : deriv F x = d := by
    have h1 := (((hF.analyticOnNhd isOpen_ball).deriv x hxr).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := H))
    refine tendsto_nhds_unique (h1.congr' ?_) hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxr)] with z h2 h3
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds ⟨h3, h2⟩] with w hw using hFe hw
  have hc : ContinuousAt (fun p : ℂ × ℂ => dslope F p.1 p.2) ((x : ℂ), (x : ℂ)) :=
    (N29_5Fin.continuousOn_dslope isOpen_ball hF).continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hxr, hxr⟩)
  have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((x : ℂ), (x : ℂ)), dslope F p.1 p.2 ∈ slitPlane :=
    hc.eventually (isOpen_slitPlane.mem_nhds (by simp only; rw [dslope_same, hd']; exact Complex.ofReal_mem_slitPlane.2 hd))
  obtain ⟨r', hr', hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨min r r', lt_min hr hr', fun t ht => hJ t (ball_subset_ball (min_le_left _ _) ht), fun z hz w hw => ?_⟩
  have a1 := ball_subset_ball (min_le_left r r') hz.1
  have a2 := ball_subset_ball (min_le_left r r') hw.1
  have a3 := hb (z, w) (by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_right r r') hz.1, ball_subset_ball (min_le_right r r') hw.1⟩)
  have a4 : dslope ψ z w = dslope F z w := by
    by_cases h : w = z
    · subst h
      rw [dslope_same, dslope_same]
      refine (Filter.EventuallyEq.deriv_eq ?_).symm
      filter_upwards [(isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds ⟨a2, hw.2⟩] with y hy using hFe hy
    · rw [dslope_of_ne _ h, dslope_of_ne _ h, slope_def_field, slope_def_field, hFe ⟨a1, hz.2⟩, hFe ⟨a2, hw.2⟩]
  rw [a4]; exact a3

/-- **The transition is real on the points of the earlier time.** -/
theorem step_edge (h : Fine e) (hJ : IsOpen J) (hJo : OrdConnected J)
    (hv : ∀ y ∈ J, Vis e (s + c) (y : ℂ) ∧ Psi e (s + c) (y : ℂ) = e.tipLog (τ y)) (hτ : ∀ y ∈ J, τ y ≤ s) : Edge (Gm e s c) J := by
  obtain ⟨hc, hd, -, hm, hi, -⟩ := Gm_spec h.gen s c
  refine ⟨hJ, hJo, hd, hi, hm, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hv y hy
  have h3 := real_of_old h (hτ y hy) (vis_Gm h.gen h1) (by rw [← Psi_step h.gen s c h1, h2, h.exp])
  have h4 := (hc (y : ℂ) (by simp)).tendsto.mono_left (nhdsWithin_mono (y : ℂ) (show H ⊆ {z : ℂ | 0 ≤ z.im} from fun z (hz : (0 : ℝ) < z.im) => hz.le))
  have h5 := (Complex.continuous_im.tendsto _).comp h4
  rwa [h3] at h5

/-- The boundary values of the transition. -/
theorem step_val (h : Fine e) (E : Edge (Gm e s c) J) : ∃ g : ℝ → ℝ, StrictMonoOn g J ∧ ContinuousOn g J ∧ ∀ y ∈ J, Gm e s c y = g y ∧
    Tendsto (Gm e s c) (𝓝[H] (y : ℂ)) (𝓝[H] (g y : ℂ)) := by
  obtain ⟨g, h1, h2, h3⟩ := E.exists_val
  refine ⟨g, h1, h2, fun y hy => ⟨?_, (h3 y hy).1⟩⟩
  have := Lfa.neBot_real y
  exact tendsto_nhds_unique (((Gm_spec h.gen s c).1 (y : ℂ) (by simp)).tendsto.mono_left
    (nhdsWithin_mono (y : ℂ) (show H ⊆ {z : ℂ | 0 ≤ z.im} from fun z (hz : (0 : ℝ) < z.im) => hz.le))) ((h3 y hy).1.mono_right nhdsWithin_le_nhds)

/-- **The canonical arguments agree at the points of the earlier time.** -/
theorem step_turn (h : Fine e) (hJ : IsOpen J) (hJo : OrdConnected J)
    (hv : ∀ y ∈ J, Vis e (s + c) (y : ℂ) ∧ Psi e (s + c) (y : ℂ) = e.tipLog (τ y)) (hτ : ∀ y ∈ J, τ y ≤ s) (hi : InjOn τ J) :
    ∀ y ∈ J, Tendsto (fun z => Lam e (s + c) (z, z) - Lam e s (Gm e s c z, Gm e s c z)) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  intro y hy
  have hg := h.gen
  have E := step_edge h hJ hJo hv hτ
  obtain ⟨g, gm, -, gv⟩ := step_val h E
  set G := Gm e s c with hG
  obtain ⟨r, hr, hrJ, hsl⟩ := E.near_pos hy
  have hGc := (Gm_spec hg s c).1
  have hHs : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z (hz : (0 : ℝ) < z.im) => hz.le
  have hL := Lam_spec hg (s + c)
  have hL' := Lam_spec hg s
  set S := ball (y : ℂ) r ∩ H with hS
  have hSc : IsPreconnected (S ×ˢ S) := (Edge.half_conn y r).prod (Edge.half_conn y r)
  have hX : ContinuousOn (fun p : ℂ × ℂ => Lam e (s + c) p - Lam e s (G p.1, G p.2)) (H ×ˢ H) := by
    refine (hL.cont.mono fun p hp => Or.inl hp).sub (hL'.cont.comp ?_ fun p hp => Or.inl ⟨E.maps hp.1, E.maps hp.2⟩)
    exact (E.diff.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk (E.diff.continuousOn.comp continuousOn_snd fun p hp => hp.2)
  have hY : ContinuousOn (fun p : ℂ × ℂ => (dslope G p.1 p.2).arg) (S ×ˢ S) := fun p hp =>
    ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => dslope G p.1 p.2) (Complex.continuousAt_arg (hsl p.1 hp.1 p.2 hp.2))
      ((N29_5Fin.continuousOn_dslope QuantumZipper.isOpen_H E.diff p ⟨hp.1.2, hp.2.2⟩).mono (prod_mono inter_subset_right inter_subset_right))
  have hAX : ∀ p ∈ H ×ˢ H, ArgOf (Lam e (s + c) p - Lam e s (G p.1, G p.2)) (dslope G p.1 p.2) := fun p hp => by
    have a1 := hL.arg p (Or.inl hp)
    have a2 := hL'.arg (G p.1, G p.2) (Or.inl ⟨E.maps hp.1, E.maps hp.2⟩)
    have a3 := argOf_div a1 a2
    convert a3 using 1
    simp only
    rw [eq_div_iff a2.1]
    by_cases hp' : p.2 = p.1
    · rw [hp', dslope_same, dslope_same, dslope_same]
      have b1 : HasDerivAt G (deriv G p.1) p.1 := (E.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hp.1)).hasDerivAt
      have b2 : HasDerivAt (Psi e s) (deriv (Psi e s) (G p.1)) (G p.1) :=
        ((Psi_diff hg s).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (E.maps hp.1))).hasDerivAt
      have b0 : Psi e (s + c) =ᶠ[𝓝 p.1] Psi e s ∘ G := by
        filter_upwards [QuantumZipper.isOpen_H.mem_nhds hp.1] with w hw using Psi_step_int hg s c hw
      have b3 := (b2.comp p.1 b1).congr_of_eventuallyEq b0
      rw [b3.deriv]; ring
    · have b1 : G p.2 ≠ G p.1 := fun h0 => hp' (E.inj hp.2 hp.1 h0)
      rw [dslope_of_ne _ hp', dslope_of_ne _ hp', dslope_of_ne _ b1, slope_def_field, slope_def_field, slope_def_field,
        Psi_step_int hg s c hp.1, Psi_step_int hg s c hp.2]
      have b2 := sub_ne_zero.2 b1
      have b3 := sub_ne_zero.2 hp'
      rw [← hG]
      field_simp
  obtain ⟨j, hj⟩ := arg_const hSc (hX.mono (prod_mono inter_subset_right inter_subset_right)) hY
    (fun p hp => hAX p ⟨hp.1.2, hp.2.2⟩) (fun p hp => argOf_principal (slitPlane_ne_zero (hsl p.1 hp.1 p.2 hp.2)))
  -- two points of the interval
  have hpr : ∀ t : ℝ, |t - y| < r → (t : ℂ) ∈ ball (y : ℂ) r := fun t ht => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact ht
  have hj0 : (j : ℝ) * (2 * π) = 0 := by
    have hb2 := hpr (y + r / 2) (by rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
    have hy1 := hrJ _ (hpr y (by simpa using hr))
    have hy2 := hrJ _ hb2
    -- the value at a pair
    have key : ∀ a ∈ J, ∀ b ∈ J, (a : ℂ) ∈ ball (y : ℂ) r → (b : ℂ) ∈ ball (y : ℂ) r → a ≠ b → τ a < τ b → (j : ℝ) * (2 * π) = 0 := by
      intro a ha b hb har hbr hne hlt
      obtain ⟨va, pa⟩ := hv a ha
      obtain ⟨vb, pb⟩ := hv b hb
      have ga := (gv a ha).1
      have gb := (gv b hb).1
      have wa := vis_Gm hg va
      have wb := vis_Gm hg vb
      have qa := (Psi_step hg s c va).symm.trans pa
      have qb := (Psi_step hg s c vb).symm.trans pb
      have hnt : e.tipLog (τ a) ≠ e.tipLog (τ b) := fun h0 => hlt.ne (h.line.inj h0)
      have l1 := Lam_old h hlt ((hτ b hb).trans (by simp)) va vb pa pb
      have l2 := Lam_old h hlt (hτ b hb) wa wb qa qb
      have hsame : ((b : ℂ) - a).arg = (Gm e s c b - Gm e s c a).arg := by
        rw [← hG, ga, gb, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
        rcases lt_or_gt_of_ne hne with h1 | h1
        · rw [Complex.arg_ofReal_of_nonneg (sub_pos.2 h1).le, Complex.arg_ofReal_of_nonneg (sub_pos.2 (gm ha hb h1)).le]
        · rw [Complex.arg_ofReal_of_neg (sub_neg.2 h1), Complex.arg_ofReal_of_neg (sub_neg.2 (gm hb ha h1))]
      have hTp : ((a : ℂ), (b : ℂ)) ∈ Tp e (s + c) := Or.inr ⟨va, vb, by simp only; rwa [pa, pb]⟩
      have hTp' : (G a, G b) ∈ Tp e s := Or.inr ⟨wa, wb, by simp only; rwa [hG, qa, qb]⟩
      have := Lfa.neBot_real a
      have := Lfa.neBot_real b
      have tG : ∀ t : ℝ, Tendsto G (𝓝[H] (t : ℂ)) (𝓝 (G t)) := fun t => (hGc (t : ℂ) (by simp)).tendsto.mono_left (nhdsWithin_mono _ hHs)
      have hmem : ∀ᶠ p : ℂ × ℂ in 𝓝[H] (a : ℂ) ×ˢ 𝓝[H] (b : ℂ), p ∈ S ×ˢ S := prod_mem_prod
        (inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds har)) self_mem_nhdsWithin)
        (inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hbr)) self_mem_nhdsWithin)
      have t1 : Tendsto (fun p : ℂ × ℂ => Lam e (s + c) p - Lam e s (G p.1, G p.2)) (𝓝[H] (a : ℂ) ×ˢ 𝓝[H] (b : ℂ)) (𝓝 0) := by
        have u1 : Tendsto (fun p : ℂ × ℂ => Lam e (s + c) p) (𝓝[H] (a : ℂ) ×ˢ 𝓝[H] (b : ℂ)) (𝓝 (Lam e (s + c) ((a : ℂ), (b : ℂ)))) := by
          refine (hL.cont _ hTp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [hmem] with p hp using Or.inl ⟨hp.1.2, hp.2.2⟩⟩)
          rw [nhds_prod_eq]; exact (tendsto_id.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds))
        have u2 : Tendsto (fun p : ℂ × ℂ => Lam e s (G p.1, G p.2)) (𝓝[H] (a : ℂ) ×ˢ 𝓝[H] (b : ℂ)) (𝓝 (Lam e s (G a, G b))) := by
          refine (hL'.cont _ hTp').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, by
            filter_upwards [hmem] with p hp using Or.inl ⟨E.maps hp.1.2, E.maps hp.2.2⟩⟩)
          rw [nhds_prod_eq]; exact (tG a).prodMap (tG b)
        have u3 := u1.sub u2
        rwa [l1, hG, l2, hsame, sub_self] at u3
      obtain ⟨dv, hdv, hdvs⟩ : ∃ d : ℝ, 0 < d ∧ Tendsto (fun p : ℂ × ℂ => dslope G p.1 p.2) (𝓝[H] (a : ℂ) ×ˢ 𝓝[H] (b : ℂ)) (𝓝 (d : ℂ)) := by
        refine ⟨(g b - g a) / (b - a), ?_, ?_⟩
        · rcases lt_or_gt_of_ne hne with h1 | h1
          · exact div_pos (sub_pos.2 (gm ha hb h1)) (sub_pos.2 h1)
          · exact div_pos_of_neg_of_neg (sub_neg.2 (gm hb ha h1)) (sub_neg.2 h1)
        · have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne.symm)
          have i1 : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝[H] (a : ℂ) ×ˢ 𝓝[H] (b : ℂ)) (𝓝 (a : ℂ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
          have i2 : Tendsto (fun p : ℂ × ℂ => p.2) (𝓝[H] (a : ℂ) ×ˢ 𝓝[H] (b : ℂ)) (𝓝 (b : ℂ)) := tendsto_snd.mono_right nhdsWithin_le_nhds
          have i3 := (((tG b).comp tendsto_snd).sub ((tG a).comp tendsto_fst)).div (i2.sub i1) hba
          have e1 : (G b - G a) / ((b : ℂ) - a) = (((g b - g a) / (b - a) : ℝ) : ℂ) := by rw [ga, gb]; push_cast; ring
          rw [e1] at i3
          refine i3.congr' ?_
          filter_upwards [(i2.sub i1).eventually (isOpen_ne.mem_nhds hba)] with p hp
          rw [dslope_of_ne _ (sub_ne_zero.1 hp), slope_def_field]; rfl
      have t2 : Tendsto (fun p : ℂ × ℂ => (dslope G p.1 p.2).arg) (𝓝[H] (a : ℂ) ×ˢ 𝓝[H] (b : ℂ)) (𝓝 0) := by
        have := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 hdv)).tendsto.comp hdvs
        rwa [Complex.arg_ofReal_of_nonneg hdv.le] at this
      have t3 := t1.congr' (by filter_upwards [hmem] with p hp using hj p hp)
      have t4 := t2.add_const ((j : ℝ) * (2 * π))
      rw [zero_add] at t4
      exact tendsto_nhds_unique t4 t3
    have hne : y ≠ y + r / 2 := by linarith [half_pos hr]
    rcases lt_or_gt_of_ne (fun h0 => hne (hi hy1 hy2 h0)) with h1 | h1
    · exact key _ hy1 _ hy2 (mem_ball_self hr) hb2 hne h1
    · exact key _ hy2 _ hy1 hb2 (mem_ball_self hr) hne.symm h1
  -- the diagonal
  obtain ⟨g', -, -, hg'⟩ := E.exists_val
  obtain ⟨-, ⟨d, hd, hlim⟩, -⟩ := hg' y hy
  have t1 := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 hd)).tendsto.comp hlim
  rw [Complex.arg_ofReal_of_nonneg hd.le] at t1
  refine t1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y : ℂ) hr)] with z hz hz'
  have := hj (z, z) ⟨⟨hz', hz⟩, ⟨hz', hz⟩⟩
  simp only [hj0, add_zero, dslope_same] at this
  exact this.symm

end IGBlueprint.Lib.N37_4Fin
