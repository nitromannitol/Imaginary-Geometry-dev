import IGBlueprint.Lib.N11_4TrimFirstSep
import IGBlueprint.Lib.N11_4TrimLanding
import IGBlueprint.Lib.N11_4TrimFar
import IGBlueprint.Lib.N11_4TrimFarFlank
import IGBlueprint.Lib.N17_2Step

/-! The side of the tip of `far_beyond`: from a point of the cut set short of the far window, a closed connected part
of the cut set which holds the launch point and misses the far cap. -/

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The two ends have disjoint neighbourhoods. -/
theorem near_ends_disjoint {e e' : End} (h : e ≠ e') {a b : ℝ} (hab : 0 ≤ a + b) {z : Sph}
    (h₀ : z ∈ e.near a) (h₁ : z ∈ e'.near b) : False := by
  have key : ∀ a b : ℝ, 0 ≤ a + b → ∀ z : Sph, z ∈ End.bottom.near a → z ∈ End.top.near b → False := by
    intro a b hab z h₀ h₁
    have h₀' : low (-a) z := h₀
    have h₁' : low (-b) (exchange z) := h₁
    have x0 : exchange (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      have h' : invert (pt 0) = pole := if_pos rfl
      rw [h']; rfl
    rcases h₀' with rfl | ⟨hp, hl⟩
    · rw [x0] at h₁'
      rcases h₁' with k | ⟨k, -⟩
      · exact pt_ne_pole 0 k.symm
      · exact k rfl
    · induction z using OnePoint.rec with
      | infty => exact hp rfl
      | coe w =>
        change pt w ≠ pole at hp
        change level (pt w) < -a at hl
        change low (-b) (exchange (pt w)) at h₁'
        by_cases hw : w = 0
        · subst hw
          rw [x0] at h₁'
          rcases h₁' with k | ⟨k, -⟩
          · exact pt_ne_pole 0 k.symm
          · exact k rfl
        have hx : exchange (pt w) = pt (-w⁻¹) := by
          rw [N17_2Raw.exchange_pt hw]
          congr 1
          push_cast
          ring
        rw [hx] at h₁'
        have lw : ∀ u : ℂ, level (pt u) = Real.log ‖u‖ := fun _ => rfl
        rcases h₁' with k | ⟨-, k⟩
        · exact neg_ne_zero.2 (inv_ne_zero hw) (OnePoint.coe_injective k)
        · rw [lw, norm_neg, norm_inv, Real.log_inv] at k
          rw [lw] at hl
          linarith
  cases e <;> cases e'
  · exact h rfl
  · exact key a b hab z h₀ h₁
  · exact key b a (by linarith) z h₁ h₀
  · exact h rfl

/-- A simple half chord whose part near one end lies on a real ray: a point of it near that end is joined to
that end without going far from it. -/
theorem arc_near_of_ray {c : Curve} (hc : c.Simple) (hh : halfChord c) (e : End) (t : Side) {H d d' : ℝ}
    (hHd : H < d') (hdd : d' < d) (hsub : c.trace ∩ e.near H ⊆ closure t.physicalRay) {p : Sph}
    (hp : p ∈ c.trace) (hpd : p ∈ e.near d) :
    p ∈ connectedComponentIn (c.trace ∩ closure (e.near d')) (e.turn (pt 0)) := by
  obtain ⟨has, hrun0, -⟩ := outward_facts hc hh e
  set a := e.outward c with ha
  have atr : a.trace = c.trace := by
    rw [ha]
    unfold End.outward
    split_ifs
    · rfl
    · exact N14_1.trace_rev_eq c
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ z ∈ closure t.physicalRay, ∀ y : ℂ, e.turn z = pt y →
      y.im = 0 ∧ 0 ≤ σ * y.re := by
    have ts : t.sign ≠ 0 := by cases t <;> norm_num [Side.sign]
    obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x : ℝ, 0 < t.sign * x →
        ∃ x' : ℝ, e.turn (pt x) = pt x' ∧ 0 ≤ σ * x' := by
      cases e
      · exact ⟨t.sign, ts, fun x hx => ⟨x, rfl, hx.le⟩⟩
      · refine ⟨-t.sign, neg_ne_zero.2 ts, fun x hx => ⟨-x⁻¹, ?_, ?_⟩⟩
        · have hx0 : (x : ℂ) ≠ 0 := by
            have : x ≠ 0 := by
              rintro rfl
              simp at hx
            exact_mod_cast this
          show exchange (pt x) = _
          rw [N17_2Raw.exchange_pt hx0]
          congr 1
          push_cast
          ring
        · have hx0 : x ≠ 0 := by
            rintro rfl
            simp at hx
          have e1 : -t.sign * -x⁻¹ = (t.sign * x) * (x⁻¹ * x⁻¹) := by field_simp
          rw [e1]
          exact mul_nonneg hx.le (mul_self_nonneg _)
    refine ⟨σ, hσ0, ?_⟩
    set F : Set ℂ := {y : ℂ | y.im = 0 ∧ 0 ≤ σ * y.re} with hF
    have Fc : IsClosed F := (isClosed_eq continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul continuous_re))
    have Gc : IsClosed (pt '' F ∪ {pole}) := by
      have : (pt '' F ∪ {pole})ᶜ = pt '' Fᶜ := by
        ext z
        induction z using OnePoint.rec with
        | infty =>
          constructor
          · intro k
            exact absurd (Or.inr rfl) k
          · rintro ⟨y, -, k⟩
            exact absurd k (pt_ne_pole y)
        | coe w =>
          constructor
          · intro k
            exact ⟨w, fun hw => k (Or.inl ⟨w, hw, rfl⟩), rfl⟩
          · rintro ⟨y, hy, k⟩ (⟨y', hy', k'⟩ | k')
            · have e1 : y' = w := OnePoint.coe_injective k'
              have e2 : y = w := OnePoint.coe_injective k
              rw [e2] at hy
              rw [e1] at hy'
              exact hy hy'
            · exact pt_ne_pole w k'
      rw [← isOpen_compl_iff, this]
      exact OnePoint.isOpen_image_coe.2 Fc.isOpen_compl
    have hmaps : closure t.physicalRay ⊆ e.turn ⁻¹' (pt '' F ∪ {pole}) := by
      refine closure_minimal ?_ (Gc.preimage (continuous_turn e))
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', h1, h2⟩ := hσ x hx
      refine Or.inl ⟨(x' : ℂ), ⟨by simp, by simpa using h2⟩, h1.symm⟩
    intro z hz y hy
    rcases hmaps hz with ⟨y', hy', k⟩ | k
    · have : y' = y := OnePoint.coe_injective (k.trans hy)
      exact this ▸ hy'
    · exact absurd (hy.symm.trans k) (pt_ne_pole y)
  set b : ℝ → Sph := fun u => e.turn (a.run u) with hb
  have bc : Continuous b := (continuous_turn e).comp (N17_2Window.continuous_run a)
  have b0 : b 0 = pt 0 := hrun0
  rw [← atr] at hp
  obtain ⟨v, hv, hav⟩ := hp
  set R' : ℝ := Real.exp (-d') with hR'
  have R0 : 0 < R' := Real.exp_pos _
  have small : ∀ (z : Sph) (k : ℝ), ∀ y : ℂ, e.turn z = pt y → ‖y‖ < Real.exp (-k) → z ∈ e.near k := by
    intro z k y hz hy
    show low (-k) (e.turn z)
    rw [hz]
    by_cases hy0 : y = 0
    · exact Or.inl (by rw [hy0])
    refine Or.inr ⟨pt_ne_pole y, ?_⟩
    show Real.log ‖y‖ < -k
    exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hy0)).2 hy
  obtain ⟨w, hbv, hw⟩ : ∃ w : ℂ, b v = pt w ∧ ‖w‖ < R' := by
    have h1 : low (-d) (b v) := by
      show low (-d) (e.turn (a.run v))
      rw [hav]
      exact hpd
    rcases h1 with k | ⟨k1, k2⟩
    · exact ⟨0, k, by rw [norm_zero]; exact R0⟩
    · obtain ⟨w, hw⟩ : ∃ w : ℂ, b v = pt w := by
        obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 k1
        exact ⟨w, hw.symm⟩
      refine ⟨w, hw, ?_⟩
      by_cases hw0 : w = 0
      · rw [hw0, norm_zero]; exact R0
      rw [hw] at k2
      change Real.log ‖w‖ < -d at k2
      have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw0)).1 k2
      exact this.trans (Real.exp_lt_exp.2 (by linarith))
  have RH : R' < Real.exp (-H) := Real.exp_lt_exp.2 (by linarith)
  have ray : ∀ u ∈ unitInterval, ∀ y : ℂ, b u = pt y → ‖y‖ < Real.exp (-H) → y.im = 0 ∧ 0 ≤ σ * y.re := by
    intro u hu y hy hyn
    refine hσ (a.run u) (hsub ⟨atr ▸ ⟨u, hu, rfl⟩, small _ _ y hy hyn⟩) y hy
  have inside : ∀ u ∈ Icc 0 v, b u ∈ pt '' ball (0 : ℂ) R' := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u0, hu0, hout⟩ := hcon
    set S : Set ℝ := Icc 0 v ∩ b ⁻¹' (pt '' ball (0 : ℂ) R')ᶜ with hS
    have Sc : IsClosed S := isClosed_Icc.inter
      ((OnePoint.isOpen_image_coe.2 isOpen_ball).isClosed_compl.preimage bc)
    have Sb : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
    have hu1 : sInf S ∈ S := Sc.csInf_mem ⟨u0, hu0, hout⟩ Sb
    set u1 := sInf S with hu1d
    have u1p : 0 < u1 := by
      refine lt_of_le_of_ne hu1.1.1 fun k => hu1.2 ?_
      rw [← k, b0]
      exact ⟨0, mem_ball_self R0, rfl⟩
    have Kc : IsClosed (pt '' closedBall (0 : ℂ) R') :=
      ((isCompact_closedBall (0 : ℂ) R').image OnePoint.continuous_coe).isClosed
    have before : ∀ u ∈ Icc 0 u1, b u ∈ pt '' closedBall (0 : ℂ) R' := by
      have h1 : Ico 0 u1 ⊆ b ⁻¹' (pt '' closedBall (0 : ℂ) R') := by
        intro u hu
        have h2 : b u ∈ pt '' ball (0 : ℂ) R' := by
          by_contra k
          exact not_le.2 hu.2 (csInf_le Sb ⟨⟨hu.1, hu.2.le.trans hu1.1.2⟩, k⟩)
        exact image_mono ball_subset_closedBall h2
      have h3 := closure_minimal h1 (Kc.preimage bc)
      rwa [closure_Ico u1p.ne] at h3
    have val : ∀ u ∈ Icc 0 u1, ∃ y : ℂ, b u = pt y ∧ ‖y‖ ≤ R' := by
      intro u hu
      obtain ⟨y, hy, k⟩ := before u hu
      exact ⟨y, k.symm, mem_closedBall_zero_iff.1 hy⟩
    set g : ℝ → ℝ := fun u => ‖value (b u)‖ with hg
    have gc : ContinuousOn g (Icc 0 u1) := by
      intro u hu
      obtain ⟨y, hy, -⟩ := val u hu
      have h1 : ContinuousAt value (b u) := by
        rw [hy]
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact (h1.comp bc.continuousAt).norm.continuousWithinAt
    have g0 : g 0 = 0 := by
      show ‖value (b 0)‖ = 0
      rw [b0]
      exact norm_zero
    have g1 : g u1 = R' := by
      obtain ⟨y, hy, hyn⟩ := val u1 ⟨u1p.le, le_rfl⟩
      have h1 : g u1 = ‖y‖ := by
        show ‖value (b u1)‖ = ‖y‖
        rw [hy]; rfl
      rw [h1]
      refine le_antisymm hyn (le_of_not_gt fun k => hu1.2 ?_)
      exact ⟨y, mem_ball_zero_iff.2 k, hy.symm⟩
    obtain ⟨u2, hu2, hg2⟩ : ‖w‖ ∈ g '' Icc 0 u1 := by
      refine intermediate_value_Icc u1p.le gc ?_
      rw [g0, g1]
      exact ⟨norm_nonneg _, hw.le⟩
    obtain ⟨y2, hy2, hy2n⟩ := val u2 hu2
    have hn2 : ‖y2‖ = ‖w‖ := by
      rw [← hg2]
      show ‖y2‖ = ‖value (b u2)‖
      rw [hy2]; rfl
    have u2I : u2 ∈ unitInterval := ⟨hu2.1, hu2.2.trans (hu1.1.2.trans hv.2)⟩
    have r2 := ray u2 u2I y2 hy2 (hy2n.trans_lt RH)
    have rv := ray v hv w hbv (hw.trans RH)
    have realn : ∀ y : ℂ, y.im = 0 → ‖y‖ = |y.re| := by
      intro y hy
      have : y = (y.re : ℂ) := Complex.ext (by simp) (by simpa using hy)
      conv_lhs => rw [this]
      exact Complex.norm_real _
    have hre : y2.re = w.re := by
      have h1 : |y2.re| = |w.re| := by rw [← realn _ r2.1, ← realn _ rv.1]; exact hn2
      rcases abs_eq_abs.1 h1 with h | h
      · exact h
      have h2 : 0 ≤ σ * -w.re := h ▸ r2.2
      have h3 : σ * w.re = 0 := le_antisymm (by nlinarith) rv.2
      have h4 : w.re = 0 := (mul_eq_zero.1 h3).resolve_left hσ0
      rw [h, h4, neg_zero]
    have hyw : y2 = w := Complex.ext hre (by rw [r2.1, rv.1])
    have hbb : b u2 = b v := by rw [hy2, hbv, hyw]
    have haa : a.run u2 = a.run v := by
      have := congrArg e.turn hbb
      simpa only [hb, turn_turn_end] using this
    have huv : u2 = v := has u2I hv haa
    have h1v : u1 = v := le_antisymm hu1.1.2 (huv ▸ hu2.2)
    rw [h1v] at g1
    have : g v = ‖w‖ := by
      show ‖value (b v)‖ = ‖w‖
      rw [hbv]; rfl
    exact hw.ne (this.symm.trans g1)
  set C : Set Sph := a.run '' Icc 0 v with hC
  have hCp : IsPreconnected C := isPreconnected_Icc.image _ (N17_2Window.continuous_run a).continuousOn
  have h0 : e.turn (pt 0) ∈ C := by
    refine ⟨0, ⟨le_rfl, hv.1⟩, ?_⟩
    rw [← hrun0, turn_turn_end]
  have hpC : p ∈ C := ⟨v, ⟨hv.1, le_rfl⟩, hav⟩
  have hCsub : C ⊆ c.trace ∩ closure (e.near d') := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨atr ▸ ⟨u, ⟨hu.1, hu.2.trans hv.2⟩, rfl⟩, subset_closure ?_⟩
    obtain ⟨y, hy, k⟩ := inside u hu
    exact small _ _ y k.symm (mem_ball_zero_iff.1 hy)
  exact hCp.subset_connectedComponentIn h0 hCsub hpC

variable {J₀ J₁ J : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
  {x₀ : MidChord} {R : MidRec → Curve} {Φ : MidRec → SphereMap} {x : MidChord}

/-- `flank_cap` without the point being off the real line. -/
theorem flank_cap_all (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (t : Side) {p : Sph} (hp : p ∈ (x.c t).trace)
    (hcap : p ∈ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))) :
    p ∈ connectedComponentIn ((x.c t).trace ∩ closure (J₁.e.near (x.D₁ - 8 * J₁.L)))
      (J₁.e.turn (pt 0)) := by
  have hJ := E.ok₁
  have hL := hJ.pos
  have hp5 : p ∈ J₁.e.near (x.D₁ - 5 * J₁.L) := closure_near_sub J₁.e (by linarith) hcap
  have hfl := ok.flanks₁ t
  rcases hP : J₁.flank κ t with _ | P
  · rw [hP] at hfl
    change (x.c t).trace ∩ _ ⊆ _ at hfl
    have h1 : x.height₁ J₁ κ ≤ x.D₁ + J₁.L := add_le_add_right (box_off hJ κ).2 _
    exact arc_near_of_ray (hs t).2 (hs t).1 J₁.e t (H := x.height₁ J₁ κ - 20 * J₁.L)
      (d := x.D₁ - 5 * J₁.L) (by linarith) (by linarith) hfl hp hp5
  · rw [hP] at hfl
    change Uses _ _ _ ∧ startIn _ _ _ _ _ at hfl
    obtain ⟨hB, hA, hbv, ⟨n, hT⟩, hoff, hoffL⟩ := flank_facts hJ hP
    obtain ⟨hu, hst⟩ := hfl
    set e := J₁.e with he
    set m := x.D₁ + P.off with hm
    set Dm := dilation (Real.exp (e.sign * -m)) with hDm
    set Em := dilation (Real.exp (e.sign * m)) with hEm
    have hz : zoomEnd e m (x.c t) = (x.c t).map Dm := by
      show (x.c t).map (dilation (Real.exp (-(e.sign * m)))) = _
      rw [hDm, mul_neg]
    rw [hz] at hu hst
    set c' := (x.c t).map Dm with hc'
    have hDc : Continuous Dm := N17_2Rev.continuous_dilation (Real.exp_pos _)
    have hEc : Continuous Em := N17_2Rev.continuous_dilation (Real.exp_pos _)
    have atr : (e.outward c').trace = Dm '' (x.c t).trace := by
      have h1 : (e.outward c').trace = c'.trace := by
        unfold End.outward
        split_ifs
        · rfl
        · exact N14_1.trace_rev_eq c'
      rw [h1, hc']
      exact N30_2Trace.trace_map _ hDc
    set a := e.outward c' with ha
    have hpa : Dm p ∈ a.trace := by rw [atr]; exact mem_image_of_mem _ hp
    obtain ⟨v, hv, hav⟩ := hpa
    have hdeep : a.run v ∈ e.near (-(6 * J₁.L)) := by
      rw [hav]
      exact near_anti' e (by linarith) (dil_near e (-m) _ hp5)
    have key := staged_initial hL hbv hB hT (flank_staged hJ hP) hu hst hv hdeep
    obtain ⟨-, hrun0, -⟩ := outward_facts hu.2.1 hu.1 e
    rw [← ha] at hrun0
    have a0 : a.run 0 = e.turn (pt 0) := by rw [← hrun0, turn_turn_end]
    have hEa0 : Em (a.run 0) = e.turn (pt 0) := by rw [a0]; exact dil_pt0_turn e _
    set C := Em '' (a.run '' Icc 0 v) with hC
    have hCpre : IsPreconnected C :=
      (isPreconnected_Icc.image _ (N17_2Window.continuous_run a).continuousOn).image _
        hEc.continuousOn
    have h0C : e.turn (pt 0) ∈ C := ⟨_, ⟨0, ⟨le_rfl, hv.1⟩, rfl⟩, hEa0⟩
    have hpC : p ∈ C := ⟨_, ⟨v, ⟨hv.1, le_rfl⟩, rfl⟩, by rw [hav, hEm, hDm, em_dm]⟩
    have hCsub : C ⊆ (x.c t).trace ∩ closure (e.near (x.D₁ - 8 * J₁.L)) := by
      rintro _ ⟨r, ⟨u, hu', rfl⟩, rfl⟩
      constructor
      · have : a.run u ∈ a.trace := ⟨u, ⟨hu'.1, hu'.2.trans hv.2⟩, rfl⟩
        rw [atr] at this
        obtain ⟨q, hq, h⟩ := this
        rw [← h, hEm, hDm, em_dm]
        exact hq
      · refine subset_closure (near_anti' e ?_ (dil_near e m _ (key u hu')))
        linarith
    exact hCpre.subset_connectedComponentIn h0C hCsub hpC

/-- The cut point of a flank is near the end of the cut. -/
theorem cut_point_near (hJ : J.OK) {κ : Shape} {t : Side} {D H : ℝ} {c : Curve}
    (hc : halfChord c) (f : J.flankOK (J.flank κ t) t D H c) :
    (c.cutTo J.e (cutOf J κ t D)).finish ∈ J.e.near (D - 2 * J.L) := by
  have hL := hJ.pos
  have h1 := (finish_cutTo J.e (c := c) (isClosed_cutOf (flankBoxes hJ κ) t D) (meets_cutOf hc f)).1
  revert h1
  generalize (c.cutTo J.e (cutOf J κ t D)).finish = z
  intro h1
  unfold cutOf at h1
  cases e : J.flank κ t with
  | none =>
    rw [e] at h1
    obtain ⟨w, hw, hn⟩ := of_mem_level h1
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hn
      exact (Real.exp_pos _).ne hn
    show low (-(D - 2 * J.L)) (J.e.turn z)
    rw [hw]
    refine Or.inr ⟨pt_ne_pole w, ?_⟩
    show Real.log ‖w‖ < _
    rw [hn, Real.log_exp]
    have := deep_ge hJ D
    linarith
  | some P =>
    rw [e] at h1
    obtain ⟨hB, hA, -, -, hoff, -⟩ := flank_facts hJ e
    obtain ⟨q, hq, rfl⟩ := h1
    have harea : q ∈ P.X.B.area := line_area _ hq
    have hqn : q ∈ J.e.near (-J.L) := by
      refine (mem_near_iff _ _ (hB.2.2 harea)).2 ?_
      have := (depth_box J.e hB hA harea).1
      linarith
    exact near_anti' _ (by linarith) (dil_near J.e (D + P.off) _ hqn)

/-- The closing of a flank at one end lies in the hull of that end. -/
theorem closing_sub_hull (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (hs : HalfFlanks x)
    (hJ : J.OK) (t : Side) {D₀ D H H' : ℝ}
    (f₀ : J.flankOK (J.flank κ t) t D₀ H (x₀.c t)) (f : J.flankOK (J.flank κ t) t D H' (x.c t))
    (hcut : cutOf J κ t D = (fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁) J.e) :
    closing J κ (x₀.c t) D₀ D t ((trim J₀ J₁ κ x).2.1 t) ⊆ hull J κ D := by
  have hB := flankBoxes hJ κ
  cases hfk : J.flank κ t with
  | none =>
    unfold closing
    rw [hfk]
    exact empty_subset _
  | some P =>
    have har : ∀ Q, J.flank κ t = some Q → Q.X.B.area ⊆ band 0 (J.L / 2) ∧ 0 ≤ Q.off := by
      intro Q hQ
      obtain ⟨-, hA, -, -, h0, -⟩ := flank_facts hJ hQ
      exact ⟨hA, h0⟩
    refine closing_hull hJ hB har (h.simple t).1 (h.simple t).2 f₀ (hs t).1 (hs t).2 f ?_
    have hf := f
    rw [hfk] at hf
    obtain ⟨hPB, -⟩ := flank_facts hJ hfk
    obtain ⟨θ, y, hθ, -, -⟩ := used_cut hPB (hs t).1 (hs t).2 hf.1
    have e : cutOf J κ t D = P.X.gate J.e (D + P.off) := by
      unfold cutOf
      rw [hfk]
    have hZ : IsClosed (cutOf J κ t D) := e ▸ isClosed_gate hPB _ _
    have hne : ((x.c t).trace ∩ cutOf J κ t D).Nonempty := by
      have htr : (J.e.outward (x.c t)).trace = (x.c t).trace := by
        unfold End.outward
        split
        · rfl
        · exact N14_1.trace_rev_eq _
      refine ⟨(J.e.outward (x.c t)).run θ, ?_, e ▸ hθ.hit⟩
      rw [← htr]
      exact ⟨θ, Ioo_subset_Icc_self hθ.mem, rfl⟩
    have h1 := finish_cutTo J.e hZ hne
    have eg := hcut
    change cutPoint J.e ((x.c t).betweenCuts fun e => if e = J₀.e then cutOf J₀ κ t x.D₀
      else cutOf J₁ κ t x.D₁) = _
    rw [eg] at h1 ⊢
    exact cutPoint_betweenCuts J.e (x.c t) _ h1.2

/-- **The side of the tip.**  A point of the cut set, on the closed half plane and short of the far window, lies in a
closed connected part of the cut set which holds the launch point, misses the far cap, and near the far end meets a
flank only outside the piece of that flank which hangs on the end. -/
theorem far_tip_side (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) {q : Sph} (hq : q ∈ regionCut J₀ J₁ κ x₀ R x) (hqc : q ∈ closure half)
    (hfar : q ∉ J₁.e.near (x.D₁ - 12 * J₁.L)) :
    ∃ Y : Set Sph, IsClosed Y ∧ IsPreconnected Y ∧ Y ⊆ regionCut J₀ J₁ κ x₀ R x ∧ q ∈ Y ∧
      x.d.launch ∈ Y ∧ ∀ w ∈ Y, w ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) ∧
        (w ∈ closure (J₁.e.near (x.D₁ - 8 * J₁.L)) → ∃ t, w ∈ (x.c t).trace ∧
          w ∉ connectedComponentIn ((x.c t).trace ∩ closure (J₁.e.near (x.D₁ - 8 * J₁.L)))
            (J₁.e.turn (pt 0))) := by
  have hL := E.ok₁.pos
  have es := E.scale
  have off0 := box_off E.ok₀ κ
  have off1 := box_off E.ok₁ κ
  have ap : 40 * J₀.L ≤ x.height₀ J₀ κ + x.height₁ J₁ κ := ok.apart
  have h0D : x.height₀ J₀ κ ≤ x.D₀ + J₀.L := add_le_add_right off0.2 _
  have h1D : x.height₁ J₁ κ ≤ x.D₁ + J₁.L := add_le_add_right off1.2 _
  set F : Set Sph := J₁.e.near (x.D₁ - 12 * J₁.L) with hF
  have capF : closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) ⊆ F := closure_near_sub J₁.e (by linarith)
  have N8F : closure (J₁.e.near (x.D₁ - 8 * J₁.L)) ⊆ F := closure_near_sub J₁.e (by linarith)
  have offF : ∀ z ∈ J₀.e.near (x.D₀ - 6 * J₀.L), z ∉ F := fun z hz hzF =>
    near_ends_disjoint E.other (by rw [es] at *; linarith) hz hzF
  -- the line short of the far window
  set r : ℝ := Real.exp (x.D₁ - 12 * J₁.L) with hr
  set g : ℝ → Sph := fun s => J₁.e.turn (exchange (pt s)) with hg
  have gc : Continuous g := (continuous_turn J₁.e).comp
    (N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal))
  set T : Set Sph := g '' Icc (-r) r with hT
  have Tc : IsClosed T := (isCompact_Icc.image gc).isClosed
  have Tp : IsPreconnected T := isPreconnected_Icc.image _ gc.continuousOn
  have x0 : exchange (pt 0) = pole := by
    show dilation (-1) (invert (pt 0)) = pole
    have h' : invert (pt 0) = pole := if_pos rfl
    rw [h']; rfl
  have xr : ∀ s : ℝ, s ≠ 0 → exchange (pt s) = pt ((-s⁻¹ : ℝ) : ℂ) := by
    intro s hs0
    rw [N17_2Raw.exchange_pt (by exact_mod_cast hs0)]
    congr 1
    push_cast
    ring
  have real_off : ∀ s : ℝ, pt (s : ℂ) ∉ half := by
    rintro s ⟨w, hw, k⟩
    have e1 : w = (s : ℂ) := OnePoint.coe_injective k
    have h2 : (0 : ℝ) < w.im := hw
    rw [e1, Complex.ofReal_im] at h2
    exact lt_irrefl _ h2
  have line_half : ∀ z : Sph, z = pole ∨ (∃ s : ℝ, z = pt s) → J₁.e.turn z ∉ half ∧ exchange z ∉ half := by
    have ex : ∀ z : Sph, z = pole ∨ (∃ s : ℝ, z = pt s) → exchange z = pole ∨ ∃ s : ℝ, exchange z = pt s := by
      rintro z (rfl | ⟨s, rfl⟩)
      · refine Or.inr ⟨0, ?_⟩
        rw [← x0]
        exact_mod_cast N3_2.exchange_exchange (pt 0)
      · by_cases hs0 : s = 0
        · left; rw [hs0]; exact_mod_cast x0
        · exact Or.inr ⟨_, xr s hs0⟩
    have off : ∀ z : Sph, z = pole ∨ (∃ s : ℝ, z = pt s) → z ∉ half := by
      rintro z (rfl | ⟨s, rfl⟩)
      · exact pole_off
      · exact real_off s
    intro z hz
    refine ⟨?_, off _ (ex z hz)⟩
    unfold End.turn
    split
    · exact off z hz
    · exact off _ (ex z hz)
  have Th : ∀ w ∈ T, w ∉ half := by
    rintro _ ⟨s, -, rfl⟩
    have h1 : exchange (pt s) = pole ∨ ∃ s' : ℝ, exchange (pt s) = pt s' := by
      by_cases hs0 : s = 0
      · left; rw [hs0]; exact_mod_cast x0
      · exact Or.inr ⟨_, xr s hs0⟩
    exact (line_half _ h1).1
  have TF : ∀ w ∈ T, w ∉ F := by
    rintro _ ⟨s, hsI, rfl⟩ hw
    have hw' : low (-(x.D₁ - 12 * J₁.L)) (J₁.e.turn (J₁.e.turn (exchange (pt s)))) := hw
    rw [turn_turn_end] at hw'
    by_cases hs0 : s = 0
    · rw [hs0, Complex.ofReal_zero, x0] at hw'
      rcases hw' with k | ⟨k, -⟩
      · exact pt_ne_pole 0 k.symm
      · exact k rfl
    rw [xr s hs0] at hw'
    have s0 : (-s⁻¹ : ℝ) ≠ 0 := neg_ne_zero.2 (inv_ne_zero hs0)
    rcases hw' with k | ⟨-, k⟩
    · exact s0 (by exact_mod_cast OnePoint.coe_injective k)
    change Real.log ‖((-s⁻¹ : ℝ) : ℂ)‖ < _ at k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_inv, Real.log_inv] at k
    have h1 : |s| ≤ r := abs_le.2 hsI
    have h2 : Real.log |s| ≤ x.D₁ - 12 * J₁.L := by
      have := Real.log_le_log (abs_pos.2 hs0) h1
      rwa [hr, Real.log_exp] at this
    linarith
  have inT : ∀ z ∈ closure half, z ∉ half → z ∉ F → z ∈ T := by
    intro z hzc hzh hzF
    have hline : z = pole ∨ ∃ s : ℝ, z = pt s := by
      have h1 : closure half ⊆ pt '' {y : ℂ | 0 ≤ y.im} ∪ {pole} := by
        refine closure_minimal ?_ ?_
        · rintro _ ⟨y, hy, rfl⟩
          exact Or.inl ⟨y, le_of_lt (show (0 : ℝ) < y.im from hy), rfl⟩
        · have : (pt '' {y : ℂ | 0 ≤ y.im} ∪ {pole})ᶜ = pt '' {y : ℂ | 0 ≤ y.im}ᶜ := by
            ext z
            induction z using OnePoint.rec with
            | infty =>
              constructor
              · intro k
                exact absurd (Or.inr rfl) k
              · rintro ⟨y, -, k⟩
                exact absurd k (pt_ne_pole y)
            | coe w =>
              constructor
              · intro k
                exact ⟨w, fun hw => k (Or.inl ⟨w, hw, rfl⟩), rfl⟩
              · rintro ⟨y, hy, k⟩ (⟨y', hy', k'⟩ | k')
                · have e1 : y' = w := OnePoint.coe_injective k'
                  have e2 : y = w := OnePoint.coe_injective k
                  rw [e2] at hy
                  rw [e1] at hy'
                  exact hy hy'
                · exact pt_ne_pole w k'
          rw [← isOpen_compl_iff, this]
          exact OnePoint.isOpen_image_coe.2 (isClosed_le continuous_const continuous_im).isOpen_compl
      rcases h1 hzc with ⟨y, hy, rfl⟩ | k
      · refine Or.inr ⟨y.re, ?_⟩
        have h2 : y.im = 0 := le_antisymm (le_of_not_gt fun k => hzh ⟨y, k, rfl⟩) hy
        congr 1
        exact Complex.ext (by simp) (by simpa using h2)
      · exact Or.inl k
    obtain ⟨y, hy, hyl⟩ : ∃ y : Sph, J₁.e.turn z = y ∧ (y = pole ∨ ∃ s : ℝ, y = pt s) := by
      refine ⟨_, rfl, ?_⟩
      have ex : ∀ z : Sph, z = pole ∨ (∃ s : ℝ, z = pt s) → exchange z = pole ∨ ∃ s : ℝ, exchange z = pt s := by
        rintro z (rfl | ⟨s, rfl⟩)
        · refine Or.inr ⟨0, ?_⟩
          rw [← x0]
          exact_mod_cast N3_2.exchange_exchange (pt 0)
        · by_cases hs0 : s = 0
          · left; rw [hs0]; exact_mod_cast x0
          · exact Or.inr ⟨_, xr s hs0⟩
      unfold End.turn
      split
      · exact hline
      · exact ex z hline
    have hnl : ¬ low (-(x.D₁ - 12 * J₁.L)) y := fun k => hzF (by show low _ (J₁.e.turn z); rw [hy]; exact k)
    have hz : z = J₁.e.turn y := by rw [← hy, turn_turn_end]
    rcases hyl with rfl | ⟨s, rfl⟩
    · refine ⟨0, ⟨by have := Real.exp_pos (x.D₁ - 12 * J₁.L); linarith, (Real.exp_pos _).le⟩, ?_⟩
      show J₁.e.turn (exchange (pt ((0 : ℝ) : ℂ))) = z
      rw [Complex.ofReal_zero, x0, ← hz]
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hnl (Or.inl (by rw [Complex.ofReal_zero]))
    have h1 : Real.exp (-(x.D₁ - 12 * J₁.L)) ≤ |s| := by
      by_contra k
      refine hnl (Or.inr ⟨pt_ne_pole _, ?_⟩)
      show Real.log ‖(s : ℂ)‖ < _
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Real.log_lt_iff_lt_exp (abs_pos.2 hs0)).2 (not_le.1 k)
    have h2 : |-s⁻¹| ≤ r := by
      rw [abs_neg, abs_inv, hr]
      rw [Real.exp_neg] at h1
      have := inv_anti₀ (inv_pos.2 (Real.exp_pos _)) h1
      rwa [inv_inv] at this
    refine ⟨-s⁻¹, abs_le.1 h2, ?_⟩
    show J₁.e.turn (exchange (pt ((-s⁻¹ : ℝ) : ℂ))) = z
    rw [hz, xr _ (neg_ne_zero.2 (inv_ne_zero hs0)), inv_neg, neg_neg, inv_inv]
  -- a connected set short of the far window which leaves the half plane from inside meets the line
  have meetsT : ∀ Z : Set Sph, IsPreconnected Z → (∀ z ∈ Z, z ∉ F) → (Z ∩ half).Nonempty →
      (Z \ half).Nonempty → (Z ∩ T).Nonempty := by
    intro Z Zp ZF Zh Zo
    by_contra hcon
    have h1 : Z ⊆ half ∪ (closure half)ᶜ := by
      intro z hz
      by_cases hzh : z ∈ half
      · exact Or.inl hzh
      refine Or.inr fun hzc => hcon ⟨z, hz, inT z hzc hzh (ZF z hz)⟩
    have h2 : (Z ∩ (closure half)ᶜ).Nonempty := by
      obtain ⟨z, hz, hzh⟩ := Zo
      exact ⟨z, hz, (h1 hz).resolve_left hzh⟩
    obtain ⟨z, -, hz1, hz2⟩ := Zp half (closure half)ᶜ isOpen_half' isClosed_closure.isOpen_compl h1 Zh h2
    exact hz2 (subset_closure hz1)
  -- the completion and the crossing
  have done := h.done x ok hs
  have fit := done.fit
  set Rc := R (trim J₀ J₁ κ x) with hRc
  obtain ⟨-, -, hbox, -, hA, hv, -, -⟩ := box_facts E.ok₀ hκ₀
  have hB : (J₀.box κ).F.box.valid := hv.1
  have hA' : (J₀.box κ).F.box.area ⊆ band 0 (J₀.L / 2) := hbox ▸ hA
  set Mm : Sph → Sph := dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) with hMm
  set A : Set Sph := Mm '' midBase (J₀.box κ).F.box Rc (x.cross J₀ κ) with hAdef
  have hang := (hangs_midBase hB fit.first fit.joinR fit.joinx).dilate
    (Real.exp_pos (J₀.e.sign * x.height₀ J₀ κ))
  have Ac : IsClosed A := hang.compact.isClosed
  have Ap : IsPreconnected A := hang.connected.isPreconnected
  have area_near : (J₀.box κ).F.box.area ⊆ J₀.e.near (-(5 * J₀.L)) := by
    intro p hp
    refine (mem_near_iff _ _ (hB.2.2 hp)).2 ?_
    have := (depth_box J₀.e hB hA' hp).1
    linarith [E.ok₀.pos]
  have cross_area : (x.cross J₀ κ).trace ⊆ (J₀.box κ).F.box.area :=
    (cross_crosses E.ok₀ hκ₀ ok).2.2.2.trans (image_mono fun z hz => hz.1.1)
  have base_near : midBase (J₀.box κ).F.box Rc (x.cross J₀ κ) ⊆ J₀.e.near (-(5 * J₀.L)) := by
    refine union_subset (union_subset done.near (Subset.trans ?_ area_near)) (cross_area.trans area_near)
    rintro _ ⟨u, -, rfl⟩
    exact ⟨_, ⟨show (0 : ℝ) ∈ Icc (-4 : ℝ) 5 by norm_num,
      abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩, rfl⟩
  have AF : ∀ z ∈ A, z ∉ F := by
    rintro _ ⟨p, hp, rfl⟩
    refine offF _ (near_anti' _ ?_ (dil_near J₀.e (x.height₀ J₀ κ) _ (base_near hp)))
    have : x.height₀ J₀ κ = x.D₀ + (J₀.box κ).off := rfl
    linarith [off0.1, E.ok₀.pos]
  have finm : (x.cross J₀ κ).finish ∈ (x.cross J₀ κ).trace := ⟨1, unitInterval.one_mem, rfl⟩
  have launchA : x.d.launch ∈ A := by
    rw [← launch_trim (J₀ := J₀) (J₁ := J₁) ok]
    refine ⟨(x.cross J₀ κ).finish, Or.inr finm, ?_⟩
    show Mm _ = dilation _ (dilation (Real.exp (midT J₀ J₁ κ (trim J₀ J₁ κ x))) (x.cross J₀ κ).finish)
    rw [dilation_dilation, ← Real.exp_add, hMm]
    congr 2
    have : midT J₀ J₁ κ (trim J₀ J₁ κ x)
        = J₀.e.sign * (x.D₀ + (J₀.box κ).off) + midS J₁ κ (trim J₀ J₁ κ x) := rfl
    rw [this]
    have : x.height₀ J₀ κ = x.D₀ + (J₀.box κ).off := rfl
    rw [this]
    ring_nf
  have AT : (A ∩ T).Nonempty := by
    refine meetsT A Ap AF ?_ ?_
    · refine ⟨Mm (x.cross J₀ κ).finish, mem_image_of_mem _ (Or.inr finm), ?_⟩
      exact (dilation_exp_mem_half _ _).2 (hB.2.2 (cross_area finm))
    · have Rs : Rc.start ∈ Rc.trace := ⟨0, unitInterval.zero_mem, rfl⟩
      refine ⟨Mm Rc.start, mem_image_of_mem _ (Or.inl (Or.inl Rs)), fun k => ?_⟩
      exact fit.first ((dilation_exp_mem_half _ _).1 k)
  -- the closing of a flank at the first end
  set Cl : Side → Set Sph := fun t =>
    closing J₀ κ (x₀.c t) x₀.D₀ (trim J₀ J₁ κ x).1.1 t ((trim J₀ J₁ κ x).2.1 t) with hCl
  have hF₀ := flankBoxes E.ok₀ κ
  have ClN : ∀ t, Cl t ⊆ J₀.e.near (x.D₀ - 6 * J₀.L) := by
    intro t
    have h1 : Cl t ⊆ hull J₀ κ x.D₀ :=
      closing_sub_hull h hs E.ok₀ t (h.base.flanks₀ t) (ok.flanks₀ t) (by simp <;> rfl)
    exact h1.trans ((hull_cap E.ok₀ κ _).trans (closure_near_sub J₀.e (by linarith [E.ok₀.pos])))
  have Clc : ∀ t, IsClosed (Cl t) := fun t => (isCompact_closing hF₀ _ _ _ _ _).isClosed
  have Clp : ∀ t, IsPreconnected (Cl t) := fun t => closing_preconnected hF₀ (fit.gates₀ t)
  have ClT : ∀ t, IsPreconnected (T ∪ Cl t) := by
    intro t
    rcases e : J₀.flank κ t with _ | P
    · have : Cl t = ∅ := by
        show closing J₀ κ _ _ _ t _ = ∅
        unfold closing
        rw [e]
      rw [this, union_empty]
      exact Tp
    have h1 : (Cl t ∩ T).Nonempty := by
      refine meetsT _ (Clp t) (fun z hz => offF z (ClN t hz)) ?_ (closing_meets_wall e)
      obtain ⟨hfin, -⟩ := fit.gates₀ t P e
      set a := (x₀.c t).cutTo J₀.e (cutOf J₀ κ t x₀.D₀) with ha
      set m := dilation (Real.exp (J₀.e.sign * ((trim J₀ J₁ κ x).1.1 - x₀.D₀))) with hm
      refine ⟨m a.finish, ?_, ?_⟩
      · show m a.finish ∈ closing J₀ κ _ _ _ t _
        unfold closing
        rw [e]
        refine Or.inl (mem_image_of_mem _ (Or.inl ?_))
        refine ⟨0, unitInterval.zero_mem, ?_⟩
        show (a.rev.through (extendedLevel J₀.e (x₀.D₀ + P.off + 10 * J₀.L))).start = a.finish
        rw [N27_4.start_through_eq]
        exact Lib.N1_1J.part_start _ 1 0
      · have hPB := hF₀ t P e
        obtain ⟨y, hy, k⟩ := hfin
        rw [← k, hm]
        exact (dilation_exp_mem_half _ _).2 ((dilation_exp_mem_half _ _).2 (hPB.2.2 (line_area _ hy)))
    exact Tp.union' (by rwa [inter_comm]) (Clp t)
  -- the part which does not depend on the point
  set Y₀ : Side → Set Sph := fun t => T ∪ A ∪ Cl t with hY₀
  have Yc : ∀ t, IsClosed (Y₀ t) := fun t => (Tc.union Ac).union (Clc t)
  have Yp : ∀ t, IsPreconnected (Y₀ t) := by
    intro t
    have h1 : IsPreconnected ((T ∪ Cl t) ∪ A) := by
      refine (ClT t).union' ?_ Ap
      obtain ⟨z, hzA, hzT⟩ := AT
      exact ⟨z, Or.inl hzT, hzA⟩
    have : (T ∪ Cl t) ∪ A = Y₀ t := union_right_comm _ _ _
    rwa [this] at h1
  have closings_mem : ∀ t, Cl t ⊆ closings J₀ J₁ κ x₀ (trim J₀ J₁ κ x) := fun t z hz =>
    mem_iUnion.2 ⟨t, Or.inl hz⟩
  have YK : ∀ t, Y₀ t ⊆ regionCut J₀ J₁ κ x₀ R x := by
    intro t
    refine union_subset (union_subset (fun z hz => ?_) fun z hz => ?_) fun z hz => ?_
    · exact Or.inl (Or.inl (Or.inl (Th z hz)))
    · exact Or.inl (Or.inr hz)
    · exact Or.inr (closings_mem t hz)
  have YF : ∀ t, ∀ w ∈ Y₀ t, w ∉ F := by
    rintro t w ((hw | hw) | hw)
    · exact TF w hw
    · exact AF w hw
    · exact offF w (ClN t hw)
  have done_Y₀ : ∀ t, q ∈ Y₀ t → ∃ Y : Set Sph, IsClosed Y ∧ IsPreconnected Y ∧
      Y ⊆ regionCut J₀ J₁ κ x₀ R x ∧ q ∈ Y ∧ x.d.launch ∈ Y ∧
      ∀ w ∈ Y, w ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) ∧
        (w ∈ closure (J₁.e.near (x.D₁ - 8 * J₁.L)) → ∃ t, w ∈ (x.c t).trace ∧
          w ∉ connectedComponentIn ((x.c t).trace ∩ closure (J₁.e.near (x.D₁ - 8 * J₁.L)))
            (J₁.e.turn (pt 0))) := fun t ht =>
    ⟨Y₀ t, Yc t, Yp t, YK t, ht, Or.inl (Or.inr launchA), fun w hw =>
      ⟨fun k => YF t w hw (capF k), fun k => absurd (N8F k) (YF t w hw)⟩⟩
  rcases hq with ((hq | hq) | hq) | hq
  · exact done_Y₀ .left (Or.inl (Or.inl (inT q hqc hq hfar)))
  swap
  · exact done_Y₀ .left (Or.inl (Or.inr hq))
  swap
  · obtain ⟨t, ht | ht⟩ := mem_iUnion.1 hq
    · exact done_Y₀ t (Or.inr ht)
    · exfalso
      have h1 : closing J₁ κ (x₀.c t) x₀.D₁ (trim J₀ J₁ κ x).1.2 t ((trim J₀ J₁ κ x).2.1 t) ⊆ hull J₁ κ x.D₁ :=
        closing_sub_hull h hs E.ok₁ t (h.base.flanks₁ t) (ok.flanks₁ t) (by simp [Ne.symm E.other] <;> rfl)
      exact hfar (capF (hull_cap E.ok₁ κ _ (h1 ht)))
  -- a point of a trimmed flank
  obtain ⟨t, hqt⟩ := mem_iUnion.1 hq
  set c := x.c t with hc
  set gc' : PairOfCuts := fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁ with hgc
  have htr : (trim J₀ J₁ κ x).2.1 t = c.betweenCuts gc' := rfl
  have g0 : gc' J₀.e = cutOf J₀ κ t x.D₀ := if_pos rfl
  set f₀ : Sph := (c.cutTo J₀.e (gc' J₀.e)).finish with hf₀
  have ef := end_fact E.ok₀ (κ := κ) (t := t) (c₀ := x₀.c t) (c := c) (d := (trim J₀ J₁ κ x).2.1 t)
    (D₀ := x₀.D₀) (D := x.D₀) (H := x.height₀ J₀ κ) (hs t).1 (ok.flanks₀ t) h0D (fit.gates₀ t)
    (g := gc') g0 htr
  have f0N : f₀ ∈ J₀.e.near (x.D₀ - 6 * J₀.L) := by
    refine near_anti' _ (by linarith [E.ok₀.pos] : x.D₀ - 6 * J₀.L ≤ x.D₀ - 2 * J₀.L) ?_
    rw [hf₀, g0]
    exact cut_point_near E.ok₀ (hs t).1 (ok.flanks₀ t)
  obtain ⟨τ0I, τ0r⟩ := N17_2Step.firstTime_spec (c := c) (z := f₀) ef.1
  set τ₀ := c.firstTime {f₀} with hτ₀
  have hqtr := hqt
  rw [htr, betweenCuts_trace] at hqtr
  obtain ⟨τ, hτ, hτq⟩ := hqtr
  have τ0mem : τ₀ ∈ uIcc (c.firstTime {(c.cutTo .bottom (gc' .bottom)).finish})
      (c.firstTime {(c.cutTo .top (gc' .top)).finish}) := by
    rw [hτ₀, hf₀]
    cases J₀.e
    · exact left_mem_uIcc
    · exact right_mem_uIcc
  have subI : ∀ a b : ℝ, a ∈ unitInterval → b ∈ unitInterval → uIcc a b ⊆ unitInterval := fun a b ha hb =>
    ordConnected_Icc.uIcc_subset ha hb
  have τI : τ ∈ unitInterval := subI _ _ (N4_1.firstTime_mem _ _) (N4_1.firstTime_mem _ _) hτ
  set S : Set Sph := c.run '' uIcc τ₀ τ with hS
  have ST : S ⊆ ((trim J₀ J₁ κ x).2.1 t).trace := by
    rw [htr, betweenCuts_trace]
    exact image_mono (uIcc_subset_uIcc τ0mem hτ)
  have Sc : IsClosed S := (isCompact_uIcc.image (N17_2Window.continuous_run c)).isClosed
  have Sp : IsPreconnected S := isPreconnected_uIcc.image _ (N17_2Window.continuous_run c).continuousOn
  have f0S : f₀ ∈ S := ⟨τ₀, left_mem_uIcc, τ0r⟩
  have qS : q ∈ S := ⟨τ, right_mem_uIcc, hτq⟩
  have f0Y : f₀ ∈ Y₀ t := by
    by_cases hfh : f₀ ∈ half
    · rcases ef.2 with k | k
      · exact absurd hfh k
      · exact Or.inr k
    · exact Or.inl (Or.inl (inT f₀ ((hs t).1.2.2 ef.1) hfh (offF _ f0N)))
  refine ⟨Y₀ t ∪ S, (Yc t).union Sc, (Yp t).union' ⟨f₀, f0Y, f0S⟩ Sp,
    union_subset (YK t) fun z hz => Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨t, ST hz⟩))),
    Or.inr qS, Or.inl (Or.inl (Or.inr launchA)), fun w hw => ?_⟩
  rcases hw with hw | ⟨v, hv, rfl⟩
  · exact ⟨fun k => YF t w hw (capF k), fun k => absurd (N8F k) (YF t w hw)⟩
  have vI : v ∈ unitInterval := subI _ _ τ0I τI hv
  have wc : c.run v ∈ c.trace := ⟨v, vI, rfl⟩
  have key : c.run v ∉ connectedComponentIn (c.trace ∩ closure (J₁.e.near (x.D₁ - 8 * J₁.L)))
      (J₁.e.turn (pt 0)) := by
    intro hm
    set G : Set Sph := c.trace ∩ closure (J₁.e.near (x.D₁ - 8 * J₁.L)) with hG
    have h1 : J₁.e.turn (pt 0) ∈ G := by
      by_contra k
      rw [connectedComponentIn_eq_empty k] at hm
      exact hm
    obtain ⟨i, hi, hie, hir⟩ : ∃ i : ℝ, i ∈ Icc (0 : ℝ) 1 ∧ (i = 0 ∨ i = 1) ∧ c.run i = J₁.e.turn (pt 0) := by
      cases J₁.e
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl rfl, (hs t).1.1⟩
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inr rfl, ?_⟩
        refine ((hs t).1.2.1).trans ?_
        show pole = exchange (pt 0)
        show pole = dilation (-1) (invert (pt 0))
        have h' : invert (pt 0) = pole := if_pos rfl
        rw [h']; rfl
    have h2 := arc_subset_of_preconnected (hs t).2 (S := connectedComponentIn G (J₁.e.turn (pt 0)))
      isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans inter_subset_left)
      vI hi hm (by
        change c.run i ∈ connectedComponentIn G (J₁.e.turn (pt 0))
        rw [hir]; exact mem_connectedComponentIn h1)
    have h3 : c.run '' uIcc v i ⊆ F :=
      h2.trans ((connectedComponentIn_subset _ _).trans (inter_subset_right.trans N8F))
    have h4 : τ₀ ∈ uIcc v i ∨ τ ∈ uIcc v i := by
      simp only [mem_uIcc] at hv ⊢
      rcases hie with rfl | rfl
      · rcases hv with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact Or.inl (Or.inr ⟨τ0I.1, a1⟩)
        · exact Or.inr (Or.inr ⟨τI.1, a1⟩)
      · rcases hv with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact Or.inr (Or.inl ⟨a2, τI.2⟩)
        · exact Or.inl (Or.inl ⟨a2, τ0I.2⟩)
    rcases h4 with k | k
    · exact offF _ f0N (τ0r ▸ h3 ⟨τ₀, k, rfl⟩)
    · exact hfar (hτq ▸ h3 ⟨τ, k, rfl⟩)
  exact ⟨fun k => key (flank_cap_all E ok hs t wc k), fun _ => ⟨t, wc, key⟩⟩

end IGBlueprint.Lib.N11_4
