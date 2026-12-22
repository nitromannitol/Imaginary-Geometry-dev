import IGBlueprint.Lib.N29_7FinPhase

/-! The number of turns between the argument of the secants of the lifted map of a lens and the
canonical argument along the trace. It is the same at every visible point of both walls. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open QuantumZipper.CA (schwarzReflect)
open InteractingSLE.R16 (IsRealBoundaryConformal)

variable {e : PlaneRay} {s : ℝ} {F g : ℂ → ℂ} {τ σ : ℝ → ℝ} {T : ℂ → ℂ → ℝ} {Θ : ℂ × ℂ → ℝ}

/-- A lifted map of the half plane which follows the trace on both half lines. -/
structure Cellmap (e : PlaneRay) (F : ℂ → ℂ) (τ σ : ℝ → ℝ) (T : ℂ → ℂ → ℝ) : Prop where
  fine : Fine e
  diff : DifferentiableOn ℂ F H
  cont : ContinuousOn F (closure H \ {0})
  inj : InjOn F (closure H \ {0})
  wall : Walls F e.tipLog (deck 1 ∘ e.tipLog) τ σ
  turn : PairLift (closure H \ {0}) F T

def Wr (τ : ℝ → ℝ) (s : ℝ) : Set ℝ := {x | 0 < x ∧ τ x < s}
def Wl (σ : ℝ → ℝ) (s : ℝ) : Set ℝ := {x | x < 0 ∧ σ x < s}
/-- The visible points of the walls. -/
def Ws (τ σ : ℝ → ℝ) (s : ℝ) : Set ℝ := Wr τ s ∪ Wl σ s

/-- The extension of the turn to the diagonal. -/
structure Diag (F : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (Θ : ℂ × ℂ → ℝ) : Prop where
  cont : ContinuousOn Θ (H ×ˢ H)
  arg : ∀ p ∈ H ×ˢ H, ArgOf (Θ p) (dslope F p.1 p.2)
  eq : ∀ p ∈ H ×ˢ H, p.1 ≠ p.2 → T p.1 p.2 = Θ p

theorem H_sub : H ⊆ closure H \ {0} := fun z hz => ⟨subset_closure hz, fun h => by
  have h1 : 0 < z.im := hz
  rw [show z = 0 from h] at h1; simp at h1⟩

theorem ws_ne {x : ℝ} (hx : x ∈ Ws τ σ s) : x ≠ 0 := by
  rcases hx with h | h
  · exact h.1.ne'
  · exact h.1.ne

theorem half_sub : Half (Ws τ σ s) ⊆ closure H \ {0} := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact H_sub hz
  · exact ⟨ofReal_clH x, by simpa using ws_ne hx⟩

namespace Cellmap
variable (C : Cellmap e F τ σ T)
include C

theorem exists_diag : ∃ Θ, Diag F T Θ := by
  obtain ⟨Θ, h1, h2, h3⟩ := turn_diag C.diff (C.inj.mono H_sub)
    ⟨C.turn.1.mono fun p hp => ⟨H_sub hp.1, H_sub hp.2.1, hp.2.2⟩,
      fun z hz w hw h => C.turn.2 z (H_sub hz) w (H_sub hw) h⟩
  exact ⟨Θ, h1, h2, h3⟩

theorem ws_open : IsOpen (Ws τ σ s) := by
  refine IsOpen.union ?_ ?_
  · exact C.wall.rc.isOpen_inter_preimage isOpen_Ioi isOpen_Iio
  · exact C.wall.lc.isOpen_inter_preimage isOpen_Iio isOpen_Iio

theorem exp_wall {x : ℝ} (hx : x ∈ Ws τ σ s) : ∃ t < s, cexp (F x) = e.η t := by
  rcases hx with h | h
  · exact ⟨τ x, h.2, by rw [C.wall.right x h.1, C.fine.exp]⟩
  · exact ⟨σ x, h.2, by rw [C.wall.left x h.1, Function.comp_apply, exp_deck', C.fine.exp]⟩

theorem chart (hin : ∀ z ∈ H, pt (cexp (F z)) ∈ e.domain s) : ∃ g, Chart e s F g (Ws τ σ s) := by
  refine exists_chart C.fine.gen C.diff (C.cont.mono half_sub) hin fun x hx h => ?_
  obtain ⟨t, ht, he⟩ := C.exp_wall hx
  rw [he] at h
  exact connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert_of_mem _ ⟨t, ht.le, rfl⟩))

end Cellmap

section
variable (C : Cellmap e F τ σ T) (c : Chart e s F g (Ws τ σ s))
include C c

theorem g_inj : InjOn g (Half (Ws τ σ s)) := fun z hz w hw h =>
  C.inj (half_sub hz) (half_sub hw) (by rw [← c.val z hz, ← c.val w hw, h])

theorem g_tp {p : ℂ × ℂ} (h1 : p.1 ∈ Half (Ws τ σ s)) (h2 : p.2 ∈ Half (Ws τ σ s)) (h : p.1 ≠ p.2) :
    (g p.1, g p.2) ∈ Tp e s :=
  Or.inr ⟨c.vis _ h1, c.vis _ h2, fun he => h (C.inj (half_sub h1) (half_sub h2) (by
    rw [← c.val _ h1, ← c.val _ h2]; exact he))⟩

theorem dslope_chain {p : ℂ × ℂ} (hp : p ∈ H ×ˢ H) :
    dslope F p.1 p.2 = dslope (Psi e s) (g p.1) (g p.2) * dslope g p.1 p.2 := by
  by_cases h : p.1 = p.2
  · rw [h, dslope_same, dslope_same, dslope_same]
    have h1 : F =ᶠ[𝓝 p.2] Psi e s ∘ g := by
      filter_upwards [H_open.mem_nhds hp.2] with z hz using (c.val z (half_of_H hz)).symm
    rw [h1.deriv_eq]
    exact deriv_comp p.2 ((Psi_diff C.fine.gen s).differentiableAt (H_open.mem_nhds (c.maps hp.2)))
      (c.diff.differentiableAt (H_open.mem_nhds hp.2))
  · have hg : g p.2 ≠ g p.1 := fun he =>
      h (g_inj C c (half_of_H hp.2) (half_of_H hp.1) he).symm
    rw [dslope_of_ne _ (Ne.symm h), dslope_of_ne _ hg, dslope_of_ne _ (Ne.symm h), slope_def_field, slope_def_field,
      slope_def_field, c.val _ (half_of_H hp.1), c.val _ (half_of_H hp.2)]
    have h2 : g p.2 - g p.1 ≠ 0 := sub_ne_zero.2 hg
    field_simp

/-- The secants of the factor are lifted by the difference of the two turns. -/
theorem diff_lift (hΘ : Diag F T Θ) {p : ℂ × ℂ} (hp : p ∈ H ×ˢ H) :
    ArgOf (Θ p - Lam e s (g p.1, g p.2)) (dslope g p.1 p.2) := by
  have h1 := (Lam_spec C.fine.gen s).arg (g p.1, g p.2) (Or.inl ⟨c.maps hp.1, c.maps hp.2⟩)
  have h2 := argOf_div (hΘ.arg p hp) h1
  rwa [dslope_chain C c hp, mul_div_cancel_left₀ _ h1.1] at h2

theorem diff_cont (hΘ : Diag F T Θ) : ContinuousOn (fun p => Θ p - Lam e s (g p.1, g p.2)) (H ×ˢ H) := by
  refine hΘ.cont.sub ((Lam_spec C.fine.gen s).cont.comp ?_ fun p hp => Or.inl ⟨c.maps hp.1, c.maps hp.2⟩)
  exact (c.diff.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
    (c.diff.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2)

theorem off_cont : ContinuousOn (fun p : ℂ × ℂ => T p.1 p.2 - Lam e s (g p.1, g p.2))
    {p | p.1 ∈ Half (Ws τ σ s) ∧ p.2 ∈ Half (Ws τ σ s) ∧ p.1 ≠ p.2} := by
  refine ContinuousOn.sub (C.turn.1.mono fun p hp => ⟨half_sub hp.1, half_sub hp.2.1, hp.2.2⟩)
    ((Lam_spec C.fine.gen s).cont.comp ?_ fun p hp => g_tp C c hp.1 hp.2.1 hp.2.2)
  exact (c.cont.comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
    (c.cont.comp continuous_snd.continuousOn fun p hp => hp.2.1)

/-- Near a visible wall point. -/
theorem near (hΘ : Diag F T Θ) {x : ℝ} (hx : x ∈ Ws τ σ s) :
    ∃ r > 0, ∃ n : ℤ, (∀ y : ℝ, |y - x| < r → y ∈ Ws τ σ s) ∧
      (∀ u v : ℝ, |u - x| < r → |v - x| < r → u < v →
        (g u).re < (g v).re ∧ T u v - Lam e s (g u, g v) = n * (2 * π)) ∧
      (∀ z ∈ H, dist z x < r → Θ (z, z) - Lam e s (g z, g z) = (deriv g z).arg + n * (2 * π)) ∧
      Tendsto (fun z => (deriv g z).arg) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨r₁, hr₁, hsub⟩ := Metric.isOpen_iff.1 (C.ws_open (s := s)) x hx
  have hW : ∀ y : ℝ, |y - x| < r₁ → y ∈ Ws τ σ s := fun y hy => hsub (by rwa [mem_ball, Real.dist_eq])
  have hHalf : ∀ z ∈ ball (x : ℂ) r₁, 0 ≤ z.im → z ∈ Half (Ws τ σ s) := by
    intro z hz hz0
    rcases hz0.eq_or_lt with h | h
    · refine Or.inr ⟨z.re, hW _ ?_, ofReal_re_of h.symm⟩
      have := Complex.abs_re_le_norm (z - x)
      rw [Complex.sub_re, Complex.ofReal_re] at this
      exact this.trans_lt (by rwa [mem_ball, dist_eq_norm] at hz)
    · exact Or.inl h
  have hbc : IsRealBoundaryConformal g x r₁ := by
    refine ⟨c.diff.mono inter_subset_left, c.cont.mono fun z hz => hHalf z hz.2 hz.1, fun z hz h0 => ?_,
      c.maps.mono_left inter_subset_left, (g_inj C c).mono fun z hz => half_of_H hz.1⟩
    rcases hHalf z hz h0.ge with h | ⟨y, hy, rfl⟩
    · exact absurd h0 (ne_of_gt (show 0 < z.im from h))
    · exact c.real y hy
  have hGd := hbc.differentiableOn_schwarzReflect
  have hxB : (x : ℂ) ∈ ball (x : ℂ) r₁ := mem_ball_self hr₁
  have hpos := (hbc.deriv_schwarzReflect_pos hxB).2
  have hds := N29_5Fin.continuousOn_dslope isOpen_ball hGd
  have hcx : ContinuousAt (fun p : ℂ × ℂ => dslope (schwarzReflect g) p.1 p.2) ((x : ℂ), (x : ℂ)) :=
    hds.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hxB, hxB⟩)
  have hev : ∀ᶠ p in 𝓝 ((x : ℂ), (x : ℂ)), 0 < (dslope (schwarzReflect g) p.1 p.2).re := by
    refine (Complex.continuous_re.continuousAt.comp hcx).eventually (lt_mem_nhds ?_)
    simpa [dslope_same] using hpos
  obtain ⟨r₂, hr₂, hre⟩ := Metric.eventually_nhds_iff.1 hev
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hre' : ∀ z ∈ ball (x : ℂ) r, ∀ w ∈ ball (x : ℂ) r, 0 < (dslope (schwarzReflect g) z w).re := by
    intro z hz w hw
    exact @hre (z, w) (by
      rw [Prod.dist_eq]
      exact max_lt ((mem_ball.1 hz).trans_le (min_le_right _ _)) ((mem_ball.1 hw).trans_le (min_le_right _ _)))
  have hB : ball (x : ℂ) r ⊆ ball (x : ℂ) r₁ := ball_subset_ball (min_le_left _ _)
  have hargc : ContinuousOn (fun p : ℂ × ℂ => (dslope (schwarzReflect g) p.1 p.2).arg)
      (ball (x : ℂ) r ×ˢ ball (x : ℂ) r) := by
    intro p hp
    have hw : ContinuousWithinAt (fun p : ℂ × ℂ => dslope (schwarzReflect g) p.1 p.2)
      (ball (x : ℂ) r ×ˢ ball (x : ℂ) r) p := (hds.mono (prod_mono hB hB)) p hp
    exact Filter.Tendsto.comp (Complex.continuousAt_arg (Or.inl (hre' p.1 hp.1 p.2 hp.2))) hw
  have hGg : ∀ z : ℂ, 0 ≤ z.im → schwarzReflect g z = g z := fun z hz => ite_eq_left hz
  have hdH : ∀ p ∈ H ×ˢ H, dslope (schwarzReflect g) p.1 p.2 = dslope g p.1 p.2 := by
    intro p hp
    have h1 : 0 < p.1.im := hp.1
    have h2 : 0 < p.2.im := hp.2
    by_cases h : p.1 = p.2
    · rw [h, dslope_same, dslope_same]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [H_open.mem_nhds hp.2] with z hz using hGg z (le_of_lt hz)
    · rw [dslope_of_ne _ (Ne.symm h), dslope_of_ne _ (Ne.symm h), slope_def_field, slope_def_field, hGg _ h1.le,
        hGg _ h2.le]
  -- the number of turns on the half disc
  have hcv : Convex ℝ ((H ∩ ball (x : ℂ) r) ×ˢ (H ∩ ball (x : ℂ) r)) :=
    (convex_H.inter (convex_ball _ _)).prod (convex_H.inter (convex_ball _ _))
  obtain ⟨n, hn⟩ := arg_const hcv.isPreconnected
    ((diff_cont C c hΘ).mono (prod_mono inter_subset_left inter_subset_left))
    (hargc.mono (prod_mono inter_subset_right inter_subset_right))
    (fun p hp => diff_lift C c hΘ ⟨hp.1.1, hp.2.1⟩)
    (fun p hp => by
      rw [← hdH p ⟨hp.1.1, hp.2.1⟩]
      exact argOf_principal fun h0 => by
        have := hre' p.1 hp.1.2 p.2 hp.2.2; rw [h0] at this; simp at this)
  refine ⟨r, hr0, n, fun y hy => hW y (hy.trans_le (min_le_left _ _)), ?_, ?_, ?_⟩
  · intro u v hu hv huv
    have hub : (u : ℂ) ∈ ball (x : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hu
    have hvb : (v : ℂ) ∈ ball (x : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hv
    have huW := hW u (hu.trans_le (min_le_left _ _))
    have hvW := hW v (hv.trans_le (min_le_left _ _))
    have hne : (u : ℂ) ≠ v := by exact_mod_cast huv.ne
    set t : Set (ℂ × ℂ) := {p | (p.1 ∈ Half (Ws τ σ s) ∧ p.2 ∈ Half (Ws τ σ s) ∧ p.1 ≠ p.2) ∧
      p.1 ∈ ball (x : ℂ) r ∧ p.2 ∈ ball (x : ℂ) r} with ht
    have hE : EqOn (fun p : ℂ × ℂ => T p.1 p.2 - Lam e s (g p.1, g p.2))
        (fun p => (dslope (schwarzReflect g) p.1 p.2).arg + n * (2 * π)) t := by
      refine EqOn.of_subset_closure (s := {p | p ∈ t ∧ p ∈ H ×ˢ H}) (fun p hp => ?_)
        ((off_cont C c).mono fun p hp => hp.1) ((hargc.add continuousOn_const).mono fun p hp => ⟨hp.2.1, hp.2.2⟩)
        (fun p hp => hp.1) ?_
      · have := hn p ⟨⟨hp.2.1, hp.1.2.1⟩, ⟨hp.2.2, hp.1.2.2⟩⟩
        rw [← hΘ.eq p hp.2 hp.1.1.2.2] at this
        exact this
      · intro p hp
        have h1 : Tendsto (fun ε : ℝ => ((p.1 + ε * I, p.2 + ε * I) : ℂ × ℂ)) (𝓝[>] 0) (𝓝 p) := by
          have : Continuous fun ε : ℝ => ((p.1 + ε * I, p.2 + ε * I) : ℂ × ℂ) := by fun_prop
          have h2 := this.tendsto 0
          simp only [Complex.ofReal_zero, zero_mul, add_zero, Prod.mk.eta] at h2
          exact h2.mono_left nhdsWithin_le_nhds
        have h3 := h1.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds
          (show p ∈ ball (x : ℂ) r ×ˢ ball (x : ℂ) r from ⟨hp.2.1, hp.2.2⟩))
        refine mem_closure_of_tendsto h1 ?_
        filter_upwards [h3, self_mem_nhdsWithin] with ε hε hε0
        have hε0 : (0 : ℝ) < ε := hε0
        have a1 : p.1 + ε * I ∈ H := by
          change 0 < (p.1 + ε * I).im; rw [ofReal_step]; linarith [half_im hp.1.1]
        have a2 : p.2 + ε * I ∈ H := by
          change 0 < (p.2 + ε * I).im; rw [ofReal_step]; linarith [half_im hp.1.2.1]
        exact ⟨⟨⟨half_of_H a1, half_of_H a2, fun h => hp.1.2.2 (add_right_cancel h)⟩, hε⟩, a1, a2⟩
    have h1 := hE (show ((u : ℂ), (v : ℂ)) ∈ t from ⟨⟨half_of_W huW, half_of_W hvW, hne⟩, hub, hvb⟩)
    have h2 := hre' u hub v hvb
    have h3 : dslope (schwarzReflect g) (u : ℂ) (v : ℂ) = (((g v).re - (g u).re) / (v - u) : ℝ) := by
      rw [dslope_of_ne _ (Ne.symm hne), slope_def_field, hGg _ (by simp), hGg _ (by simp),
        ← ofReal_re_of (c.real u huW), ← ofReal_re_of (c.real v hvW)]
      push_cast [Complex.ofReal_re]; rfl
    rw [h3, Complex.ofReal_re] at h2
    refine ⟨?_, ?_⟩
    · have := (div_pos_iff_of_pos_right (sub_pos.2 huv)).1 h2
      linarith
    · have h4 : T u v - Lam e s (g u, g v) = (dslope (schwarzReflect g) (u : ℂ) (v : ℂ)).arg + n * (2 * π) := h1
      rw [h4, h3, Complex.arg_ofReal_of_nonneg h2.le, zero_add]
  · intro z hz hzr
    have h1 := hn (z, z) ⟨⟨hz, hzr⟩, ⟨hz, hzr⟩⟩
    have h2 := hdH (z, z) ⟨hz, hz⟩
    simp only [dslope_same] at h1 h2
    rw [h1, h2]
  · have h1 : Tendsto (fun p : ℂ × ℂ => (dslope (schwarzReflect g) p.1 p.2).arg) (𝓝 ((x : ℂ), (x : ℂ)))
        (𝓝 (dslope (schwarzReflect g) (x : ℂ) (x : ℂ)).arg) := by
      have h2 : 0 < (dslope (schwarzReflect g) (x : ℂ) (x : ℂ)).re := by simpa [dslope_same] using hpos
      exact Filter.Tendsto.comp (Complex.continuousAt_arg (Or.inl h2)) hcx
    have h3 : (dslope (schwarzReflect g) (x : ℂ) (x : ℂ)).arg = 0 := by
      have h4 := hbc.deriv_schwarzReflect_pos hxB
      rw [dslope_same, Complex.arg_eq_zero_iff]
      exact ⟨h4.2.le, h4.1⟩
    rw [h3] at h1
    have h5 : Tendsto (fun z : ℂ => (z, z)) (𝓝[H] (x : ℂ)) (𝓝 ((x : ℂ), (x : ℂ))) :=
      ((by fun_prop : Continuous fun z : ℂ => (z, z)).tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
    refine (h1.comp h5).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h2 := hdH (z, z) ⟨hz, hz⟩
    simp only [dslope_same] at h2
    simp only [Function.comp_apply, dslope_same, h2]

end

end IGBlueprint.Lib.N29_7Fin
