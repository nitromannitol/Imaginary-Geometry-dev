import IGBlueprint.Lib.N78_MueSid

/-!
# Node 78.1, `pair_agree_boundary`: the view from a line at a point of the bank, and a leg at a bank point

`look_side`: for a line which begins on the left at the height `e₀`, the argument seen from `P = G s` on the upper side (`σ = 1`) or on the lower side (`σ = -1`) is
the principal one far up (down), and at a bank point `iη` above (below) `e₀` it is `arg (P - iη) + σπ`. `view_bank`: a turn which is `-π/2` at a bank point gives the
secants of the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulWal (sec_far)
open IGBlueprint.Lib.N78_Mua (Reg H_open' real_cl real_bot arg_lim)

/-- A line which begins and ends horizontally. -/
structure Lane2 (G : ℝ → ℂ) (M h C T₁ e₀ : ℝ) : Prop where
  proper : ProperLine G
  late : ∀ t, T₁ ≤ t → G t = ((M + (t - T₁) : ℝ) : ℂ) + (h : ℂ) * Complex.I
  first : ∀ t, M < (G t).re → T₁ < t
  bound : ∀ t, |(G t).im| ≤ C
  left : ∀ t, (G t).re < 0 → (G t).im = e₀

theorem half_im (σ c : ℝ) : Convex ℝ {w : ℂ | c < σ * w.im} :=
  convex_halfSpace_gt (f := fun w : ℂ => σ * w.im) ⟨fun a b => by simp [mul_add], fun a b => by simp; ring⟩ c

variable {G : ℝ → ℂ} {s M h C T₁ e₀ σ : ℝ} {W₀ : Set ℂ} {A : ℂ → ℝ}

theorem look_side (hL : Lane2 G M h C T₁ e₀) (hσ : σ = 1 ∨ σ = -1) (hW : ∀ w : ℂ, (∀ t, (G t).re = w.re → σ * (G t).im < σ * w.im) → w ∈ W₀)
    (hP : 0 ≤ (G s).re) (hA : Look G s (closure W₀) A) :
    (∀ w : ℂ, C < σ * w.im → A w = (w - G s).arg) ∧
      ∀ η : ℝ, σ * e₀ < σ * η → (η : ℂ) * Complex.I ≠ G s → (η : ℂ) * Complex.I ∈ closure W₀ ∧ A ((η : ℂ) * Complex.I) = (G s - (η : ℂ) * Complex.I).arg + σ * π := by
  have σσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have σb : ∀ r : ℝ, |r| ≤ C → σ * r ≤ C := fun r hr => by
    have := abs_le.1 hr
    rcases hσ with rfl | rfl <;> linarith
  have ne0 : ∀ {z : ℂ}, z ∈ Complex.slitPlane → z ≠ 0 := fun h => Complex.slitPlane_ne_zero h
  have far : ∀ w : ℂ, C < σ * w.im → A w = (w - G s).arg := by
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((sec_far hL.proper s).and (eventually_gt_atTop (max T₁ (T₁ + (G s).re - M)))).exists
    have t1 : T₁ < t := (le_max_left _ _).trans_lt ht3
    have t2 : T₁ + (G s).re - M < t := (le_max_right _ _).trans_lt ht3
    have eG := hL.late t t1.le
    set x : ℝ := M + (t - T₁) with hx
    have xs : (G s).re < x := by rw [hx]; linarith
    have xM : M < x := by rw [hx]; linarith
    have GR : (G t).re = x := by rw [eG]; simp
    have GI : (G t).im = h := by rw [eG]; simp
    have hhC : |h| ≤ C := by rw [← GI]; exact hL.bound t
    -- the vertical half line at `G t`
    set v : ℝ → ℂ := fun r => (x : ℂ) + ((h + σ * r : ℝ) : ℂ) * Complex.I with hv
    have vre : ∀ r, (v r).re = x := fun r => by simp [hv]
    have vim : ∀ r, (v r).im = h + σ * r := fun r => by simp [hv]
    have vc : Continuous v := by simp only [hv]; fun_prop
    set V : Set ℂ := v '' Ici 0 with hV
    have Vc : IsPreconnected V := isPreconnected_Ici.image _ vc.continuousOn
    have only : ∀ r, (G r).re = x → (G r).im = h := fun r hr => by
      have := hL.first r (by rw [hr]; exact xM)
      rw [hL.late r this.le]; simp
    have pos : ∀ r, 0 < r → v r ∈ W₀ := fun r hr => hW _ fun r' hr' => by
      rw [only r' (hr'.trans (vre r)), vim]
      have : σ * (h + σ * r) = σ * h + r := by linear_combination r * σσ
      rw [this]; linarith
    have Vsub : V ⊆ closure W₀ := by
      rintro _ ⟨r, hr, rfl⟩
      have h1 : Ici (0 : ℝ) ⊆ closure (Ioi 0) := by rw [closure_Ioi]
      exact map_mem_closure vc (h1 hr) fun r hr => pos r hr
    have re1 : ∀ w ∈ V, 0 < (w - G s).re := by
      rintro _ ⟨r, -, rfl⟩; rw [Complex.sub_re, vre]; linarith
    have v0 : v 0 = G t := by rw [eG]; simp [hv]
    have e1 := look_eq hA Vc Vsub (fun h1 => by have := re1 _ h1; simp at this) (B := fun w => (w - G s).arg) (arg_cont_half fun w hw => Or.inl (re1 w hw))
      (fun w hw => argOf_arg (ne0 (Or.inl (re1 w hw)))) (w₀ := G t) ⟨0, mem_Ici.2 le_rfl, v0⟩ (by rw [hA.sec t ht1, ht2])
    -- the far part
    have im1 : ∀ w ∈ {w : ℂ | C < σ * w.im}, (w - G s).im ≠ 0 := fun w hw h1 => by
      have h2 : C < σ * w.im := hw
      have h3 : w.im = (G s).im := by rw [Complex.sub_im] at h1; linarith
      rw [h3] at h2
      exact absurd (σb _ (hL.bound s)) (not_le.2 h2)
    have hpos : 0 ≤ 2 * |C| + 1 := by positivity
    have hin : C < σ * (v (2 * |C| + 1)).im := by
      rw [vim]
      have h1 : σ * (h + σ * (2 * |C| + 1)) = σ * h + (2 * |C| + 1) := by linear_combination (2 * |C| + 1) * σσ
      have h2 : -C ≤ σ * h := by
        have := abs_le.1 hhC
        rcases hσ with rfl | rfl <;> linarith
      rw [h1]; linarith [le_abs_self C]
    exact look_eq hA (half_im σ C).isPreconnected
      (fun w hw => subset_closure (hW w fun r _ => (σb _ (hL.bound r)).trans_lt hw)) (fun h1 => im1 _ h1 (by simp))
      (B := fun w => (w - G s).arg) (arg_cont_half fun w hw => Or.inr (im1 w hw)) (fun w hw => argOf_arg (ne0 (Or.inr (im1 w hw))))
      (w₀ := v (2 * |C| + 1)) hin (e1 _ ⟨_, hpos, rfl⟩)
  refine ⟨far, fun η hη hne => ?_⟩
  -- the left part
  set V : Set ℂ := {w | w.re < 0} ∩ {w | σ * e₀ < σ * w.im} with hV
  have Vc : IsPreconnected V := ((convex_halfSpace_re_lt 0).inter (half_im σ (σ * e₀))).isPreconnected
  have re1 : ∀ w ∈ V, 0 < (G s - w).re := fun w hw => by
    have : w.re < 0 := hw.1
    rw [Complex.sub_re]; linarith
  have Vsub : V ⊆ W₀ := fun w hw => hW w fun r hr => by rw [hL.left r (hr.trans_lt hw.1)]; exact hw.2
  have Bc : ∀ {z : ℂ}, G s - z ≠ 0 → 0 ≤ (G s - z).re → ContinuousAt (fun w => (G s - w).arg + σ * π) z := fun {z} h0 h1 => by
    have h2 : G s - z ∈ Complex.slitPlane := by
      rcases h1.eq_or_lt with h | h
      · exact Or.inr fun h' => h0 (Complex.ext h.symm h')
      · exact Or.inl h
    exact (ContinuousAt.comp (g := Complex.arg) (f := fun w => G s - w) (Complex.continuousAt_arg h2) (by fun_prop)).add continuousAt_const
  have Ba : ∀ w ∈ V, ArgOf ((G s - w).arg + σ * π) (w - G s) := fun w hw => by
    have h1 := N29_1.argOf_product (argOf_arg (ne0 (Or.inl (re1 w hw)))) (argOf_arg (show (-1 : ℂ) ≠ 0 by norm_num))
    rw [Complex.arg_neg_one, show (G s - w) * -1 = w - G s by ring] at h1
    rcases hσ with rfl | rfl
    · rwa [one_mul]
    · have := argOf_sub_turn h1 1
      convert this using 1
      unfold fullTurn; push_cast; ring
  set w₀ : ℂ := (-1 : ℂ) + ((σ * (|C| + |e₀| + 1) : ℝ) : ℂ) * Complex.I with hw₀
  have w0r : w₀.re = -1 := by simp [hw₀]
  have w0i : σ * w₀.im = |C| + |e₀| + 1 := by
    have : w₀.im = σ * (|C| + |e₀| + 1) := by simp [hw₀]
    rw [this]; linear_combination (|C| + |e₀| + 1) * σσ
  have w0V : w₀ ∈ V := by
    refine ⟨by show w₀.re < 0; rw [w0r]; norm_num, ?_⟩
    show σ * e₀ < σ * w₀.im
    rw [w0i]
    rcases hσ with rfl | rfl <;> linarith [le_abs_self e₀, neg_abs_le e₀, abs_nonneg C]
  have w0C : C < σ * w₀.im := by rw [w0i]; linarith [le_abs_self C, abs_nonneg e₀]
  have e0 : A w₀ = (G s - w₀).arg + σ * π := by
    rw [far w₀ w0C]
    have h1 := σb _ (hL.bound s)
    have h2 : σ * (G s).im < σ * w₀.im := h1.trans_lt w0C
    rw [← neg_sub w₀ (G s)]
    rcases hσ with rfl | rfl
    · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rw [Complex.sub_im]; linarith)]; ring
    · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rw [Complex.sub_im]; linarith)]; ring
  have e1 := look_eq hA Vc (Vsub.trans subset_closure) (fun h1 => by have := re1 _ h1; simp at this) (B := fun w => (G s - w).arg + σ * π)
    (fun w hw => (Bc (ne0 (Or.inl (re1 w hw))) (re1 w hw).le).continuousWithinAt) Ba w0V e0
  have hcl : (η : ℂ) * Complex.I ∈ closure V := by
    have h1 : Continuous fun r : ℝ => (r : ℂ) + (η : ℂ) * Complex.I := by fun_prop
    have h2 := map_mem_closure h1 (show (0 : ℝ) ∈ closure (Iio 0) by rw [closure_Iio]; exact mem_Iic.2 le_rfl) (t := V) fun r hr => by
      have hr : r < 0 := hr
      exact ⟨by simpa using hr, by simpa using hη⟩
    simpa using h2
  have hclW := closure_mono Vsub hcl
  have hb : (𝓝[V] ((η : ℂ) * Complex.I)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine ⟨hclW, tendsto_nhds_unique ((hA.cont _ ⟨hclW, hne⟩).tendsto.mono_left (nhdsWithin_mono _ fun w hw => ⟨subset_closure (Vsub hw), fun h1 => ?_⟩)) ?_⟩
  · have := re1 w hw; rw [show w = G s from h1] at this; simp at this
  · have h3 : 0 ≤ (G s - (η : ℂ) * Complex.I).re := by simpa using hP
    refine ((Bc (sub_ne_zero.2 hne.symm) h3).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (e1 w hw).symm

theorem arg_I_mul {z : ℂ} (h0 : z ≠ 0) (h : 0 ≤ z.re) : (Complex.I * z).arg = z.arg + π / 2 := by
  have h1 := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h)
  rw [Complex.arg_mul Complex.I_ne_zero h0, Complex.arg_I, add_comm]
  rw [Complex.arg_I]; constructor <;> linarith [Real.pi_pos]

/-- A turn is continuous up to a pair of real points. -/
theorem row_lim {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift (closure H) f T) {p q : ℂ} (hp : p ∈ closure H) (hq : q ∈ closure H) (h : p ≠ q) :
    Tendsto (fun w => T p w) (𝓝[H] q) (𝓝 (T p q)) := by
  have h1 : ContinuousWithinAt (fun w : ℂ => T p w) (closure H ∩ {z | p ≠ z}) q :=
    (hT.1 (p, q) ⟨hp, hq, h⟩).comp (f := fun z : ℂ => (p, z)) (by fun_prop) fun z hz => ⟨hp, hz.1, hz.2⟩
  refine h1.tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h.symm)] with z hz hz' using ⟨subset_closure hz, Ne.symm hz'⟩

theorem leg_real (p : ℝ) {q : ℂ} (hq : q ≠ p) : Tendsto (fun w : ℂ => (w - p).arg) (𝓝[H] q) (𝓝 (q - p).arg) :=
  (arg_lim (sub_ne_zero.2 hq)).comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto q).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun z hz => by have : 0 < z.im := hz; simpa using this.le⟩)

/-- **A turn which is `-π/2` at a bank point gives the secants of the line.** -/
theorem view_bank {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {τ : ℂ → ℝ} {W : Set ℂ} {b x y η t : ℝ} (fd : DifferentiableOn ℂ f H) (fc : ContinuousOn f (closure H))
    (fi : InjOn f H) (hT : PairLift (closure H) f T) (hτ : ∀ z ∈ H, Tendsto (T z) (𝓝[≠] z) (𝓝 (τ z))) (fr : ∀ z ∈ H, 0 < (f z).re)
    (hg : Reg (fun z => Complex.I * f z) b (-η)) (h0 : Tendsto τ (𝓝[H] (b : ℂ)) (𝓝 (-(π / 2)))) (hA : Look G s W A) (fW : ∀ z ∈ H, f z ∈ W \ {G s})
    (ex : f x = G s) (bx : b ≠ x) (eb : f b = (η : ℂ) * Complex.I) (bW : (η : ℂ) * Complex.I ∈ W \ {G s})
    (hv : A ((η : ℂ) * Complex.I) = (G s - (η : ℂ) * Complex.I).arg - ((x : ℂ) - b).arg + ((b : ℂ) - x).arg) (xy : y ≠ x) (ey : f y = G t) (tW : G t ∈ W \ {G s})
    (hst : s < t) : T x y + ((y : ℂ) - x).arg = logSecants univ G s t := by
  have hTH := N27_3Fin.pairLift_mono hT (subset_closure (s := H))
  obtain ⟨S, hS, hS1, hS2⟩ := dia_unique fd fi hTH hτ
  have cast : ∀ {u v : ℝ}, u ≠ v → (u : ℂ) ≠ v := fun h h' => h (by exact_mod_cast h')
  have flim : ∀ q : ℝ, Tendsto f (𝓝[H] (q : ℂ)) (𝓝 (f q)) := fun q => (fc _ (real_cl q)).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  -- the leg at the bank point
  have gS : Dia (fun z => Complex.I * f z) fun v => S v + π / 2 := ⟨hS.1.add continuousOn_const, fun v hv => by
    have h1 := N29_1.argOf_product (hS.2 v hv) (argOf_arg Complex.I_ne_zero)
    rw [Complex.arg_I] at h1
    convert h1 using 1
    rcases eq_or_ne v.1 v.2 with h | h
    · rw [← h, dslope_same, dslope_same, deriv_const_mul _ ((fd _ hv.1).differentiableAt (H_open'.mem_nhds hv.1))]; ring
    · rw [ds_ne h, ds_ne h]; ring⟩
  have leg : ∀ w ∈ H, T b w + π / 2 = (Complex.I * f w - ((-η : ℝ) : ℂ)).arg - (w - b).arg := fun w hw => by
    have hb := real_bot b
    have hne : (b : ℂ) ≠ w := fun h' => not_H b (by rw [h']; exact hw)
    refine tendsto_nhds_unique ?_ (leg_arg (g := fun z => Complex.I * f z) (fd.const_mul _) (fun z hz => ?_) hg gS ?_ hw)
    · have h1 : Tendsto (fun z => T w z) (𝓝[H] (b : ℂ)) (𝓝 (T w b)) := row_lim hT (subset_closure hw) (real_cl b) hne.symm
      rw [← (hT.2 _ (real_cl b) _ (subset_closure hw) hne).2] at h1
      refine (h1.add_const (π / 2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)] with z hz hz'
      show T w z + π / 2 = S (z, w) + π / 2
      rw [hS1 z hz w hw hz', (hT.2 _ (subset_closure hz) _ (subset_closure hw) hz').2]
    · show 0 < (Complex.I * f z).im
      have := fr z hz; simpa using this
    · have := h0.add_const (π / 2)
      rw [neg_add_cancel] at this
      exact this.congr' (eventually_nhdsWithin_of_forall fun z hz => by show τ z + π / 2 = S (z, z) + π / 2; rw [hS2 z hz])
  have Pne : G s - (η : ℂ) * Complex.I ≠ 0 := sub_ne_zero.2 (Ne.symm bW.2)
  have hbx := real_bot x
  have Pre : 0 ≤ (G s - (η : ℂ) * Complex.I).re := by
    have h1 : 0 ≤ (G s).re := by
      rw [← ex]
      exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (flim x)) (eventually_nhdsWithin_of_forall fun z hz => (fr z hz).le)
    simpa using h1
  have eI : Complex.I * G s - ((-η : ℝ) : ℂ) = Complex.I * (G s - (η : ℂ) * Complex.I) := by push_cast; linear_combination (η : ℂ) * Complex.I_mul_I
  have Tbx : T b x = (G s - (η : ℂ) * Complex.I).arg - ((x : ℂ) - b).arg := by
    have l1 := (row_lim hT (real_cl b) (real_cl x) (cast bx)).add_const (π / 2)
    have l2 : Tendsto (fun w => (Complex.I * f w - ((-η : ℝ) : ℂ)).arg) (𝓝[H] (x : ℂ)) (𝓝 (Complex.I * G s - ((-η : ℝ) : ℂ)).arg) := by
      refine (arg_lim (by rw [eI]; exact mul_ne_zero Complex.I_ne_zero Pne)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩)
      · rw [← ex]; exact ((flim x).const_mul _).sub_const _
      · show 0 ≤ (Complex.I * f z - ((-η : ℝ) : ℂ)).im
        have := fr z hz; simpa using this.le
    have l3 := tendsto_nhds_unique l1 ((l2.sub (leg_real b (cast (Ne.symm bx)))).congr' (eventually_nhdsWithin_of_forall fun w hw => (leg w hw).symm))
    rw [eI, arg_I_mul Pne Pre] at l3
    linarith
  -- the view from the line
  have ne0 : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 := fun h h' => by rw [h'] at h; simp at h
  have np : ∀ w : ℂ, w ∈ H → 0 < (w - x).im := fun w hw => by have : 0 < w.im := hw; simpa using this
  have xw : ∀ w ∈ H, (x : ℂ) ≠ w := fun w hw h' => not_H x (by rw [h']; exact hw)
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const H_conn ⟨_, I_mem⟩ (f := fun w => T x w + (w - x).arg) (g := fun w => A (f w)) (B := fun w => f w - G s)
    (ContinuousOn.add (hT.1.comp (f := fun w : ℂ => ((x : ℂ), w)) (by fun_prop) fun w hw => ⟨real_cl x, subset_closure hw, xw w hw⟩)
      (arg_cont_half fun w hw => Or.inr (np w hw).ne')) (hA.cont.comp fd.continuousOn fW)
    (fun w hw => by
      have h1 := N29_1.argOf_product (hT.2 _ (real_cl x) w (subset_closure hw) (xw w hw)).1 (argOf_arg (ne0 (np w hw)))
      rwa [div_mul_cancel₀ _ (ne0 (np w hw)), ex] at h1) fun w hw => hA.arg _ (fW w hw)
  have lim : ∀ {q : ℝ}, q ≠ x → f q ∈ W \ {G s} → T x q + ((q : ℂ) - x).arg = A (f q) + fullTurn * n := fun {q} hq hqW => by
    have hb := real_bot q
    have l1 := (row_lim hT (real_cl x) (real_cl q) (cast (Ne.symm hq))).add (leg_real x (cast hq))
    have l2 : Tendsto (fun w => A (f w)) (𝓝[H] (q : ℂ)) (𝓝 (A (f q))) :=
      (hA.cont _ hqW).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨flim q, eventually_nhdsWithin_of_forall fW⟩)
    exact tendsto_nhds_unique l1 ((l2.add_const _).congr' (eventually_nhdsWithin_of_forall fun w hw => (hn w hw).symm))
  have e1 := lim bx (by rw [eb]; exact bW)
  rw [eb, hv, (hT.2 _ (real_cl x) _ (real_cl b) (cast (Ne.symm bx))).2, Tbx] at e1
  have e2 := lim xy (by rw [ey]; exact tW)
  rw [ey, hA.sec t hst] at e2
  linarith

end IGBlueprint.Lib.N78_Mue
