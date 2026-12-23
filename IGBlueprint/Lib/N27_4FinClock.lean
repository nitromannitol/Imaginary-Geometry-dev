import IGBlueprint.Lib.N27_4FinGate
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N5_2FinU

/-!
# Node 27.4: the passage of a flow line rides on its path

`rides_ct`: the passage of the completed trace of a simple path runs along the path in one
increasing clock, and its normalized secants exist.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real unitInterval

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2

/-- **The clock of a completed trace.** -/
theorem ct_clock {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular Γ ζ)
    (hi : InjOn Γ {t | (t : ℝ≥0∞) < ζ}) (hl : 0 < ζ) :
    ∃ φ : I → I, Monotone φ ∧ Function.Surjective φ ∧ φ 0 = 0 ∧
      (∀ u : I, (completedTrace Γ ζ).run (φ u) = ctFun Γ ζ u) ∧
      ∀ u : I, (φ u : ℝ) < 1 ↔ (u : ℝ) < 1 ∧ (((u : ℝ) / (1 - u)).toNNReal : ℝ≥0∞) < ζ := by
  have hF := continuousOn_ctFun hr
  have hspec : ∀ u : I, rawOf (ctFun Γ ζ) u = ctFun Γ ζ u := N1_2.ofFun_spec hF
  have h0 : ctFun Γ ζ 0 = pt (Γ 0) := by simp [ctFun]
  have hbef : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∃ hu : (t : ℝ) / (1 + t) ∈ I, (t : ℝ) / (1 + t) < 1 ∧
      ((t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t))).toNNReal = t ∧
      ctFun Γ ζ ((t : ℝ) / (1 + t)) = pt (Γ t) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := t.2
    have hu1 : (t : ℝ) / (1 + t) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have e : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by field_simp; ring
    refine ⟨⟨by positivity, hu1.le⟩, hu1, by rw [e, Real.toNNReal_coe], ?_⟩
    rw [ctFun, ite_eq_left hu1, e, Real.toNNReal_coe, min_eq_right ht.le, ENNReal.toNNReal_coe]
  have hL : 0 < Curve.clock (rawOf (ctFun Γ ζ)) 1 := by
    refine lt_of_le_of_ne (N4_3Rep.clock_nonneg _ _) fun hz => ?_
    have hc : ∀ u : I, ctFun Γ ζ u = ctFun Γ ζ 0 := by
      intro u
      have h1 : rawOf (ctFun Γ ζ) 0 = rawOf (ctFun Γ ζ) u := by
        refine N4_3Rep.eq_of_clock_eq _ u.2.1 ?_
        rw [N4_3Rep.clock_zero]
        refine le_antisymm (N4_3Rep.clock_nonneg _ _) ?_
        rw [hz]
        exact N4_3Rep.clock_mono _ u.2.2
      rw [← hspec u, ← h1, hspec 0]
      rfl
    obtain ⟨t, ht0, htl⟩ : ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < ζ := by
      obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
      exact ⟨t, ENNReal.coe_pos.1 h1, h2⟩
    obtain ⟨hu, -, -, h3⟩ := hbef t htl
    have h4 : pt (Γ t) = pt (Γ 0) := h3.symm.trans ((hc ⟨_, hu⟩).trans h0)
    exact ht0.ne' (hi htl (show ((0 : ℝ≥0) : ℝ≥0∞) < ζ by simpa using hl)
      (OnePoint.coe_injective h4))
  refine ⟨N4_3Rep.Phi (rawOf (ctFun Γ ζ)), fun _ _ h => N4_3Rep.Phi_mono _ h,
    N4_3Rep.Phi_surj _ hL, N4_3Rep.Phi_zero _ hL, fun u => N5_2.run_Phi hF hL u, fun u => ?_⟩
  constructor
  · intro hu
    have hu1 : (u : ℝ) < 1 := by
      refine lt_of_le_of_ne u.2.2 fun h => ?_
      have : u = 1 := Subtype.ext h
      rw [this, N4_3Rep.Phi_one _ hL] at hu
      exact lt_irrefl _ hu
    refine ⟨hu1, ?_⟩
    by_contra hle
    push Not at hle
    have htop : ζ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    have hconst : ∀ y : I, u ≤ y → ctFun Γ ζ y = pt (Γ ζ.toNNReal) := by
      intro y huy
      by_cases hy : (y : ℝ) < 1
      · rw [ctFun, ite_eq_left hy, min_eq_left]
        refine hle.trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal ?_))
        have h1 : (u : ℝ) ≤ y := huy
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · rw [ctFun, ite_eq_right hy, ite_eq_right htop]
    have hcl := N4_5ZF.clock_eq_of_const (f := rawOf (ctFun Γ ζ)) (t' := (1 : I))
      (show (u : ℝ) ≤ 1 from u.2.2) fun y hy _ => by rw [hspec, hspec, hconst y hy, hconst u le_rfl]
    rw [N4_3Rep.Phi_coe _ hL, hcl, div_self hL.ne'] at hu
    exact lt_irrefl _ hu
  · rintro ⟨hu1, hut⟩
    refine lt_of_le_of_ne (N4_3Rep.Phi _ u).2.2 fun h => ?_
    -- a later live time has the same value of the clock
    set t := ((u : ℝ) / (1 - u)).toNNReal with ht
    obtain ⟨t', ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hut
    obtain ⟨hv, hv1, hv2, hv3⟩ := hbef t' ht2
    have huv : u ≤ ⟨(t' : ℝ) / (1 + t'), hv⟩ := by
      show (u : ℝ) ≤ (t' : ℝ) / (1 + t')
      have h5 : (u : ℝ) / (1 - u) ≤ t' := by
        have := ENNReal.coe_lt_coe.1 ht1
        have h6 := (Real.toNNReal_lt_iff_lt_coe (div_nonneg u.2.1 (by linarith))).1 this
        exact h6.le
      rw [div_le_iff₀ (by linarith)] at h5
      rw [le_div_iff₀ (by have := t'.2; positivity)]
      nlinarith [t'.2]
    have h7 : N4_3Rep.Phi (rawOf (ctFun Γ ζ)) u = N4_3Rep.Phi (rawOf (ctFun Γ ζ)) ⟨_, hv⟩ := by
      refine le_antisymm (N4_3Rep.Phi_mono _ huv) ?_
      show ((N4_3Rep.Phi _ _ : I) : ℝ) ≤ _
      rw [h]; exact (N4_3Rep.Phi _ _).2.2
    have h8 := N5_2.run_Phi hF hL u
    have h9 := N5_2.run_Phi hF hL ⟨_, hv⟩
    rw [h7, h9] at h8
    have h10 : pt (Γ t') = pt (Γ t) := by
      rw [← hv3]
      refine h8.trans ?_
      rw [ctFun, ite_eq_left hu1, min_eq_right hut.le, ENNReal.toNNReal_coe]
    have h11 := hi ht2 hut (OnePoint.coe_injective h10)
    rw [h11] at ht1
    exact lt_irrefl _ ht1

/-- **Normalized secants of a simple path in the closed half plane from a real point.** -/
theorem exists_secants {v : ℝ → ℂ} (hc : ContinuousOn v (Ico 0 1)) (hi : InjOn v (Ico 0 1))
    (him : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ (v t - v 0).im) :
    ∃ a : ℝ → ℝ → ℝ, liftedSecants (Ico 0 1) v a ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, a 0 t = (v t - v 0).arg := by
  set D : Set (ℝ × ℝ) := {p | p.1 < p.2} ∩ Prod.snd ⁻¹' Ioo 0 1 with hD
  have hDo : IsOpen D := (isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_Ioo.preimage continuous_snd)
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have h2 := (convex_Ioo (0 : ℝ) 1) hx.2 hy.2 ha hb hab
    refine ⟨?_, h2⟩
    have hx1 : x.1 < x.2 := hx.1
    have hy1 : y.1 < y.2 := hy.1
    change a * x.1 + b * y.1 < a * x.2 + b * y.2
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : b = 1 := by linarith
      subst hb'; rw [← h]; linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx1 h) (mul_le_mul_of_nonneg_left hy1.le hb)
  have hr : ∀ p ∈ D, max p.1 0 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧ max p.1 0 < p.2 := fun p hp =>
    ⟨⟨le_max_right _ _, max_lt (lt_trans hp.1 hp.2.2) one_pos⟩, ⟨hp.2.1.le, hp.2.2⟩,
      max_lt hp.1 hp.2.1⟩
  obtain ⟨L, hL, hLe⟩ := N27_1Fin.exists_lift (B := fun p => v p.2 - v (max p.1 0)) hDo hDc
    ⟨(0, 1 / 2), by constructor <;> norm_num⟩
    (((hc.comp continuousOn_snd fun p hp => (hr p hp).2.1)).sub
      (hc.comp (by fun_prop) fun p hp => (hr p hp).1))
    (fun p hp => sub_ne_zero.2 fun he => (hr p hp).2.2.ne (hi (hr p hp).1 (hr p hp).2.1 he.symm))
  have hsub : secantDomain (Ico 0 1) ⊆ D := fun p hp =>
    ⟨hp.2.2, lt_of_le_of_lt hp.1.1 hp.2.2, hp.2.1.2⟩
  have harg : ∀ p ∈ secantDomain (Ico 0 1), ArgOf (L p).im (v p.2 - v p.1) := fun p hp => by
    have := N27_1Fin.argOf_im (hLe p (hsub hp))
    rwa [max_eq_left hp.1.1] at this
  have hline : ∀ t ∈ Ioo (0 : ℝ) 1, ((0 : ℝ), t) ∈ secantDomain (Ico (0 : ℝ) 1) := fun t ht =>
    ⟨⟨le_rfl, one_pos⟩, ⟨ht.1.le, ht.2⟩, ht.1⟩
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, (L (0, t)).im - (v t - v 0).arg =
      (L (0, 1 / 2)).im - (v (1 / 2) - v 0).arg := fun t ht =>
    upper_arg (U := Ioo (0 : ℝ) 1) (A := fun t => (L (0, t)).im) (G := fun t => v t - v 0)
      isPreconnected_Ioo
      (Complex.continuous_im.comp_continuousOn (hL.comp (by fun_prop) fun t ht => hsub (hline t ht)))
      (fun t ht => harg _ (hline t ht)) (fun t ht => him t ⟨ht.1.le, ht.2⟩) ht
      (by constructor <;> norm_num)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (harg _ (hline _ hhalf))
    (N27_1Fin.argOf_arg (sub_ne_zero.2 fun he =>
      hhalf.1.ne (hi ⟨le_rfl, one_pos⟩ ⟨hhalf.1.le, hhalf.2⟩ he.symm)))
  refine ⟨fun s t => (L (s, t)).im - n * fullTurn, ⟨?_, fun p hp => ?_⟩, fun t ht => ?_⟩
  · exact ((Complex.continuous_im.comp_continuousOn (hL.mono hsub))).sub continuousOn_const
  · have h1 := (N29_1.argOf_add_int_mul (x := (L p).im) (z := v p.2 - v p.1) (-n)).2 (harg p hp)
    have e : (L (p.1, p.2)).im - n * fullTurn = (L p).im + ((-n : ℤ) : ℝ) * fullTurn := by
      push_cast; ring
    show ArgOf ((L (p.1, p.2)).im - n * fullTurn) _
    rw [e]; exact h1
  · have := hconst t ht
    show (L (0, t)).im - n * fullTurn = _
    linarith

/-- **The passage of a completed trace rides on the path.** -/
theorem rides_ct {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular Γ ζ)
    (hi : InjOn Γ {t | (t : ℝ≥0∞) < ζ}) (hl : 0 < ζ) (h0 : (Γ 0).im = 0)
    (him : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → 0 ≤ (Γ t).im) (k θ : ℝ) :
    ∃ τ : ℝ → ℝ≥0, Rides (boundaryPassage k θ (completedTrace Γ ζ)) Γ ζ τ := by
  obtain ⟨φ, hm, hs, hφ0, hrun, hlt⟩ := ct_clock hr hi hl
  have hsel : ∀ t : ℝ, ∃ T : ℝ≥0, t ∈ Ico (0 : ℝ) 1 → ∃ u : I, (φ u : ℝ) = t ∧ (u : ℝ) < 1 ∧
      T = ((u : ℝ) / (1 - u)).toNNReal ∧ (T : ℝ≥0∞) < ζ := by
    intro t
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · obtain ⟨u, hu⟩ := hs ⟨t, ht.1, ht.2.le⟩
      have hu' : (φ u : ℝ) = t := congrArg Subtype.val hu
      obtain ⟨h1, h2⟩ := (hlt u).1 (by rw [hu']; exact ht.2)
      exact ⟨_, fun _ => ⟨u, hu', h1, rfl, h2⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose τ hτ using hsel
  have hlife : ∀ u ∈ Ico (0 : ℝ) 1, (τ u : ℝ≥0∞) < ζ := fun u hu => by
    obtain ⟨-, -, -, -, h⟩ := hτ u hu; exact h
  have hval : ∀ u ∈ Ico (0 : ℝ) 1, (completedTrace Γ ζ).run u = pt (Γ (τ u)) := fun u hu => by
    obtain ⟨x, h1, h2, h3, h4⟩ := hτ u hu
    have h5 := hrun x
    rw [h1] at h5
    rw [h5, ctFun, ite_eq_left h2, ← h3, min_eq_right h4.le, ENNReal.toNNReal_coe]
  have hpos : ∀ u ∈ Ico (0 : ℝ) 1, (boundaryPassage k θ (completedTrace Γ ζ)).pos u = Γ (τ u) :=
    fun u hu => by
      show value ((completedTrace Γ ζ).run u) = _
      rw [hval u hu]; rfl
  have hdiv : ∀ {x y : ℝ}, 0 ≤ x → x < 1 → y < 1 → 0 ≤ y → (x / (1 - x) < y / (1 - y) ↔ x < y) := by
    intro x y hx hx1 hy1 hy
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    constructor <;> intro h <;> nlinarith
  have hmono : StrictMonoOn τ (Ico 0 1) := by
    intro s hs' t ht hst
    obtain ⟨x, h1, h2, h3, -⟩ := hτ s hs'
    obtain ⟨y, h4, h5, h6, -⟩ := hτ t ht
    have hxy : x < y := by
      by_contra h
      have := hm (not_lt.1 h)
      have h7 : (φ y : ℝ) ≤ φ x := this
      rw [h1, h4] at h7
      linarith
    rw [h3, h6]
    have h8 := (hdiv x.2.1 h2 h5 y.2.1).2 hxy
    exact (Real.toNNReal_lt_toNNReal_iff (lt_of_le_of_lt (div_nonneg x.2.1 (by linarith)) h8)).2 h8
  have hsurj : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∃ u ∈ Ico (0 : ℝ) 1, τ u = t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := t.2
    have hu1 : (t : ℝ) / (1 + t) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have e : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by field_simp; ring
    set u : I := ⟨(t : ℝ) / (1 + t), by positivity, hu1.le⟩ with hu
    have h1 : (φ u : ℝ) < 1 := (hlt u).2 ⟨hu1, by
      show (((t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t))).toNNReal : ℝ≥0∞) < ζ
      rw [e, Real.toNNReal_coe]; exact ht⟩
    have h2 : (φ u : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨(φ u).2.1, h1⟩
    refine ⟨φ u, h2, hi (hlife _ h2) ht (OnePoint.coe_injective ?_)⟩
    have h3 := hval _ h2
    rw [hrun, ctFun, ite_eq_left hu1] at h3
    show pt (Γ (τ (φ u))) = pt (Γ t)
    rw [← h3]
    show pt (Γ (min ζ (((t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t))).toNNReal : ℝ≥0∞)).toNNReal) = _
    rw [e, Real.toNNReal_coe, min_eq_right ht.le, ENNReal.toNNReal_coe]
  have hzero : τ 0 = 0 := by
    obtain ⟨u, hu, hu0⟩ := hsurj 0 (by simpa using hl)
    have h1 : τ 0 ≤ τ u := (hmono.le_iff_le ⟨le_rfl, one_pos⟩ hu).2 hu.1
    rw [hu0] at h1
    exact le_antisymm h1 zero_le
  have hcont : ContinuousOn τ (Ico 0 1) := by
    have : OrdConnected {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} :=
      ⟨fun x _ y hy z hz => lt_of_le_of_lt (ENNReal.coe_le_coe.2 hz.2) hy⟩
    set f : Ico (0 : ℝ) 1 → {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} := fun u => ⟨τ u, hlife u u.2⟩ with hf
    have hfm : StrictMono f := fun x y h => hmono x.2 y.2 h
    have hfs : Function.Surjective f := fun t => by
      obtain ⟨u, hu, hut⟩ := hsurj t t.2
      exact ⟨⟨u, hu⟩, Subtype.ext hut⟩
    have hfc : Continuous f := (hfm.orderIsoOfSurjective f hfs).continuous
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp hfc
  have hpath : ContinuousOn Γ {t | (t : ℝ≥0∞) < ζ} := hr.1.mono fun t (ht : (t : ℝ≥0∞) < ζ) => ht.le
  set v : ℝ → ℂ := (boundaryPassage k θ (completedTrace Γ ζ)).pos with hv
  have hvc : ContinuousOn v (Ico 0 1) := (hpath.comp hcont fun u hu => hlife u hu).congr hpos
  have hvi : InjOn v (Ico 0 1) := by
    intro s hs' t ht hst
    rw [hpos s hs', hpos t ht] at hst
    exact hmono.injOn hs' ht (hi (hlife s hs') (hlife t ht) hst)
  have hsec := Classical.epsilon_spec (p := fun a : ℝ → ℝ → ℝ =>
    liftedSecants (Ico 0 1) v a ∧ ∀ t ∈ Ioo (0 : ℝ) 1, a 0 t = (v t - v 0).arg)
    (exists_secants hvc hvi fun t ht => by
      rw [Complex.sub_im, hpos t ht, hpos 0 ⟨le_rfl, one_pos⟩, hzero, h0, sub_zero]
      exact him _ (hlife t ht))
  exact ⟨τ, rfl, hmono, hcont, hzero, hlife, hsurj, hpos, hpath, hi, hsec.1, hsec.2⟩

end IGBlueprint.Lib.N27_4Fin
