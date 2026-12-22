import IGBlueprint.Lib.N29_7BranchCore

/-!
# Node 29.7: the common defect of the lines through a cell

For a chart of a cell, the difference between the normalized secant argument of a line, the turn
of the chart and the secant argument of the line in the chart coordinate is one constant for all
lines through the entry of the cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_7

open IGBlueprint Lib.N29_1

theorem convex_secantDomain {J : Set ℝ} (hJ : Convex ℝ J) : Convex ℝ (secantDomain J) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hJ hx.1 hy.1 ha hb hab, hJ hx.2.1 hy.2.1 ha hb hab, ?_⟩
  change a * x.1 + b * y.1 < a * x.2 + b * y.2
  rcases eq_or_lt_of_le ha with h | h
  · have hb' : 0 < b := by linarith
    simpa [← h] using mul_lt_mul_of_pos_left hy.2.2 hb'
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2 h)
      (mul_le_mul_of_nonneg_left hy.2.2.le hb)

/-- The secant lift of a chart coordinate which is normalized at the entry. -/
theorem chart_lift {J : Set ℝ} (hJ : Convex ℝ J) {z : ℝ → ℂ} (hzc : ContinuousOn z J)
    (hzi : InjOn z J) (hzK : MapsTo z J chartDom) {l : Filter ℝ} [l.NeBot]
    (hl : ∀ t ∈ J, ∀ᶠ s in l, s ∈ J ∧ s < t)
    (hlb : ∀ p : ℝ → Prop, (∀ᶠ s in l, p s) → ∃ I ∈ l, Convex ℝ I ∧ ∀ s ∈ I, p s)
    (hz0 : Tendsto z l (𝓝 0)) :
    ∃ R : ℝ → ℝ → ℝ, liftedSecants J z R ∧
      ∀ t ∈ J, Tendsto (fun s => R s t) l (𝓝 (alpha (z t))) := by
  rcases J.eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · have he : secantDomain J = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      have := hp.1
      rw [h] at this
      exact this
    refine ⟨0, ⟨?_, fun p hp => ?_⟩, fun t ht => ?_⟩
    · rw [he]
      exact continuousOn_empty _
    · rw [he] at hp
      exact hp.elim
    · rw [h] at ht
      exact ht.elim
  obtain ⟨s₀, hs₀⟩ := (hl t₀ ht₀).exists
  have hne : ∀ p ∈ secantDomain J, z p.2 - z p.1 ≠ 0 := fun p hp h =>
    hp.2.2.ne (hzi hp.1 hp.2.1 (sub_eq_zero.1 h).symm)
  have hfc : ContinuousOn (fun p : ℝ × ℝ => z p.2 - z p.1) (secantDomain J) :=
    (hzc.comp continuousOn_snd fun p hp => hp.2.1).sub
      (hzc.comp continuousOn_fst fun p hp => hp.1)
  have h₀ : (s₀, t₀) ∈ secantDomain J := ⟨hs₀.1, ht₀, hs₀.2⟩
  obtain ⟨R₀, hR₀c, -, hR₀a⟩ := Lib.N5_3LiftBase.exists_arg_lift_convex
    (convex_secantDomain hJ) hfc hne h₀ (argOf_arg (hne _ h₀))
  have hopen : IsOpen {ζ : ℂ | ζ * -Complex.I ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)
  have halpha : ∀ ζ : ℂ, ζ * -Complex.I ∈ Complex.slitPlane → ContinuousAt alpha ζ :=
    fun ζ h => ((Complex.continuousAt_arg h).comp (f := fun y : ℂ => y * -Complex.I)
      (continuousAt_id.mul continuousAt_const)).add continuousAt_const
  have hmem : ∀ t ∈ J, z t * -Complex.I ∈ Complex.slitPlane := by
    intro t ht
    obtain ⟨him, h0⟩ := mem_chartDom.1 (hzK ht)
    rw [Complex.mem_slitPlane_iff]
    rcases him.lt_or_eq with h | h
    · left; simpa using h
    · right
      have hre : (z t).re ≠ 0 := fun hr => h0 (Complex.ext hr h.symm)
      simpa using hre
  have hloc : ∀ t₁ ∈ J, ∃ n : ℤ, ∃ V ∈ 𝓝[J] t₁,
      ∀ᶠ s in l, ∀ t ∈ V, R₀ (s, t) - alpha (z t - z s) = n * fullTurn := by
    intro t₁ ht₁
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ (hmem t₁ ht₁)
    obtain ⟨s₁, hs₁, hs₁t⟩ := (hl t₁ ht₁).exists
    have h1 : ∀ᶠ t in 𝓝[J] t₁, ‖z t - z t₁‖ < r / 2 := by
      have h := (hzc t₁ ht₁).eventually (Metric.ball_mem_nhds (z t₁) (half_pos hr))
      filter_upwards [h] with t ht using mem_ball_iff_norm.1 ht
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 h1
    set V := Metric.ball t₁ (min δ (t₁ - s₁)) ∩ J with hV
    have hVn : V ∈ 𝓝[J] t₁ := by
      rw [hV, inter_comm]
      exact inter_mem_nhdsWithin J (Metric.ball_mem_nhds _ (lt_min hδ (sub_pos.2 hs₁t)))
    have h2 : ∀ᶠ s in l, (s ∈ J ∧ s < s₁) ∧ ‖z s‖ < r / 2 := by
      refine (hl s₁ hs₁).and ?_
      filter_upwards [hz0.eventually (Metric.ball_mem_nhds (0 : ℂ) (half_pos hr))] with s hs
        using mem_ball_zero_iff.1 hs
    obtain ⟨I, hIl, hIc, hI⟩ := hlb _ h2
    have hsub : I ×ˢ V ⊆ secantDomain J := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      refine ⟨(hI s hs).1.1, ht.2, (hI s hs).1.2.trans ?_⟩
      have h := mem_ball_iff_norm.1 ht.1
      rw [Real.norm_eq_abs] at h
      have h' := (abs_lt.1 (h.trans_le (min_le_right _ _))).1
      change s₁ < t
      linarith
    have hin : ∀ p ∈ I ×ˢ V, z p.2 - z p.1 ∈ Metric.ball (z t₁) r := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      have a1 : ‖z t - z t₁‖ < r / 2 :=
        hδs ⟨Metric.ball_subset_ball (min_le_left _ _) ht.1, ht.2⟩
      rw [mem_ball_iff_norm]
      calc ‖z t - z s - z t₁‖ = ‖(z t - z t₁) - z s‖ := by congr 1; ring
        _ ≤ ‖z t - z t₁‖ + ‖z s‖ := norm_sub_le _ _
        _ < r := by linarith [(hI s hs).2]
    set d : ℝ × ℝ → ℝ := fun p => R₀ p - alpha (z p.2 - z p.1) with hd
    have hpre : IsPreconnected (I ×ˢ V) :=
      hIc.isPreconnected.prod ((convex_ball _ _).inter hJ).isPreconnected
    have hdc : ContinuousOn d (I ×ˢ V) := by
      refine (hR₀c.mono hsub).sub fun p hp => ?_
      exact (halpha _ (hball (hin p hp))).comp_continuousWithinAt
        (f := fun p : ℝ × ℝ => z p.2 - z p.1) ((hfc.mono hsub) p hp)
    have hint : ∀ p ∈ I ×ˢ V, ∃ n : ℤ, d p = n * fullTurn := by
      intro p hp
      obtain ⟨n, hn⟩ := Lib.N27_3.argOf_sub (hR₀a p (hsub hp)) (argOf_alpha (hne p (hsub hp)))
      exact ⟨n, by simp only [hd]; linarith⟩
    obtain ⟨s₂, hs₂⟩ := Filter.nonempty_of_mem hIl
    have h₂ : (s₂, t₁) ∈ I ×ˢ V := ⟨hs₂, mem_of_mem_nhdsWithin ht₁ hVn⟩
    obtain ⟨n, hn⟩ := hint _ h₂
    refine ⟨n, V, hVn, ?_⟩
    filter_upwards [hIl] with s hs t ht
    have h := connected_turn_constant (U := I ×ˢ V) (d := d) hpre hdc hint
      (x := (s, t)) (y := (s₂, t₁)) ⟨hs, ht⟩ h₂
    exact h.trans hn
  choose! n V hVn hn using hloc
  have hconst : ∀ t ∈ J, n t = n t₀ := by
    have hcont : ContinuousOn n J := by
      intro t₁ ht₁
      refine (continuousWithinAt_const (b := n t₁)).congr_of_eventuallyEq ?_ rfl
      filter_upwards [hVn t₁ ht₁, self_mem_nhdsWithin] with t ht htJ
      obtain ⟨s, h1, h2⟩ := ((hn t₁ ht₁).and (hn t htJ)).exists
      have a1 := h1 t ht
      have a2 := h2 t (mem_of_mem_nhdsWithin htJ (hVn t htJ))
      have : ((n t : ℤ) : ℝ) * fullTurn = (n t₁ : ℝ) * fullTurn := a2.symm.trans a1
      exact_mod_cast mul_right_cancel₀ (show fullTurn ≠ 0 from mul_ne_zero two_ne_zero
        Real.pi_ne_zero) this
    exact fun t ht => hJ.isPreconnected.constant hcont ht ht₀
  refine ⟨fun s t => R₀ (s, t) + ((-n t₀ : ℤ) : ℝ) * fullTurn,
    ⟨hR₀c.add continuousOn_const, fun p hp => (argOf_add_int_mul _).2 (hR₀a p hp)⟩, ?_⟩
  intro t ht
  have h1 : Tendsto (fun s => alpha (z t - z s)) l (𝓝 (alpha (z t))) := by
    have h := (tendsto_const_nhds (x := z t)).sub hz0
    rw [sub_zero] at h
    exact (halpha _ (hmem t ht)).tendsto.comp h
  refine h1.congr' ?_
  filter_upwards [hn t ht] with s hs
  have h := hs t (mem_of_mem_nhdsWithin ht (hVn t ht))
  rw [hconst t ht] at h
  push_cast
  linarith

theorem arg_eq_alpha {w : ℂ} (hw : w ∈ chartDom) : alpha w = w.arg := by
  obtain ⟨him, h0⟩ := mem_chartDom.1 hw
  have h1 : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have a0 := Complex.arg_nonneg_iff.2 him
  have a1 := Complex.arg_le_pi w
  have hp := Real.pi_pos
  rw [alpha, Complex.arg_mul h0 h1, Complex.arg_neg_I]
  · ring
  · rw [Complex.arg_neg_I]
    exact ⟨by linarith, by linarith⟩

/-- A continuous argument lift of a nonvanishing function on the chart domain. -/
theorem exists_chart_arg {g : ℂ → ℂ} (hg : ContinuousOn g chartDom)
    (h0 : ∀ w ∈ chartDom, g w ≠ 0) :
    ∃ Φ : ℂ → ℝ, ContinuousOn Φ chartDom ∧ ∀ w ∈ chartDom, ArgOf (Φ w) (g w) := by
  set S : Set ℂ := {ζ : ℂ | 0 ≤ ζ.im ∧ ζ.im ≤ π} with hS
  have hSc : Convex ℝ S := (convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)
  have hexp : MapsTo Complex.exp S chartDom := by
    intro ζ h
    refine mem_chartDom.2 ⟨?_, Complex.exp_ne_zero _⟩
    rw [Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)
  have hlog : MapsTo Complex.log chartDom S := by
    intro w hw
    have him := (mem_chartDom.1 hw).1
    refine ⟨?_, ?_⟩
    · rw [Complex.log_im]
      exact Complex.arg_nonneg_iff.2 him
    · rw [Complex.log_im]
      exact Complex.arg_le_pi _
  have h00 : (0 : ℂ) ∈ S := ⟨by simp, by simp [Real.pi_pos.le]⟩
  have hgc : ContinuousOn (fun ζ => g (Complex.exp ζ)) S :=
    hg.comp Complex.continuous_exp.continuousOn hexp
  obtain ⟨Ψ, hΨc, -, hΨ⟩ := Lib.N5_3LiftBase.exists_arg_lift_convex hSc hgc
    (fun ζ h => h0 _ (hexp h)) h00 (argOf_arg (h0 _ (hexp h00)))
  have hlc : ContinuousOn Complex.log chartDom := by
    intro w hw
    obtain ⟨him, hw0⟩ := mem_chartDom.1 hw
    have h1 : ContinuousAt (fun u : ℂ => (Real.log ‖u‖ : ℂ) + (alpha u : ℂ) * Complex.I) w :=
      (Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log (norm_ne_zero_iff.2 hw0)).comp
          (f := fun u : ℂ => ‖u‖) continuous_norm.continuousAt)).add
        ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_alpha him hw0)).mul
          continuousAt_const)
    have he : ∀ u ∈ chartDom,
        Complex.log u = (Real.log ‖u‖ : ℂ) + (alpha u : ℂ) * Complex.I := by
      intro u hu
      rw [arg_eq_alpha hu]
      rfl
    exact h1.continuousWithinAt.congr he (he w hw)
  refine ⟨fun w => Ψ (Complex.log w), hΨc.comp hlc hlog, fun w hw => ?_⟩
  have h := hΨ _ (hlog hw)
  rwa [Complex.exp_log (mem_chartDom.1 hw).2] at h

/-- Data of one line in the chart. -/
structure LineChart (f : ℂ → ℂ) (v : ℝ → ℂ) (A : ℝ → ℝ → ℝ) (l : Filter ℝ) (J : Set ℝ)
    (z : ℝ → ℂ) (R : ℝ → ℝ → ℝ) : Prop where
  proper : ProperLine v
  lift : liftedSecants univ v A
  norm : ∀ t : ℝ, ∀ᶠ s in atBot, A s t = (v t - v s).arg
  convex : Convex ℝ J
  cont : ContinuousOn z J
  maps : MapsTo z J chartDom
  eq : ∀ t ∈ J, f (z t) = v t
  before : ∀ t ∈ J, ∀ᶠ s in l, s ∈ J ∧ s < t
  tend : Tendsto z l (𝓝[chartDom] 0)
  chartLift : liftedSecants J z R
  chartNorm : ∀ t ∈ J, Tendsto (fun s => R s t) l (𝓝 (alpha (z t)))

/-- At an infinite entry the defect is the same for all lines. -/
theorem infinite_defect {turn : ℂ → ℂ → ℝ} {f : ℂ → ℂ} (hturn : PairLift chartDom f turn)
    (hfc : ContinuousOn f chartDom)
    (hentry : Tendsto (fun w => (f w).re) (𝓝[chartDom] 0) atBot) :
    ∃ c : ℝ, ∀ (v : ℝ → ℂ) (A : ℝ → ℝ → ℝ) (J : Set ℝ) (z : ℝ → ℂ) (R : ℝ → ℝ → ℝ),
      LineChart f v A atBot J z R →
      ∀ s ∈ J, ∀ t ∈ J, s < t → A s t - turn (z s) (z t) - R s t = c := by
  have hQ : ∀ w₀ ∈ chartDom, ∀ᶠ p in (𝓝[chartDom] (0 : ℂ)) ×ˢ (𝓝[chartDom] w₀),
      0 < (f p.2 - f p.1).re ∧
      ContinuousWithinAt (Function.uncurry fun z w => f w - f z) (chartDom ×ˢ chartDom) p ∧
      ArgOf ((fun _ => (0 : ℝ)) p.2 + (f p.2 - f p.1).arg) (f p.2 - f p.1) := by
    intro w₀ hw₀
    have h1 : ∀ᶠ z in 𝓝[chartDom] (0 : ℂ), z ∈ chartDom ∧ (f z).re < (f w₀).re - 1 :=
      (eventually_mem_nhdsWithin).and (hentry.eventually (eventually_lt_atBot _))
    have h2 : ∀ᶠ w in 𝓝[chartDom] w₀, w ∈ chartDom ∧ (f w₀).re - 1 < (f w).re := by
      refine (eventually_mem_nhdsWithin).and ?_
      exact (Complex.continuous_re.continuousAt.comp_continuousWithinAt
        (hfc w₀ hw₀)).eventually (eventually_gt_nhds (sub_one_lt _))
    filter_upwards [h1.prod_mk h2] with p hp
    have hre : 0 < (f p.2 - f p.1).re := by
      rw [Complex.sub_re]
      linarith [hp.1.2, hp.2.2]
    have h0 : f p.2 - f p.1 ≠ 0 := fun h => hre.ne' (by rw [h]; rfl)
    refine ⟨hre, ?_, by rw [zero_add]; exact argOf_arg h0⟩
    have a : ContinuousOn (fun p : ℂ × ℂ => f p.2 - f p.1) (chartDom ×ˢ chartDom) :=
      (hfc.comp continuousOn_snd fun q hq => hq.2).sub
        (hfc.comp continuousOn_fst fun q hq => hq.1)
    exact a p ⟨hp.1.1, hp.2.1⟩
  obtain ⟨c, hc⟩ := entry_const (Φ := fun _ => 0) (Q := fun z w => f w - f z) hturn
    continuousOn_const hQ
  refine ⟨-c, fun v A J z R h s hs t ht hst => ?_⟩
  have hL : Tendsto (fun u => A u t - (f (z t) - f (z u)).arg) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.norm t, h.before t ht] with u h1 h2
    rw [h.eq t ht, h.eq u h2.1, h1, sub_self]
  have := line_const (Q := fun z w => f w - f z) hturn hc h.proper h.lift h.convex h.maps
    h.cont h.eq h.chartLift h.before h.tend h.chartNorm hs ht hst hL
  linarith

/-- At a finite entry the defect is the same for all lines through the entry point. -/
theorem finite_defect {ι : Type*} [Nonempty ι] {v : ι → ℝ → ℂ} {σ : ι → ℝ} {x₀ : ℂ}
    (hv : ∀ i, ProperLine (v i)) (hx : ∀ i, v i (σ i) = x₀)
    {S : Set ℂ} (hS : IsPreconnected S) (hpast : ∀ i, Disjoint S (v i '' Iic (σ i)))
    (hfar : ∃ y ∈ S, ∀ i, ∀ s ≤ σ i, (v i s).re < y.re)
    {turn : ℂ → ℂ → ℝ} {f : ℂ → ℂ} (hturn : PairLift chartDom f turn)
    (hfc : ContinuousOn f chartDom) (hfS : MapsTo f chartDom S)
    (hentry : Tendsto f (𝓝[chartDom] 0) (𝓝 x₀)) :
    ∃ c : ℝ, ∀ (i : ι) (A : ℝ → ℝ → ℝ) (J : Set ℝ) (z : ℝ → ℂ) (R : ℝ → ℝ → ℝ),
      LineChart f (v i) A (𝓝[>] (σ i)) J z R → (∀ t ∈ J, σ i < t) →
      ∀ s ∈ J, ∀ t ∈ J, s < t → A s t - turn (z s) (z t) - R s t = c := by
  have i₀ : ι := Classical.arbitrary ι
  have hfx : ∀ w ∈ chartDom, f w - x₀ ≠ 0 := by
    intro w hw h
    refine disjoint_left.1 (hpast i₀) (hfS hw) ⟨σ i₀, self_mem_Iic, ?_⟩
    rw [hx i₀, sub_eq_zero.1 h]
  obtain ⟨Φ, hΦ, hΦa⟩ := exists_chart_arg (hfc.sub continuousOn_const) hfx
  obtain ⟨κ, hκ⟩ := finite_const hv hx hS hpast hfar hfc hfS hΦ hΦa
  set Q : ℂ → ℂ → ℂ := fun z w => (f w - f z) / (f w - x₀) with hQdef
  have hQ : ∀ w₀ ∈ chartDom, ∀ᶠ p in (𝓝[chartDom] (0 : ℂ)) ×ˢ (𝓝[chartDom] w₀),
      0 < (Q p.1 p.2).re ∧
      ContinuousWithinAt (Function.uncurry Q) (chartDom ×ˢ chartDom) p ∧
      ArgOf (Φ p.2 + (Q p.1 p.2).arg) (f p.2 - f p.1) := by
    intro w₀ hw₀
    have h1 : Tendsto (fun p : ℂ × ℂ => Q p.1 p.2)
        ((𝓝[chartDom] (0 : ℂ)) ×ˢ (𝓝[chartDom] w₀)) (𝓝 1) := by
      have a : Tendsto (fun p : ℂ × ℂ => f p.1)
          ((𝓝[chartDom] (0 : ℂ)) ×ˢ (𝓝[chartDom] w₀)) (𝓝 x₀) := hentry.comp tendsto_fst
      have b : Tendsto (fun p : ℂ × ℂ => f p.2)
          ((𝓝[chartDom] (0 : ℂ)) ×ˢ (𝓝[chartDom] w₀)) (𝓝 (f w₀)) :=
        Filter.Tendsto.comp (hfc w₀ hw₀) tendsto_snd
      have h := (b.sub a).div (b.sub_const x₀) (hfx w₀ hw₀)
      rwa [div_self (hfx w₀ hw₀)] at h
    have h2 : ∀ᶠ p in (𝓝[chartDom] (0 : ℂ)) ×ˢ (𝓝[chartDom] w₀), 0 < (Q p.1 p.2).re :=
      (Complex.continuous_re.continuousAt.tendsto.comp h1).eventually
        (eventually_gt_nhds (by simp))
    have h3 : ∀ᶠ p in (𝓝[chartDom] (0 : ℂ)) ×ˢ (𝓝[chartDom] w₀),
        p.1 ∈ chartDom ∧ p.2 ∈ chartDom :=
      (eventually_mem_nhdsWithin).prod_mk eventually_mem_nhdsWithin
    filter_upwards [h2, h3] with p hre hp
    have h0 : Q p.1 p.2 ≠ 0 := fun h => hre.ne' (by rw [h]; rfl)
    refine ⟨hre, ?_, ?_⟩
    · have a : ContinuousOn (fun p : ℂ × ℂ => Q p.1 p.2) (chartDom ×ˢ chartDom) :=
        ((hfc.comp continuousOn_snd fun q hq => hq.2).sub
          (hfc.comp continuousOn_fst fun q hq => hq.1)).div
          ((hfc.comp continuousOn_snd fun q hq => hq.2).sub continuousOn_const)
          fun q hq => hfx q.2 hq.2
      exact a p hp
    · have h : ArgOf (Φ p.2 + (Q p.1 p.2).arg) ((f p.2 - x₀) * Q p.1 p.2) :=
        Lib.N27_3.argOf_mul (hΦa p.2 hp.2) (argOf_arg h0)
      rwa [show (f p.2 - x₀) * Q p.1 p.2 = f p.2 - f p.1 from
        mul_div_cancel₀ _ (hfx p.2 hp.2)] at h
  obtain ⟨c, hc⟩ := entry_const (Φ := Φ) (Q := Q) hturn hΦ hQ
  refine ⟨κ - c, fun i A J z R h hJ s hs t ht hst => ?_⟩
  have hσt := hJ t ht
  have hvt : v i t - x₀ ≠ 0 := by
    rw [← h.eq t ht]
    exact hfx _ (h.maps ht)
  have hL : Tendsto (fun u => A u t - (Q (z u) (z t)).arg) (𝓝[>] (σ i)) (𝓝 (A (σ i) t)) := by
    have a1 : Tendsto (fun u => A u t) (𝓝[>] (σ i)) (𝓝 (A (σ i) t)) := by
      have ho : IsOpen (secantDomain (univ : Set ℝ)) := by
        have e : secantDomain (univ : Set ℝ) = {p : ℝ × ℝ | p.1 < p.2} := by
          ext p; simp [secantDomain]
        rw [e]
        exact isOpen_lt continuous_fst continuous_snd
      have a := h.lift.1.continuousAt (ho.mem_nhds
        (show (σ i, t) ∈ secantDomain (univ : Set ℝ) from ⟨mem_univ _, mem_univ _, hσt⟩))
      exact (a.tendsto.comp (f := fun u : ℝ => (u, t))
        ((continuous_id.prodMk continuous_const).tendsto _)).mono_left nhdsWithin_le_nhds
    have a2 : Tendsto (fun u => (Q (z u) (z t)).arg) (𝓝[>] (σ i)) (𝓝 0) := by
      have b : Tendsto (fun u => (v i t - v i u) / (v i t - x₀)) (𝓝[>] (σ i)) (𝓝 1) := by
        have b1 : Tendsto (fun u => v i u) (𝓝[>] (σ i)) (𝓝 x₀) := by
          rw [← hx i]
          exact ((hv i).cont.tendsto _).mono_left nhdsWithin_le_nhds
        have h' := ((tendsto_const_nhds (x := v i t)).sub b1).div_const (v i t - x₀)
        rwa [div_self hvt] at h'
      have b2 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp b
      rw [Complex.arg_one] at b2
      refine b2.congr' ?_
      filter_upwards [h.before t ht] with u hu
      simp only [Function.comp, hQdef, h.eq t ht, h.eq u hu.1]
    simpa using a1.sub a2
  have h1 := line_const (Q := Q) hturn hc h.proper h.lift h.convex h.maps h.cont h.eq
    h.chartLift h.before h.tend h.chartNorm hs ht hst hL
  have h2 : A (σ i) t = Φ (z t) + κ := by
    rw [lift_eq_pastArg (hv i) h.lift h.norm hσt, ← h.eq t ht]
    exact hκ i _ (h.maps ht)
  linarith

end IGBlueprint.Lib.N29_7
