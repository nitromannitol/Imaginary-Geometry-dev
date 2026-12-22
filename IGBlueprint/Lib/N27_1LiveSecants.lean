import IGBlueprint.Lib.N27_1TermIndex
import IGBlueprint.Lib.N27_1LiftInj

/-! Node 27.1 (igc-c2), interface e4, part (a′): **the terminal index of a projected log line
on a live interval.**

`Passage.ray` is the projection `(logLine …).project z` of a log line. That log line lives on
the live times of the ray, an open, downward-closed set, and not on all of `ℝ`.
* `logSecants_spec_of` adapts Lib `N29_1.logSecants_spec` from `univ` to such a set: the
  frozen `logSecants` are continuous lifts with the frozen normalization at `-∞`.
* `project_secants`: the `expTurn` correction keeps continuity and the argument property on
  any piece where the log-line secants are short.
* `tendsto_of_exp_tendsto`: if `exp ∘ v` converges to `w ≠ 0` late, so does `v`.
* `exists_terminalIndex_project`: a projected log line that lands at a real `x ≠ z` from the
  upper half plane has a terminal index (with `TermIndex.exists_terminalIndex`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace LiveSecants

theorem max_mem {I : Set ℝ} {u w : ℝ} (hu : u ∈ I) (hw : w ∈ I) : max u w ∈ I := by
  rcases le_total u w with h | h
  · rw [max_eq_right h]; exact hw
  · rw [max_eq_left h]; exact hu

theorem ordConnected_of_down {I : Set ℝ} (hId : ∀ t ∈ I, Iic t ⊆ I) : I.OrdConnected :=
  ⟨fun _ _ _ hy => Icc_subset_Iic_self.trans (hId _ hy)⟩

/-- `N29_1.logSecants_spec` on an open, downward-closed set of times. -/
theorem logSecants_spec_of {I : Set ℝ} {f : ℝ → ℂ} (hIo : IsOpen I) (hIne : I.Nonempty)
    (hId : ∀ t ∈ I, Iic t ⊆ I) (hc : ContinuousOn f I) (hinj : InjOn f I)
    (hlo : Tendsto (Complex.re ∘ f) atBot atBot) :
    liftedSecants I f (logSecants I f) ∧
      ∀ t ∈ I, ∀ᶠ s in atBot, logSecants I f s t = (f t - f s).arg := by
  obtain ⟨b, hb⟩ := hIne
  let D : Set (ℝ × ℝ) := secantDomain I
  let B : ℝ × ℝ → ℂ := fun p => f p.2 - f p.1
  have hIc : Convex ℝ I := convex_iff_ordConnected.2 (ordConnected_of_down hId)
  have hDo : IsOpen D := (hIo.preimage continuous_fst).inter
    ((hIo.preimage continuous_snd).inter (isOpen_lt continuous_fst continuous_snd))
  have hDc : Convex ℝ D := by
    intro x hx y hy a c ha hc' hac
    refine ⟨?_, ?_, ?_⟩
    · simpa using hIc hx.1 hy.1 ha hc' hac
    · simpa using hIc hx.2.1 hy.2.1 ha hc' hac
    · have hx' : x.1 < x.2 := hx.2.2
      have hy' : y.1 < y.2 := hy.2.2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rcases eq_or_lt_of_le ha with h | h
      · have hc'' : 0 < c := by linarith
        simpa [← h] using mul_lt_mul_of_pos_left hy' hc''
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' h)
          (mul_le_mul_of_nonneg_left hy'.le hc')
  have hb1 : b - 1 ∈ I := hId b hb (show b - 1 ≤ b by linarith)
  have : ContractibleSpace D :=
    hDc.contractibleSpace ⟨(b - 1, b), hb1, hb, show b - 1 < b by linarith⟩
  have hBc : ContinuousOn B D :=
    (hc.comp continuous_snd.continuousOn fun p hp => hp.2.1).sub
      (hc.comp continuous_fst.continuousOn fun p hp => hp.1)
  have hne : ∀ p ∈ D, B p ≠ 0 := fun p hp => sub_ne_zero.2 (hinj.ne hp.2.1 hp.1 hp.2.2.ne')
  obtain ⟨L, hL, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := D) (show SimplyConnectedSpace D from inferInstance) hDo hBc (by
      rintro ⟨p, hp, h⟩
      exact hne p hp h)
  let G : Set (ℝ × ℝ) := {p ∈ D | 0 < (B p).re}
  let d : ℝ × ℝ → ℝ := fun p => (L p).im - (B p).arg
  have hd : ContinuousOn d G :=
    (Complex.continuous_im.comp_continuousOn (hL.mono inter_subset_left)).sub
      (Complex.continuousOn_arg.comp (hBc.mono inter_subset_left) fun p hp =>
        Complex.mem_slitPlane_iff.2 (Or.inl hp.2))
  have hint : ∀ p ∈ G, ∃ j : ℤ, d p = j * fullTurn := by
    intro p hp
    have heq : Complex.exp (L p) = Complex.exp (Complex.log (B p)) :=
      (hLexp hp.1).trans (Complex.exp_log (hne p hp.1)).symm
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
    refine ⟨j, ?_⟩
    have him := congrArg Complex.im hj
    simp [Complex.mul_im, Complex.log_im] at him
    simp only [d, fullTurn]
    linarith
  have low (t : ℝ) (ht : t ∈ I) : ∃ m : ℝ, Iio m ×ˢ uIcc b t ⊆ G := by
    have hK : uIcc b t ⊆ I := (ordConnected_of_down hId).uIcc_subset hb ht
    obtain ⟨v, hv, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
      (Complex.continuous_re.comp_continuousOn (hc.mono hK))
    obtain ⟨m, hm⟩ := eventually_atBot.1 (hlo.eventually (eventually_lt_atBot (f v).re))
    refine ⟨min m (min b t), fun p hp => ?_⟩
    have hpm : p.1 < m := hp.1.trans_le (min_le_left _ _)
    have hp1 : p.1 < min b t := hp.1.trans_le (min_le_right _ _)
    have hmin2 : min b t ≤ p.2 := by
      rcases Set.mem_uIcc.1 hp.2 with h | h
      · exact min_le_iff.2 (Or.inl h.1)
      · exact min_le_iff.2 (Or.inr h.1)
    have hp1I : p.1 ∈ I := hId b hb (hp1.le.trans (min_le_left _ _))
    have hpos : (f p.1).re < (f p.2).re :=
      (hm p.1 hpm.le).trans_le (hmin hp.2)
    exact ⟨⟨hp1I, hK hp.2, hp1.trans_le hmin2⟩, by simpa [B, Complex.sub_re] using sub_pos.2 hpos⟩
  obtain ⟨m₀, hm₀⟩ := low b hb
  let p₀ : ℝ × ℝ := (m₀ - 1, b)
  have hp₀ : p₀ ∈ Iio m₀ ×ˢ uIcc b b := ⟨by change m₀ - 1 < m₀; linarith, left_mem_uIcc⟩
  let a : ℝ → ℝ → ℝ := fun s t => (L (s, t)).im - d p₀
  have hnormalize : ∀ t ∈ I, ∀ᶠ s in atBot, a s t = (f t - f s).arg := by
    intro t ht
    obtain ⟨m, hm⟩ := low t ht
    filter_upwards [eventually_lt_atBot m, eventually_lt_atBot m₀] with s hs hs₀
    have h1 : d (s, t) = d (s, b) := N29_1.connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hd.mono hm)
      (fun p hp => hint p (hm hp)) ⟨hs, right_mem_uIcc⟩ ⟨hs, left_mem_uIcc⟩
    have h2 : d (s, b) = d p₀ := N29_1.connected_turn_constant
      (isPreconnected_Iio.prod isPreconnected_uIcc) (hd.mono hm₀)
      (fun p hp => hint p (hm₀ hp)) ⟨hs₀, left_mem_uIcc⟩ hp₀
    have h := h1.trans h2
    change (L (s, t)).im - (f t - f s).arg = d p₀ at h
    change (L (s, t)).im - d p₀ = (f t - f s).arg
    linarith
  obtain ⟨j, hj⟩ := hint p₀ (hm₀ hp₀)
  have ha : liftedSecants I f a := by
    refine ⟨(Complex.continuous_im.comp_continuousOn hL).sub continuousOn_const, fun p hp => ?_⟩
    have hexp : Complex.exp (L p) = B p := hLexp hp
    have hnorm : ‖B p‖ = Real.exp (L p).re := by rw [← hexp, Complex.norm_exp]
    have harg : ArgOf (L p).im (B p) := by
      refine ⟨hne p hp, ?_⟩
      rw [hnorm, ← hexp, Complex.exp_eq_exp_re_mul_sin_add_cos, cis, Complex.exp_mul_I]
      simp
    have ha' : a p.1 p.2 = (L p).im + (-j : ℤ) * fullTurn := by
      simp [a, hj, sub_eq_add_neg]
    rw [ha']
    exact (N29_1.argOf_add_int_mul (-j)).2 harg
  exact Classical.epsilon_spec (p := fun a => liftedSecants I f a ∧
    ∀ t ∈ I, ∀ᶠ s in atBot, a s t = (f t - f s).arg) ⟨a, ha, hnormalize⟩

/-- On a piece where the log-line secants are short, the projected secants are continuous lifts
of the projected secant directions (the `expTurn` correction). -/
theorem project_secants {b : Passage} {J : Set ℝ} (hJ : J ⊆ b.I)
    (h : liftedSecants b.I b.pos b.arg) (hc : ContinuousOn b.pos J) (hinj : InjOn b.pos J)
    (hq : ∀ s ∈ J, ∀ t ∈ J, s < t →
      0 < ((Complex.exp (b.pos t - b.pos s) - 1) / (b.pos t - b.pos s)).re) (z : ℂ) :
    liftedSecants J (b.project z).pos (b.project z).arg := by
  have hsub : secantDomain J ⊆ secantDomain b.I := fun p hp => ⟨hJ hp.1, hJ hp.2.1, hp.2.2⟩
  let d := fun p : ℝ × ℝ => b.pos p.2 - b.pos p.1
  let q := fun p => (Complex.exp (d p) - 1) / d p
  have hdc : ContinuousOn d (secantDomain J) :=
    (hc.comp continuous_snd.continuousOn fun p hp => hp.2.1).sub
      (hc.comp continuous_fst.continuousOn fun p hp => hp.1)
  have hdne (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : d p ≠ 0 :=
    sub_ne_zero.2 (hinj.ne hp.2.1 hp.1 hp.2.2.ne')
  have hqc : ContinuousOn q (secantDomain J) :=
    ((Complex.continuous_exp.comp_continuousOn hdc).sub continuousOn_const).div hdc hdne
  have hqpos (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : 0 < (q p).re := hq p.1 hp.1 p.2 hp.2.1 hp.2.2
  have hqarg : ContinuousOn (fun p => (q p).arg) (secantDomain J) :=
    Complex.continuousOn_arg.comp hqc fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (hqpos p hp))
  have hrewrite (p : ℝ × ℝ) (hp : p ∈ secantDomain J) :
      (b.project z).arg p.1 p.2 = b.arg p.1 p.2 + ((b.pos p.1).im + (q p).arg) := by
    simp [Passage.project, expTurn, q, d, hinj.ne hp.1 hp.2.1 hp.2.2.ne]
  refine ⟨((h.1.mono hsub).add ((Complex.continuous_im.comp_continuousOn
      (hc.comp continuous_fst.continuousOn fun p hp => hp.1)).add hqarg)).congr hrewrite,
    fun p hp => ?_⟩
  rw [hrewrite p hp]
  have heq : (b.project z).pos p.2 - (b.project z).pos p.1 =
      d p * (Complex.exp (b.pos p.1) * q p) := by
    change Complex.exp (b.pos p.2) + z - (Complex.exp (b.pos p.1) + z) = _
    have hne := hdne p hp
    dsimp only [d, q] at hne ⊢
    rw [Complex.exp_sub]
    field_simp [hne, Complex.exp_ne_zero]
    ring
  rw [heq]
  have hqne : q p ≠ 0 := fun he => by simpa [he] using hqpos p hp
  exact N29_1.argOf_product (h.2 p (hsub hp))
    (N29_1.argOf_product (N29_1.argOf_exp_im _) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩)

/-- If `exp ∘ v` converges late to `w ≠ 0` and `v` is continuous on a late interval, then `v`
converges late. -/
theorem tendsto_of_exp_tendsto {I : Set ℝ} {v : ℝ → ℂ} {u₀ : ℝ} (hu₀ : u₀ ∈ I)
    (hJ : (I ∩ Ioi u₀).OrdConnected) (hc : ContinuousOn v (I ∩ Ioi u₀)) {w : ℂ} (hw : w ≠ 0)
    (hlim : Tendsto (fun t => Complex.exp (v t)) (late I) (𝓝 w)) :
    ∃ L : ℂ, Tendsto v (late I) (𝓝 L) := by
  rcases (late I).eq_or_neBot with hbot | hne
  · exact ⟨0, by rw [hbot]; exact tendsto_bot⟩
  have hIne : I.Nonempty := ⟨u₀, hu₀⟩
  set S : Set ℂ := {ζ | ζ / w ∈ Complex.slitPlane} with hSdef
  obtain ⟨hLc, hLexp⟩ := LiftInj.slit_log hw
  set Lw : ℂ → ℂ := fun ζ => Complex.log (ζ / w) + Complex.log w with hLwdef
  have hSo : IsOpen S := Complex.isOpen_slitPlane.preimage (continuous_id.div_const w)
  have hwS : w ∈ S := by
    show w / w ∈ Complex.slitPlane
    rw [div_self hw]; exact Complex.one_mem_slitPlane
  have hev : {t | t ∈ I ∩ Ioi u₀ ∧ Complex.exp (v t) ∈ S} ∈ late I := by
    filter_upwards [TermIndex.tail_mem_late hu₀, hlim (hSo.mem_nhds hwS)] with t h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨s, hsI, hsub⟩ := (TermIndex.mem_late_iff hIne).1 hev
  have hTeq : I ∩ Ioi s = (I ∩ Ioi u₀) ∩ Ioi s := by
    ext t
    exact ⟨fun ht => ⟨(hsub ht).1, ht.2⟩, fun ht => ⟨ht.1.1, ht.2⟩⟩
  have hT : IsPreconnected (I ∩ Ioi s) := by
    rw [hTeq]; exact (hJ.inter ordConnected_Ioi).isPreconnected
  have hTJ : ∀ t ∈ I ∩ Ioi s, t ∈ I ∩ Ioi u₀ := fun t ht => (hsub ht).1
  let δ : ℝ → ℂ := fun t => v t - Lw (Complex.exp (v t))
  have hδc : ContinuousOn δ (I ∩ Ioi s) := by
    refine (hc.mono hTJ).sub (hLc.comp (Complex.continuous_exp.comp_continuousOn (hc.mono hTJ))
      fun t ht => (hsub ht).2)
  have hδint : ∀ t ∈ I ∩ Ioi s, ∃ n : ℤ, δ t = n * (2 * π * Complex.I) :=
    fun t ht => LiftInj.exists_int_of_exp_eq rfl (hLexp _ (hsub ht).2)
  have hδint' : ∀ t ∈ I ∩ Ioi s, ∃ n : ℤ, (δ t).im = n * fullTurn := by
    intro t ht
    obtain ⟨n, hn⟩ := hδint t ht
    refine ⟨n, ?_⟩
    rw [hn, show ((n : ℂ) * (2 * π * Complex.I)) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.mul_I_im, Complex.ofReal_re]
    rfl
  have hδre : ∀ t ∈ I ∩ Ioi s, (δ t).re = 0 := by
    intro t ht
    obtain ⟨n, hn⟩ := hδint t ht
    rw [hn, show ((n : ℂ) * (2 * π * Complex.I)) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  obtain ⟨t₀, ht₀⟩ := hne.nonempty_of_mem (TermIndex.tail_mem_late hsI)
  have hconst : ∀ t ∈ I ∩ Ioi s, δ t = δ t₀ := by
    intro t ht
    have him : (δ t).im = (δ t₀).im := N29_1.connected_turn_constant hT
      (Complex.continuous_im.comp_continuousOn hδc) hδint' ht ht₀
    exact Complex.ext ((hδre t ht).trans (hδre t₀ ht₀).symm) him
  refine ⟨Lw w + δ t₀, ?_⟩
  have hLat : ContinuousAt Lw w := hLc.continuousAt (hSo.mem_nhds hwS)
  have hcomp : Tendsto (fun t => Lw (Complex.exp (v t)) + δ t₀) (late I) (𝓝 (Lw w + δ t₀)) :=
    (hLat.tendsto.comp hlim).add_const (δ t₀)
  refine hcomp.congr' ?_
  filter_upwards [TermIndex.tail_mem_late hsI] with t ht
  have h1 := hconst t ht
  have h2 : δ t = v t - Lw (Complex.exp (v t)) := rfl
  rw [h2] at h1
  rw [← h1]
  ring

/-- **e4 (a′).** A projected log line with continuous injective log path on an open,
downward-closed set of times, landing late at a real `x ≠ z` from the upper half plane, has a
terminal index. -/
theorem exists_terminalIndex_project {b : Passage} {z : ℂ} {x : ℝ} (hIo : IsOpen b.I)
    (hIne : b.I.Nonempty) (hId : ∀ t ∈ b.I, Iic t ⊆ b.I) (hc : ContinuousOn b.pos b.I)
    (hinj : InjOn b.pos b.I) (hlo : Tendsto (Complex.re ∘ b.pos) atBot atBot)
    (harg : b.arg = logSecants b.I b.pos)
    (hH : ∀ᶠ u in late b.I, (b.project z).pos u ∈ IGBlueprint.H) (hxz : (x : ℂ) ≠ z)
    (hlim : Tendsto (b.project z).pos (late b.I) (𝓝 (x : ℂ))) :
    ∃ j : ℤ, (b.project z).terminalIndex x j := by
  have hspec := (logSecants_spec_of hIo hIne hId hc hinj hlo).1
  rw [← harg] at hspec
  rcases (late b.I).eq_or_neBot with hbot | hne
  · refine ⟨0, hlim, ?_⟩
    change ∀ᶠ u in late b.I, _
    rw [hbot]
    exact Filter.eventually_bot
  obtain ⟨u₁, hu₁⟩ := hIne
  have hOC : b.I.OrdConnected := ordConnected_of_down hId
  have hexp : Tendsto (fun t => Complex.exp (b.pos t)) (late b.I) (𝓝 ((x : ℂ) - z)) := by
    have := hlim.sub_const z
    refine this.congr' (Eventually.of_forall fun t => ?_)
    change Complex.exp (b.pos t) + z - z = Complex.exp (b.pos t)
    ring
  obtain ⟨L, hL⟩ := tendsto_of_exp_tendsto hu₁ (hOC.inter ordConnected_Ioi)
    (hc.mono inter_subset_left) (sub_ne_zero.2 hxz) hexp
  obtain ⟨ε, hε, hpos⟩ := N29_1.exp_slope_pos
  have hev : {u | u ∈ b.I ∧ b.pos u ∈ Metric.ball L (ε / 2) ∧
      (b.project z).pos u ∈ IGBlueprint.H} ∈ late b.I := by
    have hI : b.I ∈ late b.I := Filter.mem_of_superset (TermIndex.tail_mem_late hu₁)
      inter_subset_left
    filter_upwards [hI, hL (Metric.ball_mem_nhds L (half_pos hε)), hH] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨u₀, hu₀I, hsub⟩ := (TermIndex.mem_late_iff ⟨u₁, hu₁⟩).1 hev
  set J := b.I ∩ Ioi u₀ with hJdef
  have hJ : J ⊆ b.I := inter_subset_left
  have hball : ∀ u ∈ J, b.pos u ∈ Metric.ball L (ε / 2) := fun u hu => (hsub hu).2.1
  have hsec := project_secants hJ hspec (hc.mono hJ) (hinj.mono hJ) (fun s hs t ht hst => by
    have hne : b.pos t - b.pos s ≠ 0 := sub_ne_zero.2 (hinj.ne (hJ ht) (hJ hs) hst.ne')
    refine hpos _ ?_ hne
    have h1 := hball s hs
    have h2 := hball t ht
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2
    calc ‖b.pos t - b.pos s‖ = ‖(b.pos t - L) - (b.pos s - L)‖ := by congr 1; ring
      _ ≤ ‖b.pos t - L‖ + ‖b.pos s - L‖ := norm_sub_le _ _
      _ < ε := by linarith) z
  have hpc : ContinuousOn (b.project z).pos J :=
    (Complex.continuous_exp.comp_continuousOn (hc.mono hJ)).add continuousOn_const
  exact TermIndex.exists_terminalIndex (a := b.project z) hu₀I (hOC.inter ordConnected_Ioi)
    hpc hsec.1 (fun u hu t ht hut => hsec.2 (u, t) ⟨hu, ht, hut⟩) (fun u hu => (hsub hu).2.2)
    hlim

end LiveSecants

end IGBlueprint.Lib.N27_1
