import IGBlueprint.Lib.N43_4FinMmb

/-!
# Node 43.4: the order of the contacts of the second arc

`Ord`: for two contacts of a curve with one shore, the later one is nearer to `0` and at a negative cumulative, or farther out and at a
cumulative above the critical one. `two_ord`: the two arcs of the positive colour after a wrong landing have this order, by the records of the
stage in the slit and the values of the outgoing word at its contacts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Cho
open IGBlueprint.Lib.N42_1Fin (StrandOK)

local notation "𝕀" => unitInterval

/-- **The order of the contacts with the shore `e`.** -/
def Ord (K : ℝ) (w : Word) (e : Side) (T : Curve) : Prop :=
  ∀ σ τ : ℝ, 0 < σ → σ < τ → τ < 1 → ∀ y ∈ e.ray, ∀ x ∈ e.ray, T.run σ = realPt y → T.run τ = realPt x →
    (w.cum e |x| < 0 ∧ |x| < |y|) ∨ (crit K < w.cum e |x| ∧ |y| < |x|)

variable {a : ArmInput} {l : ArmSlit} {Φ : ℂ → ℂ} {τ : ℂ → ℝ}

theorem Pln.monoL (P : Pln a Φ τ l.opening l.seed l.other) : StrictMonoOn (fun r : ℝ => (Φ r).re) (Iio 0) := by
  intro r hr r' hr' h
  have hr0 : r < 0 := hr
  have h0 : (Φ (0 : ℝ)).re = a.x := by rw [P.at0, Complex.ofReal_re]
  have key : ∀ u v : ℝ, u ≤ 0 → v < 0 → (Φ u).re = (Φ v).re → u = v := fun u v hu hv e => by
    have e' : Φ u = Φ v := Complex.ext e (by rw [(P.realL u hu).1, (P.realL v hv.le).1])
    refine P.injO (Φ v) (P.realL v hv.le).1 (fun e2 => ?_) u v e' rfl
    have := P.ltL v hv
    rw [e2, Complex.ofReal_re] at this; exact lt_irrefl _ this
  have hinj : InjOn (fun r : ℝ => (Φ r).re) (Icc r 0) := fun u hu v hv e => by
    rcases hv.2.lt_or_eq with h1 | h1
    · exact key u v hu.2 h1 e
    · rcases hu.2.lt_or_eq with h2 | h2
      · exact (key v u hv.2 h2 e.symm).symm
      · rw [h1, h2]
  exact (cont_re P).continuousOn.strictMonoOn_of_injOn_Icc hr0.le (by show (Φ r).re ≤ (Φ (0 : ℝ)).re; rw [h0]; exact (P.ltL r hr0).le) hinj
    ⟨le_rfl, hr0.le⟩ ⟨h.le, le_of_lt hr'⟩ h

theorem Pln.monoR (P : Pln a Φ τ l.opening l.seed l.other) : StrictMonoOn (fun r : ℝ => (Φ r).re) (Ioi l.other) := by
  intro r hr r' hr' h
  have hr0 : l.other < r' := hr'
  have h0 : (Φ (l.other : ℝ)).re = a.x := by rw [P.atT, Complex.ofReal_re]
  have key : ∀ u v : ℝ, l.other ≤ u → l.other < v → (Φ u).re = (Φ v).re → u = v := fun u v hu hv e => by
    have e' : Φ u = Φ v := Complex.ext e (by rw [(P.realR u hu).1, (P.realR v hv.le).1])
    refine P.injO (Φ v) (P.realR v hv.le).1 (fun e2 => ?_) u v e' rfl
    have := P.ltR v hv
    rw [e2, Complex.ofReal_re] at this; exact lt_irrefl _ this
  have hinj : InjOn (fun r : ℝ => (Φ r).re) (Icc l.other r') := fun u hu v hv e => by
    rcases hv.1.lt_or_eq with h1 | h1
    · exact key u v hu.1 h1 e
    · rcases hu.1.lt_or_eq with h2 | h2
      · exact (key v u hv.1 h2 e.symm).symm
      · rw [← h1, ← h2]
  exact (cont_re P).continuousOn.strictMonoOn_of_injOn_Icc hr0.le
    (by show (Φ (l.other : ℝ)).re ≤ (Φ r').re; rw [h0]; exact (P.ltR r' hr0).le) hinj ⟨le_of_lt hr, h.le⟩ ⟨hr0.le, le_rfl⟩ h

theorem pre_mono {s t : ℝ} (hst : s < t) (ht : t < l.q) : pre l s < pre l t := by
  have h1 : 0 < l.q - t := by linarith
  have := inv_strictAnti₀ h1 (show l.q - t < l.q - s by linarith)
  unfold pre; linarith

/-- The contacts before `0` go to the points below the landing point, in the same order. -/
theorem real_low (h : Arc a) (hl : l.valid a) {c : ℝ} (hc : c < 0) : l.realAt c < a.x ∧ ∀ c' < 0, c < c' → l.realAt c < l.realAt c' := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  have hq := q_pos P
  have h1 := pre_neg P hc
  refine ⟨by rw [realAt_eq hf (by linarith)]; exact P.ltL _ h1.2, fun c' hc' hcc => ?_⟩
  rw [realAt_eq hf (by linarith), realAt_eq hf (by linarith)]
  exact Pln.monoL P h1.2 (pre_neg P hc').2 (pre_mono hcc (by linarith))

/-- The contacts beyond `M other` go to the points beyond the landing point, in the same order. -/
theorem real_far (h : Arc a) (hl : l.valid a) {c : ℝ} (hc : l.M l.other < c) (hcq : c < l.q) :
    a.x < l.realAt c ∧ ∀ c' < l.q, c < c' → l.realAt c < l.realAt c' := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  have h1 : l.other < pre l c := pre_far hc hcq
  refine ⟨by rw [realAt_eq hf hcq.ne]; exact P.ltR _ h1, fun c' hc' hcc => ?_⟩
  rw [realAt_eq hf hcq.ne, realAt_eq hf hc'.ne]
  exact Pln.monoR P h1 (pre_far (hc.trans hcc) hc') (pre_mono hcc hc')

/-- **The cumulatives at a contact** of the stage in the slit. -/
theorem cum_contact (hK : 8 ≤ a.K) (hw : a.w.twoEnded a.K) (h : Arc a) (hl : l.valid a) (hs : (l.steps a).valid) {c : ℝ}
    (hx : 0 < l.realAt c) (hb : l.realAt c ∉ a.w.breaks) (hv : ∀ s : Side, c ∈ s.ray → (l.word a).cum s |c| < avoid a.k) :
    (c < 0 → a.w.cum .right |l.realAt c| < 0) ∧ (l.M l.other < c → c < l.q → crit a.K < a.w.cum .right |l.realAt c|) := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  have hk0 : 0 < a.k := (dual_flowing hK).1.1
  have hkK : a.k * a.K = 16 := div_mul_cancel₀ _ (by linarith : a.K ≠ 0)
  have hq := q_pos P
  have hM : 0 < l.M l.other := (seed_pos P).trans (seed_lt P)
  have hnear : c ≠ l.q → ∀ᶠ t in 𝓝 c, a.w.cum .right |l.realAt t| = a.w.cum .right |l.realAt c| := fun hc =>
    (tendsto_realAt P hf hc).eventually (cum_near (e := .right) hw.1.1 (show 0 < (1 : ℝ) * l.realAt c by linarith) hb)
  unfold avoid at hv
  refine ⟨fun hc => ?_, fun hc hcq => ?_⟩
  · have h1 := hv .left (show 0 < (-1 : ℝ) * c by linarith)
    rw [abs_of_neg hc] at h1
    have h2 := word_left hk0 hs (r := -c) (by linarith)
    rw [neg_neg] at h2
    obtain ⟨t, ⟨h3, h4⟩, h5⟩ := ((h2.and (nhdsWithin_le_nhds (hnear (by linarith)))).and self_mem_nhdsWithin).exists
    have h5' : t < c := h5
    rw [h3, cum1 P (by linarith), h4] at h1
    by_contra hcon
    nlinarith [mul_nonneg hk0.le (not_lt.1 hcon)]
  · have hc0 : 0 < c := hM.trans hc
    have h1 := hv .right (show 0 < (1 : ℝ) * c by linarith)
    rw [abs_of_pos hc0] at h1
    obtain ⟨t, ⟨h3, h4⟩, h5⟩ := (((word_right hk0 hs hc0.le).and (nhdsWithin_le_nhds (hnear hcq.ne))).and (Ioo_mem_nhdsGT hcq)).exists
    rw [h3, cum4 P (hc.trans h5.1) h5.2, h4] at h1
    unfold crit
    by_contra hcon
    have h6 := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hk0.le
    nlinarith

/-- **The two arcs have the order.** -/
theorem two_ord (hK : 8 ≤ a.K) (hw : a.w.twoEnded a.K) (hA : Arc a) (hS : Second a ∅) (hO : StrandOK a.k (a.slit.word a) (a.slit.stage a))
    {E : Finset ℝ} {t : ℝ≥0} (hR : Reaches (a.slit.stage a) (a.slit.M a.slit.other) a.slit.q E t) : Ord a.K a.w .right (two a) := by
  obtain ⟨φ, hφ0, hφt, hφ, -⟩ := tail_timed_zero hA hS.valid hR
  have hg := hO.reg.gen
  have hl := hS.valid
  set l := a.slit with hldef
  set y₀ := l.stage a with hy₀
  have hst : a.first.start ≠ a.first.finish := fun e => absurd (hA.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e) zero_ne_one
  have hen : (l.tail a).start ≠ (l.tail a).finish := fun e => by
    rw [hS.start, hS.finish, hA.finish] at e
    have e' : (a.x : ℂ) = _ := OnePoint.coe_injective e
    have := hA.pos
    rw [Complex.ofReal_inj.1 e'] at this
    exact lt_asymm this hS.shore
  obtain ⟨p₀, q0, q1, q2, ψ, k1, k2, k3, k4, k5⟩ := join_second hS.start.symm hst hen hS.simple
  have hsT : (two a).Simple := hS.simple
  have hm : MapsTo l.chart half half := fun p hp => by
    have : l.chart p ∈ l.chart '' half := ⟨p, hp, rfl⟩
    rw [chart_half hl] at this; exact this.1
  have hTp : (two a).run p₀ = realPt a.x := by
    rw [← hA.finish, ← hS.start]
    refine (k5 p₀ ⟨le_rfl, q1.le⟩).symm.trans ?_
    rw [k2]; rfl
  -- a contact is not on the first part
  have hfirst : ∀ σ, 0 < σ → ∀ y : ℝ, (two a).run σ = realPt y → p₀ ≤ σ := fun σ h0 y e => by
    by_contra hcon
    have hσ : σ < p₀ := not_le.1 hcon
    have h1 : realPt y ∈ a.first.trace := by rw [← q2, ← e]; exact ⟨σ, ⟨h0.le, hσ.le⟩, rfl⟩
    obtain ⟨s, hs, e'⟩ := h1
    have hn := real_not_half y
    rcases hs.1.eq_or_lt with e0 | e0
    · exact hn (by rw [← e', ← e0]; exact ⟨a.z, hA.seed, hA.start.symm⟩)
    rcases hs.2.eq_or_lt with e1 | e1
    · have h2 : (two a).run σ = (two a).run p₀ := by
        rw [hTp, ← hA.finish, e, ← e', e1]; rfl
      exact hσ.ne (hsT ⟨h0.le, (hσ.trans q1).le⟩ ⟨q0.le, q1.le⟩ h2)
    · exact hn (by rw [← e']; exact hA.inside ⟨s, ⟨e0, e1⟩, rfl⟩)
  -- a contact on the second part
  have hsecond : ∀ σ, p₀ < σ → σ < 1 → ∀ y : ℝ, 0 < y → (two a).run σ = realPt y → ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < y₀.life ∧ φ s = ψ σ ∧
      ∃ c : ℝ, y₀.η s = c ∧ l.realAt c = y ∧ (c < 0 ∨ c ∈ Ioo (l.M l.other) l.q) := fun σ h0 h1 y hy e => by
    have mσ : σ ∈ Icc p₀ 1 := ⟨h0.le, h1.le⟩
    have m1 : ψ σ ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← k2]; exact k1 ⟨le_rfl, q1.le⟩ mσ h0, by rw [← k3]; exact k1 mσ ⟨q1.le, le_rfl⟩ h1⟩
    obtain ⟨s, ls, es⟩ := hφ.surj _ m1
    have er : l.chart (pt (y₀.η s)) = realPt y := by
      rw [← hφ.run s ls (by rw [es]; exact m1), es, ← e]; exact k5 σ mσ
    have hs0 : 0 < s := pos_iff_ne_zero.2 fun e0 => by
      rw [e0, hφ0] at es; exact m1.1.ne es
    have hst : s < t := by
      by_contra hcon
      have h3 := hφ.mono.monotoneOn (show (t : ℝ≥0∞) < _ from (ENNReal.coe_le_coe.2 (not_lt.1 hcon)).trans_lt ls) ls (not_lt.1 hcon)
      rw [hφt, es] at h3
      exact absurd m1.2 (not_lt.2 h3)
    rcases hR.before s ⟨hs0, hst⟩ with h3 | ⟨c, hc, h4⟩
    · exact absurd (hm ⟨_, h3, rfl⟩) (by rw [er]; exact real_not_half y)
    · refine ⟨s, hs0, ls, es, c, hc, ?_, h4⟩
      have h5 : l.chart (realPt c) = realPt y := by rw [← er, hc]; rfl
      show (value (l.chart (realPt c))).re = y
      rw [h5]; exact Complex.ofReal_re y
  intro σ τ h0 hst h1 y hy x hx ey ex
  have hy0 : 0 < y := by have : 0 < (1 : ℝ) * y := hy; linarith
  have hx0 : 0 < x := by have : 0 < (1 : ℝ) * x := hx; linarith
  have hpσ := hfirst σ h0 y ey
  obtain ⟨s, s0, sl, es, c, hc, ec, hcc⟩ := hsecond τ (hpσ.trans_lt hst) h1 x hx0 ex
  have hxb : x ∉ a.w.breaks := fun hb => Set.disjoint_left.1 hS.avoids ⟨τ, ⟨(h0.trans hst).le, h1.le⟩, rfl⟩
    (Or.inr ⟨x, by simpa using hb, ex.symm⟩)
  have hcum := cum_contact hK hw hA hl hS.steps (c := c) (by rw [ec]; exact hx0) (by rw [ec]; exact hxb)
    fun e he => (hO.visit s s0 sl.le e c he hc).2
  rw [ec] at hcum
  rw [abs_of_pos hy0]
  nth_rewrite 2 [abs_of_pos hx0]
  nth_rewrite 3 [abs_of_pos hx0]
  -- the earlier contact
  have hearly : y = a.x ∨ ∃ s' : ℝ≥0, 0 < s' ∧ s' < s ∧ ∃ c' : ℝ, y₀.η s' = c' ∧ l.realAt c' = y ∧ (c' < 0 ∨ c' ∈ Ioo (l.M l.other) l.q) := by
    rcases hpσ.eq_or_lt with e | e
    · left
      rw [← e, hTp] at ey
      exact_mod_cast (OnePoint.coe_injective ey.symm : (y : ℂ) = a.x)
    · right
      obtain ⟨s', s0', sl', es', h2⟩ := hsecond σ e (hst.trans h1) y hy0 ey
      refine ⟨s', s0', not_le.1 fun h3 => ?_, h2⟩
      have h4 := hφ.mono.monotoneOn sl sl' h3
      rw [es, es'] at h4
      exact absurd (k1 ⟨e.le, (hst.trans h1).le⟩ ⟨(e.trans hst).le, h1.le⟩ hst) (not_lt.2 h4)
  have hM : 0 < l.M l.other := by
    obtain ⟨Φ, τ', P, hf⟩ := pln_of_valid hA hl
    exact (seed_pos P).trans (seed_lt P)
  rcases hcc with h2 | h2
  · left
    refine ⟨hcum.1 h2, ?_⟩
    have h3 := (real_low hA hl h2).1
    rw [ec] at h3
    rcases hearly with e | ⟨s', s0', hss, c', hc', ec', h4 | h4⟩
    · rw [e]; exact h3
    · have h5 := (N2_8.record_left hg.1 hO.reg.fr.1 hO.reg.zero hO.reg.inj s0 sl.le (X := -c) (by linarith) (by rw [neg_neg]; exact hc)).2.2 s' hss
        (by rw [hc', Complex.ofReal_im])
      rw [hc, hc', Complex.ofReal_re, Complex.ofReal_re] at h5
      have h6 : (-1 : ℝ) * c' < -1 * c := h5
      have := (real_low hA hl h2).2 c' h4 (by linarith)
      rwa [ec, ec'] at this
    · have := (real_far hA hl h4.1 h4.2).1
      rw [ec'] at this; exact h3.trans this
  · right
    refine ⟨hcum.2 h2.1 h2.2, ?_⟩
    have h3 := (real_far hA hl h2.1 h2.2).1
    rw [ec] at h3
    rcases hearly with e | ⟨s', s0', hss, c', hc', ec', h4 | h4⟩
    · rw [e]; exact h3
    · have := (real_low hA hl h4).1
      rw [ec'] at this; exact this.trans h3
    · have h5 := (N2_8.record_right hg.1 hO.reg.fr.1 hO.reg.zero hO.reg.inj s0 sl.le (hM.trans h2.1) hc).2.2 s' hss
        (by rw [hc', Complex.ofReal_im])
      rw [hc, hc', Complex.ofReal_re, Complex.ofReal_re] at h5
      have h6 : (1 : ℝ) * c' < 1 * c := h5
      have := (real_far hA hl h4.1 h4.2).2 c h2.2 (by linarith)
      rwa [ec, ec'] at this

end IGBlueprint.Lib.N43_4Fin
