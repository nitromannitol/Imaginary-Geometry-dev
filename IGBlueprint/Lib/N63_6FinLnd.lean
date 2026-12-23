import IGBlueprint.Lib.N63_6FinTwo

/-!
# Node 63.6: both chords land beyond the far point together

`Two.land`: if the first path lands beyond the far point inside the window, so does the second, at the same point of the charts, and up
to the landings both paths are the same in the charts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.StrongMarkov (cl cl_mem segment_eq_part)

variable {k r s : ℝ} {φ θ φ' θ' : ℂ → ℂ} {w w' : Word} {a a' : Stage} {f f' : HField} {V : Set (Word × (Curve × HField))}

theorem path_time (h : Reg w a) (hl : a.life = ⊤) {z : ℂ} : pt z ∈ a.path.trace ↔ ∃ t, a.η t = z := by
  have hpos : 0 < a.life := by rw [hl]; exact ENNReal.zero_lt_top
  constructor
  · rintro ⟨T, hT, h1⟩
    have hT1 : T < 1 := lt_of_le_of_ne hT.2 fun h2 => by
      rw [h2] at h1
      exact OnePoint.infty_ne_coe _ (((h.path_facts hpos hl).2.1).symm.trans h1)
    obtain ⟨e, -, -, he⟩ := N4_6LandingDensity.exists_alive_time_of_run h.gen h.fr.1 h.zero hpos ⟨hT.1, hT1⟩
    exact ⟨e, OnePoint.coe_injective (he.symm.trans h1)⟩
  · rintro ⟨t, rfl⟩
    have h1 := (seg_trace h t).2 ⟨t, le_rfl, rfl⟩
    rw [segment_eq_part h.gen hl, N15_1.trace_part _ le_rfl (cl_mem a t).1 (cl_mem a t).2] at h1
    obtain ⟨x, hx, h2⟩ := h1
    exact ⟨x, ⟨hx.1, hx.2.trans (cl_mem a t).2⟩, h2⟩

theorem inv_cont {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (ball 0 1)) (hi : InjOn L (ball 0 1)) {ι : Type*} {l : Filter ι} {g : ι → ℂ}
    (hg : ∀ᶠ i in l, g i ∈ ball (0:ℂ) 1) {v : ℂ} (hv : v ∈ ball (0:ℂ) 1) (h : Tendsto (fun i => L (g i)) l (𝓝 (L v))) :
    Tendsto g l (𝓝 v) := by
  set e := QuantumZipper.CA.univalentOPH isOpen_ball hL hi
  have he : ∀ z ∈ ball (0:ℂ) 1, e.symm (L z) = z := fun z hz =>
    QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball hL hi hz
  have h1 : ContinuousAt e.symm (L v) := e.symm.continuousAt (by
    show L v ∈ e.target
    rw [QuantumZipper.CA.univalentOPH_target]; exact ⟨v, hv, rfl⟩)
  have h2 := h1.tendsto.comp h
  rw [he v hv] at h2
  exact h2.congr' (hg.mono fun i hi => he _ hi)

/-- **Both chords land together.** -/
theorem Two.land (T : Two k r s φ θ φ' θ' w w' a a' f f' V) {τ : ℝ≥0} {x : ℝ} (L : Land r w a τ x)
    (h2 : ∀ u ≤ τ, tm r (a.η u) ∈ φ '' ball 0 1) : ∃ τ' x', Land s w' a' τ' x' ∧ Same r s φ φ' a a' τ τ' := by
  obtain ⟨c, hc, hφ, hφ'⟩ := T.cor
  have hc1 : c ∈ Ioo (-1:ℝ) 1 := ⟨hc.1, hc.2.trans one_pos⟩
  have hr := T.rpos
  have hs := T.spos
  have hne' : ∀ {z : ℂ}, (z.im = 0 → z.re < s) → z ≠ s := fun h h1 => by
    have := h (by rw [h1]; simp); rw [h1, ofReal_re] at this; exact lt_irrefl _ this
  have hP := fun t (ht : t < τ) => T.piece (t := t) (fun u hu => L.first u (hu.trans_lt ht)) (fun u hu => h2 u (hu.trans ht.le))
  choose! t' ht1 ht2 using hP
  -- the landing point
  obtain ⟨v, hv, hvx⟩ := h2 τ le_rfl
  have hvr : v.im = 0 := by
    refine im_zero_of (of_sym T.S) hv ?_
    rw [hvx, L.place, tm_real]; exact ofReal_im _
  have hv1 : v.re ∈ Ioo (-1:ℝ) 1 := abs_lt.1 ((abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hv))
  have ev : v = ((v.re:ℝ):ℂ) := Complex.ext rfl (by simp [hvr])
  have hlt : v.re < c := by
    have h3 : (φ v).re < -r := by
      rw [hvx, L.place, tm_real, ofReal_re, div_lt_iff_of_neg (by linarith [L.far])]
      nlinarith [L.far, L.pos]
    by_contra hn
    have h4 := T.S.mono.monotoneOn hc1 hv1 (not_lt.1 hn)
    simp only [hφ, ofReal_re, ← ev] at h4
    linarith
  have hy : (φ' v).re < -s := by
    have h4 := T.S'.mono hv1 hc1 hlt
    simpa only [hφ', ofReal_re, ← ev] using h4
  have hyr : φ' v = (((φ' v).re:ℝ):ℂ) := by
    have := T.S'.real hv1; rwa [← ev] at this
  have hyn : φ' v ≠ -s := fun h => by rw [h] at hy; simp at hy
  obtain ⟨x', hx'⟩ : ∃ x' : ℝ, x' = s*(φ' v).re/(s+(φ' v).re) := ⟨_, rfl⟩
  have hx'e : ti s (φ' v) = x' := by rw [hx', ← ti_real, ← hyr]
  have hx's : s < x' := by
    rw [hx', lt_div_iff_of_neg (by linarith)]; nlinarith
  -- the matched points before the landing
  have hW : ∀ t, t < τ → ∃ z ∈ ball (0:ℂ) 1, tm r (a.η t) = φ z ∧ ∃ u' ≤ t' t, a'.η u' = ti s (φ' z) := by
    intro t ht
    obtain ⟨z, hz, -, h3, u', hu', h4⟩ := (ht1 t ht).fwd t le_rfl
    exact ⟨z, hz, h3, u', hu', by rw [← h4, ti_tm hs (hne' (ht2 t ht u' hu'))]⟩
  choose! Z hZ1 hZ2 U hU1 hU2 using hW
  have hNB : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, L.time⟩
  have hev : ∀ᶠ t in 𝓝[<] τ, t < τ := self_mem_nhdsWithin
  have hZt : Tendsto Z (𝓝[<] τ) (𝓝 v) := by
    refine inv_cont T.S.hol T.S.inj (hev.mono hZ1) hv ?_
    have h3 : Tendsto (fun t => tm r (a.η t)) (𝓝[<] τ) (𝓝 (φ v)) := by
      rw [hvx]
      exact ((tm_diff (L.pastne le_rfl)).continuousAt.tendsto.comp (T.reg.cont.tendsto τ)).mono_left nhdsWithin_le_nhds
    exact h3.congr' (hev.mono hZ2)
  have hηt : Tendsto (fun t => a'.η (U t)) (𝓝[<] τ) (𝓝 (x':ℂ)) := by
    have h3 : ContinuousAt (fun z => ti s (φ' z)) v :=
      (ti_diff hyn).continuousAt.comp (T.S'.hol.differentiableAt (isOpen_ball.mem_nhds hv)).continuousAt
    have h4 := h3.tendsto.comp hZt
    rw [hx'e] at h4
    exact h4.congr' (hev.mono fun t ht => (hU2 t ht).symm)
  obtain ⟨τ', hτ'⟩ : ∃ τ', a'.η τ' = x' := by
    refine (path_time T.reg' T.life').1 ((N37_3.isCompact_trace a'.path).isClosed.mem_of_tendsto
      ((OnePoint.continuous_coe.tendsto _).comp hηt) (Eventually.of_forall fun t => ?_))
    exact (path_time T.reg' T.life').2 ⟨_, rfl⟩
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a'.life := fun t => by rw [T.life']; exact le_top
  have hbig : ∀ t < τ, t' t < τ' := by
    intro t ht
    by_contra hn
    have := ht2 t ht τ' (not_lt.1 hn) (by rw [hτ']; simp)
    rw [hτ', ofReal_re] at this; linarith
  have hall' : ∀ u' < τ', ∃ t < τ, u' ≤ t' t := by
    intro u' hu'
    by_contra hn
    push Not at hn
    have h3 : (x':ℂ) ∈ a'.η '' Icc 0 u' := by
      refine (isCompact_Icc.image T.reg'.cont).isClosed.mem_of_tendsto hηt (hev.mono fun t ht => ?_)
      exact ⟨U t, ⟨zero_le, (hU1 t ht).trans (hn t ht).le⟩, rfl⟩
    obtain ⟨y, hy, h4⟩ := h3
    have h5 := T.reg'.inj (hall y) (hall τ') (h4.trans hτ'.symm)
    rw [h5] at hy; exact absurd hy.2 (not_le.2 hu')
  have htmx : tm s (a'.η τ') = φ' v := by rw [hτ', ← hx'e, tm_ti hs hyn]
  refine ⟨τ', x', ⟨hs, T.reg', T.life', ?_, hτ', hx's, fun u' hu' => ?_⟩, fun u hu => ?_, fun u' hu' => ?_⟩
  · refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, T.reg'.gen.1.1] at hτ'
    have := ofReal_eq_zero.1 hτ'.symm
    linarith
  · obtain ⟨t, ht, h3⟩ := hall' u' hu'
    exact ht2 t ht u' h3
  · rcases hu.lt_or_eq with h3 | h3
    · obtain ⟨z, hz, h4, h5, u', hu', h6⟩ := (ht1 u h3).fwd u le_rfl
      exact ⟨z, hz, h4, h5, u', hu'.trans (hbig u h3).le, h6⟩
    · rw [h3]
      exact ⟨v, hv, hvr.symm.le, hvx.symm, τ', le_rfl, htmx⟩
  · rcases hu'.lt_or_eq with h3 | h3
    · obtain ⟨t, ht, h4⟩ := hall' u' h3
      obtain ⟨z, hz, h5, h6, u, hu, h7⟩ := (ht1 t ht).bwd u' h4
      exact ⟨z, hz, h5, h6, u, hu.trans ht.le, h7⟩
    · rw [h3]
      exact ⟨v, hv, hvr.symm.le, htmx, τ, le_rfl, hvx.symm⟩

end IGBlueprint.Lib.N63_6Fin
