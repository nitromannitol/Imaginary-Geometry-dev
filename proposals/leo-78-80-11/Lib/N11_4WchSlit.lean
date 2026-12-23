import IGBlueprint.Lib.N11_4WchCut
import IGBlueprint.Lib.N11_4PokSlit
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N10_7FinZip
import IGBlueprint.Lib.S2_N11_4ProtectedArr
import IGBlueprint.Lib.N59_1FinLeg
import IGBlueprint.Lib.N53_2FinFlk

/-!
# Node 11.4, `WallChange`: two chords after the same simple path

`near_exists`: `y` is a part of a stage in the coordinates of a chord `d₀` between two shields, `P` its image, a simple path. The rest of `d₀`
after `y` and the rest of a chord of the half plane after `P` have the same tip, and next to the tip both banks are banks of `P`. So the two rests
agree near the start (`Near`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N11_4Wch
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N14_1FinTrcFwd (closed_pt half_cases real_closed real_not pole_not)
open IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N13_1Fin (Stub)
open IGBlueprint.Lib.N11_4Gate (StageOf)
open QuantumZipper (H)

/-- On a simple part of a stage the end is no earlier point. -/
theorem eta_ne {c : Stage} {t : ℝ≥0} (hc : c ∈ GoodSt) (ht : 0 < t) (hs : (c.segment t).Simple) (him : 0 < (c.η t).im) :
    ∀ s < t, c.η s ≠ c.η t := by
  intro s hst e
  have hη : Continuous c.η := N2_5.continuous_eta_of_generated hc.1
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [← e, h, hc.1.1.1] at him; exact lt_irrefl _ him
  set F : ℝ≥0 → ℝ → Sph := fun r u => pt (c.η ((r : ℝ) * u).toNNReal) with hF
  have hFc : ∀ r, Continuous (F r) := fun r =>
    OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  have t0 : (0 : ℝ) < t := ht
  have s0 : (0 : ℝ) < s := hs0
  have st : (s : ℝ) < t := hst
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (hFc t).continuousOn
  have hq : (s : ℝ) / t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one t0).2 st.le⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have eq1 : φ (s / t) = 1 := by
    have h2 : (c.segment t).run (φ (s / t)) = (c.segment t).run (φ 1) := by
      show (Curve.ofFun (F t)).run _ = (Curve.ofFun (F t)).run _
      rw [hφ.run _ hq, hφ.run _ h1]
      show pt (c.η _) = pt (c.η _)
      rw [mul_div_cancel₀ _ t0.ne', mul_one, Real.toNNReal_coe, Real.toNNReal_coe, e]
    rw [hs (hφ.maps hq) (hφ.maps h1) h2, hφ.one]
  have flat : ∀ u ∈ Icc ((s : ℝ) / t) 1, F t u = F t 1 := fun u hu => by
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hq.1.trans hu.1, hu.2⟩
    have h2 : φ u = 1 := le_antisymm (hφ.maps hu').2 (eq1 ▸ hφ.mono hq hu' hu.1)
    rw [← hφ.run u hu', ← hφ.run 1 h1, h2, hφ.one]
  have hseg : c.segment t = c.segment s := by
    refine N62_7Fin.ofFun_reparam (φ := fun u => min ((t : ℝ) * u / s) 1) (hFc s).continuousOn ⟨?_, ?_, ?_⟩ fun u hu => ?_
    · intro u _ v _ huv
      exact min_le_min_right _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huv t0.le) s0.le)
    · intro u hu
      exact ⟨le_min (div_nonneg (mul_nonneg t0.le hu.1) s0.le) zero_le_one, min_le_right _ _⟩
    · intro v hv
      refine ⟨s * v / t, ⟨div_nonneg (mul_nonneg s0.le hv.1) t0.le, ?_⟩, ?_⟩
      · rw [div_le_one t0]; nlinarith [hv.2]
      · show min ((t : ℝ) * (s * v / t) / s) 1 = v
        rw [mul_div_cancel₀ _ t0.ne', mul_div_cancel_left₀ _ s0.ne', min_eq_left hv.2]
    · show F s (min ((t : ℝ) * u / s) 1) = F t u
      rcases le_total ((t : ℝ) * u / s) 1 with h | h
      · rw [min_eq_left h]
        show pt (c.η ((s : ℝ) * (t * u / s)).toNNReal) = _
        rw [mul_div_cancel₀ _ s0.ne']
      · rw [min_eq_right h]
        have h2 : (s : ℝ) / t ≤ u := by
          rw [one_le_div s0] at h; rw [div_le_iff₀ t0]; linarith
        rw [flat u ⟨h2, hu.2⟩]
        show pt (c.η _) = pt (c.η _)
        rw [mul_one, mul_one, Real.toNNReal_coe, Real.toNNReal_coe, e]
  exact hst.ne (zipChart_eqOn_of_segment hc hc ht hs0 hseg).1.symm

/-- **The tip of a simple path is seen once.** -/
theorem tip_once {c : Stage} {t : ℝ≥0} (hc : c ∈ GoodSt) (ht : 0 < t) (hs : (c.segment t).Simple) (hf : (c.segment t).finish ∈ half)
    {q : Sph} (hq : q ∈ closure half) (e : segChart (c.segment t) q = segChart (c.segment t) (pt 0)) : q = pt 0 := by
  have hl : (t : ℝ≥0∞) < c.life := by rw [hc.2.1]; exact ENNReal.coe_lt_top
  obtain ⟨-, h1, -, -, -, h2⟩ := N10_7Fin.zp_stage (a := c) ⟨hc.1, hc.2.2.1.1, hc.2.2.2⟩ ht hl
  have h3 := segChart_spec hc ht
  have h0 : pt 0 ∈ closure half := closed_pt le_rfl
  have hfin : (c.segment t).finish = pt (c.η t) := N6_4.segment_finish hc.1 hc.2.2.1.1 hc.2.2.2 ((zero_le).trans_lt hl) t
  have him : 0 < (c.η t).im := by rw [hfin] at hf; exact N17_2Chart.mem_half.1 hf
  refine h2 (eta_ne hc ht hs him) him q hq ?_
  rw [← h3 hq, e, h3 h0, h1]

theorem ray_ne {s : Side} {x : ℝ} (h : x ∈ s.ray) : x ≠ 0 := by rintro rfl; simp [Side.ray] at h

variable {d₀ a : ChordData} {y P : Curve} {w : Word}

/-- **The two rests agree near the start.** -/
theorem near_exists (ga : a.good) (la : a.w.legal) (ew : a.w = segWord d₀.w y) (ef : ∀ p, a.f p = d₀.f (segChart y p)) (gd : d₀.good)
    (hi : InjOn d₀.f (closure half)) (hp : d₀.f pole = pole) (hy : StageOf d₀.w y)
    (hyc : y.trace ⊆ closure half) (ey : y.map d₀.f = P) (hP : Stub P) (hin : P.trace ⊆ insert (pt 0) d₀.region)
    (hreg : a.region ⊆ half \ P.trace) (hl : w.legal) (hg : (⟨w, id⟩ : ChordData).good) :
    ∃ (φ : SphereMap) (ℓ : ℝ), Near a ⟨segWord w P, segChart P⟩ φ ℓ := by
  have h0c : pt 0 ∈ closure half := closed_pt le_rfl
  have dc : ContinuousOn d₀.f (closure half) := gd.2.1.2
  obtain ⟨c₁, t₁, hc₁, hm₁, ht₁, ew₁, ey₁⟩ := hy
  obtain ⟨c₂, t₂, hc₂, hm₂, ht₂, ep₂, ew₂, gb, -, b0, bp, breg⟩ := N11_4Pok.past_facts hl hg hP
  set b : ChordData := ⟨segWord w P, segChart P⟩ with hb
  have lb : b.w.legal := by show (segWord w P).legal; rw [ew₂]; exact N11_4Pok.legal_after hl hc₂ hm₂ t₂
  have breg' : b.region = half \ P.trace := breg
  -- the path `y`
  have Pf : P.finish ∈ half := hP.sub ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
  have Pfr : P.finish ∈ d₀.region := (hin ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩).resolve_left fun e => by
    have e : P.finish = pt 0 := e
    rw [e, zero_real] at Pf; exact real_not 0 Pf
  have toHalf : ∀ {q}, q ∈ closure half → d₀.f q ∈ d₀.region → q ∈ half := fun {q} hq h => by
    by_contra hn
    by_cases hq' : q = pole
    · rw [hq', hp] at h; exact pole_not (gd.2.2 h)
    · exact N11_4Gate.boundary_off gd hq hn hq' h
  have yfin : d₀.f y.finish = P.finish := by rw [← ey, N62_6Fin.finish_map' (dc.mono hyc)]
  have ys : y.Simple := N59_1Fin.simple_of_map (dc.mono hyc) (hi.mono hyc) (ey ▸ hP.simple) fun h => by
    have h1 : y.start = y.finish := h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have h2 : d₀.f y.start = P.start := by rw [← ey, N62_6Fin.start_map' (dc.mono hyc)]
    rw [h1, yfin, hP.start, zero_real] at h2
    rw [h2] at Pf; exact real_not 0 Pf
  have yf : y.finish ∈ half := toHalf (hyc ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (yfin ▸ Pfr)
  obtain ⟨U, -, hch⟩ := segChart_chord hc₁ ht₁
  rw [← ey₁] at hch
  have sc : ContinuousOn (segChart y) (closure half) := hch.1.2
  have sm : MapsTo (segChart y) (closure half) (closure half) := by
    have h1 : MapsTo (segChart y) half half := fun q hq => by
      have h2 : a.f q ∈ half := ga.2.2 ⟨q, hq, rfl⟩
      have hz := N10_7Fin.zp_stage (a := c₁) ⟨hc₁.1, hc₁.2.2.1.1, hc₁.2.2.2⟩ ht₁ (by rw [hc₁.2.1]; exact ENNReal.coe_lt_top)
      have h3 : segChart y q ∈ c₁.zipChart t₁ '' half := ⟨q, hq, by rw [ey₁]; exact (segChart_spec hc₁ ht₁ (subset_closure hq)).symm⟩
      rw [hz.2.2.2.2.1] at h3
      obtain ⟨z, hz, e⟩ := h3
      exact e ▸ ⟨z, hz.1, rfl⟩
    exact fun p hp => closure_mono h1.image_subset (sc.image_closure ⟨p, hp, rfl⟩)
  have af0 : a.f (pt 0) = P.finish := by rw [ef, hch.2.1, yfin]
  have ac : ContinuousOn a.f (closure half) := ga.2.1.2
  have frc : Continuous fun x : ℝ => a.f (realPt x) :=
    ac.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) real_closed
  -- the interval
  obtain ⟨ℓ, hℓ, hnear⟩ : ∃ ℓ > 0, ∀ x ∈ Ioo (-ℓ) ℓ, a.f (realPt x) ∈ d₀.region := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), a.f (realPt x) ∈ d₀.region :=
      frc.continuousAt.eventually (gd.2.1.1.2.1.1.mem_nhds (by show a.f (realPt 0) ∈ _; rw [← zero_real, af0]; exact Pfr))
    obtain ⟨ℓ, hℓ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ℓ, hℓ, fun x hx => h2 (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 hx)⟩
  have yh : ∀ x ∈ Ioo (-ℓ) ℓ, segChart y (realPt x) ∈ half := fun x hx => toHalf (sm (real_closed x)) (ef _ ▸ hnear x hx)
  have fh : ∀ x ∈ Ioo (-ℓ) ℓ, a.f (realPt x) ∈ half := fun x hx => gd.2.2 (hnear x hx)
  have onP : ∀ x ∈ Ioo (-ℓ) ℓ, a.f (realPt x) ∈ P.trace := fun x hx => by
    have h1 : segChart y (realPt x) ∈ y.trace := by
      have := yh x hx
      rw [ey₁] at this ⊢; exact N11_4GateGeom.bank_half hc₁ ht₁ x this
    rw [ef, ← ey, N62_6Fin.trace_map' (dc.mono hyc)]; exact ⟨_, h1, rfl⟩
  have rayc : ∀ s : Side, closure s.physicalRay ⊆ halfᶜ := fun s => by
    refine closure_minimal ?_ (OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).isClosed_compl
    rintro _ ⟨x, -, rfl⟩; exact real_not x
  -- the change of charts
  have half_sub : half ⊆ half ∩ a.f ⁻¹' b.region := fun q hq => ⟨hq, breg' ▸ hreg ⟨q, hq, rfl⟩⟩
  have segc : seg ℓ ⊆ closure half := by rintro _ ⟨x, -, rfl⟩; exact real_closed x
  obtain ⟨φ, f1, f2, f3, f4, f5⟩ := N11_4.chart_change (f := b.f) (g := a.f) (U := b.region) gb.2.1 gb.2.2 ac
    (fun z hz => ga.2.1.1.2.2.2.2 z hz.1 fun e => pole_not (e ▸ gb.2.2 hz.2)) segc
    (fun q _ => by filter_upwards [self_mem_nhdsWithin] with z hz using (half_sub hz).2)
  have sub : half ∪ seg ℓ ⊆ seg ℓ ∪ (half ∩ a.f ⁻¹' b.region) := by
    rintro q (h | h)
    · exact .inr (half_sub h)
    · exact .inl h
  have pc : ContinuousOn φ (half ∪ seg ℓ) := f1.mono sub
  have pe : ∀ q ∈ half ∪ seg ℓ, b.f (φ q) = a.f q := fun q hq => f2 (sub hq)
  have pu : MapsTo φ half half := fun q hq => f3 (half_sub hq)
  have binj : InjOn b.f half := gb.2.1.1.2.2.1.injOn
  have ainj : InjOn a.f half := ga.2.1.1.2.2.1.injOn
  have pinj : InjOn φ half := fun p hp q hq e => ainj hp hq (by rw [← pe p (.inl hp), ← pe q (.inl hq), e])
  have preal : ∀ x ∈ Ioo (-ℓ) ℓ, ∃ v : ℝ, φ (realPt x) = realPt v := fun x hx => by
    have h1 : realPt x ∈ seg ℓ := ⟨x, hx, rfl⟩
    have h2 := pe _ (.inr h1)
    rcases half_cases (f4 h1) with h | h | h
    · have h3 : a.f (realPt x) ∈ b.region := h2 ▸ mem_image_of_mem _ h
      rw [breg'] at h3; exact absurd (onP x hx) h3.2
    · rw [h] at h2
      have h3 := fh x hx
      rw [← h2, show b.f pole = pole from bp] at h3; exact absurd h3 pole_not
    · exact h
  choose! m hm using preal
  have h0m : (0 : ℝ) ∈ Ioo (-ℓ) ℓ := ⟨by linarith, hℓ⟩
  have m0 : m 0 = 0 := by
    have h1 := pe _ (.inr ⟨0, h0m, rfl⟩)
    rw [hm 0 h0m, ← zero_real, af0, ← b0] at h1
    have h2 : segChart (c₂.segment t₂) (realPt (m 0)) = segChart (c₂.segment t₂) (pt 0) := by rw [← ep₂]; exact h1
    exact real_inj ((tip_once hc₂ ht₂ (ep₂ ▸ hP.simple) (ep₂ ▸ Pf) (real_closed _) h2).trans zero_real)
  have pd : DifferentiableOn ℂ (localCoord φ) H := fun z hz => (f5 z (half_sub ⟨z, hz, rfl⟩)).differentiableWithinAt
  have pval : ∀ z ∈ H, φ (pt z) = pt (localCoord φ z) := fun z hz => by
    obtain ⟨v, -, hv⟩ := pu ⟨z, hz, rfl⟩
    show _ = pt (value (φ (pt z)))
    rw [← hv]; rfl
  have mono : StrictMonoOn m (Ioo (-ℓ) ℓ) := by
    have h1 := (InteractingSLE.Theorem14.WalkTch.strictMonoOn_of_tendsto_real (T := localCoord φ) (x₀ := 0) (δ := ℓ) (m := m)
      (pd.mono inter_subset_left) (fun z hz => ?_) (fun z hz v hv e => ?_) (fun x hx => ?_)).1
    · rwa [zero_sub, zero_add] at h1
    · have h2 := pu ⟨z, hz.1, rfl⟩
      rw [show φ (pt z) = _ from pval z hz.1] at h2; exact N17_2Chart.mem_half.1 h2
    · exact OnePoint.coe_injective (pinj ⟨z, hz.1, rfl⟩ ⟨v, hv.1, rfl⟩ ((pval z hz.1).trans ((congrArg pt e).trans (pval v hv.1).symm)))
    · rw [zero_sub, zero_add] at hx
      have h2 : Tendsto φ (𝓝[half ∪ seg ℓ] (realPt x)) (𝓝 (realPt (m x))) := by rw [← hm x hx]; exact pc _ (.inr ⟨x, hx, rfl⟩)
      have h3 : Tendsto (fun z : ℂ => pt z) (𝓝[H] (x : ℂ)) (𝓝[half ∪ seg ℓ] (realPt x)) :=
        tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with z hz using .inl ⟨z, hz, rfl⟩⟩
      exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).tendsto.comp (h2.comp h3)
  refine ⟨φ, ℓ, ⟨ga, la, gb, lb, hℓ, pc, pe, pu, pd, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- injective
    have hs : ∀ p ∈ half, ∀ x ∈ Ioo (-ℓ) ℓ, φ p ≠ φ (realPt x) := fun p hp x hx e =>
      real_not (m x) (by rw [← hm x hx, ← e]; exact pu hp)
    rintro p (h | ⟨x, hx, rfl⟩) q (h' | ⟨x', hx', rfl⟩) e
    · exact pinj h h' e
    · exact absurd e (hs p h x' hx')
    · exact absurd e.symm (hs q h' x hx)
    · rw [hm x hx, hm x' hx'] at e
      rw [mono.injOn hx hx' (real_inj e)]
  · rw [zero_real, hm 0 h0m, m0]
  · intro s x hs hx
    have hms : m x ∈ s.ray := by
      cases s
      · have h1 : x < 0 := by have : 0 < (-1 : ℝ) * x := hs; linarith
        have h2 := mono hx h0m h1
        rw [m0] at h2; show 0 < (-1 : ℝ) * m x; linarith
      · have h1 : 0 < x := by have : 0 < (1 : ℝ) * x := hs; linarith
        have h2 := mono h0m hx h1
        rw [m0] at h2; show 0 < (1 : ℝ) * m x; linarith
    have y1 : segChart (c₁.segment t₁) (realPt x) ∈ half := ey₁ ▸ yh x hx
    have y2 : segChart (c₂.segment t₂) (realPt (m x)) ∈ half := by
      have h1 := pe _ (.inr ⟨x, hx, rfl⟩)
      rw [hm x hx] at h1
      have h2 : segChart P (realPt (m x)) ∈ half := by
        have h3 : segChart P (realPt (m x)) = a.f (realPt x) := h1
        rw [h3]; exact fh x hx
      rw [← ep₂]; exact h2
    have e1 : a.w = c₁.reword d₀.w t₁ := ew.trans ew₁
    refine ⟨fun h => ?_, ?_, m x, hms, hm x hx, fun h => ?_, ?_⟩
    · rw [e1] at h
      exact N11_4GateGeom.mark_off_half gd.1.1 hc₁ hm₁ ht₁ h (ray_ne hs) y1
    · rw [e1]
      exact N11_4ProtectedStroke.cum_off_ray gd.1.1 hc₁ hm₁ ht₁ s hs fun h => rayc s h y1
    · have h : m x ∈ (segWord w P).marks := h
      rw [ew₂] at h
      exact N11_4GateGeom.mark_off_half hl.1 hc₂ hm₂ ht₂ h (ray_ne hms) y2
    · show (segWord w P).cum s |m x| = 0
      rw [ew₂]
      exact N11_4ProtectedStroke.cum_off_ray hl.1 hc₂ hm₂ ht₂ s hms fun h => rayc s h y2
  · intro q hq e
    rw [ef, ef] at e
    have h1 := hi (sm hq) (sm h0c) e
    rw [ey₁] at h1 ys yf
    exact tip_once hc₁ ht₁ ys yf hq h1
  · intro x hx e
    exact pole_not (e ▸ fh x hx)
  · intro h
    have h1 : a.f pole = pole := by rw [ef, hch.2.2, hp]
    rw [h1] at h; exact pole_not (ga.2.2 h)

end IGBlueprint.Lib.N11_4Wch
