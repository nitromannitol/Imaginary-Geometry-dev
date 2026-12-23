import IGBlueprint.Lib.N11_4AvcLop
import IGBlueprint.Lib.N11_4ArvLft
import IGBlueprint.Lib.S2_N11_4FrCOri

/-!
# Node 11.4, `ChartStepA`: the chart of the half disc with a slit, and its line

`exists_chart`: the chart from the tip of the slit to the end. `Ctx.once`: a point without which the cut stays connected is seen once.
`Ctx.line_arc`: the line up to both corners is drawn on the line of the chart, in the coordinate `-1/x`, by an increasing function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Avc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off turn_ne line_turn turn_cl turn_holo pull on_line)

variable {J : Junction} {k : Key} {f : SphereMap}

/-! ### Levels -/

theorem turn_turn (e : End) (p : Sph) : e.turn (e.turn p) = p := (turnHomeo e).symm_apply_apply p

theorem turn_near (e : End) {d t : ℝ} : e.turn (realPt t) ∈ e.near (-d) ↔ |t| < Real.exp d := by
  rw [near_eq_preimage, neg_neg, mem_preimage, show turnHomeo e (e.turn (realPt t)) = realPt t from turn_turn e _]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain rfl := OnePoint.coe_injective h
    rwa [mem_ball_zero_iff, Complex.norm_real] at hw
  · intro h
    exact ⟨t, by rwa [mem_ball_zero_iff, Complex.norm_real], rfl⟩

theorem far_iff {t : ℝ} : J.e.turn (realPt t) ∈ far J ↔ Real.exp (20 * J.L) ≤ |t| := by
  rw [far, mem_compl_iff, turn_near, not_lt]

theorem far_closed (J : Junction) : IsClosed (far J) := (isOpen_near _ _).isClosed_compl

/-- A point of the line below the level `20L`. -/
theorem line_form {p : Sph} (hc : p ∈ closure half) (hn : p ∉ half) (hf : p ∉ far J) :
    ∃ t : ℝ, |t| < Real.exp (20 * J.L) ∧ p = J.e.turn (realPt t) := by
  have h4 : J.e.turn p ∉ half := fun h => hn ((turn_mem_half J.e _).1 h)
  have h5 := turn_turn J.e p
  rcases on_line (turn_cl J.e hc) h4 with h | ⟨x, h⟩
  · exfalso
    apply hf
    rw [h] at h5
    rw [← h5]
    show ¬ _
    rw [near_eq_preimage, mem_preimage, show turnHomeo J.e (J.e.turn pole) = pole from turn_turn _ _]
    rintro ⟨w, -, e⟩
    exact OnePoint.coe_ne_infty w e
  · rw [h] at h5
    exact ⟨x, not_le.1 fun q => hf (h5 ▸ far_iff.2 q), h5.symm⟩

theorem corner_of (J : Junction) {t : ℝ} (ht : |t| = Real.exp (20 * J.L)) : ∃ s, corner J s = J.e.turn (realPt t) := by
  have hs : ∀ σ : Side, ∃ s, departSide J.e s = σ := fun σ => by
    cases J.e
    · exact ⟨σ, rfl⟩
    · exact ⟨σ.opp, by cases σ <;> rfl⟩
  rcases (abs_eq (Real.exp_pos _).le).1 ht with rfl | rfl
  · obtain ⟨s, h⟩ := hs .right
    exact ⟨s, by rw [corner, h]; simp [Side.sign]⟩
  · obtain ⟨s, h⟩ := hs .left
    exact ⟨s, by rw [corner, h]; simp [Side.sign]⟩

/-! ### The chart -/

/-- A chart of the domain of a slit from its tip to the end. -/
structure Ctx (J : Junction) (k : Key) (f : SphereMap) : Prop where
  key : SlitKey J k
  dom : SlitDomain J k
  chart : ChordChart f (acut J k)ᶜ k.2.start (J.e.turn (pt 0))

theorem trace_closed (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

theorem acut_closed (J : Junction) (k : Key) : IsClosed (acut J k) :=
  (N17_2Far.isOpen_half.isClosed_compl.union (far_closed J)).union (trace_closed k.2)

theorem dom_comp (D : SlitDomain J k) : IsComp (acut J k)ᶜ (acut J k)ᶜ := by
  obtain ⟨z, hz⟩ := D.open_conn.1
  exact ⟨z, hz, (D.open_conn.2.connectedComponentIn hz).symm⟩

theorem pole_dom : pole ∉ (acut J k)ᶜ := fun h => pole_off (mem_dom.1 h).1

theorem end_cl {X : Type*} [TopologicalSpace X] [T1Space X] {C A : Set X} {s e : X} (hC : IsPreconnected C) (hs : s ∈ C) (he : e ∈ C)
    (hne : s ≠ e) (h : C \ {s, e} ⊆ A) : s ∈ closure A := by
  rw [mem_closure_iff]
  intro O hO hsO
  obtain ⟨x, hxC, ⟨hxO, hxe⟩, hxs⟩ := hC (O ∩ {e}ᶜ) {s}ᶜ (hO.inter isOpen_compl_singleton) isOpen_compl_singleton
    (fun x _ => by
      by_cases h : x = s
      · exact Or.inl ⟨h ▸ hsO, fun q => hne (h.symm.trans q)⟩
      · exact Or.inr h) ⟨s, hs, hsO, hne⟩ ⟨e, he, hne.symm⟩
  exact ⟨x, hxO, h ⟨hxC, fun q => q.elim hxs hxe⟩⟩

theorem start_half (hk : SlitKey J k) : k.2.start ∈ half := hk.half (start_mem _)

theorem exists_chart (hk : SlitKey J k) (D : SlitDomain J k) : ∃ f, Ctx J k f := by
  obtain ⟨C, -, hC, h1, h2, h3⟩ := D.join
  have hne : k.2.start ≠ J.e.turn (pt 0) := fun e => turn_ne J.e (e ▸ start_half hk)
  obtain ⟨f, hf⟩ := N77_3Fin.exists_chordChart (acut_closed J k).isCompact D.conn
    ⟨pole, Or.inl (Or.inl pole_off), pt 0, Or.inl (Or.inl (turn_ne .bottom)), OnePoint.infty_ne_coe 0⟩ D.loc (dom_comp D)
    ⟨end_cl hC.2 h1 h2 hne h3, fun h => (mem_dom.1 h).2.2 (start_mem _)⟩
    ⟨end_cl hC.2 h2 h1 hne.symm (by rwa [pair_comm]), fun h => turn_ne _ (mem_dom.1 h).1⟩ hne
  exact ⟨f, hk, D, hf⟩

theorem Ctx.scale (X : Ctx J k f) {c : ℝ} (hc : 0 < c) : Ctx J k (f ∘ dilation c) :=
  ⟨X.key, X.dom, (N16_1Fin.mob_dilation hc).pre X.chart.1, by
    show f (dilation c (pt 0)) = _
    rw [show dilation c (pt 0) = pt 0 from dilationHomeo_zero hc.ne', X.chart.2.1], X.chart.2.2⟩

namespace Ctx

variable (X : Ctx J k f)
include X

theorem cont : ContinuousOn f (closure half) := X.chart.1.2

theorem im_in {u : Sph} (hu : u ∈ half) : f u ∈ (acut J k)ᶜ := X.chart.1.1.2.2.1.mapsTo hu

theorem im_out {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) : f u ∈ acut J k :=
  not_not.1 (N77_3Fin.chart_out pole_dom X.chart (fun h => turn_ne _ (mem_dom.1 h).1) hu hn)

theorem im_cl {u : Sph} (hu : u ∈ closure half) : f u ∈ closure half := by
  have h1 : f u ∈ closure (acut J k)ᶜ := (N77_3Fin.closure_eq X.chart.1) ▸ mem_image_of_mem _ hu
  exact closure_mono (fun p hp => (mem_dom.1 hp).1) h1

theorem im_ex {p : Sph} (hp : p ∈ closure (acut J k)ᶜ) : ∃ u ∈ closure half, f u = p := by
  rwa [N77_3Fin.closure_eq X.chart.1] at hp

/-- A point without which the cut stays connected is seen once. -/
theorem once {p : Sph} (hp : p ∈ acut J k) (h : IsPreconnected (acut J k \ {p})) {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half)
    (e1 : f u = p) (e2 : f v = p) : v = u :=
  preimage_unique (acut_closed J k) (dom_comp X.dom) X.chart.1 hp h hv hu e2 e1

theorem once_dom {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (h : f u ∉ acut J k) (e : f v = f u) : v = u := by
  have h1 : u ∈ half := by_contra fun q => h (X.im_out hu q)
  have h2 : v ∈ half := by_contra fun q => h (e ▸ X.im_out hv q)
  exact X.chart.1.1.2.2.1.injOn h2 h1 e

/-- The line up to the two corners is seen once. -/
theorem once_line {t : ℝ} (ht : |t| ≤ Real.exp (20 * J.L)) {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half)
    (e1 : f u = J.e.turn (realPt t)) (e2 : f v = J.e.turn (realPt t)) : v = u := by
  refine X.once (Or.inl (Or.inl (line_turn _ _))) ?_ hu hv e1 e2
  rcases ht.eq_or_lt with h | h
  · obtain ⟨s, hs⟩ := corner_of J h
    exact hs ▸ X.dom.corner s
  · exact X.dom.line _ (turn_cl _ (line_cl t)) (line_turn _ _) fun q => not_le.2 h (far_iff.1 q)

theorem line_clU {t : ℝ} (ht : t ∈ Icc (-Real.exp (20 * J.L)) (Real.exp (20 * J.L))) : J.e.turn (realPt t) ∈ closure (acut J k)ᶜ := by
  have hc : Continuous fun t : ℝ => J.e.turn (realPt t) :=
    (turnHomeo J.e).continuous.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have h1 : Ioo (-Real.exp (20 * J.L)) (Real.exp (20 * J.L)) ⊆ (fun t : ℝ => J.e.turn (realPt t)) ⁻¹' closure (acut J k)ᶜ := by
    intro t ht
    have hO : IsOpen (J.e.near (-(20 * J.L)) ∩ k.2.traceᶜ) := (isOpen_near _ _).inter (trace_closed k.2).isOpen_compl
    have h2 : J.e.turn (realPt t) ∈ J.e.near (-(20 * J.L)) ∩ k.2.traceᶜ :=
      ⟨(turn_near _).2 (abs_lt.2 ht), fun h => line_turn _ _ (X.key.half h)⟩
    refine closure_mono ?_ (hO.inter_closure ⟨h2, turn_cl J.e (line_cl t)⟩)
    exact fun p hp => mem_dom.2 ⟨hp.2, fun h => h hp.1.1, hp.1.2⟩
  have h2 := closure_minimal h1 (isClosed_closure.preimage hc)
  rw [closure_Ioo (by linarith [Real.exp_pos (20 * J.L)])] at h2
  exact h2 ht

end Ctx

/-! ### The direction of the line -/

/-- A chart into the half plane which is the inverse of `g` on the line near `0` makes `g` increasing. -/
theorem orient {ψ : SphereMap} {V : Region} (hψ : Extended ψ half V) (hV : V ⊆ half) (h0 : ψ (pt 0) = pt 0) {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (g0 : g 0 = 0) (gi : InjOn g (Ioo (-R) R)) (gc : ContinuousOn g (Ioo (-R) R)) (ge : ∀ t ∈ Ioo (-R) R, ψ (realPt (g t)) = realPt t) :
    StrictMonoOn g (Ioo (-R) R) := by
  rcases gc.strictMonoOn_of_injOn_Ioo (by linarith) gi with h | hanti
  · exact h
  exfalso
  have h0c : (pt 0 : Sph) ∈ closure half := zero_mem_closure_half
  have hR0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hp : R / 2 ∈ Ioo (-R) R := ⟨by linarith, by linarith⟩
  have hn : -(R / 2) ∈ Ioo (-R) R := ⟨by linarith, by linarith⟩
  have g1 : g (R / 2) < 0 := g0 ▸ hanti hR0 hp (by linarith)
  have g2 : 0 < g (-(R / 2)) := by have := hanti hn hR0 (by linarith); rwa [g0] at this
  -- the points of the line next to `0`
  have hs : ∀ x ∈ Ioo (g (R / 2)) (g (-(R / 2))), ∃ t ∈ Ioo (-R) R, g t = x := by
    intro x hx
    obtain ⟨t, ht, e⟩ := intermediate_value_Ioo' (by linarith : -(R / 2) ≤ R / 2)
      (gc.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hx
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, e⟩
  obtain ⟨δ₀, hδ₀, hnp⟩ : ∃ δ > 0, ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 ≤ z.im → ψ (pt z) ≠ pole := by
    have h2 : ∀ᶠ q in 𝓝[closure half] (pt 0), ψ q ≠ pole :=
      (hψ.2 _ h0c).eventually (isOpen_ne.mem_nhds (by rw [h0]; exact OnePoint.coe_ne_infty 0))
    rw [eventually_nhdsWithin_iff] at h2
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (OnePoint.continuous_coe.continuousAt.eventually h2)
    exact ⟨δ, hδ, fun z hz hi => h4 z hz (StrongMarkov.pt_mem_closure_half' hi)⟩
  set δ := min δ₀ (min (-g (R / 2)) (g (-(R / 2)))) with hδd
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by linarith) g2)
  have l0 : δ ≤ δ₀ := min_le_left _ _
  have l1 : δ ≤ -g (R / 2) := (min_le_right _ _).trans (min_le_left _ _)
  have l2 : δ ≤ g (-(R / 2)) := (min_le_right _ _).trans (min_le_right _ _)
  have hs' : ∀ x ∈ Ioo (-δ) δ, ∃ t ∈ Ioo (-R) R, g t = x := fun x hx => hs x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hnp' : ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 ≤ z.im → ψ (pt z) ≠ pole := fun z hz => hnp z (Metric.ball_subset_ball l0 hz)
  set F : ℂ → ℂ := fun z => value (ψ (pt z)) with hF
  have hv : ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 ≤ z.im → pt (F z) = ψ (pt z) := fun z hz hi => N17_2Chart.pt_value (hnp' z hz hi)
  have hb : ∀ t ∈ Ioo (-δ) δ, (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := fun t ht => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; exact ht
  have hFr : ∀ x ∈ Ioo (-δ) δ, ∃ t ∈ Ioo (-R) R, g t = x ∧ F x = t := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := hs' x hx
    refine ⟨t, ht, rfl, ?_⟩
    show value (ψ (realPt (g t))) = _
    rw [ge t ht]; rfl
  have hm : StrictMonoOn (fun t : ℝ => (F t).re) (Ioo (-δ) δ) := by
    refine strictMonoOn_of_upper hδ (fun z hz => ?_) (fun z hz => ?_) (fun z hz hi => ?_) (fun z hz hi => ?_) fun s hs t ht e => ?_
    · refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hnp' z hz.1 hz.2)) ?_
      exact (hψ.2 _ (StrongMarkov.pt_mem_closure_half' hz.2)).comp OnePoint.continuous_coe.continuousWithinAt
        fun w hw => StrongMarkov.pt_mem_closure_half' hw.2
    · exact (hψ.1.2.2.2.2 z (mem_image_of_mem pt hz.2) (hnp' z hz.1 (le_of_lt hz.2))).differentiableWithinAt
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [hi])
      have h1 : z.re ∈ Ioo (-δ) δ := by
        rw [e, mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt] at hz; exact hz
      obtain ⟨t, -, -, h2⟩ := hFr _ h1
      rw [e, h2, ofReal_im]
    · have h1 : pt (F z) ∈ half := by
        rw [hv z hz hi.le]
        exact hV (hψ.1.2.2.1.mapsTo (mem_image_of_mem pt hi))
      obtain ⟨w, hw, h'⟩ := h1
      exact OnePoint.coe_injective h' ▸ hw
    · obtain ⟨a, -, rfl, h1⟩ := hFr s hs
      obtain ⟨b, -, rfl, h2⟩ := hFr t ht
      have h3 : a = b := by simpa [h1, h2] using e
      rw [h3]
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ Ioo (-δ) δ :=
    nhdsWithin_le_nhds ((gc.continuousAt (Ioo_mem_nhds hR0.1 hR0.2)).eventually (by rw [g0]; exact Ioo_mem_nhds (by linarith) hδ))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (-R) R := nhdsWithin_le_nhds (Ioo_mem_nhds hR0.1 hR0.2)
  obtain ⟨t, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have hF' : ∀ t ∈ Ioo (-R) R, (F (g t)).re = t := fun t ht => by
    show (value (ψ (realPt (g t)))).re = t
    rw [ge t ht]; exact ofReal_re t
  have h7 := hm h3 (by rw [g0]; exact ⟨by linarith, hδ⟩ : g 0 ∈ Ioo (-δ) δ) (hanti hR0 h4 h5)
  simp only [hF' t h4, hF' 0 hR0] at h7
  exact lt_asymm h7 h5

/-- **The line up to the corners**, in the coordinate `-1/x`. -/
theorem Ctx.line_arc (X : Ctx J k f) : ∃ g : ℝ → ℝ, g 0 = 0 ∧ StrictMonoOn g (Icc (-Real.exp (20 * J.L)) (Real.exp (20 * J.L))) ∧
    ContinuousOn g (Icc (-Real.exp (20 * J.L)) (Real.exp (20 * J.L))) ∧
    ∀ t ∈ Icc (-Real.exp (20 * J.L)) (Real.exp (20 * J.L)), f (exchange (realPt (g t))) = J.e.turn (realPt t) := by
  set R := Real.exp (20 * J.L) with hRd
  have hR : 0 < R := Real.exp_pos _
  have hpre : Extended (f ∘ exchange) half (acut J k)ᶜ := N16_1Fin.mob_exchange.pre X.chart.1
  obtain ⟨g, g1, g2, g3⟩ := pull (f := f ∘ exchange) (I := Icc (-R) R) (γ := fun t => J.e.turn (realPt t)) hpre.2
    ((turnHomeo J.e).continuous.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).continuousOn
    (fun s _ t _ e => by exact_mod_cast OnePoint.coe_injective ((turnHomeo J.e).injective e))
    (fun t ht => by
      obtain ⟨u, hu, e⟩ := X.im_ex (X.line_clU ht)
      have hu' : u ∉ half := fun h => line_turn J.e t (e ▸ (mem_dom.1 (X.im_in h)).1)
      refine ⟨exchange u, N3_2.mapsTo_exchange hu, fun h => hu' (N11_4FrC.exch_half.1 h), fun h => ?_, ?_⟩
      · have h1 : u = pt 0 := by rw [← N3_2.exchange_exchange u, h, N33_1Fin.exchange_pole]
        rw [h1, X.chart.2.1] at e
        exact line_turn J.e t (e ▸ start_half X.key)
      · show f (exchange (exchange u)) = _
        rw [N3_2.exchange_exchange, e])
    fun t ht u hu v hv e1 e2 => by
      have := X.once_line (abs_le.2 ht) (N3_2.mapsTo_exchange hu) (N3_2.mapsTo_exchange hv) e1 e2
      rw [← N3_2.exchange_exchange v, this, N3_2.exchange_exchange]
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have e0 : (pt 0 : Sph) = realPt 0 := by simp [realPt]
  have g0 : g 0 = 0 := by
    have h1 := X.once_line (t := 0) (by rw [abs_zero]; exact hR.le) N4_5.pole_mem_closure_half (N3_2.mapsTo_exchange (line_cl (g 0)))
      (by rw [X.chart.2.2, e0]) (g3 0 h0)
    have h2 : realPt (g 0) = pt 0 := by rw [← N3_2.exchange_exchange (realPt (g 0)), h1, N33_1Fin.exchange_pole]
    exact_mod_cast OnePoint.coe_injective h2
  refine ⟨g, g0, ?_, g1, g3⟩
  -- the direction, seen from the end
  have hψ := N77_3Fin.Sup.ext_post hpre (turnHomeo J.e) (turn_holo J.e)
  have hm := orient hψ (by
      rintro _ ⟨p, hp, rfl⟩
      exact (turn_mem_half J.e p).2 (mem_dom.1 hp).1) (by
      show J.e.turn (f (exchange (pt 0))) = _
      rw [N33_1Fin.exchange_zero, X.chart.2.2, turn_turn]) hR g0 (g2.mono Ioo_subset_Icc_self) (g1.mono Ioo_subset_Icc_self) fun t ht => by
      show J.e.turn (f (exchange (realPt (g t)))) = _
      rw [show f (exchange (realPt (g t))) = _ from g3 t (Ioo_subset_Icc_self ht), turn_turn]
  rcases g1.strictMonoOn_of_injOn_Icc' (by linarith) g2 with h | h
  · exact h
  · have a : (R / 2) ∈ Ioo (-R) R := ⟨by linarith, by linarith⟩
    have b : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
    exact absurd (hm b a (by linarith)) (lt_asymm (h h0 (Ioo_subset_Icc_self a) (by linarith)))

end Lib.N11_4Avc
end IGBlueprint
