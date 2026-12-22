import IGBlueprint.Lib.N19_1RepRead
import IGBlueprint.Lib.N17_1FinGlue
import IGBlueprint.Lib.N19_1CorFill

/-!
# Node 19.1, repaired: from the coordinate of the arc to the physical half-plane

`phy s a`: the map `z ↦ -a/(z+1)` for `s = left`, followed by the reflection for `s = right`. `wph s a w`: the word
`w` in the coordinate in which the marked point is `-1`. `conv`: readings and laws in the image of a chamber.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib
attribute [-instance] curveTopology

open IGBlueprint.Lib.N16_1Fin (Mob mob_exchange mob_translate mob_dilation)

variable {K d : ℝ} {ρ ρ' : ℝ → ℝ} {D D' : Set ℝ} {f g : SphereMap} {v v' w : Word} {U : Region} {p q : Sph}

local notation "cl" => closure (half : Set Sph)

/-! ### Laws in charts -/

theorem ccl : IsCompact cl := isClosed_closure.isCompact

theorem ae_inChart {ν : Measure Curve} (hν : ∀ᵐ c ∂ν, c.trace ⊆ cl) (hg : ContinuousOn g cl) (hm : MapsTo g cl cl) :
    ∀ᵐ c ∂inChart g ν, c.trace ⊆ cl := by
  refine (ae_map_iff (N17_2Chart.aemeasurable_map ccl hg hν)
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
  filter_upwards [hν] with c hc
  show (c.map g).trace ⊆ cl
  rw [N6_4Fin.trace_map_on ccl hc hg]
  rintro _ ⟨z, hz, rfl⟩; exact hm (hc hz)

theorem inChart_comp {ν : Measure Curve} (hν : ∀ᵐ c ∂ν, c.trace ⊆ cl) (hg : ContinuousOn g cl) (hm : MapsTo g cl cl)
    (hf : ContinuousOn f cl) : inChart f (inChart g ν) = inChart (f ∘ g) ν := by
  have h1 := N17_2Chart.aemeasurable_map ccl hf (ae_inChart hν hg hm)
  unfold inChart at h1 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h1 (N17_2Chart.aemeasurable_map ccl hg hν)]
  refine Measure.map_congr ?_
  filter_upwards [hν] with c hc
  exact N17_2Chart.map_map ccl ccl hc hg hm hf

theorem inChart_congr {ν : Measure Curve} (hν : ∀ᵐ c ∂ν, c.trace ⊆ cl) (h : EqOn f g cl) : inChart f ν = inChart g ν :=
  Measure.map_congr (hν.mono fun _ hc => N17_2Chart.map_congr hc h)

theorem maps_chart (hf : StripChart f U p q) (hU : U ⊆ half) : MapsTo f cl cl := fun z hz => by
  have h1 := hf.1.1.2.image_closure (mem_image_of_mem f hz)
  rw [hf.1.1.1.2.2.1.image_eq] at h1
  exact closure_mono hU h1

/-! ### Changes of the chart -/

theorem Rd.congr (h : Rd K d ρ D f v) (he : EqOn f g cl) : Rd K d ρ D g v := by
  obtain ⟨J, hJ, hr⟩ := h.read
  exact ⟨h.fill, J, hJ, fun s r hs hn => by rw [← he (N9_8.realPt_mem_closure_half r)]; exact hr s r hs hn⟩

theorem Rd.post (h : Rd K d ρ D f v) {S : SphereMap} (hS : ∀ z, S z ∈ half → z ∈ half) (hi : Function.Injective S)
    (hD : ∀ y' ∈ D', ∃ y ∈ D, S (realPt y) = realPt y' ∧ ρ' y' = ρ y) : Rd K d ρ' D' (S ∘ f) v := by
  obtain ⟨J, hJ, hr⟩ := h.read
  refine ⟨h.fill, J, hJ, fun s r hs hn => ⟨fun hh => (hr s r hs hn).1 (hS _ hh), fun y' hy' he => ?_⟩⟩
  obtain ⟨y, hy, h1, h2⟩ := hD y' hy'
  rw [h2]
  exact (hr s r hs hn).2 y hy (hi (he.trans h1.symm))

theorem fill_of_cum (h : v.filling K) (ho : v'.ordered) (hc : ∀ s r, 0 ≤ r → ∃ s' r', 0 ≤ r' ∧ v'.cum s r = v.cum s' r') :
    v'.filling K := by
  refine ⟨⟨ho, fun s r hr => ?_⟩, fun s r hr => ?_⟩ <;> obtain ⟨s', r', h1, h2⟩ := hc s r hr <;> rw [h2]
  · exact h.1.2 s' r' h1
  · exact h.2 s' r' h1

theorem Rd.dil (h : Rd K d ρ D f v) {β : ℝ} (hβ : 0 < β) : Rd K d ρ D (f ∘ dilation β) (N61_1.wdil β⁻¹ v) := by
  obtain ⟨J, hJ, hr⟩ := h.read
  have hb := inv_pos.2 hβ
  have hc : ∀ s r, (N61_1.wdil β⁻¹ v).cum s r = v.cum s (β * r) := fun s r => by
    rw [N14_1.cum_wdil_div hb, div_inv_eq_mul, mul_comm]
  refine ⟨fill_of_cum h.fill (N61_1.ordered_wdil hb h.fill.1.1) fun s r h0 => ⟨s, _, mul_nonneg hβ.le h0, hc s r⟩,
    {r | β * r ∈ J}, hJ.preimage fun a _ b _ he => mul_left_cancel₀ hβ.ne' he, fun s r hs hn => ?_⟩
  have h1 : β * r ∈ s.ray := by
    have : 0 < s.sign * r := hs
    show 0 < s.sign * (β * r)
    nlinarith [mul_pos hβ this]
  have h2 := hr s (β * r) h1 hn
  rw [hc, show β * |r| = |β * r| by rw [abs_mul, abs_of_pos hβ]]
  show (f (dilation β (realPt r)) ∈ half → _) ∧ ∀ y ∈ D, f (dilation β (realPt r)) = _ → _
  rw [N61_1.dilation_realPt]; exact h2

theorem mirror_pt (r : ℝ) : mirror (realPt r) = realPt (-r) := by
  show pt (-(star (r : ℂ))) = pt ((-r : ℝ) : ℂ)
  simp

theorem Rd.flip (h : Rd K d ρ D f v) : Rd K d ρ D (f ∘ mirror) v.swap := by
  obtain ⟨J, hJ, hr⟩ := h.read
  refine ⟨N19_1Cor.filling_swap h.fill, {r | -r ∈ J}, hJ.preimage neg_injective.injOn, fun s r hs hn => ?_⟩
  have h1 : -r ∈ s.opp.ray := by
    cases s
    · rw [ray_left] at hs; exact ray_right.2 (by linarith)
    · rw [ray_right] at hs; exact ray_left.2 (by linarith)
  have h2 := hr s.opp (-r) h1 hn
  rw [N19_1Cor.cum_swap, ← abs_neg r]
  show (f (mirror (realPt r)) ∈ half → _) ∧ ∀ y ∈ D, f (mirror (realPt r)) = _ → _
  rw [mirror_pt]; exact h2

theorem mirror_maps : MapsTo mirror cl cl := fun _ hz => N3_2.mapsTo_mirror hz

theorem chord_swap (hK : 0 < K) (hv : v.ordered) : chordal K v.swap = inChart mirror (chordal K v) :=
  (N15_3.chordal_swap hK hv).trans (Measure.map_congr (Eventually.of_forall fun c => (N1_1.map_eq_cmap N1_1.iso_mirror c).symm))

theorem chord_dil (hK : 0 < K) (hv : v.ordered) {β : ℝ} (hβ : 0 < β) :
    chordal K (N61_1.wdil β v) = inChart (dilation β) (chordal K v) := N61_1.chordal_wdil' hK hv hβ

/-- **The same readings and the same law in the chart chosen for the chamber.** -/
theorem to_chart (hK : 0 < K) {C : Chamber} (hC : StripChart f C.U C.enter C.leave) (hU : C.U ⊆ half)
    (h : Rd K d ρ D f v) : ∃ v', Rd K d ρ D C.chart v' ∧ chordIn C.chart K v' = chordIn f K v := by
  have h3 : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec (p := fun g => StripChart g _ _ _) ⟨f, hC⟩
  have hp : pole ∉ C.U := fun h => N17_2Comp.pole_not_mem_half (hU h)
  obtain ⟨β, hβ, he⟩ := N17_2Chart.stripChart_unique hp h3 hC
  have ht := N3_2.ae_trace hK h.fill.1.1
  have hdc : Continuous (dilation β) := N61_1.continuous_dilation hβ.ne'
  refine ⟨N61_1.wdil β⁻¹ v, (h.dil hβ).congr he.symm, ?_⟩
  have hb := inv_pos.2 hβ
  have hid : EqOn ((f ∘ dilation β) ∘ dilation β⁻¹) f cl := fun z _ => by
    show f (dilation β (dilation β⁻¹ z)) = f z
    congr 1
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt ((β : ℂ) * (((β⁻¹ : ℝ) : ℂ) * z)) = pt z
      have : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
      push_cast; congr 1; field_simp
  have hdc' : Continuous (dilation β⁻¹) := N61_1.continuous_dilation hb.ne'
  have ht' := ae_inChart ht hdc'.continuousOn (mob_dilation hb).closed
  rw [chordIn, chordIn, chord_dil hK h.fill.1.1 hb, inChart_congr ht' he,
    inChart_comp ht hdc'.continuousOn (mob_dilation hb).closed
      (hC.1.1.2.comp hdc.continuousOn (mob_dilation hβ).closed), inChart_congr ht hid]

/-! ### The physical coordinate -/

/-- The inverse of the coordinate `z ↦ -1/z - 1`. -/
def und (q : ℝ) : ℝ := -(q + 1)⁻¹

theorem mob0 {a : ℝ} (ha : 0 < a) : Mob (dilation a ∘ (exchange ∘ translate 1)) :=
  (mob_dilation ha).comp (mob_exchange.comp (by simpa using mob_translate 1))

/-- From the coordinate of the arc to the physical half-plane. -/
def phy (s : Side) (a : ℝ) (ha : 0 < a) : Sph ≃ₜ Sph :=
  (mob0 ha).homeo.trans (s.select (Homeomorph.refl Sph) N5_4.mirrorHomeo)

/-- The word in the coordinate in which the marked point is `-1`. -/
def wph (s : Side) (a : ℝ) (w : Word) : Word := s.select (N61_1.wdil a⁻¹ w) (N61_1.wdil a⁻¹ w).swap

variable {a : ℝ} (ha : 0 < a) {s : Side}

theorem phy_real {q : ℝ} (hq : q ≠ -1) : phy s a ha (realPt q) = realPt (-s.sign * (a * und q)) := by
  have h1 : translate 1 (realPt q) = realPt (q + 1) := by
    show pt ((q : ℂ) + 1) = pt ((q + 1 : ℝ) : ℂ)
    push_cast; rfl
  have h2 : (mob0 ha).homeo (realPt q) = realPt (a * und q) := by
    show dilation a (exchange (translate 1 (realPt q))) = _
    rw [h1, DefectA03.exchange_realPt (fun h => hq (by linarith)), N61_1.dilation_realPt]; rfl
  cases s
  · show (mob0 ha).homeo (realPt q) = _
    rw [h2]; congr 1; show _ = -(-1) * _; ring
  · show mirror ((mob0 ha).homeo (realPt q)) = _
    rw [h2, mirror_pt]; congr 1; show _ = -1 * _; ring

theorem phy_half (z : Sph) : phy s a ha z ∈ half ↔ z ∈ half := by
  have h1 : (mob0 ha).homeo z ∈ half ↔ z ∈ half := by
    refine ⟨fun h => ?_, fun h => (mob0 ha).half.mapsTo h⟩
    obtain ⟨u, hu, he⟩ := (mob0 ha).half.surjOn h
    exact (mob0 ha).bij.1 he ▸ hu
  cases s
  · exact h1
  · exact (N5_4.mirror_mem_half_iff _).trans h1

theorem phy_image : phy s a ha '' half = half := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩; exact (phy_half ha u).2 hu
  · intro hz
    exact ⟨(phy s a ha).symm z, (phy_half ha _).1 (by rwa [Homeomorph.apply_symm_apply]), Homeomorph.apply_symm_apply _ _⟩

theorem phy_maps : MapsTo (phy s a ha) cl cl := fun z hz => by
  have h1 := (phy s a ha).continuous.continuousOn.image_closure (s := half) (mem_image_of_mem _ hz)
  rwa [phy_image] at h1

theorem phy_mark : phy s a ha (realPt (-1)) = pole := by
  have h1 : (mob0 ha).homeo (realPt (-1)) = pole := by
    show dilation a (exchange (translate 1 (realPt (-1)))) = _
    have : translate 1 (realPt (-1)) = pt 0 := by
      show pt (((-1 : ℝ) : ℂ) + 1) = pt 0
      push_cast; norm_num
    rw [this, N6_3.exchange_zero]; rfl
  cases s
  · exact h1
  · show mirror ((mob0 ha).homeo (realPt (-1))) = _
    rw [h1]; rfl

include ha in
theorem ordered_wph (hw : w.ordered) : (wph s a w).ordered := by
  have := N61_1.ordered_wdil (inv_pos.2 ha) hw
  cases s
  · exact this
  · exact N15_3.ordered_swap this

include ha in
theorem cum_wph (t : Side) (r : ℝ) : (wph s a w).cum t r = w.cum (s.select t t.opp) (a * r) := by
  have hc : ∀ t r, (N61_1.wdil a⁻¹ w).cum t r = w.cum t (a * r) := fun t r => by
    rw [N14_1.cum_wdil_div (inv_pos.2 ha), div_inv_eq_mul, mul_comm]
  cases s
  · exact hc t r
  · show (N61_1.wdil a⁻¹ w).swap.cum t r = _
    rw [N19_1Cor.cum_swap, hc]; rfl

include ha in
theorem fill_wph (hw : w.filling K) : (wph s a w).filling K :=
  fill_of_cum hw (ordered_wph ha hw.1.1) fun t r hr => ⟨_, _, mul_nonneg ha.le hr, cum_wph ha t r⟩

include ha in
theorem nonneg_wph (hw : w.nonneg) : (wph s a w).nonneg := fun t r hr => by
  rw [cum_wph ha]; exact hw _ _ (mul_nonneg ha.le hr)

include ha in
theorem wt_wph {y : ℝ} (hy : y ≠ 0) : wt w (-s.sign * (a * y)) = wt (wph s a w) y := by
  have h0 : ∀ t : Side, y ∈ t.ray → wt w (-s.sign * (a * y)) = wt (wph s a w) y := fun t ht => by
    have h1 : -s.sign * (a * y) ∈ (s.select t t.opp).ray := by
      have h2 : 0 < t.sign * y := ht
      have h3 := mul_pos ha h2
      cases s <;> cases t <;> (simp [Side.sign, Side.select, Side.opp, Side.ray] at h3 ⊢; linarith)
    rw [wt_ray _ h1, wt_ray _ ht, cum_wph ha]
    congr 1
    cases s <;> simp [Side.sign, abs_mul, abs_of_pos ha]
  rcases lt_or_gt_of_ne hy with h | h
  · exact h0 .left (ray_left.2 h)
  · exact h0 .right (ray_right.2 h)

include ha in
/-- The physical chord from the chord of the word in the coordinate of the marked point. -/
theorem chord_wph (hK : 0 < K) (hw : w.ordered) :
    chordal K w = inChart (s.select id mirror) (inChart (dilation a) (chordal K (wph s a w))) := by
  have hb := inv_pos.2 ha
  have h0 := N61_1.ordered_wdil hb hw
  have ht := N3_2.ae_trace hK hw
  have hdc : Continuous (dilation a) := N61_1.continuous_dilation ha.ne'
  have hdc' : Continuous (dilation a⁻¹) := N61_1.continuous_dilation hb.ne'
  have hid : ∀ c : Curve, (c.map (dilation a⁻¹)).map (dilation a) = c := N61_1.map_map_dil hb |> fun h c => by
    simpa using h c
  have hmm : ∀ c : Curve, (c.map mirror).map mirror = c := fun c => by
    rw [N15_8Fin.map_comp N3_2.continuous_mirror N3_2.continuous_mirror]
    exact N15_8Fin.map_ident c fun q => N1_1.mirror_mirror q
  have hcomm : ∀ c : Curve, (c.map mirror).map (dilation a) = (c.map (dilation a)).map mirror := fun c => by
    rw [N15_8Fin.map_comp N3_2.continuous_mirror hdc, N15_8Fin.map_comp hdc N3_2.continuous_mirror]
    congr 1; funext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt ((a : ℂ) * (-(star z))) = pt (-(star ((a : ℂ) * z)))
      simp
  have m1 := N61_1.measurable_cmap hdc
  have m2 := N61_1.measurable_cmap hdc'
  have m3 := N61_1.measurable_cmap N3_2.continuous_mirror
  cases s
  · show _ = Measure.map (fun c => c.map id) (inChart (dilation a) (chordal K (N61_1.wdil a⁻¹ w)))
    have : (fun c : Curve => c.map id) = id := funext fun c => N15_8Fin.map_ident c fun _ => rfl
    rw [this, Measure.map_id, chord_dil hK hw hb, inChart, inChart, Measure.map_map m1 m2]
    exact (Measure.map_id.symm.trans (congrArg (fun F => Measure.map F _) (funext fun c => (hid c).symm)))
  · show _ = Measure.map (fun c => c.map mirror) (Measure.map (fun c => c.map (dilation a))
      (chordal K (N61_1.wdil a⁻¹ w).swap))
    rw [chord_swap hK h0, chord_dil hK hw hb, inChart, inChart, Measure.map_map m1 m3, Measure.map_map m3 (m1.comp m3),
      Measure.map_map (m3.comp (m1.comp m3)) m2]
    refine Measure.map_id.symm.trans (congrArg (fun F => Measure.map F _) (funext fun c => ?_))
    show c = ((((c.map (dilation a⁻¹)).map mirror).map (dilation a)).map mirror)
    rw [hcomm, hmm, hid]

/-- **Readings and laws in the image of a chamber.** -/
theorem conv (hK : 0 < K) (hf : StripChart f U p q) (hU : U ⊆ half) (hD1 : -1 ∉ D)
    (h : Rd K d (fun q => wt (wph s a w) (und q)) D f v) : ∃ v',
    Rd K d (wt w) ((fun q => -s.sign * (a * und q)) '' D) (Chamber.image ⟨U, p, q⟩ (phy s a ha)).chart v' ∧
      chordIn (Chamber.image ⟨U, p, q⟩ (phy s a ha)).chart K v' = inChart (phy s a ha) (chordIn f K v) := by
  have hS := (phy s a ha).continuous
  have hIU : (Chamber.image ⟨U, p, q⟩ (phy s a ha)).U ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact (phy_half ha z).2 (hU hz)
  have ht := N3_2.ae_trace hK h.fill.1.1
  have hpost : Rd K d (wt w) ((fun q => -s.sign * (a * und q)) '' D) (phy s a ha ∘ f) v := by
    refine h.post (fun z hz => (phy_half ha z).1 hz) (phy s a ha).injective ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : y ≠ -1 := fun h => hD1 (h ▸ hy)
    exact ⟨y, hy, phy_real ha hy1, wt_wph ha (neg_ne_zero.2 (inv_ne_zero fun h => hy1 (by linarith)))⟩
  have hlaw : inChart (phy s a ha) (chordIn f K v) = inChart (phy s a ha ∘ f) (chordal K v) :=
    inChart_comp ht hf.1.1.2 (maps_chart hf hU) hS.continuousOn
  have hp0 : StripChart ((mob0 ha).homeo ∘ f) ((mob0 ha).homeo '' U) ((mob0 ha).homeo p) ((mob0 ha).homeo q) :=
    ⟨⟨(mob0 ha).post hU hf.1.1, congrArg _ hf.1.2.1, congrArg _ hf.1.2.2⟩,
      (mob0 ha).homeo.injective.comp_injOn hf.2⟩
  rw [hlaw]
  cases s
  · exact to_chart hK (C := Chamber.image ⟨U, p, q⟩ (phy .left a ha)) hp0 hIU hpost
  · have hpU : pole ∉ (mob0 ha).homeo '' U := by
      rintro ⟨z, hz, he⟩
      exact N17_2Comp.pole_not_mem_half (he ▸ (mob0 ha).half.mapsTo (hU hz))
    have h1 := N15_8Fin.strip_mirror hp0 hpU
    have e : mirror '' ((mob0 ha).homeo '' U) = phy .right a ha '' U := by rw [image_image]; rfl
    rw [e] at h1
    obtain ⟨v', h2, h3⟩ := to_chart hK (C := Chamber.image ⟨U, p, q⟩ (phy .right a ha)) h1 hIU hpost.flip
    refine ⟨v', h2, h3.trans ?_⟩
    show chordIn ((phy .right a ha ∘ f) ∘ mirror) K v.swap = _
    rw [chordIn, chord_swap hK h.fill.1.1, inChart_comp ht N3_2.continuous_mirror.continuousOn mirror_maps
      ((hS.comp_continuousOn hf.1.1.2).comp N3_2.continuous_mirror.continuousOn mirror_maps)]
    exact inChart_congr ht fun z _ => by
      show phy .right a ha (f (mirror (mirror z))) = _
      rw [N1_1.mirror_mirror]; rfl

end IGBlueprint.Lib.N19_1Rep
