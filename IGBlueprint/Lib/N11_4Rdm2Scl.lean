import IGBlueprint.Lib.N11_4Rdm2Wish
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N8_1FinTv
import IGBlueprint.Lib.N5_3FinArms
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N11_2FinSca

/-! # Node 11.4: the middle chord in another scale of the half plane

The chart of a region between two shields is chosen up to a scale of the half plane. `rsc a d` is the chord `d` in the scale `a`:
the positions of the word divided by `a`, the chart after the dilation by `a`. The law, the region, the banks, the readings and the
comparisons `agrees` and `InOrder` do not see the scale. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.PocketExist

/-- The chord `d` in the scale `a` of the half plane. -/
def rsc (a : ℝ) (d : ChordData) : ChordData := ⟨N61_1.wdil a⁻¹ d.w, d.f ∘ dilation a⟩

variable {a b : ℝ} {d e : ChordData}

theorem dil_inv (ha : 0 < a) (z : Sph) : dilation a⁻¹ (dilation a z) = z := by
  have := dilation_inv (inv_pos.2 ha) z
  rwa [inv_inv] at this

theorem rsc_cum (ha : 0 < a) (s : Side) (r : ℝ) : (rsc a d).w.cum s r = d.w.cum s (a * r) := by
  show (N61_1.wdil a⁻¹ d.w).cum s r = _
  rw [N5_3Fin.cum_wdil_div (inv_pos.2 ha), div_inv_eq_mul, mul_comm]

theorem rsc_real (u : ℝ) : (rsc a d).f (realPt u) = d.f (realPt (a * u)) := congrArg d.f (N61_1.dilation_realPt a u)

theorem abs_scale (ha : 0 < a) (u : ℝ) : a * |u| = |a * u| := by rw [abs_mul, abs_of_pos ha]

theorem ray_scale (ha : 0 < a) {s : Side} {u : ℝ} (hu : u ∈ s.ray) : a * u ∈ s.ray := by
  have h : 0 < s.sign * u := hu
  show 0 < s.sign * (a * u)
  rw [mul_left_comm]
  exact mul_pos ha h

theorem rsc_region (ha : 0 < a) : (rsc a d).region = d.region := by
  show (d.f ∘ dilation a) '' half = d.f '' half
  rw [image_comp, image_dil_half ha]

theorem rsc_launch : (rsc a d).launch = d.launch := by
  have h0 : dilation a (pt 0) = pt 0 := by
    show pt ((a : ℂ) * 0) = pt 0
    rw [mul_zero]
  exact congrArg d.f h0

theorem rsc_goal : (rsc a d).goal = d.goal := rfl

theorem rsc_bank (ha : 0 < a) (s : Side) : bank (rsc a d).f s = bank d.f s := by
  show (d.f ∘ dilation a) '' s.physicalRay = d.f '' s.physicalRay
  rw [image_comp, image_dil_ray ha]

theorem coord_rsc (z : ℂ) : localCoord (rsc a d).f z = localCoord d.f ((a : ℂ) * z) := rfl

theorem rsc_good (ha : 0 < a) (h : d.good) : (rsc a d).good := by
  obtain ⟨h1, ⟨⟨r1, r2, r3, r4, r5⟩, h3⟩, h4⟩ := h
  have hD := N17_2Rev.continuous_dilation ha
  refine ⟨N8_1Fin.ready_wdil (inv_pos.2 ha) h1, ⟨⟨r1, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [rsc_region ha]; exact r2
  · rw [rsc_region ha]
    exact r3.comp ⟨mapsTo_dil ha, (injective_dil ha).injOn, (image_dil_half ha).ge⟩
  · exact r4.comp hD.continuousOn (mapsTo_dil ha)
  · intro z hz hp
    exact (r5 ((a : ℂ) * z) (mapsTo_dil ha hz) hp).comp z ((differentiableAt_id).const_mul (a : ℂ))
  · exact h3.comp hD.continuousOn (mapsTo_dil_closure ha)
  · rw [rsc_region ha]; exact h4

theorem rsc_bounded (ha : 0 < a) {N : ℕ} {B : ℝ} (h : d.bounded N B) : (rsc a d).bounded N B := fun s => by
  refine ⟨?_, fun r hr => ?_⟩
  · have : ((rsc a d).w.atSide s).length = (d.w.atSide s).length := by
      cases s
      · exact (N61_1.length_left _ _).symm
      · exact (N61_1.length_right _ _).symm
    rw [this]; exact (h s).1
  · rw [rsc_cum ha]
    exact (h s).2 _ (mul_nonneg ha.le hr)

theorem rsc_rsc (ha : 0 < a) (d : ChordData) : (rsc a⁻¹ (rsc a d)).f = d.f := by
  funext z
  exact congrArg d.f (dilation_inv ha z)

theorem rsc_law (ha : 0 < a) {k : ℝ} (hk : 0 < k) (h : d.good) : (rsc a d).law k = d.law k := by
  have hai := inv_pos.2 ha
  have hD := N17_2Rev.continuous_dilation ha
  have ho := h.1.1
  have ho' : (N61_1.wdil a⁻¹ d.w).ordered := N61_1.ordered_wdil hai ho
  have e : chordal k d.w = (chordal k (N61_1.wdil a⁻¹ d.w)).map fun X => X.map (dilation a) := by
    rw [N61_1.chordal_wdil' hk ho hai, Measure.map_map (N61_1.measurable_cmap hD) (N61_1.measurable_cmap
      (N17_2Rev.continuous_dilation hai))]
    have h1 : (fun X : Curve => X.map (dilation a)) ∘ (fun X => X.map (dilation a⁻¹)) = id := funext fun X => by
      have := N61_1.map_map_dil hai X
      rwa [inv_inv] at this
    rw [h1, Measure.map_id]
  have hf := h.2.1.2
  have am := N14_1.aemeasurable_map_chordal hk ho hf
  show (chordal k (N61_1.wdil a⁻¹ d.w)).map _ = (chordal k d.w).map _
  rw [e] at am ⊢
  rw [AEMeasurable.map_map_of_aemeasurable am (N61_1.measurable_cmap hD).aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace hk ho'] with X hX
  exact (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hX hD.continuousOn
    (mapsTo_dil_closure ha) hf).symm

/-! ### Comparisons -/

theorem dil_bdry (ha : 0 < a) {u : Sph} (hu : u ∈ closure half \ half) : dilation a u ∈ closure half \ half :=
  ⟨mapsTo_dil_closure ha hu.1, fun h => hu.2 (by
    have := mapsTo_dil (inv_pos.2 ha) h
    rwa [dil_inv ha] at this)⟩

theorem tend_dil (ha : 0 < a) (u : Sph) : Tendsto (dilation a) (𝓝[half] u) (𝓝[half] (dilation a u)) :=
  tendsto_nhdsWithin_iff.2 ⟨((N17_2Rev.continuous_dilation ha).tendsto u).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ h => mapsTo_dil ha h⟩

theorem reading_left (ha : 0 < a) {u v : Sph} (h : d.sameReading e (dilation a u) v) : (rsc a d).sameReading e u v := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨s, x, hx, y, hy, h1, h2, h3⟩
  · exact Or.inl ⟨injective_dil ha (h.trans rfl), h'⟩
  · refine Or.inr (Or.inl ⟨injective_dil ha (h.trans ?_), h'⟩)
    show pt 0 = pt ((a : ℂ) * 0)
    rw [mul_zero]
  · refine Or.inr (Or.inr ⟨s, a⁻¹ * x, ray_scale (inv_pos.2 ha) hx, y, hy, ?_, h2, ?_⟩)
    · rw [← N61_1.dilation_realPt, ← h1, dil_inv ha]
    · rw [rsc_cum ha, abs_scale ha, mul_inv_cancel_left₀ ha.ne']; exact h3

theorem reading_symm {u v : Sph} (h : d.sameReading e u v) : e.sameReading d v u := by
  rcases h with h | h | ⟨s, x, hx, y, hy, h1, h2, h3⟩
  exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr ⟨s, y, hy, x, hx, h2, h1, h3.symm⟩)]

/-- The inverse chart in the scale `a`. -/
theorem inv_rsc (ha : 0 < a) (hi : InjOn d.f half) {q : Sph} (hq : q ∈ d.region) :
    InverseOn (rsc a d).f half q = dilation a⁻¹ (InverseOn d.f half q) := by
  obtain ⟨x, hx, rfl⟩ := hq
  have hi' : InjOn (rsc a d).f half := hi.comp (injective_dil ha).injOn (mapsTo_dil ha)
  have e1 : (rsc a d).f (dilation a⁻¹ x) = d.f x := congrArg d.f (dilation_inv ha x)
  have h1 := N14_1.inverseOn_spec (f := (rsc a d).f) (K := half) (y := d.f x) ⟨_, mapsTo_dil (inv_pos.2 ha) hx, e1⟩
  have h2 := N14_1.inverseOn_spec (f := d.f) (K := half) (y := d.f x) ⟨x, hx, rfl⟩
  have h3 : InverseOn d.f half (d.f x) = x := hi h2.1 hx h2.2
  rw [h3]
  exact hi' h1.1 (mapsTo_dil (inv_pos.2 ha) hx) (h1.2.trans e1.symm)

theorem agrees_symm {Z : Region} (h : d.agrees e Z) : e.agrees d Z := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- `agrees` does not see the scale of the first chord. -/
theorem agrees_left (ha : 0 < a) (hd : d.good) (he : e.good) {Z : Region} (hZ : IsOpen Z) (h : d.agrees e Z) : (rsc a d).agrees e Z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [rsc_region ha]; exact h1, fun u hu hz => ?_, fun u hu hz => ?_⟩
  · obtain ⟨v, hv, g1, g2, g3⟩ := h2 _ (dil_bdry ha hu) hz
    exact ⟨v, hv, g1, reading_left ha g2, g3.comp (tend_dil ha u)⟩
  · obtain ⟨v, hv, g1, g2, g3⟩ := h3 u hu hz
    refine ⟨dilation a⁻¹ v, dil_bdry (inv_pos.2 ha) hv, g1.trans (congrArg d.f (dilation_inv ha v)).symm,
      reading_symm (reading_left ha (by rw [dilation_inv ha]; exact reading_symm g2)), ?_⟩
    refine (((N17_2Rev.continuous_dilation (inv_pos.2 ha)).tendsto v).comp g3).congr' ?_
    have h5 : ∀ᶠ q in 𝓝[half] u, e.f q ∈ Z :=
      ((he.2.1.2 u hu.1).mono subset_closure).eventually (hZ.mem_nhds hz)
    filter_upwards [h5, self_mem_nhdsWithin] with q hq hq'
    have : e.f q ∈ d.region := (h1.symm ▸ (⟨mem_image_of_mem _ hq', hq⟩ : e.f q ∈ e.region ∩ Z) : e.f q ∈ d.region ∩ Z).1
    exact (inv_rsc ha hd.2.1.1.2.2.1.injOn this).symm

theorem agrees_rsc (ha : 0 < a) (hb : 0 < b) (hd : d.good) (he : e.good) {Z : Region} (hZ : IsOpen Z) (h : d.agrees e Z) :
    (rsc a d).agrees (rsc b e) Z :=
  agrees_symm (agrees_left hb he (rsc_good ha hd) hZ (agrees_symm (agrees_left ha hd he hZ h)))

theorem value_dil (c : ℝ) {q : Sph} (hq : q ∈ half) : value (dilation c q) = (c : ℂ) * value q := by
  obtain ⟨z, -, rfl⟩ := hq
  rfl

/-- `InOrder` does not see the scales. -/
theorem order_rsc (ha : 0 < a) (hb : 0 < b) (he : e.good) {Z : Region} (hr : d.region ∩ Z = e.region ∩ Z) (h : InOrder d e Z) :
    InOrder (rsc a d) (rsc b e) Z := by
  intro O hO hOZ x x' y y' hx hx' nx nx' tx tx' hxx
  set T' := localCoord (InverseOn (rsc b e).f half ∘ (rsc a d).f) with hT
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  let m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (a : ℂ) hac
  have hm : ∀ z, m z = (a : ℂ) * z := fun _ => rfl
  have nh : ∀ t : ℝ, 𝓝[m '' O] ((a * t : ℝ) : ℂ) = map m (𝓝[O] (t : ℂ)) := fun t => by
    rw [m.isEmbedding.map_nhdsWithin_eq, hm, Complex.ofReal_mul]
  have key : ∀ z ∈ O, localCoord (InverseOn e.f half ∘ d.f) (m z) = (b : ℂ) * T' z := fun z hz => by
    have h1 : d.f (pt (m z)) ∈ e.region :=
      (hr ▸ (⟨⟨pt (m z), mapsTo_dil ha ⟨z, (hOZ hz).1, rfl⟩, rfl⟩, (hOZ hz).2⟩ : d.f (pt (m z)) ∈ d.region ∩ Z) :
        d.f (pt (m z)) ∈ e.region ∩ Z).1
    have h2 : T' z = value (dilation b⁻¹ (InverseOn e.f half (d.f (pt (m z))))) :=
      congrArg value (inv_rsc hb he.2.1.1.2.2.1.injOn h1)
    rw [h2, value_dil _ (N14_1.inverseOn_spec h1).1, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hb.ne', Complex.ofReal_one, one_mul]
    rfl
  have tn : ∀ t s : ℝ, Tendsto T' (𝓝[O] (t : ℂ)) (𝓝 (s : ℂ)) →
      Tendsto (localCoord (InverseOn e.f half ∘ d.f)) (𝓝[m '' O] ((a * t : ℝ) : ℂ)) (𝓝 ((b * s : ℝ) : ℂ)) := fun t s hts => by
    rw [nh, tendsto_map'_iff, Complex.ofReal_mul]
    refine (hts.const_mul (b : ℂ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (key z hz).symm
  have := h (m '' O) (hO.image _ m.continuous.continuousOn) (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, (hOZ hz).2⟩
      have : pt (m z) ∈ half := mapsTo_dil ha ⟨z, (hOZ hz).1, rfl⟩
      obtain ⟨z', hz', e'⟩ := this
      rwa [← OnePoint.coe_injective e'])
    (a * x) (a * x') (b * y) (b * y') (by rw [← rsc_real]; exact hx) (by rw [← rsc_real]; exact hx')
    (by rw [nh]; exact nx.map _) (by rw [nh]; exact nx'.map _) (tn _ _ tx) (tn _ _ tx') (mul_lt_mul_of_pos_left hxx ha)
  exact lt_of_mul_lt_mul_left this hb.le

/-! ### The middle chord -/

/-- The middle chord in the scale `a`. -/
def scl (a : ℝ) (x : MidChord) : MidChord := ⟨x.D₀, x.D₁, rsc a x.d, x.c, x.P⟩

variable {J₀ J₁ : Junction} {κ : Shape} {x : MidChord}

theorem scl_trim : trim J₀ J₁ κ (scl a x) = trim J₀ J₁ κ x := rfl

theorem scl_key : (scl a x).key J₀ J₁ κ = x.key J₀ J₁ κ := rfl

theorem scl_arc (ha : 0 < a) (m : Curve) : (scl a x).Arc J₀ J₁ κ m ↔ x.Arc J₀ J₁ κ m := by
  have h1 : (scl a x).d.launch = x.d.launch := rsc_launch
  have h2 : (scl a x).d.region = x.d.region := rsc_region ha
  constructor <;> intro h
  · exact ⟨h.simple, h.start.trans h1, h.inside.trans h2.le, h.finish, h.first, h.central₀, h.central₁, h.crossing₁, h.center₀, h.center₁⟩
  · exact ⟨h.simple, h.start.trans h1.symm, h.inside.trans h2.ge, h.finish, h.first, h.central₀, h.central₁, h.crossing₁, h.center₀,
      h.center₁⟩

theorem scl_ok (ha : 0 < a) {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N : ℕ} {B : ℝ} (h : x.OK J₀ J₁ κ r₀ r₁ ρ N B) :
    (scl a x).OK J₀ J₁ κ r₀ r₁ ρ N B := by
  have h1 : (scl a x).d.launch = x.d.launch := rsc_launch
  have h2 : (scl a x).d.region = x.d.region := rsc_region ha
  have hz : ∀ (e : End) (t : ℝ), (zoomData e t (rsc a x.d)).region = (zoomData e t x.d).region := fun e t =>
    rsc_region (d := zoomData e t x.d) ha
  have fr : ∀ u : ℝ, (scl a x).d.f (realPt u) = x.d.f (realPt (a * u)) := fun u => rsc_real u
  have wr : ∀ (s : Side) (u : ℝ), (scl a x).d.w.cum s |u| = x.d.w.cum s |a * u| := fun s u => by
    rw [← abs_scale ha]; exact rsc_cum ha s |u|
  have fz : ∀ (e : End) (t u : ℝ), (zoomData e t (scl a x).d).f (realPt u) = (zoomData e t x.d).f (realPt (a * u)) := fun e t u =>
    rsc_real (d := zoomData e t x.d) u
  have mk : ∀ u ∈ (scl a x).d.w.marks, a * u ∈ x.d.w.marks := fun u hu => by
    obtain ⟨m, hm, rfl⟩ := N61_1.mem_marks_wdil hu
    rwa [mul_inv_cancel_left₀ ha.ne']
  exact {
    apart := h.apart
    good := rsc_good ha h.good
    bounded := rsc_bounded ha h.bounded
    path_simple := h.path_simple
    path_half := h.path_half
    tip := h1.trans h.tip
    goal := h.goal
    front := h.front
    flanks₀ := h.flanks₀
    flanks₁ := h.flanks₁
    region := by rw [h2]; exact h.region
    banks := fun s => (rsc_bank ha s).le.trans (h.banks s)
    meets₀ := by
      have := h.meets₀
      rwa [← hz] at this
    meets₁ := by
      have := h.meets₁
      rwa [← hz] at this
    readings₀ := fun s u hu hn => by
      rw [wr, fr]
      exact h.readings₀ s (a * u) (ray_scale ha hu) (by rw [← fz]; exact hn)
    readings₁ := fun s u hu hn => by
      rw [wr]
      exact h.readings₁ s (a * u) (ray_scale ha hu) (by rw [← fz]; exact hn)
    off_path := fun s u hu => by
      rw [wr, fr]
      exact h.off_path s (a * u) (ray_scale ha hu)
    off_flanks := fun s u hu => by
      rw [wr, fr]
      exact h.off_flanks s (a * u) (ray_scale ha hu)
    clean₀ := fun u hu h0 => by
      rw [fz, fr]
      exact h.clean₀ (a * u) (mk u hu) (mul_ne_zero ha.ne' h0)
    clean₁ := fun u hu h0 => by
      show (zoomData _ _ (scl a x).d).f (realPt u) ∉ _
      rw [fz]
      exact h.clean₁ (a * u) (mk u hu) (mul_ne_zero ha.ne' h0) }

end IGBlueprint.Lib.N11_4Rdm2
