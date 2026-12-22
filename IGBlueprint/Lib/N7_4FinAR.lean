import IGBlueprint.Lib.N7_4FinAQ

/-!
# Node 7.4: regions beyond a first arc, composed

`Beh s u f A w`: `f` is a chart of a region beyond the arc `A` on the side `s`, whose wall `w` is the wall `u`
seen through `f`. `beh_right`, `beh_left`: the two ways to compose with a chart that keeps the ray `s`.
`beh_turn`: the second pass on the side `s`, read from the reversed line in the region.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 near seen realPt_mem sign_ne sign_opp realPt_zero)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {f g : SphereMap}

theorem Kp.iff (hf : Kp s f) {p : Sph} (hp : p ∈ closure half) : f p ∈ s.physicalRay ↔ p ∈ s.physicalRay := by
  rcases N7_3Fin.closed_cases hp with h1 | h1 | ⟨x, rfl⟩
  · constructor
    · rintro ⟨v, -, e⟩
      exact absurd (hf.emb.up h1) (e ▸ N7_3Fin.realPt_not_half v)
    · rintro ⟨v, -, e⟩
      exact absurd h1 (e ▸ N7_3Fin.realPt_not_half v)
  · rw [h1, hf.emb.inf]
  · rw [hf.ray]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, e⟩ => N7_3Fin.realPt_inj e ▸ hz⟩

/-- A chart that keeps a ray moves its points along the ray. -/
theorem Kp.to (hf : Kp s f) {y : ℝ} (hy : 0 < s.sign * y) : ∃ z, 0 < s.sign * z ∧ f (realPt y) = realPt z := by
  obtain ⟨z, hz, e⟩ := (hf.ray y).2 hy
  exact ⟨z, hz, e.symm⟩

theorem Kp.near_iff (hg : Kp s g) {y z : ℝ} (hy : 0 < s.sign * y) (e : g (realPt y) = realPt z) :
    near s (f ∘ g) y ↔ near s f z := by
  set h : ℝ → ℝ := fun y => (value (g (realPt y))).re with hh
  have hc : Continuous h := hg.emb.continuous_re
  have hy' : h y = z := Emb.re_eq e
  have hloc : ∀ᶠ x in 𝓝 y, g (realPt x) = realPt (h x) := by
    have h1 : ∀ᶠ x in 𝓝 y, 0 < s.sign * x :=
      ((continuous_const.mul continuous_id).tendsto y).eventually (lt_mem_nhds hy)
    filter_upwards [h1] with x hx
    obtain ⟨w, -, hw⟩ := hg.to hx
    rw [hw]
    show realPt w = realPt (h x)
    rw [show h x = w from Emb.re_eq hw]
  constructor
  · intro hne
    have hi : InjOn h {x | g (realPt x) = realPt (h x)} := by
      intro a ha b hb hab
      have h3 : g (realPt a) = g (realPt b) := by
        rw [show g (realPt a) = realPt (h a) from ha, show g (realPt b) = realPt (h b) from hb, hab]
      exact N7_3Fin.realPt_inj (hg.emb.inj (realPt_mem a) (realPt_mem b) h3)
    have h4 := N7_3Fin.nhds_le_map hc hloc hi
    rw [hy'] at h4
    refine h4 ?_
    show ∀ᶠ x in 𝓝 y, f (realPt (h x)) ∈ s.physicalRay
    filter_upwards [hne, hloc] with x hx hx'
    rwa [Function.comp_apply, hx'] at hx
  · intro hne
    have h5 : Tendsto h (𝓝 y) (𝓝 z) := hy' ▸ hc.tendsto y
    filter_upwards [h5.eventually hne, hloc] with x hx hx'
    rwa [Function.comp_apply, hx']

theorem Kp.seen_eq (hg : Kp s g) {u : Wall} {y z : ℝ} (hy : 0 < s.sign * y) (e : g (realPt y) = realPt z) :
    seen s u (f ∘ g) y = seen s u f z := by
  unfold seen
  rw [Function.comp_apply, e]
  exact if_congr (hg.near_iff hy e) rfl rfl

/-- Dilations keep both rays. -/
theorem kp_dil {d : ℝ} (hd : 0 < d) (s : Side) : Kp s (dilation d) :=
  ⟨emb_dil hd, by rw [← realPt_zero, dil_real, mul_zero], dil_ray hd s⟩

theorem dil_dil (x y : ℝ) (p : Sph) : dilation x (dilation y p) = dilation (x * y) p := by
  rw [N17_2Chart.dilation_eq, N17_2Chart.dilation_eq, N17_2Chart.dilation_eq]
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (((x : ℝ) : ℂ) * (((y : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) + ((0 : ℝ) : ℂ)) = pt (((x * y : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ))
    push_cast
    ring_nf

/-- `f` is a chart of a region beyond the arc `A`, and `w` is the wall `u` seen through it. -/
structure Beh (s : Side) (u : Wall) (f : SphereMap) (A : Curve) (w : Wall) : Prop where
  emb : Emb f
  geo : ∀ m : Curve, Line m → m ∈ Gd s → Line (m.map f) ∧ m.map f ∈ Gd s ∧ ∃ A' : Curve,
    Side1 s A' (incident A' s.opp.sign) ∧ A'.map (pk s (m.map f)).chart = A ∧ ∃ a : ℝ, 0 < a ∧
      EqOn (f ∘ (pk s m).chart) ((pk s (m.map f)).chart ∘ ret s A' ∘ dilation a) (closure half)
  valid : w.valid
  nz : ∀ i, w.diff i ≠ 0
  own : ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r → w.val r = seen s u f (s.sign * r)

theorem beh_self {q : Profile} {A : Curve} (hT : Thr k s q A) (hs : q.required s) :
    Beh s (q.wall s) (ret s A) A ((thr s q A).wall s) :=
  ⟨hT.side.emb, fun _ hm hg => geo hT.side hm hg, hT.valid.1 s, hT.nz s hs, hT.own⟩

theorem sign_sign (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by
  rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]

/-- **A chart inside the region.** -/
theorem beh_right {u w w' : Wall} {A : Curve} (h : Beh s u f A w) (hg : Kp s g) (hv : w'.valid)
    (hz : ∀ i, w'.diff i ≠ 0)
    (hval : ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r → w'.val r = w.val |(value (g (realPt (s.sign * r)))).re|) :
    Beh s u (f ∘ g) A w' := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine ⟨h.emb.comp hg.emb, fun m hm hmg => ?_, hv, hz, ?_⟩
  · obtain ⟨h1, h2⟩ := hg.line hm hmg
    obtain ⟨d, hd, hE⟩ := hg.pocket hm hmg
    have e : m.map (f ∘ g) = (m.map g).map f := (N17_2Chart.map_map hK hK hm.sub hg.emb.cont hg.emb.maps h.emb.cont).symm
    rw [e]
    obtain ⟨h3, h4, A', h5, h6, a, ha, h7⟩ := h.geo _ h1 h2
    refine ⟨h3, h4, A', h5, h6, a * d, mul_pos ha hd, fun p hp => ?_⟩
    have h8 := hE hp
    rw [Function.comp_apply] at h8
    have h9 := h7 ((emb_dil hd).maps hp)
    rw [Function.comp_apply, Function.comp_apply] at h9
    show f (g ((pk s m).chart p)) = _
    rw [h8, Function.comp_apply, h9]
    show (pk s ((m.map g).map f)).chart (ret s A' (dilation a (dilation d p))) = (pk s ((m.map g).map f)).chart
      (ret s A' (dilation (a * d) p))
    rw [dil_dil]
  · obtain ⟨S, hS, hval⟩ := hval
    obtain ⟨S', hS', hown⟩ := h.own
    have h1 : {y : ℝ | ∃ z ∈ (fun x => s.sign * x) '' S', g (realPt y) = realPt z}.Finite := fin_pre hg.emb (hS'.image _)
    have h2 : ((fun r : ℝ => s.sign * r) ⁻¹' {y : ℝ | ∃ z ∈ (fun x => s.sign * x) '' S', g (realPt y) = realPt z}).Finite :=
      h1.preimage fun x _ y _ e => mul_left_cancel₀ (sign_ne s) e
    refine ⟨S ∪ _, hS.union h2, fun r hr h0 => ?_⟩
    rw [mem_union, not_or] at hr
    have hy : 0 < s.sign * (s.sign * r) := by rw [sign_sign]; exact h0
    obtain ⟨z, hz, e⟩ := hg.to hy
    have hzS : s.sign * z ∉ S' := fun hm => hr.2 ⟨z, ⟨_, hm, sign_sign s z⟩, e⟩
    rw [hval r hr.1 h0, e, show |(value (realPt z)).re| = s.sign * z from abs_side hz.le, hown _ hzS hz,
      sign_sign, hg.seen_eq hy e]

/-- **A region beyond an arc inside a region that keeps the ray.** -/
theorem beh_left {u u' w : Wall} {B : Curve} (h : Beh s u' g B w) (hf : Kp s f)
    (hval : ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r → u'.val r = u.val |(value (f (realPt (s.sign * r)))).re|) :
    Beh s u (f ∘ g) (B.map f) w := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine ⟨hf.emb.comp h.emb, fun m hm hmg => ?_, h.valid, h.nz, ?_⟩
  · obtain ⟨h3, h4, A', h5, h6, a, ha, h7⟩ := h.geo _ hm hmg
    have e : m.map (f ∘ g) = (m.map g).map f := (N17_2Chart.map_map hK hK hm.sub h.emb.cont h.emb.maps hf.emb.cont).symm
    rw [e]
    obtain ⟨h1, h2⟩ := hf.line h3 h4
    obtain ⟨d, hd, hE⟩ := hf.pocket h3 h4
    obtain ⟨hL, hG⟩ := line_side h5
    have hdk := kp_dil hd s.opp
    obtain ⟨c, hc, hC⟩ := hdk.pocket hL hG
    obtain ⟨hL', hG'⟩ := hdk.line hL hG
    have hS := side1_pk hL' hG'
    rw [opp_opp] at hS
    refine ⟨h1, h2, A'.map (dilation d), hS, ?_, c * a, mul_pos hc ha, fun p hp => ?_⟩
    · have hE1 : EqOn ((pk s ((m.map g).map f)).chart ∘ dilation d) (f ∘ (pk s (m.map g)).chart) (closure half) :=
        fun p hp => (hE hp).symm
      have hP := (side1_pk h1 h2).emb
      have hP' := (side1_pk h3 h4).emb
      rw [N17_2Chart.map_map hK hK h5.walk.sub (emb_dil hd).cont (emb_dil hd).maps hP.cont,
        N17_2Chart.map_congr h5.walk.sub hE1, ← h6,
        N17_2Chart.map_map hK hK h5.walk.sub hP'.cont hP'.maps hf.emb.cont]
    · have h8 := h7 hp
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply] at h8
      have h9 : (dilation a p) ∈ closure half := (emb_dil ha).maps hp
      have h10 := hE (h5.emb.maps h9)
      have h11 := hC h9
      rw [Function.comp_apply, Function.comp_apply] at h10 h11
      show f (g ((pk s m).chart p)) = (pk s ((m.map g).map f)).chart (ret s (A'.map (dilation d)) (dilation (c * a) p))
      rw [h8]
      refine h10.trans (congrArg _ (h11.trans ?_))
      show (pk s.opp (A'.map (dilation d))).chart (dilation c (dilation a p)) = (pk s.opp (A'.map (dilation d))).chart
        (dilation (c * a) p)
      rw [dil_dil]
  · obtain ⟨S, hS, hval⟩ := hval
    obtain ⟨S', hS', hown⟩ := h.own
    have h1 : {y : ℝ | ∃ z ∈ (fun x => s.sign * x) '' S, g (realPt y) = realPt z}.Finite := fin_pre h.emb (hS.image _)
    have h2 : ((fun r : ℝ => s.sign * r) ⁻¹' {y : ℝ | ∃ z ∈ (fun x => s.sign * x) '' S, g (realPt y) = realPt z}).Finite :=
      h1.preimage fun x _ y _ e => mul_left_cancel₀ (sign_ne s) e
    refine ⟨S' ∪ _, hS'.union h2, fun r hr h0 => ?_⟩
    rw [mem_union, not_or] at hr
    rw [hown r hr.1 h0]
    have hn : near s g (s.sign * r) ↔ near s (f ∘ g) (s.sign * r) :=
      eventually_congr (Eventually.of_forall fun x => (hf.iff (h.emb.maps (realPt_mem x))).symm)
    unfold seen
    by_cases hc : near s g (s.sign * r)
    · rw [ite_eq_left hc, ite_eq_left (hn.1 hc)]
      obtain ⟨z, hz, e⟩ := hc.self_of_nhds
      have hz : 0 < s.sign * z := hz
      have hzS : s.sign * z ∉ S := fun hm => hr.2 ⟨z, ⟨_, hm, sign_sign s z⟩, e.symm⟩
      rw [Function.comp_apply, ← e, show |(value (realPt z)).re| = s.sign * z from abs_side hz.le, hval _ hzS hz,
        sign_sign]
    · rw [ite_eq_right hc, ite_eq_right fun h => hc (hn.2 h)]

/-- **The second pass, read from the reversed line in the region.** -/
theorem beh_turn (hk : ordinary k) {u w : Wall} {A m : Curve} (h : Beh s u f A w) (hm : Line m) (hg : m ∈ Gd s)
    {Φ : Curve × WalkPair → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ D, GP s Φ ((m.map f, A), D) ∂Dnk k s u (m.map f, A) =
      ∫⁻ D, turF f A Φ (changeEnds m, D) ∂UU k s.opp (uini k s.opp w.flip (changeEnds m)) := by
  obtain ⟨h1, h2, A', h3, h4, a, ha, h5⟩ := h.geo m hm hg
  exact dn_turn hk h.emb hm hg h1 h2 h3 h4 ha h5 h.valid h.nz h.own hΦ

end IGBlueprint.Lib.N7_4Fin
