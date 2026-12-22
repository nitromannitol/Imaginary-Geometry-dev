import IGBlueprint.Labels
import IGBlueprint.Lib.N12_1FinGeo

/-!
# Node 12.1: a usable pair of shields has a middle path

`usable_shields`: the two arcs of a usable pair lie on the two sides of the image of the axis in a chart
between them. A chart which exchanges the two sides would be excluded by `no_flip`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht Shield middle_side1)
open IGBlueprint.Lib.N7_3Fin (Side1 Walk Emb realPt_mem side1_incident)

/-! ### The axis -/

theorem axisFun_inj : InjOn N1_2.axisFun unitInterval := by
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 → N1_2.axisFun t = pt (((t / (1 - t) : ℝ) : ℂ) * Complex.I) := fun t _ h => by
    unfold N1_2.axisFun
    rw [ite_eq_left h]
    rfl
  have hp : N1_2.axisFun 1 = pole := by unfold N1_2.axisFun; rw [ite_eq_right (lt_irrefl _)]
  intro s hs t ht he
  rcases hs.2.lt_or_eq with h1 | rfl <;> rcases ht.2.lt_or_eq with h2 | rfl
  · rw [key s hs.1 h1, key t ht.1 h2] at he
    have h3 := congrArg Complex.im (pt_inj he)
    rw [N1_2.axis_im, N1_2.axis_im] at h3
    have h4 : (1 : ℝ) - s ≠ 0 := by linarith
    have h5 : (1 : ℝ) - t ≠ 0 := by linarith
    rw [div_eq_div_iff h4 h5] at h3
    linarith
  · rw [key s hs.1 h1, hp] at he
    exact absurd he (OnePoint.coe_ne_infty _)
  · rw [key t ht.1 h2, hp] at he
    exact absurd he.symm (OnePoint.coe_ne_infty _)
  · rfl

theorem axis_simple : N1_2.axisCurve.Simple := by
  have e : N1_2.axisCurve = Curve.ofRaw (N1_1.rawOf N1_2.continuousOn_axisFun) :=
    N1_1.ofFun_eq_rawOf N1_2.continuousOn_axisFun
  rw [e]
  refine N4_5B.simple_ofRaw fun u v h => Subtype.ext ?_
  exact axisFun_inj u.2 v.2 h

theorem axis_middle : Middle N1_2.axisCurve := by
  have h0 : halfChord N1_2.axisCurve := ⟨N1_2.axis_start, N1_2.axis_finish, N1_2.axis_chord.1.2.2⟩
  refine ⟨h0, axis_simple, fun p hp => ?_⟩
  rw [N9_3Fin.openTrace_simple axis_simple] at hp
  have h1 := N1_2.axis_trace_onAxis hp.1
  have h2 : p ≠ pole := fun h => hp.2 (.inr (h.trans N1_2.axis_finish.symm))
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h2
  obtain ⟨a, b⟩ := h1 z rfl
  refine ⟨z, lt_of_le_of_ne b fun h => hp.2 (.inl ?_), rfl⟩
  rw [N1_2.axis_start]
  exact congrArg pt (Complex.ext a h.symm)

/-- The region of the side `σ` of a middle path. -/
theorem middle_reg {M : Curve} (hM : Middle M) (σ : Side) : Reg σ M.trace (incident M σ.sign).chart := by
  have h := side1_reg (middle_side1 hM σ.opp)
  rwa [opp_opp] at h

theorem middle_side {M : Curve} (hM : Middle M) (σ : Side) : Side1 σ.opp M (incident M σ.sign) := by
  have h := middle_side1 hM σ.opp
  rwa [opp_opp] at h

theorem axis_cover {p : Sph} (hp : p ∈ half) (hn : p ∉ N1_2.axisCurve.trace) :
    ∃ σ : Side, p ∈ (incident N1_2.axisCurve σ.sign).chart '' half := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hzi : 0 < z.im := hz
  have hre : z.re ≠ 0 := fun h => hn (by
    have e : N1_2.axisCurve.trace = N1_2.axisFun '' unitInterval := N5_2.trace_ofFun N1_2.continuousOn_axisFun
    rw [e]
    have h1 : 0 < 1 + z.im := by linarith
    refine ⟨z.im / (1 + z.im), ⟨by positivity, by rw [div_le_one h1]; linarith⟩, ?_⟩
    unfold N1_2.axisFun
    rw [ite_eq_left (by rw [div_lt_one h1]; linarith)]
    refine congrArg pt (Complex.ext ?_ ?_)
    · rw [N1_2.axis_re, h]
    · rw [N1_2.axis_im]; field_simp; ring)
  obtain ⟨σ, hσ⟩ := N9_3Fin.sign_pos_or hre
  refine ⟨σ, (middle_reg axis_middle σ).absorb (pt '' {w : ℂ | 0 < w.im ∧ 0 < σ.sign * w.re}) ?_ ?_ ?_ ?_
    ⟨z, ⟨hzi, hσ⟩, rfl⟩⟩
  · rintro _ ⟨w, hw, rfl⟩; exact mem_half.2 hw.1
  · refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    have h2 : ∀ u v : ℝ, 0 < u → 0 < v → 0 < a * u + b * v := fun u v hu hv => by
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab; rw [hab]; linarith
      · have := mul_pos ha hu
        have := mul_nonneg hb hv.le
        linarith
    refine ⟨?_, ?_⟩
    · have := h2 _ _ hx.1 hy.1
      simpa using this
    · have := h2 _ _ hx.2 hy.2
      have e : σ.sign * (a • x + b • y).re = a * (σ.sign * x.re) + b * (σ.sign * y.re) := by
        simp; ring
      rw [e]; exact this
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hm
    have := (N1_2.axis_trace_onAxis hm w rfl).1
    have h3 := hw.2
    rw [this, mul_zero] at h3
    exact lt_irrefl _ h3
  · refine ⟨realPt σ.sign, ⟨σ.sign, by show 0 < σ.sign * σ.sign; rcases sgn σ with h | h <;> rw [h] <;> norm_num, rfl⟩, ?_⟩
    have h1 : Tendsto (fun t : ℝ => pt ((σ.sign : ℂ) + (t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (realPt σ.sign)) := by
      have : Continuous fun t : ℝ => pt ((σ.sign : ℂ) + (t : ℂ) * Complex.I) :=
        OnePoint.continuous_coe.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact h2
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    refine ⟨_, ⟨by simpa using ht0, ?_⟩, rfl⟩
    rcases sgn σ with h | h <;> simp [h]

/-! ### Lifting a chart -/

/-- A chart of a smaller region factors through the chart of a larger one. -/
theorem cht_lift {g F : SphereMap} (hg : Cht g) (hF : Cht F) (hs : F '' half ⊆ g '' half) :
    ∃ ψ : SphereMap, Cht ψ ∧ ∀ p ∈ closure half, g (ψ p) = F p := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hKc : IsClosed (g '' closure half) := (hK.image_of_continuousOn hg.cont).isClosed
  have hsub : ∀ p ∈ closure half, F p ∈ g '' closure half := fun p hp =>
    closure_minimal (hs.trans (image_mono subset_closure)) hKc (hF.cont.image_closure ⟨p, hp, rfl⟩)
  have hjs : ∀ q ∈ g '' closure half, InverseOn g (closure half) q ∈ closure half ∧
    g (InverseOn g (closure half) q) = q := fun q hq => N14_1.inverseOn_spec hq
  set ψ : SphereMap := InverseOn g (closure half) ∘ F with hψ
  have he : ∀ p ∈ closure half, g (ψ p) = F p := fun p hp => (hjs _ (hsub p hp)).2
  have hc : ContinuousOn ψ (closure half) :=
    (N14_1.continuousOn_inverseOn hK hg.cont hg.inj).comp hF.cont hsub
  have hup : MapsTo ψ half half := fun p hp => by
    obtain ⟨q, hq, e⟩ := hs ⟨p, hp, rfl⟩
    have := hg.inj (subset_closure hq) (hjs _ (hsub p (subset_closure hp))).1
      (e.trans (he p (subset_closure hp)).symm)
    exact (show q = ψ p from this) ▸ hq
  refine ⟨ψ, ⟨hc, fun p hp q hq h => hF.inj hp hq (by rw [← he p hp, ← he q hq, h]), hup, fun z hz => ?_⟩, he⟩
  have hzh : pt z ∈ half := ⟨z, hz, rfl⟩
  have hval : ∀ w : ℂ, 0 < w.im → pt (localCoord ψ w) = ψ (pt w) := fun w hw =>
    N17_2Chart.pt_value fun h => N17_2Comp.pole_not_mem_half (h ▸ hup (mem_half.2 hw))
  have hi : 0 < (localCoord ψ z).im := mem_half.1 (hval z hz ▸ hup hzh)
  obtain ⟨a1, a2⟩ := cht_strict hg hi
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  refine (hasDerivAt_lift a1 a2 (cht_diffAt hF hz).hasDerivAt ?_ ?_).differentiableAt.differentiableWithinAt
  · have h1 : ContinuousAt ψ (pt z) := hc.continuousAt (mem_of_superset
      ((OnePoint.isOpenMap_coe _ hHo).mem_nhds hzh) subset_closure)
    have h2 : ContinuousAt value (ψ (pt z)) := by
      rw [← hval z hz]; exact N1_1.continuousAt_value _
    exact ContinuousAt.comp (g := value) (f := ψ ∘ pt) h2 (ContinuousAt.comp (g := ψ) (f := pt) h1 OnePoint.continuous_coe.continuousAt)
  · filter_upwards [hHo.mem_nhds hz] with w hw
    show value (g (pt (localCoord ψ w))) = value (F (pt w))
    rw [hval w hw, he _ (mem_cl.2 (le_of_lt hw))]

theorem ray_ne {σ : Side} {x : ℝ} (hx : x ∈ σ.ray) (hx' : x ∈ σ.opp.ray) : False :=
  N9_3Fin.disj_rays σ ⟨x, hx, rfl⟩ ⟨x, hx', rfl⟩

/-- **A chart does not exchange the sides**: no chart of a region of the half-plane fixing the ends carries
the ray `τ` onto the ray `τ.opp`. -/
theorem no_flip {ψ : SphereMap} (hψ : Cht ψ) (h0 : ψ (pt 0) = pt 0) (h1 : ψ pole = pole) (τ : Side)
    (hb : bank ψ τ = τ.opp.physicalRay) : False := by
  have hemb : Emb ψ := ⟨hψ.cont, hψ.inj, h1, hψ.up, hψ.diff⟩
  have hray := N7_3Fin.last_alongRay τ.opp
  have hsub := hray.walk.sub
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hsub hψ.cont
  set N := (alongRay τ.opp).map ψ with hN
  have htr : (alongRay τ.opp).trace = insert pole (insert (pt 0) τ.opp.physicalRay) := by
    rw [N7_3Fin.alongRay_trace]
    congr 1
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (show (0 : ℝ) ≤ τ.opp.sign * y from hy).eq_or_lt with h | h
      · left
        rcases sgn τ.opp with h2 | h2 <;> rw [h2] at h
        · rw [show y = 0 by linarith, N7_3Fin.realPt_zero]
        · rw [show y = 0 by linarith, N7_3Fin.realPt_zero]
      · exact .inr ⟨y, h, rfl⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨0, by show (0 : ℝ) ≤ τ.opp.sign * 0; rw [mul_zero], N7_3Fin.realPt_zero⟩
      · exact ⟨y, (show (0 : ℝ) < τ.opp.sign * y from hy).le, rfl⟩
  have hoff : ∀ p ∈ closure half, ψ p ∈ N.trace → p ∈ (alongRay τ.opp).trace := fun p hp h => by
    rw [m3] at h
    obtain ⟨q, hq, e⟩ := h
    exact hψ.inj (hsub hq) hp e ▸ hq
  have hw : Walk τ N := by
    refine ⟨by rw [m1, hray.walk.start, h0], ?_, disjoint_left.2 fun p hp hs => ?_⟩
    · rw [m3]; rintro _ ⟨q, hq, rfl⟩; exact hψ.maps (hsub hq)
    · rw [← hb] at hs
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hs
      have h2 := hoff _ (realPt_mem x) hp
      rw [htr] at h2
      rcases h2 with h2 | h2 | ⟨y, hy, h2⟩
      · exact OnePoint.coe_ne_infty _ h2
      · rw [← N7_3Fin.realPt_zero] at h2
        have h3 : 0 < τ.sign * x := hx
        rw [N7_3Fin.realPt_inj h2, mul_zero] at h3
        exact lt_irrefl _ h3
      · exact ray_ne hx (N7_3Fin.realPt_inj h2 ▸ hy)
  have hNs : N.Simple := N7_3Fin.simple_map hray.simple hsub hψ.cont hψ.inj
  have hS := (side1_incident hw hNs (by rw [m2, hray.fin, h1])).2
  set p := incident N τ.opp.sign
  have hreg : ψ '' half = p.chart '' half := by
    refine N7_3Fin.range_of_region hS hemb.pre (fun q hq hm => ?_) (fun q hq hq' h => ?_) ?_
    · have h2 := hoff q (subset_closure hq) hm
      rw [N7_3Fin.alongRay_trace] at h2
      rcases h2 with rfl | ⟨y, -, rfl⟩
      · exact N17_2Comp.pole_not_mem_half hq
      · exact N7_3Fin.realPt_not_half y hq
    · rcases N7_3Fin.closed_cases hq with h2 | rfl | ⟨x, rfl⟩
      · exact absurd h2 hq'
      · rw [h1] at h; exact absurd h N17_2Comp.pole_not_mem_half
      · rcases lt_trichotomy (τ.sign * x) 0 with h2 | h2 | h2
        · rw [m3]
          exact ⟨_, by rw [htr]; exact .inr (.inr (N7_3Fin.mem_opp.2 h2)), rfl⟩
        · have : x = 0 := by rcases sgn τ with h3 | h3 <;> rw [h3] at h2 <;> linarith
          rw [this, N7_3Fin.realPt_zero, h0, ← N7_3Fin.realPt_zero] at h
          exact absurd h (N7_3Fin.realPt_not_half 0)
        · have h3 : ψ (realPt x) ∈ bank ψ τ := ⟨_, ⟨x, h2, rfl⟩, rfl⟩
          rw [hb] at h3
          obtain ⟨y, -, h4⟩ := h3
          rw [← h4] at h
          exact absurd h (N7_3Fin.realPt_not_half y)
    · have h3 : ψ (realPt τ.sign) ∈ bank ψ τ :=
        ⟨_, ⟨τ.sign, by show 0 < τ.sign * τ.sign; rcases sgn τ with h | h <;> rw [h] <;> norm_num, rfl⟩, rfl⟩
      rw [hb] at h3
      obtain ⟨y, hy, h4⟩ := h3
      exact ⟨_, y, h4.symm, N7_3Fin.mem_opp.1 ⟨y, hy, rfl⟩⟩
  have hs1 := hemb.strip h0
  have hs2 := hS.emb.strip hS.ends.1
  rw [← hreg] at hs2
  obtain ⟨a, ha, hfg⟩ := N17_2Chart.stripChart_unique (fun h => by
    obtain ⟨q, hq, e⟩ := h
    exact N17_2Comp.pole_not_mem_half (e ▸ hψ.up hq)) hs1 hs2
  -- the bank `τ` of the chart of the pocket is the open trace
  have hbo := N9_3Fin.S1.bank_opp hS
  have h5 : ψ (realPt τ.sign) ∈ bank p.chart τ := by
    have hx : (realPt τ.sign) ∈ τ.physicalRay :=
      ⟨τ.sign, by show 0 < τ.sign * τ.sign; rcases sgn τ with h | h <;> rw [h] <;> norm_num, rfl⟩
    rw [show ψ (realPt τ.sign) = _ from hfg (realPt_mem _)]
    refine ⟨_, ⟨a * τ.sign, ?_, ?_⟩, rfl⟩
    · show 0 < τ.sign * (a * τ.sign)
      rcases sgn τ with h | h <;> rw [h] <;> linarith
    · show pt _ = pt _
      push_cast; rfl
  rw [hbo] at h5
  have h6 : ψ (realPt τ.sign) ∈ N.trace := N9_3Fin.openTrace_simple hNs ▸ h5 |>.1
  have h7 : ψ (realPt τ.sign) ∈ bank ψ τ :=
    ⟨_, ⟨τ.sign, by show 0 < τ.sign * τ.sign; rcases sgn τ with h | h <;> rw [h] <;> norm_num, rfl⟩, rfl⟩
  rw [hb] at h7
  exact disjoint_left.1 hw.off h6 h7

end IGBlueprint.Lib.N12_1Fin
