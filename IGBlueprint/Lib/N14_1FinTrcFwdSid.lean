import IGBlueprint.Lib.N14_1FinTrcFwdRed
import IGBlueprint.Lib.N14_1FinTrcFwdRdg
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N6_4FinFollow

/-!
# The gate lemma: one chord

* `far_cut`: the paths of the gate lemma keep the distance `rad E` from the cut, in the coordinates of the common part.
* `side`: the event of the gate lemma is the event of node 11.1 that the path is confined and that its reading is kept.
* `in_cap`: if the end of the chord is not in the common part, it is in the cap of the gate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)
open IGBlueprint.Lib.N60_4Fin (map_congr map_comp)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply)
open QuantumZipper (H)

variable {d : ChordData} {h e : SphereMap} {a E : ℝ} {u : ℂ → ℝ} {U : Sph → ℝ}

theorem Beyond.semh (hb : Beyond d h e) : Sem h where
  cont := by
    have h1 := hb.good.2.1.2.comp hb.sem.cont hb.sem.maps
    exact h1.congr fun p hp => (hb.eq p hp).symm
  injh := by
    intro p hp q hq e1
    rw [← hb.eq p (subset_closure hp), ← hb.eq q (subset_closure hq)] at e1
    exact hb.sem.injh hp hq (hb.good.2.1.1.2.2.1.injOn (hb.sem.up hp) (hb.sem.up hq) e1)
  up := by
    intro p hp
    rw [← hb.eq p (subset_closure hp)]
    exact hb.good.2.2 ⟨_, hb.sem.up hp, rfl⟩
  diff := by
    have hf : ∀ z ∈ H, DifferentiableAt ℂ (localCoord d.f) z := fun z hz => by
      refine hb.good.2.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun h1 => ?_
      exact pole_not (h1 ▸ hb.good.2.2 ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    intro z hz
    have h1 := (hf _ (hb.sem.mapsH hz)).comp_differentiableWithinAt z (hb.sem.diff z hz)
    refine h1.congr (fun w hw => ?_) ?_ <;>
    · show value (h (pt _)) = value (d.f (pt (localCoord e _)))
      rw [← hb.sem.pt_eq (by assumption), hb.eq _ (subset_closure ⟨_, by assumption, rfl⟩)]

/-- The common map of the two sides. -/
def Psi (h : SphereMap) (a : ℝ) : SphereMap := (h ∘ shS (tw a)) ∘ exchange

/-- The places in the common part where the path is stopped. -/
def Vs (h : SphereMap) (a : ℝ) (V : Set Sph) : Set Sph := closure half ∩ Psi h a ⁻¹' V

/-- The readings which are kept. -/
def kp (h : SphereMap) (a : ℝ) (V : Set Sph) (A : Set Curve) : Set Curve :=
  {x | x ∈ (setStop (Vs h a V)).hits ∧ x.through (Vs h a V) = x ∧ x.trace ⊆ closure half ∧ mapOnTrace (closure half) (Psi h a) x ∈ A}

theorem tw_pos (ha : 0 < a) : 0 < tw a := by unfold tw; have := Real.pi_pos; positivity

theorem core_img (d : ChordData) (e : SphereMap) (a : ℝ) : (part d e a).core '' closure half = (e ∘ shS (tw a)) '' closure half := by
  show ((e ∘ shS (tw a)) ∘ exchange) '' closure half = _
  rw [image_comp]
  congr 1
  refine Subset.antisymm (N9_3Fin.cht_exchange.maps.image_subset) fun p hp => ?_
  exact ⟨exchange p, N9_3Fin.cht_exchange.maps hp, N3_2.exchange_exchange p⟩

theorem excl {d : ChordData} {e : SphereMap} {p : Sph} (hp : p ∈ (part d e a).excluded) : ∃ z ∈ withRails, p = e (pt (J (wd a z))) := by
  obtain ⟨_, ⟨i, rfl⟩, z, hz, rfl⟩ := hp
  exact ⟨z, hz, rfl⟩

section
variable (hb : Beyond d h e) (hi : InjOn e (closure half)) (ha : 0 < a)
include hb hi ha

theorem core_cht : Cht (part d e a).core := ((hb.cap hi).shift (tw_pos ha)).cht.comp N9_3Fin.cht_exchange

omit hi in
theorem psi_eq {p : Sph} (hp : p ∈ closure half) : d.f ((part d e a).core p) = Psi h a p :=
  hb.eq _ ((shS_cht (tw_pos ha)).maps (N9_3Fin.cht_exchange.maps hp))

theorem Vs_eq (V : Set Sph) : Vs h a V = closure half ∩ (part d e a).core ⁻¹' (closure half ∩ d.f ⁻¹' V) := by
  ext p
  constructor
  · exact fun hp => ⟨hp.1, (core_cht hb hi ha).maps hp.1, by show d.f _ ∈ V; rw [psi_eq hb ha hp.1]; exact hp.2⟩
  · exact fun hp => ⟨hp.1, by show Psi h a p ∈ V; rw [← psi_eq hb ha hp.1]; exact hp.2.2⟩

omit hi in
theorem Vs_eq' (V : Set Sph) : Vs h a V = closure half ∩ (d.f ∘ (part d e a).core) ⁻¹' V := by
  ext p
  constructor
  · exact fun hp => ⟨hp.1, by show d.f _ ∈ V; rw [psi_eq hb ha hp.1]; exact hp.2⟩
  · exact fun hp => ⟨hp.1, by show Psi h a p ∈ V; rw [← psi_eq hb ha hp.1]; exact hp.2⟩

/-- **The paths stay off the gate.** -/
theorem far_cut (hu : Tfn u E) (hU : Rdg h u U) (h1 : ∀ x : ℝ, |x| ≤ 1 → U (realPt x) = 1) (hr : Real.exp (2 * tw a) - 1 ≤ rad E)
    {K : Set Sph} (hK : IsPreconnected K) (hKc : K ⊆ closure half) (h0 : pt 0 ∈ K) (hz : ∀ p ∈ K, ext u (d.f p) = 0) :
    Disjoint K (part d e a).excluded := by
  have hE := hb.cap hi
  have hs : K ⊆ e '' closure half := by
    refine hE.stay hK hKc ?_ h0 ⟨pole, N1_1.pole_mem_closure_half, hb.top⟩
    rintro _ hq ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have := hz _ hq
    rw [hb.eq _ (real_closed x)] at this
    exact one_ne_zero ((h1 x (abs_le.2 hx)).symm.trans (hU.zero _ (real_closed x) this))
  obtain ⟨hI, hI'⟩ := Inv_spec hE.cht
  set K' := InverseOn e (closure half) '' K with hK'
  have hc' : IsPreconnected K' := hK.image _ (hI.mono hs)
  have inv : ∀ p ∈ closure half, e p ∈ K → p ∈ K' := fun p hp hpK =>
    ⟨_, hpK, hE.cht.inj (hI' _ (hs hpK)).1 hp (hI' _ (hs hpK)).2⟩
  refine disjoint_left.2 fun p hp hpx => ?_
  obtain ⟨z, hz', rfl⟩ := excl hpx
  obtain ⟨q, hq, h2⟩ := J_near (wd_mem ha hz')
  have h3 := far_offU (hb.semh) hu hU hc' ?_ (inv _ N1_1.pole_mem_closure_half (hb.top ▸ h0)) ?_ h1 (inv _ (gate_mem ha hz') hp) hq
  · linarith [(wd_one ha hz').2]
  · rintro _ ⟨q, hq, rfl⟩; exact (hI' q (hs hq)).1
  · rintro _ ⟨q, hq, rfl⟩
    exact hU.zero _ (hI' q (hs hq)).1 (by rw [← hb.eq _ (hI' q (hs hq)).1, (hI' q (hs hq)).2]; exact hz q hq)

/-- **The event in the partition.** -/
theorem side (hu : Tfn u E) (hU : Rdg h u U) (h1 : ∀ x : ℝ, |x| ≤ 1 → U (realPt x) = 1) (hr : Real.exp (2 * tw a) - 1 ≤ rad E)
    {V : Set Sph} (hV : IsClosed V) {A : Set Curve} (hA : ∀ c ∈ A, c.finish ∈ V ∧ ∀ p ∈ c.trace, ext u p = 0)
    {c : Curve} (hc : c.trace ⊆ closure half) (h0 : c.start = pt 0) :
    (c.map d.f).through V ∈ A ↔ (part d e a).confined (setStop (Vs h a V)) c ∧ (part d e a).read (setStop (Vs h a V)) c ∈ kp h a V A := by
  have hdc := hb.good.2.1.2
  have hcc := core_cht hb hi ha
  have hX : ∀ x : Curve, x.trace ⊆ closure half → mapOnTrace (closure half) (Psi h a) x = x.map (d.f ∘ (part d e a).core) := fun x hx => by
    rw [mapOnTrace_apply hx]
    exact map_congr fun p hp => (psi_eq hb ha (hx hp)).symm
  constructor
  · intro hAc
    set W := closure half ∩ d.f ⁻¹' V with hW
    have hWc : IsClosed W := hdc.preimage_isClosed_of_isClosed isClosed_closure hV
    have t1 : (c.map d.f).through V = (c.through W).map d.f := (N11_3Fin.through_map (Z := V) hc hdc hV).1
    have hc1 : (c.through W).trace ⊆ closure half := (thr_sub c W).trans hc
    obtain ⟨hA1, hA2⟩ := hA _ hAc
    rw [t1] at hA1 hA2
    have hf : (c.through W).finish ∈ W := ⟨hc1 (fin_mem _), by
      rw [N6_4Fin.finish_map_on hc1 hdc] at hA1; exact hA1⟩
    have hst : (c.through W).start = pt 0 := by
      rw [← h0]
      show (c.part 0 _).run 0 = c.run 0
      rw [N1_1.part_run c (N15_3G1Cut.firstTime_mem c W) ⟨le_rfl, zero_le_one⟩, mul_zero]
    have hx := far_cut hb hi ha hu hU h1 hr (isPreconnected_Icc.image _ (N60_4Fin.run_cont _).continuousOn) hc1 (hst ▸ sta_mem _) fun p hp =>
      hA2 _ (by rw [N19_2.trace_map_eq hc1 hdc]; exact ⟨p, hp, rfl⟩)
    have hS := (hb.cap hi).shift (tw_pos ha)
    obtain ⟨x, x1, x2, x3, x4, x5, x6⟩ := red_in hcc hS (part_wall ha d e) (core_img d e a)
      (iUnion_mono fun i => image_mono fun z hz => hz.1) hc (h0 ▸ ⟨pole, N1_1.pole_mem_closure_half, hb.top⟩) hWc hf hx
    rw [← Vs_eq hb hi ha V] at x1 x2 x5 x6
    refine ⟨x2, ?_⟩
    rw [x1]
    refine ⟨x5, x6, x3, ?_⟩
    rw [hX x x3, ← map_comp (hcc.cont.mono x3) (hdc.mono ((image_mono x3).trans hcc.maps.image_subset)), x4, ← t1]
    exact hAc
  · rintro ⟨h2, h3, h4, h5, h6⟩
    rw [hX _ h5] at h6
    rw [Vs_eq' hb ha V] at h2 h3 h4 h5 h6
    rw [red_out hcc hdc hV hc h5 h2.1 h3 h4]
    exact h6

end

/-! ### The end of the chord in the cap -/

theorem wd_arc {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : ∃ s ∈ Icc (0 : ℝ) 1, J (wd a ⟨4, s⟩) = y := by
  have hπ := Real.pi_pos
  refine ⟨Real.arccos (-y) / π, ⟨div_nonneg (Real.arccos_nonneg _) hπ.le, (div_le_one hπ).2 (Real.arccos_le_pi _)⟩, ?_⟩
  have h1 : ‖wd a ⟨4, Real.arccos (-y) / π⟩‖ = 1 := by
    rw [wd_norm]; unfold tw; rw [Real.exp_eq_one_iff]; ring
  rw [J_unit h1]
  congr 1
  unfold wd Wh
  rw [Complex.neg_re, Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
  rw [show π * (4 * 0 + 0 * a - Real.arccos (-y) / π) = -Real.arccos (-y) by field_simp; ring, Real.cos_neg,
    Real.cos_arccos (by linarith [hy.2]) (by linarith [hy.1]), show π * (4 * a - 0 * 0 - a * 4) = 0 by ring, Real.exp_zero]
  ring

/-- **The end of the chord is in the cap.** -/
theorem in_cap (hb : Beyond d h e) (hi : InjOn e (closure half)) (ha : 0 < a) (hg : pole ∉ e '' closure half) : (part d e a).inCap 0 pole := by
  have hE := hb.cap hi
  have hT : 0 < tw a := tw_pos ha
  have hπ : 0 < π * a := mul_pos Real.pi_pos ha
  -- the points inside the wall
  have hin : ∀ z : ℂ, 0 ≤ z.im → ‖R z‖ < Real.exp (tw a) → e (pt z) ∈ closure half \ (gt a e '' transverse) := fun z hz h1 => by
    refine ⟨hE.cht.maps (closed_pt hz), fun h2 => ?_⟩
    rw [wall_eq ha, image_comp] at h2
    obtain ⟨p, hp, e1⟩ := h2
    have hp' : p = pt z := hE.cht.inj ((shS_cht hT).maps.image_subset (image_mono Ct_sub hp)) (closed_pt hz) e1
    rw [hp', shS_ct hT.le hz] at hp
    exact h1.ne hp
  -- the path from the end
  obtain ⟨z₀, hz₀, e0⟩ : ∃ z₀ ∈ H, exchange (pt z₀) = e (pt Complex.I) := by
    obtain ⟨z, hz, e1⟩ := N17_2Raw.mapsTo_exchange_half (hE.cht.up ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp, rfl⟩)
    exact ⟨z, hz, by rw [show pt z = exchange (e (pt Complex.I)) from e1, N3_2.exchange_exchange]⟩
  have hz₀' : 0 < z₀.im := hz₀
  set f : ℝ → Sph := fun t => exchange (pt (t * z₀)) with hf
  have hfc : Continuous f := N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp (by fun_prop))
  have f0 : f 0 = pole := by show exchange (pt ((0 : ℝ) * z₀)) = pole; rw [Complex.ofReal_zero, zero_mul]; exact N17_2Ends.exchange_pt_zero
  have hfm : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ closure half := fun t ht =>
    N9_3Fin.cht_exchange.maps (closed_pt (by rw [Complex.im_ofReal_mul]; exact mul_nonneg ht.1 hz₀'.le))
  obtain ⟨t, ht, h1, _, ⟨y, hy, rfl⟩, h2⟩ := hE.reach hfc.continuousOn hfm (f0 ▸ hg) (by
    show exchange (pt ((1 : ℝ) * z₀)) ∈ _
    rw [Complex.ofReal_one, one_mul, e0]; exact ⟨_, closed_pt (by simp), rfl⟩)
  -- the rest of the gate
  set Q : Set ℂ := {z | z.re ∈ Icc 1 4 ∧ z.im ∈ Icc 0 1} with hQ
  have hQc : IsPreconnected Q := (((convex_Icc (1 : ℝ) 4).linear_preimage Complex.reLm).inter ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)).isPreconnected
  have hQm : ∀ z ∈ Q, wd a z ∈ Ex := fun z hz => Wh_mem (by show a * z.re ≤ 4 * a; nlinarith [hz.1.2]) hz.2
  have hG : IsPreconnected (gt a e '' Q) := by
    refine hQc.image _ (hE.cht.cont.comp (OnePoint.continuous_coe.comp_continuousOn ?_) fun z hz => closed_pt (J_up (hQm z hz)))
    exact (((wd_cont a).continuousOn).add ((wd_cont a).continuousOn.inv₀ fun z _ => Wh_ne a _)).div_const 2
  have hF : IsPreconnected (f '' Icc 0 t) := isPreconnected_Icc.image _ hfc.continuousOn
  obtain ⟨s, hs, e2⟩ := wd_arc (a := a) hy
  have h3 : f t ∈ gt a e '' Q := ⟨⟨4, s⟩, ⟨⟨by norm_num, le_rfl⟩, hs⟩, by
    rw [← h2]; show e (pt (J (wd a ⟨4, s⟩))) = _; rw [e2]; rfl⟩
  have hU : IsPreconnected (f '' Icc 0 t ∪ gt a e '' Q) := IsPreconnected.union (f t) (mem_image_of_mem f ⟨ht.1.le, le_rfl⟩) h3 hF hG
  show pole ∈ connectedComponentIn (closure half \ (gt a e '' transverse)) (gt a e (1 + rCenter))
  refine hU.subset_connectedComponentIn (.inr ⟨1 + rCenter, ⟨⟨by simp [rCenter], by norm_num [rCenter]⟩, by norm_num [rCenter]⟩, rfl⟩) ?_ (.inl ⟨0, ⟨le_rfl, ht.1.le⟩, f0⟩)
  rintro _ (⟨r, hr, rfl⟩ | ⟨z, hz, rfl⟩)
  · rcases hr.2.lt_or_eq with h4 | rfl
    · refine ⟨hfm r ⟨hr.1, h4.le.trans ht.2⟩, fun h5 => h1 r ⟨hr.1, h4⟩ ?_⟩
      rw [wall_eq ha, image_comp] at h5
      exact image_mono ((shS_cht hT).maps.image_subset.trans' (image_mono Ct_sub)) h5
    · rw [← h2]
      exact hin y (by simp) (by rw [R_unit (abs_le.2 hy)]; exact Real.one_lt_exp_iff.2 hT)
  · refine hin _ (J_up (hQm z hz)) ?_
    rw [R_J (hQm z hz), wd_norm, Real.exp_lt_exp]
    nlinarith [hz.1.1]

end IGBlueprint.Lib.N14_1FinTrcFwd
