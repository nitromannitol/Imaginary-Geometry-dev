import IGBlueprint.Lib.N6_3Hid
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.N3_2
import IGBlueprint.S03

/-!
# Node 6.3, final assembly: the chord read from another root

* `Cmp k`: the first clause of node 4.1 at the variance `k`, used as a hypothesis;
* `null_of_open'`, `rev_null_of_open'`, `n6_3_of_hid'`: the results of `N6_3Open`, `N6_3Hid`
  and `N6_3Field` that use node 4.1, with `Cmp k` as a hypothesis;
* `openLaunch_translate`: the opening comparison for a real translation. Near `0` the conjugate of
  `z ↦ z + y` by the exchange is `z ↦ z / (1 - y z)`, with the inverse `mob y z = z / (1 + y z)`;
* **`rev_translate_null`**: the reversed adjacent chord from the root `y` charges no null terminal
  germ set of the terminal reference (IG.tex 2378-2384).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib.N6_3 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest

/-- The first clause of node 4.1 at the variance `q`. -/
def Cmp (q : ℝ) : Prop :=
  ∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
    Equivalent (A.experiment N q) (B.experiment N q) ∧
    ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G

/-- `N6_3.null_of_open` from `Cmp`. -/
theorem null_of_open' {k : ℝ} (h41 : Cmp k) (hk : 0 < k) {u v : ℝ} (hu : -2 < u) (hv : -2 < v)
    {f : SphereMap} (hf : Continuous f) (hopen : OpenLaunch k u v f) (G : Set Curve)
    (hG : Germ stubSeq G) (h0 : termRef k u v G = 0) :
    termRef k u v ((fun c : Curve => c.map f) ⁻¹' G) = 0 := by
  obtain ⟨N, hN, B, hBw, hB, hm, hSBm, M, hM⟩ := hopen
  have hx := iso_exchange.continuous
  set G' := (fun c : Curve => c.map exchange) ⁻¹' G with hG'
  have hG'g : Germ stubSeq G' := germ_exchange hG
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hG'm : MeasurableSet G' := germ_measurable (measurable_stub _) hG'g
  have hmx : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap hx
  have h0' : adjLaw k u v G' = 0 := by
    rw [← h0]
    show _ = (adjLaw k u v).map (fun c : Curve => c.map exchange) G
    rw [Measure.map_apply hmx hGm]
  have hfm : MeasurableSet ((fun c : Curve => c.map f) ⁻¹' G) := N61_1.measurable_cmap hf hGm
  show (adjLaw k u v).map (fun c : Curve => c.map exchange) ((fun c : Curve => c.map f) ⁻¹' G) = 0
  rw [Measure.map_apply hmx hfm]
  have e : (fun c : Curve => c.map exchange) ⁻¹' ((fun c : Curve => c.map f) ⁻¹' G) =
      (fun c : Curve => c.map (conjX f)) ⁻¹' G' := by
    ext c
    show (c.map exchange).map f ∈ G ↔ (c.map (conjX f)).map exchange ∈ G
    rw [map_exchange_conjX hf]
  rw [e]
  have hwr := N37_3.adjacent_ready hu hv
  have hEq := (h41 N (N37_3.idLaunch _) B hN (N37_3.idLaunch_valid hN hwr) hB hm).1
  exact null_transfer hk hwr hN hBw hEq hSBm (continuous_conjX hf) hG'm
    (fun c h1 h2 => germ_congr hG'g M (hM c h1 h2).1)
    (fun c h1 h2 => germ_congr hG'g M (hM c h1 h2).2) h0'

/-- `N6_3Hid.rev_null_of_open` from `Cmp`. -/
theorem rev_null_of_open' {k u v : ℝ} (h41 : Cmp k) (hk : flowing k) (hu : -2 < u) (hv : -2 < v)
    (hrev : AdjacentReversal k v u) {g : SphereMap} {U : Region} {x y : Sph}
    (hg : ChordChart g U x y) (hgc : Continuous g) (hopen : OpenLaunch k u v g)
    (G : Set Curve) (hG : Germ stubSeq G) (h0 : termRef k u v G = 0) :
    backwards (inChart g (adjLaw k v u)) G = 0 := by
  rw [hrev.2.1 U x y g hg, N6_3Hid.inChart_comp_exchange hgc]
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  show (termRef k u v).map (fun c : Curve => c.map g) G = 0
  rw [Measure.map_apply (N61_1.measurable_cmap hgc) hGm]
  exact null_of_open' h41 hk.1 hu hv hgc hopen G hG h0

/-- `N6_3Field.n6_3_of_hid` from `Cmp`. -/
theorem n6_3_of_hid' {k : ℝ} (h41 : Cmp k) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w') :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_hid_null k w hk hw hid fun t ht =>
    ((uzChart_cont_run hk.1 hw ht).and
      (N6_3Arg.hsemi_of_rest hw (N6_3Field.hrest_of hk.1 hw) t ht)).mono fun _ h G hG h0 =>
      null_of_open' h41 hk.1 (total_gt hw .right) (total_gt hw .left) h.1
        (openLaunch_of_seg (segLaunch_of_semi h.2)) G hG h0

/-! ### The Möbius chart of a translation -/

/-- The inverse of the conjugated translation. -/
def mob (y : ℝ) (z : ℂ) : ℂ := z / (1 + y * z)

section Mob

variable {y : ℝ}

/-- The radius on which `mob y` is symmetric. -/
def rmob (y : ℝ) : ℝ := (|y| + 1)⁻¹

theorem rmob_pos (y : ℝ) : 0 < rmob y := inv_pos.2 (by positivity)

theorem mob_den {z : ℂ} (hz : z ∈ ball (0 : ℂ) (rmob y)) : (1 + y * z : ℂ) ≠ 0 := by
  intro h
  have h1 : ‖(y : ℂ) * z‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := mem_ball_zero_iff.1 hz
  unfold rmob at h2
  have h3 : (0 : ℝ) < |y| + 1 := by positivity
  rw [lt_inv_comm₀ (norm_pos_iff.2 fun h0 => by simp [h0] at h) h3, inv_eq_one_div,
    lt_div_iff₀ (norm_pos_iff.2 fun h0 => by simp [h0] at h)] at h2
  nlinarith [norm_nonneg z]

theorem mob_im (z : ℂ) : (mob y z).im = z.im / Complex.normSq (1 + y * z) := by
  unfold mob
  rw [Complex.div_im]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

theorem sym_mob (y : ℝ) : Sym (rmob y) (mob y) where
  pos := rmob_pos y
  diff := fun z hz => by
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold mob
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (mob_den hz)
  inj := by
    intro z hz z' hz' he
    unfold mob at he
    rw [div_eq_div_iff (mob_den hz) (mob_den hz')] at he
    linear_combination he
  real := fun x _ => by rw [mob_im, Complex.ofReal_im, zero_div]
  up := fun z hz hi => by
    rw [mob_im]
    exact div_pos hi (Complex.normSq_pos.2 (mob_den hz))
  zero := by simp [mob]

theorem conj_mob {z : ℂ} (hz : z ∈ ball (0 : ℂ) (rmob y)) :
    conjX (translate y) (pt (mob y z)) = pt z := by
  have hex : ∀ w : ℂ, w ≠ 0 → exchange (pt w) = pt (-1 * w⁻¹) := fun w hw => by
    show dilation (-1) (invert (pt w)) = _
    have : invert (pt w) = pt w⁻¹ := ite_eq_right hw
    rw [this]
    show pt (((-1 : ℝ) : ℂ) * w⁻¹) = _
    push_cast
    rfl
  by_cases h0 : z = 0
  · subst h0
    have h1 : mob y 0 = 0 := (sym_mob y).zero
    rw [h1]
    show exchange (translate y (exchange (pt 0))) = pt 0
    have h2 : exchange (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = _
      have : invert (pt 0) = pole := ite_eq_left rfl
      rw [this]
      rfl
    rw [h2]
    show dilation (-1) (invert pole) = pt 0
    show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  · have hd := mob_den hz
    have hm : mob y z ≠ 0 := div_ne_zero h0 hd
    show exchange (translate y (exchange (pt (mob y z)))) = pt z
    rw [hex _ hm]
    show exchange (pt (-1 * (mob y z)⁻¹ + (y : ℂ))) = pt z
    have e : -1 * (mob y z)⁻¹ + (y : ℂ) = -z⁻¹ := by
      unfold mob
      rw [inv_div]
      field_simp
      ring
    rw [e, hex _ (neg_ne_zero.2 (inv_ne_zero h0))]
    congr 1
    rw [inv_neg, inv_inv]
    ring

end Mob

/-- Images of curves by a map that fixes `0` are cut far from `0` without changing small stubs. -/
theorem stub_through_map {E : Set Sph} (hEc : IsCompact E) (hE0 : pt 0 ∉ E) {ψ : SphereMap}
    (hψ : Continuous ψ) (hψ0 : ψ (pt 0) = pt 0) (hψE : pt 0 ∉ ψ '' E) :
    ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ c : Curve, c.start = pt 0 →
      ((c.through E).map ψ).stub (rad M) = (c.map ψ).stub (rad M) := by
  obtain ⟨M₁, hM₁⟩ := N6_3Rest.exists_rad_compact (hEc.image hψ) hψE
  refine ⟨M₁, fun M hM c h0 => ?_⟩
  set p := c.rep with hpdef
  have hc' : Curve.ofRaw p = c := N17_2Chart.ofRaw_rep c
  have hp0 : p 0 = pt 0 := by rw [← start_eq_rep]; exact h0
  have hmap : ∀ q : RawCurve, (Curve.ofRaw q).map ψ =
      Curve.ofRaw (N17_2Chart.comp ψ q (K := univ) hψ.continuousOn fun _ => mem_univ _) :=
    fun q => N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hψ.continuousOn
  by_cases hex : ∃ s, p s ∈ E
  · obtain ⟨σ, hσ, hmin⟩ := exists_first_raw p hEc.isClosed hex
    have hne : p σ ≠ p 0 := fun h => hE0 (by rw [← hp0, ← h]; exact hσ)
    have hσpos : 0 < (σ : ℝ) := by
      rcases eq_or_lt_of_le σ.2.1 with h | h
      · exact absurd (by rw [show σ = 0 from Subtype.ext h.symm]) hne
      · exact h
    have ht : c.through E = Curve.ofRaw (cutR p σ) := by
      rw [← hc']
      exact through_ofRaw (clock_pos_of_ne hne) hσ hmin
    rw [ht, hmap, ← hc', hmap]
    set q := N17_2Chart.comp ψ p (K := univ) hψ.continuousOn fun _ => mem_univ _ with hq
    have hcomm : N17_2Chart.comp ψ (cutR p σ) (K := univ) hψ.continuousOn
        (fun _ => mem_univ _) = cutR q σ := ContinuousMap.ext fun _ => rfl
    rw [hcomm]
    refine stub_cutR hσpos (rad_pos M) ?_
    have hq0 : q 0 = pt 0 := by
      show ψ (p 0) = pt 0
      rw [hp0, hψ0]
    have hout := hM₁ M hM ⟨p σ, hσ, rfl⟩
    rw [outside_eq] at hout
    rw [hq0]
    exact hout
  · have hall : ∀ s : unitInterval, c.rep s ∉ E := fun s hs => hex ⟨s, hs⟩
    have ht : c.through E = c := by
      show c.part 0 (c.firstTime E) = c
      rw [N2_9.firstTime_eq_one hall, N1_1.part_zero_one]
    rw [ht]

/-- **The opening comparison for a real translation.** -/
theorem openLaunch_translate {k u v : ℝ} (hk : 0 < k) (hu : -2 < u) (hv : -2 < v) (y : ℝ) :
    OpenLaunch k u v (translate y) := by
  refine openLaunch_of_seg ?_
  set R := rmob y with hR
  have hRp : 0 < R := rmob_pos y
  have hQ := sym_mob y
  obtain ⟨a, ha, ha0⟩ := hQ.exists_lift
  set w := Word.adjacent u v with hw
  have hwr : w.ready := N37_3.adjacent_ready hu hv
  have h1 : 0 < R / 4 := by positivity
  have h2 : R / 4 < R / 3 := by linarith
  have h3 : R / 3 < R / 2 := by linarith
  have h4 : R / 2 < R := by linarith
  have h5 : 0 < R / 2 := by positivity
  set N := nst (R / 4) (R / 3) (R / 2) with hNdef
  set B := lau w (mob y) a with hBdef
  have hN : N.valid := nst_valid h1 h2 h3
  have hB : B.valid N := lau_valid hQ h5 h4 hwr ha
  have hψc : Continuous (conjX (translate y)) := continuous_conjX (N5_2.continuous_translate _)
  have hψ0 : conjX (translate y) (pt 0) = pt 0 := by
    have := conj_mob (y := y) (mem_ball_self (x := (0 : ℂ)) (rmob_pos y))
    rwa [hQ.zero] at this
  set E := B.embed '' N.inner.edge.trace with hE
  have hEc : IsCompact E := (N4_1.isClosed_E hN hB).isCompact
  have hEz : ∀ p ∈ E, ∃ z ∈ ball (0 : ℂ) R, z ≠ 0 ∧ p = pt (mob y z) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, rfl⟩ := mem_arc_trace hx
    have hn := norm_arcF h1.le s
    refine ⟨arcF (R / 4) s, by rw [mem_ball_zero_iff, hn]; linarith, fun h => ?_, rfl⟩
    rw [h, norm_zero] at hn
    linarith
  have hE0 : pt 0 ∉ E := fun h => by
    obtain ⟨z, hz, hz0, he⟩ := hEz _ h
    have e1 : (0 : ℂ) = mob y z := OnePoint.coe_injective he
    exact hz0 (hQ.inj hz (mem_ball_self hRp) (e1.symm.trans hQ.zero.symm))
  have hψE : pt 0 ∉ conjX (translate y) '' E := by
    rintro ⟨p, hp, he⟩
    obtain ⟨z, hz, hz0, rfl⟩ := hEz p hp
    rw [conj_mob hz] at he
    exact hz0 (OnePoint.coe_injective he)
  obtain ⟨M₁, hM₁⟩ := stub_through_map hEc hE0 hψc hψ0 hψE
  refine ⟨N, hN, B, rfl, hB, ?_, ?_, M₁, fun M hM c hc0 hc => ?_⟩
  · refine matches_adjacent rfl (fun x hx => ?_) fun x hx => ?_
    · have hxR : |x| < R := (abs_lt.2 hx).trans h4
      have h0R : |(0 : ℝ)| < R := by rwa [abs_zero]
      have hz : (mob y ((0 : ℝ) : ℂ)).re = 0 := by simp [mob]
      have hwall : B.wall x = (mob y (x : ℂ)).re := rfl
      have hm := hQ.strictMono
      constructor
      · rw [hwall]
        have h := hm.lt_iff_lt (show |x| < R from hxR) (show |(0 : ℝ)| < R from h0R)
        replace h : (mob y (x : ℂ)).re < (mob y ((0 : ℝ) : ℂ)).re ↔ x < 0 := h
        rw [hz] at h
        exact h.symm
      · rw [hwall]
        constructor
        · rintro rfl; exact hz
        · intro h
          exact hm.injOn (show |x| < R from hxR) (show |(0 : ℝ)| < R from h0R) (h.trans hz.symm)
    · exact lift_tendsto ha ha0 ((abs_lt.2 hx).trans h4)
  · refine AEMeasurable.prodMk ?_
      ((N4_1.measurable_localField hN hB k).comp measurable_snd).aemeasurable
    exact (N4_1.aemeasurable_segment_curve hk hN hB).comp_measurable measurable_fst
  · rw [← hM₁ M hM c hc0]
    congr 1
    obtain ⟨c1, c2, c3⟩ := launch_facts (c := c) hQ h1 h2 h3 h4 hwr ha hc0 hc
    refine N17_2Chart.map_congr subset_rfl ?_
    intro p hp
    obtain ⟨t, ht, rfl⟩ := (trace_through c E).subset hp
    obtain ⟨z, hz, hzt⟩ := c3 t ht
    rw [hzt]
    exact (c2 z hz).trans (conj_mob (cdisk_sub_ball (by linarith) hz)).symm

theorem chordChart_translate (y : ℝ) : ChordChart (translate y) half (realPt y) pole := by
  have hr := N1_2.isRegion_half
  refine ⟨⟨⟨hr, hr, ⟨?_, ?_, ?_⟩, (N5_2.continuous_translate _).continuousOn, fun z _ _ => ?_⟩,
    (N5_2.continuous_translate _).continuousOn⟩, ?_, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨z + (y : ℂ), ?_, rfl⟩
    have h : (0 : ℝ) < z.im := hz
    show (0 : ℝ) < (z + (y : ℂ)).im
    simpa using h
  · rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ he
    have h : z + (y : ℂ) = z' + y := OnePoint.coe_injective he
    exact congrArg pt (add_right_cancel h)
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨pt (z - (y : ℂ)), ⟨z - (y : ℂ), ?_, rfl⟩, ?_⟩
    · have h : (0 : ℝ) < z.im := hz
      show (0 : ℝ) < (z - (y : ℂ)).im
      simpa using h
    · show pt (z - (y : ℂ) + (y : ℂ)) = pt z
      rw [sub_add_cancel]
  · show DifferentiableAt ℂ (fun z : ℂ => z + (y : ℂ)) z
    fun_prop
  · show pt (0 + (y : ℂ)) = realPt y
    rw [zero_add]
    rfl

/-- **The reversed adjacent chord from another root charges no null terminal germ set.** -/
theorem rev_translate_null {k l r : ℝ} (h41 : Cmp k) (hk : flowing k) (hl : -2 < l) (hr : -2 < r)
    (y : ℝ) {G : Set Curve} (hG : Germ stubSeq G) (h0 : termRef k r l G = 0) :
    adjLaw k l r {c : Curve | (c.map (translate y)).rev ∈ G} = 0 := by
  have h := rev_null_of_open' h41 hk hr hl (n3_2 k l r hk hl hr) (chordChart_translate y)
    (N5_2.continuous_translate _) (openLaunch_translate hk.1 hr hl y) G hG h0
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hrm : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hcm := N61_1.measurable_cmap (N5_2.continuous_translate (y : ℂ))
  change ((adjLaw k l r).map fun c : Curve => c.map (translate y)).map Curve.rev G = 0 at h
  rw [Measure.map_apply hrm hGm, Measure.map_apply hcm (hrm hGm)] at h
  exact h

end IGBlueprint.Lib.N6_3Fin
