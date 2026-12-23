import IGBlueprint.Lib.N77_3FinFirstSid

/-!
# Node 77.3: domination of the chord by the image of the chord of a subdomain

`stage_back`, the converse of `stage_low`: let `F` be an inclusion of the half-plane whose missing interval is `[a, b]`
on the right, and let the heights of `v` be those of `w` read through `F`. On the paths with trace in the image of the
half-plane and the line without `[a, ∞)`, the chord of `v` is absolutely continuous with respect to the image of the
chord of `w`. The coupling `couple_back` is the one of `N13_2Fin.couple_gen`, started from the second word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N5_3Fin (Good)

variable {F : SphereMap} {a b k a₀ b₀ s : ℝ}

/-- **The coupling, starting from the second word.** -/
theorem couple_back (hL : LaunchClause k) (hC : CorrClause k) (hk : 0 < k) (I : Incl F a b)
    {w v : Word} (hw : w.ready) (hv : v.ready) (hwv : Same k F a b w v)
    (ha₀ : 0 < a₀) (ha : a₀ < a) (hb : b < b₀) (hs : 0 < s) (hs1 : s < 1) :
    ∃ J : Measure ((Curve × HField) × (Curve × HField)), IsProbabilityMeasure J ∧
      J.map Prod.fst = paired k v ∧ J.map Prod.snd ≪ paired k w ∧
      ∀ᵐ p ∂J, ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a₀ →
        seg (nest i) (F ∘ lens a₀ b₀ s) p.1.1 = seg (nest i) (lens a₀ b₀ s) p.2.1 := by
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  obtain ⟨j', hj'⟩ := I.gap
  have hj0 : 0 < j := I.apos.trans hj.1
  have hj₀ : j ∈ Ioo a₀ b₀ := ⟨ha.trans hj.1, hj.2.trans hb⟩
  have h₀ : a₀ < b₀ := hj₀.1.trans hj₀.2
  set L := lens a₀ b₀ s with hLdef
  have IL : Incl L a₀ (lensQ a₀ b₀ s) := lens_incl ha₀ h₀ hs hs1
  have hgap : realPt j ∉ L '' closure half := lens_gap h₀ hs hs1 ha₀ hj₀
  have IF : Incl (F ∘ L) a₀ (lensQ a₀ b₀ s) := I.comp IL fun x hx => by
    obtain ⟨y, hy, he⟩ := lens_real ha₀ h₀ hs hx
    exact ⟨y, fun h => hy ⟨ha.le.trans h.1, h.2.trans hb.le⟩, he⟩
  set W := lensWin a₀ b₀ s j with hWdef
  have hW : Obs W j a b := obs_lens ha₀ ha hb hs hs1 hj
  have hWp : points W = kap L j '' H := points_win (kap_open IL hj0)
  have hgm : MapsTo (kap L j) H (points W) := fun z hz => by rw [hWp]; exact ⟨z, hz, rfl⟩
  obtain ⟨AK, hAK, hAK0⟩ := kap_lift IL hgap
  have eA := emb_id hj0 hj
  obtain ⟨AB, eB, -⟩ := emb_incl I hj hj'
  -- the field comparison on the window
  obtain ⟨u, hu, S, hS, huh⟩ := exists_common_word (a := a) (b := b) hk hj0 w
  have c1 := corr_gen hC hj0 hj hW (w := w) (w₀ := w) hu hS huh eA fun x _ hx => ⟨hx, rfl⟩
  have c2 := corr_gen hC hj0 hj hW (w := v) (w₀ := w) hu hS huh eB fun x hxi hx =>
    ⟨fun h => hx ((hwv x hxi).1.2 h), (hwv x hxi).2 hx⟩
  have hobs := c2.1.trans c1.2
  -- the coupling
  have hPA : IsProbabilityMeasure (paired k w) := N4_1.isProbabilityMeasure_paired hk hw.1
  have hPB : IsProbabilityMeasure (paired k v) := N4_1.isProbabilityMeasure_paired hk hv.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hmeas : ∀ {f : ℂ → ℂ} {A : ℂ → ℝ} {g : ℝ → ℝ}, Emb f A g j a b →
      Measurable (coordField W f A (chi k) : HField → Fld W) := fun {f A g} e =>
    N4_1.measurable_pullAdd (e.diff.mono hW.sub) (e.inj.mono hW.sub)
      (fun z hz => e.maps (hW.sub hz)) (fun z hz => (e.lift.2 z (hW.sub hz)).1)
      (continuousOn_const.mul (e.lift.1.mono hW.sub))
  obtain ⟨J, hJP, hJ1, hJ2, hJe⟩ := N14_1.exists_common_observation (paired k v) (paired k w)
    (fun p => coordField W (fun u => localCoord F (mc (-j) (j ^ 2) j u)) AB (chi k) p.2)
    ((hmeas eB).comp measurable_snd)
    (fun p => coordField W (mc (-j) (j ^ 2) j) (argDn j) (chi k) p.2)
    ((hmeas eA).comp measurable_snd) (by
      have e1 := Measure.map_map (hmeas eA) (measurable_snd (α := Curve) (β := HField))
        (μ := paired k w)
      have e2 := Measure.map_map (hmeas eB) (measurable_snd (α := Curve) (β := HField))
        (μ := paired k v)
      rw [N4_1.paired_snd' hk hw.1] at e1
      rw [N4_1.paired_snd' hk hv.1] at e2
      rw [show (fun p : Curve × HField => coordField W (mc (-j) (j ^ 2) j) (argDn j) (chi k) p.2) =
        coordField W (mc (-j) (j ^ 2) j) (argDn j) (chi k) ∘ Prod.snd from rfl, ← e1,
        show (fun p : Curve × HField => coordField W (fun u => localCoord F (mc (-j) (j ^ 2) j u))
          AB (chi k) p.2) = coordField W (fun u => localCoord F (mc (-j) (j ^ 2) j u)) AB (chi k) ∘
            Prod.snd from rfl, ← e2]
      exact hobs)
  refine ⟨J, hJP, hJ1, hJ2, ?_⟩
  rw [ae_all_iff]
  intro i
  by_cases hflat : (nest i).outer.flat ⊆ Iio a₀
  swap
  · exact ae_of_all _ fun _ h => absurd h hflat
  have hN := nest_valid i
  -- the two launches
  have eqA : EqOn (localCoord L) (mc (-j) (j ^ 2) j ∘ kap L j) H := fun z hz =>
    (dn_kap IL hj0 hz).symm
  have eqB : EqOn (localCoord (F ∘ L))
      ((fun u => localCoord F (mc (-j) (j ^ 2) j u)) ∘ kap L j) H := fun z hz => by
    show value (F (L (pt z))) = value (F (pt (mc (-j) (j ^ 2) j (kap L j z))))
    rw [dn_kap IL hj0 hz, coord_pt IL hz]
  have hkm := kap_maps IL hj0
  have liftA : Lift H (localCoord L) fun z => argDn j (kap L j z) + AK z :=
    lift_congr (lift_comp QuantumZipper.isOpen_H eA.diff (kap_diff IL) hkm eA.lift hAK) eqA
  have liftB : Lift H (localCoord (F ∘ L)) fun z => AB (kap L j z) + AK z :=
    lift_congr (lift_comp QuantumZipper.isOpen_H eB.diff (kap_diff IL) hkm eB.lift hAK) eqB
  let LA : Launch := ⟨w, L, fun z => argDn j (kap L j z) + AK z⟩
  let LB : Launch := ⟨v, F ∘ L, fun z => AB (kap L j z) + AK z⟩
  have hLA : LA.valid (nest i) := launch_valid IL hN hflat hw liftA
  have hLB : LB.valid (nest i) := launch_valid IF hN hflat hv liftB
  have hmatch : LA.matchesOn (nest i) k LB := by
    intro x hx
    have hxa : x < a₀ := hflat (Ioo_subset_Icc_self hx)
    have hxi : x ∉ Icc a₀ (lensQ a₀ b₀ s) := fun h => absurd h.1 (not_le.2 hxa)
    have hy : rl L x < a := by
      by_contra h
      have hno : ∀ y ∈ Ioo a₀ b₀, rl L x < y := fun y hy =>
        rl_lt IL (lens_gap h₀ hs hs1 ha₀ hy) hxa
      have := hno a ⟨ha, I.ab.trans hb⟩
      exact h this
    have hyi : rl L x ∉ Icc a b := fun h => absurd h.1 (not_le.2 hy)
    have hwA' : LA.wall x = rl L x := rfl
    have hwB' : LB.wall x = rl F (rl L x) := by
      show (value (F (L (realPt x)))).re = _
      rw [rl_spec IL hxi]
      rfl
    rw [hwA', hwB']
    refine ⟨(hwv _ hyi).1, ⟨0, ?_, ?_⟩, fun h => ((hwv _ hyi).2 h).symm⟩
    · refine Tendsto.mono_left ?_ (outer_nhds hN x)
      have h1 := (eA.near _ (by
        have := (up_real_lt hj0 hj.1 hy).2
        exact ⟨(lo_lt hj0 hj.2).trans this.1, this.2⟩) (up_real_lt hj0 hj.1 hy).2.1).comp
          (show Tendsto (kap L j) (𝓝[H] (x : ℂ)) (𝓝[H] ((hi j (rl L x) : ℝ) : ℂ)) from ?_)
      · simpa using h1.add (hAK0 x hxa)
      · refine tendsto_nhdsWithin_iff.2 ⟨coord_value (Φ := fun x => up j (L x)) (f := kap L j)
          ((continuous_mb (pow_ne_zero 2 hj0.ne')).comp_continuousOn IL.cont)
          (fun z hz => (kap_pt IL hz).symm) ?_, ?_⟩
        · show up j (L (realPt x)) = _
          rw [rl_spec IL hxi]
          exact (up_real_lt hj0 hj.1 hy).1
        · filter_upwards [self_mem_nhdsWithin] with z hz using hkm hz
    · refine Tendsto.mono_left ?_ (outer_nhds hN x)
      have h1 := (eB.near _ (by
        have := (up_real_lt hj0 hj.1 hy).2
        exact ⟨(lo_lt hj0 hj.2).trans this.1, this.2⟩) (up_real_lt hj0 hj.1 hy).2.1).comp
          (show Tendsto (kap L j) (𝓝[H] (x : ℂ)) (𝓝[H] ((hi j (rl L x) : ℝ) : ℂ)) from ?_)
      · simpa using h1.add (hAK0 x hxa)
      · refine tendsto_nhdsWithin_iff.2 ⟨coord_value (Φ := fun x => up j (L x)) (f := kap L j)
          ((continuous_mb (pow_ne_zero 2 hj0.ne')).comp_continuousOn IL.cont)
          (fun z hz => (kap_pt IL hz).symm) ?_, ?_⟩
        · show up j (L (realPt x)) = _
          rw [rl_spec IL hxi]
          exact (up_real_lt hj0 hj.1 hy).1
        · filter_upwards [self_mem_nhdsWithin] with z hz using hkm hz
  obtain ⟨-, G, hGm, hG1, hG2⟩ := hL (nest i) LA LB hN hLA hLB hmatch
  have t1 : ∀ᵐ p ∂J, G (LB.localField (nest i) k p.1.2) = LB.segment (nest i) p.1.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hJ1]; exact hG2.1)
  have t2 : ∀ᵐ p ∂J, G (LA.localField (nest i) k p.2.2) = LA.segment (nest i) p.2.1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hG1.1)
  filter_upwards [t1, t2, hJe] with p h1 h2 h3 _
  show LB.segment (nest i) p.1.1 = LA.segment (nest i) p.2.1
  rw [← h1, ← h2]
  congr 1
  have m1 := coord_through (V := (nest i).middle.inside) (G := L) hW.sub eA.diff eA.inj eA.maps
    eA.lift.1 (kap_diff IL) (kap_inj IL hj0) hgm hAK.1 (middle_half hN) eqA (chi k) p.2.2
  have m2 := coord_through (V := (nest i).middle.inside) (G := F ∘ L) hW.sub eB.diff eB.inj eB.maps
    eB.lift.1 (kap_diff IL) (kap_inj IL hj0) hgm hAK.1 (middle_half hN) eqB (chi k) p.1.2
  exact m2.trans ((congrArg _ h3).trans m1.symm)

variable {L : SphereMap} {q j : ℝ} {c₀ c : Curve}

/-- The second path stays in the image, off the ray from `a` on: then it is the image of the first one. -/
theorem det_back (IL : Incl L a₀ q) (IG : Incl (F ∘ L) a₀ q) (I : Incl F a b)
    (hj : realPt j ∉ L '' closure half) (hja : a ≤ j) (h₀ : Good c₀) (h : Good c)
    (hoff : c.trace ⊆ F '' (closure half \ realPt '' Ici a))
    (hE : ∀ y ∈ c.trace, y ∈ (F ∘ L) '' (closure half \ realPt '' Icc a₀ q))
    (hseg : ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a₀ →
      seg (nest i) (F ∘ L) c = seg (nest i) L c₀) :
    c = c₀.map F := by
  obtain ⟨j', hj'⟩ := IG.gap
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hr1 : c.run 1 = pole := h.2.2.1
  have hrt : ∀ u ∈ Icc (0 : ℝ) 1, c.run u ∈ c.trace := fun u hu => ⟨u, hu, rfl⟩
  have hLc : ∀ z ∈ closure half, L z ∈ closure half := fun z hz => IL.maps.closure_of_continuousOn IL.cont hz
  have hfar : ∀ u ∈ Ico (0 : ℝ) 1, c.run u ∉ far j' := by
    rintro u hu (h' | ⟨y, hy, h'⟩)
    · exact absurd (h.1 ⟨hu.1, hu.2.le⟩ h1I (h'.trans hr1.symm)) hu.2.ne
    · have hm := hrt u ⟨hu.1, hu.2.le⟩
      rw [← h'] at hm
      obtain ⟨x, hx, he⟩ := hoff hm
      obtain ⟨z, hz, he'⟩ := hE _ hm
      have hzx : L z = x := I.inj (hLc z hz.1) hx.1 (he'.trans he.symm)
      rcases N5_3Fin.half_cases hz.1 with h1 | h1 | ⟨t, rfl⟩
      · exact real_notMem y (he' ▸ I.maps (IL.maps h1))
      · rw [h1, IG.top] at he'
        exact pt_ne_pole _ he'.symm
      · have ht : t ∉ Icc a₀ q := fun h2 => hz.2 ⟨t, h2, rfl⟩
        rcases lt_or_ge t a₀ with h2 | h2
        · have h3 := rl_lt IG hj' h2
          rw [rl_spec IG ht] at he'
          rw [realPt_inj he'] at h3
          exact absurd (show j' ≤ y from hy) (not_le.2 h3)
        · have h3 : q < t := lt_of_not_ge fun h4 => ht ⟨h2, h4⟩
          have h4 := rl_gt IL hj h3
          refine hx.2 ⟨rl L t, hja.trans h4.le, ?_⟩
          rw [← hzx, rl_spec IL ht]
  have hpt : ∀ u ∈ Ico (0 : ℝ) 1, c.run u ∈ (c₀.map F).trace := by
    intro u hu
    obtain ⟨x, hx, he⟩ := hE _ (hrt u ⟨hu.1, hu.2.le⟩)
    have h2 := follow_point (G := L) IG IL hj' h.2.1 h.2.2.2 h₀.2.1 h₀.2.2.2 hseg
      (t := u) ⟨hu.1, hu.2.le⟩ (fun v hv => hE _ (hrt v ⟨hv.1, hv.2.trans hu.2.le⟩))
      (fun v hv => hfar v ⟨hv.1, hv.2.trans_lt hu.2⟩) hx.1 ⟨u, ⟨hu.1, le_rfl⟩, he.symm⟩
    rw [trace_map_on cpt_half h₀.2.2.2 I.cont]
    exact ⟨L x, h2, he⟩
  refine eq_of_sub (simple_map_on h₀.1 h₀.2.2.2 I.cont I.inj) h.1 ?_ ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    rcases hu.2.lt_or_eq with h' | rfl
    · exact hpt u ⟨hu.1, h'⟩
    · rw [hr1, trace_map_on cpt_half h₀.2.2.2 I.cont]
      exact ⟨pole, ⟨1, h1I, h₀.2.2.1⟩, I.top⟩
  · rw [start_map_on h₀.2.2.2 I.cont, show c₀.start = pt 0 from h₀.2.1, I.zero, show c.start = pt 0 from h.2.1]
  · rw [finish_map_on h₀.2.2.2 I.cont, show c₀.finish = pole from h₀.2.2.1, I.top,
      show c.finish = pole from h.2.2.1]

/-- **The converse domination, for a gap on the right**, for any property `P` of paths. -/
theorem stage_back (hk : ordinary k) (I : Incl F a b) {w v : Word} (hw : w.legal) (hv : v.legal)
    (hwv : Same k F a b w v) {P : Curve → Prop} (hn : ∀ᵐ c ∂chordal k w, P (c.map F)) :
    ∀ᵐ c ∂chordal k v, c.trace ⊆ F '' (closure half \ realPt '' Ici a) → P c := by
  have hwr := N5_2.ready_of_legal hw
  have hvr := N5_2.ready_of_legal hv
  have hcw := N5_3Fin.legal_good hk hw
  have hcv := N5_3Fin.legal_good hk hv
  have hL : LaunchClause k := (N4_1Final.n4_1 k hk.1).1
  have hC : CorrClause k := (N4_1Final.n4_1 k hk.1).2
  have ha0 := I.apos
  have hab := I.ab
  have hb₁ : b < b + 1 := by linarith
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  have hj0 : 0 < j := I.apos.trans hj.1
  have hall : ∀ᵐ c ∂chordal k v, ∀ p r : ℚ, (0 : ℝ) < p → (p : ℝ) < a → (0 : ℝ) < r → (r : ℝ) < 1 →
      c.trace ⊆ F '' (closure half \ realPt '' Ici a) → (∀ y ∈ c.trace, y ∈ (F ∘ lens p (b + 1) r) ''
        (closure half \ realPt '' Icc (p : ℝ) (lensQ p (b + 1) r))) → P c := by
    rw [ae_all_iff]
    intro p
    rw [ae_all_iff]
    intro r
    by_cases ha₀ : (0 : ℝ) < p
    swap
    · exact Eventually.of_forall fun c h => absurd h ha₀
    by_cases ha₁ : (p : ℝ) < a
    swap
    · exact Eventually.of_forall fun c _ h => absurd h ha₁
    by_cases h0 : (0 : ℝ) < r
    swap
    · exact Eventually.of_forall fun c _ _ h => absurd h h0
    by_cases h1 : (r : ℝ) < 1
    swap
    · exact Eventually.of_forall fun c _ _ _ h => absurd h h1
    have h₀ : (p : ℝ) < b + 1 := by linarith
    have hj₀ : j ∈ Ioo (p : ℝ) (b + 1) := ⟨ha₁.trans hj.1, hj.2.trans hb₁⟩
    obtain ⟨J, hJP, hJ1, hJ2, hJe⟩ := couple_back hL hC hk.1 I hwr hvr hwv ha₀ ha₁ hb₁ h0 h1
    have IL : Incl (lens p (b + 1) r) p (lensQ p (b + 1) r) := lens_incl ha₀ h₀ h0 h1
    have IG : Incl (F ∘ lens p (b + 1) r) p (lensQ p (b + 1) r) :=
      I.comp IL fun x hx => by
        obtain ⟨y, hy, he⟩ := lens_real ha₀ h₀ h0 hx
        exact ⟨y, fun h => hy ⟨ha₁.le.trans h.1, h.2.trans hb₁.le⟩, he⟩
    have hgap := lens_gap h₀ h0 h1 ha₀ hj₀
    have e1 : J.map (fun x => x.1.1) = chordal k v := by
      rw [← N15_6.paired_fst hk.1 hvr.1, ← hJ1, Measure.map_map measurable_fst measurable_fst]
      rfl
    have t1 : ∀ᵐ x ∂J, Good x.1.1 := by
      have h2 := hcv
      rw [← e1] at h2
      exact ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable h2
    have t2 : ∀ {p : Curve → Prop}, (∀ᵐ c ∂chordal k w, p c) → ∀ᵐ x ∂J, p x.2.1 := by
      intro p h
      rw [← N15_6.paired_fst hk.1 hwr.1] at h
      exact ae_of_ae_map measurable_snd.aemeasurable
        (hJ2.ae_le (ae_of_ae_map measurable_fst.aemeasurable h))
    have key : ∀ᵐ x ∂J, x.1.1.trace ⊆ F '' (closure half \ realPt '' Ici a) →
        (∀ y ∈ x.1.1.trace, y ∈ (F ∘ lens p (b + 1) r) ''
          (closure half \ realPt '' Icc (p : ℝ) (lensQ p (b + 1) r))) → P x.1.1 := by
      filter_upwards [hJe, t1, t2 hcw, t2 hn] with x hx h1 h2 h3 h4 h5
      rw [det_back IL IG I hgap hj.1.le h2 h1 h4 h5 hx]
      exact h3
    have := AeFactor.ae_map_of_ae (measurable_fst.comp measurable_fst)
      (p := fun c : Curve => c.trace ⊆ F '' (closure half \ realPt '' Ici a) →
        (∀ y ∈ c.trace, y ∈ (F ∘ lens p (b + 1) r) ''
          (closure half \ realPt '' Icc (p : ℝ) (lensQ p (b + 1) r))) → P c) key
    rw [show J.map (Prod.fst ∘ Prod.fst) = chordal k v from e1] at this
    exact this.mono fun c hc _ _ _ _ => hc
  filter_upwards [hall] with c h1 h3
  have hct := N4_1.isCompact_trace c
  -- the preimage of the path is compact and misses a slightly larger interval
  set K : Set Sph := closure half ∩ F ⁻¹' c.trace with hKdef
  have hK : IsCompact K := (I.cont.preimage_isClosed_of_isClosed isClosed_closure hct.isClosed).isCompact
  have hKo : ∀ x, a ≤ x → realPt x ∉ K := by
    rintro x hx ⟨h4, h5⟩
    obtain ⟨y, hy, he⟩ := h3 h5
    exact hy.2 ⟨x, hx, I.inj h4 hy.1 he.symm⟩
  obtain ⟨p, hp0, hpa, hp⟩ : ∃ p : ℚ, (0 : ℝ) < p ∧ (p : ℝ) < a ∧
      Disjoint K (realPt '' Icc (p : ℝ) (b + 1)) := by
    have hop : IsOpen {x : ℝ | realPt x ∉ K} :=
      hK.isClosed.isOpen_compl.preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hop a (hKo a le_rfl)
    obtain ⟨p, h4, h5⟩ := exists_rat_btwn (max_lt ha0 (show a - δ < a by linarith))
    refine ⟨p, (le_max_left _ _).trans_lt h4, h5, disjoint_left.2 ?_⟩
    rintro _ hy ⟨x, hx, rfl⟩
    rcases le_or_gt a x with h6 | h6
    · exact hKo x h6 hy
    · refine hball (?_ : dist x a < δ) hy
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith [(le_max_right _ _).trans_lt h4, hx.1]
  have h₀ : (p : ℝ) < b + 1 := by linarith
  obtain ⟨s₀, hs₀, hcov⟩ := lens_cover hp0 h₀ hK (fun _ h => h.1) hp
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hs₀ zero_lt_one)
  have hr0 : (0 : ℝ) < r := (le_max_right _ _).trans_lt hr1
  refine h1 p r hp0 hpa hr0 hr2 h3 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := h3 hy
  obtain ⟨z, hz, hn, he⟩ := hcov r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩ hr0 x ⟨hx.1, hy⟩
  exact ⟨z, ⟨hz, hn⟩, congrArg F he⟩

end IGBlueprint.Lib.N77_3Fin.Sup
