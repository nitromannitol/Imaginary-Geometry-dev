import IGBlueprint.Lib.N11_4ClearBorel

/-! One-file piece, node 11.4.  Prove `clearPicBorel`; change no word of the statement.

The points: `withRails` and `rect` are countable unions of compact sets; `(d x).region` is the open
set `(d x).f '' half`, and `N11_4.measurableSet_chart_hits` (N11_4FirstQuads) gives the Borel set of
pairs `(x, s)` with `s` in the image of an open subset of `half`.  Injectivity: two points of a
compact set at distance at least `1/n` with images closer than every `1/m`; a countable dense set
suffices.  The marks of `(d x).w` are a finite list which depends measurably on `x`. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4

theorem clearPicBorel : ClearPicBorel := by
  intro X _ d W R hR hd hf hW hg hc
  -- The sphere carries its chordal metric; it is second countable with the Borel structure.
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := ⟨rfl⟩
  /- Countable reductions.  A condition `0 < φ x y` for all `y` in a countable union of compact
  sets, with `φ x` continuous, holds iff on each piece it holds with a margin `1/(m+1)` at the
  points of a countable dense subset. -/
  have openCond : ∀ {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
      [TopologicalSpace.PseudoMetrizableSpace Y] (K : ℕ → Set Y) (φ : X → Y → ℝ),
      (∀ n, IsCompact (K n)) → (∀ y, Measurable fun x => φ x y) →
      (∀ x ∈ R, ∀ n, ContinuousOn (φ x) (K n)) →
      MeasurableSet {x | x ∈ R ∧ ∀ n, ∀ y ∈ K n, 0 < φ x y} := by
    intro Y _ _ _ K φ hK hφ hcφ
    choose D hDK hDc hKD using fun n =>
      (TopologicalSpace.IsSeparable.of_separableSpace (K n)).exists_countable_dense_subset
    have e : {x | x ∈ R ∧ ∀ n, ∀ y ∈ K n, 0 < φ x y} =
        R ∩ ⋂ n, ⋃ m : ℕ, ⋂ y ∈ D n, {x | 1 / ((m : ℝ) + 1) ≤ φ x y} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · rintro ⟨hx, h⟩
        refine ⟨hx, fun n => ?_⟩
        rcases (K n).eq_empty_or_nonempty with he | hne
        · refine ⟨0, fun y hy => ?_⟩
          have := hDK n hy
          rw [he] at this
          exact this.elim
        · obtain ⟨y0, hy0, hmin⟩ := (hK n).exists_isMinOn hne (hcφ x hx n)
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (h n y0 hy0)
          exact ⟨m, fun y hy => hm.le.trans (isMinOn_iff.1 hmin y (hDK n hy))⟩
      · rintro ⟨hx, h⟩
        refine ⟨hx, fun n y hy => ?_⟩
        obtain ⟨m, hm⟩ := h n
        have hle : 1 / ((m : ℝ) + 1) ≤ φ x y :=
          ContinuousWithinAt.closure_le (hKD n hy) continuousWithinAt_const
            ((hcφ x hx n y hy).mono (hDK n)) hm
        exact lt_of_lt_of_le (by positivity) hle
    rw [e]
    exact hR.inter (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
      MeasurableSet.biInter (hDc n) fun y _ => measurableSet_le measurable_const (hφ y))
  /- A closed condition `g x y ∈ C x` for all `y ∈ S`, with `g x` continuous on `S`, holds iff it
  holds on a countable dense subset of `S`. -/
  have closedCond : ∀ (S : Set ℂ) (g : X → ℂ → Sph) (C : X → Set Sph),
      (∀ x ∈ R, IsClosed (C x)) → (∀ y, MeasurableSet {x | x ∈ R ∧ g x y ∈ C x}) →
      (∀ x ∈ R, ContinuousOn (g x) S) → MeasurableSet {x | x ∈ R ∧ ∀ y ∈ S, g x y ∈ C x} := by
    intro S g C hC hm hcg
    obtain ⟨D, hDS, hDc, hSD⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
    have e : {x | x ∈ R ∧ ∀ y ∈ S, g x y ∈ C x} = R ∩ ⋂ y ∈ D, {x | x ∈ R ∧ g x y ∈ C x} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hx, fun y hy => ⟨hx, h y (hDS hy)⟩⟩
      · rintro ⟨hx, h⟩
        refine ⟨hx, fun y hy => ?_⟩
        have h1 := ((hcg x hx y hy).mono hDS).mem_closure_image (hSD hy)
        have h2 : g x '' D ⊆ C x := by
          rintro _ ⟨y', hy', rfl⟩
          exact (h y' hy').2
        exact closure_minimal h2 (hC x hx) h1
    rw [e]
    exact hR.inter (MeasurableSet.biInter hDc fun y _ => hm y)
  -- Logical bookkeeping for sets of the form `{x | x ∈ R ∧ P x}`.
  have hcongr : ∀ P Q : X → Prop, (∀ x ∈ R, P x ↔ Q x) →
      MeasurableSet {x | x ∈ R ∧ P x} → MeasurableSet {x | x ∈ R ∧ Q x} := by
    intro P Q h hP
    have e : {x | x ∈ R ∧ Q x} = {x | x ∈ R ∧ P x} := by
      ext x
      exact ⟨fun ⟨hx, hq⟩ => ⟨hx, (h x hx).2 hq⟩, fun ⟨hx, hp⟩ => ⟨hx, (h x hx).1 hp⟩⟩
    rw [e]
    exact hP
  have hand : ∀ P Q : X → Prop, MeasurableSet {x | x ∈ R ∧ P x} →
      MeasurableSet {x | x ∈ R ∧ Q x} → MeasurableSet {x | x ∈ R ∧ (P x ∧ Q x)} := by
    intro P Q hP hQ
    have e : {x | x ∈ R ∧ (P x ∧ Q x)} = {x | x ∈ R ∧ P x} ∩ {x | x ∈ R ∧ Q x} := by
      ext x
      exact ⟨fun ⟨hx, hp, hq⟩ => ⟨⟨hx, hp⟩, hx, hq⟩, fun ⟨⟨hx, hp⟩, _, hq⟩ => ⟨hx, hp, hq⟩⟩
    rw [e]
    exact hP.inter hQ
  have hor : ∀ P Q : X → Prop, MeasurableSet {x | x ∈ R ∧ P x} →
      MeasurableSet {x | x ∈ R ∧ Q x} → MeasurableSet {x | x ∈ R ∧ (P x ∨ Q x)} := by
    intro P Q hP hQ
    have e : {x | x ∈ R ∧ (P x ∨ Q x)} = {x | x ∈ R ∧ P x} ∪ {x | x ∈ R ∧ Q x} := by
      ext x
      constructor
      · rintro ⟨hx, hp | hq⟩
        · exact Or.inl ⟨hx, hp⟩
        · exact Or.inr ⟨hx, hq⟩
      · rintro (⟨hx, hp⟩ | ⟨hx, hq⟩)
        · exact ⟨hx, Or.inl hp⟩
        · exact ⟨hx, Or.inr hq⟩
    rw [e]
    exact hP.union hQ
  have hall : ∀ P : ℕ → X → Prop, (∀ i, MeasurableSet {x | x ∈ R ∧ P i x}) →
      MeasurableSet {x | x ∈ R ∧ ∀ i, P i x} := by
    intro P h
    have e : {x | x ∈ R ∧ ∀ i, P i x} = R ∩ ⋂ i, {x | x ∈ R ∧ P i x} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, fun i => ⟨hx, h i⟩⟩, fun ⟨hx, h⟩ => ⟨hx, fun i => (h i).2⟩⟩
    rw [e]
    exact hR.inter (MeasurableSet.iInter h)
  -- Measurability of the data at fixed arguments.
  have hWz : ∀ z, Measurable fun x => W x z := fun z =>
    hW.comp (measurable_id.prodMk measurable_const)
  have hfu : ∀ u, Measurable fun x => (d x).f u := fun u =>
    hf.comp (measurable_id.prodMk measurable_const)
  have hfc : ∀ x ∈ R, ContinuousOn (d x).f half := fun x hx =>
    (hg x hx).2.1.2.mono subset_closure
  have hreg : ∀ x ∈ R, IsOpen (d x).region := fun x hx => (hg x hx).2.1.1.2.1.1
  /- Images of open subsets of the half-plane under the chart are open: the chart is holomorphic
  and injective, hence an open map. -/
  have hopen : ∀ x ∈ R, ∀ S : Region, IsOpen S → S ⊆ half → IsOpen ((d x).f '' S) := by
    intro x hx S hS hSh
    have hu := (hg x hx).2.1.1
    have hV := (hg x hx).2.2
    have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hHalf : ∀ {z : ℂ}, pt z ∈ half → 0 < z.im := fun {z} h => by
      obtain ⟨w, hw, hwe⟩ := h
      rw [← OnePoint.coe_injective hwe]
      exact hw
    have hv : ∀ z : ℂ, 0 < z.im → (d x).f (pt z) = pt (localCoord (d x).f z) := by
      intro z hz
      have hmem : (d x).f (pt z) ∈ half := hV (hu.2.2.1.mapsTo (Set.mem_image_of_mem pt hz))
      obtain ⟨w, -, hw⟩ := hmem
      show _ = pt (value ((d x).f (pt z)))
      rw [← hw]
      rfl
    have hdiff : DifferentiableOn ℂ (localCoord (d x).f) {z : ℂ | 0 < z.im} := fun z hz =>
      (hu.2.2.2.2 z (Set.mem_image_of_mem pt hz)
        (by rw [hv z hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
    have hpre : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
    rcases (hdiff.analyticOnNhd hHo).is_constant_or_isOpen hpre with ⟨w, hw⟩ | hop
    · exfalso
      have h1 : (0 : ℝ) < Complex.I.im := by simp
      have h2 : (0 : ℝ) < (2 * Complex.I).im := by simp
      have h3 : (d x).f (pt Complex.I) = (d x).f (pt (2 * Complex.I)) := by
        rw [hv _ h1, hv _ h2, hw _ h1, hw _ h2]
      have h4 := congrArg Complex.im (OnePoint.coe_injective
        (hu.2.2.1.injOn (Set.mem_image_of_mem pt h1) (Set.mem_image_of_mem pt h2) h3))
      simp at h4
    · have himg : (d x).f '' S = pt '' (localCoord (d x).f '' (pt ⁻¹' S)) := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨z, hz, rfl⟩ := hSh hq
          exact ⟨localCoord (d x).f z, ⟨z, hq, rfl⟩, (hv z hz).symm⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨pt z, hz, hv z (hHalf (hSh hz))⟩
      rw [himg]
      exact OnePoint.isOpenMap_coe _
        (hop _ (fun z hz => hHalf (hSh hz)) (hS.preimage OnePoint.continuous_coe))
  have hchart : ∀ (A : Region), IsOpen A → A ⊆ half → ∀ z,
      MeasurableSet {x | x ∈ R ∧ W x z ∈ (d x).f '' A} := by
    intro A hA hAh z
    have h := measurableSet_chart_hits (f := fun x => (d x).f) hR hfu hfc hA hAh
    exact (measurable_id.prodMk (hWz z)) h
  -- The pieces of the rectangle, of the closed strip and of the rails.
  obtain ⟨e, he_def⟩ : ∃ e : ℕ → ℝ, ∀ n, e n = 1 / ((n : ℝ) + 1) := ⟨_, fun _ => rfl⟩
  have he : ∀ n, 0 < e n := fun n => by rw [he_def]; positivity
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, e n < ε := fun ε hε => by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
    exact this.mono fun n hn => by rw [he_def]; exact hn
  obtain ⟨Kw, hKw⟩ : ∃ K : ℕ → Set ℂ, ∀ n,
      K n = Complex.reProdIm (Set.Icc (-(4 - e n)) (4 - e n)) (Set.Icc 0 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨Kq, hKq⟩ : ∃ K : ℕ → Set ℂ, ∀ n,
      K n = Complex.reProdIm (Set.Icc (-(4 - e n)) (4 - e n)) (Set.Icc (e n) (1 - e n)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Kr, hKr⟩ : ∃ K : ℕ → Set ℂ, ∀ n,
      K n = Kw n ∩ ({z : ℂ | z.im = 0} ∪ {z : ℂ | z.im = 1}) := ⟨_, fun _ => rfl⟩
  obtain ⟨Kp, hKp⟩ : ∃ K : ℕ → Set (ℂ × ℂ), ∀ n,
      K n = (Kw n ×ˢ Kw n) ∩ {p : ℂ × ℂ | e n ≤ dist p.1 p.2} := ⟨_, fun _ => rfl⟩
  have hKw_cpt : ∀ n, IsCompact (Kw n) := fun n => by
    rw [hKw]; exact isCompact_Icc.reProdIm isCompact_Icc
  have hKq_cpt : ∀ n, IsCompact (Kq n) := fun n => by
    rw [hKq]; exact isCompact_Icc.reProdIm isCompact_Icc
  have hKr_cpt : ∀ n, IsCompact (Kr n) := fun n => by
    rw [hKr]
    exact (hKw_cpt n).inter_right ((isClosed_eq Complex.continuous_im continuous_const).union
      (isClosed_eq Complex.continuous_im continuous_const))
  have hKp_cpt : ∀ n, IsCompact (Kp n) := fun n => by
    rw [hKp]
    exact ((hKw_cpt n).prod (hKw_cpt n)).inter_right
      (isClosed_le continuous_const continuous_dist)
  have hKw_sub : ∀ n, Kw n ⊆ withRails := by
    intro n z hz
    rw [hKw] at hz
    obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hz
    have := he n
    show |z.re| < 4 ∧ z.im ∈ Set.Icc 0 1
    exact ⟨(abs_le.2 (Set.mem_Icc.1 h1)).trans_lt (by linarith), h2⟩
  have hKw_cov : ∀ z ∈ withRails, ∀ᶠ n in Filter.atTop, z ∈ Kw n := by
    intro z hz
    obtain ⟨h1, h2⟩ : |z.re| < 4 ∧ z.im ∈ Set.Icc 0 1 := hz
    refine (hev (4 - |z.re|) (by linarith)).mono fun n hn => ?_
    rw [hKw]
    exact Complex.mem_reProdIm.2
      ⟨Set.mem_Icc.2 (abs_le.1 (show |z.re| ≤ 4 - e n by linarith)), h2⟩
  have hKq_sub : ∀ n, Kq n ⊆ rect := by
    intro n z hz
    rw [hKq] at hz
    obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hz
    rw [Set.mem_Icc] at h1 h2
    have := he n
    show |z.re| < 4 ∧ z.im ∈ Set.Ioo 0 1
    exact ⟨(abs_le.2 h1).trans_lt (by linarith),
      Set.mem_Ioo.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hKq_cov : ∀ z ∈ rect, ∃ n, z ∈ Kq n := by
    intro z hz
    obtain ⟨h1, h2⟩ : |z.re| < 4 ∧ z.im ∈ Set.Ioo 0 1 := hz
    rw [Set.mem_Ioo] at h2
    obtain ⟨n, hn1, hn2, hn3⟩ := ((hev (4 - |z.re|) (by linarith)).and
      ((hev z.im h2.1).and (hev (1 - z.im) (by linarith)))).exists
    refine ⟨n, ?_⟩
    rw [hKq]
    exact Complex.mem_reProdIm.2 ⟨Set.mem_Icc.2 (abs_le.1 (show |z.re| ≤ 4 - e n by linarith)),
      Set.mem_Icc.2 ⟨by linarith, by linarith⟩⟩
  have hrect_sub : rect ⊆ withRails := fun z hz => by
    obtain ⟨h1, h2⟩ : |z.re| < 4 ∧ z.im ∈ Set.Ioo 0 1 := hz
    show |z.re| < 4 ∧ z.im ∈ Set.Icc 0 1
    exact ⟨h1, Set.Ioo_subset_Icc_self h2⟩
  have hrails : ∀ z, z ∈ withRails \ rect ↔ z ∈ withRails ∧ (z.im = 0 ∨ z.im = 1) := by
    intro z
    constructor
    · rintro ⟨hw, hr⟩
      refine ⟨hw, ?_⟩
      obtain ⟨h1, h2⟩ : |z.re| < 4 ∧ z.im ∈ Set.Icc 0 1 := hw
      rw [Set.mem_Icc] at h2
      by_contra hne
      push_neg at hne
      exact hr (show |z.re| < 4 ∧ z.im ∈ Set.Ioo 0 1 from
        ⟨h1, Set.mem_Ioo.2 ⟨lt_of_le_of_ne h2.1 (Ne.symm hne.1), lt_of_le_of_ne h2.2 hne.2⟩⟩)
    · rintro ⟨hw, h⟩
      refine ⟨hw, fun hr => ?_⟩
      obtain ⟨-, h2⟩ : |z.re| < 4 ∧ z.im ∈ Set.Ioo 0 1 := hr
      rw [Set.mem_Ioo] at h2
      rcases h with h | h <;> linarith [h2.1, h2.2]
  have hKr_sub : ∀ n, Kr n ⊆ withRails \ rect := by
    intro n z hz
    rw [hKr] at hz
    exact (hrails z).2 ⟨hKw_sub n hz.1, hz.2⟩
  have hKr_cov : ∀ z ∈ withRails \ rect, ∃ n, z ∈ Kr n := by
    intro z hz
    obtain ⟨hw, h⟩ := (hrails z).1 hz
    obtain ⟨n, hn⟩ := (hKw_cov z hw).exists
    exact ⟨n, by rw [hKr]; exact ⟨hn, h⟩⟩
  -- Injectivity: two points at distance at least `1/(n+1)` have distinct images.
  have m1 : MeasurableSet {x | x ∈ R ∧ ∀ n, ∀ p ∈ Kp n, 0 < dist (W x p.1) (W x p.2)} := by
    refine openCond Kp (fun x p => dist (W x p.1) (W x p.2)) hKp_cpt
      (fun p => (hWz p.1).dist (hWz p.2)) ?_
    intro x hx n
    have hmaps1 : Set.MapsTo Prod.fst (Kp n) withRails := fun p hp => by
      rw [hKp] at hp
      exact hKw_sub n hp.1.1
    have hmaps2 : Set.MapsTo Prod.snd (Kp n) withRails := fun p hp => by
      rw [hKp] at hp
      exact hKw_sub n hp.1.2
    exact continuous_dist.comp_continuousOn'
      (((hc x hx).comp continuous_fst.continuousOn hmaps1).prodMk
        ((hc x hx).comp continuous_snd.continuousOn hmaps2))
  -- Exhaustion of the half-plane by open sets with compact closures inside it.
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Region, ∀ m, A m = pt '' {w : ℂ | e m < w.im ∧ ‖w‖ < m + 1} :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → Region, ∀ m, L m = pt '' {w : ℂ | e m ≤ w.im ∧ ‖w‖ ≤ m + 1} :=
    ⟨_, fun _ => rfl⟩
  have hHalf_of : ∀ w : ℂ, 0 < w.im → pt w ∈ half := fun w hw => Set.mem_image_of_mem pt hw
  have hA_open : ∀ m, IsOpen (A m) := fun m => by
    rw [hA]
    exact OnePoint.isOpenMap_coe _ ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_norm continuous_const))
  have hA_half : ∀ m, A m ⊆ half := fun m => by
    rw [hA]
    rintro _ ⟨w, hw, rfl⟩
    exact hHalf_of w ((he m).trans hw.1)
  have hL_half : ∀ m, L m ⊆ half := fun m => by
    rw [hL]
    rintro _ ⟨w, hw, rfl⟩
    exact hHalf_of w (lt_of_lt_of_le (he m) hw.1)
  have hAL : ∀ m, A m ⊆ L m := fun m => by
    rw [hA, hL]
    exact Set.image_mono fun w hw => ⟨hw.1.le, hw.2.le⟩
  have hL_cpt : ∀ m, IsCompact (L m) := fun m => by
    rw [hL]
    refine IsCompact.image ?_ OnePoint.continuous_coe
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := (m : ℝ) + 1)).subset
      fun w hw => mem_closedBall_zero_iff.2 hw.2
  have he_anti : ∀ m m' : ℕ, m ≤ m' → e m' ≤ e m := fun m m' hmm => by
    rw [he_def, he_def]
    have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hA_mono : Monotone A := fun m m' hmm => by
    rw [hA, hA]
    have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
    exact Set.image_mono fun w hw =>
      ⟨lt_of_le_of_lt (he_anti m m' hmm) hw.1, lt_of_lt_of_le hw.2 (by linarith)⟩
  have hA_cov : half ⊆ ⋃ m, A m := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' : 0 < w.im := hw
    obtain ⟨N, hN⟩ := exists_nat_gt ‖w‖
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, ‖w‖ < (n : ℝ) + 1 :=
      Filter.eventually_atTop.2 ⟨N, fun n hn => by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith⟩
    obtain ⟨m, hm1, hm2⟩ := ((hev _ hw').and h2).exists
    exact Set.mem_iUnion.2 ⟨m, by rw [hA]; exact Set.mem_image_of_mem pt ⟨hm1, hm2⟩⟩
  /- A compact set is mapped into the region iff, for some `m`, the points of a dense subset are
  mapped into the image of `A m`. -/
  have mapsIff : ∀ x ∈ R, ∀ (K D : Set ℂ), IsCompact K → D ⊆ K → K ⊆ closure D →
      ContinuousOn (W x) K →
      ((∀ z ∈ K, W x z ∈ (d x).region) ↔ ∃ m, ∀ z ∈ D, W x z ∈ (d x).f '' A m) := by
    intro x hx K D hK hDK hKD hcK
    constructor
    · intro h
      have hcov : W x '' K ⊆ ⋃ m, (d x).f '' A m := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨u, hu, hfu'⟩ := h z hz
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hA_cov hu)
        exact Set.mem_iUnion.2 ⟨m, u, hm, hfu'⟩
      obtain ⟨m, hm⟩ := (hK.image_of_continuousOn hcK).elim_directed_cover
        (fun m => (d x).f '' A m) (fun m => hopen x hx _ (hA_open m) (hA_half m)) hcov
        (Monotone.directed_le fun a b hab => Set.image_mono (hA_mono hab))
      exact ⟨m, fun z hz => hm (Set.mem_image_of_mem _ (hDK hz))⟩
    · rintro ⟨m, hm⟩ z hz
      have hcl : IsClosed ((d x).f '' L m) :=
        ((hL_cpt m).image_of_continuousOn ((hfc x hx).mono (hL_half m))).isClosed
      have h1 := ((hcK z hz).mono hDK).mem_closure_image (hKD hz)
      have h2 : W x '' D ⊆ (d x).f '' L m := by
        rintro _ ⟨y, hy, rfl⟩
        exact Set.image_mono (hAL m) (hm y hy)
      exact Set.image_mono (hL_half m) (closure_minimal h2 hcl h1)
  -- The rectangle is mapped into the region.
  have m2 : MeasurableSet {x | x ∈ R ∧ ∀ n, ∀ z ∈ Kq n, W x z ∈ (d x).region} := by
    refine hall _ fun n => ?_
    obtain ⟨D, hDK, hDc, hKD⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace (Kq n)).exists_countable_dense_subset
    have hcq : ∀ x ∈ R, ContinuousOn (W x) (Kq n) := fun x hx =>
      (hc x hx).mono ((hKq_sub n).trans hrect_sub)
    have hE : {x | x ∈ R ∧ ∀ z ∈ Kq n, W x z ∈ (d x).region} =
        R ∩ ⋃ m, ⋂ z ∈ D, {x | x ∈ R ∧ W x z ∈ (d x).f '' A m} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · rintro ⟨hx, h⟩
        obtain ⟨m, hm⟩ := (mapsIff x hx (Kq n) D (hKq_cpt n) hDK hKD (hcq x hx)).1 h
        exact ⟨hx, m, fun z hz => ⟨hx, hm z hz⟩⟩
      · rintro ⟨hx, m, h⟩
        exact ⟨hx, (mapsIff x hx (Kq n) D (hKq_cpt n) hDK hKD (hcq x hx)).2
          ⟨m, fun z hz => (h z hz).2⟩⟩
    rw [hE]
    exact hR.inter (MeasurableSet.iUnion fun m =>
      MeasurableSet.biInter hDc fun z _ => hchart (A m) (hA_open m) (hA_half m) z)
  -- The rails avoid the region.
  have hHo' : IsOpen half :=
    OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const Complex.continuous_im)
  have m3 : MeasurableSet {x | x ∈ R ∧ ∀ z ∈ withRails \ rect, W x z ∈ ((d x).region)ᶜ} := by
    refine closedCond (withRails \ rect) W (fun x => ((d x).region)ᶜ)
      (fun x hx => (hreg x hx).isClosed_compl) (fun y => ?_)
      (fun x hx => (hc x hx).mono Set.diff_subset)
    show MeasurableSet {x | x ∈ R ∧ W x y ∈ ((d x).region)ᶜ}
    have hE : {x | x ∈ R ∧ W x y ∈ ((d x).region)ᶜ} =
        R \ {x | x ∈ R ∧ W x y ∈ (d x).f '' half} := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hx, fun h' => h h'.2⟩
      · rintro ⟨hx, h⟩
        exact ⟨hx, fun h' => h ⟨hx, h'⟩⟩
    rw [hE]
    exact hR.diff (hchart half hHo' subset_rfl y)
  -- The rails avoid a point which depends measurably on the parameter.
  have ptCond : ∀ P : X → Sph, Measurable P →
      MeasurableSet {x | x ∈ R ∧ ∀ z ∈ withRails \ rect, W x z ≠ P x} := by
    intro P hP
    refine hcongr _ _ ?_ (openCond Kr (fun x z => dist (W x z) (P x)) hKr_cpt
      (fun z => (hWz z).dist hP) (fun x hx n => continuous_dist.comp_continuousOn'
        (((hc x hx).mono ((hKr_sub n).trans Set.diff_subset)).prodMk continuousOn_const)))
    intro x hx
    constructor
    · intro h z hz
      obtain ⟨n, hn⟩ := hKr_cov z hz
      exact dist_pos.1 (h n z hn)
    · intro h n z hz
      exact dist_pos.2 (h z (hKr_sub n hz))
  -- The marks of the word are read entry by entry from the two finite lists.
  have hgetD : ∀ a : ℝ × ℝ, Measurable fun o : Option (ℝ × ℝ) => o.getD a := by
    intro a s hs
    by_cases ha : a ∈ s
    · have hE : (fun o : Option (ℝ × ℝ) => o.getD a) ⁻¹' s = {none} ∪ some '' s := by
        ext o
        cases o <;> simp [ha]
      rw [hE]
      exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_insert _ _)).union
        (MeasurableSpace.measurableSet_generateFrom (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩))
    · have hE : (fun o : Option (ℝ × ℝ) => o.getD a) ⁻¹' s = some '' s := by
        ext o
        cases o <;> simp [ha]
      rw [hE]
      exact MeasurableSpace.measurableSet_generateFrom (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)
  have hreal : Measurable realPt :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  have hwm : Measurable fun x => (d x).w :=
    measurable_fst.comp ((Measurable.of_comap_le le_rfl :
      Measurable fun c : ChordData => (c.w, c.f)).comp hd)
  have hLm : Measurable fun x => (d x).w.left :=
    measurable_fst.comp ((Measurable.of_comap_le le_rfl :
      Measurable fun w : Word => (w.left, w.right)).comp hwm)
  have hRm : Measurable fun x => (d x).w.right :=
    measurable_snd.comp ((Measurable.of_comap_le le_rfl :
      Measurable fun w : Word => (w.left, w.right)).comp hwm)
  have m67 : ∀ Lf : X → List (ℝ × ℝ), Measurable Lf → ∀ i : ℕ, MeasurableSet {x | x ∈ R ∧
      ∀ p : ℝ × ℝ, (Lf x)[i]? = some p →
      ∀ z ∈ withRails \ rect, W x z ≠ (d x).f (realPt p.1)} := by
    intro Lf hLf i
    have hget : Measurable fun x => (Lf x)[i]? :=
      (measurable_pi_apply i).comp ((Measurable.of_comap_le le_rfl :
        Measurable fun l : List (ℝ × ℝ) => fun j : ℕ => l[j]?).comp hLf)
    have hP : Measurable fun x => (d x).f (realPt (((Lf x)[i]?).getD (0, 0)).1) :=
      hf.comp (measurable_id.prodMk (hreal.comp (measurable_fst.comp ((hgetD (0, 0)).comp hget))))
    have hnone : MeasurableSet {x | x ∈ R ∧ (Lf x)[i]? = none} :=
      hR.inter (hget (MeasurableSpace.measurableSet_generateFrom
        (Set.mem_insert ({none} : Set (Option (ℝ × ℝ))) _)))
    refine hcongr _ _ ?_ (hor _ _ hnone (ptCond _ hP))
    intro x hx
    beta_reduce
    constructor
    · rintro (hn | h) p hp
      · rw [hn] at hp
        exact absurd hp (by simp)
      · rw [hp] at h
        exact h
    · intro h
      cases hli : (Lf x)[i]? with
      | none => exact Or.inl rfl
      | some p => exact Or.inr (h p hli)
  -- Assembly.
  have m4 := ptCond (fun x => (d x).f pole) (hfu pole)
  have m5 := ptCond (fun x => (d x).f (realPt 0)) (hfu _)
  have m6 := hall _ (m67 _ hLm)
  have m7 := hall _ (m67 _ hRm)
  refine hcongr _ _ ?_ (hand _ _ m1 (hand _ _ m2 (hand _ _ m3 (hand _ _ m4 (hand _ _ m5
    (hand _ _ m6 m7))))))
  intro x hx
  beta_reduce
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨hc x hx, ?_, ?_, ?_⟩
    · intro z hz z' hz' heq
      by_contra hne
      obtain ⟨n, hn1, hn2, hn3⟩ :=
        ((hKw_cov z hz).and ((hKw_cov z' hz').and (hev _ (dist_pos.2 hne)))).exists
      have := h1 n (z, z') (by rw [hKp]; exact ⟨⟨hn1, hn2⟩, hn3.le⟩)
      exact absurd this (by simp [heq])
    · intro z hz
      obtain ⟨n, hn⟩ := hKq_cov z hz
      exact h2 n z hn
    · intro z hz
      refine ⟨h3 z hz, h4 z hz, fun m hm => ?_⟩
      rcases hm with rfl | hm
      · exact h5 z hz
      · rcases hm with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact h5 z hz
        · exact h6 i.1 _ (List.getElem?_eq_getElem i.2) z hz
        · exact h7 i.1 _ (List.getElem?_eq_getElem i.2) z hz
  · intro hcp
    obtain ⟨hcont, hinj, hmaps, hoff⟩ := hcp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n p hp
      rw [hKp] at hp
      obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
      refine dist_pos.2 fun heq => ?_
      have := hinj (hKw_sub n hp1) (hKw_sub n hp2) heq
      have hp4 : e n ≤ dist p.1 p.2 := hp3
      rw [this, dist_self] at hp4
      exact absurd hp4 (not_le.2 (he n))
    · intro n z hz
      exact hmaps (hKq_sub n hz)
    · intro z hz
      exact (hoff z hz).1
    · intro z hz
      exact (hoff z hz).2.1
    · intro z hz
      exact (hoff z hz).2.2 0 (Set.mem_insert _ _)
    · intro i p hp z hz
      obtain ⟨hi, hpe⟩ := List.getElem?_eq_some_iff.1 hp
      refine (hoff z hz).2.2 p.1
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl ⟨⟨i, hi⟩, ?_⟩)))
      subst hpe
      rfl
    · intro i p hp z hz
      obtain ⟨hi, hpe⟩ := List.getElem?_eq_some_iff.1 hp
      refine (hoff z hz).2.2 p.1
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨⟨i, hi⟩, ?_⟩)))
      subst hpe
      rfl

end IGBlueprint.Lib.N11_4

#print axioms IGBlueprint.Lib.N11_4.clearPicBorel
