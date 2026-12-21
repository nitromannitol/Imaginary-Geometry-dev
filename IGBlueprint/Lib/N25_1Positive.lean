import IGBlueprint.Lib.N25_1Seeds

/-! Inputs for the positive case of Node 25.1: admissibility of the unexplored
window, nonempty wall, measurability of its Green covariance, and the reduction
of the labelled germ mean to locality on deterministic windows. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
open LQGMetric QuantumZipper

namespace IGBlueprint.Lib.N25_1

/-! ## The seen set and the unexplored window -/

theorem trace_min_subset (e : PlaneRay) (T t : ℝ) :
    e.trace (min T t) ⊆ (e.absolute T).trace t := by
  rintro w (hw | ⟨s, hs, hw⟩)
  · exact Or.inl hw
  · have hs' : s ≤ min T t := hs
    refine Or.inr ⟨s, hs'.trans (min_le_right _ _), ?_⟩
    rw [← hw]
    change e.η (min T s) = e.η s
    rw [min_eq_right (hs'.trans (min_le_left _ _))]

/-- A positive cut of a plane ray shows a nontrivial initial piece of it. -/
theorem exists_trace_subset_seen {z₀ : ℂ} {e : PlaneRay} {j : ℤ} {g : Ray}
    (hg : g = (e.addIndex j).sequence) (hc : ∀ m, Continuous (g m).η)
    (h0 : ∀ m, Tendsto (g m).η atBot (𝓝 0))
    (hcons : Ray.consistent (exhauster (around ⊤ z₀)) g) {c : RayCut} (hne : c ≠ .seed)
    (hv : c.valid (around ⊤ z₀) g) :
    ∃ t₀, (fun w => w + z₀) '' e.trace t₀ ⊆ RayCut.pointsSeen ⊤ z₀ g c := by
  have key : ∀ m t, ∃ t₀, e.trace t₀ ⊆ (g m).trace t := fun m t => by
    refine ⟨min ((e.addIndex j).exitTime (exhauster ⊤ m)) t, ?_⟩
    rw [hg]
    exact trace_min_subset (e.addIndex j) _ t
  cases c with
  | seed => exact absurd rfl hne
  | cut t =>
    obtain ⟨m, hm⟩ := hv
    obtain ⟨t₀, ht₀⟩ := key m t
    refine ⟨t₀, ?_⟩
    rw [pointsSeen_cut_eq (m := m) hc h0 hcons hm]
    exact image_mono ht₀
  | full =>
    obtain ⟨t₀, ht₀⟩ := key 0 ((g 0).exitTime (exhauster (around ⊤ z₀) 0))
    refine ⟨t₀, ?_⟩
    rw [pointsSeen_full_eq hc h0]
    exact (image_mono ht₀).trans (subset_iUnion (fun m => (fun w => w + z₀) ''
      (g m).trace ((g m).exitTime (exhauster (around ⊤ z₀) m))) 0)

theorem outside_subset {n l : ℕ} (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray)
    (s : Schedule n l) : points (Schedule.outside U z γ s) ⊆ points U \ Schedule.union U z γ s :=
  interior_subset

theorem outside_le {n l : ℕ} (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n l) :
    Schedule.outside U z γ s ≤ U :=
  fun _ hw => (outside_subset U z γ s hw).1

theorem notMem_outside_of_seen {n l : ℕ} {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray}
    {s : Schedule n l} {j : Fin l} {w : ℂ} (hwU : w ∈ points U) (hw : w ∈ (s j).seen U z γ) :
    w ∉ points (Schedule.outside U z γ s) :=
  fun hA => (outside_subset U z γ s hA).2 ⟨hwU, subset_closure (mem_iUnion.2 ⟨j, hw⟩)⟩

theorem zbAdmissible_outside {n l : ℕ} {z : Fin n → ℂ} {γ : Fin n → Ray} {s : Schedule n l}
    {j : Fin l} {e : PlaneRay} (he : e.generated) {t₀ : ℝ}
    (hsub : (fun w => w + z (s j).label) '' e.trace t₀ ⊆ (s j).seen ⊤ z γ) :
    ZBAdmissible (Schedule.outside ⊤ z γ s) := by
  have hcl := N21_3.isClosed_trace e t₀ (he t₀).1 (he t₀).2.2.1
  let V : Window := ⟨e.outside t₀, hcl.isOpen_compl⟩
  let V' : Window := ⟨(fun w => w + -z (s j).label) ⁻¹' e.outside t₀,
    hcl.isOpen_compl.preimage (continuous_id.add continuous_const)⟩
  have hV : ZBAdmissible V := N22_1.trace_zbAdmissible_to (he t₀)
  have hV' : ZBAdmissible V' := zbAdmissible_translate (-z (s j).label) hV rfl
  refine InteractingSLE.GFF.zbAdmissible_mono (fun w hw => ?_) hV'
  change ¬ (w + -z (s j).label ∈ e.trace t₀)
  intro htr
  exact notMem_outside_of_seen (mem_univ w)
    (hsub ⟨w + -z (s j).label, htr, neg_add_cancel_right w _⟩) hw

theorem ae_zbAdmissible_outside {Ω : Type} [MeasurableSpace Ω] {n l : ℕ} {b : Background}
    {p : Seed} (hp : p.good) (hfits : b.fits p) {P : Measure Ω} {z : Fin n → ℂ} {θ : Fin n → ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}
    (hSam : ∀ i, RaySample b p P (z i) (θ i) h (fun x => γ x i))
    (hcont : ∀ᵐ x ∂P, ∀ i m, γ x i m ∈ N20_0.planeCont ∧ Tendsto (γ x i m).η atBot (𝓝 0))
    (hcons : ∀ᵐ x ∂P, ∀ i, Ray.consistent (exhauster (around b.U (z i))) (γ x i))
    {j₀ : Fin l} (hpos : ∀ᵐ x ∂P, (s x j₀).atCut ≠ .seed)
    (hval : ∀ᵐ x ∂P, (s x j₀).atCut.valid (around b.U (z (s x j₀).label)) (γ x (s x j₀).label)) :
    ∀ᵐ x ∂P, ZBAdmissible (Schedule.outside b.U z (γ x) (s x)) := by
  by_cases htop : b.U = ⊤
  · have he : ∀ i, ∀ᵐ x ∂P, ∃ e : PlaneRay, e.generated ∧
        ∃ j : ℤ, γ x i = (e.addIndex j).sequence := fun i => by
      have hSi := hSam i
      simp only [RaySample, htop, ↓reduceIte] at hSi
      obtain ⟨_, _, e, heLaw, hseq⟩ := hSi
      have hEnt : ∀ᵐ q ∂entrance p, q.1.canonical := (N24_5.isEntrance hp).2.2.1
      have heCan : ∀ᵐ x ∂P, (e x).canonical := ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hEnt)
      filter_upwards [heCan, hseq] with x hx hs
      obtain ⟨j, _, hγ⟩ := hs
      exact ⟨e x, fun T => (hx.2 T).1, j, hγ⟩
    filter_upwards [ae_all_iff.2 he, hpos, hval, hcont, hcons] with x hex hpx hvx hcx hconsx
    obtain ⟨e, hgen, j, hγ⟩ := hex (s x j₀).label
    have hc' := hconsx (s x j₀).label
    rw [htop] at hc' hvx ⊢
    obtain ⟨t₀, ht₀⟩ := exists_trace_subset_seen hγ (fun m => (hcx _ m).1.1.2)
      (fun m => (hcx _ m).2) hc' hpx hvx
    exact zbAdmissible_outside hgen ht₀
  · have hbg := hfits.1.resolve_right fun h => htop h.1
    exact ae_of_all _ fun x =>
      InteractingSLE.GFF.zbAdmissible_mono (outside_le b.U z (γ x) (s x)) hbg.1.2

theorem ae_wall_nonempty {Ω : Type} [MeasurableSpace Ω] {n l : ℕ} {b : Background}
    {P : Measure Ω} {z : Fin n → ℂ} (hz : ∀ i, z i ∈ points b.U)
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}
    (hcont : ∀ᵐ x ∂P, ∀ i m, γ x i m ∈ N20_0.planeCont ∧ Tendsto (γ x i m).η atBot (𝓝 0))
    (hcons : ∀ᵐ x ∂P, ∀ i, Ray.consistent (exhauster (around b.U (z i))) (γ x i))
    {j₀ : Fin l}
    (hval : ∀ᵐ x ∂P, (s x j₀).atCut.valid (around b.U (z (s x j₀).label)) (γ x (s x j₀).label)) :
    ∀ᵐ x ∂P, (b.wall (Schedule.outside b.U z (γ x) (s x))).Nonempty := by
  filter_upwards [hval, hcont, hcons] with x hvx hcx hconsx
  have hs : z (s x j₀).label ∈ (s x j₀).seen b.U z (γ x) :=
    seed_mem_pointsSeen (fun m => (hcx _ m).1.1.2) (fun m => (hcx _ m).2) (hconsx _) _ hvx
  exact ⟨z (s x j₀).label, hz _, notMem_outside_of_seen (hz _) hs⟩

/-! ## Measurability of the Green covariance of a random window -/

theorem measurable_comp_of_countable_range {β : Type*} [MeasurableSpace β] {f : Window → Window}
    (hc : (range f).Countable) (hf : ∀ W, MeasurableSet {A : Window | f A = W}) (F : Window → β) :
    Measurable (fun A => F (f A)) := by
  intro s _
  have h : (fun A => F (f A)) ⁻¹' s = ⋃ V ∈ range f ∩ F ⁻¹' s, {A : Window | f A = V} := by
    ext A
    simp only [mem_preimage, mem_iUnion, mem_setOf_eq, exists_prop]
    refine ⟨fun hA => ⟨f A, ⟨⟨A, rfl⟩, hA⟩, rfl⟩, ?_⟩
    rintro ⟨V, ⟨_, hV⟩, hA⟩
    rw [hA]
    exact hV
  rw [h]
  exact MeasurableSet.biUnion (hc.mono inter_subset_left) fun V _ => hf V

theorem measurableSet_le_window (U : Window) : MeasurableSet {W : Window | W ≤ U} := by
  have hz : ∀ w : ℂ, MeasurableSet {W : Window | w ∈ points W} := fun w => by
    have h : {W : Window | w ∈ points W} = {W : Window | (({w} : Set ℂ) \ points W).Nonempty}ᶜ := by
      ext W
      constructor
      · rintro hw ⟨v, hv, hn⟩
        rw [mem_singleton_iff.1 hv] at hn
        exact hn hw
      · intro hn
        by_contra hw
        exact hn ⟨w, rfl, hw⟩
    rw [h]
    exact (measurableSet_compact_diff_nonempty isCompact_singleton).compl
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense {w : ℂ // w ∉ points U}
  have h : {W : Window | W ≤ U} = ⋂ d ∈ D, {W : Window | (d : ℂ) ∈ points W}ᶜ := by
    ext W
    simp only [mem_iInter, mem_compl_iff, mem_setOf_eq]
    refine ⟨fun hW d _ hd => d.2 (hW hd), fun hW w hw => ?_⟩
    by_contra hwU
    have ho : IsOpen ((Subtype.val : {w : ℂ // w ∉ points U} → ℂ) ⁻¹' points W) :=
      W.isOpen.preimage continuous_subtype_val
    obtain ⟨y, hy, hyD⟩ := hDd.inter_open_nonempty _ ho ⟨⟨w, hwU⟩, hw⟩
    exact hW y hyD hy
  rw [h]
  exact MeasurableSet.biInter hDc fun d _ => (hz d).compl

theorem sdiff_sdiff_of_le {U W : Window} (hW : W ≤ U) :
    points U \ (points U \ points W) = points W := by
  ext w
  simp only [mem_diff, not_and, not_not]
  exact ⟨fun h => h.2 h.1, fun h => ⟨hW h, fun _ => h⟩⟩

theorem aemeasurable_dualNormSq_window {U : Window} {μ : Measure Window}
    (hμ : ∀ᵐ W ∂μ, W ≤ U) (ν : Measure ℂ) :
    AEMeasurable (fun W : Window => dualNormSq (points W) (zeroSpace (points W)) ν) μ := by
  refine ⟨fun W => ⨆ m : ℕ, dualNormSq
    (points U \ closure (points (gridWin U (points U \ points W) m)))
    (zeroSpace (points U \ closure (points (gridWin U (points U \ points W) m)))) ν,
    Measurable.iSup fun m => ?_, ?_⟩
  · refine measurable_comp_of_countable_range (f := fun W => gridWin U (points U \ points W) m)
      ((countable_range_rawGrid_win U m).mono ?_) (fun W => measurableSet_rawGrid_fiber U m W)
      (fun G => dualNormSq (points U \ closure (points G))
        (zeroSpace (points U \ closure (points G))) ν)
    rintro _ ⟨W, rfl⟩
    exact ⟨points U \ points W, rfl⟩
  · filter_upwards [hμ] with W hW
    have hWU := sdiff_sdiff_of_le hW
    have hopen : IsOpen (points U \ (points U \ points W)) := by
      rw [hWU]
      exact W.isOpen
    have hun : ⋃ m : ℕ, points U \ closure (points (gridWin U (points U \ points W) m)) =
        points W := (iUnion_sdiff_closure_rawGrid_win hopen).trans hWU
    have hmono : Monotone fun m : ℕ =>
        points U \ closure (points (gridWin U (points U \ points W) m)) := fun a c hac =>
      diff_subset_diff_right (closure_mono (gridWin_antitone U (points U \ points W) hac))
    have hopens : ∀ m : ℕ, IsOpen
        (points U \ closure (points (gridWin U (points U \ points W) m))) := fun _ =>
      U.isOpen.sdiff isClosed_closure
    have h := dualNormSq_iUnion hopens hmono ν
    rw [hun] at h
    exact h

theorem aemeasurable_greenCov_window {U : Window} {μ : Measure Window} (hμ : ∀ᵐ W ∂μ, W ≤ U)
    (φ : Test U) : AEMeasurable (fun W : Window => greenCov (points W) φ φ) μ := by
  have hd : ∀ ν ν' : Measure ℂ,
      AEMeasurable (fun W : Window => dualCov (points W) (zeroSpace (points W)) ν ν') μ :=
    fun ν ν' => by
      unfold dualCov
      exact (((aemeasurable_dualNormSq_window hμ (ν + ν')).ennreal_toReal.sub
        (aemeasurable_dualNormSq_window hμ ν).ennreal_toReal).sub
        (aemeasurable_dualNormSq_window hμ ν').ennreal_toReal).div_const 2
  unfold greenCov zeroGFFTestCov
  exact (((hd _ _).sub (hd _ _)).sub (hd _ _)).add (hd _ _)

/-! ## The germ mean from locality on deterministic windows -/

theorem germMean_of_local {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {b : Background}
    (hb : b.valid) (hplane : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r) {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) {Z : Ω → Y}
    (hZ : AEMeasurable Z P) {A : Ω → Window} (hRecA : Recovers P Z A) (hAU : ∀ x, A x ≤ b.U)
    (hAdmA : ∀ᵐ x ∂P, ZBAdmissible (A x)) (hWall : ∀ᵐ x ∂P, (b.wall (A x)).Nonempty)
    (hLoc : ∀ W : Window, W ≤ b.U → (points W).Nonempty → LocalOn b P (hh.1.mk h) Z A W) :
    ∃ M : Ω → Fld b.U,
      SplitMean b P (⨅ m : ℕ, readSigma P (fun x => (Z x, (⟨gridWin b.U (b.wall (A x)) m,
        b.gauge.localize (gridWin b.U (b.wall (A x)) m) (h x)⟩ : Patch)))) h A M ∧
      SplitMean b P (readSigma P (fun x => (Z x, b.gauge.pin (M x)))) h A M := by
  have hAm : AEMeasurable A P := by
    obtain ⟨_, f, hf, hfe⟩ := hRecA
    exact (hf.comp_aemeasurable hZ).congr hfe
  have hμ : ∀ᵐ W ∂P.map A, W ≤ b.U :=
    (ae_map_iff hAm (measurableSet_le_window b.U)).2 (ae_of_all _ hAU)
  refine germMean_of_locality hb hplane hh hZ hRecA (ae_of_all _ hAU) hAdmA hWall
    (fun φ => aemeasurable_greenCov_window hμ φ)
    (O := fun m x => gridWin b.U (b.wall (A x)) m)
    (S_grid := ⋃ m : ℕ, range fun K : Set ℂ => gridWin b.U K m)
    (countable_iUnion fun m => countable_range_rawGrid_win b.U m)
    (fun m => ae_of_all _ fun x => mem_iUnion.2 ⟨m, mem_range_self (b.wall (A x))⟩)
    (fun m W _ => ?_)
    (fun m => ae_of_all _ fun x w hw => (points_gridWin_subset b.U (b.wall (A x)) m hw).1)
    (fun m => ae_of_all _ fun x => gridWin_antitone b.U (b.wall (A x)) m.le_succ)
    (fun m => ae_of_all _ fun x w hw =>
      inter_subset_rawGrid_win b.U (b.wall (A x)) m ⟨hw.1, hw⟩)
    (ae_of_all _ fun x => ?_) (fun _ m hm W₂ _ W₁ _ hpos => ?_)
    (fun htop m hm W₂ _ W₁ _ hpos => ?_) (fun W _ hWU hne => hLoc W hWU hne)
  · obtain ⟨_, f, hf, hfe⟩ := hRecA
    obtain ⟨E, hE, hEe⟩ :=
      known_readSigma_preimage hZ (hf (measurableSet_rawGrid_fiber b.U m W))
    refine ⟨E, hE, ?_⟩
    filter_upwards [hfe, hEe] with x hx hxE
    have h1 : (gridWin b.U (points b.U \ points (f (Z x))) m = W) ↔ x ∈ E := iff_of_eq hxE
    rw [hx] at h1
    exact h1
  · have hd : points b.U \ b.wall (A x) = points (A x) := sdiff_sdiff_of_le (hAU x)
    have ho : IsOpen (points b.U \ b.wall (A x)) := by
      rw [hd]
      exact (A x).isOpen
    exact (iUnion_sdiff_closure_rawGrid_win ho).trans hd
  · obtain ⟨x, hx2, hx1⟩ := nonempty_of_measure_ne_zero hpos.ne'
    obtain ⟨χ, hs, hb01, h1, h2, hc⟩ := exists_rawGrid_cutoff (b.wall (A x)) hm
    rw [← hx2, ← hx1]
    refine ⟨χ, hs, hb01, h1.trans (compl_subset_compl.2 (closure_minimal
      (fun w hw => (points_gridWin_subset b.U (b.wall (A x)) m hw).2)
      (isClosed_rawGrid (b.wall (A x)) m))), ?_, hc⟩
    rintro w ⟨hw, hwU⟩
    have hi : points b.U ∩ interior (gridSet (b.wall (A x)) (m - 1)) ⊆
        points (gridWin b.U (b.wall (A x)) (m - 1)) :=
      interior_maximal (inter_subset_inter_right _ interior_subset)
        (b.U.isOpen.inter isOpen_interior)
    exact hi ⟨hwU, h2 hw⟩
  · have hf : ∃ᵐ x ∂P, x ∈ {x | gridWin b.U (b.wall (A x)) m = W₂ ∧
        gridWin b.U (b.wall (A x)) (m - 1) = W₁} := frequently_ae_mem_iff.2 hpos.ne'
    obtain ⟨x, ⟨hx2, hx1⟩, hne⟩ := (hf.and_eventually hWall).exists
    rw [← hx2, ← hx1]
    refine ⟨hne.mono fun w hw => inter_subset_rawGrid_win b.U (b.wall (A x)) m ⟨hw.1, hw⟩,
      gridWin_antitone b.U (b.wall (A x)) (Nat.sub_le m 1), ?_⟩
    refine interior_maximal (s := points b.U ∩ gridSet (b.wall (A x)) (m - 1))
      (fun w' hw' => ⟨?_, ?_⟩) isOpen_thickening
    · rw [htop]
      exact mem_univ w'
    · obtain ⟨w, hwcl, hdist⟩ := mem_thickening_iff.1 hw'
      have hwr : w ∈ gridSet (b.wall (A x)) m := closure_minimal
        (fun u hu => (points_gridWin_subset b.U (b.wall (A x)) m hu).2)
        (isClosed_rawGrid (b.wall (A x)) m) hwcl
      refine rawGrid_thickening_subset (b.wall (A x)) hm hwr ?_
      have h1 : |w'.re - w.re| ≤ dist w' w := by
        rw [dist_eq_norm, ← Complex.sub_re]
        exact Complex.abs_re_le_norm _
      have h2 : |w'.im - w.im| ≤ dist w' w := by
        rw [dist_eq_norm, ← Complex.sub_im]
        exact Complex.abs_im_le_norm _
      have hpow : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 / (2 : ℝ) ^ m :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two m.le_succ)
      exact max_le (h1.trans (hdist.le.trans hpow)) (h2.trans (hdist.le.trans hpow))

end IGBlueprint.Lib.N25_1
