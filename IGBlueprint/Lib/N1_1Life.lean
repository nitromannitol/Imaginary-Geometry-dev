import IGBlueprint.Lib.N1_1ReachP

/-!
# Node 1.1, item 4b: the capacity lifetime at the adjacent start (IG.tex 319)

"At the adjacent start `T > 0`, so `T = ∞` by scaling." The capacity lifetime `capLife` of a
driven curve depends only on its family of prefix images (`capLife_le_of_images`), so the dilated
curve has lifetime `a² · capLife` (`capLife_map_dilation`). It is positive (`capLife_pos`). A law
that the dilations fix therefore puts no mass on finite lifetimes (`ae_capLife_top_of_dil`).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

local notation "I" => unitInterval

/-! ### The lifetime through the prefix images -/

theorem capLife_eq_iSup (γ : ℝ → ℂ) : capLife γ = ⨆ n : ℕ, ENNReal.ofReal (capClock γ n) := rfl

/-- The capacity lifetime is read on the family of prefix images. -/
theorem capLife_le_of_images {γ γ' : ℝ → ℂ} (hd' : IsDrivenCurve γ')
    (h : ∀ A, 0 ≤ A → ∃ B, 0 ≤ B ∧ γ '' Icc 0 A = γ' '' Icc 0 B) : capLife γ ≤ capLife γ' := by
  rw [capLife_eq_iSup]
  refine iSup_le fun n => ?_
  obtain ⟨B, hB, hAB⟩ := h n (Nat.cast_nonneg n)
  have e : capClock γ n = capClock γ' B := by
    show ConformalImage.hcapSet (fillH (γ '' Icc 0 (n : ℝ))) / 2 =
      ConformalImage.hcapSet (fillH (γ' '' Icc 0 B)) / 2
    rw [hAB]
  rw [e, capLife_eq_iSup]
  refine le_iSup_of_le ⌈B⌉₊ (ENNReal.ofReal_le_ofReal ?_)
  exact hd'.strictMonoOn_capClock.monotoneOn hB
    (mem_Ici.2 (Nat.cast_nonneg (⌈B⌉₊))) (Nat.le_ceil B)

/-- The lifetime of the curve scaled by `a`. -/
theorem capLife_dilC_inv {γ : ℝ → ℂ} (hγ : IsDrivenCurve γ) {a : ℝ} (ha : 0 < a) :
    capLife (dilC a⁻¹ γ) = ENNReal.ofReal (a ^ 2) * capLife γ := by
  rw [capLife_eq_iSup, capLife_eq_iSup, ENNReal.mul_iSup]
  refine iSup_congr fun n => ?_
  rw [capClock_dilC hγ (inv_pos.2 ha) (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (sq_nonneg a)]
  congr 1
  field_simp

theorem capLife_pos {γ : ℝ → ℂ} (hγ : IsDrivenCurve γ) : 0 < capLife γ := by
  rw [capLife_eq_iSup]
  refine lt_of_lt_of_le ?_ (le_iSup _ 1)
  have h := hγ.strictMonoOn_capClock (mem_Ici.2 (le_refl (0 : ℝ)))
    (show ((1 : ℕ) : ℝ) ∈ Ici 0 by simp) (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ))
  rw [hγ.capClock_zero] at h
  exact ENNReal.ofReal_pos.2 h

/-- **The lifetime of the dilated curve.** -/
theorem capLife_map_dilation {c : Curve} (hc : Good c) (hd : IsDrivenCurve (cf c)) {a : ℝ}
    (ha : 0 < a) (hd' : IsDrivenCurve (cf (c.map (dilation a)))) :
    capLife (cf (c.map (dilation a))) = ENNReal.ofReal (a ^ 2) * capLife (cf c) := by
  obtain ⟨h1, h2⟩ := cf_map_dilation hc ha
  rw [← capLife_dilC_inv hd ha]
  exact le_antisymm (capLife_le_of_images (isDrivenCurve_dilC hd (inv_pos.2 ha)) h1)
    (capLife_le_of_images hd' h2)

/-- The lifetime is measurable on a measurable set of driven curves. -/
theorem measurable_capLife_sub {E : Set Curve} (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) :
    Measurable fun c : E => capLife (cf c.1) := by
  simp only [capLife_eq_iSup]
  exact Measurable.iSup fun n =>
    ENNReal.measurable_ofReal.comp (measurable_capClock_at hd measurable_const)

/-! ### Scaling -/

/-- **`T = ∞` by scaling.** A probability law of good driven curves that every dilation fixes
gives almost every curve an infinite capacity lifetime. -/
theorem ae_capLife_top_of_dil {ν : Measure Curve} [IsProbabilityMeasure ν]
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) ν = ν)
    (hgd : ∀ᵐ c ∂ν, Good c ∧ IsDrivenCurve (cf c)) : ∀ᵐ c ∂ν, capLife (cf c) = ⊤ := by
  obtain ⟨E, hEm, hE0, hEg⟩ := exists_measurable_ae hgd
  have hEae : ∀ᵐ c ∂ν, c ∈ E := measure_eq_zero_iff_ae_notMem.1 hE0 |>.mono fun c h => by
    simpa using h
  have hd : ∀ c ∈ E, IsDrivenCurve (cf c) := fun c hc => (hEg c hc).2
  have hL := measurable_capLife_sub hd
  -- the sets of curves of `E` whose scaled lifetime is at most `m`
  set S : ℝ≥0∞ → ℝ → Set Curve := fun m a =>
    Subtype.val '' {c : E | ENNReal.ofReal (a ^ 2) * capLife (cf c.1) ≤ m} with hSdef
  have hSm : ∀ m a, MeasurableSet (S m a) := fun m a =>
    MeasurableSet.subtype_image hEm (measurableSet_le (hL.const_mul _) measurable_const)
  have hmem : ∀ m a c, c ∈ S m a ↔ c ∈ E ∧ ENNReal.ofReal (a ^ 2) * capLife (cf c) ≤ m := by
    intro m a c
    constructor
    · rintro ⟨c', hc', rfl⟩
      exact ⟨c'.2, hc'⟩
    · rintro ⟨hc, h⟩
      exact ⟨⟨c, hc⟩, h, rfl⟩
  -- the measure of `S m 1` is that of `S m a`
  have hscale : ∀ m (a : ℝ), 0 < a → ν (S m 1) = ν (S m a) := by
    intro m a ha
    have hmap : AEMeasurable (fun c : Curve => c.map (dilation a)) ν :=
      N17_2Chart.aemeasurable_map isCompact_univ (continuous_dilation' ha.ne').continuousOn
        (Eventually.of_forall fun c => subset_univ _)
    have hE' : ∀ᵐ c ∂ν, c.map (dilation a) ∈ E := by
      have h := hEae
      rw [← hdil a ha] at h
      exact ae_of_ae_map hmap h
    conv_lhs => rw [← hdil a ha]
    unfold inChart
    rw [Measure.map_apply_of_aemeasurable hmap (hSm m 1)]
    refine measure_congr ?_
    filter_upwards [hEae, hE'] with c hc hc'
    simp only [eq_iff_iff]
    show c.map (dilation a) ∈ S m 1 ↔ c ∈ S m a
    rw [hmem, hmem, capLife_map_dilation (hEg c hc).1 (hd c hc) ha (hd _ hc')]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    exact ⟨fun h => ⟨hc, h.2⟩, fun h => ⟨hc', h.2⟩⟩
  -- each finite level carries no mass
  have hzero : ∀ m : ℕ, ν (S m 1) = 0 := by
    intro m
    have hanti : Antitone fun n : ℕ => S m ((n : ℝ) + 1) := by
      intro n n' hnn' c hc
      rw [hmem] at hc ⊢
      refine ⟨hc.1, le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) hc.2⟩
      have : (n : ℝ) ≤ n' := Nat.cast_le.2 hnn'
      nlinarith
    have hlim := tendsto_measure_iInter_atTop (μ := ν)
      (fun n : ℕ => (hSm m ((n : ℝ) + 1)).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ n : ℕ, S m ((n : ℝ) + 1)) = ∅ := by
      refine eq_empty_of_forall_notMem fun c hc => ?_
      rw [mem_iInter] at hc
      have hc0 := (hmem _ _ _).1 (hc 0)
      have hpos := capLife_pos (hd c hc0.1)
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt
        (ENNReal.div_lt_top (ENNReal.natCast_ne_top m) hpos.ne').ne
      have h1 := ((hmem _ _ _).1 (hc n)).2
      have h2 : (m : ℝ≥0∞) < n * capLife (cf c) := (ENNReal.div_lt_iff (Or.inl hpos.ne')
        (Or.inr (ENNReal.natCast_ne_top m))).1 hn |>.trans_le le_rfl
      have h3 : (n : ℝ≥0∞) ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ 2) := by
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith
      exact absurd (h2.trans_le ((mul_le_mul' h3 le_rfl).trans h1)) (lt_irrefl _)
    rw [hempty, measure_empty] at hlim
    have hconst : (fun n : ℕ => ν (S m ((n : ℝ) + 1))) = fun _ => ν (S m 1) := by
      funext n
      exact (hscale m _ (by positivity)).symm
    have hlim' : Tendsto (fun n : ℕ => ν (S m ((n : ℝ) + 1))) atTop (𝓝 0) := hlim
    rw [hconst] at hlim'
    exact tendsto_nhds_unique tendsto_const_nhds hlim'
  have hsub : {c | ¬capLife (cf c) = ⊤} ⊆ Eᶜ ∪ ⋃ m : ℕ, S m 1 := by
    intro c hc
    by_cases hcE : c ∈ E
    · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hc
      refine Or.inr (mem_iUnion.2 ⟨m, (hmem _ _ _).2 ⟨hcE, ?_⟩⟩)
      simp only [one_pow, ENNReal.ofReal_one, one_mul]
      exact hm.le
    · exact Or.inl hcE
  refine measure_mono_null hsub (measure_union_null hE0 (measure_iUnion_null hzero))

/-! ### The restarted chord keeps an infinite lifetime -/

section Tail

open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE.YuanCharacterisation

/-- **The restarted chord has infinite capacity lifetime** when the chord it restarts has. Each
initial piece of the restarted chord, read through the chart, is a piece `η([T, T + u])` of the
trace with `u` its scaled capacity; a bound on these capacities would keep the whole tail of the
chord in a compact piece of the trace, away from `∞`. -/
theorem capLife_tail_top {c d : Curve} (hc : IsChord half (pt 0) pole c)
    (hfirst : c.times pole = {1}) (hcd : IsDrivenCurve (cf c)) (hcL : capLife (cf c) = ⊤) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hd : IsChord half (pt 0) pole d) (hdf : d.times pole = {1})
    (hdd : IsDrivenCurve (cf d)) {f : SphereMap} {α b : ℝ} (hα : 0 < α)
    (hf : ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx (c.part 0 τ)) (α * w + b)))
    (hfp : f pole = pole) (hfc : ContinuousOn f (closure half)) (htail : c.part τ 1 = d.map f) :
    capLife (cf d) = ⊤ := by
  set T := capClock (cf c) (τ / (1 - τ)) with hTdef
  have hR0 : 0 ≤ τ / (1 - τ) := div_nonneg hτ0.le (by linarith)
  have hT : 0 ≤ T := hcd.capClock_nonneg hR0
  have hη := isLoewnerTrace_trR hcd hcL
  have hW := continuous_drvR hcd hcL
  have hW0 := drvR_zero hcd
  have hδH : ∀ u, 0 ≤ u → cf d u ∈ Hbar := fun u hu => (cf_props hd hdf).2.2.1 hu
  -- one piece of the trace for both readings of the chart
  have hboth : ∀ A, 0 ≤ A → ∃ u, 0 ≤ u ∧
      invExt (Kx (c.part 0 τ)) '' ((fun z => (α : ℂ) * z + b) '' (cf d '' Icc 0 A)) =
        trR (cf c) '' Icc T (T + u) ∧
      extendFrom H (fwdMapInv (drvR (cf c)) T) ''
        ((fun z => (α : ℂ) * z + (b - drvR (cf c) T : ℝ)) '' (cf d '' Icc 0 A)) =
        trR (cf c) '' Icc T (T + u) := by
    intro A hA
    obtain ⟨u, hu, h⟩ := tail_image hc hfirst hcd hcL hτ0 hτ1 hd hdf hf hfp hfc htail hA
    refine ⟨u, hu, h, ?_⟩
    rw [← h, image_image, image_image, image_image, image_image]
    refine image_congr fun v hv => ?_
    have hm : (α : ℂ) * cf d v + b ∈ Hbar := by
      show 0 ≤ ((α : ℂ) * cf d v + b).im
      rw [im_aff]
      exact mul_nonneg hα.le (hδH v hv.1)
    rw [invExt_Kx_eq hc hfirst hcd hcL hτ0 hτ1 hm]
    congr 1
    push_cast
    ring
  have hβ : b - drvR (cf c) T = 0 := shift_eq_zero_of_tail hη hW hW0 hT hdd hδH hα
    fun A hA => by
      obtain ⟨u, hu, -, h⟩ := hboth A hA
      exact ⟨u, hu, h⟩
  -- the scaled capacities are the lengths of the pieces
  set ζ := dilC α⁻¹ (cf d) with hζdef
  have hζ : IsDrivenCurve ζ := isDrivenCurve_dilC hdd (inv_pos.2 hα)
  have hcap : ∀ A, 0 ≤ A → ∃ u, 0 ≤ u ∧ capClock ζ A = u ∧
      invExt (Kx (c.part 0 τ)) '' ((fun z => (α : ℂ) * z + b) '' (cf d '' Icc 0 A)) =
        trR (cf c) '' Icc T (T + u) := by
    intro A hA
    obtain ⟨u, hu, h1, hAu⟩ := hboth A hA
    refine ⟨u, hu, ?_, h1⟩
    set V := shiftDrive (drvR (cf c)) T with hVdef
    have hV : Continuous V := QuantumZipper.RS.continuous_shiftDrive hW T
    have e0 : (fun z : ℂ => (α : ℂ) * z + ((b - drvR (cf c) T : ℝ) : ℂ)) =
        fun z => (α : ℂ) * z := by
      funext z
      rw [hβ]
      simp
    rw [e0, image_shift_tip hη hW hW0 hT hu, ← dilC_inv_image hα] at hAu
    have hBc : IsClosed (ζ '' Icc 0 A) :=
      (isCompact_Icc.image_of_continuousOn (hζ.continuousOn.mono Icc_subset_Ici_self)).isClosed
    have hBH : ζ '' Icc 0 A ⊆ Hbar := by
      rintro _ ⟨v, hv, rfl⟩
      show 0 ≤ (dilC α⁻¹ (cf d) v).im
      simp only [dilC, inv_inv, Complex.im_ofReal_mul]
      exact mul_nonneg hα.le (hδH v hv.1)
    have hτH : loewnerTip V '' Icc 0 u ⊆ Hbar := by
      rintro _ ⟨v, hv, rfl⟩
      exact (hη.extendFrom_shift_tip hW hW0 hT hv.1).1
    have hinter : loewnerTip V '' Icc 0 u ∩ H = ζ '' Icc 0 A ∩ H :=
      Subset.antisymm (inter_H_subset_of_image hη hW hW0 hT hBH hAu.symm.subset)
        (inter_H_subset_of_image hη hW hW0 hT hτH hAu.subset)
    have hfill : fwdHull V u = fillH (ζ '' Icc 0 A) := by
      rw [hη.fwdHull_shift_eq hW hW0 hT hu]
      exact fillH_eq_of_inter_H hBc hinter
    show ConformalImage.hcapSet (fillH (ζ '' Icc 0 A)) / 2 = u
    rw [← hfill, InteractingSLE.ZhanGT4.A1Ref.hcapSet_fwdHull hV hu]
    ring
  -- a bounded lifetime keeps the tail in a compact piece of the trace
  by_contra hne
  have hlt : capLife ζ < ⊤ := by
    rw [hζdef, capLife_dilC_inv hdd hα]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hne)
  set U := (capLife ζ).toReal with hUdef
  have hule : ∀ A, 0 ≤ A → capClock ζ A ≤ U := by
    intro A hA
    have h1 : ENNReal.ofReal (capClock ζ A) ≤ capLife ζ := by
      rw [capLife_eq_iSup]
      refine le_iSup_of_le ⌈A⌉₊ (ENNReal.ofReal_le_ofReal ?_)
      exact hζ.strictMonoOn_capClock.monotoneOn (mem_Ici.2 hA)
        (mem_Ici.2 (Nat.cast_nonneg (⌈A⌉₊))) (Nat.le_ceil A)
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).1 h1
  set Kc : Set Sph := pt '' (trR (cf c) '' Icc T (T + U)) with hKc
  have hKcc : IsCompact Kc :=
    (isCompact_Icc.image_of_continuousOn (hη.2.1.mono fun s hs => mem_Ici.2 (hT.trans hs.1))).image
      OnePoint.continuous_coe
  have hin : ∀ s ∈ Ico (0 : ℝ) 1, f (d.run s) ∈ Kc := by
    intro s hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    set A := s / (1 - s) with hAdef
    have hA : 0 ≤ A := div_nonneg hs.1 h1s.le
    obtain ⟨u, hu, hcu, h⟩ := hcap A hA
    have himg := image_restart hf hd hdf hA
    rw [h] at himg
    have hsA : A / (1 + A) = s := by
      rw [hAdef]
      field_simp
      ring
    have hmem : f (d.run s) ∈ (fun s => f (d.run s)) '' Icc 0 (A / (1 + A)) :=
      ⟨s, ⟨hs.1, hsA.ge⟩, rfl⟩
    rw [← himg] at hmem
    have huU : u ≤ U := hcu ▸ hule A hA
    exact image_mono (image_mono (Icc_subset_Icc_right (by linarith))) hmem
  have hcont : ContinuousWithinAt (fun s => f (d.run s)) (Ico 0 1) 1 := by
    have h1 : ContinuousAt d.run 1 := (N17_2Window.continuous_run d).continuousAt
    have h2 : ContinuousWithinAt f (closure half) (d.run 1) :=
      hfc _ (hd.2.2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    exact h2.comp h1.continuousWithinAt fun s hs => hd.2.2 ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have hpole := hcont.mem_closure_image h1
  have hsub : closure ((fun s => f (d.run s)) '' Ico 0 1) ⊆ Kc :=
    closure_minimal (image_subset_iff.2 fun s hs => hin s hs) hKcc.isClosed
  have hp : f (d.run 1) = pole := by
    rw [show d.run 1 = pole from hd.2.1, hfp]
  obtain ⟨z, -, hz⟩ := hsub hpole
  rw [hp] at hz
  exact OnePoint.coe_ne_infty z hz

end Tail

/-! ### A kernel null along a null joint event -/

/-- If the pair `(F, G)` almost surely avoids a measurable set, then almost every law of the
conditioning relation gives the sections of that set no mass. -/
theorem conditional_null {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {R : X → Measure Y → Prop} (hC : Conditional P F G R) {S : Set (X × Y)}
    (hS : MeasurableSet S) (h : ∀ᵐ ω ∂P, (F ω, G ω) ∉ S) :
    ∀ᵐ x ∂P.map F, ∃ ν, R x ν ∧ ν (Prod.mk x ⁻¹' S) = 0 := by
  obtain ⟨K, hG, hR⟩ := hC
  obtain ⟨κ, hκ, hκK, hlaw⟩ := map_pair_eq_compProd hG
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hG.1.prodMk hG.2.1
  have h0 : P.map (fun ω => (F ω, G ω)) S = 0 := by
    rw [Measure.map_apply_of_aemeasurable hFG hS]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
    exact not_not.2 hω
  rw [hlaw, Measure.compProd_apply hS, lintegral_eq_zero_iff'
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hS).aemeasurable] at h0
  filter_upwards [h0, hκK, hR] with x h1 h2 h3
  refine ⟨K x, h3, ?_⟩
  rw [← h2]
  exact h1

/-! ### From the adjacent start to every start -/

/-- `CutAt` for the clock-level stops on good chords. -/
theorem cutAt_clockStop {E' : Set Curve} (hE : ∀ c ∈ E', Good c) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    CutAt (clockStop ℓ) E' := by
  intro c hc hlive
  obtain ⟨hch, -, hf⟩ := hE c hc
  have hL : 0 < Lc c := Lc_pos_of_ne (by
    rw [show c.start = pt 0 from hch.1, show c.finish = pole from hch.2.1]
    exact OnePoint.coe_ne_infty 0)
  have hhit : ℓ ≤ Lc c := hlive.1
  have hℓL : ℓ < Lc c := by
    refine lt_of_le_of_ne hhit fun h => hlive.2 ?_
    rw [clockStop_cut hhit, h, div_self hL.ne', part_zero_one]
  have hτ0 : 0 < ℓ / Lc c := div_pos hℓ hL
  have hτ1 : ℓ / Lc c < 1 := (div_lt_one hL).2 hℓL
  refine ⟨ℓ / Lc c, ⟨hτ0, hτ1⟩, clockStop_cut hhit, hL, ?_⟩
  rw [show c.run 1 = pole from hch.2.1]
  exact run_ne_pole_of hf ⟨hτ0.le, hτ1⟩

/-- **The restart at a clock-level stop of the adjacent law.** Almost surely on the live event,
either the restarted law starts at a positive mark and gives an infinite lifetime almost surely,
or the cut ends on the real line. -/
theorem ae_tip_real_or {G : ℝ → Measure Curve} (hR0 : RestartU (G 0) (MarkQ G 0))
    (hgd : ∀ y, 0 ≤ y → ∀ᵐ d ∂G y, Good d ∧ IsDrivenCurve (cf d))
    (hL0 : ∀ᵐ c ∂G 0, capLife (cf c) = ⊤) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᵐ c ∂G 0, c ∈ (clockStop ℓ).live →
      (∃ v, 0 < v ∧ ∀ᵐ d ∂G v, capLife (cf d) = ⊤) ∨
        ((clockStop ℓ).cut c).finish ∈ range realPt := by
  have := hR0.1
  obtain ⟨E', hE'm, hE'0, hE'g⟩ := exists_measurable_ae ((hgd 0 le_rfl).and hL0)
  have hE'ae : ∀ᵐ c ∂G 0, c ∈ E' := mem_ae_iff.2 hE'0
  have hV := clockStop_valid hℓ
  have hlivem : MeasurableSet (clockStop ℓ).live := measurableSet_liveR hV
  have hcut : CutAt (clockStop ℓ) E' := cutAt_clockStop (fun c hc => (hE'g c hc).1.1) hℓ
  set Sb : Set (Curve × Curve) :=
    (N1_1J.joinC ⁻¹' E'ᶜ) ∪ (goodPairs (clockStop ℓ) E')ᶜ with hSb
  have hSbm : MeasurableSet Sb :=
    (N1_1J.measurable_joinC hE'm.compl).union (measurableSet_goodPairs hV hE'm).compl
  have hae : ∀ᵐ c ∂(G 0).restrict (clockStop ℓ).live,
      ((clockStop ℓ).cut c, (clockStop ℓ).tail c) ∉ Sb := by
    filter_upwards [ae_restrict_of_ae hE'ae, ae_restrict_mem hlivem] with c hc hlive
    obtain ⟨hgp, hj⟩ := mem_goodPairs hcut hc hlive
    rintro (h | h)
    · exact h (show N1_1J.joinC _ ∈ E' by rw [hj]; exact hc)
    · exact h hgp
  have hnull := conditional_null (hR0.2.2 _ hV) hSbm hae
  have hc' := ae_of_ae_map hV.2.1.aemeasurable hnull
  rw [ae_restrict_iff' hlivem] at hc'
  filter_upwards [hc'] with c hc hlive
  obtain ⟨ν, ⟨U, f, ν', hU, hf, ⟨v, ⟨hv0, hfv, -⟩, rfl⟩, hlaw⟩, hν0⟩ := hc hlive
  rcases hv0.lt_or_eq with hv | hv
  · refine Or.inl ⟨v, hv, ?_⟩
    set a := (clockStop ℓ).cut c with ha_def
    have hsec : MeasurableSet (Prod.mk a ⁻¹' Sb) := measurable_prodMk_left hSbm
    rw [← hlaw.2, Measure.map_apply_of_aemeasurable hlaw.1 hsec] at hν0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν0, hgd v hv.le] with d hd hdg
    have hd' : (a, d.map f) ∉ Sb := hd
    simp only [hSb, mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hd'
    obtain ⟨-, hgp⟩ := hd'
    set c' := N1_1J.joinC (a, d.map f) with hc'def
    obtain ⟨hcE', hlive', hcut', htail⟩ := goodPairs_spec hcut hgp
    obtain ⟨τ, hτ, hcτ, hL, -⟩ := hcut c' hcE' hlive'
    have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
    have ha : a = c'.part 0 τ := hcut'.symm.trans hcτ
    have htail' : c'.part τ 1 = d.map f := by
      rw [← after_part c' hτI hL, ← hcτ]
      exact htail
    obtain ⟨⟨hgc, hcd⟩, hcL⟩ := hE'g c' hcE'
    rw [ha] at hU hf
    obtain ⟨α, b, hα, hfab⟩ := (pre_part hgc.1 hgc.2.2 hτ.1.le hτ.2).chart hU hf
    exact capLife_tail_top hgc.1 hgc.2.2 hcd hcL hτ.1 hτ.2 hdg.1.1 hdg.1.2.2 hdg.2 hα hfab
      hf.2.2 hf.1.2 htail'
  · refine Or.inr ⟨sSup (insert 0 (((clockStop ℓ).cut c).realTrace ∩ Ici 0)), ?_⟩
    rw [← hfv, ← hf.2.1, ← hv]
    simp only [realPt, Complex.ofReal_zero]

/-- The infinite lifetime passes along a dilation of the law. -/
theorem ae_capLife_top_map {ν ν' : Measure Curve} {a : ℝ} (ha : 0 < a)
    (hdil : inChart (dilation a) ν = ν') (hgd : ∀ᵐ c ∂ν, Good c ∧ IsDrivenCurve (cf c))
    (hgd' : ∀ᵐ c ∂ν', IsDrivenCurve (cf c)) (hL : ∀ᵐ c ∂ν, capLife (cf c) = ⊤) :
    ∀ᵐ c ∂ν', capLife (cf c) = ⊤ := by
  obtain ⟨E, hEm, hE0, hEg⟩ := exists_measurable_ae hgd'
  set Z : Set Curve := Subtype.val '' {c : E | capLife (cf c.1) = ⊤} with hZdef
  have hZm : MeasurableSet Z :=
    MeasurableSet.subtype_image hEm (measurable_capLife_sub hEg (measurableSet_singleton ⊤))
  have hmap : AEMeasurable (fun c : Curve => c.map (dilation a)) ν :=
    N17_2Chart.aemeasurable_map isCompact_univ (continuous_dilation' ha.ne').continuousOn
      (Eventually.of_forall fun c => subset_univ _)
  have e : inChart (dilation a) ν = ν.map (fun c : Curve => c.map (dilation a)) := rfl
  have hE' : ∀ᵐ c ∂ν, c.map (dilation a) ∈ E := by
    have h : ∀ᵐ c ∂ν.map (fun c : Curve => c.map (dilation a)), c ∈ E := by
      rw [← e, hdil]
      exact mem_ae_iff.2 hE0
    exact ae_of_ae_map hmap h
  have h1 : ∀ᵐ c ∂ν, c.map (dilation a) ∈ Z := by
    filter_upwards [hE', hgd, hL] with c hc hg hl
    refine ⟨⟨_, hc⟩, ?_, rfl⟩
    show capLife (cf (c.map (dilation a))) = ⊤
    rw [capLife_map_dilation hg.1 hg.2 ha (hEg _ hc), hl]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h2 : ∀ᵐ c ∂ν', c ∈ Z := by
    rw [← hdil, e]
    exact (ae_map_iff hmap hZm).2 h1
  filter_upwards [h2] with c ⟨c', hc', hcc'⟩
  rw [← hcc']
  exact hc'

/-- **A good chord does not run on the real line.** A good chord whose points at the rational
clock levels are all real would have a real trace of positive length. -/
theorem not_tips_real {c : Curve} (hc : Good c) :
    ¬ ∀ ℓ : ℚ, 0 < (ℓ : ℝ) → (ℓ : ℝ) < Lc c → c.run ((ℓ : ℝ) / Lc c) ∈ range realPt := by
  intro h
  obtain ⟨hch, hn, hf⟩ := hc
  have hL : 0 < Lc c := Lc_pos_of_ne (by
    rw [show c.start = pt 0 from hch.1, show c.finish = pole from hch.2.1]
    exact OnePoint.coe_ne_infty 0)
  obtain ⟨hcont, h0, -, -⟩ := cf_props hch hf
  -- the chord read at the clock level `ℓ`
  set g : ℝ → ℝ := fun ℓ => (ℓ / Lc c) / (1 - ℓ / Lc c) with hgdef
  have hcf : ∀ τ : ℝ, τ < 1 → cf c (τ / (1 - τ)) = value (c.run τ) := by
    intro τ hτ
    have h1 : 0 < 1 - τ := by linarith
    have e : τ / (1 - τ) / (1 + τ / (1 - τ)) = τ := by
      field_simp
      ring
    simp only [cf, e]
  have hreal : ∀ ℓ : ℚ, 0 < (ℓ : ℝ) → (ℓ : ℝ) < Lc c → (cf c (g ℓ)).im = 0 := by
    intro ℓ hℓ hℓL
    obtain ⟨r, hr⟩ := h ℓ hℓ hℓL
    rw [hgdef, hcf _ ((div_lt_one hL).2 hℓL), ← hr]
    exact Complex.ofReal_im r
  -- by density, every point of the chord is real
  have hcontg : ContinuousOn (fun ℓ => (cf c (g ℓ)).im) (Ioo 0 (Lc c)) := by
    refine Complex.continuous_im.comp_continuousOn (hcont.comp ?_ fun ℓ hℓ => ?_)
    · refine ContinuousOn.div (continuousOn_id.div_const _)
        (continuousOn_const.sub (continuousOn_id.div_const _)) fun ℓ hℓ => ?_
      have : ℓ / Lc c < 1 := (div_lt_one hL).2 hℓ.2
      linarith
    · have h1 : ℓ / Lc c < 1 := (div_lt_one hL).2 hℓ.2
      exact mem_Ici.2 (div_nonneg (div_nonneg hℓ.1.le hL.le) (by linarith))
  have hall : ∀ ℓ ∈ Ioo 0 (Lc c), (cf c (g ℓ)).im = 0 := by
    intro ℓ hℓ
    have hcl : ℓ ∈ closure (Ioo 0 (Lc c) ∩ range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo hℓ
    have hm := ((hcontg ℓ hℓ).mono inter_subset_left).mem_closure_image hcl
    have hsub : (fun ℓ => (cf c (g ℓ)).im) '' (Ioo 0 (Lc c) ∩ range ((↑) : ℚ → ℝ)) ⊆ {0} := by
      rintro _ ⟨_, ⟨hq, ⟨q, rfl⟩⟩, rfl⟩
      exact hreal q hq.1 hq.2
    have := closure_mono hsub hm
    rwa [closure_singleton] at this
  have hallu : ∀ u, 0 ≤ u → (cf c u).im = 0 := by
    intro u hu
    rcases hu.lt_or_eq with hu | hu
    · have h1 : 0 < 1 + u := by linarith
      have hmem : Lc c * u / (1 + u) ∈ Ioo 0 (Lc c) :=
        ⟨by positivity, (div_lt_iff₀ h1).2 (by nlinarith)⟩
      have e : g (Lc c * u / (1 + u)) = u := by
        rw [hgdef]
        field_simp
        ring
      rw [← e]
      exact hall _ hmem
    · rw [← hu, h0]
      rfl
  -- the real trace contains an interval
  obtain ⟨u₁, hu₁, hne⟩ := cf_nonconst hch hf (r := 0) (t := 1) le_rfl zero_lt_one
  rw [h0] at hne
  set R := (fun u => (cf c u).re) '' Ici 0 with hRdef
  have hRc : IsPreconnected R :=
    isPreconnected_Ici.image _ (Complex.continuous_re.comp_continuousOn hcont)
  have h0R : (0 : ℝ) ∈ R := ⟨0, mem_Ici.2 le_rfl, by simp [h0]⟩
  have h1R : (cf c u₁).re ∈ R := ⟨u₁, mem_Ici.2 hu₁.1, rfl⟩
  have hre : (cf c u₁).re ≠ 0 := fun h' => hne (Complex.ext (by simpa using h')
    (by simpa using hallu u₁ hu₁.1))
  have hRt : R ⊆ c.realTrace := by
    rintro _ ⟨u, hu, rfl⟩
    have hz : cf c u = ((cf c u).re : ℂ) := Complex.ext (by simp) (by simp [hallu u hu])
    have hs := stretch_mem (mem_Ici.1 hu)
    show realPt (cf c u).re ∈ c.trace
    have e : realPt (cf c u).re = c.run (u / (1 + u)) := by
      rw [← pt_value_run hf hs]
      show pt (((cf c u).re : ℝ) : ℂ) = pt (cf c u)
      rw [← hz]
    rw [e]
    exact ⟨u / (1 + u), ⟨hs.1, hs.2.le⟩, rfl⟩
  have hpos : 0 < volume (uIcc 0 (cf c u₁).re) := by
    rw [Real.volume_interval]
    exact ENNReal.ofReal_pos.2 (abs_pos.2 (sub_ne_zero.2 hre))
  have hsub := ((isPreconnected_iff_ordConnected.1 hRc).uIcc_subset h0R h1R).trans hRt
  exact absurd (measure_mono_null hsub hn) hpos.ne'

/-- **Item 4b: the good chords of the family.** For a family that the dilations move along its
marks and that restarts with its own laws, almost every chord of every law is good, driven and
of infinite capacity lifetime. -/
theorem ae_goodD_family {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x)) :
    ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, GoodD c := by
  have hgd : ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, Good c ∧ IsDrivenCurve (cf c) := fun y hy => by
    filter_upwards [ae_driven_family' (fun x hx => ⟨MarkQ G x, hR x hx,
      fun c f ν hq => by
        obtain ⟨v, ⟨hv, -⟩, hν⟩ := hq
        exact ⟨v, hv, hν⟩⟩) hy] with c hc
    exact ⟨hc.1, hc.2.2⟩
  have hL0 : ∀ᵐ c ∂G 0, capLife (cf c) = ⊤ := by
    have := (hR 0 le_rfl).1
    refine ae_capLife_top_of_dil (fun a ha => ?_) (hgd 0 le_rfl)
    rw [hdil 0 le_rfl a ha, mul_zero]
  have hpos : ∀ y, 0 < y → ∀ᵐ c ∂G y, capLife (cf c) = ⊤ := by
    by_contra hne
    obtain ⟨y, hy, hny⟩ : ∃ y, 0 < y ∧ ¬ ∀ᵐ c ∂G y, capLife (cf c) = ⊤ := by
      by_contra h'
      exact hne fun y hy => by_contra fun h'' => h' ⟨y, hy, h''⟩
    have hnone : ∀ v, 0 < v → ¬ ∀ᵐ d ∂G v, capLife (cf d) = ⊤ := fun v hv hv' => hny (by
      refine ae_capLife_top_map (div_pos hy hv) ?_ (hgd v hv.le)
        ((hgd y hy.le).mono fun c h => h.2) hv'
      rw [hdil v hv.le _ (div_pos hy hv), div_mul_cancel₀ _ hv.ne'])
    have hall : ∀ᵐ c ∂G 0, ∀ ℓ : ℚ, 0 < (ℓ : ℝ) → c ∈ (clockStop ℓ).live →
        ((clockStop ℓ).cut c).finish ∈ range realPt := by
      rw [ae_all_iff]
      intro ℓ
      by_cases hℓ : 0 < (ℓ : ℝ)
      · filter_upwards [ae_tip_real_or (hR 0 le_rfl) hgd hL0 hℓ] with c hc _ hl
        rcases hc hl with ⟨v, hv, h⟩ | h
        · exact absurd h (hnone v hv)
        · exact h
      · exact Eventually.of_forall fun c h => absurd h hℓ
    have := (hR 0 le_rfl).1
    have hF : ∀ᵐ c ∂G 0, c ∈ (∅ : Set Curve) := by
      filter_upwards [hall, hgd 0 le_rfl] with c hc hg
      refine absurd (fun ℓ hℓ hℓL => ?_) (not_tips_real hg.1)
      have hhit : (ℓ : ℝ) ≤ Lc c := hℓL.le
      have hlive : c ∈ (clockStop ℓ).live := by
        refine ⟨hhit, fun h => ?_⟩
        rw [clockStop_cut hhit] at h
        have := congrArg Lc h
        have hL : 0 < Lc c := (hℓ.trans hℓL)
        rw [Lc_part c ⟨(div_pos hℓ hL).le, (div_le_one hL).2 hhit⟩, div_mul_cancel₀ _ hL.ne']
          at this
        exact absurd this hℓL.ne
      have := hc ℓ hℓ hlive
      rwa [clockStop_cut hhit, N1_1J.part_finish] at this
    have h0 := ae_iff.1 hF
    have e : {c : Curve | ¬c ∈ (∅ : Set Curve)} = univ := by
      ext c
      simp
    rw [e, measure_univ] at h0
    exact one_ne_zero h0
  intro y hy
  have hL : ∀ᵐ c ∂G y, capLife (cf c) = ⊤ := by
    rcases hy.lt_or_eq with hy | hy
    · exact hpos y hy
    · rw [← hy]
      exact hL0
  filter_upwards [hgd y hy, hL] with c hc hl
  exact ⟨hc.1, hc.2, hl⟩

/-! ### The Lévy step for the family -/

/-- One envelope for the s-clock that gives both the first passages and the envelope values. -/
theorem exists_sclk_stop_both {E : Set Curve} (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c)
    (x : ℝ) :
    ∃ Ψ : ℚ → Curve → ℝ≥0∞, (∀ ℓ, (passStop (envL Ψ) ℓ).Valid) ∧
      (∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u})) ∧
      ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = sclk E x c v := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_prefix_clock_on hE
    (measurable_sclk_cut hE (fun c hc => (hg c hc).2.1) x)
    (fun r hr c hc c' hc' hrc hrc' h => sclk_of_part hc hc' (hg c hc) (hg c' hc')
      ⟨div_nonneg hr (Lc_nonneg c), (div_le_one (hg c hc).1.Lc_pos).2 hrc⟩
      ⟨div_nonneg hr (Lc_nonneg c'), (div_le_one (hg c' hc').1.Lc_pos).2 hrc'⟩ h)
  refine ⟨Ψ, passStop_envL_valid hΨm, fun c hc ℓ => ?_, fun c hc v hv => ?_⟩
  · exact passT_envL_eq (hg c hc).1.Lc_pos (hΨ c hc) (sclk_mono (hg c hc).2.1)
      (fun u hu hu0 => sclk_leftCont (hg c hc) hu hu0) ℓ
  · exact envL_part_of (hg c hc).1.Lc_pos (hΨ c hc) (sclk_mono (hg c hc).2.1)
      (fun u hu hu0 => sclk_leftCont (hg c hc) hu hu0) hv

/-- **The log-gap of the family is a Lévy process in martingale form**, from the dilations and
the restart of the family alone: the good sets come from `ae_goodD_family` and the good s-clock
from `exists_clockSet_ae`. -/
theorem levy_family {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x)) {x : ℝ} (hx : 0 < x) :
    ∃ E E' : Set Curve, MeasurableSet E ∧ (∀ c ∈ E, GoodD c) ∧ (∀ᵐ c ∂G x, c ∈ E) ∧
      MeasurableSet E' ∧ (∀ᵐ c ∂G x, c ∈ E') ∧ E' ⊆ E ∧ (∀ c ∈ E', ClockOK E x c) ∧
      ∃ hm : ∀ t, Measurable (procY E E' x t), (∀ c, Continuous fun s => procY E E' x s c) ∧
        (∀ c, procY E E' x 0 c = 0) ∧ ∃ m σ : ℝ, 0 ≤ σ ∧
          Martingale (fun s c => procY E E' x s c - m * s) (ContinuousLevy.filt hm) (G x) ∧
          Martingale (fun s c => (procY E E' x s c - m * s) ^ 2 - σ ^ 2 * s)
            (ContinuousLevy.filt hm) (G x) := by
  have hgood := ae_goodD_family hdil hR
  have hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y) := fun y hy => (hR y hy).1
  obtain ⟨E, hEm, hE0, hEg⟩ := exists_measurable_ae (hgood x hx.le)
  have hEx : ∀ᵐ c ∂G x, c ∈ E := mem_ae_iff.2 hE0
  obtain ⟨E', hE'm, hE'x, hE'E, hE'C⟩ :=
    exists_clockSet_ae hx hprob (hdil x hx.le) hgood (hR x hx.le) hEm hEg hEx
  obtain ⟨Ψ, hΨv, hΨ, henv⟩ := exists_sclk_stop_both hEm hEg x
  exact ⟨E, E', hEm, hEg, hEx, hE'm, hE'x, hE'E, hE'C, levy_logGap hx hprob (hdil x hx.le) hgood
    (hR x hx.le) hEm hEg hEx hΨv hΨ henv hE'm hE'x hE'E hE'C⟩

end IGBlueprint.Lib.N1_1
