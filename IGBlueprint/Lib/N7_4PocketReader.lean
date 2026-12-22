import IGBlueprint.Lib.N7_4SideKernel
import IGBlueprint.Lib.N7_4DilationInvariance
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N4_6CompactInverse
import IGBlueprint.Lib.N1_1RestartJoin
import LQGMetric.Field.StandardBorelRange

/-!
# Node 7.4: reading the field of a pocket from a curve

* `gff_pullAdd_affine_shift`: the affine pullback of a Gaussian free field with boundary data,
  shifted by a constant, is the field of any word with the transported boundary data.
* `chartInv`, `affFactorCode`: a Borel inverse of all closed charts, and the affine factor
  between two charts which differ by an affine map.
* `exists_measurable_inPocket`: a jointly Borel reader of the field of the incident pocket.
* `afterUpWordCode`, `afterUpKernel`: the word and the field law of the profile left by an upward
  walk, as Borel functions of the curve.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Joint measurability and exact GFF law under affine pullback + constant shift -/

/-- Totalized affine upper-half-plane automorphism `z ↦ a * z + c` (`a > 0`), defaulting to `id`. -/
def affMap (a c : ℝ) (z : ℂ) : ℂ :=
  if 0 < a then (a : ℂ) * z + (c : ℂ) else z

/-- Inverse of `affMap a c`. -/
def affInv (a c : ℝ) (w : ℂ) : ℂ :=
  if 0 < a then (w - (c : ℂ)) / (a : ℂ) else w

theorem measurable_pullAdd_affine :
    Measurable fun p : (ℝ × ℝ) × HField => pullAdd hWin (affMap p.1.1 p.1.2) (fun _ => 0) p.2 := by
  refine N4_6FieldRandom.measurable_pullAdd_family (U := hWin) (V := hWin)
    (F := fun q : ℝ × ℝ => affMap q.1 q.2) (G := fun q : ℝ × ℝ => affInv q.1 q.2)
    (b := fun _ _ => 0) ?_ ?_ ?_ (fun _ => continuousOn_const) ?_ ?_ ?_ measurable_const
  · intro q; unfold affMap; split_ifs
    · exact ((differentiable_const _).mul differentiable_id |>.add (differentiable_const _)).differentiableOn
    · exact differentiable_id.differentiableOn
  · intro q z₁ _ z₂ _ heq; unfold affMap at heq; split_ifs at heq with hq
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hq.ne') (add_right_cancel heq)
    · exact heq
  · intro q z hz; unfold affMap; split_ifs with hq
    · show 0 < ((q.1 : ℂ) * z + (q.2 : ℂ)).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact mul_pos hq hz
    · exact hz
  · intro q z _; unfold affMap affInv; split_ifs with hq
    · rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hq.ne')]
    · rfl
  · intro z
    by_cases hz : z ∈ H
    · have heq : {q : ℝ × ℝ | z ∈ affMap q.1 q.2 '' points hWin} = univ := by
        ext q; simp only [mem_setOf_eq, mem_univ, iff_true]
        refine ⟨affInv q.1 q.2 z, ?_, ?_⟩
        · unfold affInv; split_ifs with hq
          · show 0 < ((z - (q.2 : ℂ)) / (q.1 : ℂ)).im
            rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
            exact div_pos hz hq
          · exact hz
        · unfold affMap affInv; split_ifs with hq
          · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hq.ne'), sub_add_cancel]
          · rfl
      rw [heq]; exact MeasurableSet.univ
    · have heq : {q : ℝ × ℝ | z ∈ affMap q.1 q.2 '' points hWin} = ∅ := by
        ext q; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨w, hw, rfl⟩
        apply hz; unfold affMap; split_ifs with hq
        · show 0 < ((q.1 : ℂ) * w + (q.2 : ℂ)).im
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          exact mul_pos hq hw
        · exact hw
      rw [heq]; exact MeasurableSet.empty
  · intro z
    unfold affInv
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_const.sub (Complex.continuous_ofReal.measurable.comp measurable_snd)).div
        (Complex.continuous_ofReal.measurable.comp measurable_fst))
      measurable_const

/-- The centred process of a field with boundary data, on the law of the field. -/
theorem zbgff_map_of_isGFF {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → HField} {b : ℝ → ℝ} {S₀ : Set ℝ} {m₀ : ℂ → ℝ}
    (hGFF : InteractingSLE.IsGFFWithBoundaryData P X b S₀)
    (hm₀ : InteractingSLE.IsBoundedHarmonicExtension b S₀ m₀) :
    LQGMetric.IsZBGFFProcess hWin (N4_5J.offProc hWin m₀) (P.map X) := by
  have hZ := hGFF.2 m₀ hm₀
  have he : ∀ φ : HTest, N4_5J.offProc hWin m₀ φ = fun f : HField => f φ - ∫ z, m₀ z * φ z := fun φ => by
    funext f; rw [N4_5J.offProc, N7_1F.testIncl_self]
  have hm : ∀ φ : HTest, Measurable (N4_5J.offProc hWin m₀ φ) := fun φ => by
    rw [he φ]; exact (LQGMetric.measurable_distOn_apply φ).sub measurable_const
  have hmI : ∀ I : Finset HTest, Measurable fun f : HField =>
      I.restrict fun φ : HTest => N4_5J.offProc hWin m₀ φ f := fun I =>
    measurable_pi_iff.2 fun i => hm i.1
  refine ⟨hm, ⟨fun I => ⟨?_, ?_⟩⟩, fun φ => ?_, fun φ ψ => ?_⟩
  · exact (hmI I).aemeasurable
  · have h1 := (hZ.gaussian.hasGaussianLaw I).isGaussian_map
    have hfun : (fun f : HField => I.restrict fun φ : HTest => N4_5J.offProc hWin m₀ φ f) ∘ X =
        fun ω => I.restrict fun φ : HTest => X ω φ - ∫ z, m₀ z * φ z := by
      funext ω i
      exact congrFun (he i.1) (X ω)
    rw [Measure.map_map (hmI I) hGFF.1, hfun]
    exact h1
  · rw [integral_map hGFF.1.aemeasurable (hm φ).aestronglyMeasurable]
    simpa only [he] using hZ.centered φ
  · rw [covariance_map_fun (hm φ).aestronglyMeasurable (hm ψ).aestronglyMeasurable
      hGFF.1.aemeasurable]
    simpa only [he] using hZ.covariance_eq φ ψ

theorem aff_mem_H {a : ℝ} (ha : 0 < a) (c : ℝ) {z : ℂ} (hz : z ∈ H) :
    (a : ℂ) * z + (c : ℂ) ∈ H := by
  show 0 < ((a : ℂ) * z + (c : ℂ)).im
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos ha hz

theorem aff_inv_mem_H {a : ℝ} (ha : 0 < a) (c : ℝ) {w : ℂ} (hw : w ∈ H) :
    (w - (c : ℂ)) / (a : ℂ) ∈ H := by
  show 0 < ((w - (c : ℂ)) / (a : ℂ)).im
  rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact div_pos hw ha

theorem aff_inv_right {a : ℝ} (ha : 0 < a) (c : ℝ) (w : ℂ) :
    (a : ℂ) * ((w - (c : ℂ)) / (a : ℂ)) + (c : ℂ) = w := by
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ha.ne'), sub_add_cancel]

/-- For fixed parameters the affine pullback is measurable. -/
theorem measurable_pullAdd_aff {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Measurable fun f : HField =>
      pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (c : ℂ)) (fun _ => 0) f := by
  have h : Measurable fun f : HField => pullAdd hWin (affMap a c) (fun _ => 0) f :=
    measurable_pullAdd_affine.comp
      ((measurable_const (a := ((a, c) : ℝ × ℝ))).prodMk measurable_id)
  have he : affMap a c = fun z : ℂ => (a : ℂ) * z + (c : ℂ) := by
    funext z; simp only [affMap, if_pos ha]
  rwa [he] at h

/-- **Exact affine + shift GFF law**: if `X` is a GFF with boundary data `b` off a finite set
`S₀` admitting a bounded harmonic extension, and `w'.heights k` agrees with
`x ↦ b (a * x + c) + d` (`a > 0`) off a finite set containing `w'.marks`, then pulling `X` back
through `z ↦ a * z + c` and shifting by `d` gives a field with law `w'.field k`. -/
theorem gff_pullAdd_affine_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → HField} {b : ℝ → ℝ} {S₀ : Set ℝ} {m₀ : ℂ → ℝ}
    (hS₀ : S₀.Finite) (hGFF : InteractingSLE.IsGFFWithBoundaryData P X b S₀)
    (hm₀ : InteractingSLE.IsBoundedHarmonicExtension b S₀ m₀)
    {a c d k : ℝ} (ha : 0 < a) {w' : Word} {S : Set ℝ}
    (hS : S.Finite) (hSm : w'.marks ⊆ S)
    (hbd : ∀ x ∉ S, w'.heights k x = b (a * x + c) + d) :
    P.map (fun ω => shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (c : ℂ)) (fun _ => 0) (X ω)) d) =
      w'.field k := by
  let ψ : ℂ → ℂ := fun z => (a : ℂ) * z + (c : ℂ)
  have hψ_mem : ∀ {z : ℂ}, z ∈ H → ψ z ∈ H := fun {z} hz => aff_mem_H ha c hz
  have hψ_maps : MapsTo ψ H H := fun _ hz => hψ_mem hz
  have hψ_diff : DifferentiableOn ℂ ψ H :=
    (((differentiable_const _).mul differentiable_id).add (differentiable_const _)).differentiableOn
  have hψ_inj : InjOn ψ H := fun z₁ _ z₂ _ h =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (add_right_cancel h)
  have hψ_img : ψ '' H = H :=
    Subset.antisymm (image_subset_iff.2 fun _ hz => hψ_mem hz) fun w hw =>
      ⟨(w - (c : ℂ)) / (a : ℂ), aff_inv_mem_H ha c hw, aff_inv_right ha c w⟩
  let cψ := N4_5J.pchart ψ (fun _ => 0)
  have hcψ_conf : cψ.IsConformal := N4_5J.isConformal_pchart hψ_diff hψ_maps hψ_inj
  have hcψ_dom : (cψ.dom : Set ℂ) = H := by rw [hcψ_conf.coe_dom]; exact hψ_img
  let pullψ : HField → HField := pullAdd hWin ψ (fun _ => 0)
  have hpull_m : Measurable pullψ := measurable_pullAdd_aff ha c
  have hG_map : LQGMetric.IsZBGFFProcess hWin (N4_5J.offProc hWin m₀) (P.map X) :=
    zbgff_map_of_isGFF hGFF hm₀
  have hdU : cψ.dom ≤ hWin := hcψ_conf.dom_le
  have hsplit : IsOpen ((hWin : Set ℂ) \ cψ.dom) := by
    have h0 : (hWin : Set ℂ) \ cψ.dom = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun z hz => hz.2 ?_
      rw [hcψ_dom]; exact hz.1
    rw [h0]; exact isOpen_empty
  have hP := N4_5J.zbgff_pull hcψ_conf hdU hsplit hG_map
  let S_pull : Set ℝ := (fun x : ℝ => a * x + c) ⁻¹' S₀
  have hSpull_fin : S_pull.Finite :=
    hS₀.preimage fun x₁ _ x₂ _ h => mul_left_cancel₀ ha.ne' (add_right_cancel h)
  have hb_pull : InteractingSLE.IsBoundedHarmonicExtension (fun x => b (a * x + c)) S_pull (fun z => m₀ (ψ z)) := by
    obtain ⟨hh, ⟨C₀, hC₀⟩, hlim⟩ := hm₀
    refine ⟨LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hh
      hψ_diff hψ_maps, ⟨C₀, fun z hz => hC₀ _ (hψ_mem hz)⟩, fun x hx => ?_⟩
    have htend : Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝[H] ((a * x + c : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun _ hz => hψ_mem hz⟩
      have he : ψ (x : ℂ) = ((a * x + c : ℝ) : ℂ) := by
        dsimp only [ψ]; push_cast; ring
      rw [← he]
      exact (((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact (hlim (a * x + c) hx).comp htend
  have hGFF_pull : InteractingSLE.IsGFFWithBoundaryData (P.map X) pullψ (fun x => b (a * x + c)) S_pull := by
    refine ⟨hpull_m, fun u₀ hu₀ => ?_⟩
    have he : EqOn u₀ (fun z => m₀ (ψ z)) H :=
      InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hSpull_fin hb_pull hu₀
    have key : ∀ (φ : HTest) (f : HField), pullψ f φ - ∫ z, u₀ z * φ z =
        N4_5J.offProc hWin m₀ (N4_5J.ztest hcψ_conf hWin φ) f := fun φ f => by
      have hpa := N4_5J.pull_apply (a := fun _ => (0 : ℝ)) hcψ_conf hψ_inj continuousOn_const hdU
        le_rfl 0 m₀ f φ
      have e0 : pullψ f = pullAdd hWin ψ (fun z => -(0 : ℝ) * (fun _ : ℂ => (0 : ℝ)) z) f :=
        congrArg (fun b : ℂ → ℝ => pullAdd hWin ψ b f) N7_1F.g_zero
      rw [e0, hpa, N7_1F.integral_congr_H he φ, N4_5J.pmean]
      simp only [zero_mul, sub_zero, add_sub_cancel_right]
    have e : (fun φ (f : HField) => pullψ f φ - ∫ z, u₀ z * φ z) =
        fun φ f => N4_5J.offProc hWin m₀ (N4_5J.ztest hcψ_conf hWin φ) f := funext fun φ => funext fun f => key φ f
    rw [e]; exact hP
  have hGFF_sh := gff_boundary_shift hGFF_pull d
  let S_tot : Set ℝ := S ∪ S_pull
  have hGFF_tot : InteractingSLE.IsGFFWithBoundaryData (P.map X) (fun f => shift (pullψ f) d)
      (fun x => b (a * x + c) + d) S_tot := by
    refine ⟨hGFF_sh.1, fun m hm => ?_⟩
    have hm₁ : InteractingSLE.IsBoundedHarmonicExtension (fun x => b (a * x + c) + d) S_pull (fun z => m₀ (ψ z) + d) := by
      obtain ⟨hh, ⟨C₀, hC₀⟩, hlim⟩ := hb_pull
      exact ⟨fun z hz => (hh z hz).add (InnerProductSpace.harmonicAt_const _),
        ⟨C₀ + |d|, fun z hz => (abs_add_le _ _).trans (add_le_add (hC₀ z hz) le_rfl)⟩,
        fun x hx => (hlim x hx).add_const d⟩
    have hm₁_tot : InteractingSLE.IsBoundedHarmonicExtension (fun x => b (a * x + c) + d) S_tot (fun z => m₀ (ψ z) + d) :=
      ⟨hm₁.1, hm₁.2.1, fun x hx => hm₁.2.2 x (fun hm' => hx (Or.inr hm'))⟩
    have heq : EqOn m (fun z => m₀ (ψ z) + d) H :=
      InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (hS.union hSpull_fin) hm₁_tot hm
    have hfun : (fun (φ : HTest) (f : HField) => shift (pullψ f) d φ - ∫ z, m z * φ z) =
        fun φ f => shift (pullψ f) d φ - ∫ z, (m₀ (ψ z) + d) * φ z := by
      funext φ f; rw [N7_1F.integral_congr_H heq φ]
    rw [hfun]; exact hGFF_sh.2 _ hm₁
  haveI : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hGFF.1.aemeasurable).2 inferInstance
  have hmap_eq : (P.map X).map (fun f => shift (pullψ f) d) = w'.field k :=
    N14_1.map_eq_word_field_of_boundary hGFF_tot k w' (hSm.trans subset_union_left)
      (fun x hx => hbd x (fun hxS => hx (Or.inl hxS)))
  have hsh_m : Measurable (fun f : HField => shift (pullψ f) d) :=
    (N14_1.measurable_shift_c d).comp hpull_m
  rwa [Measure.map_map hsh_m hGFF.1] at hmap_eq

/-! ### 2. A Borel inverse of all closed charts -/

/-- Explicit nonempty compact exhaustion of `H`: `K_n = {z : ℂ | 1/(n+2) ≤ z.im ∧ ‖z‖ ≤ n+2}`. -/
def exhaustH (n : ℕ) : Set ℂ :=
  {z : ℂ | 1 / ((n : ℝ) + 2) ≤ z.im ∧ ‖z‖ ≤ (n : ℝ) + 2}

theorem exhaustH_subset (n : ℕ) : exhaustH n ⊆ H := fun _ hz =>
  lt_of_lt_of_le (by positivity) hz.1

theorem exhaustH_compact (n : ℕ) : IsCompact (exhaustH n) := by
  refine (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 2)).of_isClosed_subset ?_ (fun z hz => by
    simpa [mem_closedBall_zero_iff] using hz.2)
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le continuous_norm continuous_const)

theorem I_mem_exhaustH (n : ℕ) : Complex.I ∈ exhaustH n := by
  refine ⟨?_, ?_⟩
  · simp only [Complex.I_im]; exact (div_le_one (by positivity)).2 (by linarith)
  · simp only [Complex.norm_I]; linarith

theorem mem_exhaustH_exists {z : ℂ} (hz : z ∈ H) : ∃ n : ℕ, z ∈ exhaustH n := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (show (0 : ℝ) < z.im from hz)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt ‖z‖
  refine ⟨max n₁ n₂, ?_, ?_⟩
  · have h1 : (1 : ℝ) / ((max n₁ n₂ : ℕ) + 2 : ℝ) ≤ 1 / ((n₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left n₁ n₂
        linarith)
    exact h1.trans hn₁.le
  · have : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
    linarith

/-- Restriction of a continuous chart `C(K, Sph)` to `exhaustH n`. -/
def restrictChartH (n : ℕ) (f : C(N42_1ChartRead.K, Sph)) : C(exhaustH n, Sph) :=
  ⟨fun z => f ⟨pt z.1, N1_1.pt_mem_cl (le_of_lt (exhaustH_subset n z.2))⟩,
   f.continuous.comp (Continuous.subtype_mk (OnePoint.continuous_coe.comp continuous_subtype_val) _)⟩

theorem continuous_restrictChartH (n : ℕ) : Continuous (restrictChartH n) := by
  haveI : CompactSpace (exhaustH n) := isCompact_iff_compactSpace.1 (exhaustH_compact n)
  let ι : C(exhaustH n, N42_1ChartRead.K) :=
    ⟨fun z => ⟨pt z.1, N1_1.pt_mem_cl (le_of_lt (exhaustH_subset n z.2))⟩,
     Continuous.subtype_mk (OnePoint.continuous_coe.comp continuous_subtype_val) _⟩
  exact ContinuousMap.continuous_precomp ι

theorem isClosed_mem_range_sph {X : Type*} [MetricSpace X] [CompactSpace X] :
    IsClosed {p : C(X, Sph) × Sph | p.2 ∈ range p.1} := by
  have h : IsClosed {q : (C(X, Sph) × Sph) × X | q.1.1 q.2 = q.1.2} :=
    isClosed_eq (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_fst.snd
  have he := isClosedMap_fst_of_compactSpace _ h
  convert he using 1
  ext p
  simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_range]

/-- A closed chart is injective on the open half-plane. -/
def ChartInjOnH (g : C(N42_1ChartRead.K, Sph)) : Prop :=
  ∀ (z₁ : ℂ) (hz₁ : z₁ ∈ H) (z₂ : ℂ) (hz₂ : z₂ ∈ H),
    g ⟨pt z₁, N1_1.pt_mem_cl (le_of_lt hz₁)⟩ = g ⟨pt z₂, N1_1.pt_mem_cl (le_of_lt hz₂)⟩ → z₁ = z₂

/-- **Universal Borel chart inverse and image membership** on `C(N42_1ChartRead.K, Sph) × Sph`:
simultaneously inverts EVERY continuous chart `g` that is injective on `H`! -/
theorem exists_universal_chartInv :
    ∃ (E : Set (C(N42_1ChartRead.K, Sph) × Sph)) (I : C(N42_1ChartRead.K, Sph) × Sph → ℂ),
      MeasurableSet E ∧ Measurable I ∧
      ∀ g : C(N42_1ChartRead.K, Sph),
        ChartInjOnH g →
        (∀ w : Sph, (g, w) ∈ E ↔
          ∃ (z : ℂ) (hz : z ∈ H), g ⟨pt z, N1_1.pt_mem_cl (le_of_lt hz)⟩ = w) ∧
        (∀ (z : ℂ) (hz : z ∈ H), I (g, g ⟨pt z, N1_1.pt_mem_cl (le_of_lt hz)⟩) = z) := by
  have hcomp_inv : ∀ n : ℕ, ∃ J : C(exhaustH n, Sph) × Sph → exhaustH n,
      Measurable J ∧ ∀ f : C(exhaustH n, Sph), Function.Injective f → ∀ x, J (f, f x) = x := fun n => by
    haveI : CompactSpace (exhaustH n) := isCompact_iff_compactSpace.1 (exhaustH_compact n)
    haveI : Nonempty (exhaustH n) := ⟨⟨Complex.I, I_mem_exhaustH n⟩⟩
    exact N4_6CompactInverse.exists_measurable_compact_inverse
  choose Jn hJnm hJn using hcomp_inv
  let En : ℕ → Set (C(N42_1ChartRead.K, Sph) × Sph) := fun n =>
    {p | p.2 ∈ range (restrictChartH n p.1)}
  have hEn : ∀ n, MeasurableSet (En n) := fun n => by
    haveI : CompactSpace (exhaustH n) := isCompact_iff_compactSpace.1 (exhaustH_compact n)
    exact ((continuous_restrictChartH n).measurable.prodMap measurable_id) isClosed_mem_range_sph.measurableSet
  let E : Set (C(N42_1ChartRead.K, Sph) × Sph) := ⋃ n, En n
  have hE : MeasurableSet E := MeasurableSet.iUnion hEn
  let pick : C(N42_1ChartRead.K, Sph) × Sph → ℕ := fun p =>
    Nat.find (show ∃ n, (n = 0 ∧ p ∉ E) ∨ p ∈ En n from by
      by_cases hp : p ∈ E
      · obtain ⟨n, hn⟩ := mem_iUnion.1 hp; exact ⟨n, Or.inr hn⟩
      · exact ⟨0, Or.inl ⟨rfl, hp⟩⟩)
  have hpick : Measurable pick := by
    refine measurable_find _ fun n => ?_
    exact ((MeasurableSet.const (n = 0)).inter hE.compl).union (hEn n)
  let I : C(N42_1ChartRead.K, Sph) × Sph → ℂ := fun p =>
    (Jn (pick p) (restrictChartH (pick p) p.1, p.2) : ℂ)
  have hI : Measurable I := by
    have hstep : ∀ n : ℕ, Measurable (fun p : C(N42_1ChartRead.K, Sph) × Sph =>
        (Jn n (restrictChartH n p.1, p.2) : ℂ)) := fun n =>
      continuous_subtype_val.measurable.comp
        ((hJnm n).comp (((continuous_restrictChartH n).measurable.comp measurable_fst).prodMk measurable_snd))
    have h1 : Measurable fun q : ℕ × (C(N42_1ChartRead.K, Sph) × Sph) =>
        (Jn q.1 (restrictChartH q.1 q.2.1, q.2.2) : ℂ) := measurable_from_prod_countable_right hstep
    exact h1.comp (hpick.prodMk measurable_id)
  refine ⟨E, I, hE, hI, fun g hg => ⟨fun w => ?_, fun z hz => ?_⟩⟩
  · constructor
    · intro hw
      obtain ⟨n, x, hx⟩ := mem_iUnion.1 hw
      exact ⟨x.1, exhaustH_subset n x.2, hx⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨n, hn⟩ := mem_exhaustH_exists hz
      exact mem_iUnion.2 ⟨n, ⟨⟨z, hn⟩, rfl⟩⟩
  · set w := g ⟨pt z, N1_1.pt_mem_cl (le_of_lt hz)⟩ with hw_def
    have hwE : (g, w) ∈ E := by
      obtain ⟨n, hn⟩ := mem_exhaustH_exists hz
      exact mem_iUnion.2 ⟨n, ⟨⟨z, hn⟩, rfl⟩⟩
    have hspec := Nat.find_spec (show ∃ n, (n = 0 ∧ (g, w) ∉ E) ∨ (g, w) ∈ En n from
      by obtain ⟨n, hn⟩ := mem_iUnion.1 hwE; exact ⟨n, Or.inr hn⟩)
    have hmem : (g, w) ∈ En (pick (g, w)) := hspec.resolve_left (fun h => h.2 hwE)
    obtain ⟨x, hx⟩ := hmem
    have hinj_n : Function.Injective (restrictChartH (pick (g, w)) g) := fun x₁ x₂ heq =>
      Subtype.ext (hg x₁.1 (exhaustH_subset _ x₁.2) x₂.1 (exhaustH_subset _ x₂.2) heq)
    have hxz : x.1 = z := hg x.1 (exhaustH_subset _ x.2) z hz hx
    have h2 := hJn (pick (g, w)) (restrictChartH (pick (g, w)) g) hinj_n x
    rw [show restrictChartH (pick (g, w)) g x = w from hx] at h2
    exact (congrArg Subtype.val h2).trans hxz

/-- Universal Borel chart inverse on `C(K, Sph) × Sph`. -/
def chartInv : C(N42_1ChartRead.K, Sph) × Sph → ℂ :=
  exists_universal_chartInv.choose_spec.choose

/-- Universal Borel chart image event on `C(K, Sph) × Sph`. -/
def chartImgSet : Set (C(N42_1ChartRead.K, Sph) × Sph) :=
  exists_universal_chartInv.choose

theorem measurableSet_chartImgSet : MeasurableSet chartImgSet :=
  (exists_universal_chartInv.choose_spec.choose_spec).1

theorem measurable_chartInv : Measurable chartInv :=
  (exists_universal_chartInv.choose_spec.choose_spec).2.1

theorem chartInv_spec {g : C(N42_1ChartRead.K, Sph)}
    (hg : ChartInjOnH g) :
    (∀ w : Sph, (g, w) ∈ chartImgSet ↔
      ∃ (z : ℂ) (hz : z ∈ H), g ⟨pt z, N1_1.pt_mem_cl (le_of_lt hz)⟩ = w) ∧
    (∀ (z : ℂ) (hz : z ∈ H), chartInv (g, g ⟨pt z, N1_1.pt_mem_cl (le_of_lt hz)⟩) = z) :=
  (exists_universal_chartInv.choose_spec.choose_spec).2.2 g hg

theorem I_mem_H : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp

/-- The base point of the closed charts. -/
def kI : N42_1ChartRead.K := ⟨pt Complex.I, N1_1.pt_mem_cl (le_of_lt I_mem_H)⟩

/-- The affine factor `(a, c)` between two charts `q = g ∘ (z ↦ a z + c)`, read at one point. -/
def affFactorCode (p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph)) : ℝ × ℝ :=
  ((chartInv (p.2, p.1 kI)).im, (chartInv (p.2, p.1 kI)).re)

theorem measurable_affFactorCode : Measurable affFactorCode := by
  have hev : Measurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) => p.1 kI :=
    (show Continuous fun f : C(N42_1ChartRead.K, Sph) => f kI from
      continuous_eval_const kI).measurable.comp measurable_fst
  have hζ : Measurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
      chartInv (p.2, p.1 kI) :=
    measurable_chartInv.comp (measurable_snd.prodMk hev)
  exact (Complex.continuous_im.measurable.comp hζ).prodMk (Complex.continuous_re.measurable.comp hζ)

/-- If `q = g ∘ (z ↦ a z + c)` on `H` with `a > 0` and `q` is injective on `H`, the affine factor
is recovered exactly. -/
theorem affFactorCode_eq {q g : C(N42_1ChartRead.K, Sph)} {a c : ℝ} (ha : 0 < a)
    (hq : ChartInjOnH q)
    (heq : ∀ (z : ℂ) (hz : z ∈ H), q ⟨pt z, N1_1.pt_mem_cl (le_of_lt hz)⟩ =
      g ⟨pt ((a : ℂ) * z + (c : ℂ)), N1_1.pt_mem_cl (le_of_lt (aff_mem_H ha c hz))⟩) :
    affFactorCode (q, g) = (a, c) := by
  have hback : ∀ (w : ℂ) (hw : w ∈ H), g ⟨pt w, N1_1.pt_mem_cl (le_of_lt hw)⟩ =
      q ⟨pt ((w - (c : ℂ)) / (a : ℂ)), N1_1.pt_mem_cl (le_of_lt (aff_inv_mem_H ha c hw))⟩ := by
    intro w hw
    rw [heq _ (aff_inv_mem_H ha c hw)]
    exact congrArg g (Subtype.ext (congrArg pt (aff_inv_right ha c w).symm))
  have hg : ChartInjOnH g := by
    intro w₁ hw₁ w₂ hw₂ he
    rw [hback w₁ hw₁, hback w₂ hw₂] at he
    have h1 := hq _ (aff_inv_mem_H ha c hw₁) _ (aff_inv_mem_H ha c hw₂) he
    have h2 := congrArg (fun ζ : ℂ => (a : ℂ) * ζ + (c : ℂ)) h1
    simpa only [aff_inv_right ha c] using h2
  have h3 : chartInv (g, q kI) = (a : ℂ) * Complex.I + (c : ℂ) := by
    have h4 : q kI = g ⟨pt ((a : ℂ) * Complex.I + (c : ℂ)),
        N1_1.pt_mem_cl (le_of_lt (aff_mem_H ha c I_mem_H))⟩ := heq _ I_mem_H
    rw [h4]
    exact (chartInv_spec hg).2 _ (aff_mem_H ha c I_mem_H)
  unfold affFactorCode
  rw [h3]
  ext <;> simp

private theorem chart_mem_half {q : Pocket} {C : Curve} (hq : q.ofChord C) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) : q.chart (pt z) ∈ half := by
  obtain ⟨u, hu, hue⟩ := hq.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz, rfl⟩
  exact hue ▸ ⟨u, (N9_8.dom_subset hq hu).1, rfl⟩

private theorem pt_localCoord_eq {f : SphereMap} {z : ℂ} (hH : f (pt z) ∈ half) :
    pt (localCoord f z) = f (pt z) := by
  have hne : f (pt z) ≠ pole := fun h => by rw [h] at hH; exact N15_6P.pole_not_half hH
  exact N17_2Chart.pt_value hne

/-- Measurability of `value : Sph → ℂ`. -/
theorem measurable_sph_value : Measurable (value : Sph → ℂ) := N1_1.measurable_value

/-- **Jointly Borel pocket-field reader `inPocketCode k s : Curve × HField → HField`**:
agrees identically with `(incident c s.opp.sign).inPocket k h` for EVERY simple half-chord `c`
avoiding `s.opp.ray` and EVERY `h : HField`! -/
theorem exists_measurable_inPocket (k : ℝ) (s : Side) :
    ∃ R : Curve × HField → HField, Measurable R ∧
      ∀ c h, c.Simple → halfChord c → Disjoint c.realTrace s.opp.ray →
        R (c, h) = (incident c s.opp.sign).inPocket k h := by
  let S_good : Set Curve := {c | c.Simple ∧ halfChord c ∧ Disjoint c.realTrace s.opp.ray}
  let f_raw : Curve × ℂ → ℂ := fun p => value (N42_1ChartRead.eval (wallChart s.opp p.1) (pt p.2))
  have hf_raw_m : Measurable f_raw :=
    measurable_sph_value.comp (N42_1ChartRead.measurable_eval.comp
      (((N3_2.measurable_wallChart s.opp).comp measurable_fst).prodMk
        (OnePoint.continuous_coe.measurable.comp measurable_snd)))
  let df_raw : Curve × ℂ → ℂ := fun p =>
    limUnder atTop fun n : ℕ => ((n : ℂ) + 1) * (f_raw (p.1, p.2 + ((n : ℂ) + 1)⁻¹) - f_raw p)
  have hdf_raw_m : Measurable df_raw := by
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    exact (measurable_const.mul ((hf_raw_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hf_raw_m)).stronglyMeasurable
  let seg (m N j : ℕ) (z : ℂ) : ℂ :=
    let t : ℝ := (1 / ((m : ℝ) + 1)) + (1 - 1 / ((m : ℝ) + 1)) * ((j : ℝ) / ((N : ℝ) + 1))
    ((1 - t : ℝ) : ℂ) * (s.opp.sign : ℂ) + (t : ℂ) * z
  let argStep (m N : ℕ) (p : Curve × ℂ) : ℝ :=
    ∑ j ∈ Finset.range (N + 1),
      Complex.arg (df_raw (p.1, seg m N (j + 1) p.2) / df_raw (p.1, seg m N j p.2))
  let argCode : Curve × ℂ → ℝ := fun p =>
    limUnder atTop fun m : ℕ => limUnder atTop fun N : ℕ => argStep m N p
  have hargCode_m : Measurable argCode := by
    refine (StronglyMeasurable.limUnder fun m => (StronglyMeasurable.limUnder fun N => ?_).measurable.stronglyMeasurable).measurable
    refine (Finset.measurable_sum _ fun j _ => ?_).stronglyMeasurable
    have hseg_m : ∀ j' : ℕ, Measurable (fun p : Curve × ℂ => seg m N j' p.2) := fun j' =>
      measurable_const.add (measurable_const.mul measurable_snd)
    exact Complex.measurable_arg.comp
      ((hdf_raw_m.comp (measurable_fst.prodMk (hseg_m (j + 1)))).div
        (hdf_raw_m.comp (measurable_fst.prodMk (hseg_m j))))
  have hgood_props : ∀ c ∈ S_good,
      let q := incident c s.opp.sign
      q.ofChord c ∧ q.side = s.opp ∧
      (∀ z : N42_1ChartRead.K, wallChart s.opp c z = q.chart z) ∧
      (∀ z ∈ H, f_raw (c, z) = localCoord q.chart z) ∧
      (∀ z ∈ H, df_raw (c, z) = deriv (localCoord q.chart) z) ∧
      (∀ z ∈ H, argCode (c, z) = q.arg z) := by
    intro c ⟨hcs, hch, hcopp⟩
    have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hcs hch.1 hch.2.1 hch.2.2
      (fun hm' => Set.disjoint_left.1 hcopp hm' (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
    set q := incident c s.opp.sign
    have hq_of : q.ofChord c := hsp.1
    have hq_s : q.side = s.opp := N6_6.side_eq_of_sign (N6_6.ispec_sign hsp) (by cases s <;> simp [Side.opp, Side.sign])
    have hwc : ∀ z : N42_1ChartRead.K, wallChart s.opp c z = q.chart z := fun z => by
      have := N3_2.wallChart_spec hsp z.2; rwa [N3_2.fill_at _ z.2] at this
    have hf_eq : ∀ z ∈ H, f_raw (c, z) = localCoord q.chart z := fun z hz => by
      have hcl : pt z ∈ closure half := N1_1.pt_mem_cl (le_of_lt hz)
      simp only [f_raw, N42_1ChartRead.eval, dif_pos hcl, hwc ⟨pt z, hcl⟩, localCoord]
      rfl
    have hpf := N4_5J.pocket_facts hq_of
    have hdf_eq : ∀ z ∈ H, df_raw (c, z) = deriv (localCoord q.chart) z := fun z hz => by
      have hdiff : DifferentiableAt ℂ (localCoord q.chart) z :=
        (hpf.1 z hz).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
      apply Tendsto.limUnder_eq
      have hlim := hdiff.hasFDerivAt.lim (1 : ℂ) (c := fun n : ℕ => (n : ℂ) + 1) (l := atTop) (by
        refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _)
      refine hlim.congr' ?_
      have hev : ∀ᶠ n : ℕ in atTop, z + ((n : ℂ) + 1)⁻¹ ∈ H := by
        refine Eventually.of_forall fun n => ?_
        show 0 < (z + ((n : ℂ) + 1)⁻¹).im
        rw [Complex.add_im, show ((n : ℂ) + 1)⁻¹ = (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
          Complex.ofReal_im, add_zero]
        exact hz
      filter_upwards [hev] with n hn
      simp only [smul_eq_mul, mul_one, hf_eq _ hn, hf_eq _ hz]
    have harg_eq : ∀ z ∈ H, argCode (c, z) = q.arg z := fun z hz => by
      have hseg_H : ∀ t : ℝ, 0 < t → ((1 - t : ℝ) : ℂ) * (s.opp.sign : ℂ) + (t : ℂ) * z ∈ H := fun t ht => by
        show 0 < (((1 - t : ℝ) : ℂ) * (s.opp.sign : ℂ) + (t : ℂ) * z).im
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, add_zero, zero_add]
        exact mul_pos ht hz
      have hlim_m : ∀ m : ℕ, Tendsto (fun N : ℕ => argStep m N (c, z)) atTop
          (𝓝 (q.arg z - q.arg (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (s.opp.sign : ℂ) +
            ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z))) := fun m => by
        let ε : ℝ := 1 / ((m : ℝ) + 1)
        have hε0 : 0 < ε := by positivity
        let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * (s.opp.sign : ℂ) + (t : ℂ) * z
        let φ : ℝ → ℝ := fun t => q.arg (γ t)
        have hγ_cont : Continuous γ :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
            ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
        have hφ_uc : UniformContinuousOn φ (Icc ε 1) :=
          isCompact_Icc.uniformContinuousOn_of_continuous
            (hpf.2.2.2.2.comp hγ_cont.continuousOn fun t ht => hseg_H t (lt_of_lt_of_le hε0 ht.1))
        obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 hφ_uc Real.pi Real.pi_pos
        obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩)
        have hstep_small : (1 - ε) / ((N : ℝ) + 1) < δ := by
          have h1 : 1 - ε ≤ 1 := by linarith
          have h2 : (1 - ε) / ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := div_le_div_of_nonneg_right h1 (by positivity)
          have h3 : 1 / ((N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN 1)
          exact (h2.trans h3).trans_lt hN₀
        have hterm : ∀ j ∈ Finset.range (N + 1),
            Complex.arg (df_raw (c, seg m N (j + 1) z) / df_raw (c, seg m N j z)) =
              φ (ε + (1 - ε) * (((j + 1 : ℕ) : ℝ) / ((N : ℝ) + 1))) -
              φ (ε + (1 - ε) * ((j : ℝ) / ((N : ℝ) + 1))) := fun j hj => by
          have hjlt : j < N + 1 := Finset.mem_range.1 hj
          set t₁ := ε + (1 - ε) * ((j : ℝ) / ((N : ℝ) + 1))
          set t₂ := ε + (1 - ε) * (((j + 1 : ℕ) : ℝ) / ((N : ℝ) + 1))
          have h1ε : 0 ≤ 1 - ε := by
            have : ε ≤ 1 := (div_le_one (by positivity)).2 (by linarith); linarith
          have ht₁_I : t₁ ∈ Icc ε 1 := ⟨by nlinarith [show (0 : ℝ) ≤ (j : ℝ) / ((N : ℝ) + 1) by positivity], by
            have : (j : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hjlt.le)
            nlinarith⟩
          have ht₂_I : t₂ ∈ Icc ε 1 := ⟨by nlinarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) by positivity], by
            have : ((j + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hjlt)
            nlinarith⟩
          have hdist : dist t₂ t₁ < δ := by
            rw [Real.dist_eq, show t₂ - t₁ = (1 - ε) / ((N : ℝ) + 1) by
              dsimp [t₁, t₂]; push_cast; ring, abs_of_nonneg (div_nonneg h1ε (by positivity))]
            exact hstep_small
          have hdiff_pi : |φ t₂ - φ t₁| < Real.pi := by
            simpa [Real.dist_eq] using hδ_unif t₂ ht₂_I t₁ ht₁_I hdist
          have hw₁ : γ t₁ ∈ H := hseg_H t₁ (lt_of_lt_of_le hε0 ht₁_I.1)
          have hw₂ : γ t₂ ∈ H := hseg_H t₂ (lt_of_lt_of_le hε0 ht₂_I.1)
          have hd₁ := hq_of.2.2.2.2.2.2.2.2.2.1.2 (γ t₁) hw₁
          have hd₂ := hq_of.2.2.2.2.2.2.2.2.2.1.2 (γ t₂) hw₂
          have hratio : deriv (localCoord q.chart) (γ t₂) / deriv (localCoord q.chart) (γ t₁) =
              ((‖deriv (localCoord q.chart) (γ t₂)‖ / ‖deriv (localCoord q.chart) (γ t₁)‖ : ℝ) : ℂ) *
                Complex.exp (((φ t₂ - φ t₁ : ℝ) : ℂ) * Complex.I) := by
            have h1 : deriv (localCoord q.chart) (γ t₁) =
                (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) * Complex.exp ((φ t₁ : ℂ) * Complex.I) := hd₁.2
            have h2 : deriv (localCoord q.chart) (γ t₂) =
                (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) * Complex.exp ((φ t₂ : ℂ) * Complex.I) := hd₂.2
            refine (congrArg₂ (· / ·) h2 h1).trans ?_
            show _ / _ = _
            rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div, mul_div_mul_comm]
          have hrpos : 0 < ‖deriv (localCoord q.chart) (γ t₂)‖ / ‖deriv (localCoord q.chart) (γ t₁)‖ :=
            div_pos (norm_pos_iff.2 hd₂.1) (norm_pos_iff.2 hd₁.1)
          have hseg1 : seg m N j z = γ t₁ := rfl
          have hseg2 : seg m N (j + 1) z = γ t₂ := rfl
          rw [hseg1, hseg2, hdf_eq _ hw₁, hdf_eq _ hw₂, hratio, Complex.arg_real_mul _ hrpos,
            Complex.arg_exp_mul_I]
          exact (toIocMod_eq_self _).2 ⟨(abs_lt.1 hdiff_pi).1, by linarith [(abs_lt.1 hdiff_pi).2]⟩
        symm
        change ∑ j ∈ Finset.range (N + 1), _ = _
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => φ (ε + (1 - ε) * ((j : ℝ) / ((N : ℝ) + 1))))]
        have htop : ε + (1 - ε) * (((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) = 1 := by
          push_cast; rw [div_self (by positivity : (N : ℝ) + 1 ≠ 0)]; ring
        have hbot : ε + (1 - ε) * ((0 : ℕ) / ((N : ℝ) + 1)) = ε := by simp
        rw [htop, hbot]; simp only [φ, γ, ε, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
      unfold argCode
      have heq_m : (fun m : ℕ => limUnder atTop fun N : ℕ => argStep m N (c, z)) =
          fun m : ℕ => q.arg z - q.arg (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (s.opp.sign : ℂ) +
            ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z) := funext fun m => (hlim_m m).limUnder_eq
      rw [heq_m]
      apply Tendsto.limUnder_eq
      have h0_lim : Tendsto (fun m : ℕ => q.arg (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (s.opp.sign : ℂ) +
          ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z)) atTop (𝓝 0) := by
        have hray : s.opp.sign ∈ q.side.ray := by rw [hq_s]; show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num
        refine (hq_of.2.2.2.2.2.2.2.2.2.2 s.opp.sign hray).comp
          (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => hseg_H _ (by positivity)⟩)
        have hinv0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Tendsto (fun m : ℕ => (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (s.opp.sign : ℂ) +
            ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z)) atTop (𝓝 ((((1 - 0 : ℝ) : ℂ) * (s.opp.sign : ℂ) + ((0 : ℝ) : ℂ) * z))) :=
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub hinv0)).mul tendsto_const_nhds).add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hinv0).mul tendsto_const_nhds)
        simpa using h1
      simpa using tendsto_const_nhds.sub h0_lim
    exact ⟨hq_of, hq_s, hwc, hf_eq, hdf_eq, harg_eq⟩
  let F : S_good → ℂ → ℂ := fun c => localCoord (incident c.1 s.opp.sign).chart
  let G : S_good → ℂ → ℂ := fun c w => chartInv (wallChart s.opp c.1, pt w)
  let b : S_good → ℂ → ℝ := fun c z => -chi k * argCode (c.1, z)
  have hP_sub : Measurable fun p : S_good × HField => pullAdd hWin (F p.1) (b p.1) p.2 := by
    refine N4_6FieldRandom.measurable_pullAdd_family (U := hWin) (V := hWin) (F := F) (G := G)
      (b := b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; exact (N4_5J.pocket_facts (hgood_props c.1 c.2).1).1
    · intro c; exact (N4_5J.pocket_facts (hgood_props c.1 c.2).1).2.2.1
    · intro c; exact (N4_5J.pocket_facts (hgood_props c.1 c.2).1).2.1
    · intro c
      have harg_c := (N4_5J.pocket_facts (hgood_props c.1 c.2).1).2.2.2.2
      refine ContinuousOn.congr (f := fun z => -chi k * (incident c.1 s.opp.sign).arg z)
        (continuousOn_const.mul harg_c) fun z hz => ?_
      show -chi k * argCode (c.1, z) = _
      rw [(hgood_props c.1 c.2).2.2.2.2.2 z hz]
    · intro c z hz
      obtain ⟨hq_of, -, hwc, -, -, -⟩ := hgood_props c.1 c.2
      have hpf := N4_5J.pocket_facts hq_of
      have hginj : ChartInjOnH (wallChart s.opp c.1) := fun z₁ hz₁ z₂ hz₂ heq => by
        rw [hwc, hwc] at heq
        exact hpf.2.2.1 hz₁ hz₂ (congrArg value heq)
      have hpt : pt (F c z) = wallChart s.opp c.1 ⟨pt z, N1_1.pt_mem_cl (le_of_lt hz)⟩ := by
        rw [hwc]; exact pt_localCoord_eq (chart_mem_half hq_of hz)
      change chartInv (wallChart s.opp c.1, pt (F c z)) = z
      rw [hpt]; exact (chartInv_spec hginj).2 z hz
    · intro w
      have heq : {c : S_good | w ∈ F c '' points hWin} =
          (fun c : S_good => (wallChart s.opp c.1, pt w)) ⁻¹' chartImgSet := by
        ext c
        obtain ⟨hq_of, -, hwc, -, -, -⟩ := hgood_props c.1 c.2
        have hpf := N4_5J.pocket_facts hq_of
        have hginj : ChartInjOnH (wallChart s.opp c.1) := fun z₁ hz₁ z₂ hz₂ heq => by
          rw [hwc, hwc] at heq
          exact hpf.2.2.1 hz₁ hz₂ (congrArg value heq)
        simp only [mem_preimage, mem_setOf_eq, (chartInv_spec hginj).1]
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, by rw [hwc]; exact (pt_localCoord_eq (chart_mem_half hq_of hz)).symm⟩
        · rintro ⟨z, hz, he⟩
          rw [hwc] at he
          exact ⟨z, hz, congrArg value he⟩
      rw [heq]
      exact measurableSet_chartImgSet.preimage
        (((N3_2.measurable_wallChart s.opp).comp measurable_subtype_coe).prodMk measurable_const)
    · intro w
      exact measurable_chartInv.comp
        (((N3_2.measurable_wallChart s.opp).comp measurable_subtype_coe).prodMk measurable_const)
    · exact measurable_const.mul (hargCode_m.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
  let B : Set (Curve × HField) := {p | p.1 ∈ S_good}
  let L : B → S_good × HField := fun p => (⟨p.1.1, p.2⟩, p.1.2)
  have hL : Measurable L :=
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_snd.comp measurable_subtype_coe)
  obtain ⟨R, hRm, hR⟩ := (hP_sub.comp hL).exists_eq_measurable_comp (f := fun p : B => p.1)
  refine ⟨R, hRm, fun c h hcs hch hcopp => ?_⟩
  have hc : c ∈ S_good := ⟨hcs, hch, hcopp⟩
  have h1 : R (c, h) = pullAdd hWin (F ⟨c, hc⟩) (b ⟨c, hc⟩) h := (congrFun hR ⟨(c, h), hc⟩).symm
  rw [h1, N4_5J.inPocket_eq]
  refine N4_6FieldRead.pullAdd_congr_on h (fun _ _ => rfl) fun z hz => ?_
  show -chi k * argCode (c, z) = -chi k * (incident c s.opp.sign).arg z
  rw [(hgood_props c hc).2.2.2.2.2 z hz]

/-- Jointly Borel word code agreeing with `(p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k`. -/
def afterUpWordCode (p : Profile) (k : ℝ) (s : Side) (U : Curve) : Word :=
  let u_s := remCode s (p.wall s, U)
  let m_s : Marks := (0, avoid k + u_s.bottom) :: u_s.steps.map (fun m => (s.sign * m.1, m.2))
  let m_opp : Marks :=
    if p.required s.opp then
      let u_o := inSideCode s.opp (p.wall s.opp, U)
      (0, avoid k + u_o.bottom) :: u_o.steps.map (fun m => (s.opp.sign * m.1, m.2))
    else [(0, p.r)]
  s.select ⟨m_s, m_opp⟩ ⟨m_opp, m_s⟩

theorem measurable_afterUpWordCode (p : Profile) (k : ℝ) (s : Side) :
    Measurable (afterUpWordCode p k s) := by
  have hm_mk : ∀ (d : Side), Measurable (fun u : Wall =>
      (0, avoid k + u.bottom) :: u.steps.map (fun m => (d.sign * m.1, m.2))) := fun d =>
    measurable_list_cons.comp
      ((measurable_const.prodMk (measurable_const.add measurable_wall_bottom)).prodMk
        ((N42_1ListCode.measurable_map_list ((measurable_const.mul measurable_fst).prodMk measurable_snd)).comp
          measurable_wall_steps))
  have hm_s : Measurable (fun U : Curve =>
      let u_s := remCode s (p.wall s, U)
      (0, avoid k + u_s.bottom) :: u_s.steps.map (fun m => (s.sign * m.1, m.2))) :=
    (hm_mk s).comp ((measurable_remCode s).comp (measurable_const.prodMk measurable_id))
  have hm_opp : Measurable (fun U : Curve =>
      if p.required s.opp then
        let u_o := inSideCode s.opp (p.wall s.opp, U)
        (0, avoid k + u_o.bottom) :: u_o.steps.map (fun m => (s.opp.sign * m.1, m.2))
      else [(0, p.r)]) := by
    by_cases hreq : p.required s.opp
    · simp only [hreq, ↓reduceIte]
      exact (hm_mk s.opp).comp ((measurable_inSideCode s.opp).comp (measurable_const.prodMk measurable_id))
    · simp only [hreq, ↓reduceIte]; exact measurable_const
  cases s with
  | left =>
    exact measurable_word_of (hm_s.prodMk hm_opp)
  | right =>
    exact measurable_word_of (hm_opp.prodMk hm_s)

private theorem wall_change_add_const {u : Wall} (hu : u.valid) (c : ℝ) :
    u.change (fun x => c + x) = ⟨c + u.bottom, u.steps⟩ := by
  unfold Wall.change; congr 1
  refine List.ext_getElem (by simp) fun n hn1 hn2 => ?_
  simp only [List.getElem_map]
  have hp : (u.steps[n]'hn2).1 = u.pos ⟨n, hn2⟩ := by simp [Wall.pos, List.get_eq_getElem]
  have hd : (u.steps[n]'hn2).2 = u.diff ⟨n, hn2⟩ := by simp [Wall.diff, List.get_eq_getElem]
  refine Prod.ext rfl ?_
  rw [hp, show c + u.val (u.pos ⟨n, hn2⟩) - (c + u.prior (u.pos ⟨n, hn2⟩)) =
    u.val (u.pos ⟨n, hn2⟩) - u.prior (u.pos ⟨n, hn2⟩) by ring,
    wall_val_sub_prior_at_pos hu ⟨n, hn2⟩, hd]

theorem afterUpWordCode_eq {p : Profile} (k : ℝ) {s : Side} (hp : p.valid) (hreq : p.required s)
    {U : Curve} (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hdesc : physDescribes s (p.wall s) U (physRemaining s (p.wall s) U)) :
    afterUpWordCode p k s U = (p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k := by
  have hrem := remCode_eq_physRemaining hUs hUh hUopp hdesc
  have hins := inSideCode_eq (hp.1 s.opp) hUs hUh hUopp
  have hins_v : ((p.wall s.opp).inSide (incident U s.opp.sign)).valid :=
    inSide_valid_of_free (hp.1 s.opp) hUs hUh hUopp
  have hch_s := wall_change_add_const hdesc.1 (avoid k)
  have hch_o := wall_change_add_const hins_v (avoid k)
  cases s with
  | left =>
    have hrl : (p.afterUp .left (incident U Side.left.opp.sign) (physRemaining .left (p.wall .left) U)).required .left :=
      (Profile.afterUp_required_iff _ _ _ _ _).2 hreq
    unfold afterUpWordCode Profile.actual Profile.wordFor Profile.wallWeights
    simp only [hrem, hins, hrl, ↓reduceIte, Profile.afterUp_wall_self, Profile.afterUp_wall_opp,
      Profile.afterUp_required_iff, Side.opp, Side.select, hch_s, Wall.marks]
    have hins' : inSideCode .right (p.wall .right, U) =
        (p.wall .right).inSide (incident U Side.right.sign) := hins
    have hch_o' : ((p.wall .right).inSide (incident U Side.right.sign)).change
        (fun x => avoid k + x) = ⟨avoid k + ((p.wall .right).inSide (incident U Side.right.sign)).bottom,
          ((p.wall .right).inSide (incident U Side.right.sign)).steps⟩ := hch_o
    congr 1 <;> by_cases hR : p.required .right <;>
      simp [hR, hreq, hins', hch_o', hch_s, Wall.marks, Profile.afterUp]
  | right =>
    have hrr : (p.afterUp .right (incident U Side.right.opp.sign) (physRemaining .right (p.wall .right) U)).required .right :=
      (Profile.afterUp_required_iff _ _ _ _ _).2 hreq
    unfold afterUpWordCode Profile.actual Profile.wordFor Profile.wallWeights
    simp only [hrem, hins, hrr, ↓reduceIte, Profile.afterUp_wall_self, Profile.afterUp_wall_opp,
      Profile.afterUp_required_iff, Side.opp, Side.select, hch_s, Wall.marks]
    have hins' : inSideCode .left (p.wall .left, U) =
        (p.wall .left).inSide (incident U Side.left.sign) := hins
    have hch_o' : ((p.wall .left).inSide (incident U Side.left.sign)).change
        (fun x => avoid k + x) = ⟨avoid k + ((p.wall .left).inSide (incident U Side.left.sign)).bottom,
          ((p.wall .left).inSide (incident U Side.left.sign)).steps⟩ := hch_o
    congr 1 <;> by_cases hL : p.required .left <;>
      simp [hL, hreq, hins', hch_o', hch_s, Wall.marks, Profile.afterUp]

/-- The field law of the profile left by an upward walk, as a kernel of the curve. -/
def afterUpKernel (p : Profile) (k : ℝ) (hk : 0 < k) (s : Side) : Kernel Curve HField :=
  (N5_3.orderedWordKernel k hk).comap (afterUpWordCode p k s) (measurable_afterUpWordCode p k s)

instance afterUpKernel_markov (p : Profile) (k : ℝ) (hk : 0 < k) (s : Side) :
    IsMarkovKernel (afterUpKernel p k hk s) := by
  unfold afterUpKernel; infer_instance

theorem afterUpKernel_eq {p : Profile} {k : ℝ} (hk : 0 < k) {s : Side} (hp : p.valid)
    (hreq : p.required s) {U : Curve} (hUs : U.Simple) (hUh : halfChord U)
    (hUopp : Disjoint U.realTrace s.opp.ray)
    (hdesc : physDescribes s (p.wall s) U (physRemaining s (p.wall s) U))
    (hv : (p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).valid) :
    afterUpKernel p k hk s U =
      ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).field k := by
  show N5_3.orderedWordKernel k hk (afterUpWordCode p k s U) = _
  rw [afterUpWordCode_eq k hp hreq hUs hUh hUopp hdesc]
  exact N5_3.orderedWordKernel_spec hk (Profile.wordFor_ordered hv k _)

end IGBlueprint.Lib.N7_4
