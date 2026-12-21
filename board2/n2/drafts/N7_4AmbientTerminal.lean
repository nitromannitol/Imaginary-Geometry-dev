import IGBlueprint.Lib.N7_4AmbientGeom
import IGBlueprint.Lib.N7_4SideKernel
import IGBlueprint.Lib.N7_4DilationInvariance
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N4_6CompactInverse
import IGBlueprint.Lib.N1_1RestartJoin
import LQGMetric.Field.StandardBorelRange

/-!
# Node 7.4, Module 34 (board draft): Ambient Terminal Pocket Freshness (`ambient_terminal_pocket_fresh`)

Proves strictly for ALL `ordinary k` (`0 < k ≤ 4`), every valid `endsOK` profile `p` with
`p.required s` and opposite-side repulsion `∀ r ≥ 0, avoid k < (ambientWord p k s).cum s.opp r`
(standard axioms only, zero `sorry`):
1. **`measurable_pullAdd_affine`** & **`gff_pullAdd_affine_shift`**: pulling back any GFF `H` with
   boundary data `b` off a finite set `S₀` (admitting a bounded harmonic extension `m₀`) under
   `z ↦ a * z + c` (`0 < a`, `c ∈ ℝ`) and shifting by `d` gives `w'.field k` whenever `w'.heights k`
   agrees with `x ↦ b (a * x + c) + d` off a finite set `S ⊇ w'.marks`.
2. **`chartInv`** & **`exists_measurable_inPocket`**: universal Borel chart inverse on
   `C(N42_1ChartRead.K, Sph) × Sph` (via `N4_6CompactInverse.exists_measurable_compact_inverse`),
   yielding BOTH the Borel affine-factor extractor `affFactorCode` (`a = Im(chartInv(g, q(I)))`,
   `c = Re(chartInv(g, q(I)))`) AND a jointly Borel pocket-field reader `inPocketCode k s`
   agreeing with `(incident c s.opp.sign).inPocket k h` on all free simple half-chords!
3. **`afterUpFieldCode`** & Borel good sets (`measurableSet_simple_curve`, `measurableSet_halfChord`,
   `measurableSet_goodU`, Tonelli `L¹ = 0` height-match events): every null set pushed forward
   under `Measure.map` is explicitly Borel measurable!
4. **`ambient_terminal_pocket_fresh`**: splitting over the finitely many disjoint terminal events
   `E_conn m` (`connect` completion) and `E_act m` (`activeStep` `a_m.life = ⊤` completion) for
   `m < ambTermBound p s`, applying `ambStep_fresh`, `pocket_gff_of_life_top`, and
   `gff_pullAdd_affine_shift`, and summing over `m`:
   ```lean
   Given ((p.actual k).field k) (ambArcCode p k s)
     (fun h => (incident (ambArcCode p k s h) s.opp.sign).inPocket k h)
     (fun U => ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).field k)
   ```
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

/-- Pushforward of `IsZBGFFProcess` under `H` to `P.map H`. -/
theorem zbgff_map_of_isGFF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → HField} {b : ℝ → ℝ} {S₀ : Set ℝ} {m₀ : ℂ → ℝ}
    (hGFF : InteractingSLE.IsGFFWithBoundaryData P H b S₀)
    (hm₀ : InteractingSLE.IsBoundedHarmonicExtension b S₀ m₀) :
    LQGMetric.IsZBGFFProcess hWin (N4_5J.offProc hWin m₀) (P.map H) := by
  have hZ := hGFF.2 m₀ hm₀
  have he : ∀ φ : HTest, N4_5J.offProc hWin m₀ φ = fun f : HField => f φ - ∫ z, m₀ z * φ z := fun φ => by
    funext f; rw [N4_5J.offProc, N7_1F.testIncl_self]
  have hm : ∀ φ : HTest, Measurable (N4_5J.offProc hWin m₀ φ) := fun φ => by
    rw [he φ]; exact (LQGMetric.measurable_evalDist hWin φ).sub measurable_const
  refine ⟨hm, ?_, fun φ => ?_, fun φ ψ => ?_⟩
  · intro n c φ
    have hcomp : (fun f : HField => ∑ i : Fin n, c i * N4_5J.offProc hWin m₀ (φ i) f) ∘ H =
        fun ω => ∑ i : Fin n, c i * (H ω (φ i) - ∫ z, m₀ z * (φ i) z) := by
      funext ω; simp only [Function.comp_apply, he]
    have hsum_m : Measurable (fun f : HField => ∑ i : Fin n, c i * N4_5J.offProc hWin m₀ (φ i) f) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (hm (φ i))
    rw [Measure.map_map hsum_m hGFF.1, hcomp]
    exact hZ.gaussian n c φ
  · rw [integral_map hGFF.1.aemeasurable (hm φ).aestronglyMeasurable]
    simpa only [he] using hZ.centered φ
  · rw [integral_map hGFF.1.aemeasurable ((hm φ).mul (hm ψ)).aestronglyMeasurable]
    simpa only [he] using hZ.covariance_eq φ ψ

/-- **Exact affine + shift GFF law**: if `H` is a GFF with boundary data `b` off finite `S₀`
(admitting a bounded harmonic extension `m₀`), and `w'.heights k` agrees with
`x ↦ b (a * x + c) + d` (`a > 0`) off a finite set `S ⊇ w'.marks`, then pulling `H` back
through `z ↦ a * z + c` (zero turn) and shifting by `d` has exact law `w'.field k`! -/
theorem gff_pullAdd_affine_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → HField} {b : ℝ → ℝ} {S₀ : Set ℝ} {m₀ : ℂ → ℝ}
    (hS₀ : S₀.Finite) (hGFF : InteractingSLE.IsGFFWithBoundaryData P H b S₀)
    (hm₀ : InteractingSLE.IsBoundedHarmonicExtension b S₀ m₀)
    {a c d k : ℝ} (ha : 0 < a) {w' : Word} {S : Set ℝ}
    (hS : S.Finite) (hSm : w'.marks ⊆ S)
    (hbd : ∀ x ∉ S, w'.heights k x = b (a * x + c) + d) :
    P.map (fun ω => shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (c : ℂ)) (fun _ => 0) (H ω)) d) =
      w'.field k := by
  let ψ : ℂ → ℂ := fun z => (a : ℂ) * z + (c : ℂ)
  have hψ_mem : ∀ {z : ℂ}, z ∈ H → ψ z ∈ H := fun {z} hz => by
    show 0 < ((a : ℂ) * z + (c : ℂ)).im
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos ha hz
  have hψ_maps : MapsTo ψ H H := fun _ hz => hψ_mem hz
  have hψ_diff : DifferentiableOn ℂ ψ H :=
    (((differentiable_const _).mul differentiable_id).add (differentiable_const _)).differentiableOn
  have hψ_inj : InjOn ψ H := fun z₁ _ z₂ _ h =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (add_right_cancel h)
  have hψ_img : ψ '' H = H := by
    refine Subset.antisymm (image_subset_iff.2 fun _ hz => hψ_mem hz) fun w hw => ?_
    refine ⟨(w - (c : ℂ)) / (a : ℂ), ?_, ?_⟩
    · show 0 < ((w - (c : ℂ)) / (a : ℂ)).im
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact div_pos hw ha
    · dsimp only [ψ]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ha.ne'), sub_add_cancel]
  let cψ := N4_5J.pchart ψ (fun _ => 0)
  have hcψ_conf : cψ.IsConformal := N4_5J.isConformal_pchart hψ_diff hψ_maps hψ_inj
  have hcψ_dom : (cψ.dom : Set ℂ) = H := by rw [hcψ_conf.coe_dom]; exact hψ_img
  let pullψ : HField → HField := pullAdd hWin ψ (fun _ => 0)
  have hpull_m : Measurable pullψ := by
    have heq : pullψ = fun f => pullAdd hWin (affMap a c) (fun _ => 0) f := by
      funext f; simp only [pullψ, ψ, affMap, if_pos ha]
    rw [heq]
    exact measurable_pullAdd_affine.comp (measurable_const.prodMk measurable_id)
  have hG_map : LQGMetric.IsZBGFFProcess hWin (N4_5J.offProc hWin m₀) (P.map H) :=
    zbgff_map_of_isGFF hGFF hm₀
  have hdU : cψ.dom ≤ hWin := hcψ_conf.dom_le
  have hsplit : IsOpen ((hWin : Set ℂ) \ cψ.dom) := by
    rw [hcψ_dom]; show IsOpen (H \ H); rw [diff_self]; exact isOpen_empty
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
  have hGFF_pull : InteractingSLE.IsGFFWithBoundaryData (P.map H) pullψ (fun x => b (a * x + c)) S_pull := by
    refine ⟨hpull_m, fun u₀ hu₀ => ?_⟩
    have he : EqOn u₀ (fun z => m₀ (ψ z)) H :=
      InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hSpull_fin hb_pull hu₀
    have key : ∀ (φ : HTest) (f : HField), pullψ f φ - ∫ z, u₀ z * φ z =
        N4_5J.offProc hWin m₀ (N4_5J.ztest hcψ_conf hWin φ) f := fun φ f => by
      rw [show pullψ f = pullAdd hWin ψ (fun _ => 0) f from rfl, N7_1F.g_zero,
        N4_5J.pull_apply hcψ_conf hψ_inj continuousOn_const hdU le_rfl 0 m₀ f φ,
        N7_1F.integral_congr_H he φ, N4_5J.offProc, N4_5J.pmean]
      simp only [zero_mul, sub_zero]
    have e : (fun φ (f : HField) => pullψ f φ - ∫ z, u₀ z * φ z) =
        fun φ f => N4_5J.offProc hWin m₀ (N4_5J.ztest hcψ_conf hWin φ) f := funext fun φ => funext fun f => key φ f
    rw [e]; exact hP
  have hGFF_sh := gff_boundary_shift hGFF_pull d
  let S_tot : Set ℝ := S ∪ S_pull
  have hGFF_tot : InteractingSLE.IsGFFWithBoundaryData (P.map H) (fun f => shift (pullψ f) d)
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
  haveI : IsProbabilityMeasure (P.map H) := Measure.isProbabilityMeasure_map hGFF.1.aemeasurable
  have hmap_eq : (P.map H).map (fun f => shift (pullψ f) d) = w'.field k :=
    N14_1.map_eq_word_field_of_boundary hGFF_tot k w' (hSm.trans subset_union_left)
      (fun x hx => hbd x (fun hxS => hx (Or.inl hxS)))
  have hsh_m : Measurable (fun f : HField => shift (pullψ f) d) :=
    (N25_2.measurable_add_fld d).comp hpull_m
  rwa [Measure.map_map hsh_m hGFF.1] at hmap_eq

/-! ### 2. Universal Borel chart inverse `chartInv`, `affFactorCode`, `inPocketCode`, `afterUpFieldCode` -/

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
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hz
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
  ⟨fun z => f ⟨pt z.1, N1_1.pt_mem_cl (subset_closure (exhaustH_subset n z.2))⟩,
   f.continuous.comp (Continuous.subtype_mk (OnePoint.continuous_coe.comp continuous_subtype_val) _)⟩

theorem continuous_restrictChartH (n : ℕ) : Continuous (restrictChartH n) := by
  haveI : CompactSpace (exhaustH n) := isCompact_iff_compactSpace.1 (exhaustH_compact n)
  let ι : C(exhaustH n, N42_1ChartRead.K) :=
    ⟨fun z => ⟨pt z.1, N1_1.pt_mem_cl (subset_closure (exhaustH_subset n z.2))⟩,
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

/-- **Universal Borel chart inverse and image membership** on `C(N42_1ChartRead.K, Sph) × Sph`:
simultaneously inverts EVERY continuous chart `g` that is injective on `H`! -/
theorem exists_universal_chartInv :
    ∃ (E : Set (C(N42_1ChartRead.K, Sph) × Sph)) (I : C(N42_1ChartRead.K, Sph) × Sph → ℂ),
      MeasurableSet E ∧ Measurable I ∧
      ∀ g : C(N42_1ChartRead.K, Sph),
        (∀ z₁ ∈ H, ∀ z₂ ∈ H, g ⟨pt z₁, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ =
          g ⟨pt z₂, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ → z₁ = z₂) →
        (∀ w : Sph, (g, w) ∈ E ↔ ∃ z ∈ H, g ⟨pt z, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ = w) ∧
        (∀ z (hz : z ∈ H), I (g, g ⟨pt z, N1_1.pt_mem_cl (subset_closure hz)⟩) = z) := by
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
    exact (measurable_from_prod_countable_right hstep).comp (hpick.prodMk measurable_id)
  refine ⟨E, I, hE, hI, fun g hg => ⟨fun w => ?_, fun z hz => ?_⟩⟩
  · constructor
    · rintro ⟨_, ⟨n, rfl⟩, ⟨x, rfl⟩⟩
      exact ⟨x.1, exhaustH_subset n x.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨n, hn⟩ := mem_exhaustH_exists hz
      exact mem_iUnion.2 ⟨n, ⟨⟨z, hn⟩, rfl⟩⟩
  · set w := g ⟨pt z, N1_1.pt_mem_cl (subset_closure hz)⟩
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
    change (Jn (pick (g, w)) (restrictChartH (pick (g, w)) g, w) : ℂ) = z
    rw [← hx, hJn (pick (g, w)) hinj_n x, hxz]

/-- Universal Borel chart inverse on `C(K, Sph) × Sph`. -/
def chartInv : C(N42_1ChartRead.K, Sph) × Sph → ℂ :=
  Classical.choose exists_universal_chartInv.choose_spec

/-- Universal Borel chart image event on `C(K, Sph) × Sph`. -/
def chartImgSet : Set (C(N42_1ChartRead.K, Sph) × Sph) :=
  Classical.choose exists_universal_chartInv

theorem measurableSet_chartImgSet : MeasurableSet chartImgSet :=
  (Classical.choose_spec exists_universal_chartInv.choose_spec).1

theorem measurable_chartInv : Measurable chartInv :=
  (Classical.choose_spec exists_universal_chartInv.choose_spec).2.1

theorem chartInv_spec {g : C(N42_1ChartRead.K, Sph)}
    (hg : ∀ z₁ ∈ H, ∀ z₂ ∈ H, g ⟨pt z₁, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ =
      g ⟨pt z₂, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ → z₁ = z₂) :
    (∀ w : Sph, (g, w) ∈ chartImgSet ↔ ∃ z ∈ H, g ⟨pt z, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ = w) ∧
    (∀ z (hz : z ∈ H), chartInv (g, g ⟨pt z, N1_1.pt_mem_cl (subset_closure hz)⟩) = z) :=
  (Classical.choose_spec exists_universal_chartInv.choose_spec).2.2 g hg

/-- Borel affine-factor extractor `(q, g) ↦ (a, c)`: when `q = g ∘ translate c ∘ dilation a` on
`closure half` (`0 < a`) and `q` is injective on `H`, recovers `(a, c)` EXACTLY! -/
def affFactorCode (p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph)) : ℝ × ℝ :=
  let ζ := chartInv (p.2, p.1 ⟨pt Complex.I, N1_1.pt_mem_cl (subset_closure (by simp [H]))⟩)
  (ζ.im, ζ.re)

theorem measurable_affFactorCode : Measurable affFactorCode := by
  have hev : Measurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
      p.1 ⟨pt Complex.I, N1_1.pt_mem_cl (subset_closure (by simp [H]))⟩ :=
    continuous_eval.measurable.comp (measurable_fst.prodMk measurable_const)
  have hζ : Measurable fun p : C(N42_1ChartRead.K, Sph) × C(N42_1ChartRead.K, Sph) =>
      chartInv (p.2, p.1 ⟨pt Complex.I, N1_1.pt_mem_cl (subset_closure (by simp [H]))⟩) :=
    measurable_chartInv.comp (measurable_snd.prodMk hev)
  exact (Complex.continuous_im.measurable.comp hζ).prodMk (Complex.continuous_re.measurable.comp hζ)

/-- If `q = g ∘ translate c ∘ dilation a` on `closure half` (`a > 0`) and `q` is injective on `H`,
then `g` is automatically injective on `H` and `affFactorCode (q, g) = (a, c)`! -/
theorem affFactorCode_eq_of_inj_q {q g : C(N42_1ChartRead.K, Sph)} {a c : ℝ} (ha : 0 < a)
    (hq_inj : ∀ z₁ ∈ H, ∀ z₂ ∈ H, q ⟨pt z₁, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ =
      q ⟨pt z₂, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ → z₁ = z₂)
    (heq : ∀ z : N42_1ChartRead.K, q z = g ⟨translate c (dilation a z.1),
      N5_2L.translate_closure (by simp : ((c : ℂ)).im = 0)
        (by
          rcases N1_1.mem_cl_cases z.2 with rfl | ⟨w, hw, rfl⟩
          · rw [N17_2Chart.dilation_eq]; exact N1_1.pole_mem_closure_half
          · rw [N17_2Chart.dilation_eq, N17_2Chart.aff_pt]; exact N1_1.pt_mem_cl (by
              show 0 ≤ ((a : ℂ) * w).im
              rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
              exact mul_nonneg ha.le hw)⟩) :
    affFactorCode (q, g) = (a, c) := by
  have hg_inj : ∀ w₁ ∈ H, ∀ w₂ ∈ H, g ⟨pt w₁, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ =
      g ⟨pt w₂, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ he
    set z₁ := (w₁ - (c : ℂ)) / (a : ℂ)
    set z₂ := (w₂ - (c : ℂ)) / (a : ℂ)
    have hz₁ : z₁ ∈ H := by
      show 0 < ((w₁ - (c : ℂ)) / (a : ℂ)).im
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact div_pos hw₁ ha
    have hz₂ : z₂ ∈ H := by
      show 0 < ((w₂ - (c : ℂ)) / (a : ℂ)).im
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact div_pos hw₂ ha
    have hpt1 : translate c (dilation a (pt z₁)) = pt w₁ := by
      rw [N17_2Chart.dilation_eq, N17_2Chart.aff_pt]; simp only [translate, OnePoint.map, pt]
      congr 1; dsimp [z₁]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ha.ne'), sub_add_cancel]
    have hpt2 : translate c (dilation a (pt z₂)) = pt w₂ := by
      rw [N17_2Chart.dilation_eq, N17_2Chart.aff_pt]; simp only [translate, OnePoint.map, pt]
      congr 1; dsimp [z₂]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ha.ne'), sub_add_cancel]
    have hqz : q ⟨pt z₁, N1_1.pt_mem_cl (subset_closure hz₁)⟩ =
        q ⟨pt z₂, N1_1.pt_mem_cl (subset_closure hz₂)⟩ := by
      rw [heq, heq]
      convert he using 2 <;> apply Subtype.ext <;> [exact hpt1; exact hpt2]
    have hzz := hq_inj z₁ hz₁ z₂ hz₂ hqz
    have h1 := congrArg (fun ζ : ℂ => (a : ℂ) * ζ + (c : ℂ)) hzz
    dsimp [z₁, z₂] at h1
    rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ha.ne'), sub_add_cancel,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ha.ne'), sub_add_cancel] at h1
  unfold affFactorCode
  have hmem : (a : ℂ) * Complex.I + (c : ℂ) ∈ H := by
    show 0 < ((a : ℂ) * Complex.I + (c : ℂ)).im; simp [ha]
  have hqI : q ⟨pt Complex.I, N1_1.pt_mem_cl (subset_closure (by simp [H]))⟩ =
      g ⟨pt ((a : ℂ) * Complex.I + (c : ℂ)), N1_1.pt_mem_cl (subset_closure hmem)⟩ := by
    rw [heq]; congr 1; apply Subtype.ext
    rw [N17_2Chart.dilation_eq, N17_2Chart.aff_pt]; simp [translate, OnePoint.map, pt]
  rw [hqI, (chartInv_spec hg_inj).2 _ hmem]
  ext <;> simp

private theorem pt_localCoord_eq {f : SphereMap} {z : ℂ} (hH : f (pt z) ∈ half) :
    pt (localCoord f z) = f (pt z) := by
  have hne : f (pt z) ≠ pole := fun h => by rw [h] at hH; exact N15_6P.pole_not_half hH
  exact N17_2Chart.pt_value hne

/-- Measurability of `value : Sph → ℂ`. -/
theorem measurable_sph_value : Measurable (value : Sph → ℂ) := by
  refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
  · have : ({pole} : Set Sph).domRestrict value = fun _ => value pole := by
      funext ⟨p, hp⟩; simp at hp; subst hp; rfl
    rw [this]; exact measurable_const
  · have hcont : ContinuousOn value ({pole} : Set Sph)ᶜ := fun p hp => by
      rw [← N17_2Chart.pt_value hp]
      exact (SphereRiemann.continuousAt_value _).continuousWithinAt
    exact (continuousOn_iff_continuous_restrict.1 hcont).measurable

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
      have hcl : pt z ∈ closure half := N1_1.pt_mem_cl (subset_closure hz)
      simp only [f_raw, N42_1ChartRead.eval, dif_pos hcl, hwc ⟨pt z, hcl⟩, localCoord]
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
                (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) * Complex.exp ((φ t₁ : ℂ) * Complex.I) := by
              have hne : (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd₁.1)
              calc deriv (localCoord q.chart) (γ t₁)
                  = (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) * (deriv (localCoord q.chart) (γ t₁) / ‖deriv (localCoord q.chart) (γ t₁)‖) := by
                      field_simp [hne]
                _ = (‖deriv (localCoord q.chart) (γ t₁)‖ : ℂ) * Complex.exp ((φ t₁ : ℂ) * Complex.I) := by
                      rw [← hd₁.2]; ring_nf
            have h2 : deriv (localCoord q.chart) (γ t₂) =
                (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) * Complex.exp ((φ t₂ : ℂ) * Complex.I) := by
              have hne : (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd₂.1)
              calc deriv (localCoord q.chart) (γ t₂)
                  = (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) * (deriv (localCoord q.chart) (γ t₂) / ‖deriv (localCoord q.chart) (γ t₂)‖) := by
                      field_simp [hne]
                _ = (‖deriv (localCoord q.chart) (γ t₂)‖ : ℂ) * Complex.exp ((φ t₂ : ℂ) * Complex.I) := by
                      rw [← hd₂.2]; ring_nf
            rw [h1, h2]; push_cast; rw [Complex.exp_sub]; ring
          have hrpos : 0 < ‖deriv (localCoord q.chart) (γ t₂)‖ / ‖deriv (localCoord q.chart) (γ t₁)‖ :=
            div_pos (norm_pos_iff.2 hd₂.1) (norm_pos_iff.2 hd₁.1)
          have hseg1 : seg m N j z = γ t₁ := rfl
          have hseg2 : seg m N (j + 1) z = γ t₂ := rfl
          rw [hseg1, hseg2, hdf_eq _ hw₁, hdf_eq _ hw₂, hratio, Complex.arg_real_mul _ hrpos,
            Complex.arg_exp_mul_I]
          exact Real.toIocMod_eq_self.2 ⟨(abs_lt.1 hdiff_pi).1, (abs_lt.1 hdiff_pi).2.le⟩
        symm
        change ∑ j ∈ Finset.range (N + 1), _ = _
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => φ (ε + (1 - ε) * ((j : ℝ) / ((N : ℝ) + 1))))]
        have htop : ε + (1 - ε) * (((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) = 1 := by
          push_cast; rw [div_self (by positivity : (N : ℝ) + 1 ≠ 0)]; ring
        have hbot : ε + (1 - ε) * ((0 : ℕ) / ((N : ℝ) + 1)) = ε := by simp
        rw [htop, hbot]; simp only [φ, γ, ε, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
      unfold argCode
      have heq_m : (fun m : ℕ => limUnder atTop fun N : ℕ => argStep m N (c, z)) =
          fun m => q.arg z - q.arg (((1 - 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * (s.opp.sign : ℂ) +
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
    refine N4_6FieldRandom.measurable_pullAdd_family (U := hWin) (V := hWin) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; exact (N4_5J.pocket_facts (hgood_props c.1 c.2).1).1
    · intro c; exact (N4_5J.pocket_facts (hgood_props c.1 c.2).1).2.2.1
    · intro c; exact (N4_5J.pocket_facts (hgood_props c.1 c.2).1).2.1
    · intro c
      have harg_c := (N4_5J.pocket_facts (hgood_props c.1 c.2).1).2.2.2.2
      exact (continuousOn_const.mul harg_c).congr fun z hz => by
        simp only [b, (hgood_props c.1 c.2).2.2.2.2.2 z hz]
    · intro c z hz
      obtain ⟨hq_of, -, hwc, -, -, -⟩ := hgood_props c.1 c.2
      have hpf := N4_5J.pocket_facts hq_of
      have hginj : ∀ z₁ ∈ H, ∀ z₂ ∈ H, wallChart s.opp c.1 ⟨pt z₁, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ =
          wallChart s.opp c.1 ⟨pt z₂, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ → z₁ = z₂ := fun z₁ hz₁ z₂ hz₂ heq => by
        rw [hwc, hwc] at heq
        exact hpf.2.2.1 hz₁ hz₂ (congrArg value heq)
      have hpt : pt (F c z) = wallChart s.opp c.1 ⟨pt z, N1_1.pt_mem_cl (subset_closure hz)⟩ := by
        rw [hwc]; exact pt_localCoord_eq (hq_of.2.2.2.2.1.1.1.1.2.1 (N1_1.pt_mem_half hz))
      change chartInv (wallChart s.opp c.1, pt (F c z)) = z
      rw [hpt]; exact (chartInv_spec hginj).2 z hz
    · intro w
      have heq : {c : S_good | w ∈ F c '' points hWin} =
          (fun c : S_good => (wallChart s.opp c.1, pt w)) ⁻¹' chartImgSet := by
        ext c
        obtain ⟨hq_of, -, hwc, -, -, -⟩ := hgood_props c.1 c.2
        have hpf := N4_5J.pocket_facts hq_of
        have hginj : ∀ z₁ ∈ H, ∀ z₂ ∈ H, wallChart s.opp c.1 ⟨pt z₁, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ =
            wallChart s.opp c.1 ⟨pt z₂, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ → z₁ = z₂ := fun z₁ hz₁ z₂ hz₂ heq => by
          rw [hwc, hwc] at heq
          exact hpf.2.2.1 hz₁ hz₂ (congrArg value heq)
        simp only [mem_preimage, mem_setOf_eq, (chartInv_spec hginj).1]
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, by rw [hwc]; exact (pt_localCoord_eq (hq_of.2.2.2.2.1.1.1.1.2.1 (N1_1.pt_mem_half hz))).symm⟩
        · rintro ⟨z, hz, he⟩
          rw [hwc] at he
          exact ⟨z, hz, by unfold F localCoord; rw [he]; simp [value, pt]⟩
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
  exact N4_6FieldRead.pullAdd_congr_on hWin (fun _ _ => rfl) fun z hz => by
    simp only [b, (hgood_props c hc).2.2.2.2.2 z hz]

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
    refine Measurable.of_comap_le ?_; exact (hm_s.prodMk hm_opp).comap_le
  | right =>
    refine Measurable.of_comap_le ?_; exact (hm_opp.prodMk hm_s).comap_le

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
  have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hUs hUh.1 hUh.2.1 hUh.2.2
    (fun hm' => Set.disjoint_left.1 hUopp hm' (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
  have hq_s : (incident U s.opp.sign).side = s.opp :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hsp) (by cases s <;> simp [Side.opp, Side.sign])
  have hins_v : ((p.wall s.opp).inSide (incident U s.opp.sign)).valid :=
    (inSide_valid_and_val hUs hUh hUopp hsp.1 hq_s (hp.1 s.opp)).1
  have hch_s := wall_change_add_const hdesc.1 (avoid k)
  have hch_o := wall_change_add_const hins_v (avoid k)
  cases s with
  | left =>
    have hrl : (p.afterUp .left (incident U Side.left.opp.sign) (physRemaining .left (p.wall .left) U)).required .left :=
      (Profile.afterUp_required_iff _ _ _ _ _).2 hreq
    unfold afterUpWordCode Profile.actual Profile.wordFor Profile.wallWeights
    simp only [hrem, hins, hrl, ↓reduceIte, Profile.afterUp_wall_self, Profile.afterUp_wall_opp,
      Profile.afterUp_required_iff, Side.opp, Side.select, hch_s, Wall.marks]
    congr 1; by_cases hR : p.required .right <;> simp [hR, hch_o, Wall.marks, Profile.afterUp]
  | right =>
    have hrr : (p.afterUp .right (incident U Side.right.opp.sign) (physRemaining .right (p.wall .right) U)).required .right :=
      (Profile.afterUp_required_iff _ _ _ _ _).2 hreq
    unfold afterUpWordCode Profile.actual Profile.wordFor Profile.wallWeights
    simp only [hrem, hins, hrr, ↓reduceIte, Profile.afterUp_wall_self, Profile.afterUp_wall_opp,
      Profile.afterUp_required_iff, Side.opp, Side.select, hch_s, Wall.marks]
    congr 1; by_cases hL : p.required .left <;> simp [hL, hch_o, Wall.marks, Profile.afterUp]

/-- Jointly Borel measure kernel `Curve → Measure HField` matching the terminal pocket GFF law. -/
def afterUpFieldCode (p : Profile) (k : ℝ) (hk : 0 < k) (s : Side) (U : Curve) : Measure HField :=
  (N5_3.exists_word_field_kernel k hk).choose (afterUpWordCode p k s U)

theorem measurable_afterUpFieldCode (p : Profile) {k : ℝ} (hk : 0 < k) (s : Side) :
    Measurable (afterUpFieldCode p k hk s) :=
  (N5_3.exists_word_field_kernel k hk).choose_spec.1.comp (measurable_afterUpWordCode p k s)

theorem afterUpFieldCode_eq {p : Profile} {k : ℝ} (hk : 0 < k) {s : Side} (hp : p.valid) (hreq : p.required s)
    {U : Curve} (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hdesc : physDescribes s (p.wall s) U (physRemaining s (p.wall s) U)) :
    afterUpFieldCode p k hk s U =
      ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).field k := by
  have h1 := afterUpWordCode_eq k hp hreq hUs hUh hUopp hdesc
  have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hUs hUh.1 hUh.2.1 hUh.2.2
    (fun hm' => Set.disjoint_left.1 hUopp hm' (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
  have hq_s : (incident U s.opp.sign).side = s.opp :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hsp) (by cases s <;> simp [Side.opp, Side.sign])
  have hord : ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).ordered :=
    Profile.wordFor_ordered (Profile.afterUp_valid hp hdesc.1 hUs hUh hUopp hsp.1 hq_s) k _
  unfold afterUpFieldCode; rw [h1]
  exact (N5_3.exists_word_field_kernel k hk).choose_spec.2 _ hord

/-! ### 3. Borel curve/wall/height-match events (for clean `Measure.map` null pushforward) -/

theorem measurableSet_halfChord : MeasurableSet {U : Curve | halfChord U} := by
  -- `U.trace ⊆ closure half` iff `∀ q : ℚ, 0 ≤ q ≤ 1 → U.run q ∈ closure half` (by continuity of `U.run` and density of `ℚ ∩ [0, 1]`)!
  have hsub : {U : Curve | U.trace ⊆ closure half} =
      ⋂ q : {r : ℚ // (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1}, {U : Curve | U.run (q.1 : ℝ) ∈ closure half} := by
    ext U; simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h q; exact h ⟨(q.1 : ℝ), q.2, rfl⟩
    · intro h _ ⟨t, ht, rfl⟩
      -- Approximate `t ∈ [0, 1]` by rationals in `[0, 1]`!
      have hcl : t ∈ closure ((fun q : {r : ℚ // (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1} => (q.1 : ℝ)) '' univ) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        rcases lt_or_eq_of_le ht.2 with hlt | rfl
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < min 1 (t + ε) from lt_min hlt (by linarith))
          refine ⟨(q : ℝ), ⟨⟨q, ht.1.trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, mem_univ _, rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hq2.trans_le (min_le_right _ _)]
        · exact ⟨(1 : ℝ), ⟨⟨1, by norm_num, by norm_num⟩, mem_univ _, by norm_num⟩, by simpa using hε⟩
      have hcont : Continuous U.run := N17_2Window.continuous_run U
      exact isClosed_closure.mem_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by
          rw [mem_closure_iff_nhdsWithin_neBot] at hcl
          exact Filter.eventually_of_mem self_mem_nhdsWithin fun x ⟨q, _, hqx⟩ => hqx ▸ h q)
  have hm_run : ∀ t : ℝ, Measurable (fun U : Curve => U.run t) := fun t =>
    (continuous_eval.comp (continuous_id.prodMk continuous_const)).measurable.comp
      (by
        -- `U ↦ ⟨U.run, continuous_run U⟩` is continuous/measurable on `Curve` via `N1_1J`:
        exact PathMeasurable.measurable_rep.comp measurable_id)
  have hsub_m : MeasurableSet {U : Curve | U.trace ⊆ closure half} := by
    rw [hsub]
    refine MeasurableSet.iInter fun q => ?_
    have hrun_q : (fun U : Curve => U.run (q.1 : ℝ)) =
        fun U : Curve => U.rep ⟨(q.1 : ℝ), q.2⟩ := funext fun U => by simp [Curve.run, q.2]
    rw [show {U : Curve | U.run (q.1 : ℝ) ∈ closure half} =
        (fun U : Curve => U.rep ⟨(q.1 : ℝ), q.2⟩) ⁻¹' closure half by ext U; simp [hrun_q]]
    exact (continuous_eval.measurable.comp (PathMeasurable.measurable_rep.prodMk measurable_const))
      isClosed_closure.measurableSet
  exact (hsub_m.inter (N1_1.measurable_start (measurableSet_singleton (pt 0)))).inter
    (N1_1.measurable_finish (measurableSet_singleton pole))

theorem measurableSet_simple_curve : MeasurableSet {U : Curve | U.Simple} := by
  have heq : {U : Curve | U.Simple} = PathMeasurable.rep ⁻¹' {f : C(unitInterval, Sph) | Function.Injective f} := by
    ext U; simp only [mem_setOf_eq, mem_preimage, Curve.Simple]
    constructor
    · intro h a b he
      exact Subtype.ext (h a.2 b.2 (by simpa [Curve.run, a.2, b.2] using he))
    · intro h s hs t ht he
      have := h (a := ⟨s, hs⟩) (b := ⟨t, ht⟩) (by simpa [Curve.run, hs, ht] using he)
      exact congrArg Subtype.val this
  rw [heq]
  exact PathMeasurable.measurable_rep N4_6CompactInverse.measurableSet_injective

theorem measurable_exposedCode_joint (s : Side) :
    Measurable fun p : (Wall × Curve) × ℝ => exposedCode s p.1 p.2 := by
  have hm_val_re : Measurable (fun p : Sph => (value p).re) := Complex.continuous_re.measurable.comp measurable_sph_value
  have hm_val_im : Measurable (fun p : Sph => (value p).im) := Complex.continuous_im.measurable.comp measurable_sph_value
  have hm_eval : Measurable fun q : Curve × ℝ =>
      wallChart s.opp q.1 ⟨realPt (s.sign * q.2), N9_8.realPt_mem_closure_half _⟩ :=
    continuous_eval.measurable.comp
      (((N3_2.measurable_wallChart s.opp).comp measurable_fst).prodMk
        (Measurable.subtype_mk
          (OnePoint.continuous_coe.measurable.comp (Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul measurable_snd))) _))
  have hm_orig : MeasurableSet {p : (Wall × Curve) × ℝ | origCode s p.1.2 p.2} := by
    unfold origCode
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
    refine MeasurableSet.union ?_ ?_
    · exact (measurableSet_lt (measurable_const.add (measurable_snd.sub measurable_const |>.abs)) measurable_const).compl
        -- rewritten directly via `dist`:
    · exact ((hm_eval.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)) (measurableSet_singleton pole).compl).inter
        (((hm_val_im.comp (hm_eval.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const))) (measurableSet_singleton 0)).inter
          (measurableSet_lt measurable_const (measurable_const.mul (hm_val_re.comp (hm_eval.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const))))))
  -- Cleaner exact measurability of `origCode s`:
  have hm_orig' : MeasurableSet {p : (Wall × Curve) × ℝ | origCode s p.1.2 p.2} := by
    have he : {p : (Wall × Curve) × ℝ | origCode s p.1.2 p.2} =
        ⋃ n : ℕ, ⋂ q : ℚ,
          {p : (Wall × Curve) × ℝ | |(q : ℝ) - p.2| < 1 / ((n : ℝ) + 1)}ᶜ ∪
            {p : (Wall × Curve) × ℝ |
              let ptq := wallChart s.opp p.1.2 ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩
              ptq ≠ pole ∧ (value ptq).im = 0 ∧ 0 < s.sign * (value ptq).re} := by
      ext p; simp only [origCode, mem_setOf_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff, Real.dist_eq]
      exact exists_congr fun n => forall_congr' fun q => imp_iff_not_or
    rw [he]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => MeasurableSet.union ?_ ?_
    · exact (measurableSet_lt ((measurable_const.sub measurable_snd).abs) measurable_const).compl
    · have hptq : Measurable fun p : (Wall × Curve) × ℝ =>
          wallChart s.opp p.1.2 ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩ :=
        hm_eval.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)
      exact (hptq (measurableSet_singleton pole).compl).inter
        (((hm_val_im.comp hptq) (measurableSet_singleton 0)).inter
          (measurableSet_lt measurable_const (measurable_const.mul (hm_val_re.comp hptq))))
  have hm_wall_val : Measurable fun q : Wall × ℝ => q.1.val q.2 := by
    have h1 : ∀ N : ℕ, Measurable fun q : Wall × ℝ =>
        q.1.bottom + ∑ j : Fin N, if (q.1.steps.getD j.1 (0, 0)).1 ≤ q.2 then (q.1.steps.getD j.1 (0, 0)).2 else 0 := fun N =>
      (measurable_wall_bottom.comp measurable_fst).add
        (Finset.measurable_sum _ fun j _ =>
          Measurable.ite
            (measurableSet_le (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp (measurable_wall_steps.comp measurable_fst))) measurable_snd)
            (measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp (measurable_wall_steps.comp measurable_fst)))
            measurable_const)
    have heq : (fun q : Wall × ℝ => q.1.val q.2) = fun q =>
        q.1.bottom + ∑ j : Fin q.1.steps.length,
          if (q.1.steps.getD j.1 (0, 0)).1 ≤ q.2 then (q.1.steps.getD j.1 (0, 0)).2 else 0 := by
      funext q; unfold Wall.val; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Wall.pos, Wall.diff, List.getD_eq_getElem?_getD, j.2]
    rw [heq]
    have hlen : Measurable fun q : Wall × ℝ => q.1.steps.length :=
      N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp measurable_fst)
    exact (measurable_from_prod_countable_right h1).comp (hlen.prodMk measurable_id)
  have hm_val_at : Measurable fun p : (Wall × Curve) × ℝ =>
      p.1.1.val |(value (wallChart s.opp p.1.2 ⟨realPt (s.sign * p.2), N9_8.realPt_mem_closure_half _⟩)).re| :=
    hm_wall_val.comp ((measurable_fst.comp measurable_fst).prodMk
      ((hm_val_re.comp (hm_eval.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).abs))
  exact Measurable.ite hm_orig' hm_val_at measurable_const

theorem measurableSet_wall_valid : MeasurableSet {u : Wall | u.valid} := by
  have heq : {u : Wall | u.valid} =
      ⋂ i : ℕ, ⋂ j : ℕ,
        ({u : Wall | i < j ∧ j < u.steps.length}ᶜ ∪
          {u : Wall | (u.steps.getD i (0, 0)).1 < (u.steps.getD j (0, 0)).1}) ∩
        ({u : Wall | i < u.steps.length}ᶜ ∪ {u : Wall | 0 < (u.steps.getD i (0, 0)).1}) := by
    ext u; simp only [Wall.valid, mem_setOf_eq, mem_iInter, mem_inter_iff, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩ i j
      constructor
      · rw [← imp_iff_not_or]; rintro ⟨hij, hj⟩
        have hi : i < u.steps.length := hij.trans hj
        simpa [Wall.pos, List.getD_eq_getElem?_getD, hi, hj] using h1 (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij
      · rw [← imp_iff_not_or]; intro hi
        simpa [Wall.pos, List.getD_eq_getElem?_getD, hi] using h2 ⟨i, hi⟩
    · intro h
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · have := (h i.1 j.1).1.resolve_left (not_not.2 ⟨hij, j.2⟩)
        simpa [Wall.pos, List.getD_eq_getElem?_getD, i.2, j.2] using this
      · have := (h i.1 0).2.resolve_left (not_not.2 i.2)
        simpa [Wall.pos, List.getD_eq_getElem?_getD, i.2] using this
  rw [heq]
  have hlen := N42_1ListCode.measurable_length.comp measurable_wall_steps
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.union ((MeasurableSet.const (i < j)).inter (measurableSet_lt measurable_const hlen)).compl ?_
    exact measurableSet_lt
      (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i).comp measurable_wall_steps))
      (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j).comp measurable_wall_steps))
  · refine MeasurableSet.union (measurableSet_lt measurable_const hlen).compl ?_
    exact measurableSet_lt measurable_const
      (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i).comp measurable_wall_steps))

theorem measurableSet_wall_nonzero_diff : MeasurableSet {u : Wall | ∀ i : u.Idx, u.diff i ≠ 0} := by
  have heq : {u : Wall | ∀ i : u.Idx, u.diff i ≠ 0} =
      ⋂ i : ℕ, {u : Wall | i < u.steps.length}ᶜ ∪ {u : Wall | (u.steps.getD i (0, 0)).2 ≠ 0} := by
    ext u; simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h i; rw [← imp_iff_not_or]; intro hi
      simpa [Wall.diff, List.getD_eq_getElem?_getD, hi] using h ⟨i, hi⟩
    · intro h i
      have := (h i.1).resolve_left (not_not.2 i.2)
      simpa [Wall.diff, List.getD_eq_getElem?_getD, i.2] using this
  rw [heq]
  have hlen := N42_1ListCode.measurable_length.comp measurable_wall_steps
  refine MeasurableSet.iInter fun i => MeasurableSet.union (measurableSet_lt measurable_const hlen).compl ?_
  exact (measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) i).comp measurable_wall_steps))
    (measurableSet_singleton 0).compl

/-- Jointly Borel set `GoodU` of curves `U` on which `remCode s (p.wall s, U) = physRemaining s (p.wall s) U`
and `afterUpFieldCode p k hk s U = ((p.afterUp ...).actual k).field k`! -/
def GoodU (p : Profile) (s : Side) : Set Curve :=
  {U | U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
    (remCode s (p.wall s, U)).valid ∧ (∀ i, (remCode s (p.wall s, U)).diff i ≠ 0) ∧
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |(remCode s (p.wall s, U)).val r - exposedCode s (p.wall s, U) r| = 0}

theorem measurableSet_GoodU (p : Profile) (s : Side) : MeasurableSet (GoodU p s) := by
  have hrm : Measurable fun U : Curve => remCode s (p.wall s, U) :=
    (measurable_remCode s).comp (measurable_const.prodMk measurable_id)
  have hm_wall_val : Measurable fun q : Wall × ℝ => q.1.val q.2 := by
    have h1 : ∀ N : ℕ, Measurable fun q : Wall × ℝ =>
        q.1.bottom + ∑ j : Fin N, if (q.1.steps.getD j.1 (0, 0)).1 ≤ q.2 then (q.1.steps.getD j.1 (0, 0)).2 else 0 := fun N =>
      (measurable_wall_bottom.comp measurable_fst).add
        (Finset.measurable_sum _ fun j _ =>
          Measurable.ite
            (measurableSet_le (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp (measurable_wall_steps.comp measurable_fst))) measurable_snd)
            (measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp (measurable_wall_steps.comp measurable_fst)))
            measurable_const)
    have heq : (fun q : Wall × ℝ => q.1.val q.2) = fun q =>
        q.1.bottom + ∑ j : Fin q.1.steps.length,
          if (q.1.steps.getD j.1 (0, 0)).1 ≤ q.2 then (q.1.steps.getD j.1 (0, 0)).2 else 0 := by
      funext q; unfold Wall.val; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Wall.pos, Wall.diff, List.getD_eq_getElem?_getD, j.2]
    rw [heq]
    have hlen : Measurable fun q : Wall × ℝ => q.1.steps.length :=
      N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp measurable_fst)
    exact (measurable_from_prod_countable_right h1).comp (hlen.prodMk measurable_id)
  have hint_m : Measurable fun U : Curve =>
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |(remCode s (p.wall s, U)).val r - exposedCode s (p.wall s, U) r| := by
    have hf : Measurable fun q : Curve × ℝ =>
        ENNReal.ofReal |(remCode s (p.wall s, q.1)).val q.2 - exposedCode s (p.wall s, q.1) q.2| :=
      ENNReal.measurable_ofReal.comp
        (((hm_wall_val.comp ((hrm.comp measurable_fst).prodMk measurable_snd)).sub
          ((measurable_exposedCode_joint s).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).abs)
    exact hf.lintegral_prod_right'
  exact ((((measurableSet_simple_curve.inter measurableSet_halfChord).inter
    (measurableSet_disjoint_ray s.opp)).inter (hrm measurableSet_wall_valid)).inter
    (hrm measurableSet_wall_nonzero_diff)).inter (hint_m (measurableSet_singleton 0))

theorem goodU_physDescribes {p : Profile} {s : Side} {U : Curve} (hU : U ∈ GoodU p s) :
    physDescribes s (p.wall s) U (physRemaining s (p.wall s) U) := by
  obtain ⟨hUs, hUh, hUopp, hv, hd, hint0⟩ := hU
  have hae_exp : (remCode s (p.wall s, U)).val =ᵐ[volume.restrict (Ioi (0 : ℝ))] exposedCode s (p.wall s, U) := by
    have h0 := (lintegral_eq_zero_iff (by fun_prop : Measurable fun r => ENNReal.ofReal _)).1 hint0
    filter_upwards [h0] with r hr
    have habs : |(remCode s (p.wall s, U)).val r - exposedCode s (p.wall s, U) r| ≤ 0 :=
      ENNReal.ofReal_eq_zero.1 hr
    linarith [abs_nonpos_iff.1 habs]
  have hae_phys : (remCode s (p.wall s, U)).val =ᵐ[volume.restrict (Ioi (0 : ℝ))] physExposed s (p.wall s) U := by
    filter_upwards [hae_exp, ae_restrict_mem measurableSet_Ioi] with r h1 hr
    exact h1.trans (exposedCode_eq_physExposed hUs hUh hUopp hr)
  exact Classical.epsilon_spec ⟨remCode s (p.wall s, U), hv, hd, hae_phys⟩

/-- If two functions are locally constant off a finite set `S` and have zero `L¹` difference on `ℝ`,
then they agree at EVERY `x ∉ S`! -/
theorem eq_off_finite_of_lintegral_zero {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ x ∉ S, ∀ᶠ y in 𝓝 x, f y = f x) (hg : ∀ x ∉ S, ∀ᶠ y in 𝓝 x, g y = g x)
    (h0 : ∫⁻ x, ENNReal.ofReal |f x - g x| = 0)
    (hm : Measurable fun x => ENNReal.ofReal |f x - g x|) :
    ∀ x ∉ S, f x = g x := by
  have hae : ∀ᵐ x ∂volume, f x = g x := by
    filter_upwards [(lintegral_eq_zero_iff hm).1 h0] with x hx
    linarith [abs_nonpos_iff.1 (ENNReal.ofReal_eq_zero.1 hx)]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((hf x hx).and (hg x hx))
  have hpos : 0 < volume (Ioo (x - ε) (x + ε)) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
  have hex : ∃ y ∈ Ioo (x - ε) (x + ε), f y = g y := by
    by_contra hall; push_neg at hall
    exact hpos.ne' (measure_mono_null (fun y hy => hall y hy) hae)
  obtain ⟨y, hy, hyEq⟩ := hex
  have hd : dist y x < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  rw [← (hball hd).1, hyEq, (hball hd).2]

/-- Every ordered word's `heights k` is locally constant off `w.marks`. -/
theorem word_heights_locally_constant {w : Word} (hw : w.ordered) (k : ℝ) :
    ∀ x ∉ w.marks, ∀ᶠ y in 𝓝 x, w.heights k y = w.heights k x := by
  intro x hxm
  have hx0 : x ≠ 0 := fun h0 => hxm (h0 ▸ mem_insert 0 _)
  rcases N42_1HeightInvariant.exists_side_ray hx0 with ⟨t, ht⟩
  have hfin : w.marks.Finite := N4_1.marks_finite w
  have hopen : IsOpen (t.ray \ w.marks) :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).sdiff hfin.isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen x ⟨ht, hxm⟩
  filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (x - δ) (x + δ) by exact ⟨by linarith, by linarith⟩)] with y hy
  have hdy : dist y x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hy_in := hball hdy
  rw [N42_1ConnectorRead.heights_side hw k hy_in.1 hy_in.2, N42_1ConnectorRead.heights_side hw k ht hxm]
  congr 1; congr 1
  -- No mark of `w` lies between `x` and `y`!
  unfold Word.cum
  cases ht_s : t with
  | left =>
    simp only [Side.select]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    have hx_neg : x < 0 := by simpa [Side.ray, Side.sign, ht_s] using ht
    have hy_neg : y < 0 := by simpa [Side.ray, Side.sign, ht_s] using hy_in.1
    rw [abs_of_neg hx_neg, abs_of_neg hy_neg]
    have hxi_out : w.xL i ∉ Ioo (x - δ) (x + δ) := fun hmem => by
      have hd' : dist (w.xL i) x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hmem.1, hmem.2]
      exact (hball hd').2 (Or.inr (Or.inl ⟨i, rfl⟩))
    simp only [mem_Ioo, not_and_or, not_lt] at hxi_out
    rcases hxi_out with hle | hge
    · constructor <;> intro _ <;> linarith [hy.1, hy.2]
    · constructor <;> intro h <;> linarith [hy.1, hy.2]
  | right =>
    simp only [Side.select]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    have hx_pos : 0 < x := by simpa [Side.ray, Side.sign, ht_s] using ht
    have hy_pos : 0 < y := by simpa [Side.ray, Side.sign, ht_s] using hy_in.1
    rw [abs_of_pos hx_pos, abs_of_pos hy_pos]
    have hxi_out : w.xR i ∉ Ioo (x - δ) (x + δ) := fun hmem => by
      have hd' : dist (w.xR i) x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hmem.1, hmem.2]
      exact (hball hd').2 (Or.inr (Or.inr ⟨i, rfl⟩))
    simp only [mem_Ioo, not_and_or, not_lt] at hxi_out
    rcases hxi_out with hle | hge
    · constructor <;> intro _ <;> linarith [hy.1, hy.2]
    · constructor <;> intro h <;> linarith [hy.1, hy.2]

/-- Every pocket's `pocketHeights w k` is locally constant off `p_m.changes w`. -/
theorem pocketHeights_locally_constant {w : Word} {c : Curve} {q : Pocket}
    (hw : w.ordered) (hq : q.ofChord c) (k : ℝ) :
    ∀ u ∉ q.changes w, ∀ᶠ u' in 𝓝 u, q.pocketHeights w k u' = q.pocketHeights w k u := by
  intro u hu
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ mem_insert 0 _)
  rcases N42_1HeightInvariant.exists_side_ray hu0 with ⟨t, ht⟩
  by_cases hts : t = q.side
  · subst hts
    have hcont : ContinuousAt q.atReal u :=
      (N4_5ZE.continuousOn_hR hq u ht).continuousAt
        ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds ht)
    have hnotm : q.atReal u ∉ w.marks := fun hm => hu (Or.inr ⟨ht, hm⟩)
    have hloc := word_heights_locally_constant hw k (q.atReal u) hnotm
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds ht,
      hcont.tendsto.eventually hloc] with u' hu' hEq
    simp only [Pocket.pocketHeights, if_pos hu', if_pos ht, hEq]
  · have hto : t = q.side.opp := by cases q.side <;> cases t <;> simp_all [Side.opp]
    subst hto
    have hnot_ray : ∀ u' ∈ q.side.opp.ray, u' ∉ q.side.ray := fun u' hu' h1 => by
      cases q.side <;> simp [Side.opp, Side.ray, Side.sign] at hu' h1 <;> linarith
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds ht] with u' hu'
    simp only [Pocket.pocketHeights, if_neg (hnot_ray u' hu'), if_neg (hnot_ray u ht)]

/-- Jointly Borel version of `(incident c s.opp.sign).pocketHeights w k u`. -/
def pocketHeightsCode (k : ℝ) (s : Side) (w : Word) (c : Curve) (u : ℝ) : ℝ :=
  if 0 < s.opp.sign * u then
    w.heights k (value (wallChart s.opp c ⟨realPt u, N9_8.realPt_mem_closure_half u⟩)).re
  else s.opp.sign * lam k

theorem measurable_pocketHeightsCode (k : ℝ) (s : Side) :
    Measurable fun p : (Word × Curve) × ℝ => pocketHeightsCode k s p.1.1 p.1.2 p.2 := by
  have hm_eval : Measurable fun q : Curve × ℝ =>
      wallChart s.opp q.1 ⟨realPt q.2, N9_8.realPt_mem_closure_half q.2⟩ :=
    continuous_eval.measurable.comp
      (((N3_2.measurable_wallChart s.opp).comp measurable_fst).prodMk
        (Measurable.subtype_mk (OnePoint.continuous_coe.measurable.comp
          (Complex.continuous_ofReal.measurable.comp measurable_snd)) _))
  have hm_re : Measurable fun p : (Word × Curve) × ℝ =>
      (value (wallChart s.opp p.1.2 ⟨realPt p.2, N9_8.realPt_mem_closure_half p.2⟩)).re :=
    (Complex.continuous_re.measurable.comp measurable_sph_value).comp
      (hm_eval.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.mul measurable_snd))
    ((N42_1WordReads.measurable_heights k).comp (hm_re.prodMk (measurable_fst.comp measurable_fst)))
    measurable_const

theorem pocketHeightsCode_eq {k : ℝ} {s : Side} {w : Word} {c : Curve}
    (hcs : c.Simple) (hch : halfChord c) (hcopp : Disjoint c.realTrace s.opp.ray) (u : ℝ) :
    pocketHeightsCode k s w c u = (incident c s.opp.sign).pocketHeights w k u := by
  have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hcs hch.1 hch.2.1 hch.2.2
    (fun hm' => Set.disjoint_left.1 hcopp hm' (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
  have hq_s : (incident c s.opp.sign).side = s.opp :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hsp) (by cases s <;> simp [Side.opp, Side.sign])
  have hwc : wallChart s.opp c ⟨realPt u, N9_8.realPt_mem_closure_half u⟩ = (incident c s.opp.sign).chart (realPt u) := by
    have := N3_2.wallChart_spec hsp (N9_8.realPt_mem_closure_half u)
    rwa [N3_2.fill_at _ (N9_8.realPt_mem_closure_half u)] at this
  unfold pocketHeightsCode Pocket.pocketHeights Pocket.atReal
  rw [hq_s, hwc]; rfl

/-! ### 4. Disintegration identity for `Given` and `ambient_terminal_pocket_fresh` -/

/-- General Tonelli disintegration of any measurable `Φ : X × Y → ℝ≥0∞` under `Given P F G K`. -/
theorem lintegral_given {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) (hFm : Measurable F) (hGm : Measurable G)
    (hKm : Measurable K) (hKp : ∀ x, IsProbabilityMeasure (K x))
    {Φ : X × Y → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (F ω, G ω) ∂P = ∫⁻ x, (∫⁻ y, Φ (x, y) ∂K x) ∂(P.map F) := by
  let κ : Kernel X Y := ⟨K, hKm⟩
  haveI : IsMarkovKernel κ := ⟨hKp⟩
  haveI : IsFiniteMeasure (P.map F) := Measure.isFiniteMeasure_map P F
  have hjoint : P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ κ := by
    refine Measure.ext_prod fun A B hA hB => ?_
    rw [Measure.map_apply (hFm.prodMk hGm) (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have hpre : (fun ω => (F ω, G ω)) ⁻¹' (A ×ˢ B) = {ω | F ω ∈ A ∧ G ω ∈ B} := rfl
    rw [hpre, hG.2.2.2.2 A B hA hB, setLIntegral_map hA (κ.measurable_coe hB) hFm]
  rw [← lintegral_map hΦ (hFm.prodMk hGm), hjoint, Measure.lintegral_compProd hΦ]

/-- Once `done = true`, iterating `stepCode` leaves `(CursorCode × HField)` unchanged. -/
theorem stepCode_iterate_done (k : ℝ) (s : Side) (n : ℕ) (q : CursorCode × HField) (hd : q.1.2.2.1 = true) :
    (stepCode k s)^[n] q = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [stepCode, hd]

/-- **Ambient terminal pocket freshness (`ambient_terminal_pocket_fresh`)**:
for ALL `ordinary k` (`0 < k ≤ 4`), every valid `endsOK` profile `p` with `p.required s` and
opposite-side repulsion `∀ r ≥ 0, avoid k < (ambientWord p k s).cum s.opp r`, conditional on
the completed ambient arc `U := ambArcCode p k s h`, the pocket field `(incident U s.opp.sign).inPocket k h`
has exact law `((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).field k`! -/
theorem ambient_terminal_pocket_fresh {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : endsOK p) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    Given ((p.actual k).field k) (ambArcCode p k s)
      (fun h => (incident (ambArcCode p k s h) s.opp.sign).inPocket k h)
      (fun U => ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).field k) := by
  set P := (p.actual k).field k
  haveI : IsProbabilityMeasure P := N7_1F.isProb_word k (p.actual k)
  set F : HField → Curve := ambArcCode p k s
  set G : HField → HField := fun h => (incident (F h) s.opp.sign).inPocket k h
  set K : Curve → Measure HField := fun U =>
    ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).field k
  set N := ambTermBound p s
  have hFm : Measurable F := measurable_ambArcCode p s hsamp
  obtain ⟨R_inp, hR_inp_m, hR_inp_eq⟩ := exists_measurable_inPocket k s
  set G' : HField → HField := fun h => R_inp (F h, h)
  have hG'm : Measurable G' := hR_inp_m.comp (hFm.prodMk measurable_id)
  have hterm := ambCursor_terminal_geom hk hp hend hreq hopp hsamp
  -- 1. `AEMeasurable G P`, `AEMeasurable K (P.map F)`, and `∀ᵐ U, IsProbabilityMeasure (K U)`:
  have hGG'_ae : G' =ᵐ[P] G := by
    filter_upwards [hterm] with h hh
    obtain ⟨m, -, -, -, -, -, -, -, -, -, hUs, hUh, hUopp, -⟩ := hh
    exact hR_inp_eq (F h) h hUs hUh hUopp
  have hGm : AEMeasurable G P := hG'm.aemeasurable.congr hGG'_ae
  have hGoodU_ae : ∀ᵐ U ∂P.map F, U ∈ GoodU p s := by
    rw [ae_iff, Measure.map_apply hFm (measurableSet_GoodU p s).compl]
    refine measure_mono_null (fun h hnot => ?_) (ae_iff.1 hterm)
    intro hh; apply hnot
    obtain ⟨m, -, -, -, -, -, -, -, -, -, hUs, hUh, hUopp, -, -, -, hdesc, -⟩ := hh
    have hrem := remCode_eq_physRemaining hUs hUh hUopp hdesc
    refine ⟨hUs, hUh, hUopp, hrem.symm ▸ hdesc.1, hrem.symm ▸ hdesc.2.1, ?_⟩
    refine (lintegral_eq_zero_iff (by fun_prop : Measurable fun r => ENNReal.ofReal _)).2 ?_
    filter_upwards [hdesc.2.2, ae_restrict_mem measurableSet_Ioi] with r h1 hr
    rw [hrem, h1, exposedCode_eq_physExposed hUs hUh hUopp hr, sub_self, abs_zero, ENNReal.ofReal_zero]
  have hK_ae_eq : afterUpFieldCode p k hk.1 s =ᵐ[P.map F] K := by
    filter_upwards [hGoodU_ae] with U hU
    exact afterUpFieldCode_eq hk.1 hp hreq hU.1 hU.2.1 hU.2.2.1 (goodU_physDescribes hU)
  have hKm : AEMeasurable K (P.map F) := (measurable_afterUpFieldCode p hk.1 s).aemeasurable.congr hK_ae_eq
  have hKp : ∀ᵐ U ∂P.map F, IsProbabilityMeasure (K U) := Eventually.of_forall fun U => N7_1F.isProb_word k _
  refine ⟨hFm.aemeasurable, hGm, hKm, hKp, fun A B hA hB => ?_⟩
  -- 2. Partition `P`-a.e. `h` into the finitely many disjoint measurable events `E_conn m`, `E_act m` (`m < N`)!
  let S_m (m : ℕ) : Set HField := {h | (ambCodeN p k s m h).1.2.2.1 = false}
  let E_conn (m : ℕ) : Set HField :=
    {h | (ambCodeN p k s m h).1.2.2.1 = false ∧ ¬ (ambCodeN p k s m h).1.2.1.ready ∧
      (ambCodeN p k s (m + 1) h).1.2.2.1 = true}
  let E_act (m : ℕ) : Set HField :=
    {h | (ambCodeN p k s m h).1.2.2.1 = false ∧ (ambCodeN p k s m h).1.2.1.ready ∧
      (ambCodeN p k s (m + 1) h).1.2.2.1 = true}
  have hm_done : ∀ m, Measurable (fun h => (ambCodeN p k s m h).1.2.2.1) := fun m =>
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
      (measurable_ambCodeN p s hsamp m)
  have hm_word : ∀ m, Measurable (fun h => (ambCodeN p k s m h).1.2.1) := fun m =>
    (measurable_fst.comp (measurable_snd.comp measurable_fst)).comp (measurable_ambCodeN p s hsamp m)
  have hSm_m : ∀ m, MeasurableSet (S_m m) := fun m => (hm_done m) (measurableSet_singleton false)
  have hEconn_m : ∀ m, MeasurableSet (E_conn m) := fun m =>
    ((hSm_m m).inter ((hm_word m) N62_4.measurableSet_ready_word).compl).inter
      ((hm_done (m + 1)) (measurableSet_singleton true))
  have hEact_m : ∀ m, MeasurableSet (E_act m) := fun m =>
    ((hSm_m m).inter ((hm_word m) N62_4.measurableSet_ready_word)).inter
      ((hm_done (m + 1)) (measurableSet_singleton true))
  -- Measurable Markov field kernel `L_w (w : Word) : Measure HField` agreeing with `w.field k` on ordered words:
  let L_w : Word → Measure HField := fun w =>
    let μ := (N5_3.exists_word_field_kernel k hk.1).choose w
    if IsProbabilityMeasure μ then μ else Measure.dirac 0
  have hLw_m : Measurable L_w := by
    have hL0 := (N5_3.exists_word_field_kernel k hk.1).choose_spec.1
    have hprob_m : MeasurableSet {w : Word | IsProbabilityMeasure ((N5_3.exists_word_field_kernel k hk.1).choose w)} := by
      have heq : {w : Word | IsProbabilityMeasure ((N5_3.exists_word_field_kernel k hk.1).choose w)} =
          {w : Word | (N5_3.exists_word_field_kernel k hk.1).choose w univ = 1} := by
        ext w; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
      rw [heq]
      exact (Measure.measurable_coe MeasurableSet.univ |>.comp hL0) (measurableSet_singleton 1)
    exact Measurable.ite hprob_m hL0 measurable_const
  have hLw_p : ∀ w, IsProbabilityMeasure (L_w w) := fun w => by
    dsimp [L_w]; split_ifs with h <;> [exact h; infer_instance]
  have hLw_eq : ∀ w, w.ordered → L_w w = w.field k := fun w hw => by
    have h1 := (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 w hw
    haveI : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
    dsimp [L_w]; rw [h1, if_pos inferInstance]
  -- Replace `G` by measurable `G'` on the LHS!
  have hG_swap : P {h | F h ∈ A ∧ G h ∈ B} = P {h | F h ∈ A ∧ G' h ∈ B} := by
    refine measure_congr ?_
    filter_upwards [hGG'_ae] with h hEq
    exact propext (and_congr_right fun _ => by rw [hEq])
  rw [hG_swap]
  -- **3. Branch A (`E_conn m`) identity**:
  have hBranchA : ∀ m < N,
      P (E_conn m ∩ (F ⁻¹' A ∩ G' ⁻¹' B)) = ∫⁻ h in E_conn m ∩ F ⁻¹' A, K (F h) B ∂P := by
    intro m hmN
    let Z_m := ambHistCode p k s m
    let H_m : HField → HField := fun h => (ambCodeN p k s m h).2
    have hZm_m : Measurable Z_m := measurable_ambHistCode p s hsamp m
    have hHm_m : Measurable H_m := measurable_snd.comp (measurable_ambCodeN p s hsamp m)
    obtain ⟨hfresh, hord_ae⟩ := ambStep_fresh hk hp hreq hsamp m
    let K_m : (Fin (m + 1) → CursorCode) → Measure HField := fun z => L_w (z (Fin.last m)).2.1
    have hKm_m : Measurable K_m := hLw_m.comp ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply _))
    have hKm_p : ∀ z, IsProbabilityMeasure (K_m z) := fun z => hLw_p _
    have hfresh' : Given (P.restrict (S_m m)) Z_m H_m K_m := by
      refine ⟨hZm_m.aemeasurable, hHm_m.aemeasurable, hKm_m.aemeasurable,
        Eventually.of_forall hKm_p, fun A' B' hA' hB' => ?_⟩
      rw [hfresh.2.2.2.2 A' B' hA' hB']
      refine setLIntegral_congr_fun (hZm_m hA') ?_
      have h1 : ∀ᵐ h ∂P.restrict (S_m m), (Z_m h (Fin.last m)).2.1.ordered := by
        rw [ae_restrict_iff' (hSm_m m)]; exact hord_ae
      filter_upwards [h1] with h ho _
      exact congrArg (fun μ => μ B') (hLw_eq _ ho).symm
    let Z_conn : Set (Fin (m + 1) → CursorCode) :=
      {z | (z (Fin.last m)).2.2.1 = false ∧ ¬ (z (Fin.last m)).2.1.ready ∧
        forwardDist s (z (Fin.last m)).2.1 = ⊤}
    have hZconn_m : MeasurableSet Z_conn := by
      have hm1 : Measurable (fun z : Fin (m + 1) → CursorCode => (z (Fin.last m)).2.2.1) :=
        (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply _)
      have hm2 : Measurable (fun z : Fin (m + 1) → CursorCode => (z (Fin.last m)).2.1) :=
        (measurable_fst.comp measurable_snd).comp (measurable_pi_apply _)
      exact ((hm1 (measurableSet_singleton false)).inter (hm2 N62_4.measurableSet_ready_word).compl).inter
        (((measurable_forwardDist s).comp hm2) (measurableSet_singleton ⊤))
    let U_conn : (Fin (m + 1) → CursorCode) → Curve := fun z =>
      N1_1J.joinC ((z (Fin.last m)).2.2.2, N42_1RecordOperations.mapCurve (z (Fin.last m)).1 (alongRay s))
    have hUconn_m : Measurable U_conn :=
      N1_1J.measurable_joinC.comp
        (((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply _)).prodMk
          (N42_1RecordOperations.measurable_mapCurve.comp
            ((measurable_fst.comp (measurable_pi_apply _)).prodMk measurable_const)))
    have hEconn_iff : ∀ h, h ∈ E_conn m ↔ h ∈ S_m m ∧ Z_m h ∈ Z_conn := fun h => by
      have hstep : ambCodeN p k s (m + 1) h = stepCode k s (ambCodeN p k s m h) :=
        Function.iterate_succ_apply' _ m _
      simp only [E_conn, S_m, Z_conn, Z_m, ambHistCode, Fin.val_last, mem_setOf_eq, hstep]
      constructor
      · rintro ⟨hd0, hnr, hd1⟩
        refine ⟨hd0, hd0, hnr, ?_⟩
        by_contra hne; unfold stepCode at hd1; simp [hd0, hnr, hne] at hd1
      · rintro ⟨hd0, -, hnr, htop⟩
        refine ⟨hd0, hnr, ?_⟩; unfold stepCode; simp [hd0, hnr, htop]
    have hF_conn : ∀ h ∈ E_conn m, F h = U_conn (Z_m h) := fun h hh => by
      have hstep : ambCodeN p k s (m + 1) h = stepCode k s (ambCodeN p k s m h) :=
        Function.iterate_succ_apply' _ m _
      have hsub : ambCodeN p k s N h = (stepCode k s)^[N - (m + 1)] (ambCodeN p k s (m + 1) h) := by
        unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmN]
      have hd1 : (ambCodeN p k s (m + 1) h).1.2.2.1 = true := hh.2.2
      rw [show F h = (ambCodeN p k s N h).1.2.2.2 from rfl, hsub, stepCode_iterate_done k s _ _ hd1, hstep]
      have htop : forwardDist s (ambCodeN p k s m h).1.2.1 = ⊤ := ((hEconn_iff h).1 hh).2.2.2
      simp only [stepCode, hh.1, hh.2.1, htop, ↓reduceIte, U_conn, Z_m, ambHistCode, Fin.val_last]
    let ac_A : (Fin (m + 1) → CursorCode) → ℝ × ℝ := fun z =>
      affFactorCode (wallChart s.opp (U_conn z), (z (Fin.last m)).1)
    have hac_A_m : Measurable ac_A :=
      measurable_affFactorCode.comp
        (((N3_2.measurable_wallChart s.opp).comp hUconn_m).prodMk (measurable_fst.comp (measurable_pi_apply _)))
    let Φ_A : (Fin (m + 1) → CursorCode) × HField → HField := fun p' =>
      shift (pullAdd hWin (affMap (ac_A p'.1).1 (ac_A p'.1).2) (fun _ => 0) p'.2) (s.sign * (2 * lp k))
    have hΦA_m : Measurable Φ_A :=
      (N25_2.measurable_add_fld _).comp (measurable_pullAdd_affine.comp ((hac_A_m.comp measurable_fst).prodMk measurable_snd))
    -- **Borel measurable good set `GoodA` on `Fin (m + 1) → CursorCode`!**
    let GoodA : Set (Fin (m + 1) → CursorCode) :=
      {z | z ∈ Z_conn →
        (z (Fin.last m)).2.1.ordered ∧ U_conn z ∈ GoodU p s ∧ 0 < (ac_A z).1 ∧
        ∫⁻ x : ℝ, ENNReal.ofReal |(afterUpWordCode p k s (U_conn z)).heights k x -
          ((z (Fin.last m)).2.1.heights k ((ac_A z).1 * x + (ac_A z).2) + s.sign * (2 * lp k))| = 0}
    have hGoodA_m : MeasurableSet GoodA := by
      have hm_w : Measurable (fun z : Fin (m + 1) → CursorCode => (z (Fin.last m)).2.1) :=
        (measurable_fst.comp measurable_snd).comp (measurable_pi_apply _)
      have hm_int : Measurable fun z : Fin (m + 1) → CursorCode =>
          ∫⁻ x : ℝ, ENNReal.ofReal |(afterUpWordCode p k s (U_conn z)).heights k x -
            ((z (Fin.last m)).2.1.heights k ((ac_A z).1 * x + (ac_A z).2) + s.sign * (2 * lp k))| := by
        have h1 : Measurable fun q : (Fin (m + 1) → CursorCode) × ℝ =>
            (afterUpWordCode p k s (U_conn q.1)).heights k q.2 :=
          (N42_1WordReads.measurable_heights k).comp
            (measurable_snd.prodMk ((measurable_afterUpWordCode p k s).comp (hUconn_m.comp measurable_fst)))
        have h2 : Measurable fun q : (Fin (m + 1) → CursorCode) × ℝ =>
            (q.1 (Fin.last m)).2.1.heights k ((ac_A q.1).1 * q.2 + (ac_A q.1).2) + s.sign * (2 * lp k) :=
          ((N42_1WordReads.measurable_heights k).comp
            ((((measurable_fst.comp (hac_A_m.comp measurable_fst)).mul measurable_snd).add
              (measurable_snd.comp (hac_A_m.comp measurable_fst))).prodMk
              (hm_w.comp measurable_fst))).add measurable_const
        exact (ENNReal.measurable_ofReal.comp (h1.sub h2).abs).lintegral_prod_right'
      have hinner : MeasurableSet {z | (z (Fin.last m)).2.1.ordered ∧ U_conn z ∈ GoodU p s ∧ 0 < (ac_A z).1 ∧
          ∫⁻ x : ℝ, ENNReal.ofReal |(afterUpWordCode p k s (U_conn z)).heights k x -
            ((z (Fin.last m)).2.1.heights k ((ac_A z).1 * x + (ac_A z).2) + s.sign * (2 * lp k))| = 0} :=
        (((hm_w measurableSet_ordered_word).inter (hUconn_m (measurableSet_GoodU p s))).inter
          (measurableSet_lt measurable_const (measurable_fst.comp hac_A_m))).inter
          (hm_int (measurableSet_singleton 0))
      have he : GoodA = Z_connᶜ ∪ {z | (z (Fin.last m)).2.1.ordered ∧ U_conn z ∈ GoodU p s ∧ 0 < (ac_A z).1 ∧
          ∫⁻ x : ℝ, ENNReal.ofReal |(afterUpWordCode p k s (U_conn z)).heights k x -
            ((z (Fin.last m)).2.1.heights k ((ac_A z).1 * x + (ac_A z).2) + s.sign * (2 * lp k))| = 0} := by
        ext z; simp only [GoodA, mem_setOf_eq, mem_union, mem_compl_iff]; exact imp_iff_not_or
      rw [he]; exact hZconn_m.compl.union hinner
    -- Verify `G' h = Φ_A (Z_m h, H_m h)`, `K (F h) = afterUpFieldCode ...`, and `Z_m h ∈ GoodA` for `P`-a.e. `h ∈ E_conn m`!
    have hGA_ae : ∀ᵐ h ∂P, h ∈ E_conn m →
        G' h = Φ_A (Z_m h, H_m h) ∧ K (F h) = afterUpFieldCode p k hk.1 s (U_conn (Z_m h)) ∧ Z_m h ∈ GoodA := by
      filter_upwards [hterm, ambCursor_terminates hk hp hend hreq hopp hsamp, hord_ae] with h htg hterm2 hord hh
      obtain ⟨m', hm'N, hm'0, hm'1, hcm0, -, hcw, hch, -, -, hUs, hUh, hUopp, hqU, hqUs, -, hdesc, -, -, -, -, hconn_br, -⟩ := htg
      have hmm' : m' = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd_m : (ambCodeN p k s m h).1.2.2.1 = true := by
            have : ambCodeN p k s m h = (stepCode k s)^[m - (m' + 1)] (ambCodeN p k s (m' + 1) h) := by
              unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt]
            rw [this, stepCode_iterate_done k s _ _ hm'1]; exact hm'1
          exact absurd (hh.1.symm.trans hd_m) (by decide)
        · have hd_m' : (ambCodeN p k s m' h).1.2.2.1 = true := by
            have : ambCodeN p k s m' h = (stepCode k s)^[m' - (m + 1)] (ambCodeN p k s (m + 1) h) := by
              unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt]
            rw [this, stepCode_iterate_done k s _ _ hh.2.2]; exact hh.2.2
          exact absurd (hm'0.symm.trans hd_m') (by decide)
      subst hmm'
      have hnr_c : ¬ (ambCursor p k s h m').w.ready := hcw ▸ hh.2.1
      obtain ⟨a, b, ha0, -, hch_eq, hinp_eq, S, hSfin, hSm, hbd_eq⟩ := hconn_br hnr_c
      have hFU : F h = U_conn (Z_m h) := hF_conn h hh
      have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hUs hUh.1 hUh.2.1 hUh.2.2
        (fun hm' => Set.disjoint_left.1 hUopp hm' (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
      have hq_wc : ∀ z : N42_1ChartRead.K, wallChart s.opp (U_conn (Z_m h)) z = (incident (F h) s.opp.sign).chart z := fun z => by
        rw [← hFU]; have := N3_2.wallChart_spec hsp z.2; rwa [N3_2.fill_at _ z.2] at this
      have hc_wc : ∀ z : N42_1ChartRead.K, (Z_m h (Fin.last m')).1 z = (ambCursor p k s h m').chart z := fun z =>
        (hterm2.1 m').2.2.2.2.1 z
      have hq_inj : ∀ z₁ ∈ H, ∀ z₂ ∈ H, wallChart s.opp (U_conn (Z_m h)) ⟨pt z₁, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ =
          wallChart s.opp (U_conn (Z_m h)) ⟨pt z₂, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ → z₁ = z₂ := fun z₁ hz₁ z₂ hz₂ heq => by
        rw [hq_wc, hq_wc] at heq
        exact (N4_5J.pocket_facts hqU).2.2.1 hz₁ hz₂ (congrArg value heq)
      have hac_eq : ac_A (Z_m h) = (a, s.opp.sign * b) := by
        refine affFactorCode_eq_of_inj_q ha0 hq_inj fun z => ?_
        rw [hq_wc z, hc_wc, hch_eq z.2]; rfl
      refine ⟨?_, ?_, fun _ => ?_⟩
      · rw [show G' h = R_inp (F h, h) from rfl, hR_inp_eq (F h) h hUs hUh hUopp, hinp_eq]
        simp only [Φ_A, hac_eq, affMap, if_pos ha0, H_m, hch]
      · rw [← hFU]; exact (afterUpFieldCode_eq hk.1 hp hreq hUs hUh hUopp hdesc).symm
      · have hU_good : U_conn (Z_m h) ∈ GoodU p s := by
          rw [← hFU]
          have hrem := remCode_eq_physRemaining hUs hUh hUopp hdesc
          refine ⟨hUs, hUh, hUopp, hrem.symm ▸ hdesc.1, hrem.symm ▸ hdesc.2.1, ?_⟩
          refine (lintegral_eq_zero_iff (by fun_prop : Measurable fun r => ENNReal.ofReal _)).2 ?_
          filter_upwards [hdesc.2.2, ae_restrict_mem measurableSet_Ioi] with r h1 hr
          rw [hrem, h1, exposedCode_eq_physExposed hUs hUh hUopp hr, sub_self, abs_zero, ENNReal.ofReal_zero]
        refine ⟨hord hh.1, hU_good, by rw [hac_eq]; exact ha0, ?_⟩
        refine (lintegral_eq_zero_iff (by
          have h1 : Measurable fun x : ℝ => (afterUpWordCode p k s (U_conn (Z_m h))).heights k x :=
            (N42_1WordReads.measurable_heights k).comp (measurable_id.prodMk measurable_const)
          have h2 : Measurable fun x : ℝ => (Z_m h (Fin.last m')).2.1.heights k ((ac_A (Z_m h)).1 * x + (ac_A (Z_m h)).2) + s.sign * (2 * lp k) :=
            ((N42_1WordReads.measurable_heights k).comp
              (((measurable_const.mul measurable_id).add measurable_const).prodMk measurable_const)).add measurable_const
          exact ENNReal.measurable_ofReal.comp (h1.sub h2).abs)).2 ?_
        have hS_null : volume S = 0 := hSfin.measure_zero volume
        filter_upwards [compl_mem_ae_iff.2 hS_null] with x hxS
        rw [← hFU, afterUpWordCode_eq k hp hreq hUs hUh hUopp hdesc, hFU, hac_eq, hcw, ← hFU,
          hbd_eq x hxS, sub_self, abs_zero, ENNReal.ofReal_zero]
    -- Push LHS through `lintegral_given`!
    let ψ_A : (Fin (m + 1) → CursorCode) × HField → ℝ≥0∞ :=
      ({p' : (Fin (m + 1) → CursorCode) × HField | p'.1 ∈ Z_conn ∧ U_conn p'.1 ∈ A ∧ Φ_A p' ∈ B}).indicator 1
    have hψA_m : Measurable ψ_A :=
      measurable_const.indicator (((hZconn_m.preimage measurable_fst).inter ((hUconn_m hA).preimage measurable_fst)).inter (hΦA_m hB))
    have hLHS : P (E_conn m ∩ (F ⁻¹' A ∩ G' ⁻¹' B)) = ∫⁻ h, ψ_A (Z_m h, H_m h) ∂(P.restrict (S_m m)) := by
      rw [← lintegral_indicator_one ((hEconn_m m).inter ((hFm hA).inter (hG'm hB))),
        ← lintegral_indicator (hSm_m m)]
      refine lintegral_congr_ae ?_
      filter_upwards [hGA_ae] with h hG
      by_cases hE : h ∈ E_conn m
      · have hS : h ∈ S_m m := hE.1
        have hZ : Z_m h ∈ Z_conn := ((hEconn_iff h).1 hE).2
        have hFU : F h = U_conn (Z_m h) := hF_conn h hE
        have hGh : G' h = Φ_A (Z_m h, H_m h) := (hG hE).1
        simp only [Set.indicator, hS, ↓reduceIte, hE, mem_inter_iff, mem_preimage, true_and, ψ_A,
          mem_setOf_eq, hZ, hFU, hGh]
      · by_cases hS : h ∈ S_m m
        · have hnotZ : Z_m h ∉ Z_conn := fun hZ => hE ((hEconn_iff h).2 ⟨hS, hZ⟩)
          simp only [Set.indicator, hS, ↓reduceIte, hE, mem_inter_iff, false_and, ψ_A, mem_setOf_eq, hnotZ]
        · simp only [Set.indicator, hS, ↓reduceIte, hE, mem_inter_iff, false_and]
    rw [hLHS, lintegral_given hfresh' hZm_m hHm_m hKm_m hKm_p hψA_m]
    -- Push `GoodA` (Borel!) onto `(P.restrict (S_m m)).map Z_m` via `Measure.map_apply`!
    have hGoodA_z : ∀ᵐ z ∂(P.restrict (S_m m)).map Z_m, z ∈ GoodA := by
      rw [ae_iff, Measure.map_apply hZm_m hGoodA_m.compl, Measure.restrict_apply' (hSm_m m)]
      refine measure_mono_null (fun h hh => ?_) (ae_iff.1 hGA_ae)
      intro hG; apply hh.1; intro hZ
      exact (hG ((hEconn_iff h).2 ⟨hh.2, hZ⟩)).2.2 hZ
    have hinner_ae : ∀ᵐ z ∂(P.restrict (S_m m)).map Z_m,
        ∫⁻ H', ψ_A (z, H') ∂K_m z =
          ({z | z ∈ Z_conn ∧ U_conn z ∈ A}).indicator (fun z => afterUpFieldCode p k hk.1 s (U_conn z) B) z := by
      filter_upwards [hGoodA_z] with z hz
      by_cases hZA : z ∈ Z_conn ∧ U_conn z ∈ A
      · simp only [Set.indicator, mem_setOf_eq, hZA, ↓reduceIte, ψ_A, true_and]
        obtain ⟨hord, hUgood, ha0, hint0⟩ := hz hZA.1
        rw [hLw_eq _ hord]
        have hdesc := goodU_physDescribes hUgood
        have hwc_eq := afterUpWordCode_eq k hp hreq hUgood.1 hUgood.2.1 hUgood.2.2.1 hdesc
        have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hUgood.1 hUgood.2.1.1 hUgood.2.1.2.1 hUgood.2.1.2.2
          (fun hm' => Set.disjoint_left.1 hUgood.2.2.1 hm' (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
        have hq_s : (incident (U_conn z) s.opp.sign).side = s.opp :=
          N6_6.side_eq_of_sign (N6_6.ispec_sign hsp) (by cases s <;> simp [Side.opp, Side.sign])
        have hw'_ord : (afterUpWordCode p k s (U_conn z)).ordered := by
          rw [hwc_eq]; exact Profile.wordFor_ordered (Profile.afterUp_valid hp hdesc.1 hUgood.1 hUgood.2.1 hUgood.2.2.1 hsp.1 hq_s) k _
        let S_z : Set ℝ := (afterUpWordCode p k s (U_conn z)).marks ∪
          (fun x : ℝ => (ac_A z).1 * x + (ac_A z).2) ⁻¹' (z (Fin.last m)).2.1.marks
        have hSz_fin : S_z.Finite := (N4_1.marks_finite _).union
          ((N4_1.marks_finite _).preimage fun x₁ _ x₂ _ h => mul_left_cancel₀ ha0.ne' (add_right_cancel h))
        have hbd_z : ∀ x ∉ S_z, (afterUpWordCode p k s (U_conn z)).heights k x =
            (z (Fin.last m)).2.1.heights k ((ac_A z).1 * x + (ac_A z).2) + s.sign * (2 * lp k) := by
          refine eq_off_finite_of_lintegral_zero (S := S_z)
            (fun x hx => word_heights_locally_constant hw'_ord k x (fun hm => hx (Or.inl hm)))
            (fun x hx => ?_) hint0 (by
              have h1 : Measurable fun x : ℝ => (afterUpWordCode p k s (U_conn z)).heights k x :=
                (N42_1WordReads.measurable_heights k).comp (measurable_id.prodMk measurable_const)
              have h2 : Measurable fun x : ℝ => (z (Fin.last m)).2.1.heights k ((ac_A z).1 * x + (ac_A z).2) + s.sign * (2 * lp k) :=
                ((N42_1WordReads.measurable_heights k).comp
                  (((measurable_const.mul measurable_id).add measurable_const).prodMk measurable_const)).add measurable_const
              exact ENNReal.measurable_ofReal.comp (h1.sub h2).abs)
          have hloc := word_heights_locally_constant hord k ((ac_A z).1 * x + (ac_A z).2) (fun hm => hx (Or.inr hm))
          have hct : ContinuousAt (fun y : ℝ => (ac_A z).1 * y + (ac_A z).2) x :=
            ((continuous_const.mul continuous_id).add continuous_const).continuousAt
          filter_upwards [hct.tendsto.eventually hloc] with y hy; rw [hy]
        have hlaw := gff_pullAdd_affine_shift (P := (z (Fin.last m)).2.1.field k) (H := id)
          (N7_1H.finite_marks _) (N7_1F.gff_word k _) (N7_1F.mean_spec k _) ha0 hSz_fin subset_union_left hbd_z
        have hKeq := afterUpFieldCode_eq hk.1 hp hreq hUgood.1 hUgood.2.1 hUgood.2.2.1 hdesc
        have hmap_B : ((z (Fin.last m)).2.1.field k) {H' | Φ_A (z, H') ∈ B} =
            afterUpFieldCode p k hk.1 s (U_conn z) B := by
          rw [hKeq, ← hwc_eq, ← hlaw, Measure.map_apply (hΦA_m.comp (measurable_const.prodMk measurable_id)) hB]
          congr 1; ext H'; simp only [mem_preimage, mem_setOf_eq, Φ_A, affMap, if_pos ha0, id_eq]
        rw [← hmap_B, ← lintegral_indicator_one ((hΦA_m.comp (measurable_const.prodMk measurable_id)) hB)]
        rfl
      · simp only [Set.indicator, mem_setOf_eq, hZA, ↓reduceIte, ψ_A]
        have h0 : ∀ H', (if z ∈ Z_conn ∧ U_conn z ∈ A ∧ Φ_A (z, H') ∈ B then (1 : ℝ≥0∞) else 0) = 0 := fun H' =>
          if_neg (fun ⟨h1, h2, _⟩ => hZA ⟨h1, h2⟩)
        simp [h0]
    rw [lintegral_congr_ae hinner_ae,
      lintegral_map ((Measure.measurable_coe hB |>.comp ((measurable_afterUpFieldCode p hk.1 s).comp hUconn_m)).indicator
        (hZconn_m.inter (hUconn_m hA))) hZm_m,
      ← lintegral_indicator (hSm_m m), ← lintegral_indicator ((hEconn_m m).inter (hFm hA))]
    refine lintegral_congr_ae ?_
    filter_upwards [hGA_ae] with h hG
    by_cases hE : h ∈ E_conn m
    · have hS : h ∈ S_m m := hE.1
      have hZ : Z_m h ∈ Z_conn := ((hEconn_iff h).1 hE).2
      have hFU : F h = U_conn (Z_m h) := hF_conn h hE
      have hKe : K (F h) = afterUpFieldCode p k hk.1 s (U_conn (Z_m h)) := (hG hE).2.1
      by_cases hFA : F h ∈ A <;> simp [Set.indicator, hS, hE, hZ, hFU, hFA, hKe]
    · by_cases hS : h ∈ S_m m
      · have hnotZ : Z_m h ∉ Z_conn := fun hZ => hE ((hEconn_iff h).2 ⟨hS, hZ⟩)
        simp [Set.indicator, hS, hE, hnotZ]
      · simp [Set.indicator, hS, hE]
  -- **4. Branch B (`E_act m`) identity**:
  have hBranchB : ∀ m < N,
      P (E_act m ∩ (F ⁻¹' A ∩ G' ⁻¹' B)) = ∫⁻ h in E_act m ∩ F ⁻¹' A, K (F h) B ∂P := by
    intro m hmN
    let Z_m := ambHistCode p k s m
    let H_m : HField → HField := fun h => (ambCodeN p k s m h).2
    have hZm_m : Measurable Z_m := measurable_ambHistCode p s hsamp m
    have hHm_m : Measurable H_m := measurable_snd.comp (measurable_ambCodeN p s hsamp m)
    obtain ⟨hfresh, hord_ae⟩ := ambStep_fresh hk hp hreq hsamp m
    let K_m : (Fin (m + 1) → CursorCode) → Measure HField := fun z => L_w (z (Fin.last m)).2.1
    have hKm_m : Measurable K_m := hLw_m.comp ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply _))
    have hKm_p : ∀ z, IsProbabilityMeasure (K_m z) := fun z => hLw_p _
    have hfresh' : Given (P.restrict (S_m m)) Z_m H_m K_m := by
      refine ⟨hZm_m.aemeasurable, hHm_m.aemeasurable, hKm_m.aemeasurable,
        Eventually.of_forall hKm_p, fun A' B' hA' hB' => ?_⟩
      rw [hfresh.2.2.2.2 A' B' hA' hB']
      refine setLIntegral_congr_fun (hZm_m hA') ?_
      have h1 : ∀ᵐ h ∂P.restrict (S_m m), (Z_m h (Fin.last m)).2.1.ordered := by
        rw [ae_restrict_iff' (hSm_m m)]; exact hord_ae
      filter_upwards [h1] with h ho _
      exact congrArg (fun μ => μ B') (hLw_eq _ ho).symm
    let Z_act : Set (Fin (m + 1) → CursorCode) :=
      {z | (z (Fin.last m)).2.2.1 = false ∧ (z (Fin.last m)).2.1.ready}
    have hZact_m : MeasurableSet Z_act :=
      (((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply _))
        (measurableSet_singleton false)).inter
        (((measurable_fst.comp measurable_snd).comp (measurable_pi_apply _)) N62_4.measurableSet_ready_word)
    let U_act : (Fin (m + 1) → CursorCode) × Curve → Curve := fun zc =>
      N1_1J.joinC ((zc.1 (Fin.last m)).2.2.2, N42_1RecordOperations.mapCurve (zc.1 (Fin.last m)).1 zc.2)
    have hUact_m : Measurable U_act :=
      N1_1J.measurable_joinC.comp
        ((((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply _)).comp measurable_fst).prodMk
          (N42_1RecordOperations.measurable_mapCurve.comp
            (((measurable_fst.comp (measurable_pi_apply _)).comp measurable_fst).prodMk measurable_snd)))
    let ac_B : (Fin (m + 1) → CursorCode) × Curve → ℝ × ℝ := fun zc =>
      affFactorCode (wallChart s.opp (U_act zc),
        N42_1RecordOperations.compCode ((zc.1 (Fin.last m)).1, wallChart s.opp zc.2))
    have hac_B_m : Measurable ac_B :=
      measurable_affFactorCode.comp
        (((N3_2.measurable_wallChart s.opp).comp hUact_m).prodMk
          (N42_1RecordOperations.measurable_compCode.comp
            (((measurable_fst.comp (measurable_pi_apply _)).comp measurable_fst).prodMk
              ((N3_2.measurable_wallChart s.opp).comp measurable_snd))))
    let Φ_B : ((Fin (m + 1) → CursorCode) × Curve) × HField → HField := fun p' =>
      shift (pullAdd hWin (affMap (ac_B p'.1).1 (ac_B p'.1).2) (fun _ => 0) (R_inp (p'.1.2, p'.2)))
        (s.sign * (2 * lp k))
    have hΦB_m : Measurable Φ_B :=
      (N25_2.measurable_add_fld _).comp
        (measurable_pullAdd_affine.comp
          ((hac_B_m.comp measurable_fst).prodMk (hR_inp_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    let pieceOf : (Fin (m + 1) → CursorCode) × HField → Curve := fun p' =>
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, (p'.1 (Fin.last m)).2.1, p'.2)))
    have hpiece_m : Measurable pieceOf :=
      PathMeasurable.measurable_ofRaw.comp (PathMeasurable.measurable_raw.comp
        (hsamp.1.comp (measurable_const.prodMk
          (((measurable_fst.comp measurable_snd).comp (measurable_pi_apply _) |>.comp measurable_fst).prodMk measurable_snd))))
    let lifeTop : Set ((Fin (m + 1) → CursorCode) × HField) :=
      {p' | (sampleStage (k, (p'.1 (Fin.last m)).2.1, p'.2)).life = ⊤}
    have hlifeTop_m : MeasurableSet lifeTop :=
      (PathMeasurable.measurable_life.comp (hsamp.1.comp (measurable_const.prodMk
        (((measurable_fst.comp measurable_snd).comp (measurable_pi_apply _) |>.comp measurable_fst).prodMk measurable_snd))))
        (measurableSet_singleton ⊤)
    have hEact_iff : ∀ h, h ∈ E_act m ↔ h ∈ S_m m ∧ Z_m h ∈ Z_act ∧ (Z_m h, H_m h) ∈ lifeTop := fun h => by
      have hstep : ambCodeN p k s (m + 1) h = stepCode k s (ambCodeN p k s m h) :=
        Function.iterate_succ_apply' _ m _
      simp only [E_act, S_m, Z_act, lifeTop, Z_m, H_m, ambHistCode, Fin.val_last, mem_setOf_eq, hstep]
      constructor
      · rintro ⟨hd0, hrdy, hd1⟩
        refine ⟨hd0, ⟨hd0, hrdy⟩, ?_⟩
        by_contra hne; unfold stepCode at hd1; simp [hd0, hrdy, hne] at hd1
      · rintro ⟨hd0, ⟨-, hrdy⟩, htop⟩
        refine ⟨hd0, hrdy, ?_⟩; unfold stepCode; simp [hd0, hrdy, htop]
    have hF_act : ∀ h ∈ E_act m, F h = U_act (Z_m h, pieceOf (Z_m h, H_m h)) := fun h hh => by
      have hstep : ambCodeN p k s (m + 1) h = stepCode k s (ambCodeN p k s m h) :=
        Function.iterate_succ_apply' _ m _
      have hsub : ambCodeN p k s N h = (stepCode k s)^[N - (m + 1)] (ambCodeN p k s (m + 1) h) := by
        unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmN]
      have hd1 : (ambCodeN p k s (m + 1) h).1.2.2.1 = true := hh.2.2
      rw [show F h = (ambCodeN p k s N h).1.2.2.2 from rfl, hsub, stepCode_iterate_done k s _ _ hd1, hstep]
      have htop : (sampleStage (k, (ambCodeN p k s m h).1.2.1, (ambCodeN p k s m h).2)).life = ⊤ :=
        ((hEact_iff h).1 hh).2.2
      simp only [stepCode, hh.1, hh.2.1, htop, ↓reduceIte, U_act, pieceOf, Z_m, H_m, ambHistCode, Fin.val_last]
    -- **Borel measurable good set `GoodB_zc` on `(Fin (m + 1) → CursorCode) × Curve`!**
    let Pole : Set Curve := {c | c.finish = pole}
    have hPole_m : MeasurableSet Pole := N1_1.measurable_finish (measurableSet_singleton pole)
    let GoodB_zc : Set ((Fin (m + 1) → CursorCode) × Curve) :=
      {zc | zc.1 ∈ Z_act → zc.2 ∈ Pole →
        zc.2.Simple ∧ halfChord zc.2 ∧ Disjoint zc.2.realTrace s.opp.ray ∧
        U_act zc ∈ GoodU p s ∧ 0 < (ac_B zc).1 ∧
        ∫⁻ x : ℝ, ENNReal.ofReal |(afterUpWordCode p k s (U_act zc)).heights k x -
          (pocketHeightsCode k s (zc.1 (Fin.last m)).2.1 zc.2 ((ac_B zc).1 * x + (ac_B zc).2) + s.sign * (2 * lp k))| = 0}
    have hGoodB_zc_m : MeasurableSet GoodB_zc := by
      have hm_w : Measurable (fun zc : (Fin (m + 1) → CursorCode) × Curve => (zc.1 (Fin.last m)).2.1) :=
        ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply _)).comp measurable_fst
      have hm_int : Measurable fun zc : (Fin (m + 1) → CursorCode) × Curve =>
          ∫⁻ x : ℝ, ENNReal.ofReal |(afterUpWordCode p k s (U_act zc)).heights k x -
            (pocketHeightsCode k s (zc.1 (Fin.last m)).2.1 zc.2 ((ac_B zc).1 * x + (ac_B zc).2) + s.sign * (2 * lp k))| := by
        have h1 : Measurable fun q : ((Fin (m + 1) → CursorCode) × Curve) × ℝ =>
            (afterUpWordCode p k s (U_act q.1)).heights k q.2 :=
          (N42_1WordReads.measurable_heights k).comp
            (measurable_snd.prodMk ((measurable_afterUpWordCode p k s).comp (hUact_m.comp measurable_fst)))
        have h2 : Measurable fun q : ((Fin (m + 1) → CursorCode) × Curve) × ℝ =>
            pocketHeightsCode k s (q.1.1 (Fin.last m)).2.1 q.1.2 ((ac_B q.1).1 * q.2 + (ac_B q.1).2) + s.sign * (2 * lp k) :=
          ((measurable_pocketHeightsCode k s).comp
            (((hm_w.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)).prodMk
              (((measurable_fst.comp (hac_B_m.comp measurable_fst)).mul measurable_snd).add
                (measurable_snd.comp (hac_B_m.comp measurable_fst))))).add measurable_const
        exact (ENNReal.measurable_ofReal.comp (h1.sub h2).abs).lintegral_prod_right'
      have hinner : MeasurableSet {zc : (Fin (m + 1) → CursorCode) × Curve |
          zc.2.Simple ∧ halfChord zc.2 ∧ Disjoint zc.2.realTrace s.opp.ray ∧
          U_act zc ∈ GoodU p s ∧ 0 < (ac_B zc).1 ∧
          ∫⁻ x : ℝ, ENNReal.ofReal |(afterUpWordCode p k s (U_act zc)).heights k x -
            (pocketHeightsCode k s (zc.1 (Fin.last m)).2.1 zc.2 ((ac_B zc).1 * x + (ac_B zc).2) + s.sign * (2 * lp k))| = 0} :=
        (((((measurable_snd measurableSet_simple_curve).inter (measurable_snd measurableSet_halfChord)).inter
          (measurable_snd (measurableSet_disjoint_ray s.opp))).inter (hUact_m (measurableSet_GoodU p s))).inter
          (measurableSet_lt measurable_const (measurable_fst.comp hac_B_m))).inter
          (hm_int (measurableSet_singleton 0))
      have he : GoodB_zc = ((hZact_m.preimage measurable_fst).inter (hPole_m.preimage measurable_snd))ᶜ ∪
          {zc | zc.2.Simple ∧ halfChord zc.2 ∧ Disjoint zc.2.realTrace s.opp.ray ∧
            U_act zc ∈ GoodU p s ∧ 0 < (ac_B zc).1 ∧
            ∫⁻ x : ℝ, ENNReal.ofReal |(afterUpWordCode p k s (U_act zc)).heights k x -
              (pocketHeightsCode k s (zc.1 (Fin.last m)).2.1 zc.2 ((ac_B zc).1 * x + (ac_B zc).2) + s.sign * (2 * lp k))| = 0} := by
        ext zc; simp only [GoodB_zc, mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage]
        tauto
      rw [he]
      exact (((hZact_m.preimage measurable_fst).inter (hPole_m.preimage measurable_snd)).compl).union hinner
    -- Verify `G' h = Φ_B ...`, `K (F h) = afterUpFieldCode ...`, and `(Z_m h, pieceOf (Z_m h, H_m h)) ∈ GoodB_zc` on `E_act m`!
    have hGB_ae : ∀ᵐ h ∂P, h ∈ E_act m →
        G' h = Φ_B ((Z_m h, pieceOf (Z_m h, H_m h)), H_m h) ∧
        K (F h) = afterUpFieldCode p k hk.1 s (U_act (Z_m h, pieceOf (Z_m h, H_m h))) ∧
        (Z_m h, pieceOf (Z_m h, H_m h)) ∈ GoodB_zc := by
      filter_upwards [hterm, ambCursor_terminates hk hp hend hreq hopp hsamp] with h htg hterm2 hh
      obtain ⟨m', hm'N, hm'0, hm'1, hcm0, -, hcw, hch, -, -, hUs, hUh, hUopp, hqU, -, -, hdesc, -, -, -, -, -, hact_br⟩ := htg
      have hmm' : m' = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd_m : (ambCodeN p k s m h).1.2.2.1 = true := by
            have : ambCodeN p k s m h = (stepCode k s)^[m - (m' + 1)] (ambCodeN p k s (m' + 1) h) := by
              unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt]
            rw [this, stepCode_iterate_done k s _ _ hm'1]; exact hm'1
          exact absurd (hh.1.symm.trans hd_m) (by decide)
        · have hd_m' : (ambCodeN p k s m' h).1.2.2.1 = true := by
            have : ambCodeN p k s m' h = (stepCode k s)^[m' - (m + 1)] (ambCodeN p k s (m + 1) h) := by
              unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt]
            rw [this, stepCode_iterate_done k s _ _ hh.2.2]; exact hh.2.2
          exact absurd (hm'0.symm.trans hd_m') (by decide)
      subst hmm'
      have hrdy_c : (ambCursor p k s h m').w.ready := hcw ▸ hh.2.1
      obtain ⟨hlife_top, hpm_of, hpm_s, a, b, ha0, -, hch_eq, hinp_eq, S, hSfin, hSm, hbd_eq⟩ := hact_br hrdy_c
      have hFU : F h = U_act (Z_m h, pieceOf (Z_m h, H_m h)) := hF_act h hh
      have hgood_m := (hterm2.1 m').2.2.2.2.2.2 hcm0 hrdy_c
      set a_m := sampleStage (k, (ambCursor p k s h m').w, (ambCursor p k s h m').h)
      have hpc_eq : pieceOf (Z_m h, H_m h) = a_m.path := by
        have hgood_a := PathMeasurable.good_of_generated hgood_m.1.1
        have h1 : a_m = sampleStage (k, (Z_m h (Fin.last m')).2.1, H_m h) := by
          simp only [a_m, Z_m, H_m, ambHistCode, Fin.val_last, hcw, hch]
        rw [← h1]; exact (PathMeasurable.path_eq_ofRaw hgood_a).symm
      obtain ⟨ha_st, ha_fn, ha_sub, ha_simp, -⟩ :=
        N42_1InfiniteGeometry.infinite_geometry hgood_m.1.1 hgood_m.2.2.1 hlife_top
      have ha_hc : halfChord a_m.path := ⟨ha_sub, ha_st, ha_fn⟩
      have ha_opp : Disjoint a_m.path.realTrace s.opp.ray := hgood_m.2.1
      have hspU := N9_8.incident_spec (N6_6Pocket.exists_ispec hUs hUh.1 hUh.2.1 hUh.2.2
        (fun hm' => Set.disjoint_left.1 hUopp hm' (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
      have hspA := N9_8.incident_spec (N6_6Pocket.exists_ispec ha_simp ha_hc.1 ha_hc.2.1 ha_hc.2.2
        (fun hm' => Set.disjoint_left.1 ha_opp hm' (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
      have hq_wc : ∀ z : N42_1ChartRead.K, wallChart s.opp (U_act (Z_m h, a_m.path)) z = (incident (F h) s.opp.sign).chart z := fun z => by
        rw [← hpc_eq, ← hFU]; have := N3_2.wallChart_spec hspU z.2; rwa [N3_2.fill_at _ z.2] at this
      have hp_wc : ∀ z : N42_1ChartRead.K, wallChart s.opp a_m.path z = (incident a_m.path s.opp.sign).chart z := fun z => by
        have := N3_2.wallChart_spec hspA z.2; rwa [N3_2.fill_at _ z.2] at this
      have hc_wc : ∀ z : N42_1ChartRead.K, (Z_m h (Fin.last m')).1 z = (ambCursor p k s h m').chart z := fun z =>
        (hterm2.1 m').2.2.2.2.1 z
      have hcomp_wc : ∀ z : N42_1ChartRead.K,
          N42_1RecordOperations.compCode ((Z_m h (Fin.last m')).1, wallChart s.opp a_m.path) z =
            (ambCursor p k s h m').chart ((incident a_m.path s.opp.sign).chart z.1) := fun z => by
        have hpm_cl : ∀ w : N42_1ChartRead.K, wallChart s.opp a_m.path w ∈ closure half := fun w => by
          rw [hp_wc w]; exact hpm_of.2.2.2.2.1.1.1.1.2.2.1.mapsTo w.2
        rw [N42_1RecordOperations.compCode_eq hpm_cl z, hc_wc, hp_wc]
      have hq_inj : ∀ z₁ ∈ H, ∀ z₂ ∈ H,
          wallChart s.opp (U_act (Z_m h, a_m.path)) ⟨pt z₁, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ =
          wallChart s.opp (U_act (Z_m h, a_m.path)) ⟨pt z₂, N1_1.pt_mem_cl (subset_closure ‹_›)⟩ → z₁ = z₂ := fun z₁ hz₁ z₂ hz₂ heq => by
        rw [hq_wc, hq_wc] at heq
        exact (N4_5J.pocket_facts hqU).2.2.1 hz₁ hz₂ (congrArg value heq)
      have hac_eq : ac_B (Z_m h, a_m.path) = (a, s.opp.sign * b) := by
        refine affFactorCode_eq_of_inj_q ha0 hq_inj fun z => ?_
        rw [hq_wc z, hcomp_wc, hch_eq z.2]; rfl
      refine ⟨?_, ?_, fun _ _ => ?_⟩
      · rw [show G' h = R_inp (F h, h) from rfl, hR_inp_eq (F h) h hUs hUh hUopp, hinp_eq, hpc_eq]
        simp only [Φ_B, hac_eq, affMap, if_pos ha0, H_m, hch]
        rw [hR_inp_eq a_m.path (ambCursor p k s h m').h ha_simp ha_hc ha_opp]
      · rw [← hFU]; exact (afterUpFieldCode_eq hk.1 hp hreq hUs hUh hUopp hdesc).symm
      · rw [hpc_eq]
        have hU_good : U_act (Z_m h, a_m.path) ∈ GoodU p s := by
          rw [← hpc_eq, ← hFU]
          have hrem := remCode_eq_physRemaining hUs hUh hUopp hdesc
          refine ⟨hUs, hUh, hUopp, hrem.symm ▸ hdesc.1, hrem.symm ▸ hdesc.2.1, ?_⟩
          refine (lintegral_eq_zero_iff (by fun_prop : Measurable fun r => ENNReal.ofReal _)).2 ?_
          filter_upwards [hdesc.2.2, ae_restrict_mem measurableSet_Ioi] with r h1 hr
          rw [hrem, h1, exposedCode_eq_physExposed hUs hUh hUopp hr, sub_self, abs_zero, ENNReal.ofReal_zero]
        refine ⟨ha_simp, ha_hc, ha_opp, hU_good, by rw [hac_eq]; exact ha0, ?_⟩
        refine (lintegral_eq_zero_iff (by
          have h1 : Measurable fun x : ℝ => (afterUpWordCode p k s (U_act (Z_m h, a_m.path))).heights k x :=
            (N42_1WordReads.measurable_heights k).comp (measurable_id.prodMk measurable_const)
          have h2 : Measurable fun x : ℝ => pocketHeightsCode k s (Z_m h (Fin.last m')).2.1 a_m.path
              ((ac_B (Z_m h, a_m.path)).1 * x + (ac_B (Z_m h, a_m.path)).2) + s.sign * (2 * lp k) :=
            ((measurable_pocketHeightsCode k s).comp
              (measurable_const.prodMk ((measurable_const.mul measurable_id).add measurable_const))).add measurable_const
          exact ENNReal.measurable_ofReal.comp (h1.sub h2).abs)).2 ?_
        filter_upwards [compl_mem_ae_iff.2 (hSfin.measure_zero volume)] with x hxS
        rw [← hpc_eq, ← hFU, afterUpWordCode_eq k hp hreq hUs hUh hUopp hdesc, hFU, hpc_eq, hac_eq, hcw,
          pocketHeightsCode_eq ha_simp ha_hc ha_opp, ← hpc_eq, ← hFU, hbd_eq x hxS,
          sub_self, abs_zero, ENNReal.ofReal_zero]
    -- Rewrite LHS and RHS using `lintegral_given`!
    let ψ_B : (Fin (m + 1) → CursorCode) × HField → ℝ≥0∞ :=
      ({p' : (Fin (m + 1) → CursorCode) × HField |
        p'.1 ∈ Z_act ∧ p' ∈ lifeTop ∧ U_act (p'.1, pieceOf p') ∈ A ∧ Φ_B ((p'.1, pieceOf p'), p'.2) ∈ B}).indicator 1
    let ρ_B : (Fin (m + 1) → CursorCode) × HField → ℝ≥0∞ :=
      ({p' : (Fin (m + 1) → CursorCode) × HField |
        p'.1 ∈ Z_act ∧ p' ∈ lifeTop ∧ U_act (p'.1, pieceOf p') ∈ A}).indicator
        (fun p' => afterUpFieldCode p k hk.1 s (U_act (p'.1, pieceOf p')) B)
    have hψB_m : Measurable ψ_B :=
      measurable_const.indicator
        ((((hZact_m.preimage measurable_fst).inter hlifeTop_m).inter
          ((hUact_m hA).preimage (measurable_fst.prodMk hpiece_m))).inter
          ((hΦB_m hB).preimage ((measurable_fst.prodMk hpiece_m).prodMk measurable_snd)))
    have hρB_m : Measurable ρ_B :=
      ((Measure.measurable_coe hB |>.comp ((measurable_afterUpFieldCode p hk.1 s).comp (hUact_m.comp (measurable_fst.prodMk hpiece_m)))).indicator
        (((hZact_m.preimage measurable_fst).inter hlifeTop_m).inter
          ((hUact_m hA).preimage (measurable_fst.prodMk hpiece_m))))
    have hLHS : P (E_act m ∩ (F ⁻¹' A ∩ G' ⁻¹' B)) = ∫⁻ h, ψ_B (Z_m h, H_m h) ∂(P.restrict (S_m m)) := by
      rw [← lintegral_indicator_one ((hEact_m m).inter ((hFm hA).inter (hG'm hB))),
        ← lintegral_indicator (hSm_m m)]
      refine lintegral_congr_ae ?_
      filter_upwards [hGB_ae] with h hG
      by_cases hE : h ∈ E_act m
      · obtain ⟨hS, hZ, hlt⟩ := (hEact_iff h).1 hE
        have hFU := hF_act h hE
        have hGh := (hG hE).1
        simp only [Set.indicator, hS, ↓reduceIte, hE, mem_inter_iff, mem_preimage, true_and, ψ_B,
          mem_setOf_eq, hZ, hlt, hFU, hGh]
      · by_cases hS : h ∈ S_m m
        · have hnot : ¬ (Z_m h ∈ Z_act ∧ (Z_m h, H_m h) ∈ lifeTop) := fun hc =>
            hE ((hEact_iff h).2 ⟨hS, hc.1, hc.2⟩)
          simp only [Set.indicator, hS, ↓reduceIte, hE, mem_inter_iff, false_and, ψ_B, mem_setOf_eq]
          rw [if_neg (fun ⟨h1, h2, _⟩ => hnot ⟨h1, h2⟩)]
        · simp only [Set.indicator, hS, ↓reduceIte, hE, mem_inter_iff, false_and]
    have hRHS : ∫⁻ h in E_act m ∩ F ⁻¹' A, K (F h) B ∂P = ∫⁻ h, ρ_B (Z_m h, H_m h) ∂(P.restrict (S_m m)) := by
      rw [← lintegral_indicator ((hEact_m m).inter (hFm hA)), ← lintegral_indicator (hSm_m m)]
      refine lintegral_congr_ae ?_
      filter_upwards [hGB_ae] with h hG
      by_cases hE : h ∈ E_act m
      · obtain ⟨hS, hZ, hlt⟩ := (hEact_iff h).1 hE
        have hFU := hF_act h hE
        have hKe := (hG hE).2.1
        by_cases hFA : F h ∈ A <;> simp [Set.indicator, hS, hE, hZ, hlt, hFU, hFA, hKe, ρ_B]
      · by_cases hS : h ∈ S_m m
        · have hnot : ¬ (Z_m h ∈ Z_act ∧ (Z_m h, H_m h) ∈ lifeTop) := fun hc =>
            hE ((hEact_iff h).2 ⟨hS, hc.1, hc.2⟩)
          simp only [Set.indicator, hS, ↓reduceIte, hE, mem_inter_iff, false_and, ρ_B, mem_setOf_eq]
          rw [if_neg (fun ⟨h1, h2, _⟩ => hnot ⟨h1, h2⟩)]
        · simp only [Set.indicator, hS, ↓reduceIte, hE, mem_inter_iff, false_and]
    rw [hLHS, hRHS, lintegral_given hfresh' hZm_m hHm_m hKm_m hKm_p hψB_m,
      lintegral_given hfresh' hZm_m hHm_m hKm_m hKm_p hρB_m]
    -- Push Borel set `GoodB_p := {p' | p' ∈ lifeTop → (p'.1, pieceOf p') ∈ GoodB_zc}` onto `μ_Z ⊗ₘ K_m`!
    let GoodB_p : Set ((Fin (m + 1) → CursorCode) × HField) :=
      lifeTopᶜ ∪ (fun p' => (p'.1, pieceOf p')) ⁻¹' GoodB_zc
    have hGoodBp_m : MeasurableSet GoodB_p :=
      hlifeTop_m.compl.union ((measurable_fst.prodMk hpiece_m) hGoodB_zc_m)
    have hGoodB_z : ∀ᵐ z ∂(P.restrict (S_m m)).map Z_m,
        z ∈ Z_act → (z (Fin.last m)).2.1.ordered ∧ ∀ᵐ H' ∂K_m z, (z, H') ∈ GoodB_p := by
      let κ_m : Kernel (Fin (m + 1) → CursorCode) HField := ⟨K_m, hKm_m⟩
      haveI : IsMarkovKernel κ_m := ⟨hKm_p⟩
      haveI : IsFiniteMeasure ((P.restrict (S_m m)).map Z_m) := Measure.isFiniteMeasure_map _ _
      have hcomp_eq : (P.restrict (S_m m)).map (fun h => (Z_m h, H_m h)) = ((P.restrict (S_m m)).map Z_m) ⊗ₘ κ_m := by
        refine Measure.ext_prod fun A' B' hA' hB' => ?_
        rw [Measure.map_apply (hZm_m.prodMk hHm_m) (hA'.prod hB'), Measure.compProd_apply_prod hA' hB']
        exact (hfresh'.2.2.2.2 A' B' hA' hB').trans (setLIntegral_map hA' (κ_m.measurable_coe hB') hZm_m).symm
      have hae_cp : ∀ᵐ p' ∂((P.restrict (S_m m)).map Z_m) ⊗ₘ κ_m, p' ∈ GoodB_p := by
        rw [← hcomp_eq, ae_iff, Measure.map_apply (hZm_m.prodMk hHm_m) hGoodBp_m.compl,
          Measure.restrict_apply' (hSm_m m)]
        refine measure_mono_null (fun h hh => ?_) (ae_iff.1 hGB_ae)
        intro hG; apply hh.1
        by_cases hlt : (Z_m h, H_m h) ∈ lifeTop
        · by_cases hZ : Z_m h ∈ Z_act
          · exact Or.inr (hG ((hEact_iff h).2 ⟨hh.2, hZ, hlt⟩)).2.2
          · exact Or.inr (fun hZ' _ => (hZ hZ').elim)
        · exact Or.inl hlt
      have hord_z : ∀ᵐ z ∂(P.restrict (S_m m)).map Z_m, (z (Fin.last m)).2.1.ordered := by
        have hm_w : Measurable (fun z : Fin (m + 1) → CursorCode => (z (Fin.last m)).2.1) :=
          (measurable_fst.comp measurable_snd).comp (measurable_pi_apply _)
        rw [ae_iff, Measure.map_apply hZm_m (hm_w measurableSet_ordered_word).compl,
          Measure.restrict_apply' (hSm_m m)]
        exact measure_mono_null (fun h hh => fun ho => hh.1 (ho hh.2)) (ae_iff.1 hord_ae)
      filter_upwards [hord_z, Measure.ae_ae_of_ae_compProd hae_cp] with z hord hfib _
      exact ⟨hord, hfib⟩
    refine lintegral_congr_ae ?_
    filter_upwards [hGoodB_z] with z hz
    by_cases hZa : z ∈ Z_act
    · obtain ⟨hord, hfib⟩ := hz hZa
      set w_m := (z (Fin.last m)).2.1
      have hw_rdy : w_m.ready := hZa.2
      rw [show K_m z = w_m.field k from hLw_eq w_m hord]
      haveI : IsProbabilityMeasure (w_m.field k) := N7_1F.isProb_word k w_m
      haveI : IsProbabilityMeasure (paired k w_m) := N4_5K.isProb_paired hk hw_rdy
      let aOf : HField → Stage := fun H' => sampleStage (k, w_m, H')
      have haOf_m : Measurable aOf := hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hcpl : (w_m.field k).map (fun H' => (aOf H', H')) = coupled k w_m := by
        have hsnd := N4_1.coupled_snd' hk.1 hord
        have hs_ae := hsamp.2 k hk w_m hw_rdy
        have h1 : (coupled k w_m).map (fun q : Stage × HField => (sampleStage (k, w_m, q.2), q.2)) = coupled k w_m := by
          have hm : (fun q : Stage × HField => (sampleStage (k, w_m, q.2), q.2)) =ᵐ[coupled k w_m] id := by
            filter_upwards [hs_ae] with q hq; exact Prod.ext hq rfl
          rw [Measure.map_congr hm, Measure.map_id]
        rw [← hsnd, Measure.map_map (haOf_m.prodMk measurable_id) measurable_snd]; exact h1
      have hpair : (w_m.field k).map (fun H' => (pieceOf (z, H'), H')) = paired k w_m := by
        have hgen_ae : ∀ᵐ H' ∂w_m.field k, (aOf H').generated := by
          have := N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hord)
          rw [← hcpl] at this; exact ae_of_ae_map (haOf_m.prodMk measurable_id).aemeasurable this
        have haeq : (fun H' => (pieceOf (z, H'), H')) =ᵐ[w_m.field k] fun H' => ((aOf H').path, H') := by
          filter_upwards [hgen_ae] with H' hg
          exact Prod.ext (PathMeasurable.path_eq_ofRaw (PathMeasurable.good_of_generated hg)).symm rfl
        rw [Measure.map_congr haeq]
        unfold paired
        rw [← hcpl, AEMeasurable.map_map_of_aemeasurable (N4_5K.aem_pair hk.1 hord) (haOf_m.prodMk measurable_id).aemeasurable]
        rfl
      have hlife_iff_pole : ∀ᵐ H' ∂w_m.field k, (z, H') ∈ lifeTop ↔ (pieceOf (z, H')).finish = pole := by
        have hgen_simp_ae : ∀ᵐ H' ∂w_m.field k, (aOf H').generated ∧ N2_8.SimpleStage (aOf H') := by
          have hg := N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hord)
          have hG8 : ∀ᵐ q ∂coupled k w_m, q.1 ∈ N2_8Transfer.G8 := by
            obtain ⟨e, X, H0, ⟨hXm, ⟨F0, B0, hP0, hSC0⟩, hfg⟩, -, hlaw⟩ := N4_1.coupled_spec hk.1 hord
            haveI : IsProbabilityMeasure e.law := hP0
            have hR : Runs k w_m e.law X := ⟨hXm, ⟨F0, B0, hP0, hSC0.1⟩, hfg⟩
            have hinj : ∀ᵐ ω ∂e.law, N2_8.SimpleStage (X ω) := by
              rcases lt_or_eq_of_le hk.2 with hlt4 | rfl
              · exact N2_8.ae_inj_of_runs hk.1 hlt4 hord hR
              · exact N2_8Four.injAtFour w_m hord hR
            have hmem : ∀ᵐ ω ∂e.law, X ω ∈ N2_8Transfer.G8 := by
              filter_upwards [ae_of_ae_map (hXm.prodMk hSC0.2.1).aemeasurable (hlaw.symm ▸ hg), hinj] with ω hgω hsω
              exact N2_8Transfer.mem_G8 hgω hsω
            rw [← hlaw]; exact ae_map_of_ae hmem
          rw [← hcpl] at hg hG8
          filter_upwards [ae_of_ae_map (haOf_m.prodMk measurable_id).aemeasurable hg,
            ae_of_ae_map (haOf_m.prodMk measurable_id).aemeasurable hG8] with H' hg' h8
          exact ⟨hg', N2_8Transfer.simpleStage_of_mem h8⟩
        filter_upwards [hgen_simp_ae] with H' ⟨hg, hsimp⟩
        have hpeq : pieceOf (z, H') = (aOf H').path :=
          (PathMeasurable.path_eq_ofRaw (PathMeasurable.good_of_generated hg)).symm
        rw [hpeq]
        constructor
        · intro htop; exact (N42_1InfiniteGeometry.infinite_geometry hg hsimp htop).2.1
        · intro hpole; exact life_top_of_finish_pole hg hpole
      let f_L : Curve × HField → ℝ≥0∞ :=
        ({p' : Curve × HField | p'.1 ∈ Pole ∧ U_act (z, p'.1) ∈ A ∧ Φ_B ((z, p'.1), p'.2) ∈ B}).indicator 1
      let f_R : Curve × HField → ℝ≥0∞ :=
        ({p' : Curve × HField | p'.1 ∈ Pole ∧ U_act (z, p'.1) ∈ A}).indicator
          (fun p' => afterUpFieldCode p k hk.1 s (U_act (z, p'.1)) B)
      have hfL_m : Measurable f_L :=
        measurable_const.indicator
          (((hPole_m.preimage measurable_fst).inter ((hUact_m hA).preimage (measurable_const.prodMk measurable_fst))).inter
            ((hΦB_m hB).preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
      have hfR_m : Measurable f_R :=
        ((Measure.measurable_coe hB |>.comp
          ((measurable_afterUpFieldCode p hk.1 s).comp (hUact_m.comp (measurable_const.prodMk measurable_fst)))).indicator
          ((hPole_m.preimage measurable_fst).inter ((hUact_m hA).preimage (measurable_const.prodMk measurable_fst))))
      have hL_eq : ∫⁻ H', ψ_B (z, H') ∂w_m.field k = ∫⁻ q, f_L q ∂paired k w_m := by
        rw [← hpair, lintegral_map hfL_m ((hpiece_m.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id)]
        refine lintegral_congr_ae ?_
        filter_upwards [hlife_iff_pole] with H' hiff
        simp only [ψ_B, f_L, Set.indicator, mem_setOf_eq, hZa, true_and, hiff, Pole]
      have hR_eq : ∫⁻ H', ρ_B (z, H') ∂w_m.field k = ∫⁻ q, f_R q ∂paired k w_m := by
        rw [← hpair, lintegral_map hfR_m ((hpiece_m.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id)]
        refine lintegral_congr_ae ?_
        filter_upwards [hlife_iff_pole] with H' hiff
        simp only [ρ_B, f_R, Set.indicator, mem_setOf_eq, hZa, true_and, hiff, Pole]
      rw [hL_eq, hR_eq]
      conv_lhs => rw [(paired k w_m).disintegrate (paired k w_m).condKernel, Measure.lintegral_compProd hfL_m]
      conv_rhs => rw [(paired k w_m).disintegrate (paired k w_m).condKernel, Measure.lintegral_compProd hfR_m]
      obtain ⟨G_w, -, -, hGw_ae, hGw_gff⟩ := pocket_gff_of_life_top hk hw_rdy
      -- Push Borel set `{c | (z, c) ∈ GoodB_zc}` directly onto `(paired k w_m).fst` via `Measure.map_apply`!
      have hGood_c : ∀ᵐ c ∂(paired k w_m).fst, (z, c) ∈ GoodB_zc := by
        have hfst_eq : (paired k w_m).fst = (w_m.field k).map (fun H' => pieceOf (z, H')) := by
          rw [Measure.fst, ← hpair, Measure.map_map measurable_fst
            ((hpiece_m.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id)]
          rfl
        have hG_cm : MeasurableSet {c : Curve | (z, c) ∈ GoodB_zc} :=
          (measurable_const.prodMk measurable_id) hGoodB_zc_m
        rw [hfst_eq, ae_iff, Measure.map_apply (hpiece_m.comp (measurable_const.prodMk measurable_id)) hG_cm.compl]
        refine measure_mono_null (fun H' hH' => ?_) (ae_iff.1 (hfib.and hlife_iff_pole))
        rintro ⟨hfb, hiff⟩
        apply hH'; intro _ hpole
        exact (hfb.resolve_left (not_not.2 (hiff.2 hpole))) hZa hpole
      refine lintegral_congr_ae ?_
      filter_upwards [hGw_ae, hGw_gff, hGood_c] with c hGc hGgff hBzc
      by_cases hCA : c ∈ Pole ∧ U_act (z, c) ∈ A
      · obtain ⟨hcs, hch, hcopp, hUgood, ha0, hint0⟩ := hBzc hZa hCA.1
        obtain ⟨hpath, hf, hg, hs, hW0, htr⟩ := hGc
        have hspA := N9_8.incident_spec (N6_6Pocket.exists_ispec hcs hch.1 hch.2.1 hch.2.2
          (fun hm' => Set.disjoint_left.1 hcopp hm' (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
        have hpm_of : (incident c s.opp.sign).ofChord c := hspA.1
        have hlife_Gc : (G_w c).life = ⊤ := life_top_of_finish_pole hg (hpath.symm ▸ hCA.1)
        have hgff_c := hGgff hlife_Gc (incident c s.opp.sign) hpm_of
        obtain ⟨⟨m₀, hm₀, -⟩, -⟩ := meanObs_pointMean_of_life_top hg hf hs hW0 htr hlife_Gc (hpath.symm ▸ hpm_of)
        have hdesc := goodU_physDescribes hUgood
        have hwc_eq := afterUpWordCode_eq k hp hreq hUgood.1 hUgood.2.1 hUgood.2.2.1 hdesc
        have hspU := N9_8.incident_spec (N6_6Pocket.exists_ispec hUgood.1 hUgood.2.1.1 hUgood.2.1.2.1 hUgood.2.1.2.2
          (fun hm' => Set.disjoint_left.1 hUgood.2.2.1 hm' (by show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num)))
        have hqU_s : (incident (U_act (z, c)) s.opp.sign).side = s.opp :=
          N6_6.side_eq_of_sign (N6_6.ispec_sign hspU) (by cases s <;> simp [Side.opp, Side.sign])
        have hw'_ord : (afterUpWordCode p k s (U_act (z, c))).ordered := by
          rw [hwc_eq]; exact Profile.wordFor_ordered (Profile.afterUp_valid hp hdesc.1 hUgood.1 hUgood.2.1 hUgood.2.2.1 hspU.1 hqU_s) k _
        let S_zc : Set ℝ := (afterUpWordCode p k s (U_act (z, c))).marks ∪
          (fun x : ℝ => (ac_B (z, c)).1 * x + (ac_B (z, c)).2) ⁻¹' (incident c s.opp.sign).changes w_m
        have hSzc_fin : S_zc.Finite := (N4_1.marks_finite _).union
          ((N4_5J.changes_finite hpm_of w_m).preimage fun x₁ _ x₂ _ h => mul_left_cancel₀ ha0.ne' (add_right_cancel h))
        have hbd_zc : ∀ x ∉ S_zc, (afterUpWordCode p k s (U_act (z, c))).heights k x =
            (incident c s.opp.sign).pocketHeights w_m k ((ac_B (z, c)).1 * x + (ac_B (z, c)).2) + s.sign * (2 * lp k) := by
          have hint0' : ∫⁻ x : ℝ, ENNReal.ofReal |(afterUpWordCode p k s (U_act (z, c))).heights k x -
              ((incident c s.opp.sign).pocketHeights w_m k ((ac_B (z, c)).1 * x + (ac_B (z, c)).2) + s.sign * (2 * lp k))| = 0 := by
            convert hint0 using 2; ext x; rw [pocketHeightsCode_eq hcs hch hcopp]
          refine eq_off_finite_of_lintegral_zero (S := S_zc)
            (fun x hx => word_heights_locally_constant hw'_ord k x (fun hm => hx (Or.inl hm)))
            (fun x hx => ?_) hint0' (by
              have h1 : Measurable fun x : ℝ => (afterUpWordCode p k s (U_act (z, c))).heights k x :=
                (N42_1WordReads.measurable_heights k).comp (measurable_id.prodMk measurable_const)
              have h2 : Measurable fun x : ℝ => (incident c s.opp.sign).pocketHeights w_m k
                  ((ac_B (z, c)).1 * x + (ac_B (z, c)).2) + s.sign * (2 * lp k) := by
                have heq_f : (fun x : ℝ => (incident c s.opp.sign).pocketHeights w_m k
                    ((ac_B (z, c)).1 * x + (ac_B (z, c)).2) + s.sign * (2 * lp k)) =
                    fun x => pocketHeightsCode k s w_m c ((ac_B (z, c)).1 * x + (ac_B (z, c)).2) + s.sign * (2 * lp k) :=
                  funext fun x => by rw [pocketHeightsCode_eq hcs hch hcopp]
                rw [heq_f]
                exact ((measurable_pocketHeightsCode k s).comp
                  (measurable_const.prodMk ((measurable_const.mul measurable_id).add measurable_const))).add measurable_const
              exact ENNReal.measurable_ofReal.comp (h1.sub h2).abs)
          have hloc := pocketHeights_locally_constant hord hpm_of k ((ac_B (z, c)).1 * x + (ac_B (z, c)).2) (fun hm => hx (Or.inr hm))
          have hct : ContinuousAt (fun y : ℝ => (ac_B (z, c)).1 * y + (ac_B (z, c)).2) x :=
            ((continuous_const.mul continuous_id).add continuous_const).continuousAt
          filter_upwards [hct.tendsto.eventually hloc] with y hy; rw [hy]
        have hlaw := gff_pullAdd_affine_shift (P := (paired k w_m).condKernel c)
          (H := (incident c s.opp.sign).inPocket k) (N4_5J.changes_finite hpm_of w_m) hgff_c hm₀
          ha0 hSzc_fin subset_union_left hbd_zc
        have hKeq := afterUpFieldCode_eq hk.1 hp hreq hUgood.1 hUgood.2.1 hUgood.2.2.1 hdesc
        simp only [f_L, f_R, Set.indicator, mem_setOf_eq, hCA, ↓reduceIte, true_and]
        rw [lintegral_const, measure_univ, mul_one, hKeq, ← hwc_eq, ← hlaw]
        have heq_f : (fun H' => shift (pullAdd hWin (fun ζ : ℂ => ((ac_B (z, c)).1 : ℂ) * ζ + ((ac_B (z, c)).2 : ℂ))
            (fun _ => 0) ((incident c s.opp.sign).inPocket k H')) (s.sign * (2 * lp k))) =
            fun H' => Φ_B ((z, c), H') := funext fun H' => by
          simp only [Φ_B, affMap, if_pos ha0, hR_inp_eq c H' hcs hch hcopp]
        rw [heq_f, Measure.map_apply (hΦB_m.comp (measurable_const.prodMk measurable_id)) hB,
          ← lintegral_indicator_one ((hΦB_m.comp (measurable_const.prodMk measurable_id)) hB)]
        rfl
      · simp only [f_L, f_R, Set.indicator, mem_setOf_eq, hCA, ↓reduceIte, lintegral_const, zero_mul]
        have h0 : ∀ H', (if c ∈ Pole ∧ U_act (z, c) ∈ A ∧ Φ_B ((z, c), H') ∈ B then (1 : ℝ≥0∞) else 0) = 0 :=
          fun H' => if_neg (fun ⟨h1, h2, _⟩ => hCA ⟨h1, h2⟩)
        simp [h0]
    · have h0L : ∀ H', ψ_B (z, H') = 0 := fun H' => by simp [ψ_B, hZa]
      have h0R : ∀ H', ρ_B (z, H') = 0 := fun H' => by simp [ρ_B, hZa]
      simp [h0L, h0R]
  -- **5. Sum over `m ∈ Finset.range N` (disjoint union covers `P`-a.e. `h`)!**
  let E_all : Set HField := ⋃ m ∈ Finset.range N, (E_conn m ∪ E_act m)
  have hEall_m : MeasurableSet E_all :=
    Finset.measurableSet_biUnion _ fun m _ => (hEconn_m m).union (hEact_m m)
  have hEall_ae : ∀ᵐ h ∂P, h ∈ E_all := by
    filter_upwards [hterm] with h hh
    obtain ⟨m, hmN, hm0, hm1, -⟩ := hh
    refine mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hmN, ?_⟩
    by_cases hr : (ambCodeN p k s m h).1.2.1.ready
    · exact Or.inr ⟨hm0, hr, hm1⟩
    · exact Or.inl ⟨hm0, hr, hm1⟩
  have hdisj_m : PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (fun m => E_conn m ∪ E_act m) := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro h h1 h2
    have hstep_t : ∀ {a b : ℕ}, a < b → (ambCodeN p k s (a + 1) h).1.2.2.1 = true →
        (ambCodeN p k s b h).1.2.2.1 = true := fun {a b} hab ht => by
      have : ambCodeN p k s b h = (stepCode k s)^[b - (a + 1)] (ambCodeN p k s (a + 1) h) := by
        unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
      rw [this, stepCode_iterate_done k s _ _ ht]; exact ht
    have ht1 : (ambCodeN p k s (m₁ + 1) h).1.2.2.1 = true := h1.elim (fun x => x.2.2) (fun x => x.2.2)
    have hf1 : (ambCodeN p k s m₁ h).1.2.2.1 = false := h1.elim (fun x => x.1) (fun x => x.1)
    have ht2 : (ambCodeN p k s (m₂ + 1) h).1.2.2.1 = true := h2.elim (fun x => x.2.2) (fun x => x.2.2)
    have hf2 : (ambCodeN p k s m₂ h).1.2.2.1 = false := h2.elim (fun x => x.1) (fun x => x.1)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (hf2.symm.trans (hstep_t hlt ht1)) (by decide)
    · exact absurd (hf1.symm.trans (hstep_t hgt ht2)) (by decide)
  have hdisj_CA : ∀ m, Disjoint (E_conn m) (E_act m) := fun m =>
    Set.disjoint_left.2 fun _ h1 h2 => h1.2.1 h2.2.1
  have hLHS_sum : P {h | F h ∈ A ∧ G' h ∈ B} =
      ∑ m ∈ Finset.range N, (P (E_conn m ∩ (F ⁻¹' A ∩ G' ⁻¹' B)) + P (E_act m ∩ (F ⁻¹' A ∩ G' ⁻¹' B))) := by
    have h1 : P {h | F h ∈ A ∧ G' h ∈ B} = P (E_all ∩ (F ⁻¹' A ∩ G' ⁻¹' B)) := by
      refine measure_congr ?_
      filter_upwards [hEall_ae] with h hE
      exact propext ⟨fun hh => ⟨hE, hh⟩, fun hh => hh.2⟩
    rw [h1, show E_all ∩ (F ⁻¹' A ∩ G' ⁻¹' B) =
        ⋃ m ∈ Finset.range N, ((E_conn m ∪ E_act m) ∩ (F ⁻¹' A ∩ G' ⁻¹' B)) by
          ext h; simp [E_all]]
    rw [measure_biUnion_finset (fun m₁ hm₁ m₂ hm₂ hne => (hdisj_m hm₁ hm₂ hne).mono inter_subset_left inter_subset_left)
      (fun m _ => ((hEconn_m m).union (hEact_m m)).inter ((hFm hA).inter (hG'm hB)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [union_inter_distrib_right,
      measure_union ((hdisj_CA m).mono inter_subset_left inter_subset_left)
        ((hEact_m m).inter ((hFm hA).inter (hG'm hB)))]
  have hRHS_sum : ∫⁻ h in F ⁻¹' A, K (F h) B ∂P =
      ∑ m ∈ Finset.range N, (∫⁻ h in E_conn m ∩ F ⁻¹' A, K (F h) B ∂P + ∫⁻ h in E_act m ∩ F ⁻¹' A, K (F h) B ∂P) := by
    have h1 : ∫⁻ h in F ⁻¹' A, K (F h) B ∂P = ∫⁻ h in E_all ∩ F ⁻¹' A, K (F h) B ∂P := by
      rw [← lintegral_indicator (hFm hA), ← lintegral_indicator (hEall_m.inter (hFm hA))]
      refine lintegral_congr_ae ?_
      filter_upwards [hEall_ae] with h hE
      by_cases hFA : F h ∈ A <;> simp [Set.indicator, hE, hFA]
    rw [h1, show E_all ∩ F ⁻¹' A = ⋃ m ∈ Finset.range N, ((E_conn m ∪ E_act m) ∩ F ⁻¹' A) by
          ext h; simp [E_all]]
    rw [lintegral_biUnion_finset (fun m₁ hm₁ m₂ hm₂ hne => (hdisj_m hm₁ hm₂ hne).mono inter_subset_left inter_subset_left)
      (fun m _ => ((hEconn_m m).union (hEact_m m)).inter (hFm hA))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [union_inter_distrib_right,
      lintegral_union ((hEact_m m).inter (hFm hA)) ((hdisj_CA m).mono inter_subset_left inter_subset_left)]
  rw [hLHS_sum, hRHS_sum]
  refine Finset.sum_congr rfl fun m hm => by
    rw [hBranchA m (Finset.mem_range.1 hm), hBranchB m (Finset.mem_range.1 hm)]

end IGBlueprint.Lib.N7_4
