import IGBlueprint.Lib.N4_5ZQ
import IGBlueprint.Lib.N4_5K
import IGBlueprint.Lib.N4_5Q
import IGBlueprint.Lib.N4_5I

/-!
# Node 4.5: the field law on an open set from countably many characters

A fixed countable family of tests `ψt s k` (rational combinations of the generating tests of the
open sets `ob s`, finite unions of rational open balls) determines the finite-dimensional laws of
the tests supported in any open `W ⊆ ℍ` (`map_eq_of_char`). If the characters of a field law at
the tests of the family inside `W` are the Gaussian characters with mean `m` and the covariance
of the zero-boundary GFF on `U ⊇ W`, with `U \ W` open, then the law is the zero-boundary GFF on
`W` around `m` (**`zbgff_of_char`**). Finally `pocketFields_on` is `N4_5J.pocketFields_of` for
any open `U` that contains the eligible pockets and splits off each of them; with `U` the union
`Vs w c` of the eligible pockets this gives (C2) from the characters of the conditional kernel at
the countable family (**`C2_of_pocketChar`**). On the coupling side, the conditional character
given the end is Gaussian for every test (`condChar_end`); for a legal word the eligible pockets
fill the complement of the trace almost surely (`ae_Vs_legal`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZR

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZQ
open LQGMetric (IsZBGFFProcess)

local notation "QH" => QuantumZipper.H

/-! ### Rational open balls -/

/-- The center of a rational ball. -/
def ctr (q : ℚ × ℚ × ℚ) : ℂ := ((q.1 : ℝ) : ℂ) + ((q.2.1 : ℝ) : ℂ) * Complex.I

/-- The union of finitely many rational open balls. -/
def ob (s : Finset (ℚ × ℚ × ℚ)) : Set ℂ := ⋃ q ∈ s, Metric.ball (ctr q) (q.2.2 : ℝ)

theorem isOpen_ob (s : Finset (ℚ × ℚ × ℚ)) : IsOpen (ob s) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

theorem ob_sub_Kc (s : Finset (ℚ × ℚ × ℚ)) : ob s ⊆ Kc s :=
  iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall

/-- The open set `ob s ∩ ℍ`. -/
def obO (s : Finset (ℚ × ℚ × ℚ)) : TopologicalSpace.Opens ℂ :=
  ⟨ob s ∩ QH, (isOpen_ob s).inter QuantumZipper.isOpen_H⟩

theorem obO_le (s : Finset (ℚ × ℚ × ℚ)) : obO s ≤ hWin := fun _ hz => hz.2

/-- **The fixed countable family of tests.** -/
def ψt (s : Finset (ℚ × ℚ × ℚ)) (k : InteractingSLE.Restart.RatComb) : HTest :=
  InteractingSLE.GFF.testIncl (obO s) hWin (InteractingSLE.Restart.ratComb (obO s) k)

theorem tsupport_ψt (s : Finset (ℚ × ℚ × ℚ)) (k : InteractingSLE.Restart.RatComb) :
    tsupport (ψt s k : ℂ → ℝ) ⊆ ob s := by
  unfold ψt
  rw [InteractingSLE.GFF.coe_testIncl (obO_le s)]
  exact (TestFunction.tsupport_subset _).trans inter_subset_left

/-- A rational open ball around a point of an open set, with its closed ball inside the set. -/
theorem exists_ball_cb {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U) :
    ∃ q : ℚ × ℚ × ℚ, x ∈ Metric.ball (ctr q) (q.2.2 : ℝ) ∧ cb q ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨a, ha⟩ := exists_rat_btwn (show x.re - ε / 8 < x.re + ε / 8 by linarith)
  obtain ⟨b, hb⟩ := exists_rat_btwn (show x.im - ε / 8 < x.im + ε / 8 by linarith)
  obtain ⟨r, hr⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hxc : dist x (ctr (a, b, r)) < ε / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : (x - ctr (a, b, r)).re = x.re - a := by simp [ctr]
    have h2 : (x - ctr (a, b, r)).im = x.im - b := by simp [ctr]
    rw [h1, h2]
    have e1 : |x.re - a| < ε / 8 := abs_lt.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have e2 : |x.im - b| < ε / 8 := abs_lt.2 ⟨by linarith [hb.2], by linarith [hb.1]⟩
    linarith
  refine ⟨(a, b, r), ?_, fun y hy => hεU ?_⟩
  · show dist x (ctr (a, b, r)) < (r : ℝ)
    linarith [hr.1]
  · have hy' : dist y (ctr (a, b, r)) ≤ (r : ℝ) := hy
    rw [Metric.mem_ball]
    calc dist y x ≤ dist y (ctr (a, b, r)) + dist x (ctr (a, b, r)) := dist_triangle_right _ _ _
      _ < ε := by linarith [hr.2]

/-- **A compact subset of an open set lies in some `ob s` whose closed balls lie in the set.** -/
theorem exists_ob {W : Set ℂ} (hW : IsOpen W) {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ s : Finset (ℚ × ℚ × ℚ), K ⊆ ob s ∧ Kc s ⊆ W := by
  have hq : ∀ x, ∃ q : ℚ × ℚ × ℚ, x ∈ W → x ∈ Metric.ball (ctr q) (q.2.2 : ℝ) ∧ cb q ⊆ W :=
    fun x => by
      by_cases hx : x ∈ W
      · obtain ⟨q, hq⟩ := exists_ball_cb hW hx
        exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun h => absurd h hx⟩
  choose qx hqx using hq
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x => Metric.ball (ctr (qx x)) _)
    fun x hx => Metric.isOpen_ball.mem_nhds (hqx x (hKW hx)).1
  refine ⟨t.image qx, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hKt hz)
    exact mem_iUnion₂.2 ⟨qx x, Finset.mem_image_of_mem _ hxt, hzx⟩
  · obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.1 hq
    exact (hqx x (hKW (htK x hxt))).2 hzq

/-! ### Uniqueness from the countable family -/

/-- A test of `ℍ` supported in an open set, as a test of the open set. -/
def resT (O : TopologicalSpace.Opens ℂ) (Φ : HTest) (h : tsupport (Φ : ℂ → ℝ) ⊆ O) :
    LQGMetric.TestOn O :=
  ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, h⟩

theorem incl_resT {O : TopologicalSpace.Opens ℂ} (hO : O ≤ hWin) (Φ : HTest)
    (h : tsupport (Φ : ℂ → ℝ) ⊆ O) : InteractingSLE.GFF.testIncl O hWin (resT O Φ h) = Φ := by
  ext z
  rw [InteractingSLE.GFF.coe_testIncl hO]
  rfl

theorem measurable_cexp_apply {V : TopologicalSpace.Opens ℂ} (φ : LQGMetric.TestOn V) :
    Measurable fun T : LQGMetric.DistOn V => Complex.exp (Complex.I * (T φ : ℂ)) :=
  InteractingSLE.GFF.measurable_exp_I_mul (LQGMetric.measurable_distOn_apply φ)

/-- Equal characters on the family give equal laws of the restriction to `obO s`. -/
theorem map_restrict_eq {μ ν : Measure HField} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Finset (ℚ × ℚ × ℚ))
    (h : ∀ k, ∫ u, Complex.exp (Complex.I * (u (ψt s k) : ℂ)) ∂μ =
      ∫ u, Complex.exp (Complex.I * (u (ψt s k) : ℂ)) ∂ν) :
    μ.map (InteractingSLE.GFF.restrictDist (obO s)) =
      ν.map (InteractingSLE.GFF.restrictDist (obO s)) := by
  have hr := InteractingSLE.GFF.measurable_restrictDist (obO s) (D := hWin)
  refine InteractingSLE.Restart.ext_of_integral_cexp_ratComb fun k => ?_
  rw [integral_map hr.aemeasurable (measurable_cexp_apply _).aestronglyMeasurable,
    integral_map hr.aemeasurable (measurable_cexp_apply _).aestronglyMeasurable]
  exact h k

/-- **Equal characters on the family inside `ob s` give equal finite-dimensional laws of tests
supported in `ob s ∩ ℍ`.** -/
theorem map_eq_of_char {μ ν : Measure HField} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Finset (ℚ × ℚ × ℚ))
    (h : ∀ k, ∫ u, Complex.exp (Complex.I * (u (ψt s k) : ℂ)) ∂μ =
      ∫ u, Complex.exp (Complex.I * (u (ψt s k) : ℂ)) ∂ν)
    {ι : Type} (φ : ι → HTest) (hφ : ∀ i, tsupport (φ i : ℂ → ℝ) ⊆ obO s) :
    μ.map (fun u i => u (φ i)) = ν.map (fun u i => u (φ i)) := by
  have hr := InteractingSLE.GFF.measurable_restrictDist (obO s) (D := hWin)
  have hA : Measurable fun (T : LQGMetric.DistOn (obO s)) (i : ι) => T (resT _ (φ i) (hφ i)) :=
    measurable_pi_iff.2 fun i => LQGMetric.measurable_distOn_apply _
  have e : (fun (u : HField) (i : ι) => u (φ i)) =
      (fun (T : LQGMetric.DistOn (obO s)) (i : ι) => T (resT _ (φ i) (hφ i))) ∘
        InteractingSLE.GFF.restrictDist (obO s) := by
    funext u i
    simp only [Function.comp_apply, InteractingSLE.GFF.restrictDist_apply,
      incl_resT (obO_le s)]
  rw [e, ← Measure.map_map hA hr, ← Measure.map_map hA hr, map_restrict_eq s h]

theorem map_comp_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ ν : Measure α} {E : α → β} {A : β → γ} (hE : Measurable E) (hA : Measurable A)
    (h : μ.map E = ν.map E) : μ.map (A ∘ E) = ν.map (A ∘ E) := by
  rw [← Measure.map_map hA hE, h, Measure.map_map hA hE]

/-! ### The zero-boundary field on an open set from the characters -/

theorem locInt_ind {W : Set ℂ} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m W)
    {s : Finset (ℚ × ℚ × ℚ)} (hs : Kc s ⊆ W) :
    LocallyIntegrableOn ((ob s).indicator m) (points hWin) :=
  ((((hm.integrableOn_compact_subset hs (isCompact_Kc s)).mono_set
    (ob_sub_Kc s)).integrable_indicator (isOpen_ob s).measurableSet).locallyIntegrable
    ).locallyIntegrableOn _

theorem integral_ind {m Φ : ℂ → ℝ} {s : Finset (ℚ × ℚ × ℚ)} (hΦ : tsupport Φ ⊆ ob s) :
    ∫ z, (ob s).indicator m z * Φ z = ∫ z, m z * Φ z := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ob s
  · simp only [indicator_of_mem hz]
  · simp only [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport (fun h => hz (hΦ h)),
      mul_zero]

open InteractingSLE.GFF (testIncl coe_testIncl) in
/-- **Finite-dimensional laws**: a finite family of tests of `W` has, under `μ`, the law of the
same tests under a zero-boundary GFF on `U` around a cut-off mean that agrees with `m` on them. -/
theorem fin_law {U W : TopologicalSpace.Opens ℂ} (hUH : (U : Set ℂ) ⊆ QH) (hWU : W ≤ U)
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m W) {μ : Measure HField} [IsFiniteMeasure μ]
    (hchar : ∀ s k, ob s ⊆ W →
      ∫ u, Complex.exp (Complex.I * (u (ψt s k) : ℂ)) ∂μ = gCF U m (ψt s k))
    {ι : Type} [Finite ι] (φ : ι → LQGMetric.TestOn W) :
    ∃ (ν : Measure HField) (m' : ℂ → ℝ), IsProbabilityMeasure ν ∧
      IsZBGFFProcess U (offProc U m') ν ∧ (∀ i, ∫ z, m' z * φ i z = ∫ z, m z * φ i z) ∧
      μ.map (fun u i => u (testIncl W hWin (φ i))) =
        ν.map (fun u i => u (testIncl W hWin (φ i))) := by
  have hWH : W ≤ hWin := fun z hz => hUH (hWU hz)
  have hK : IsCompact (⋃ i, tsupport (φ i : ℂ → ℝ)) :=
    isCompact_iUnion fun i => (φ i).hasCompactSupport.isCompact
  obtain ⟨s, hKs, hsW⟩ := exists_ob W.isOpen hK (iUnion_subset fun i => (φ i).tsupport_subset)
  obtain ⟨ν, hνP, hcf, hz⟩ := exists_gLaw hUH (locInt_ind hm hsW)
  have hobW : ob s ⊆ W := (ob_sub_Kc s).trans hsW
  have hch : ∀ k, ∫ u, Complex.exp (Complex.I * (u (ψt s k) : ℂ)) ∂μ =
      ∫ u, Complex.exp (Complex.I * (u (ψt s k) : ℂ)) ∂ν := fun k => by
    rw [hchar s k hobW, hcf]
    simp only [gCF, integral_ind (tsupport_ψt s k)]
  refine ⟨ν, (ob s).indicator m, hνP, hz, fun i => integral_ind ((subset_iUnion _ i).trans hKs),
    map_eq_of_char s hch _ fun i => ?_⟩
  rw [coe_testIncl hWH]
  exact fun z hz => ⟨hKs (mem_iUnion.2 ⟨i, hz⟩), hUH (hWU ((φ i).tsupport_subset hz))⟩

open InteractingSLE.GFF (testIncl coe_testIncl) in
/-- **The zero-boundary GFF on `W` from the characters on the countable family.** The covariance
domain `U` contains `W` and splits it off. -/
theorem zbgff_of_char {U W : TopologicalSpace.Opens ℂ} (hUH : (U : Set ℂ) ⊆ QH) (hWU : W ≤ U)
    (hsplit : IsOpen ((U : Set ℂ) \ W)) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m W)
    {μ : Measure HField} [IsProbabilityMeasure μ]
    (hchar : ∀ s k, ob s ⊆ W →
      ∫ u, Complex.exp (Complex.I * (u (ψt s k) : ℂ)) ∂μ = gCF U m (ψt s k)) :
    IsZBGFFProcess W (offProc W m) μ := by
  have hUle : U ≤ hWin := fun z hz => hUH hz
  have hWH : W ≤ hWin := hWU.trans hUle
  have hincl : ∀ φ : LQGMetric.TestOn W, testIncl U hWin (testIncl W U φ) = testIncl W hWin φ :=
    fun φ => by
      ext z
      rw [coe_testIncl hUle, coe_testIncl hWU, coe_testIncl hWH]
  have hE : ∀ {ι : Type} (φ : ι → LQGMetric.TestOn W),
      Measurable fun (u : HField) (i : ι) => u (testIncl W hWin (φ i)) := fun φ =>
    measurable_pi_iff.2 fun _ => LQGMetric.measurable_distOn_apply _
  refine ⟨fun φ => (LQGMetric.measurable_distOn_apply _).sub_const _, ⟨fun I => ?_⟩,
    fun φ => ?_, fun φ ψ => ?_⟩
  · obtain ⟨ν, m', -, hz, hint, hmap⟩ :=
      fin_law hUH hWU hm hchar (fun i : I => (i : LQGMetric.TestOn W))
    have hg := (hz.gaussian.comp_right (testIncl W U)).hasGaussianLaw I
    set A : (I → ℝ) → I → ℝ := fun x i => x i - ∫ z, m z * (i : LQGMetric.TestOn W) z with hAdef
    have hA : Measurable A := measurable_pi_iff.2 fun i => (measurable_pi_apply i).sub_const _
    have e : (fun ω => I.restrict fun x => (offProc U m' ∘ ⇑(testIncl W U)) x ω) =
        A ∘ fun u (i : I) => u (testIncl W hWin (i : LQGMetric.TestOn W)) := by
      funext u i
      simp only [Finset.restrict, Function.comp_apply, offProc, hincl, coe_testIncl hWU, hint,
        hAdef]
    have e' : (fun u => I.restrict fun φ => offProc W m φ u) =
        A ∘ fun u (i : I) => u (testIncl W hWin (i : LQGMetric.TestOn W)) := by
      funext u i
      simp only [Finset.restrict, Function.comp_apply, offProc, hAdef]
    rw [e] at hg
    rw [e']
    refine ⟨(hA.comp (hE _)).aemeasurable, ?_⟩
    rw [map_comp_eq (hE _) hA hmap]
    exact hg.isGaussian_map
  · obtain ⟨ν, m', -, hz, hint, hmap⟩ :=
      fin_law hUH hWU hm hchar (ι := Unit) (fun _ : Unit => φ)
    set E := fun (u : HField) (_ : Unit) => u (testIncl W hWin φ) with hEdef
    set f : (Unit → ℝ) → ℝ := fun x => x () - ∫ z, m z * φ z with hfdef
    have hf : Measurable f := (measurable_pi_apply ()).sub_const _
    have hEm : Measurable E := measurable_pi_iff.2 fun _ => LQGMetric.measurable_distOn_apply _
    have e : offProc W m φ = f ∘ E := rfl
    have e' : offProc U m' (testIncl W U φ) = f ∘ E := by
      funext u
      simp only [Function.comp_apply, offProc, hincl, coe_testIncl hWU, hint (), hfdef, hEdef]
    have i1 : ∫ u, (f ∘ E) u ∂μ = ∫ y, f y ∂(μ.map E) :=
      (integral_map hEm.aemeasurable hf.aestronglyMeasurable).symm
    have i2 : ∫ u, (f ∘ E) u ∂ν = ∫ y, f y ∂(ν.map E) :=
      (integral_map hEm.aemeasurable hf.aestronglyMeasurable).symm
    rw [e, i1, show μ.map E = ν.map E from hmap, ← i2, ← e']
    exact hz.centered _
  · obtain ⟨ν, m', -, hz, hint, hmap⟩ := fin_law hUH hWU hm hchar (ι := Fin 2) ![φ, ψ]
    set f₀ : (Fin 2 → ℝ) → ℝ := fun x => x 0 - ∫ z, m z * φ z with hf₀
    set f₁ : (Fin 2 → ℝ) → ℝ := fun x => x 1 - ∫ z, m z * ψ z with hf₁
    have hm₀ : Measurable f₀ := (measurable_pi_apply 0).sub_const _
    have hm₁ : Measurable f₁ := (measurable_pi_apply 1).sub_const _
    set E := fun (u : HField) (i : Fin 2) => u (testIncl W hWin (![φ, ψ] i)) with hEdef
    have e₀ : offProc W m φ = f₀ ∘ E := rfl
    have e₁ : offProc W m ψ = f₁ ∘ E := rfl
    have h0 := hint 0
    have h1 := hint 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have e₀' : offProc U m' (testIncl W U φ) = f₀ ∘ E := by
      funext u
      simp only [Function.comp_apply, offProc, hincl, coe_testIncl hWU, h0, hf₀, hEdef,
        Matrix.cons_val_zero]
    have e₁' : offProc U m' (testIncl W U ψ) = f₁ ∘ E := by
      funext u
      simp only [Function.comp_apply, offProc, hincl, coe_testIncl hWU, h1, hf₁, hEdef,
        Matrix.cons_val_one, Matrix.cons_val_zero]
    have hc := hz.covariance_eq (testIncl W U φ) (testIncl W U ψ)
    rw [e₀', e₁', ← covariance_map hm₀.aestronglyMeasurable hm₁.aestronglyMeasurable
      (hE _).aemeasurable, ← hmap, covariance_map hm₀.aestronglyMeasurable
      hm₁.aestronglyMeasurable (hE _).aemeasurable, coe_testIncl hWU, coe_testIncl hWU] at hc
    rw [e₀, e₁, hc]
    refine LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel hWU).symm W.isOpen hsplit
      disjoint_sdiff_right (fun x hx => ?_) (fun x hx => ?_)
    · exact image_eq_zero_of_notMem_tsupport fun h => hx.2 (φ.tsupport_subset h)
    · exact image_eq_zero_of_notMem_tsupport fun h => hx.2 (ψ.tsupport_subset h)

/-! ### The pocket fields from the field on an open set containing the eligible pockets -/

/-- **(C2), deterministic part, on an open set `U`** containing the eligible pockets and splitting
off each of them (`N4_5J.pocketFields_of` with `U = ℍ \ trace`). -/
theorem pocketFields_on {k : ℝ} {w : Word} {c : Curve} {μ : Measure HField}
    (U : TopologicalSpace.Opens ℂ) (m : ℂ → ℝ) (hUH : U ≤ hWin)
    (hdU : ∀ p : Pocket, p.eligible w c → points p.dom ⊆ U)
    (hsplit : ∀ p : Pocket, p.eligible w c → IsOpen ((U : Set ℂ) \ points p.dom))
    (hG : IsZBGFFProcess U (offProc U m) μ)
    (hM : ∀ p : Pocket, p.eligible w c → PocketMean k w p m) : PocketFields k w c μ := by
  have hdU' : ∀ p : Pocket, p.eligible w c → (pc p).dom ≤ U := fun p hp z hz =>
    hdU p hp (by rw [← coe_pc_dom hp.1]; exact hz)
  have hsplit' : ∀ p : Pocket, p.eligible w c → IsOpen ((U : Set ℂ) \ (pc p).dom) := fun p hp => by
    rw [coe_pc_dom hp.1]
    exact hsplit p hp
  refine ⟨fun p hp => ⟨?_, fun u₀ hu₀ => ?_⟩, fun n p hp hinj => ?_⟩
  · have hc := pc_conformal hp.1
    have e : p.inPocket k = InteractingSLE.Chart.chartTransport hc 1 0 (-chi k) := funext fun h =>
      pullAdd_eq_pchart hc (pocket_facts hp.1).2.2.1 (pocket_facts hp.1).2.2.2.2 (chi k) h
    rw [e]
    exact InteractingSLE.Chart.measurable_chartTransport hc 1 0 (-chi k)
  · have hc := pc_conformal hp.1
    have hz := zbgff_pull hc (hdU' p hp) (hsplit' p hp) hG
    convert hz using 2 with φ
    funext h
    rw [inPocket_eq, pull_apply hc (pocket_facts hp.1).2.2.1 (pocket_facts hp.1).2.2.2.2
      (hdU' p hp) hUH (chi k) m h φ, hM p hp u₀ hu₀ φ]
    ring
  · have hdisj : Pairwise fun i j =>
        Disjoint ((pc (p i)).dom : Set ℂ) ((pc (p j)).dom) := by
      intro i j hij
      rw [coe_pc_dom (hp i).1, coe_pc_dom (hp j).1]
      refine disjoint_comp (hp i).1.2.2.2.1 (hp j).1.2.2.2.1 fun he => hij (hinj ?_)
      exact TopologicalSpace.Opens.ext he
    exact indep_pull (fun i => localCoord (p i).chart) (fun i => (p i).arg)
      (fun i => pc_conformal (hp i).1) (fun i => (pocket_facts (hp i).1).2.2.1)
      (fun i => (pocket_facts (hp i).1).2.2.2.2) (fun i => hdU' (p i) (hp i)) hUH
      (fun i => hsplit' (p i) (hp i)) hdisj (chi k) hG

/-! ### The union of the eligible pockets -/

/-- The union of the eligible pockets of a chord. -/
def Vs (w : Word) (c : Curve) : Set ℂ := ⋃ (p : Pocket) (_ : p.eligible w c), points p.dom

theorem isOpen_Vs (w : Word) (c : Curve) : IsOpen (Vs w c) :=
  isOpen_iUnion fun p => isOpen_iUnion fun _ => p.dom.isOpen

/-- The union of the eligible pockets, as an open set. -/
def VsO (w : Word) (c : Curve) : TopologicalSpace.Opens ℂ := ⟨Vs w c, isOpen_Vs w c⟩

theorem pocket_sub_offTr {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    points p.dom ⊆ H \ c.finiteTrace := by
  obtain ⟨z, -, e⟩ := hp.2.2.2.1
  rw [e]
  exact connectedComponentIn_subset _ _

theorem mem_Vs {w : Word} {c : Curve} {p : Pocket} (hp : p.eligible w c) :
    points p.dom ⊆ Vs w c := fun _ hz => mem_iUnion₂.2 ⟨p, hp, hz⟩

theorem Vs_sub (w : Word) (c : Curve) : Vs w c ⊆ H \ c.finiteTrace :=
  iUnion₂_subset fun _ hp => pocket_sub_offTr hp.1

/-- The rest of the complement of the trace is open: it is a union of components. -/
theorem isOpen_offTr_diff_Vs (w : Word) (c : Curve) :
    IsOpen ((H \ c.finiteTrace) \ Vs w c) := by
  set A := H \ c.finiteTrace with hA
  have hAo : IsOpen A := (offTr c).isOpen
  refine isOpen_iff_mem_nhds.2 fun z hz => Filter.mem_of_superset
    ((hAo.connectedComponentIn).mem_nhds (mem_connectedComponentIn hz.1)) fun y hy =>
      ⟨connectedComponentIn_subset _ _ hy, fun hyV => hz.2 ?_⟩
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hyV
  obtain ⟨z₀, -, e⟩ := hp.1.2.2.2.1
  rw [e] at hyp
  have h1 : connectedComponentIn A z = connectedComponentIn A y := connectedComponentIn_eq hy
  have h2 : connectedComponentIn A z₀ = connectedComponentIn A y := connectedComponentIn_eq hyp
  refine mem_Vs hp ?_
  rw [e, h2, ← h1]
  exact mem_connectedComponentIn hz.1

theorem isOpen_Vs_diff {w : Word} {c : Curve} {p : Pocket} (hp : p.eligible w c) :
    IsOpen (Vs w c \ points p.dom) := by
  have e : Vs w c \ points p.dom = Vs w c ∩ ((H \ c.finiteTrace) \ points p.dom) := by
    ext z
    exact ⟨fun h => ⟨h.1, Vs_sub w c h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [e]
  exact (isOpen_Vs w c).inter (isOpen_diff_comp (offTr c).isOpen hp.1.2.2.2.1)

/-! ### (C2) from the characters of the conditional kernel at the countable family -/

/-- **(C2) of node 4.5 from pocket tests only.** For almost every chord, a mean `M c` locally
integrable on the union of the eligible pockets with the point mean of each eligible pocket, and
the Gaussian characters of the conditional kernel at the tests of the countable family inside
the union, with the covariance off the trace. -/
theorem C2_of_pocketChar {k : ℝ} {w : Word} [IsFiniteMeasure (paired k w)]
    (M : Curve → ℂ → ℝ)
    (hM : ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (Vs w c) ∧
      ∀ p : Pocket, p.eligible w c → PointMean k w p (M c))
    (hchar : ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ s k', ob s ⊆ Vs w c →
      ∫ u, Complex.exp (Complex.I * (u (ψt s k') : ℂ)) ∂(paired k w).condKernel c =
        gCF (offTr c) (M c) (ψt s k')) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) := by
  refine ⟨(paired k w).condKernel, given_condKernel, ?_⟩
  filter_upwards [hM, hchar] with c hMc hc
  have hG := zbgff_of_char (U := offTr c) (W := VsO w c) (offTr_sub c) (Vs_sub w c)
    (isOpen_offTr_diff_Vs w c) hMc.1 hc
  exact pocketFields_on (VsO w c) (M c) (fun z hz => offTr_sub c (Vs_sub w c hz))
    (fun p hp => mem_Vs hp) (fun p hp => isOpen_Vs_diff hp) hG
    (fun p hp => pocketMean_of_point hp.1 (hMc.2 p hp))

/-! ### The conditional character at the end, for every test -/

section End

open IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5M

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **The conditional character of the field given the end** is the Gaussian character with the
conditional mean given the end and the covariance off the whole trace, for every test. -/
theorem condChar_end {k : ℝ} (hC : SignedCoupling k w P F X B h)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) {Mn : ℕ → Ω → HField}
    (hG : ∀ n, GreenGiven P (hS n).measurableSpace h (Mn n) fun ω => offAt (X ω) (S n ω))
    (Φ : HTest) :
    P[fun ω => cis (h ω Φ) | ⨆ n, (hS n).measurableSpace] =ᵐ[P] fun ω =>
      charGaussian (P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω)
        (QuantumZipper.zeroGFFTestCov (offTr (X ω).path) Φ Φ) := by
  have : IsProbabilityMeasure P := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have hXm : Measurable fun ω => h ω Φ := (LQGMetric.measurable_distOn_apply Φ).comp hhm
  have hcent := IGBlueprint.Lib.N2_2Integrand.gff_centred (q := k) (w := w) hC
  have hint : Integrable (fun ω => h ω Φ) P := by
    have h1 : Integrable (fun ω => (h ω - IGBlueprint.Lib.N2_2Integrand.meanD w k) Φ) P :=
      (hcent.process.gaussian.hasGaussianLaw_eval Φ).memLp_two.integrable one_le_two
    refine (h1.add (integrable_const (IGBlueprint.Lib.N2_2Integrand.meanD w k Φ))).congr
      (Eventually.of_forall fun ω => ?_)
    simp
  have hA : ∀ n, ∀ᵐ ω ∂P, IsOpen (offAt (X ω) (S n ω)) ∧ offAt (X ω) (S n ω) ⊆ QuantumZipper.H :=
    fun n => by
      filter_upwards [hC.2.2, hSl n] with ω h1 h2
      exact offAt_open h1 h2
  have hc : ∀ n, (fun ω => Mn n ω Φ) =ᵐ[P] P[fun ω => h ω Φ | (hS n).measurableSpace] :=
    fun n => (condExp_of_greenGiven (hG n) (hA n) Φ hint).symm
  have hL := tendsto_ae_condExp (μ := P) (ℱ := stopFilt hS hmono) (fun ω => h ω Φ)
  refine condExp_limit (stopFilt hS hmono) hXm (m := fun n ω => Mn n ω Φ)
    (v := fun n ω => greenCov (offAt (X ω) (S n ω)) Φ Φ) (fun n => (hG n).2.2 Φ) ?_
  filter_upwards [hL, ae_all_iff.2 hc, hfg, ae_all_iff.2 hSl, hSt] with ω h1 h2 h3 h4 h5
  exact ⟨h1.congr fun n => (h2 n).symm, IGBlueprint.Lib.N4_5Q.traceCov (X ω) h3.2 _
    (monotone_nat_of_le_succ fun n => hmono n ω) h4 h5 Φ⟩

end End

/-! ### Legal words: the eligible pockets fill the complement of the trace -/

section Legal

attribute [local instance] PathMeasurable.sph_borel

/-- **The chords meeting an open set form a measurable event.** -/
theorem measurableSet_meet {U : Set ℂ} (hU : IsOpen U) :
    MeasurableSet {c : Curve | (c.finiteTrace ∩ U).Nonempty} := by
  have e : {c : Curve | (c.finiteTrace ∩ U).Nonempty} =
      ⋃ q : ℚ, (fun c : Curve => c.run q) ⁻¹' (pt '' U) := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    exact IGBlueprint.Lib.N4_5M.finiteTrace_inter_nonempty_iff c hU
  rw [e]
  exact MeasurableSet.iUnion fun q =>
    IGBlueprint.Lib.N1_1.measurable_run (q : ℝ) (OnePoint.isOpenMap_coe U hU).measurableSet

/-- **For a legal word, almost surely the eligible pockets fill the complement of the trace**, so
the event `ob s ⊆ Vs w c` is, up to a null set, the measurable event that `ob s ⊆ ℍ` misses the
trace. -/
theorem ae_Vs_legal {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) (hl : w.legal) :
    ∀ᵐ c ∂chordal k w, Vs w c = H \ c.finiteTrace := by
  filter_upwards [IGBlueprint.Lib.N4_5I.C3 k w hk hw hl] with c hc
  refine (Vs_sub w c).antisymm fun z hz => ?_
  obtain ⟨p, hp, e⟩ := hc _ ⟨z, hz, rfl⟩
  refine mem_Vs (p := p) ⟨hp, Or.inr (Or.inl hl)⟩ ?_
  rw [← e]
  exact mem_connectedComponentIn hz

end Legal

end IGBlueprint.Lib.N4_5ZR
