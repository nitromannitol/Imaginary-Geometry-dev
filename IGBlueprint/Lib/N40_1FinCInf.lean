import Mathlib

/-!
# Node 40.1: locally uniform convergence with all derivatives

`CV V fn f`: continuous convergence on `V`. `CU k V fn f`: the same for the derivatives up to order `k`.
The class is closed under bilinear maps and composition with smooth maps, and contains the locally
uniformly convergent sequences of holomorphic functions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace IGBlueprint.Lib.N40_1Fin

/-- Continuous convergence. -/
def CV {E : Type} [TopologicalSpace E] (V : Set ℂ) (fn : ℕ → ℂ → E) (f : ℂ → E) : Prop :=
  ∀ z ∈ V, Tendsto (fun p : ℕ × ℂ => fn p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z))

section CV

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {V : Set ℂ} {fn : ℕ → ℂ → E} {f : ℂ → E}

theorem CV.at {E : Type} [TopologicalSpace E] {fn : ℕ → ℂ → E} {f : ℂ → E} (h : CV V fn f) {z : ℂ}
    (hz : z ∈ V) {zn : ℕ → ℂ} (hzn : Tendsto zn atTop (𝓝 z)) : Tendsto (fun n => fn n (zn n)) atTop (𝓝 (f z)) :=
  (h z hz).comp (tendsto_id.prodMk hzn)

theorem CV.comp {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {fn : ℕ → ℂ → E} {f : ℂ → E}
    (h : CV V fn f) {Φ : E → F} (hΦ : Continuous Φ) :
    CV V (fun n z => Φ (fn n z)) fun z => Φ (f z) := fun z hz => (hΦ.tendsto _).comp (h z hz)

theorem CV.prod {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {fn : ℕ → ℂ → E} {f : ℂ → E}
    {gn : ℕ → ℂ → F} {g : ℂ → F} (h : CV V fn f) (h' : CV V gn g) :
    CV V (fun n z => (fn n z, gn n z)) fun z => (f z, g z) := fun z hz => (h z hz).prodMk_nhds (h' z hz)

theorem CV.tail {E : Type} [TopologicalSpace E] {fn : ℕ → ℂ → E} {f : ℂ → E} (h : CV V fn f) {ns : ℕ → ℕ}
    (hns : Tendsto ns atTop atTop) : CV V (fun n => fn (ns n)) f := fun z hz =>
  (h z hz).comp ((hns.comp tendsto_fst).prodMk tendsto_snd)

theorem CV.mono {E : Type} [TopologicalSpace E] {fn : ℕ → ℂ → E} {f : ℂ → E} (h : CV V fn f) {W : Set ℂ}
    (hW : W ⊆ V) : CV W fn f := fun z hz => h z (hW hz)

theorem CV.congr {E : Type} [TopologicalSpace E] {fn gn : ℕ → ℂ → E} {f g : ℂ → E} (h : CV V fn f)
    (hV : IsOpen V) (h1 : ∀ n, EqOn (fn n) (gn n) V) (h2 : EqOn f g V) : CV V gn g := fun z hz => by
  rw [← h2 hz]
  refine (h z hz).congr' ?_
  filter_upwards [(tendsto_snd : Tendsto Prod.snd (atTop ×ˢ 𝓝 z) (𝓝 z)).eventually (hV.mem_nhds hz)]
    with p hp using h1 p.1 hp

/-- Composition of continuously convergent sequences. -/
theorem CV.comp_cv {E : Type} [TopologicalSpace E] {W : Set ℂ} {fn : ℕ → ℂ → E} {f : ℂ → E} (h : CV W fn f)
    {gn : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hg : CV V gn g) (hm : MapsTo g V W) :
    CV V (fun n z => fn n (gn n z)) fun z => f (g z) := fun z hz =>
  (h _ (hm hz)).comp (tendsto_fst.prodMk (hg z hz))

theorem CV.continuousOn (h : CV V fn f) (hV : IsOpen V) : ContinuousOn f V := by
  intro z hz
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have h1 := Metric.tendsto_nhds.1 (h z hz) (ε / 2) (half_pos hε)
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 h1
  filter_upwards [interior_mem_nhds.2 hB, hV.mem_nhds hz] with y hy hyV
  have h2 := (h y hyV).comp (tendsto_id.prodMk (tendsto_const_nhds (x := y) (f := (atTop : Filter ℕ))))
  have h3 : ∀ᶠ n in atTop, dist (fn n y) (f z) < ε / 2 := by
    filter_upwards [hA] with n hn
    exact hAB (mk_mem_prod hn (interior_subset hy))
  have h4 := le_of_tendsto ((h2.dist (tendsto_const_nhds (x := f z)))) (h3.mono fun n hn => hn.le)
  linarith

theorem CV.tluo (h : CV V fn f) (hV : IsOpen V) : TendstoLocallyUniformlyOn fn f atTop V := by
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε z hz => ?_
  have hc := (h.continuousOn hV).continuousAt (hV.mem_nhds hz)
  have h1 := Metric.tendsto_nhds.1 (h z hz) (ε / 2) (half_pos hε)
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 h1
  refine ⟨B ∩ {y | dist (f y) (f z) < ε / 2}, mem_nhdsWithin_of_mem_nhds
    (inter_mem hB (Metric.tendsto_nhds.1 hc _ (half_pos hε))), ?_⟩
  filter_upwards [hA] with n hn y hy
  have h2 : dist (fn n y) (f z) < ε / 2 := hAB (mk_mem_prod hn hy.1)
  have h3 := dist_triangle_right (f y) (fn n y) (f z)
  have h4 : dist (f y) (f z) < ε / 2 := hy.2
  linarith

theorem cv_of_tluo (h : TendstoLocallyUniformlyOn fn f atTop V) (hV : IsOpen V) (hf : ContinuousOn f V) :
    CV V fn f := by
  intro z hz
  have h1 : Tendsto (fun p : ℕ × ℂ => f p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) :=
    (hf.continuousAt (hV.mem_nhds hz)).tendsto.comp tendsto_snd
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨B, hB, h2⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 h (ε / 2) (half_pos hε) z hz
  rw [hV.nhdsWithin_eq hz] at hB
  have h3 := Metric.tendsto_nhds.1 h1 (ε / 2) (half_pos hε)
  filter_upwards [h3, prod_mem_prod h2 hB] with p hp hq
  have h4 : dist (f p.2) (fn p.1 p.2) < ε / 2 := hq.1 p.2 hq.2
  have h5 := dist_triangle_left (fn p.1 p.2) (f z) (f p.2)
  linarith

/-- Uniform convergence on compact subsets. -/
theorem CV.unif (h : CV V fn f) (hV : IsOpen V) {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ V) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ K, dist (f z) (fn n z) < ε :=
  Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact hV).1 (h.tluo hV) K hKV hK)
    ε hε

end CV

/-- Continuous convergence of the derivatives up to order `k`. -/
def CU : (k : ℕ) → {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → (V : Set ℂ) →
    (ℕ → ℂ → E) → (ℂ → E) → Prop
  | 0, _, _, _, V, fn, f => CV V fn f
  | k + 1, _, _, _, V, fn, f => CV V fn f ∧ (∀ n, DifferentiableOn ℝ (fn n) V) ∧ DifferentiableOn ℝ f V ∧
      CU k V (fun n => fderiv ℝ (fn n)) (fderiv ℝ f)

section CU

variable {V : Set ℂ}

theorem CU.cv {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {fn : ℕ → ℂ → E} {f : ℂ → E}
    (h : CU k V fn f) : CV V fn f := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem CU.pred {k : ℕ} : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {fn : ℕ → ℂ → E} {f : ℂ → E},
    CU (k + 1) V fn f → CU k V fn f := by
  induction k with
  | zero => exact fun h => h.1
  | succ k ih => exact fun h => ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩

theorem CU.congr (hV : IsOpen V) {k : ℕ} : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fn gn : ℕ → ℂ → E} {f g : ℂ → E}, CU k V fn f → (∀ n, EqOn (fn n) (gn n) V) → EqOn f g V →
    CU k V gn g := by
  induction k with
  | zero => exact fun h h1 h2 => CV.congr h hV h1 h2
  | succ k ih =>
    intro E _ _ fn gn f g h h1 h2
    refine ⟨h.1.congr hV h1 h2, fun n => (h.2.1 n).congr fun z hz => (h1 n hz).symm,
      h.2.2.1.congr fun z hz => (h2 hz).symm, ih h.2.2.2 (fun n z hz => ?_) fun z hz => ?_⟩
    · exact Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hV.mem_nhds hz) (h1 n))
    · exact Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hV.mem_nhds hz) h2)

theorem CU.add (hV : IsOpen V) {k : ℕ} : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fn gn : ℕ → ℂ → E} {f g : ℂ → E}, CU k V fn f → CU k V gn g →
    CU k V (fun n z => fn n z + gn n z) fun z => f z + g z := by
  induction k with
  | zero => exact fun h h' => (CV.prod h h').comp (Φ := fun p => p.1 + p.2) (by fun_prop)
  | succ k ih =>
    intro E _ _ fn gn f g h h'
    refine ⟨(h.1.prod h'.1).comp (Φ := fun p => p.1 + p.2) (by fun_prop), fun n => (h.2.1 n).add (h'.2.1 n),
      h.2.2.1.add h'.2.2.1, (ih h.2.2.2 h'.2.2.2).congr hV (fun n z hz => ?_) fun z hz => ?_⟩
    · exact (fderiv_fun_add ((h.2.1 n).differentiableAt (hV.mem_nhds hz))
        ((h'.2.1 n).differentiableAt (hV.mem_nhds hz))).symm
    · exact (fderiv_fun_add (h.2.2.1.differentiableAt (hV.mem_nhds hz))
        (h'.2.2.1.differentiableAt (hV.mem_nhds hz))).symm

theorem CU.clm (hV : IsOpen V) {k : ℕ} : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {fn : ℕ → ℂ → E} {f : ℂ → E},
    CU k V fn f → CU k V (fun n z => L (fn n z)) fun z => L (f z) := by
  induction k with
  | zero => exact fun L _ _ h => CV.comp h L.continuous
  | succ k ih =>
    intro E F _ _ _ _ L fn f h
    refine ⟨h.1.comp L.continuous, fun n => L.differentiable.comp_differentiableOn (h.2.1 n),
      L.differentiable.comp_differentiableOn h.2.2.1,
      (ih (ContinuousLinearMap.compL ℝ ℂ E F L) h.2.2.2).congr hV (fun n z hz => ?_) fun z hz => ?_⟩
    · exact (L.hasFDerivAt.comp z ((h.2.1 n).differentiableAt (hV.mem_nhds hz)).hasFDerivAt).fderiv.symm
    · exact (L.hasFDerivAt.comp z (h.2.2.1.differentiableAt (hV.mem_nhds hz)).hasFDerivAt).fderiv.symm

theorem CU.bilin (hV : IsOpen V) {k : ℕ} : ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {fn : ℕ → ℂ → E} {f : ℂ → E} {gn : ℕ → ℂ → F} {g : ℂ → F},
    CU k V fn f → CU k V gn g → CU k V (fun n z => B (fn n z) (gn n z)) fun z => B (f z) (g z) := by
  induction k with
  | zero => exact fun B _ _ _ _ h h' => (CV.prod h h').comp (Φ := fun p => B p.1 p.2) (by fun_prop)
  | succ k ih =>
    intro E F G _ _ _ _ _ _ B fn f gn g h h'
    have hB : Continuous fun p : E × F => B p.1 p.2 := by fun_prop
    have key : ∀ {u : ℂ → E} {w : ℂ → F} {z : ℂ}, DifferentiableAt ℝ u z → DifferentiableAt ℝ w z →
        HasFDerivAt (fun y => B (u y) (w y)) (B.precompR ℂ (u z) (fderiv ℝ w z) +
          B.precompL ℂ (fderiv ℝ u z) (w z)) z := fun hu hw =>
      B.hasFDerivAt_of_bilinear hu.hasFDerivAt hw.hasFDerivAt
    refine ⟨(h.1.prod h'.1).comp hB, fun n z hz => (key ((h.2.1 n).differentiableAt (hV.mem_nhds hz))
      ((h'.2.1 n).differentiableAt (hV.mem_nhds hz))).differentiableAt.differentiableWithinAt,
      fun z hz => (key (h.2.2.1.differentiableAt (hV.mem_nhds hz))
      (h'.2.2.1.differentiableAt (hV.mem_nhds hz))).differentiableAt.differentiableWithinAt,
      ((ih (B.precompR ℂ) h.pred h'.2.2.2).add hV (ih (B.precompL ℂ) h.2.2.2 h'.pred)).congr hV
        (fun n z hz => ?_) fun z hz => ?_⟩
    · exact (key ((h.2.1 n).differentiableAt (hV.mem_nhds hz))
        ((h'.2.1 n).differentiableAt (hV.mem_nhds hz))).fderiv.symm
    · exact (key (h.2.2.1.differentiableAt (hV.mem_nhds hz))
        (h'.2.2.1.differentiableAt (hV.mem_nhds hz))).fderiv.symm

/-- Composition with a smooth map. -/
theorem CU.smooth (hV : IsOpen V) {k : ℕ} : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → F} (_ : ContDiff ℝ ∞ Φ) {fn : ℕ → ℂ → E} {f : ℂ → E},
    CU k V fn f → CU k V (fun n z => Φ (fn n z)) fun z => Φ (f z) := by
  induction k with
  | zero => exact fun hΦ _ _ h => CV.comp h hΦ.continuous
  | succ k ih =>
    intro E F _ _ _ _ Φ hΦ fn f h
    have hd : Differentiable ℝ Φ := hΦ.differentiable (by simp)
    have h1 : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
    refine ⟨h.1.comp hΦ.continuous, fun n => hd.comp_differentiableOn (h.2.1 n),
      hd.comp_differentiableOn h.2.2.1,
      ((ih h1 h.pred).bilin hV (ContinuousLinearMap.compL ℝ ℂ E F) h.2.2.2).congr hV
        (fun n z hz => ?_) fun z hz => ?_⟩
    · exact ((hd _).hasFDerivAt.comp z ((h.2.1 n).differentiableAt (hV.mem_nhds hz)).hasFDerivAt).fderiv.symm
    · exact ((hd _).hasFDerivAt.comp z (h.2.2.1.differentiableAt (hV.mem_nhds hz)).hasFDerivAt).fderiv.symm

/-- Holomorphic functions. -/
theorem CU.holo (hV : IsOpen V) {k : ℕ} : ∀ {fn : ℕ → ℂ → ℂ} {f : ℂ → ℂ}, CV V fn f →
    (∀ n, DifferentiableOn ℂ (fn n) V) → CU k V fn f := by
  induction k with
  | zero => exact fun h _ => h
  | succ k ih =>
    intro fn f h hn
    have h1 := h.tluo hV
    have hf : DifferentiableOn ℂ f V := h1.differentiableOn (Eventually.of_forall hn) hV
    have h2 : CV V (fun n => deriv (fn n)) (deriv f) :=
      cv_of_tluo (h1.deriv (Eventually.of_forall hn) hV) hV (hf.deriv hV).continuousOn
    let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ)
    refine ⟨h, fun n => (hn n).restrictScalars ℝ, hf.restrictScalars ℝ,
      ((ih h2 fun n => (hn n).deriv hV).clm hV L).congr hV (fun n z hz => ?_) fun z hz => ?_⟩
    · refine ((((hn n).differentiableAt (hV.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv.trans
        ?_).symm
      ext y; simp [L, mul_comm]
    · refine (((hf.differentiableAt (hV.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv.trans
        ?_).symm
      ext y; simp [L, mul_comm]

/-- The derivatives of the difference are small on compact sets. -/
theorem CU.small (hV : IsOpen V) {k : ℕ} : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fn : ℕ → ℂ → E} {f : ℂ → E}, CU k V fn f → ∀ {K : Set ℂ}, IsCompact K → K ⊆ V → ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ k (fun y => fn n y - f y) z‖ ≤ ε := by
  induction k with
  | zero =>
    intro E _ _ fn f h K hK hKV ε hε
    filter_upwards [CV.unif h hV hK hKV hε] with n hn z hz
    rw [norm_iteratedFDeriv_zero, ← dist_eq_norm, dist_comm]
    exact (hn z hz).le
  | succ k ih =>
    intro E _ _ fn f h K hK hKV ε hε
    filter_upwards [ih h.2.2.2 hK hKV hε] with n hn z hz
    rw [← norm_iteratedFDeriv_fderiv]
    have h1 : fderiv ℝ (fun y => fn n y - f y) =ᶠ[𝓝 z] fun y => fderiv ℝ (fn n) y - fderiv ℝ f y :=
      eventually_of_mem (hV.mem_nhds (hKV hz)) fun y hy => fderiv_fun_sub
        ((h.2.1 n).differentiableAt (hV.mem_nhds hy)) (h.2.2.1.differentiableAt (hV.mem_nhds hy))
    rw [(h1.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hn z hz

end CU

end IGBlueprint.Lib.N40_1Fin
