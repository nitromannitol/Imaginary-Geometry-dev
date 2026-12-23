import IGBlueprint.Lib.N25_3FinProd
import IGBlueprint.Lib.N25_3FinLim

/-!
# Node 25.3: the field of the window, test by test

`Rd C A φ n` reads `φ` from the field well inside the window, on the `n`-th set of the chain of
the window. These readings are conditionally Gaussian given the window (`cg_sel`), so they converge
(`exists_lim`). The limits are independent of the rest of the field (`lim_id`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  N25_1Fin N22_1Fin N2_3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U} {A : Ω → Window}

theorem measurable_glue {ι E : Type} [Countable ι] [MeasurableSpace E] {σ : Ω → ι}
    (hσ : ∀ i, MeasurableSet (σ ⁻¹' {i})) {F : ι → Ω → E} (hF : ∀ i, Measurable (F i)) :
    Measurable fun x => F (σ x) x := by
  intro D hD
  have e : (fun x => F (σ x) x) ⁻¹' D = ⋃ i, σ ⁻¹' {i} ∩ F i ⁻¹' D := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun hx => ⟨σ x, rfl, hx⟩, fun ⟨i, hi, hx⟩ => by
      have : σ x = i := hi
      show F (σ x) x ∈ D
      rw [this]; exact hx⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => (hσ i).inter (hF i hD)

omit [IsProbabilityMeasure P] in
theorem measurable_L (C : Core b P h) (v : HH) : Measurable (C.L v : Ω → ℝ) :=
  (Lp.stronglyMeasurable (C.L v)).measurable

omit [IsProbabilityMeasure P] in
theorem setInt_wt {E : Set Ω} (hE : MeasurableSet E) (f : Ω → ℂ) :
    ∫ x in E, f x ∂P = ∫ x, wt E x * f x ∂P := by
  rw [← integral_indicator hE]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold wt
  by_cases hx : x ∈ E <;> simp [hx]

/-- Selections of vectors are conditionally Gaussian. -/
theorem cg_sel (C : Core b P h) (hA : Measurable A) (hAU : ∀ x, A x ≤ b.U)
    (hc : Cont b P h A) {ι : Type} [Countable ι] (S : Sel b ι) {v : ι → HH}
    (hv : ∀ i, v i ∈ rg (oWin (S.s i))) :
    CG P (observed A) (fun x => C.L (v (S.σ (A x))) x) fun x => ‖v (S.σ (A x))‖ ^ 2 := by
  have hσ : ∀ i, MeasurableSet ((fun x => S.σ (A x)) ⁻¹' {i}) := fun i => hA (S.meas i)
  refine ⟨(measurable_glue hσ fun i => measurable_L C (v i)).aemeasurable, ?_,
    ae_of_all _ fun x => sq_nonneg _, ?_⟩
  · have h1 : Measurable fun V => ‖v (S.σ V)‖ ^ 2 :=
      measurable_glue (Ω := Window) (σ := S.σ) S.meas (F := fun i _ => ‖v i‖ ^ 2)
        fun i => measurable_const
    have h2 : Measurable[observed A] fun x => ‖v (S.σ (A x))‖ ^ 2 := h1.comp (comap_measurable A)
    exact h2.stronglyMeasurable.aestronglyMeasurable
  · rintro s _ ⟨B, hB, rfl⟩
    have h1 := prod_sel C hA hAU hc S hB (Z := fun _ _ => 1)
      (fun i _ => aestronglyMeasurable_const) (fun i x => by simp) (v := fun i => s • v i)
      fun i => Submodule.smul_mem _ _ (hv i)
    simp only [one_mul] at h1
    rw [setInt_wt (hA hB), setInt_wt (hA hB)]
    refine Eq.trans (integral_congr_ae ?_) (h1.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
    · have h2 : ∀ᵐ x ∂P, ∀ i, C.L (s • v i) x = s * C.L (v i) x := by
        refine ae_all_iff.2 fun i => ?_
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul s (C.L (v i))] with x hx
        rw [hx]; rfl
      filter_upwards [h2] with x hx
      show _ * _ = _ * cis (C.L (s • v (S.σ (A x))) x)
      rw [hx]
    · show _ * egau _ = _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; rfl

/-- The reading of `φ` on the `n`-th set of the chain. -/
def Rd (C : Core b P h) (A : Ω → Window) (φ : TestC) (n : ℕ) (x : Ω) : ℝ :=
  C.L (rv (oWin (sn (A x) n)) φ) x

/-- Two sets of the chain. -/
def sel2 (b : Background) (m n : ℕ) : Sel b (Finset ℕ × Finset ℕ) where
  σ V := (sn V m, sn V n)
  meas i := by
    have e : (fun V : Window => (sn V m, sn V n)) ⁻¹' {i} = {V | sn V m = i.1} ∩ {V | sn V n = i.2} := by
      ext V; exact Prod.ext_iff
    rw [e]; exact (measurableSet_sn_eq m i.1).inter (measurableSet_sn_eq n i.2)
  s i := i.2
  sub V _ := kSet_sn_subset V n

omit [IsProbabilityMeasure P] in
theorem measurable_Rd (C : Core b P h) (hA : Measurable A) (φ : TestC) (n : ℕ) :
    Measurable (Rd C A φ n) :=
  measurable_glue (σ := fun x => sn (A x) n) (fun i => hA (measurableSet_sn_eq n i))
    (F := fun i => (C.L (rv (oWin i) φ) : Ω → ℝ)) fun _ => measurable_L C _

/-- The variance of a reading. -/
def Vr (A : Ω → Window) (φ : TestC) (n : ℕ) (x : Ω) : ℝ := ‖rv (oWin (sn (A x) n)) φ‖ ^ 2

theorem measurable_Vr (hA : Measurable A) (φ : TestC) (n : ℕ) : Measurable (Vr A φ n) :=
  measurable_glue (σ := fun x => sn (A x) n) (fun i => hA (measurableSet_sn_eq n i))
    (F := fun i _ => ‖rv (oWin i) φ‖ ^ 2) fun _ => measurable_const

theorem oWin_mono {s t : Finset ℕ} (h : s ⊆ t) : oWin s ≤ oWin t := oSet_mono h

theorem cover_sn (V : Window) : (V : Set ℂ) ⊆ ⋃ n, (oWin (sn V n) : Set ℂ) := fun z hz => by
  obtain ⟨n, hn⟩ := exists_sn (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
  exact mem_iUnion.2 ⟨n, hn rfl⟩

theorem tendsto_rvA {V : Window} (hV : ZBAdmissible V) (φ : TestC) :
    Tendsto (fun n => rv (oWin (sn V n)) φ) atTop (𝓝 (rv V φ)) :=
  tendsto_rv (fun _ _ hmn => oWin_mono (sn_mono V hmn)) (oWin_sn_le V) (cover_sn V) hV φ

theorem cg_Rd (C : Core b P h) (hA : Measurable A) (hall : ∀ x, b.allowed (A x))
    (hc : Cont b P h A) (φ : TestC) (n : ℕ) : CG P (observed A) (Rd C A φ n) (Vr A φ n) :=
  cg_sel C hA (fun x => (hall x).1) hc (sel2 b 0 n) (v := fun i => rv (oWin i.2) φ)
    fun _ => rv_mem _ _

theorem cg_diff (hb : b.valid) (C : Core b P h) (hA : Measurable A)
    (hall : ∀ x, b.allowed (A x)) (hc : Cont b P h A) (φ : TestC) {m n : ℕ} (hmn : m ≤ n) :
    CG P (observed A) (fun x => Rd C A φ n x - Rd C A φ m x) fun x => Vr A φ n x - Vr A φ m x := by
  classical
  have h1 := cg_sel C hA (fun x => (hall x).1) hc (sel2 b m n)
    (v := fun i => if i.1 ⊆ i.2 then rv (oWin i.2) φ - rv (oWin i.1) φ else 0) fun i => by
      by_cases hi : i.1 ⊆ i.2
      · rw [ite_eq_left hi]
        exact sub_mem (rv_mem _ _) (rg_mono (oWin_mono hi) (rv_mem _ _))
      · rw [ite_eq_right hi]; exact Submodule.zero_mem _
  have hs : ∀ x, sn (A x) m ⊆ sn (A x) n := fun x => sn_mono _ hmn
  refine h1.congr ?_ (ae_of_all _ fun x => ?_)
  · have h2 : ∀ᵐ x ∂P, ∀ i : Finset ℕ × Finset ℕ, C.L (rv (oWin i.2) φ - rv (oWin i.1) φ) x =
        C.L (rv (oWin i.2) φ) x - C.L (rv (oWin i.1) φ) x := by
      refine ae_all_iff.2 fun i => ?_
      rw [map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [h2] with x hx
    show C.L (if sn (A x) m ⊆ sn (A x) n then rv (oWin (sn (A x) n)) φ - rv (oWin (sn (A x) m)) φ
      else 0) x = _
    rw [ite_eq_left (hs x)]
    exact hx (sn (A x) m, sn (A x) n)
  · show ‖(if sn (A x) m ⊆ sn (A x) n then rv (oWin (sn (A x) n)) φ - rv (oWin (sn (A x) m)) φ
      else 0)‖ ^ 2 = _
    rw [ite_eq_left (hs x)]
    exact norm_rv_sub_sq (oWin_mono (hs x)) (InteractingSLE.GFF.zbAdmissible_mono
      (oWin_sn_le (A x) n) (adm_allowed hb (hall x))) φ

/-- `Z` is the limit in probability of `Y`. -/
def IsLim (P : Measure Ω) (Y : ℕ → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ks : ℕ → ℕ, StrictMono ks ∧
    ∀ᵐ x ∂P, Tendsto (fun j => Y (ns (ks j)) x) atTop (𝓝 (Z x))

omit mΩ in
theorem tendsto_Vr (hb : b.valid) (hall : ∀ x, b.allowed (A x)) (φ : TestC) (x : Ω) :
    Tendsto (fun n => Vr A φ n x) atTop (𝓝 (greenCov (points (A x)) φ φ)) := by
  have hV := adm_allowed hb (hall x)
  have h1 := ((tendsto_rvA hV φ).norm).pow 2
  rw [norm_rv_sq hV] at h1
  exact h1

theorem exists_reading (hb : b.valid) (C : Core b P h) (hA : Measurable A)
    (hall : ∀ x, b.allowed (A x)) (hc : Cont b P h A) (φ : TestC) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ IsLim P (Rd C A φ) Z :=
  exists_lim hA.comap_le (v := Vr A φ) (w := fun x => greenCov (points (A x)) φ φ)
    (measurable_Rd C hA φ) (fun _ _ hmn => cg_diff hb C hA hall hc φ hmn)
    (fun n => (measurable_Vr hA φ n).aemeasurable) (ae_of_all _ (tendsto_Vr hb hall φ))

theorem cg_lim (hb : b.valid) (C : Core b P h) (hA : Measurable A) (hall : ∀ x, b.allowed (A x))
    (hc : Cont b P h A) {φ : TestC} {Z : Ω → ℝ} (hZ : IsLim P (Rd C A φ) Z) :
    CG P (observed A) Z fun x => greenCov (points (A x)) φ φ := by
  obtain ⟨ks, hks, h1⟩ := hZ id strictMono_id
  exact CG.lim hA.comap_le (fun j => cg_Rd C hA hall hc φ (ks j)) h1
    (ae_of_all _ fun x => (tendsto_Vr hb hall φ x).comp hks.tendsto_atTop)

omit [IsProbabilityMeasure P] in
/-- A linear relation of the readings passes to the limits. -/
theorem IsLim.eq {Y Y' Y'' : ℕ → Ω → ℝ} {Z Z' Z'' : Ω → ℝ} (h1 : IsLim P Y Z) (h2 : IsLim P Y' Z')
    (h3 : IsLim P Y'' Z'') {c : ℝ} (he : ∀ n, ∀ᵐ x ∂P, Y'' n x = c * Y n x + Y' n x) :
    ∀ᵐ x ∂P, Z'' x = c * Z x + Z' x := by
  obtain ⟨k1, hk1, l1⟩ := h1 id strictMono_id
  obtain ⟨k2, hk2, l2⟩ := h2 k1 hk1
  obtain ⟨k3, hk3, l3⟩ := h3 (k1 ∘ k2) (hk1.comp hk2)
  filter_upwards [l1, l2, l3, ae_all_iff.2 he] with x a1 a2 a3 a4
  refine tendsto_nhds_unique a3 ?_
  have b1 := (a1.comp (hk2.comp hk3).tendsto_atTop).const_mul c
  have b2 := a2.comp hk3.tendsto_atTop
  exact (b1.add b2).congr fun j => (a4 _).symm

omit [IsProbabilityMeasure P] in
theorem lim_add_smul (hb : b.valid) (C : Core b P h) (hall : ∀ x, b.allowed (A x)) {φ ψ : TestC}
    (c : ℝ) {Z Z' Z'' : Ω → ℝ} (h1 : IsLim P (Rd C A φ) Z) (h2 : IsLim P (Rd C A ψ) Z')
    (h3 : IsLim P (Rd C A (c • φ + ψ)) Z'') : ∀ᵐ x ∂P, Z'' x = c * Z x + Z' x := by
  refine IsLim.eq h1 h2 h3 fun n => ?_
  have h4 : ∀ᵐ x ∂P, ∀ s : Finset ℕ, C.L (c • rv (oWin s) φ + rv (oWin s) ψ) x =
      c * C.L (rv (oWin s) φ) x + C.L (rv (oWin s) ψ) x := by
    refine ae_all_iff.2 fun s => ?_
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (c • C.L (rv (oWin s) φ)) (C.L (rv (oWin s) ψ)),
      Lp.coeFn_smul c (C.L (rv (oWin s) φ))] with x a1 a2
    rw [a1, Pi.add_apply, a2]; rfl
  filter_upwards [h4] with x hx
  have hW := InteractingSLE.GFF.zbAdmissible_mono (oWin_sn_le (A x) n) (adm_allowed hb (hall x))
  unfold Rd
  rw [rv_add hW, rv_smul hW]
  exact hx _

omit [IsProbabilityMeasure P] in
/-- Laplacians supported in the window are read exactly. -/
theorem lim_lap (hb : b.valid) (C : Core b P h) (hall : ∀ x, b.allowed (A x))
    (f : zsSub (b.U : Set ℂ)) {Z : Ω → ℝ} (hZ : IsLim P (Rd C A (extC b.U (cmTestOn f))) Z) :
    ∀ᵐ x ∂P, tsupport f.1 ⊆ points (A x) → Z x = h x (cmTestOn f) := by
  obtain ⟨ks, hks, h1⟩ := hZ id strictMono_id
  filter_upwards [h1, C.lap f] with x hx hf hsub
  obtain ⟨n, hn⟩ := exists_sn f.2.2.1.isCompact hsub
  refine tendsto_nhds_unique hx ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hks.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
  have hs : tsupport f.1 ⊆ (oWin (sn (A x) (ks j)) : Set ℂ) :=
    hn.trans (oSet_mono (sn_mono _ hj))
  have hW := InteractingSLE.GFF.zbAdmissible_mono (oWin_sn_le (A x) (ks j))
    (adm_allowed hb (hall x))
  have h2 := rv_lap hW ⟨f.1, f.2.1, f.2.2.1, hs⟩
  have h3 : rv (oWin (sn (A x) (ks j))) (extC b.U (cmTestOn f)) = gd (up f) := by
    refine Eq.trans (rv_congr hW fun z _ => ?_) h2
    rw [coe_extC]; rfl
  show _ = C.L (rv (oWin (sn (A x) (ks j))) (extC b.U (cmTestOn f))) x
  rw [h3, hf]

end IGBlueprint.Lib.N25_3Fin
