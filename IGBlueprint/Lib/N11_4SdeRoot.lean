import IGBlueprint.Lib.N11_4SdeTie

/-!
# Node 11.4, the walk side: `FirstSideFor` and `SecondSideFor` from the parts

`firstSide_of_parts`: the parts for the first walk (`i = true`) give `FirstSideFor Adm`.
`secondSide_of_parts`: the parts for the second walk (`i = false`) give `SecondSideFor Adm`.
`walkFor_of_parts`: together they give `WalkFor Adm`, the word of the join `n11_4_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sde

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo

/-- The four parts for the walk `i`. -/
structure Parts (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) : Prop where
  dep : ∀ k p, ordinary k → p.valid → p.one = none → DepPart Adm i k p
  mid : ∀ k p, ordinary k → p.valid → p.one = none → MidPart Adm i k p
  arr : ∀ k p, ordinary k → p.valid → p.one = none → ArrPart Adm i k p
  join : ∀ k p, ordinary k → p.valid → p.one = none → JoinPart Adm i k p

/-- The constant of the two statements. -/
def big (M : ℝ) : ℝ := M * M * Real.exp (3 * M)

theorem one_le_big {M : ℝ} (hM : 1 ≤ M) : 1 ≤ big M := by
  have : 1 ≤ Real.exp (3 * M) := Real.one_le_exp (by linarith)
  unfold big
  nlinarith [mul_le_mul hM hM zero_le_one (by linarith)]

theorem exp_le_big {M : ℝ} (hM : 1 ≤ M) : Real.exp (3 * M) ≤ big M :=
  le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)

theorem inv_big {M : ℝ} (hM : 1 ≤ M) : 1 / big M = 1/M * (1/M) * Real.exp (-(3 * M)) := by
  have : M ≠ 0 := by linarith
  unfold big
  rw [Real.exp_neg]
  field_simp

/-- The dummy in place of the first walk. -/
def none₁ : Curve × Ends := default

def view₁ (z : Curve × Ends) : View := ((z.1, none₁.1), (z.2, none₁.2))
theorem meas_view₁ : Measurable view₁ := by unfold view₁; fun_prop

/-! ### The first walk -/

/-- The data of `FirstFactor` from the references. -/
def firstOf (X : Quad) (Long : Set Curve) (N : ℝ) : FirstData where
  B := X.B.comap (fun c => (c, none₁.1)) (by fun_prop)
  Ld := X.L.comap (fun z => (view₁ z.1, z.2)) ((meas_view₁.comp measurable_fst).prodMk measurable_snd)
  T c a := {r | (view₁ (c, a), r) ∈ X.T ∧ (restoreCurve c a ∈ Long → 1/N ≤ (X.L (view₁ (c, a), r)).real univ)}
  finB := inferInstance
  finL := inferInstance

theorem firstFactor_of {A : Scheme} {C : Copy A} {k : ℝ} {p : Profile} {L D M d₀ d₁ : ℝ} {s : Side} {J₀ J₁ : Junction}
    (hL : 0 < L) (hD : 40*L < D) (hA : ∀ e, (A e).valid p e L) (hM : 1 ≤ M) {X : Quad}
    (h : Serves X (⟨k, p, L, true, s, C, D, J₀, J₁, d₀, d₁⟩ : Strand A) M) :
    FirstFactor C p k L D (big M) s (firstOf X (C.mTest L D false true) (big M)) := by
  set Φ : Strand A := ⟨k, p, L, true, s, C, D, J₀, J₁, d₀, d₁⟩ with hΦ
  have back : ∀ x ∈ C.mTest L D false false, restoreCurve (C.middle L D false x) (C.missing L D false x) = x :=
    restore_middle hL hA C hD false
  have hpre : ∀ x, Φ.pre x = Measure.dirac default := fun x => ite_eq_left rfl
  have hview : ∀ x y, Φ.view x y = view₁ (C.middle L D false x, C.missing L D false x) := fun x y => rfl
  have mreal : Measurable fun z : View × Curve => (X.L z).real univ :=
    (X.L.measurable_coe MeasurableSet.univ).ennreal_toReal
  have hrun : ∀ x y, Φ.run x y = (p.sideKernel k s x).map Prod.fst := fun x y => ite_eq_left rfl
  have htest : ∀ y, Φ.test y = FirstTest C p L D s := fun y => ite_eq_left rfl
  have hread : Φ.read = read₁ (C.wCut p L D s true) := by funext c; exact ite_eq_left rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx r hr => ⟨?_, fun hx' => ?_⟩⟩
  · have h1 := h.law x hx
    rw [hpre, ae_dirac_eq] at h1
    have h1 : ((Φ.run x default).restrict (Φ.test default)).map Φ.read = _ := h1
    rw [hrun, htest, hread, hview] at h1
    exact h1
  · refine (X.meas_T.preimage measurable_prodMk_left).inter ?_
    by_cases hl : restoreCurve (C.middle L D false x) (C.missing L D false x) ∈ C.mTest L D false true
    · simp only [hl, forall_const]
      exact measurableSet_le measurable_const (mreal.comp measurable_prodMk_left)
    · simp only [hl, false_implies]
      exact MeasurableSet.univ
  · have h1 := h.full x hx
    rw [hpre, ae_dirac_eq] at h1
    have h1 : ∀ᵐ r ∂X.B (Φ.view x default).1, (Φ.view x default, r) ∈ X.T := h1
    rw [hview] at h1
    by_cases hl : x ∈ C.mTest L D false true
    · have h2 := h.low x hl
      rw [hpre, ae_dirac_eq] at h2
      have h2 : ∀ᵐ r ∂X.B (Φ.view x default).1, _ ≤ (X.L (Φ.view x default, r)).real univ := h2
      rw [hview] at h2
      filter_upwards [h1, h2] with r r1 r2
      exact ⟨r1, fun _ => (inv_big hM).trans_le r2⟩
    · filter_upwards [h1] with r r1
      exact ⟨r1, fun hb => absurd (back x hx ▸ hb) hl⟩
  · refine (X.mass_le _).trans ?_
    rw [h.hK]
    exact exp_le_big hM
  · exact hr.2 (by rw [back x hx]; exact hx')

/-- **The first walk from its parts.** -/
theorem firstSide_of_parts {Adm : Profile → ℝ → Scheme → Prop} (hAdm : ∀ {p L A}, Adm p L A → AdmUsed p L A)
    (h : Parts Adm true) : FirstSideFor Adm := by
  intro _ _ k hk p hp hone
  filter_upwards [quads hAdm true (h.dep k p hk hp hone) (h.mid k p hk hp hone) (h.arr k p hk hp hone)
    (h.join k p hk hp hone), eventually_gt_atTop (0:ℝ)] with L hq hL
  intro A hA
  obtain ⟨M, D₀, X, hM, hD₀, hX, hloc⟩ := hq A hA
  have hv : ∀ e, (A e).valid p e L := (hAdm hA).1.redraw.1
  refine ⟨big M, D₀, fun C D s => firstOf (X C D s) (C.mTest L D false true) (big M), one_le_big hM, hD₀,
    fun C hC D hD hcl s => ?_, fun ε hε => ?_⟩
  · by_cases hne : (C.mTest L D false false).Nonempty
    · obtain ⟨J₀, J₁, d₀, d₁, hs⟩ := hX C hC D hD hcl hne s
      exact firstFactor_of hL (hD₀.trans_le hD) hv hM hs
    · exact ⟨fun x hx => absurd ⟨x, hx⟩ hne, fun x hx => absurd ⟨x, hx⟩ hne, fun x hx => absurd ⟨x, hx⟩ hne,
        fun x hx => absurd ⟨x, hx⟩ hne⟩
  · filter_upwards [hloc ε hε] with R hR
    intro C hC D hD hcl x hx z t s hz ht hm
    obtain ⟨J₀, J₁, d₀, d₁, hn⟩ := hR C hC D hD hcl ⟨x, hx⟩ s
    exact hn _ hz.1 _ ht.1 rfl ⟨rfl, z, t, hm, rfl, rfl, rfl⟩

/-! ### The second walk -/

def view₂ (X : Curve) (a : Ends) (q : Curve × Ends) : View := ((X, q.1), (a, q.2))

/-- The data of `SecondFactor` from the references. -/
def secondOf (X : Quad) : SecondData where
  B := X.B
  Ld := X.L.comap (fun z => (view₂ z.1.1.1 z.1.1.2 z.1.2, z.2)) (by unfold view₂; fun_prop)
  U c a := {z | (view₂ c a z.1, z.2) ∈ X.T}
  finB := inferInstance
  finL := inferInstance

theorem secondFactor_of {A : Scheme} {C : Copy A} {k : ℝ} {p : Profile} {L D M d₀ d₁ : ℝ} {s : Side} {J₀ J₁ : Junction}
    (hA : ∀ e, (A e).valid p e L) (hM : 1 ≤ M) {X : Quad}
    (h : Serves X (⟨k, p, L, false, s, C, D, J₀, J₁, d₀, d₁⟩ : Strand A) M) :
    SecondFactor C p k L D (big M) s (secondOf X) := by
  set Φ : Strand A := ⟨k, p, L, false, s, C, D, J₀, J₁, d₀, d₁⟩ with hΦ
  have nt : ¬((false : Bool) = true) := by decide
  have hpre : ∀ x, Φ.pre x = firstLaw C p k L D s x := fun x => ite_eq_right nt
  have hview : ∀ x y, Φ.view x y =
      view₂ (C.middle L D false x) (C.missing L D false x) (read₁ (C.wCut p L D s true) y) := fun x y => rfl
  have hrun : ∀ x y, Φ.run x y = (p.sideKernel k s x).condKernel y := fun x y => ite_eq_right nt
  have htest : ∀ y, Φ.test y = {c | (y, c) ∈ SideTest C p L D s} := fun y => ite_eq_right nt
  have hread : Φ.read = read₂ (C.wCut p L D s false) := by funext c; exact ite_eq_right nt
  have m1 : Measurable (read₁ (C.wCut p L D s true)) := measurable_read₁ _ (wCut_closed hA C s true)
  have m2 : Measurable (read₂ (C.wCut p L D s false)) := measurable_read₂ _ (wCut_closed hA C s false)
  have mS := measurableSet_sideTest (D := D) hA C s
  have mF := measurableSet_firstTest (D := D) hA C s
  have fin : ∀ x, IsProbabilityMeasure (p.sideKernel k s x) := fun x => N7_4Fin.sidek_prob x
  have mv : ∀ (c : Curve) (a : Ends), Measurable (view₂ c a) := fun c a => by unfold view₂; fun_prop
  -- the step is the law of the second walk
  have step : ∀ x ∈ C.mTest L D false false, ∀ᵐ y ∂firstLaw C p k L D s x,
      (secondOf X).step (C.middle L D false x) (C.missing L D false x) (read₁ (C.wCut p L D s true) y) =
        (((p.sideKernel k s x).condKernel y).restrict {c | (y, c) ∈ SideTest C p L D s}).map
          (read₂ (C.wCut p L D s false)) := by
    intro x hx
    have h1 := h.law x hx
    rw [hpre] at h1
    filter_upwards [h1] with y hy
    rw [hrun, htest, hread, hview] at hy
    rw [hy]
    unfold SecondData.step
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    rfl
  have law : ∀ x ∈ C.mTest L D false false, ∀ hm : Measurable (read₁ (C.wCut p L D s true)),
      ((p.sideKernel k s x).restrict (SideTest C p L D s)).map
          (fun y => (y.1, read₂ (C.wCut p L D s false) y.2)) =
        firstLaw C p k L D s x ⊗ₘ
          ((secondOf X).step (C.middle L D false x) (C.missing L D false x)).comap (read₁ (C.wCut p L D s true)) hm := by
    intro x hx hm
    have := fin x
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have mg : Measurable fun y : WalkPair => F (y.1, read₂ (C.wCut p L D s false) y.2) := by fun_prop
    have mi := mg.indicator mS
    have dis : p.sideKernel k s x = (p.sideKernel k s x).map Prod.fst ⊗ₘ (p.sideKernel k s x).condKernel :=
      ((p.sideKernel k s x).disintegrate _).symm
    rw [lintegral_map hF (by fun_prop), ← lintegral_indicator mS, Measure.lintegral_compProd hF]
    conv_lhs => rw [dis]
    rw [Measure.lintegral_compProd mi]
    have inner : ∀ y, ∫⁻ c, (SideTest C p L D s).indicator
        (fun y : WalkPair => F (y.1, read₂ (C.wCut p L D s false) y.2)) (y, c) ∂(p.sideKernel k s x).condKernel y =
        ∫⁻ e, F (y, e) ∂(((p.sideKernel k s x).condKernel y).restrict {c | (y, c) ∈ SideTest C p L D s}).map
          (read₂ (C.wCut p L D s false)) := by
      intro y
      rw [lintegral_map (show Measurable fun e => F (y, e) from hF.comp measurable_prodMk_left) m2, 
        ← lintegral_indicator (show MeasurableSet {c | (y, c) ∈ SideTest C p L D s} from measurable_prodMk_left mS)]
      rfl
    have out : ∀ y, y ∉ FirstTest C p L D s → ∫⁻ c, (SideTest C p L D s).indicator
        (fun y : WalkPair => F (y.1, read₂ (C.wCut p L D s false) y.2)) (y, c) ∂(p.sideKernel k s x).condKernel y = 0 := by
      intro y hy
      rw [lintegral_congr (g := fun _ => 0) fun c => indicator_of_notMem (fun hc => hy (sideTest_first hA hc)) _,
        lintegral_zero]
    have cut : ∫⁻ y, ∫⁻ c, (SideTest C p L D s).indicator
        (fun y : WalkPair => F (y.1, read₂ (C.wCut p L D s false) y.2)) (y, c) ∂(p.sideKernel k s x).condKernel y
          ∂(p.sideKernel k s x).map Prod.fst = ∫⁻ y, ∫⁻ c, (SideTest C p L D s).indicator
        (fun y : WalkPair => F (y.1, read₂ (C.wCut p L D s false) y.2)) (y, c) ∂(p.sideKernel k s x).condKernel y
          ∂firstLaw C p k L D s x := by
      unfold firstLaw
      rw [← lintegral_indicator mF]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ FirstTest C p L D s
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, out y hy]
    rw [cut]
    refine lintegral_congr_ae ?_
    filter_upwards [step x hx] with y hy
    rw [inner y, ← hy]
    rfl
  refine ⟨law, fun x hx => X.meas_T.preimage (by unfold view₂; fun_prop), fun x hx => ?_, fun x hx q r => ?_,
    fun x hx hx' => ?_⟩
  · have h1 := h.full x hx
    rw [hpre] at h1
    have mm : MeasurableSet {t : (Curve × Ends) × Curve |
        (view₂ (C.middle L D false x) (C.missing L D false x) t.1, t.2) ∈ X.T}ᶜ :=
      (X.meas_T.preimage (by unfold view₂; fun_prop)).compl
    have ms : MeasurableSet {q : Curve × Ends | ∀ᵐ r ∂X.B (C.middle L D false x, q.1),
        (view₂ (C.middle L D false x) (C.missing L D false x) q, r) ∈ X.T} :=
      (Kernel.measurable_kernel_prodMk_left (κ := X.B.comap (fun q : Curve × Ends => (C.middle L D false x, q.1))
        (by fun_prop)) mm) (measurableSet_singleton 0)
    exact (ae_map_iff m1.aemeasurable ms).2 h1
  · refine (X.mass_le _).trans ?_
    rw [h.hK]
    exact exp_le_big hM
  · have := fin x
    have h1 := h.low x hx'
    rw [hpre] at h1
    have mr : Measurable fun c => (read₁ (C.wCut p L D s true) c).1 := m1.fst
    have e : ((p.sideKernel k s x).restrict (SideTest C p L D s)).map
        (fun y => ((read₁ (C.wCut p L D s true) y.1).1, (read₂ (C.wCut p L D s false) y.2).1)) =
        (firstLaw C p k L D s x ⊗ₘ ((secondOf X).step (C.middle L D false x) (C.missing L D false x)).comap
          (read₁ (C.wCut p L D s true)) m1).map fun z => ((read₁ (C.wCut p L D s true) z.1).1, z.2.1) := by
      rw [← law x hx m1, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [e]
    have b0 : 0 < big M := by linarith [one_le_big hM]
    refine Measure.le_iff.2 fun S hS => ?_
    have mS' : MeasurableSet ((fun z : Curve × (Curve × Ends) => ((read₁ (C.wCut p L D s true) z.1).1, z.2.1)) ⁻¹' S) :=
      hS.preimage (by fun_prop)
    have mI : Measurable (S.indicator (1 : Curve × Curve → ℝ≥0∞)) := measurable_one.indicator hS
    rw [Measure.smul_apply, Measure.map_apply (by fun_prop) hS, Measure.compProd_apply hS, Measure.compProd_apply mS',
      lintegral_map (Kernel.measurable_kernel_prodMk_left hS) mr, smul_eq_mul,
      ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left mS')]
    refine lintegral_mono_ae ?_
    filter_upwards [h1] with y hy
    set v := view₂ (C.middle L D false x) (C.missing L D false x) (read₁ (C.wCut p L D s true) y) with hv
    have hy : ∀ᵐ r ∂X.B v.1, 1/M * (1/M) * Real.exp (-(3 * M)) ≤ (X.L (v, r)).real univ := hy
    show X.B v.1 {r | ((read₁ (C.wCut p L D s true) y).1, r) ∈ S} ≤ ENNReal.ofReal (big M) *
      (secondOf X).step (C.middle L D false x) (C.missing L D false x) (read₁ (C.wCut p L D s true) y)
        {z | ((read₁ (C.wCut p L D s true) y).1, z.1) ∈ S}
    have mSy : MeasurableSet {r | ((read₁ (C.wCut p L D s true) y).1, r) ∈ S} := measurable_prodMk_left hS
    have mSz : MeasurableSet {z : Curve × Ends | ((read₁ (C.wCut p L D s true) y).1, z.1) ∈ S} :=
      hS.preimage (by fun_prop)
    have e2 : (secondOf X).step (C.middle L D false x) (C.missing L D false x) (read₁ (C.wCut p L D s true) y)
        {z | ((read₁ (C.wCut p L D s true) y).1, z.1) ∈ S} =
        ∫⁻ r in {r | ((read₁ (C.wCut p L D s true) y).1, r) ∈ S}, X.L (v, r) univ ∂X.B v.1 := by
      unfold SecondData.step
      rw [Kernel.compProd_apply mSz, ← lintegral_indicator mSy]
      refine lintegral_congr fun r => ?_
      by_cases hr : ((read₁ (C.wCut p L D s true) y).1, r) ∈ S
      · rw [indicator_of_mem (show r ∈ {r | ((read₁ (C.wCut p L D s true) y).1, r) ∈ S} from hr)]
        have : Prod.mk r ⁻¹' {z : Curve × Ends | ((read₁ (C.wCut p L D s true) y).1, z.1) ∈ S} = univ :=
          eq_univ_of_forall fun _ => hr
        rw [this]; rfl
      · rw [indicator_of_notMem (show r ∉ {r | ((read₁ (C.wCut p L D s true) y).1, r) ∈ S} from hr)]
        have : Prod.mk r ⁻¹' {z : Curve × Ends | ((read₁ (C.wCut p L D s true) y).1, z.1) ∈ S} = ∅ :=
          eq_empty_of_forall_notMem fun _ => hr
        rw [this, measure_empty]
    rw [e2, ← lintegral_const_mul _ (show Measurable fun r => X.L (v, r) univ from
        (X.L.measurable_coe MeasurableSet.univ).comp measurable_prodMk_left),
      ← setLIntegral_one]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [hy] with r hr
    rw [← inv_big hM] at hr
    have h3 : ENNReal.ofReal (1 / big M) ≤ X.L (v, r) univ :=
      (ENNReal.ofReal_le_ofReal hr).trans ENNReal.ofReal_toReal_le
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (big M) * ENNReal.ofReal (1 / big M) := by
          rw [← ENNReal.ofReal_mul b0.le, mul_one_div_cancel b0.ne', ENNReal.ofReal_one]
      _ ≤ _ := by gcongr

/-- **The second walk from its parts.** -/
theorem secondSide_of_parts {Adm : Profile → ℝ → Scheme → Prop} (hAdm : ∀ {p L A}, Adm p L A → AdmUsed p L A)
    (h : Parts Adm false) : SecondSideFor Adm := by
  intro _ _ k hk p hp hone
  filter_upwards [quads hAdm false (h.dep k p hk hp hone) (h.mid k p hk hp hone) (h.arr k p hk hp hone)
    (h.join k p hk hp hone)] with L hq
  intro A hA
  obtain ⟨M, D₀, X, hM, hD₀, hX, hloc⟩ := hq A hA
  have hv : ∀ e, (A e).valid p e L := (hAdm hA).1.redraw.1
  refine ⟨big M, D₀, fun C D s => secondOf (X C D s), one_le_big hM, hD₀, fun C hC D hD hcl s => ?_, fun ε hε => ?_⟩
  · by_cases hne : (C.mTest L D false false).Nonempty
    · obtain ⟨J₀, J₁, d₀, d₁, hs⟩ := hX C hC D hD hcl hne s
      exact secondFactor_of hv hM hs
    · exact ⟨fun x hx => absurd ⟨x, hx⟩ hne, fun x hx => absurd ⟨x, hx⟩ hne, fun x hx => absurd ⟨x, hx⟩ hne,
        fun x hx => absurd ⟨x, hx⟩ hne, fun x hx => absurd ⟨x, hx⟩ hne⟩
  · filter_upwards [hloc ε hε] with R hR
    intro C hC D hD hcl x hx z t s e
    dsimp only
    intro hz ht hm
    obtain ⟨J₀, J₁, d₀, d₁, hn⟩ := hR C hC D hD hcl ⟨x, hx⟩ s
    exact hn _ hz _ ht rfl ⟨rfl, z, t, hm, rfl, rfl, rfl, rfl⟩

/-- **The walk side of 11.4 from the parts**, for any condition on the labels which contains `AdmUsed`. -/
theorem walkFor_of_parts {Adm : Profile → ℝ → Scheme → Prop} (hAdm : ∀ {p L A}, Adm p L A → AdmUsed p L A)
    (h₁ : Parts Adm true) (h₂ : Parts Adm false) : R11w.Jn.WalkFor Adm :=
  walk_for (fun h => (hAdm h).protected.1)
    (side_for (fun h => (hAdm h).protected.1) (firstSide_of_parts hAdm h₁) (secondSide_of_parts hAdm h₂))

end IGBlueprint.Lib.N11_4Sde
