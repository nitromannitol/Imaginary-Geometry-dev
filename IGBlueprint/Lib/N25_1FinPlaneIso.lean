import IGBlueprint.Lib.N25_1FinPlane

/-!
# Node 25.1: the isometry of the plane field

For the whole-plane field with period `r`, `Iso (Background.plane r) P h r` is built from the
mean-zero pairings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  LQGMetric.MarkovGauss N21_2Fin QuantumZipper QuantumZipper.K3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ}
  {h : Ω → PlaneField}

theorem extC_top (φ : TestC) : extC ⊤ φ = φ := by ext z; rw [coe_extC]

def mk0 (φ : TestC) (h : mass φ = 0) : TestC0 := ⟨φ, h⟩

theorem mk0_val (φ : TestC) (h : mass φ = 0) : (mk0 φ h).1 = φ := rfl

def lap0 (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : TestC0 := cmTest0 (zsTest f.2)

theorem lap0_val (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : (lap0 f).1 = cmTest (zsTest f.2) := rfl

theorem lap0_eq (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : (cmTestOn f : TestC) = (lap0 f).1 := by
  ext z; rfl

def plLin (hh : Measurable h) (hl : PlaneChar r P h) :
    zsSub ((⊤ : Opens ℂ) : Set ℂ) →ₗ[ℝ] Lp ℝ 2 P where
  toFun f := (plane_memLp hh hl (lap0 f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
    show h ω (lap0 (f + g)).1 = h ω (lap0 f).1 + h ω (lap0 g).1
    rw [← map_add, lap0_val, lap0_val, lap0_val]
    congr 1
    exact cmTest_add f.2 g.2 (f + g).2
  map_smul' a f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
    show h ω (lap0 (a • f)).1 = a • h ω (lap0 f).1
    rw [← map_smul, lap0_val, lap0_val]
    congr 1
    exact cmTest_smul a f.2 (a • f).2

theorem norm_plLin (hh : Measurable h) (hl : PlaneChar r P h)
    (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : ‖plLin hh hl f‖ = ‖gradLin ⊤ f‖ := by
  show ‖(plane_memLp hh hl (lap0 f)).toLp _‖ = _
  rw [plane_norm hh hl]
  exact norm_cmLin hgm.1 ⊤ f

def plIso (hh : Measurable h) (hl : PlaneChar r P h) :
    gradClosure ((⊤ : Opens ℂ) : Set ℂ) (zeroSpace ((⊤ : Opens ℂ) : Set ℂ)) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (plLin hh hl).extendOfIsometry (denseRange_gradLin ⊤) (norm_plLin hh hl)

def plL (hh : Measurable h) (hl : PlaneChar r P h) :
    HH →L[ℝ] Lp ℝ 2 P := (plIso hh hl).toContinuousLinearMap.comp (back ⊤)

theorem plL_gd (hh : Measurable h) (hl : PlaneChar r P h)
    (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    plL hh hl (gd f) = (plane_memLp hh hl (lap0 f)).toLp _ := by
  have e : gd f = cmIso hgm.1 ⊤ (gradLin ⊤ f) := (cmIso_gradLin hgm.1 ⊤ f).symm
  rw [e]
  show plIso hh hl (back ⊤ (cmIso hgm.1 ⊤ (gradLin ⊤ f))) = _
  rw [back_cmIso]
  exact LinearMap.extendOfIsometry_eq _ _ _ f

/-- The isometry reads every mean-zero pairing. -/
theorem plL_pr (hh : Measurable h) (hl : PlaneChar r P h)
    (χ : TestC0) : plL hh hl (pr χ) = (plane_memLp hh hl χ).toLp _ := by
  obtain ⟨f, hf⟩ := exists_seq_rg (pr_mem χ)
  have h1 := ((plL hh hl).continuous.tendsto _).comp hf
  refine tendsto_nhds_unique h1 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  refine (tendsto_iff_norm_sub_tendsto_zero.1 hf).congr fun n => ?_
  have e1 : gd (up (f n)) = pr (lap0 (f n)) := rfl
  rw [Function.comp_apply, plL_gd, ← MemLp.toLp_sub, e1, ← pr_sub, ← plane_norm hh hl]
  congr 1
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => map_sub (h x) _ _)

theorem sees_le_plane (hr : 0 < r) (hh : Measurable h) {O : Window} (hne : (points O).Nonempty) :
    sees (Background.plane r) h O ≤ mΩ :=
  ((N25_2Pin.measurable_pin_turns hne hr).comp
    ((N2_3R.measurable_restrictField le_top).comp hh)).comap_le

omit mΩ in
/-- Characters of allowed tests supported in `O` are read from the field on `O`. -/
theorem plane_read (hr : 0 < r) {O : Window} (hne : (points O).Nonempty) {φ : TestC}
    (hφ : resonant r φ) (hs : tsupport (φ : ℂ → ℝ) ⊆ points O) :
    Measurable[sees (Background.plane r) h O] fun x => cis (h x φ) := by
  let φ' : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have hφ' : resonant r φ' := hφ
  have e : (fun x => cis (h x φ)) = fun x =>
      cis ((Background.plane r).gauge.localize O (h x) φ') := funext fun x => by
    have h1 := fld_apply_cut (le_top : O ≤ ⊤) (h x) φ hs
    rw [← h1]
    exact cis_respects hφ' _ _ (pin_congr hne hr _)
  rw [e]
  exact (measurable_cis_pair φ').comp (comap_measurable _)

omit mΩ in
theorem plane_read0 (hr : 0 < r) {O : Window} (hne : (points O).Nonempty) {φ : TestC}
    (hφ : mass φ = 0) (hs : tsupport (φ : ℂ → ℝ) ⊆ points O) :
    Measurable[sees (Background.plane r) h O] fun x => h x φ := by
  let φ' : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have hφ' : mass φ' = 0 := hφ
  have e : (fun x => h x φ) = fun x =>
      (Background.plane r).gauge.localize O (h x) φ' := funext fun x => by
    have h1 := fld_apply_cut (le_top : O ≤ ⊤) (h x) φ hs
    rw [← h1]
    obtain ⟨j, hj⟩ := pin_congr hne hr (restrictField O (h x))
    show _ = (Gauge.turns r).pin (restrictField O (h x)) φ'
    rw [hj, shift_apply, hφ', mul_zero, add_zero]
  rw [e]
  exact (measurable_distOn_apply φ').comp (comap_measurable _)

theorem integral_mul_zero_of_disjoint {φ : TestC} {f : ℂ → ℝ} {A : Set ℂ}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ A) (hf : Disjoint (tsupport f) A) : ∫ x, φ x * f x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  show φ x * f x = 0
  by_cases hx : x ∈ tsupport (φ : ℂ → ℝ)
  · rw [image_eq_zero_of_notMem_tsupport fun h' => disjoint_left.1 hf h' (hφ hx), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

theorem egau_add (s t : ℝ) : egau (s + t) = egau t * egau s := by
  unfold egau
  rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring

/-- Decorrelation for smooth directions. -/
theorem plane_decor (hr : 0 < r) (hh : Measurable h) (hl : PlaneChar r P h)
    {O : Window} (hne : (points O).Nonempty) (f : zsSub ((⊤ : Opens ℂ) : Set ℂ))
    (hf : Disjoint (tsupport f.1) (points O)) {B : Set Ω}
    (hB : MeasurableSet[sees (Background.plane r) h O] B) :
    ∫ x in B, cis (h x (lap0 f).1) ∂P = P.real B • egau (‖gd f‖ ^ 2) := by
  have : Fact (points O).Nonempty := ⟨hne⟩
  let X : Ω → ModField O r := fun x => reduceField r (restrictField O (h x))
  have hX : Measurable X :=
    (measurable_reduce r).comp ((N2_3R.measurable_restrictField le_top).comp hh)
  obtain ⟨A₀, hA₀, rfl⟩ := hB
  have hA : MeasurableSet ((fun y : ModField O r => y.rep) ⁻¹' A₀) := measurable_rep hr hA₀
  have hY : Measurable fun x => h x (lap0 f).1 := (measurable_distOn_apply _).comp hh
  have hchar : ∀ (g : zsSub ((⊤ : Opens ℂ) : Set ℂ)), Disjoint (tsupport g.1) (points O) →
      ∀ φ : Test O, resonant r φ → ∫ x, (X x).character φ * cis (h x (lap0 g).1) ∂P =
        (Real.exp (-(‖gd g‖ ^ 2 / 2)) : ℝ) * ∫ x, (X x).character φ ∂P := by
    intro g hg φ hφ
    let φ₁ : TestC := asTest ⊤ φ
    have hval : ∀ z, φ₁ z = φ z := fun z => by
      show asTest ⊤ φ z = φ z
      rw [N2_3R.asTest_eq (le_top : O ≤ ⊤)]
      exact congrFun (InteractingSLE.GFF.coe_testIncl le_top φ) z
    have hmass : mass φ₁ = mass φ := integral_congr_ae (ae_of_all _ hval)
    have hφ₁ : resonant r φ₁ := by obtain ⟨n, hn⟩ := hφ; exact ⟨n, by rw [hmass, hn]⟩
    have hs : tsupport (φ₁ : ℂ → ℝ) ⊆ points O := by
      rw [show (φ₁ : ℂ → ℝ) = φ from funext hval]; exact φ.tsupport_subset
    have e1 : ∀ x, (X x).character φ = cis (h x φ₁) := fun x => by
      show (reduceField r (restrictField O (h x))).character φ = _
      rw [character_reduce hr hφ, N2_3R.restrictField_apply le_top]
    have e2 : ∀ x, (X x).character φ * cis (h x (lap0 g).1) = cis (h x (φ₁ + (lap0 g).1)) :=
      fun x => by rw [e1, map_add, cis_add]
    have hmass2 : mass (φ₁ + (lap0 g).1) = mass φ₁ := by
      show ∫ z, (φ₁ z + (lap0 g).1 z) = _
      rw [integral_add (integrable_testC _) (integrable_testC _), (lap0 g).2, add_zero]
      rfl
    have hres2 : resonant r (φ₁ + (lap0 g).1) := by
      obtain ⟨n, hn⟩ := hφ₁; exact ⟨n, by rw [hmass2, hn]⟩
    simp only [e2]
    simp only [e1]
    by_cases h0 : mass φ₁ = 0
    · have h3 := plane_char_zero hl (mk0 (φ₁ + (lap0 g).1) (hmass2.trans h0))
      have h4 := plane_char_zero hl (mk0 φ₁ h0)
      rw [mk0_val] at h3 h4
      rw [h3, h4]
      have e3 : pr (mk0 (φ₁ + (lap0 g).1) (hmass2.trans h0)) = pr (mk0 φ₁ h0) + gd g := by
        show pr _ = pr _ + pr (lap0 g)
        unfold pr
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => map_add (gm ω) _ _)
      have e4 : ⟪pr (mk0 φ₁ h0), gd g⟫ = 0 := by
        rw [inner_pr_gd]; exact integral_mul_zero_of_disjoint hs hg
      rw [e3, norm_add_sq_real, e4, mul_zero, add_zero, egau_add]
      rfl
    · rw [hl _ hres2, hl _ hφ₁, ite_eq_right h0,
        ite_eq_right (by rw [hmass2]; exact h0), mul_zero]
  have hneg : ∀ x, cis (-(h x (lap0 f).1)) = cis (h x (lap0 (-f)).1) := fun x => by
    rw [← map_neg]
    congr 2
    rw [lap0_val, lap0_val]
    have := cmTest_smul (-1) f.2 ((-1 : ℝ) • f).2
    simp only [neg_smul, one_smul] at this
    exact this.symm
  have hgneg : gd (-f) = -gd f := map_neg _ _
  have htneg : tsupport (-f).1 = tsupport f.1 := by
    show tsupport (-f.1) = _
    unfold tsupport; rw [Function.support_neg]
  have h1 := setIntegral_cis_of_char hr hX hY (Real.exp_pos (-(‖gd f‖ ^ 2 / 2))).le
    (hchar f hf) (fun φ hφ => by
      simp only [hneg]
      rw [hchar (-f) (by rw [htneg]; exact hf) φ hφ, hgneg, norm_neg]) hA
  exact h1

/-- **The isometry of the plane.** -/
def isoPlane (hr : 0 < r) (hh : Measurable h) (hl : PlaneChar r P h) :
    Iso (Background.plane r) P h r := by
  have hS0 : ∀ (T : Set ℂ) (hT : IsClosed T) (ε : ℝ) (S : Set ℂ) (O : Window), 0 < ε →
      thickening ε T ⊆ S → ZBAdmissible (off ⊤ T hT) → (interior T).Nonempty →
      (points O).Nonempty → S ⊆ points O → ∀ φ : TestC, mass φ = 0 →
        AEStronglyMeasurable[sees (Background.plane r) h O]
          (fun x => h x φ - plL hh hl (rv (off ⊤ T hT) φ) x) P := by
    intro T hT ε S O hε hTS hW hTi hne hSO φ hφ
    have h1 := meas_of_closure (P := P) (sees_le_plane hr hh hne) (plL hh hl) (A := pr ''
      {χ : TestC0 | tsupport (χ.1 : ℂ → ℝ) ⊆ S}) (fun v hv => by
        obtain ⟨χ, hχ, rfl⟩ := hv
        rw [plL_pr]
        exact ⟨_, (plane_read0 hr hne χ.2 (hχ.trans hSO)).stronglyMeasurable,
          (plane_memLp hh hl χ).coeFn_toLp⟩)
      (split_plane hT hε hTS hTi hW (mk0 φ hφ))
    refine h1.congr ?_
    have e : plL hh hl (pr (mk0 φ hφ) - rv (off ⊤ T hT) φ) =
        (plane_memLp hh hl (mk0 φ hφ)).toLp _ - plL hh hl (rv (off ⊤ T hT) φ) := by
      rw [map_sub, plL_pr]
    have h5 : (plL hh hl (pr (mk0 φ hφ) - rv (off ⊤ T hT) φ) : Ω → ℝ) =ᵐ[P]
        fun x => h x φ - plL hh hl (rv (off ⊤ T hT) φ) x := by
      rw [e]
      filter_upwards [(plane_memLp hh hl (mk0 φ hφ)).coeFn_toLp,
        Lp.coeFn_sub ((plane_memLp hh hl (mk0 φ hφ)).toLp _) (plL hh hl (rv (off ⊤ T hT) φ))]
        with x h3 h4
      rw [h4, Pi.sub_apply, h3]; rfl
    exact h5
  refine ⟨plL hh hl, fun f => ?_, fun T hT v hv B hB => ?_, ?_, ?_⟩
  · have e := plL_gd hh hl f
    exact (show (plL hh hl (gd f) : Ω → ℝ) =ᵐ[P] _ by
      rw [e]; exact (plane_memLp hh hl (lap0 f)).coeFn_toLp)
  · refine decor_of_dense _ (fun f => ?_) hv
    set O := win (points (⊤ : Window) ∩ T) with hO
    have hlf : ∫ x in B, cis (plL hh hl (gd (up f)) x) ∂P =
        ∫ x in B, cis (h x (lap0 (up f)).1) ∂P := by
      rw [plL_gd]
      exact integral_congr_ae (ae_restrict_of_ae
        ((plane_memLp hh hl (lap0 (up f))).coeFn_toLp.mono fun x hx => by
          show cis _ = cis _
          rw [hx]))
    rw [hlf]
    have hdis : ∀ O' : Window, points O' ⊆ T → Disjoint (tsupport (up f).1) (points O') :=
      fun O' hO' => disjoint_left.2 fun x hx hx' => by
        have h1 : x ∈ ((⊤ : Opens ℂ) : Set ℂ) \ T := f.2.2.2 hx
        exact h1.2 (hO' hx')
    by_cases hne : (points O).Nonempty
    · exact plane_decor hr hh hl hne (up f)
        (hdis O (interior_subset.trans inter_subset_right)) hB
    · -- the window is empty, hence the event is trivial
      have hsub : ∀ g k : Fld O, g = k := fun g k => N25_2.fld_ext fun φ => by
        have h0 : φ = 0 := by
          ext z
          exact image_eq_zero_of_notMem_tsupport fun hz => hne ⟨z, φ.tsupport_subset hz⟩
        rw [h0, map_zero, map_zero]
      have hBt : B = univ ∨ B = ∅ := by
        obtain ⟨A, -, rfl⟩ := hB
        by_cases hA : (0 : Fld O) ∈ A
        · refine Or.inl (eq_univ_of_forall fun x => ?_)
          show (Gauge.turns r).localize O (h x) ∈ A
          rw [hsub ((Gauge.turns r).localize O (h x)) 0]; exact hA
        · refine Or.inr (eq_empty_of_forall_notMem fun x hx => hA ?_)
          rw [← hsub ((Gauge.turns r).localize O (h x)) 0]; exact hx
      have h1 := plane_char_zero hl (lap0 (up f))
      rcases hBt with e | e
      · rw [e, setIntegral_univ, h1, probReal_univ, one_smul]; rfl
      · rw [e]; simp
  · intro T hT ε S O hε hTS _ hW hTi _ hSO φ hφ
    have hTi' := hTi rfl
    have hSO' : S ⊆ points O := fun x hx => hSO ⟨trivial, hx⟩
    have hne : (points O).Nonempty := (hTi'.mono interior_subset).mono
      ((self_subset_thickening hε T).trans (hTS.trans hSO'))
    have h1 := hS0 T hT ε S O hε hTS hW hTi' hne hSO' φ ((mul_eq_zero.1 hφ).resolve_left hr.ne')
    exact h1.congr (ae_of_all _ fun x => congrArg (fun ψ : TestC =>
      h x φ - plL hh hl (rv (off ⊤ T hT) ψ) x) (extC_top φ).symm)
  · intro T hT ε S O hε hTS _ hW hTi _ hSO (φ : TestC) hφ
    have hTi' := hTi rfl
    have hSO' : S ⊆ points O := fun x hx => hSO ⟨trivial, hx⟩
    have hTO : T ⊆ points O := (self_subset_thickening hε T).trans (hTS.trans hSO')
    have hne : (points O).Nonempty := (hTi'.mono interior_subset).mono hTO
    obtain ⟨ρ, hρ, hρ1⟩ := LQGMetric.HarmLoc.exists_unit_test isOpen_interior hTi'
    let ψ : TestC := mass φ • ρ
    have hψm : mass ψ = mass φ := by
      show ∫ z, mass φ * ρ z = _
      rw [integral_const_mul, hρ1, mul_one]
    have hψr : resonant r ψ := by obtain ⟨n, hn⟩ := hφ; exact ⟨n, by rw [hψm]; exact hn⟩
    have hψT : tsupport (ψ : ℂ → ℝ) ⊆ interior T :=
      (closure_mono (Function.support_const_smul_subset (mass φ) (ρ : ℂ → ℝ))).trans hρ
    have hdm : mass (φ - ψ : TestC) = 0 := by
      show ∫ z, ((φ : TestC) z - ψ z) = 0
      rw [integral_sub (integrable_testC _) (integrable_testC _)]
      exact sub_eq_zero.2 hψm.symm
    have h1 := hS0 T hT ε S O hε hTS hW hTi' hne hSO' (φ - ψ) hdm
    have h2 := (plane_read (h := h) hr hne hψr
      (hψT.trans (interior_subset.trans hTO))).stronglyMeasurable
    have e : rv (off ⊤ T hT) (φ - ψ) = rv (off ⊤ T hT) φ := rv_congr hW fun x hx => by
      have hx' : x ∉ T := hx.2
      show (φ : TestC) x - ψ x = φ x
      rw [image_eq_zero_of_notMem_tsupport fun h' => hx' (interior_subset (hψT h')), sub_zero]
    rw [e] at h1
    have h3 := (continuous_cis.comp_aestronglyMeasurable h1).mul h2.aestronglyMeasurable
    refine h3.congr (ae_of_all _ fun x => Eq.trans ?_ (congrArg (fun χ : TestC =>
      cis (h x φ - plL hh hl (rv (off ⊤ T hT) χ) x)) (extC_top φ).symm))
    show cis (h x (φ - ψ) - _) * cis (h x ψ) = cis (h x φ - _)
    rw [← cis_add, map_sub]; congr 1; ring

end IGBlueprint.Lib.N25_1Fin
