import IGBlueprint.Lib.N29_7Ends
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.PlaneFieldChartCore
import LQGMetric.Papers.GM.S2.SpatialIndepZB
import LQGMetric.Field.Measurable
import SupercriticalConformalCovariance.ZBConformal.Covariance

/-!
Node 29.7, the component step: the pulled back fields of distinct lenses have the two-ray
boundary law and are independent, once the mean is identified on every lens.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open LQGMetric SupercriticalConformalCovariance QuantumZipper
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_7

open IGBlueprint

/-- A continuous function on an open set times a test function on it is integrable. -/
lemma integrable_mul_test {V : Window} {f : ℂ → ℝ} (hf : ContinuousOn f (points V))
    (φ : Test V) : Integrable (fun z => f z * φ z) := by
  have hs : tsupport (fun z => f z * φ z) ⊆ tsupport (φ : ℂ → ℝ) := tsupport_mul_subset_right
  have hc : Continuous (fun z => f z * φ z) :=
    (hf.mul φ.continuous.continuousOn).continuous_of_tsupport_subset V.isOpen
      (hs.trans φ.tsupport_subset)
  exact hc.integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_left)

/-- A component of an open set is relatively clopen. -/
lemma isOpen_diff_component {S C : Set ℂ} (hS : IsOpen S) (h : IsComp S C) :
    IsOpen C ∧ C ⊆ S ∧ IsOpen (S \ C) := by
  obtain ⟨z, _, rfl⟩ := h
  refine ⟨hS.connectedComponentIn, connectedComponentIn_subset _ _, ?_⟩
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  have hopen : IsOpen (connectedComponentIn S w) := hS.connectedComponentIn
  refine mem_of_superset (hopen.mem_nhds (mem_connectedComponentIn hw.1)) fun x hx => ?_
  refine ⟨connectedComponentIn_subset _ _ hx, fun hxz => hw.2 ?_⟩
  have e1 := connectedComponentIn_eq hx
  have e2 := connectedComponentIn_eq hxz
  rw [e2, ← e1]
  exact mem_connectedComponentIn hw.1

/-- The chart of a based lens onto its component of the slit domain. -/
structure LensChart (S : Set ℂ) (l : Lens) where
  C : Window
  eq : points C = l.physical
  subset : points C ⊆ S
  compl : IsOpen (S \ points C)
  bij : IsConformalBijection l.project (points hWin) (points C)
  arg : ContinuousOn l.argument (points hWin)
  diff : DifferentiableOn ℂ l.liftMap (points hWin)

lemma lensChart {p : Seed} {u v : ℝ} {a : Ray} (hr : RoomData p u v a) (l : Lens)
    (hl : l.based p u a) : Nonempty (LensChart (Slit p u a) l) := by
  obtain ⟨hopen, hbij, hrest⟩ := hr
  have hcompS := (hrest l hl).1
  obtain ⟨⟨hvalid, hcomp, _⟩, _⟩ := hl
  obtain ⟨huni, _, _, _, hturn⟩ := hvalid
  set L := l.liftMap with hL
  set S := Slit p u a with hS
  set G := (sheets p u a 0).gapRegion (sheets p u a 1) with hG
  have hsub : points l.dom ⊆ G := by
    obtain ⟨z, _, hz⟩ := hcomp
    rw [hz]
    exact connectedComponentIn_subset _ _
  have hdiff : DifferentiableOn ℂ L H := fun z hz =>
    (huni.2.2.2.2 z ⟨z, hz, rfl⟩ (OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hmapsP : ∀ z ∈ H, L z ∈ points l.dom := by
    intro z hz
    obtain ⟨w, hw, h⟩ := huni.2.2.1.mapsTo ⟨z, hz, rfl⟩
    have h' : w = L z := OnePoint.coe_injective h
    exact h' ▸ hw
  have hsurj : ∀ w ∈ points l.dom, ∃ z ∈ H, L z = w := by
    intro w hw
    obtain ⟨x, ⟨z, hz, rfl⟩, h⟩ := huni.2.2.1.surjOn ⟨w, hw, rfl⟩
    exact ⟨z, hz, OnePoint.coe_injective h⟩
  have hinjL : InjOn L H := by
    intro z hz w hw h
    have h' := huni.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (congrArg (fun x => pt x) h)
    exact OnePoint.coe_injective h'
  have hinj : InjOn (fun z => Complex.exp (L z)) H := fun z hz w hw h =>
    hinjL hz hw (hbij.injOn (hsub (hmapsP z hz)) (hsub (hmapsP w hw)) h)
  have h0 : ∀ z ∈ H, deriv L z ≠ 0 := fun z hz => (log_bounds hdiff hinj hz).1
  have hA : ArgLift L l.argument := lens_argLift l hturn hdiff h0
  obtain ⟨hCo, hCS, hSC⟩ := isOpen_diff_component hopen hcompS
  have himage : (fun z => Complex.exp (L z)) '' H = l.physical := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨L z, hmapsP z hz, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hsurj w hw
      exact ⟨z, hz, rfl⟩
  have hb : BijOn l.project H l.physical := by
    change BijOn (fun z => Complex.exp (L z)) H l.physical
    rw [← himage]
    exact hinj.bijOn_image
  refine ⟨⟨⟨l.physical, hCo⟩, rfl, hCS, hSC, ⟨?_, hb⟩, hA.1, hdiff⟩⟩
  change DifferentiableOn ℂ (fun z => Complex.exp (L z)) H
  exact hdiff.cexp

/-- Distinct based lenses lie in distinct components. -/
lemma physical_disjoint {p : Seed} {u v : ℝ} {a : Ray} (hr : RoomData p u v a) (l l' : Lens)
    (hl : l.based p u a) (hl' : l'.based p u a) (hne : l.dom ≠ l'.dom) :
    Disjoint l.physical l'.physical := by
  obtain ⟨_, hbij, _⟩ := hr
  obtain ⟨⟨_, ⟨z, _, hz⟩, _⟩, _⟩ := hl
  obtain ⟨⟨_, ⟨z', _, hz'⟩, _⟩, _⟩ := hl'
  set G := (sheets p u a 0).gapRegion (sheets p u a 1) with hG
  rw [disjoint_left]
  rintro x ⟨w, hw, rfl⟩ ⟨w', hw', h⟩
  have hwG : w ∈ connectedComponentIn G z := hz ▸ hw
  have hwG' : w' ∈ connectedComponentIn G z' := hz' ▸ hw'
  have e : w' = w := hbij.injOn (connectedComponentIn_subset _ _ hwG')
    (connectedComponentIn_subset _ _ hwG) h
  subst e
  apply hne
  apply SetLike.coe_injective
  change points l.dom = points l'.dom
  rw [hz, hz', connectedComponentIn_eq hwG, connectedComponentIn_eq hwG']

variable {S : Set ℂ} {l : Lens}

/-- A test function on the half plane pushed into the slit domain through the lens chart. -/
def LensChart.push (c : LensChart S l) (φ : Test hWin) : Test (win S) :=
  asTest (win S) (confPushTest (U := hWin) (V := c.C) c.bij φ)

lemma LensChart.le_win (c : LensChart S l) (hS : IsOpen S) : c.C ≤ win S := by
  intro z hz
  change z ∈ interior S
  rw [hS.interior_eq]
  exact c.subset hz

lemma LensChart.push_coe (c : LensChart S l) (hS : IsOpen S) (φ : Test hWin) :
    (c.push φ : ℂ → ℝ) = confPushTest (U := hWin) (V := c.C) c.bij φ :=
  funext fun z => N4_7.asTest_apply (c.le_win hS) _ z

lemma LensChart.push_zero (c : LensChart S l) (hS : IsOpen S) (φ : Test hWin) {z : ℂ}
    (hz : z ∉ points c.C) : c.push φ z = 0 := by
  rw [c.push_coe hS]
  exact (confPushTest (U := hWin) (V := c.C) c.bij φ).zero_on_compl hz

lemma points_win {S : Set ℂ} (hS : IsOpen S) : (win S : Set ℂ) = S := hS.interior_eq

/-- The pushed test functions have finite dual norm in the slit domain. -/
lemma LensChart.finite (c : LensChart S l) (hS : IsOpen S) (φ : Test hWin) :
    dualNormSq (win S : Set ℂ) (zeroSpace (win S : Set ℂ)) (testMeasPos (c.push φ)) < ⊤ ∧
      dualNormSq (win S : Set ℂ) (zeroSpace (win S : Set ℂ)) (testMeasNeg (c.push φ)) < ⊤ := by
  rw [points_win hS, c.push_coe hS]
  set ψ := confPushTest (U := hWin) (V := c.C) c.bij φ with hψ
  have : IsFiniteMeasure (testMeasPos φ) :=
    (K3.isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  have : IsFiniteMeasure (testMeasNeg φ) :=
    (K3.isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg).1
  have hpos := ZBConformal.dualNormSq_transport (U := hWin) (V := c.C) c.bij (μ := testMeasPos φ)
    (μ' := testMeasPos ψ)
    (fun f hf => ZBConformal.integral_pos_transport_measure (U := hWin) (V := c.C) c.bij φ f
      hf.1.continuous)
  have hneg := ZBConformal.dualNormSq_transport (U := hWin) (V := c.C) c.bij (μ := testMeasNeg φ)
    (μ' := testMeasNeg ψ)
    (fun f hf => ZBConformal.integral_neg_transport_measure (U := hWin) (V := c.C) c.bij φ f
      hf.1.continuous)
  have hz : ∀ z ∈ (points c.C)ᶜ, ψ z = 0 := fun z hz => ψ.zero_on_compl hz
  have hp0 := LQGMetric.GM.testMeasPos_eq_zero_of_eqOn c.C.isOpen.measurableSet.compl hz
  have hn0 := LQGMetric.GM.testMeasNeg_eq_zero_of_eqOn c.C.isOpen.measurableSet.compl hz
  constructor
  · rw [N21_3.dualNormSq_eq_of_isClopen (C := points c.C) c.C.isOpen c.subset c.compl hp0]
    change dualNormSq (c.C : Set ℂ) (zeroSpace (c.C : Set ℂ)) (testMeasPos ψ) < ⊤
    rw [hpos]
    exact (N4_1.hWin_adm' φ).1.2.2
  · rw [N21_3.dualNormSq_eq_of_isClopen (C := points c.C) c.C.isOpen c.subset c.compl hn0]
    change dualNormSq (c.C : Set ℂ) (zeroSpace (c.C : Set ℂ)) (testMeasNeg ψ) < ⊤
    rw [hneg]
    exact (N4_1.hWin_adm' φ).2.2.2

/-- Within one component the slit covariance is the half plane covariance. -/
lemma LensChart.cov_same (c : LensChart S l) (hS : IsOpen S) (φ ψ : Test hWin) :
    zeroGFFTestCov (win S : Set ℂ) (c.push φ) (c.push ψ) =
      zeroGFFTestCov (hWin : Set ℂ) φ ψ := by
  rw [LQGMetric.GM.zeroGFFTestCov_union_eq_left (U := (win S : Set ℂ)) (D₁ := points c.C)
    (D₂ := S \ points c.C) (by rw [points_win hS, union_sdiff_cancel c.subset]) c.C.isOpen c.compl
    disjoint_sdiff_right (fun x hx => c.push_zero hS φ hx.2) (fun x hx => c.push_zero hS ψ hx.2),
    c.push_coe hS, c.push_coe hS]
  exact ZBConformal.zeroGFFTestCov_conformal (U := hWin) (V := c.C) c.bij φ ψ

/-- Across disjoint components the slit covariance vanishes. -/
lemma cov_cross {l' : Lens} (c : LensChart S l) (c' : LensChart S l') (hS : IsOpen S)
    (hd : Disjoint (points c.C) (points c'.C)) (φ ψ : Test hWin) :
    zeroGFFTestCov (win S : Set ℂ) (c.push φ) (c'.push ψ) = 0 :=
  LQGMetric.GM.zeroGFFTestCov_eq_zero_of_split (U := (win S : Set ℂ)) (D₁ := points c.C)
    (D₂ := S \ points c.C) (by rw [points_win hS, union_sdiff_cancel c.subset]) c.C.isOpen c.compl
    disjoint_sdiff_right (fun x hx => c.push_zero hS φ hx.2)
    (fun x hx => c'.push_zero hS ψ (disjoint_left.1 hd hx))
    (c.finite hS φ).1 (c.finite hS φ).2 (c'.finite hS ψ).1 (c'.finite hS ψ).2

/-- The centred slit field read through the lens chart. -/
def LensChart.read (c : LensChart S l) (m : ℂ → ℝ) (φ : Test hWin) (h : PlaneField) : ℝ :=
  restrictField (win S) h (c.push φ) - ∫ z, m z * c.push φ z

/-- The lens field is the centred reading plus its mean. -/
lemma field_apply {p : Seed} {u v : ℝ} {a : Ray} {m : ℂ → ℝ} {l : Lens}
    (c : LensChart (Slit p u a) l) (hS : IsOpen (Slit p u a)) (hm : Harmonic (Slit p u a) m)
    (he : EqOn (Pulled p v l m) (coneHeights p ((v-u)*p.σ)).mean H) (h : PlaneField)
    (φ : Test hWin) :
    l.field p v h φ = c.read m φ h + ∫ z, (coneHeights p ((v-u)*p.σ)).mean z * φ z := by
  set g : ℂ → ℝ := fun z => v*p.σ - (p.A+p.σ)*(l.liftMap z).im -
    p.b*(l.liftMap z).re - p.σ*l.argument z with hg
  have hLc : ContinuousOn l.liftMap (points hWin) := c.diff.continuousOn
  have hgc : ContinuousOn g (points hWin) :=
    ((continuousOn_const.sub (continuousOn_const.mul
      (Complex.continuous_im.comp_continuousOn hLc))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hLc))).sub
      (continuousOn_const.mul c.arg)
  obtain ⟨P, hP, _, hform⟩ := PlaneTurn.pullAdd_formula_with_testValues (U := (⊤ : Window)) (V := hWin)
    (f := l.project) c.bij.1 c.bij.2.injOn (fun z _ => trivial)
  have e1 : l.field p v h φ = h (P φ) + ∫ z, g z * φ z := hform g hgc h φ
  have hle : win (Slit p u a) ≤ (⊤ : Window) := le_top
  have e2 : asTest ⊤ (c.push φ) = P φ := by
    refine DFunLike.ext _ _ fun y => ?_
    rw [N4_7.asTest_apply hle, hP φ y, c.push_coe hS, c.bij.2.image_eq]
    rfl
  have e3 : restrictField (win (Slit p u a)) h (c.push φ) = h (P φ) := by
    rw [N4_7.restrictField_apply hle, e2]
  have e4 : ∫ z, m z * c.push φ z = ∫ x, m (l.project x) * φ x := by
    rw [c.push_coe hS]
    exact ZBConformal.integral_mul_confPushTest (U := hWin) (V := c.C) c.bij φ m
  have hmc : ContinuousOn m (Slit p u a) := fun z hz => (hm z hz).1.continuousAt.continuousWithinAt
  have hmpc : ContinuousOn (fun x => m (l.project x)) (points hWin) :=
    hmc.comp c.bij.1.continuousOn (fun x hx => c.subset (c.bij.2.mapsTo hx))
  have e5 : (∫ x, m (l.project x) * φ x) + ∫ z, g z * φ z =
      ∫ z, (coneHeights p ((v-u)*p.σ)).mean z * φ z := by
    rw [← integral_add (integrable_mul_test hmpc φ) (integrable_mul_test hgc φ)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ H
    · have h' := he hz
      simp only [Pulled] at h'
      simp only [hg, ← h']
      ring
    · have h0 : φ z = 0 := φ.zero_on_compl hz
      simp [h0]
  rw [e1, LensChart.read, e3, e4, ← e5]
  ring

theorem components {p : Seed} {u v : ℝ} {a : Ray} {m : ℂ → ℝ} {J : Measure PlaneField}
    (hp : p.good) (hk : p.q < 4) (hr : RoomData p u v a)
    (hm : Harmonic (Slit p u a) m) (hJ : GFF J (restrictField (win (Slit p u a))) m)
    (he : ∀ l : Lens, l.based p u a → EqOn (Pulled p v l m) (coneHeights p ((v-u)*p.σ)).mean H) :
    LensFields p u v a J := by
  obtain ⟨hprob, _, hZ⟩ := hJ
  have hS : IsOpen (Slit p u a) := hr.1
  set d := (v-u)*p.σ with hdd
  set b := coneHeights p d with hbdef
  have hbv : b.valid := by
    intro y hy
    have hy0 : y ≠ 0 := by simpa [hbdef, coneHeights] using hy
    rcases lt_or_gt_of_ne hy0 with h | h
    · filter_upwards [eventually_lt_nhds h] with x hx
      simp [hbdef, coneHeights, hx, h]
    · filter_upwards [eventually_gt_nhds h] with x hx
      simp [hbdef, coneHeights, not_lt.2 hx.le, not_lt.2 h.le]
  have hmean := IGBlueprint.Lib.N42_1WordField.steps_mean_spec hbv
  have hbc : ContinuousOn b.mean H := fun z hz =>
    (hmean.1 z hz).1.continuousAt.continuousWithinAt
  have hbl : LocallyIntegrableOn b.mean (points hWin) :=
    hbc.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hmf : ∀ (l : Lens) (c : LensChart (Slit p u a) l), Measurable (l.field (U := ⊤) p v) := by
    intro l c
    set g : ℂ → ℝ := fun z => v*p.σ - (p.A+p.σ)*(l.liftMap z).im -
      p.b*(l.liftMap z).re - p.σ*l.argument z with hg
    have hLc : ContinuousOn l.liftMap (points hWin) := c.diff.continuousOn
    have hgc : ContinuousOn g (points hWin) :=
      ((continuousOn_const.sub (continuousOn_const.mul
        (Complex.continuous_im.comp_continuousOn hLc))).sub
        (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hLc))).sub
        (continuousOn_const.mul c.arg)
    obtain ⟨P, _, _, hform⟩ := PlaneTurn.pullAdd_formula_with_testValues (U := (⊤ : Window)) (V := hWin)
      (f := l.project) c.bij.1 c.bij.2.injOn (fun z _ => trivial)
    refine measurable_distOn_iff.2 fun φ => ?_
    have e : (fun h : PlaneField => l.field (U := ⊤) p v h φ) =
        fun h => h (P φ) + ∫ z, g z * φ z := funext fun h => hform g hgc h φ
    rw [e]
    exact (measurable_distOn_apply (P φ)).add_const _
  constructor
  · intro l hl
    obtain ⟨c⟩ := lensChart hr l hl
    refine ⟨(hmf l c).aemeasurable, ?_⟩
    change J.map (l.field p v) = gffLaw hWin b.mean
    refine N4_1.map_eq_gffLaw' hbl ⟨hprob, hmf l c, ?_⟩
    have e : (fun (φ : Test hWin) (h : PlaneField) => l.field p v h φ - ∫ z, b.mean z * φ z) =
        c.read m := by
      funext φ h
      rw [field_apply c hS hm (he l hl) h φ]
      ring
    rw [e]
    exact
      { measurable := fun φ => hZ.measurable (c.push φ)
        gaussian := hZ.gaussian.comp_right c.push
        centered := fun φ => hZ.centered (c.push φ)
        covariance_eq := fun φ ψ => (hZ.covariance_eq (c.push φ) (c.push ψ)).trans
          (c.cov_same hS φ ψ) }
  · intro n l hl hinj
    have hc : ∀ i, Nonempty (LensChart (Slit p u a) (l i)) := fun i => lensChart hr (l i) (hl i)
    let c : ∀ i, LensChart (Slit p u a) (l i) := fun i => Classical.choice (hc i)
    have hdisj : ∀ i j, i ≠ j → Disjoint (points (c i).C) (points (c j).C) := by
      intro i j hij
      rw [(c i).eq, (c j).eq]
      exact physical_disjoint hr (l i) (l j) (hl i) (hl j) (fun h => hij (hinj h))
    have hgauss : IsGaussianProcess (fun (q : (_ : Fin n) × Test hWin) h =>
        (c q.1).read m q.2 h) J :=
      hZ.gaussian.comp_right (fun q : (_ : Fin n) × Test hWin => (c q.1).push q.2)
    have hind : iIndepFun (fun i h (φ : Test hWin) => (c i).read m φ h) J := by
      refine hgauss.iIndepFun_of_covariance_eq_zero
        (fun i φ => (hZ.measurable ((c i).push φ)).aemeasurable) fun i j hij φ ψ => ?_
      exact (hZ.covariance_eq ((c i).push φ) ((c j).push ψ)).trans
        (cov_cross (c i) (c j) hS (hdisj i j hij) φ ψ)
    rw [iIndepFun_iff_iIndep] at hind ⊢
    refine iIndep_of_iIndep_of_le hind fun i => ?_
    let mi : MeasurableSpace PlaneField :=
      MeasurableSpace.comap (fun h (φ : Test hWin) => (c i).read m φ h) MeasurableSpace.pi
    have hmi : Measurable[mi] ((l i).field (U := ⊤) p v) := by
      refine (@measurable_distOn_iff _ _ mi _).2 fun φ => ?_
      have e : (fun h : PlaneField => (l i).field p v h φ) =
          fun h => (c i).read m φ h + ∫ z, b.mean z * φ z :=
        funext fun h => field_apply (c i) hS hm (he (l i) (hl i)) h φ
      rw [e]
      have h1 : Measurable[mi] (fun h : PlaneField => (c i).read m φ h) :=
        (measurable_pi_apply φ).comp (comap_measurable
          (fun h (φ : Test hWin) => (c i).read m φ h))
      exact h1.add_const _
    exact hmi.comap_le

end IGBlueprint.Lib.N29_7
