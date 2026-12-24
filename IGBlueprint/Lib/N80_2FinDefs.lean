import IGBlueprint.S80ClockData
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N76_1FinRead
import IGBlueprint.Lib.N36_3Order

/-!
# Node 80.2: the texts and the common lemmas

`T79_1`, `T80_1`, `T80_2`: the texts of the nodes, word for word. `PieceMean`, `PieceVar`, `PieceConv`: the three pieces of the proof.
Then the geometry of a marked cut, and the circle tests around a hole.
The proofs are those of the other group (`80.2/Root80_2.lean`), with their names; what the four files repeat stands once, in `N80_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

/-! ### Node texts, word for word -/

def T79_1 : Prop := ∀ (p : PairParameters) (I : AnnularCut) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p),
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s

def T80_1 : Prop := ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p),
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1

def T80_2 : Prop := ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (a : ℝ) (ha : a ∈ Ioo 0 1),
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.grownIn p h (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹

/-! ### Pieces -/

/-- The window of `diskField`: the part of the unit disk that the chart sends into the region of the cut. -/
def diskWin (J : AnnularCut) : Window :=
  win (D ∩ (pt ∘ localCoord J.outer.diskChart) ⁻¹' J.region)

/-- Piece: the mean of the field in disk coordinates is continuous, and its average on the circle of radius
`a` is the outer value plus `log (1/a)` times the slope. -/
def PieceMean : Prop :=
  ∀ p : PairParameters, p.good → ∀ J : AnnularCut, J.marked → J.outer.matched p →
    ∀ a ∈ Ioo (0:ℝ) 1, testCircle J a →
      ContinuousOn (fun z => J.physicalMean p (localCoord J.outer.diskChart z)) (points (diskWin J)) ∧
      Real.circleAverage (fun z => J.physicalMean p (localCoord J.outer.diskChart z)) 0 a =
        J.outer.diskMean p 0 + Real.log a⁻¹ * J.slope p

/-- Piece: the variance of the mollified circle pairings tends to `L - L^2/s`. -/
def PieceVar : Prop :=
  ∀ J : AnnularCut, J.marked → ∀ a ∈ Ioo (0:ℝ) 1, testCircle J a →
    Tendsto (fun n => zeroGFFTestCov (diskWin J) (circleTest (U := diskWin J) 0 a n)
        (circleTest (U := diskWin J) 0 a n)) atTop
      (𝓝 (Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus))

/-- Piece: on a circle inside a bounded window (its disk need not be inside) the mollified pairings of
the zero boundary field converge. -/
def PieceConv : Prop :=
  ∀ U : Window, Bornology.IsBounded (points U) → ∀ r : ℝ, 0 < r → sphere (0:ℂ) r ⊆ points U →
    ∀ᵐ h ∂gffLaw U 0, ∃ v, Tendsto (fun n => h (circleTest (U := U) 0 r n)) atTop (𝓝 v)

/-! ### Geometry of a marked cut -/

theorem chart (J : AnnularCut) (hJ : J.marked) :
    (∀ z, z ∈ points (diskWin J) ↔ z ∈ D ∧ J.outer.diskChart (pt z) ∈ J.region) ∧
    InjOn J.outer.diskChart disc ∧
    IsConformalBijection (localCoord J.outer.diskChart) (diskWin J) J.window ∧
    points J.window = pt ⁻¹' J.region := by
  obtain ⟨⟨hp1, -, -, hext, -⟩, -, -, -, hmap, -⟩ := hJ
  obtain ⟨-, -, hbij, hcont, hdiff⟩ := hext.1
  have hpole : pole ∉ J.outer.region := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl ⟨1, unitInterval.one_mem, hp1⟩)
  have hopen : IsOpen J.region := hmap.1.2.1.1
  have hsub : J.region ⊆ J.outer.region := sdiff_subset
  have hD : ∀ z ∈ D, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hval : ∀ z ∈ D, pt (localCoord J.outer.diskChart z) = J.outer.diskChart (pt z) := by
    intro z hz
    have h1 : J.outer.diskChart (pt z) ∈ J.outer.region := hbij.mapsTo (hD z hz)
    have h2 : J.outer.diskChart (pt z) ≠ pole := fun h => hpole (h ▸ h1)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h2
    show pt (value (J.outer.diskChart (pt z))) = _
    rw [← hw]; rfl
  have hDo : IsOpen D := Metric.isOpen_ball
  have hcontpt : ContinuousOn (fun z => J.outer.diskChart (pt z)) D :=
    hcont.comp OnePoint.continuous_coe.continuousOn hD
  have hV : IsOpen (D ∩ (pt ∘ localCoord J.outer.diskChart) ⁻¹' J.region) := by
    have : D ∩ (pt ∘ localCoord J.outer.diskChart) ⁻¹' J.region =
        D ∩ (fun z => J.outer.diskChart (pt z)) ⁻¹' J.region := by
      ext z
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
      · rw [mem_preimage, ← hval z h1]; exact h2
      · rw [mem_preimage, Function.comp_apply, hval z h1]; exact h2
    rw [this]; exact hcontpt.isOpen_inter_preimage hDo hopen
  have hmem : ∀ z, z ∈ points (diskWin J) ↔ z ∈ D ∧ J.outer.diskChart (pt z) ∈ J.region := by
    intro z
    show z ∈ interior (D ∩ (pt ∘ localCoord J.outer.diskChart) ⁻¹' J.region) ↔ _
    rw [hV.interior_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hval z h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, show pt (localCoord J.outer.diskChart z) ∈ J.region by rw [hval z h1]; exact h2⟩
  have hwin : points J.window = pt ⁻¹' J.region :=
    (hopen.preimage OnePoint.continuous_coe).interior_eq
  refine ⟨hmem, hbij.injOn, ⟨?_, ?_, ?_, ?_⟩, hwin⟩
  · intro z hz
    have h := (hmem z).1 hz
    have h2 : J.outer.diskChart (pt z) ≠ pole := fun e => hpole (e ▸ hsub h.2)
    exact (hdiff z (hD z h.1) h2).differentiableWithinAt
  · intro z hz
    have h := (hmem z).1 hz
    change localCoord J.outer.diskChart z ∈ points J.window
    rw [hwin, mem_preimage, hval z h.1]; exact h.2
  · intro x hx y hy e
    have h1 := (hmem x).1 hx
    have h2 := (hmem y).1 hy
    have e' : J.outer.diskChart (pt x) = J.outer.diskChart (pt y) := by
      rw [← hval x h1.1, ← hval y h2.1, e]
    exact OnePoint.coe_injective (hbij.injOn (hD x h1.1) (hD y h2.1) e')
  · intro w hw
    change w ∈ points J.window at hw
    rw [hwin, mem_preimage] at hw
    obtain ⟨x, ⟨z, hz, rfl⟩, hx⟩ := hbij.surjOn (hsub hw)
    refine ⟨z, (hmem z).2 ⟨hz, hx ▸ hw⟩, ?_⟩
    show value (J.outer.diskChart (pt z)) = w
    rw [hx]; rfl

theorem bounded_diskWin (J : AnnularCut) (hJ : J.marked) : Bornology.IsBounded (points (diskWin J)) :=
  (Metric.isBounded_ball (x := (0:ℂ)) (r := 1)).subset fun z hz => ((chart J hJ).1 z |>.1 hz).1

theorem sphere_sub (J : AnnularCut) (hJ : J.marked) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (ht : testCircle J a) : sphere (0:ℂ) a ⊆ points (diskWin J) := by
  intro z hz
  have hn : ‖z‖ = a := by simpa using hz
  have hzD : z ∈ D := by
    show z ∈ Metric.ball (0:ℂ) 1
    simpa [hn] using ha.2
  obtain ⟨hmem, hinj, -, -⟩ := chart J hJ
  have hbij : J.outer.diskChart (pt z) ∈ J.outer.region :=
    hJ.1.2.2.2.1.1.2.2.1.mapsTo ⟨z, hzD, rfl⟩
  refine (hmem z).2 ⟨hzD, hbij, fun h => ?_⟩
  obtain ⟨x, ⟨w, hw, rfl⟩, hx⟩ := ht h
  have hwa : ‖w‖ < a := by simpa using hw
  have hwD : w ∈ D := by
    show w ∈ Metric.ball (0:ℂ) 1
    simpa using hwa.trans ha.2
  have := OnePoint.coe_injective (hinj ⟨w, hwD, rfl⟩ ⟨z, hzD, rfl⟩ hx)
  rw [this, hn] at hwa
  exact lt_irrefl _ hwa

theorem adm_diskWin (J : AnnularCut) (hJ : J.marked) : ZBAdmissible (diskWin J) :=
  zbAdmissible_of_isBounded (bounded_diskWin J hJ)

theorem adm_window (J : AnnularCut) (hJ : J.marked) : ZBAdmissible J.window :=
  zbAdmissible_of_conf (GM24.isConformalBijection_invFunOn (chart J hJ).2.2.1) (adm_diskWin J hJ)

theorem region_sub {I J : AnnularCut} (ho : J.outer = I.outer) (hpre : I.stub.StrictPrefix J.stub) :
    J.region ⊆ I.region := by
  have htr : I.stub.trace ⊆ J.stub.trace := IGBlueprint.Lib.N36_3.trace_prefix_subset hpre.1
  have : I.fill ⊆ J.fill :=
    compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 htr))
  show J.outer.region \ J.fill ⊆ I.outer.region \ I.fill
  rw [ho]
  exact sdiff_subset_sdiff_right this

/-! ### The circle tests around a hole -/

theorem scale_lim : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

theorem annulus_near (V : Window) {a : ℝ} (ha : 0 < a) (h : sphere (0:ℂ) a ⊆ points V) :
    ∃ δ > 0, δ < a ∧ {w : ℂ | |‖w‖ - a| ≤ δ} ⊆ points V := by
  obtain ⟨δ, hδ, hth⟩ := (isCompact_sphere (0:ℂ) a).exists_cthickening_subset_open V.isOpen h
  refine ⟨min δ (a/2), lt_min hδ (half_pos ha), (min_le_right _ _).trans_lt (half_lt_self ha),
    fun w hw => hth ?_⟩
  have hw' : |‖w‖ - a| ≤ min δ (a/2) := hw
  have hw0 : 0 < ‖w‖ := by
    have := (abs_le.1 hw').1
    have := min_le_right δ (a/2)
    linarith
  refine mem_cthickening_of_dist_le w ((a/‖w‖ : ℝ) • w) δ _ ?_ ?_
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0.ne']
  · rw [dist_eq_norm, show w - (a/‖w‖ : ℝ) • w = (1 - a/‖w‖ : ℝ) • w by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    calc |1 - a/‖w‖| * ‖w‖ = |1 - a/‖w‖| * |‖w‖| := by rw [abs_of_pos hw0]
      _ = |‖w‖ - a| := by rw [← abs_mul, sub_mul, one_mul, div_mul_cancel₀ _ hw0.ne']
      _ ≤ δ := hw'.trans (min_le_left _ _)

theorem kernel_zero {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {w : ℂ} (h : ε < |‖w‖ - a|) :
    circleKernel ε (0, a) w = 0 := by
  unfold circleKernel
  rw [Real.circleAverage_congr_sphere (f₂ := fun _ => (0:ℝ))]
  · exact Real.circleAverage_const _ _ _
  · intro v hv
    have hv' : ‖v‖ = a := by simpa [abs_of_pos ha] using hv
    refine scaledBump_zero hε (h.trans_le ?_)
    rw [← hv']; exact abs_norm_sub_norm_le w v

theorem circle_apply (V : Window) {a : ℝ} (ha : 0 < a) (h : sphere (0:ℂ) a ⊆ points V) :
    ∀ᶠ n : ℕ in atTop, ∀ w, (circleTest (U := V) 0 a n) w = circleKernel ((n:ℝ)+1)⁻¹ (0, a) w := by
  obtain ⟨δ, hδ, -, hK⟩ := annulus_near V ha h
  filter_upwards [scale_lim.eventually (Iic_mem_nhds hδ)] with n hn w
  have ht : (0:ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
  have hs : tsupport (circleKernel ((n:ℝ)+1)⁻¹ (0, a)) ⊆ points V := by
    refine Subset.trans (closure_minimal (t := {w : ℂ | |‖w‖ - a| ≤ δ}) (fun w hw => ?_)
      (isClosed_le (by fun_prop) continuous_const)) hK
    by_contra hc
    exact hw (kernel_zero ht ha (lt_of_le_of_lt hn (not_le.1 hc)))
  exact Classical.epsilon_spec (show ∃ f : Test V, ∀ w, f w = circleKernel ((n:ℝ)+1)⁻¹ (0, a) w from
    ⟨⟨circleKernel _ (0, a), circleKernel_smooth ht _, circleKernel_compact ht _, hs⟩, fun _ => rfl⟩) w

end IGBlueprint.Root802
