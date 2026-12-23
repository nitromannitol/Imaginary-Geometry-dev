import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N22_1ProperExitWitness
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData













/-! # Root of the piece `Domination` of node 80.5 (writer x3)

Everything above this line is a copy of `board2/x2/BlockQ2.lean` behind some extra imports.
`DiskLimit` and `Domination` are word for word the statements of `board2/lead/pieces/P23_domination.lean`.

Paper, IG.tex l.36924 and after. The stubs of the cuts are pieces of one path from 0. It is read with
its passive marks up to the exit of a small window `V`; with the windowed field it is the exit pair of
the whole-plane path with drift `c`; uniqueness of the exit pair (node 22.1) then gives domination. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-! ## The pieces -/

/-- PIECE `DiskLimit` (word for word the skeleton). -/
def DiskLimit (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, StrictMono s → Tendsto s atTop atTop →
    ∀ (c : ℝ) (P : Measure (markedHistory M)), IsProbabilityMeasure P →
    (∀ n, Conditional P (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) →
    (∀ᵐ x ∂P, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub) →
    (∀ᵐ x ∂P, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) →
    HasLawOn P (fun x => M.diskFieldAtZero p x.2)
      ((M.regularDisk p c).map (restrictField (win (D \ {0}))))

/-- PIECE `StubExit` (deterministic). The stub of a cut of given modulus leaves a window around 0 that
depends only on the outer observation and the modulus, and it does so after a time on which the whole
path is still in a disk inside that window. -/
def StubExit : Prop :=
  ∀ M : OuterObservation, M.good → ∀ σ : ℝ, 0 < σ →
    ∃ (V : Window) (δ t₂ : ℝ), exitWindow V (win (pt ⁻¹' M.region)) ∧ 0 < δ ∧
      Metric.closedBall 0 δ ⊆ points V ∧
      ∀ I : AnnularCut, I.marked → I.outer = M → I.modulus = σ →
      ∀ e : PlaneRay, e.geometricTo I.time → I.stub = e.prefixTo I.time →
        t₂ ≤ I.time ∧ (∀ s ≤ t₂, ‖e.η s‖ ≤ δ) ∧ ∃ s ≤ I.time, e.η s ∉ points V

/-- PIECE `CanonicalReading`. The path of the chosen ray, up to its exit of `V`, can be read
measurably from the history together with a lifted driver and the passive separator. -/
def CanonicalReading : Prop :=
  ∀ M : OuterObservation, M.good → ∀ V : Window, exitWindow V (win (pt ⁻¹' M.region)) →
    ∀ P : Measure (markedHistory M), IsProbabilityMeasure P →
    (∀ᵐ x ∂P, (x.1 0).marked ∧ (x.1 0).outer = M ∧
      ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
    ∃ a : markedHistory M → PlaneRay, AEMeasurable a P ∧
      ∀ᵐ x ∂P, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        ∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s

/-- PIECE `ExitField` (the core). On almost every fibre with the disk limit, the path read as above is,
with a field made from the history, the exit pair of the whole-plane path with drift `c`. -/
def ExitField (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∃ (m : ℂ → ℝ) (G : markedHistory M → ExitPair (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m ∧ AEMeasurable G (L c) ∧
        (∀ᵐ x ∂L c, (G x).1.η = (a x).η) ∧
        ExitPrescription (p.seed c) m V ((L c).map G)

/-- PIECE `Domination` (word for word the skeleton). -/
def Domination (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ, ∃ t₀ : ℝ, ∀ t ≤ t₀,
      AEMeasurable (fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo t) (L c) ∧
      (L c).map (fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo t) ≪
        (wpLaw p.q p.ρ (-c/Real.sqrt p.q)).map (fun e => e.prefixTo t)

/-! ## The last step: from the exit pair to domination -/

theorem ae_bind_fibre {Y : Type} [MeasurableSpace Y] (ζ : Measure ℝ) (L : Kernel ℝ Y) {P : Y → Prop}
    (h : ∀ᵐ x ∂ζ.bind L, P x) : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, P x := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hN L.aemeasurable, lintegral_eq_zero_iff (L.measurable_coe hN)] at h0
  filter_upwards [h0] with c hc
  exact ae_iff.2 (measure_mono_null hsub hc)

theorem rho_gt (p : PairParameters) (hp : p.good) : -2 < p.ρ := by
  have hl : 0 < lam p.q := by
    show 0 < Real.pi / Real.sqrt p.q
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have h1 : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith [hp.2.2]) hl
  have h2 : 0 < p.d / lam p.q := div_pos hp.2.1 hl
  unfold PairParameters.ρ PairParameters.left PairParameters.right
  linarith

theorem prefixTo_congr {e f : PlaneRay} {t : ℝ} (h : ∀ s ≤ t, e.η s = f.η s) :
    e.prefixTo t = f.prefixTo t := by
  refine N17_2Chart.ofFun_congr fun u => ?_
  by_cases hu : (u : ℝ) ≤ 0
  · simp [hu]
  · have hlog : Real.log (u : ℝ) ≤ 0 := Real.log_nonpos u.2.1 u.2.2
    simp only [hu, ite_false]
    rw [h _ (by linarith)]

/-- The exit law is dominated by the path law, for the stopped trace at an early time. -/
theorem exit_dominated (p : Seed) (hp : p.good) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    {δ t₂ t : ℝ} (ht : t ≤ t₂) (hball : Metric.closedBall 0 δ ⊆ points V)
    (hnear : ∀ᵐ y ∂J, ∀ s ≤ t₂, ‖y.1.η s‖ ≤ δ)
    (hzero : ∀ᵐ y ∂J, Tendsto y.1.η atBot (𝓝 0)) :
    (∀ᵐ y ∂J, y.1 ∈ N22_1Fin.Starts) ∧
      J.map (fun y => N26_1Fin.prefCurve (fun _ => t) y.1) ≪
        p.rayLaw.map (fun e => e.prefixTo t) := by
  obtain ⟨J', hJ', Ω, mΩ, _, _, ν, _, _, Φ, g, hΦ, hg, _, hνJ, hac, hwit⟩ :=
    N22_1.exists_proper_exit_full_witness p hp hU hV
  have hJJ : J = J' := (N22_1.local_exit_unique p hp hU hV).unique hJ hJ'
  have hJm : J = ν.map Φ := hJJ.trans hνJ.symm
  subst hJm
  -- the path law
  have hray : ∀ᵐ e ∂p.rayLaw, e ∈ N22_1Fin.Good ∧ ∀ T, e.geometricTo T := by
    have hlaw : PlaneLaw p.q p.ρ p.μ p.rayLaw :=
      Classical.epsilon_spec (N20_0.exists_planeLaw (μ := p.μ) hp.1 hp.2)
    filter_upwards [hlaw.2.1] with e he
    have hU' : Continuous e.U := continuous_iff_continuousAt.2 fun s =>
      (he.1 (s + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
    have hη : Continuous e.η := continuous_iff_continuousAt.2 fun s =>
      (he.1 (s + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))
    exact ⟨⟨hU', hη, he.2.1⟩, he.1⟩
  have hgω : ∀ᵐ ω ∂ν, g ω ∈ N22_1Fin.Good ∧ ∀ T, (g ω).geometricTo T :=
    ae_of_ae_map hg.aemeasurable (hac.ae_le hray)
  have hstop : ∀ᵐ ω ∂ν, (Φ ω).1.stoppedAt V :=
    ae_of_ae_map hΦ.aemeasurable (hJ.2.1.mono fun y hy => hy.1)
  have hnearQ : ∀ᵐ ω ∂ν, ∀ q : ℚ, (q : ℝ) ≤ t₂ → ‖(Φ ω).1.η q‖ ≤ δ := by
    refine ae_all_iff.2 fun q => ?_
    exact ae_of_ae_map hΦ.aemeasurable (hnear.mono fun y hy => hy q)
  have hzeroω : ∀ᵐ ω ∂ν, Tendsto (Φ ω).1.η atBot (𝓝 0) :=
    ae_of_ae_map hΦ.aemeasurable hzero
  have key : ∀ᵐ ω ∂ν, (Φ ω).1 ∈ N22_1Fin.Starts ∧ g ω ∈ N22_1Fin.Starts ∧
      (Φ ω).1.prefixTo t = (g ω).prefixTo t := by
    filter_upwards [hgω, hstop, hnearQ, hzeroω, hwit] with ω h1 h2 h3 h4 h5
    obtain ⟨hcont, i, hi⟩ := h5
    have hgS : g ω ∈ N22_1Fin.Starts := N22_1Fin.starts_of h1.1 (h1.2 0).1
    have hΦS : (Φ ω).1 ∈ N22_1Fin.Starts := N22_1Fin.starts_of ⟨hcont.1.1, hcont.1.2, hcont.2⟩ h4
    refine ⟨hΦS, hgS, ?_⟩
    -- the bound at all early times
    have hbd : ∀ s ≤ t₂, ‖(Φ ω).1.η s‖ ≤ δ := by
      intro s hs
      have hcl : IsClosed {s : ℝ | ‖(Φ ω).1.η s‖ ≤ δ} :=
        isClosed_le (continuous_norm.comp hcont.1.2) continuous_const
      have hsub : Iio t₂ ⊆ {s : ℝ | ‖(Φ ω).1.η s‖ ≤ δ} := by
        have h6 : Iio t₂ ∩ range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | ‖(Φ ω).1.η s‖ ≤ δ} := by
          rintro _ ⟨hq, q, rfl⟩
          exact h3 q (le_of_lt hq)
        have h7 := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Iio (a := t₂))
        exact h7.trans (hcl.closure_subset_iff.2 h6)
      have h8 : Iic t₂ ⊆ {s : ℝ | ‖(Φ ω).1.η s‖ ≤ δ} := by
        rw [← closure_Iio]
        exact hcl.closure_subset_iff.2 hsub
      exact h8 hs
    set b := (Φ ω).1 with hb
    set e := N22_1.liftRay (g ω) i with he
    set T := e.exitTime V with hT
    have hbη : ∀ s, b.η s = (g ω).η (min T s) := by
      intro s
      rw [hi]
      rfl
    have hout : b.η (b.exitTime V) ∉ points V := h2.1
    have hfar : t₂ < b.exitTime V := by
      by_contra hcon
      exact hout (hball (mem_closedBall_zero_iff.2 (hbd _ (not_lt.1 hcon))))
    have hTfar : t₂ < T := by
      by_contra hcon
      have hTt : T ≤ t₂ := not_lt.1 hcon
      have h9 : b.η (b.exitTime V) = b.η T := by
        rw [hbη, hbη, min_self, min_eq_left (le_trans hTt hfar.le)]
      exact hout (h9 ▸ hball (mem_closedBall_zero_iff.2 (hbd _ hTt)))
    refine prefixTo_congr fun s hs => ?_
    rw [hbη, min_eq_right (le_trans hs (le_trans ht hTfar.le))]
  have hpc : Measurable (N26_1Fin.prefCurve fun _ => t) := N26_1Fin.measurable_prefCurve measurable_const
  have hF : Measurable (fun y : ExitPair U => N26_1Fin.prefCurve (fun _ => t) y.1) :=
    hpc.comp measurable_fst
  constructor
  · have hS : MeasurableSet {y : ExitPair U | y.1 ∈ N22_1Fin.Starts} :=
      measurable_fst N22_1Fin.measurableSet_starts
    exact (ae_map_iff hΦ.aemeasurable hS).2 (key.mono fun ω h => h.1)
  · have h1 : (ν.map Φ).map (fun y => N26_1Fin.prefCurve (fun _ => t) y.1) =
        (ν.map g).map (N26_1Fin.prefCurve fun _ => t) := by
      rw [Measure.map_map hF hΦ, Measure.map_map hpc hg]
      refine Measure.map_congr ?_
      filter_upwards [key] with ω h
      show N26_1Fin.prefCurve (fun _ => t) (Φ ω).1 = N26_1Fin.prefCurve (fun _ => t) (g ω)
      rw [N26_1Fin.prefCurve_eq _ h.1, N26_1Fin.prefCurve_eq _ h.2.1]
      exact h.2.2
    have h2 : p.rayLaw.map (fun e => e.prefixTo t) =
        p.rayLaw.map (N26_1Fin.prefCurve fun _ => t) := by
      refine Measure.map_congr ?_
      filter_upwards [hray] with e he
      exact (N26_1Fin.prefCurve_eq (fun _ => t) (N22_1Fin.starts_of he.1 (he.2 0).1)).symm
    rw [h1, h2]
    exact hac.map hpc

/-! ## The root -/

theorem domination_of (p : PairParameters) (hp : p.good) (hStub : StubExit)
    (hRead : CanonicalReading) (hDisk : DiskLimit p) (hExit : ExitField p) : Domination p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have hfield := hExit M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  -- what holds almost surely for the histories
  obtain ⟨hsmono, hstop, hμ, -⟩ := hs
  obtain ⟨hu1, -, hu3, -⟩ := hR
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hμ n).1
  have hμae : ∀ n, ∀ᵐ I ∂μ n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n ∧
      0 < I.successProbability p := fun n =>
    (hμ n).2.mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hs0 : 0 < s 0 := by
    have := hμp 0
    obtain ⟨I, hI⟩ := (hμae 0).exists
    exact hI.2.2.2.1 ▸ hI.1.2.2.2.1
  have hReval : ∀ n, R.map (fun x : markedHistory M => x.1 n) = removeSelection p (μ n) :=
    fun n => (hu1 n).1
  have hev : ∀ n, Measurable (fun x : markedHistory M => x.1 n) := fun n =>
    (measurable_pi_apply n).comp measurable_fst
  have hGood : ∀ n, ∀ᵐ x ∂R, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
      (x.1 n).modulus = s n := by
    intro n
    have h1 : ∀ᵐ I ∂removeSelection p (μ n), I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n :=
      (withDensity_absolutelyContinuous _ _).ae_le
        ((hμae n).mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    rw [← hReval n] at h1
    exact ae_of_ae_map (hev n).aemeasurable h1
  have hsupp : ∀ᵐ x ∂R, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
      (x.1 n).modulus = s n) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧
      ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub := by
    filter_upwards [ae_all_iff.2 hGood, hu3] with x h1 h2
    exact ⟨h1, h2.2.1, h2.2.2⟩
  have hsuppL := ae_bind_fibre ζ L (hRL ▸ hsupp)
  obtain ⟨V, δ, t₂, hV, hδ, hball, hstub⟩ := hStub M hM (s 0) hs0
  filter_upwards [hfib, hsuppL, hfield] with c hc hsup hf
  obtain ⟨hprob, hlim, hcond, -⟩ := hc
  -- the chosen ray on the fibre
  have hray : ∀ᵐ x ∂L c, (x.1 0).marked ∧ (x.1 0).outer = M ∧ t₂ ≤ (x.1 0).time ∧
      ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
      (∀ s ≤ t₂, ‖((x.1 0).geometricRay).η s‖ ≤ δ) ∧
      ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V := by
    filter_upwards [hsup] with x hx
    have h0 := hx.1 0
    have hex : ∃ e : PlaneRay, e.geometricTo (x.1 0).time ∧ (x.1 0).stub = e.prefixTo (x.1 0).time := by
      obtain ⟨e, he1, he2, -⟩ := h0.1.2.2.2.2.2.2.2.1
      exact ⟨e, he1 _, he2⟩
    have hg : ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
        (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time := Classical.epsilon_spec hex
    have h1 := hstub (x.1 0) h0.1 h0.2.2.1 h0.2.2.2 _ hg.1 hg.2
    exact ⟨h0.1, h0.2.2.1, h1.1, hg.1, h1.2.1, h1.2.2⟩
  have hlaw := hDisk M hM hm s hsmono hstop c (L c) hprob hcond hsup hlim
  obtain ⟨a, ha, haP⟩ := hRead M hM V hV (L c) hprob
    (hray.mono fun x h => ⟨h.1, h.2.1, h.2.2.2.2.2⟩)
  obtain ⟨m, G, hU, hG, hGη, hJ⟩ := hf hlaw V a hV ha (by
    filter_upwards [haP, hray] with x h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.2.2.2.2.2⟩)
  -- the read path agrees with the chosen ray at early times
  have hagree : ∀ᵐ x ∂L c, ∀ s ≤ t₂, (G x).1.η s = ((x.1 0).geometricRay).η s := by
    filter_upwards [haP, hray, hGη] with x h1 h2 h3 s hs
    have hfar : t₂ < (a x).exitTime V := by
      by_contra hcon
      have hle : (a x).exitTime V ≤ t₂ := not_lt.1 hcon
      have h4 : (a x).η ((a x).exitTime V) ∈ points V := by
        rw [h1.2.2 _ le_rfl]
        exact hball (mem_closedBall_zero_iff.2 (h2.2.2.2.2.1 _ hle))
      exact h1.1.1 h4
    rw [h3]
    exact h1.2.2 s (le_trans hs hfar.le)
  have hηm : ∀ s : ℝ, Measurable fun y : ExitPair (win (pt ⁻¹' M.region)) => ‖y.1.η s‖ := by
    intro s
    have h1 : Measurable fun e : PlaneRay => (e.U, e.X, e.η,
        decide (Continuous e.U ∧ Continuous e.η), decide (Continuous e.X)) := comap_measurable _
    have h2 : Measurable fun e : PlaneRay => e.η := h1.snd.snd.fst
    exact ((measurable_pi_apply s).comp (h2.comp measurable_fst)).norm
  have hpcG : ∀ᵐ y ∂(L c).map G, y.1 ∈ N20_0.planeCont := by
    obtain ⟨J', hJ', Ω, mΩ, _, _, ν, _, _, Φ, g, hΦ, -, _, hνJ, -, hwit⟩ :=
      N22_1.exists_proper_exit_full_witness (p.seed c) ⟨hp.1.1, rho_gt p hp⟩ hU hV
    have hJJ : (L c).map G = J' :=
      (N22_1.local_exit_unique (p.seed c) ⟨hp.1.1, rho_gt p hp⟩ hU hV).unique hJ hJ'
    rw [hJJ, ← hνJ]
    have hS : MeasurableSet {y : ExitPair (win (pt ⁻¹' M.region)) | y.1 ∈ N20_0.planeCont} :=
      measurable_fst N20_0.measurableSet_planeCont
    exact (ae_map_iff hΦ.aemeasurable hS).2 (hwit.mono fun ω h => h.1)
  have hnear : ∀ᵐ y ∂(L c).map G, ∀ s ≤ t₂, ‖y.1.η s‖ ≤ δ := by
    have hq : ∀ᵐ y ∂(L c).map G, ∀ q : ℚ, (q : ℝ) ≤ t₂ → ‖y.1.η q‖ ≤ δ := by
      refine ae_all_iff.2 fun q => ?_
      by_cases hq : (q : ℝ) ≤ t₂
      · have hS : MeasurableSet {y : ExitPair (win (pt ⁻¹' M.region)) | ‖y.1.η q‖ ≤ δ} :=
          measurableSet_le (hηm q) measurable_const
        have h1 : ∀ᵐ y ∂(L c).map G, ‖y.1.η q‖ ≤ δ := by
          refine (ae_map_iff hG hS).2 ?_
          filter_upwards [hagree, hray] with x h2 h3
          rw [h2 _ hq]
          exact h3.2.2.2.2.1 _ hq
        exact h1.mono fun y hy _ => hy
      · exact ae_of_all _ fun y h => absurd h hq
    filter_upwards [hq, hpcG.mono fun y h => h.1.2] with y h1 h2 s hs
    have hcl : IsClosed {s : ℝ | ‖y.1.η s‖ ≤ δ} := isClosed_le (continuous_norm.comp h2) continuous_const
    have hsub : Iio t₂ ⊆ {s : ℝ | ‖y.1.η s‖ ≤ δ} := by
      have h6 : Iio t₂ ∩ range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | ‖y.1.η s‖ ≤ δ} := by
        rintro _ ⟨hq', q, rfl⟩
        exact h1 q (le_of_lt hq')
      have h7 := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Iio (a := t₂))
      exact h7.trans (hcl.closure_subset_iff.2 h6)
    have h8 : Iic t₂ ⊆ {s : ℝ | ‖y.1.η s‖ ≤ δ} := by
      rw [← closure_Iio]
      exact hcl.closure_subset_iff.2 hsub
    exact h8 hs
  have hzero : ∀ᵐ y ∂(L c).map G, Tendsto y.1.η atBot (𝓝 0) := by
    have hS : MeasurableSet {y : ExitPair (win (pt ⁻¹' M.region)) | y.1 ∈ N22_1Fin.Starts} :=
      measurable_fst N22_1Fin.measurableSet_starts
    have h1 : ∀ᵐ y ∂(L c).map G, y.1 ∈ N22_1Fin.Starts := by
      refine (ae_map_iff hG hS).2 ?_
      filter_upwards [ae_of_ae_map hG hpcG, hagree, hray] with x h1 h2 h3
      refine N22_1Fin.starts_of ⟨h1.1.1, h1.1.2, h1.2⟩ (h3.2.2.2.1.1.congr' ?_)
      exact (eventually_le_atBot t₂).mono fun s hs => (h2 s hs).symm
    exact h1.mono fun y h => N22_1Fin.Starts.tendsto h
  refine ⟨t₂, fun t ht => ?_⟩
  obtain ⟨hstarts, hdom⟩ := exit_dominated (p.seed c) ⟨hp.1.1, rho_gt p hp⟩ hU hV hJ ht hball hnear hzero
  have hF : Measurable (fun y : ExitPair (win (pt ⁻¹' M.region)) =>
      N26_1Fin.prefCurve (fun _ => t) y.1) :=
    (N26_1Fin.measurable_prefCurve measurable_const).comp measurable_fst
  have heq : (fun x => N26_1Fin.prefCurve (fun _ => t) (G x).1) =ᵐ[L c]
      fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo t := by
    filter_upwards [hagree, ae_of_ae_map hG hstarts] with x h1 h2
    rw [N26_1Fin.prefCurve_eq _ h2]
    exact prefixTo_congr fun s hs => h1 s (le_trans hs ht)
  refine ⟨(hF.comp_aemeasurable hG).congr heq, ?_⟩
  rw [← Measure.map_congr heq]
  have h1 : (L c).map (fun x => N26_1Fin.prefCurve (fun _ => t) (G x).1) =
      ((L c).map G).map (fun y => N26_1Fin.prefCurve (fun _ => t) y.1) :=
    (AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hG).symm
  rw [h1]
  exact hdom

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.domination_of
