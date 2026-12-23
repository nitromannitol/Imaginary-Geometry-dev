import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N22_1AeMap
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1Restrict
import IGBlueprint.Lib.N22_1ProperFieldMarginal
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N24_3Fin
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N27_5ExitPullAC
import IGBlueprint.Lib.N27_5TravelFixed
import IGBlueprint.Lib.N29_1PullScale
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.AeFactor

/-! The local rays move with the chart, as needed for node 79.1: the ray read from the field pulled back along a
conformal map is the image of the ray read from the field itself. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N79_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N25_2

/-- The path of a plane ray up to the time `T`, on the unit interval, from its seed. -/
def stopped (e : PlaneRay) (T u : ℝ) : ℂ := if u ≤ 0 then 0 else e.η (T + Real.log u)

theorem prefixTo_stopped (e : PlaneRay) (T : ℝ) :
    e.prefixTo T = Curve.ofFun fun u => pt (stopped e T u) := by
  unfold PlaneRay.prefixTo stopped
  congr 1
  funext u
  split <;> rfl

theorem continuous_stopped {e : PlaneRay} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (T : ℝ) : Continuous (stopped e T) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with h | h | h
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Iio_mem_nhds h] with v hv
    exact (if_pos (le_of_lt (show v < 0 from hv))).symm
  · subst h
    have e0 : stopped e T 0 = 0 := if_pos le_rfl
    rw [ContinuousAt, e0, ← nhdsLE_sup_nhdsGT (0 : ℝ), tendsto_sup]
    refine ⟨tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv => (if_pos hv).symm), ?_⟩
    have h1 : Tendsto (fun v => e.η (T + Real.log v)) (𝓝[>] 0) (𝓝 0) :=
      h0.comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)
    exact h1.congr' (eventually_nhdsWithin_of_forall fun v hv => (if_neg (not_le.2 hv)).symm)
  · have h1 : ContinuousAt (fun v => e.η (T + Real.log v)) u :=
      hc.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h.ne'))
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds h] with v hv
    exact (if_neg (not_le.2 hv)).symm

/-- The image of the curve of a path under a map which is continuous where the path goes. -/
theorem map_ofFun_pt {ζ : ℝ → ℂ} (hζ : ContinuousOn ζ unitInterval) {f : ℂ → ℂ} {K : Set ℂ}
    (hm : MapsTo ζ unitInterval K) (hf : ContinuousOn f K) :
    (Curve.ofFun fun u => pt (ζ u)).map (atInfinity f) = Curve.ofFun fun u => pt (f (ζ u)) := by
  have hF : ContinuousOn (fun u => pt (ζ u)) unitInterval := OnePoint.continuous_coe.comp_continuousOn hζ
  obtain ⟨φ, hφm, hφc, hφI, h0, h1, hφs, hrun⟩ := N11_1FinFin.clock_exists hF
  set c := Curve.ofFun fun u => pt (ζ u) with hcdef
  set w : ℝ → ℂ := fun t => value (c.run t) with hwdef
  have hwφ : ∀ s ∈ unitInterval, w (φ s) = ζ s := fun s hs => by
    show value (c.run (φ s)) = ζ s
    rw [hrun s hs]; rfl
  have hrunI : ∀ t ∈ unitInterval, c.run t = pt (w t) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := hφs t ht
    rw [hwφ s hs, hrun s hs]
  have hwc : ContinuousOn w unitInterval := by
    let φI : unitInterval → unitInterval := fun s => ⟨φ s, hφI s.2⟩
    have hφIc : Continuous φI := (hφc.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
    have hsurj : Function.Surjective φI := fun t => by
      obtain ⟨s, hs, e⟩ := hφs t t.2
      exact ⟨⟨s, hs⟩, Subtype.ext e⟩
    have hq : IsQuotientMap φI := hφIc.isClosedMap.isQuotientMap hφIc hsurj
    rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    have he : unitInterval.domRestrict w ∘ φI = unitInterval.domRestrict ζ := funext fun s => hwφ s s.2
    rw [he]
    exact hζ.domRestrict
  have hwK : MapsTo w unitInterval K := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := hφs t ht
    rw [hwφ s hs]; exact hm hs
  have hG : ContinuousOn (fun u => pt (f (w u))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (hf.comp hwc hwK)
  have h2 : Curve.ofFun (atInfinity f ∘ c.run) = Curve.ofFun fun u => pt (f (w u)) :=
    N5_2.ofFun_congr fun t ht => by
      show atInfinity f (c.run t) = pt (f (w t))
      rw [hrunI t ht]; rfl
  unfold Curve.map
  rw [h2, ← N5_2.ofFun_comp hG hφI hφc hφm h0 h1]
  exact N5_2.ofFun_congr fun s hs => by
    show pt (f (w (φ s))) = pt (f (ζ s))
    rw [hwφ s hs]

/-- The mean on the source of the chart which makes the image mean vanish is harmonic. -/
theorem harmonic_chart_mean {D U : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} (k : ℝ)
    (hfd : DifferentiableOn ℂ f (points D)) (hfm : MapsTo f (points D) (points U))
    (hgd : DifferentiableOn ℂ g (points U)) (ha : Lift (points U) g a) :
    Harmonic (points D) (fun w => chi k * a (f w)) := by
  have h0 := N4_1.harmonicOnNhd_lift U.isOpen hgd ha
  intro z hz
  exact N21_3.harmonicAt_const_mul
    (N4_1.harmonicAt_comp (h0 _ (hfm hz)) (hfd.analyticAt (D.isOpen.mem_nhds hz))) (chi k)

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The rays move with the chart.** `f` maps the window `D` onto the window `U` with inverse `g`. The field is read on
`D` and pulled back along `g`. The ray function `Fs` of the windows `V`, `O`, `U` and the ray function `Fd` of the
windows `Vd`, `Od`, `D` give, for a field obtained from a Gaussian free field in a larger window, a path `R` of `V`
and a ray of `D` which is the image under `g` of an initial piece of `R`. -/
theorem ray_transport_core {k : ℝ} (hk : flowing k)
    {V U D O Od Vd E E'' E' N : Window} {f g : ℂ → ℂ} {a M β : ℂ → ℝ} {τ : ℂ → ℂ}
    (hD : scDomain D) (hU : scDomain U) (hf0 : f 0 = 0)
    (hfd : DifferentiableOn ℂ f (points D)) (hgd : DifferentiableOn ℂ g (points U))
    (hbij : BijOn f (points D) (points U)) (hinv : InvOn g f (points D) (points U))
    (ha : Lift (points U) g a)
    (hDp : properData D (fun w => chi k * a (f w))) (hUp : properData U (fun _ => 0))
    (hV : exitWindow V U) (hO : O ≤ U) (hE : points E = g '' points O)
    (hVd : exitWindow Vd D) (hVdB : points Vd ⊆ g '' points V) (hOd : Od ≤ E)
    (h1 : insideCompactly E E'') (h2 : insideCompactly E'' E') (hED : E' ≤ D)
    (hne : (points E'').Nonempty)
    (hE' : ZBAdmissible E') (hN : ZBAdmissible N) (hM : Harmonic (points N) M)
    (hτd : DifferentiableOn ℂ τ (points E')) (hτi : InjOn τ (points E'))
    (hτm : MapsTo τ (points E') (points N)) (hβ : Harmonic (points E') β)
    {Fs : Fld O → Curve} {Fd : Fld Od → Curve}
    (hFs : ∀ᵐ y ∂exitJoint (.flow k 0 0) (fun _ => 0) V U, Fs (restrictField O y.2) = y.1.exitPath V)
    (hFd : ∀ᵐ x ∂exitJoint (.flow k 0 0) (fun w => chi k * a (f w)) Vd D,
      Fd (restrictField Od x.2) = x.1.exitPath Vd) :
    ∀ᵐ φ ∂gffLaw N M, ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧
      MapsTo R unitInterval (closure (points V)) ∧
      Fs (coordField O g a (chi k) (pullAdd E τ β φ)) = (Curve.ofFun fun u => pt (R u)) ∧
      ∃ σ ∈ Ioc (0 : ℝ) 1, Fd (restrictField Od (pullAdd E τ β φ)) =
        Curve.ofFun fun u => pt (g (R (σ * u))) := by
  set p : Seed := .flow k 0 0 with hpdef
  have hp : p.good := by
    refine ⟨hk.1, ?_⟩
    simp only [hpdef, Seed.flow, mul_zero, zero_div, add_zero]
    linarith [hk.2]
  have hO1 : N24_3Fin.OneExit p := fun W m hW V' hV' => ((N22_1Fin.n22_1_of p W m hp hW).1 V' hV').1
  -- the chart
  have hgf : ∀ x ∈ points D, g (f x) = x := fun x hx => hinv.1 hx
  have hfg : ∀ y ∈ points U, f (g y) = y := fun y hy => hinv.2 hy
  have hfm : MapsTo f (points D) (points U) := hbij.mapsTo
  have hgm : MapsTo g (points U) (points D) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    rw [hgf x hx]; exact hx
  have hgi : InjOn g (points U) := fun x hx y hy e => by rw [← hfg x hx, ← hfg y hy, e]
  have hVU : points V ⊆ points U := subset_closure.trans hV.2.2.2
  have h0D : (0 : ℂ) ∈ points D := hDp.2.2.1
  have hg0 : g 0 = 0 := by
    have h := hgf 0 h0D
    rwa [hf0] at h
  have himopen : IsOpen (g '' points V) := by
    have e : g '' points V = points D ∩ f ⁻¹' points V := by
      apply Subset.antisymm
      · rintro x ⟨v, hv, rfl⟩
        exact ⟨hgm (hVU hv), by rw [mem_preimage, hfg v (hVU hv)]; exact hv⟩
      · rintro x ⟨hx, hfx⟩
        exact ⟨f x, hfx, hgf x hx⟩
    rw [e]
    exact hfd.continuousOn.isOpen_inter_preimage D.isOpen V.isOpen
  set B : Window := win (g '' points V) with hBdef
  have hBpts : points B = g '' points V := himopen.interior_eq
  have hgcl : ContinuousOn g (closure (points V)) := hgd.continuousOn.mono hV.2.2.2
  have hBcl : closure (points B) ⊆ g '' closure (points V) := by
    rw [hBpts]
    exact closure_minimal (image_mono subset_closure) (hV.2.2.1.image_of_continuousOn hgcl).isClosed
  have hBD : closure (points B) ⊆ points D := hBcl.trans (by
    rintro x ⟨v, hv, rfl⟩
    exact hgm (hV.2.2.2 hv))
  have hBex : exitWindow B D := by
    refine ⟨?_, ?_, ?_, hBD⟩
    · rw [hBpts]; exact ⟨0, hV.1, hg0⟩
    · rw [hBpts]; exact hV.2.1.image g (hgd.continuousOn.mono hVU)
    · exact (hV.2.2.1.image_of_continuousOn hgcl).of_isClosed_subset isClosed_closure hBcl
  set a' : ℂ → ℝ := fun z => a (f (g z)) with ha'def
  have haa : EqOn a' a (points U) := fun z hz => by simp only [ha'def, hfg z hz]
  have ha' : Lift (points U) g a' :=
    ⟨ha.1.congr haa, fun z hz => by rw [haa hz]; exact ha.2 z hz⟩
  let c : InteriorChart := ⟨D, U, f, g, a'⟩
  have hc : c.good := ⟨hD, hU, hf0, hfd, hbij, hinv, ha'⟩
  set m₀ : ℂ → ℝ := fun w => chi k * a (f w) with hm₀
  have hmean : c.imageMean k m₀ = fun _ => 0 := by
    funext z
    show chi k * a (f (g z)) - chi k * a (f (g z)) = 0
    exact sub_self _
  have himg : c.image B = V := by
    have e : f '' points B = points V := by
      rw [hBpts]
      apply Subset.antisymm
      · rintro x ⟨y, ⟨v, hv, rfl⟩, rfl⟩
        rw [hfg v (hVU hv)]; exact hv
      · exact fun v hv => ⟨g v, ⟨v, hv, rfl⟩, hfg v (hVU hv)⟩
    show win (f '' points B) = V
    rw [e]
    exact TopologicalSpace.Opens.ext V.isOpen.interior_eq
  have hpair := ((N24_3Fin.n24_3_of N22_1Fin.n22_1_of) c k m₀ hk hc hDp B hBex).1
  unfold InteriorChart.pair at hpair
  rw [himg, hmean] at hpair
  obtain ⟨P, hC, hae, -, -⟩ := hpair
  -- the two exit laws
  set J := exitJoint p m₀ B D with hJdef
  have hJ : ExitPrescription p m₀ B J := (N24_3Fin.joint_spec hO1 hDp hBex).1
  set L := exitJoint p (fun _ => 0) V U with hLdef
  have hL : ExitPrescription p (fun _ => 0) V L := (N24_3Fin.joint_spec hO1 hUp hV).1
  have hVdB' : points Vd ⊆ points B := by rw [hBpts]; exact hVdB
  have hJd : J.map (exitRestrict Vd) = exitJoint p m₀ Vd D :=
    (N24_3Fin.joint_spec hO1 hDp hVd).2 _
      (exitPrescription_restrict hJ hDp.2.2.2.2 hVd.1 hVdB')
  have hFd' : ∀ᵐ x ∂J, Fd (restrictField Od x.2) = (x.1.exitRay Vd).exitPath Vd := by
    have h : ∀ᵐ x ∂J.map (exitRestrict Vd), Fd (restrictField Od x.2) = x.1.exitPath Vd := by
      rw [hJd]; exact hFd
    exact ae_of_ae_map (aemeasurable_exitRestrict hJ) h
  have hC1 : P.map Prod.fst = J := hC.1
  have hC2 : P.map Prod.snd = L := hC.2
  have hJx : ∀ᵐ x ∂P, x.1.1 ∈ planeCont ∧ x.1.1.stoppedAt B ∧
      x.1.1.admissibleTo (x.1.1.exitTime B) ∧
      Fd (restrictField Od x.1.2) = (x.1.1.exitRay Vd).exitPath Vd := by
    have h : ∀ᵐ x ∂J, x.1 ∈ planeCont ∧ x.1.stoppedAt B ∧ x.1.admissibleTo (x.1.exitTime B) ∧
        Fd (restrictField Od x.2) = (x.1.exitRay Vd).exitPath Vd := by
      filter_upwards [exit_continuous hJ, hJ.2.1, hFd'] with x e1 e2 e3
      exact ⟨e1, e2.1, e2.2.1, e3⟩
    exact ae_of_ae_map measurable_fst.aemeasurable (hC1.symm ▸ h)
  have hLx : ∀ᵐ x ∂P, x.2.1 ∈ planeCont ∧ Fs (restrictField O x.2.2) = x.2.1.exitPath V := by
    have h : ∀ᵐ y ∂L, y.1 ∈ planeCont ∧ Fs (restrictField O y.2) = y.1.exitPath V := by
      filter_upwards [exit_continuous hL, hFs] with y e1 e2
      exact ⟨e1, e2⟩
    exact ae_of_ae_map measurable_snd.aemeasurable (hC2.symm ▸ h)
  -- the property of the field on `E`
  have hOE : MapsTo g (points O) (points E) := fun y hy => by
    rw [hE]; exact ⟨y, hy, rfl⟩
  have hEE'' : E ≤ E'' := fun z hz => h1.2 (subset_closure hz)
  have hE''E' : E'' ≤ E' := fun z hz => h2.2 (subset_closure hz)
  have hEE' : E ≤ E' := hEE''.trans hE''E'
  have hED' : E ≤ D := hEE'.trans hED
  set Q : Fld E → Prop := fun κ => ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧
      MapsTo R unitInterval (closure (points V)) ∧
      Fs (coordField O g a (chi k) κ) = (Curve.ofFun fun u => pt (R u)) ∧
      ∃ σ ∈ Ioc (0 : ℝ) 1, Fd (restrictField Od κ) = Curve.ofFun fun u => pt (g (R (σ * u)))
    with hQdef
  have hQP : ∀ᵐ x ∂P, Q (restrictField E x.1.2) := by
    filter_upwards [hae, hJx, hLx] with x ⟨hw, him⟩ ⟨hcont, hst, hadm, hd⟩ ⟨_, hs⟩
    set e := x.1.1 with hedef
    set T := e.exitTime B with hTdef
    have hη : Continuous e.η := hcont.1.2
    have h0 : Tendsto e.η atBot (𝓝 0) := hadm.1.1
    set ζ := stopped e T with hζdef
    have hζc : Continuous ζ := continuous_stopped hη h0 T
    have hζ1 : ∀ u ∈ unitInterval, 0 < u → T + Real.log u ≤ T := fun u hu _ => by
      linarith [Real.log_nonpos hu.1 hu.2]
    have hζB : MapsTo ζ unitInterval (closure (points B)) := fun u hu => by
      rcases hu.1.lt_or_eq with hu0 | hu0
      · have hval : ζ u = e.η (T + Real.log u) := if_neg (not_le.2 hu0)
        rw [hval]
        rcases (hζ1 u hu hu0).lt_or_eq with hlt | heq
        · exact subset_closure (hst.2.1 _ hlt)
        · rw [heq]
          refine mem_closure_of_tendsto (hη.continuousAt.continuousWithinAt (s := Iio T)) ?_
          exact eventually_nhdsWithin_of_forall fun s hs => hst.2.1 s hs
      · have hval : ζ u = 0 := if_pos (le_of_eq hu0.symm)
        rw [hval]; exact subset_closure hBex.1
    have hζD : MapsTo ζ unitInterval (points D) := fun u hu => hBD (hζB hu)
    set R : ℝ → ℂ := fun u => f (ζ u) with hRdef
    have hfcl : ContinuousOn f (closure (points B)) := hfd.continuousOn.mono hBD
    have hRc : ContinuousOn R unitInterval := hfd.continuousOn.comp hζc.continuousOn hζD
    have hRm : MapsTo R unitInterval (closure (points V)) := fun u hu => by
      have h3 : f (ζ u) ∈ closure (f '' points B) := hfcl.image_closure ⟨ζ u, hζB hu, rfl⟩
      have e1 : f '' points B ⊆ points V := by
        rw [hBpts]
        rintro x ⟨y, ⟨v, hv, rfl⟩, rfl⟩
        rw [hfg v (hVU hv)]; exact hv
      exact closure_mono e1 h3
    refine ⟨R, hRc, hRm, ?_, ?_⟩
    · have h3 : restrictField O x.2.2 = coordField O g a (chi k) (restrictField E x.1.2) := by
        have hw' : x.2.2 = pullAdd U g (fun z => -(chi k) * a' z) x.1.2 := hw
        have hcont' : ContinuousOn (fun z => -(chi k) * a' z) (points U) :=
          continuousOn_const.mul ha'.1
        have hOU : points O ⊆ points U := hO
        rw [hw', ← N21_2.pullAdd_id_restrict hO, N4_6FieldCompose.pullAdd_comp (f := g) (g := id)
          (b := fun _ => (0 : ℝ)) hgd hgi hgm hcont' differentiableOn_id (injOn_id _) hO
          continuousOn_const]
        unfold coordField
        rw [N27_5.pullAdd_restrict_left hED' (hgd.mono hOU) (hgi.mono hOU) hOE
          (show ContinuousOn (fun z => -(chi k) * a z) (points O) from continuousOn_const.mul (ha.1.mono hOU))]
        refine N29_1.pullAdd_eqOn (fun z _ => rfl) (fun z hz => ?_) x.1.2
        show -(chi k) * a' z + 0 = -(chi k) * a z
        rw [haa (hOU hz), add_zero]
      rw [← h3, hs, him, PlaneRay.exitPath, prefixTo_stopped]
      exact map_ofFun_pt hζc.continuousOn hζB hfcl
    · set T1 := e.exitTime Vd with hT1
      have hout : e.η T ∉ points Vd := fun h => hst.1 (hVdB' h)
      have hcl : IsClosed {s | e.η s ∉ points Vd} := (Vd.isOpen.preimage hη).isClosed_compl
      have hbdd : BddBelow {s | e.η s ∉ points Vd} := by
        obtain ⟨S, hS⟩ := eventually_atBot.1 (h0.eventually (Vd.isOpen.mem_nhds hVd.1))
        exact ⟨S, fun s hs => le_of_lt (not_le.1 fun h => hs (hS s h))⟩
      have hT1mem : e.η T1 ∉ points Vd := hcl.csInf_mem ⟨T, hout⟩ hbdd
      have hT1le : T1 ≤ T := csInf_le hbdd hout
      have habs : (e.absolute T1).exitTime Vd = T1 := by
        have hmem : (e.absolute T1).η T1 ∉ points Vd := by
          show e.η (min T1 T1) ∉ points Vd
          rw [min_self]; exact hT1mem
        have hlow : ∀ s, (e.absolute T1).η s ∉ points Vd → T1 ≤ s := fun s hs' => by
          by_contra h
          have h' : s < T1 := not_le.1 h
          have : e.η s ∉ points Vd := by
            have e2 : (e.absolute T1).η s = e.η s := by
              show e.η (min T1 s) = e.η s
              rw [min_eq_right h'.le]
            rwa [e2] at hs'
          exact h (csInf_le hbdd this)
        exact le_antisymm (csInf_le ⟨T1, hlow⟩ hmem) (le_csInf ⟨T1, hmem⟩ hlow)
      refine ⟨Real.exp (T1 - T), ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
      rw [N21_2.restrictField_trans hOd hED', hd]
      change (e.absolute T1).prefixTo ((e.absolute T1).exitTime Vd) = _
      rw [habs, prefixTo_stopped]
      refine N5_2.ofFun_congr fun u hu => ?_
      have hσu : Real.exp (T1 - T) * u ∈ unitInterval :=
        ⟨mul_nonneg (Real.exp_pos _).le hu.1,
          mul_le_one₀ (Real.exp_le_one_iff.2 (by linarith)) hu.1 hu.2⟩
      have h4 : g (R (Real.exp (T1 - T) * u)) = ζ (Real.exp (T1 - T) * u) := hgf _ (hζD hσu)
      show pt (stopped (e.absolute T1) T1 u) = pt (g (R (Real.exp (T1 - T) * u)))
      rw [h4]
      congr 1
      rcases hu.1.lt_or_eq with hu0 | hu0
      · have hpos : 0 < Real.exp (T1 - T) * u := mul_pos (Real.exp_pos _) hu0
        have e1 : stopped (e.absolute T1) T1 u = (e.absolute T1).η (T1 + Real.log u) :=
          if_neg (not_le.2 hu0)
        have e2 : ζ (Real.exp (T1 - T) * u) = e.η (T + Real.log (Real.exp (T1 - T) * u)) :=
          if_neg (not_le.2 hpos)
        have e3 : T + Real.log (Real.exp (T1 - T) * u) = T1 + Real.log u := by
          rw [Real.log_mul (Real.exp_pos _).ne' hu0.ne', Real.log_exp]; ring
        rw [e1, e2, e3]
        show e.η (min T1 (T1 + Real.log u)) = e.η (T1 + Real.log u)
        rw [min_eq_right (by linarith [Real.log_nonpos hu.1 hu.2])]
      · have e1 : stopped (e.absolute T1) T1 u = 0 := if_pos (le_of_eq hu0.symm)
        have e2 : ζ (Real.exp (T1 - T) * u) = 0 := if_pos (by rw [← hu0, mul_zero])
        rw [e1, e2]
  -- from the coupling to the law of the field
  haveI : IsProbabilityMeasure J := hJ.1.1
  haveI : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have := congrArg (fun μ : Measure (ExitPair D) => μ univ) hC1
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this
  have hmli : LocallyIntegrableOn m₀ (points D) :=
    (continuousOn_of_harmonic hDp.2.2.2.2).locallyIntegrableOn D.isOpen.measurableSet
  have hsnd : J.map Prod.snd = gffLaw D m₀ := proper_field_marginal hmli hDp.1.2 hJ.1
  letI : MeasurableSpace (PlaneCode × Fld D) := inferInstance
  letI : MeasurableSpace (PlaneCode × Fld U) := inferInstance
  let Enc : ExitPair D × ExitPair U → (PlaneCode × Fld D) × (PlaneCode × Fld U) :=
    fun x => ((encodePlane x.1.1, x.1.2), (encodePlane x.2.1, x.2.2))
  let Dec : (PlaneCode × Fld D) × (PlaneCode × Fld U) → ExitPair D × ExitPair U :=
    fun c => ((decodePlane c.1.1, c.1.2), (decodePlane c.2.1, c.2.2))
  have hEnc : Measurable Enc :=
    ((measurable_encodePlane.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk
    ((measurable_encodePlane.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hDec : Measurable Dec :=
    ((measurable_decodePlane.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk
    ((measurable_decodePlane.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  set S := P.map Enc with hSdef
  have hSD : S.map Dec = P := by
    have h : Dec ∘ Enc =ᵐ[P] id := by
      filter_upwards [hJx, hLx] with x e1 e2
      exact Prod.ext (Prod.ext (decodePlane_encode e1.1) rfl) (Prod.ext (decodePlane_encode e2.1) rfl)
    rw [hSdef, Measure.map_map hDec hEnc, Measure.map_congr h, Measure.map_id]
  haveI : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff hEnc.aemeasurable).2 inferInstance
  letI : StandardBorelSpace (PlaneCode × Fld D) := StandardBorelSpace.prod
  letI : StandardBorelSpace (PlaneCode × Fld U) := StandardBorelSpace.prod
  have hrm : Measurable (restrictField (U := D) E) := by
    rw [funext (restrictField_eq hED')]; exact measurable_restrictDist E
  let proj : (PlaneCode × Fld D) × (PlaneCode × Fld U) → Fld E := fun c => restrictField E c.1.2
  have hproj : Measurable proj := hrm.comp (measurable_snd.comp measurable_fst)
  have hQS : ∀ᵐ c ∂S, Q (proj c) := by
    have h : ∀ᵐ c ∂S, Q (restrictField E (Dec c).1.2) :=
      ae_of_ae_map (p := fun x : ExitPair D × ExitPair U => Q (restrictField E x.1.2))
        hDec.aemeasurable (hSD.symm ▸ hQP)
    exact h
  have hQlaw := AeFactor.ae_map_of_ae hproj hQS
  have hlaw : S.map proj = (gffLaw D m₀).map (restrictField E) := by
    have e1 : proj ∘ Enc = (restrictField (U := D) E ∘ Prod.snd) ∘ Prod.fst := rfl
    rw [hSdef, Measure.map_map hproj hEnc, e1,
      ← Measure.map_map (hrm.comp measurable_snd) measurable_fst, hC1,
      ← Measure.map_map hrm measurable_snd, hsnd]
  rw [hlaw] at hQlaw
  -- change to the field of the larger window
  have hEc : (points E'').Nonempty := hne
  have h3 := N27_5.exit_pull_ac (N := N) (E := E) (E'' := E'') (E' := E') (g := τ) (β := β) (m := M)
    hN hM hne h1 h2 hE' hτd hτi hτm hβ
  have hEcl : closure (points E) ⊆ points E' := h1.2.trans hE''E'
  have h4 := proper_equiv_ref (U := D) (W := E') (V := E) hDp.1.2 hDp.2.2.2.2 hED h1.1 hEcl
    (hne.mono hE''E')
  have hψm : Measurable (pullAdd E τ β : Fld N → Fld E) :=
    N27_1.measurable_pullAdd_fixed (hτd.mono hEE') (hτi.mono hEE') (hτm.mono_left hEE')
      ((continuousOn_of_harmonic hβ).mono hEE')
  exact ae_of_ae_map (p := Q) hψm.aemeasurable ((h3.trans h4.2).ae_le hQlaw)

#print axioms ray_transport_core

end IGBlueprint.Lib.N79_1
