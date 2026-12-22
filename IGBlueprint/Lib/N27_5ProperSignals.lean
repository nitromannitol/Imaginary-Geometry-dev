import IGBlueprint.S22
import IGBlueprint.S23
import IGBlueprint.Lib.N27_5SignalsDefs
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N25_6Clock
import IGBlueprint.Lib.N25_6MaxOrdinary
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N25_2Pin

/-! 27.5: an ordinary pair on a proper domain shines, given the exit light property. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 InteractingSLE.GFF LQGMetric

/-- Centring a field at a point of a proper domain and reading it back on a smaller window
adds only the constant. -/
theorem moveField_readback {U D : Window} (hU : U ≠ ⊤) (hDU : D ≤ U) (z : ℂ) (c : ℝ)
    (h : Fld U) :
    moveField D (-z) 0 (moveField (around U z) z c h) = shift (restrictField D h) c := by
  have hV : points (around U z) = {w | w + z ∈ points U} := by
    unfold around
    rw [if_neg hU]
    exact (U.isOpen.preimage (continuous_add_const z)).interior_eq
  have hfm : MapsTo (fun w : ℂ => w + z) (points (around U z)) (points U) := fun w hw => by
    rw [hV] at hw
    exact hw
  have hgm : MapsTo (fun w : ℂ => w + -z) (points D) (points (around U z)) := fun w hw => by
    rw [hV]
    show w + -z + z ∈ points U
    rw [neg_add_cancel_right]
    exact hDU hw
  have hcomp := N4_6FieldCompose.pullAdd_comp (U := U) (V := around U z) (W := D)
    (f := fun w => w + z) (g := fun w => w + -z) (a := fun _ => c) (b := fun _ => 0)
    (differentiable_id.add_const z).differentiableOn (add_left_injective z).injOn hfm
    continuousOn_const (differentiable_id.add_const (-z)).differentiableOn
    (add_left_injective (-z)).injOn hgm continuousOn_const h
  have e1 : ((fun w : ℂ => w + z) ∘ fun w => w + -z) = id := by
    funext w
    simp
  have e2 : (fun _ : ℂ => c + (0 : ℝ)) = fun _ => c := by
    funext w
    rw [add_zero]
  rw [e1, e2] at hcomp
  unfold moveField
  rw [hcomp]
  obtain ⟨P, hP1, hP2, -, hP4⟩ := N4_6FieldCompose.pullAdd_rule (U := U) (V := D)
    (f := id) (b := fun _ => c) differentiableOn_id (Set.injOn_id _)
    (fun w hw => hDU hw) continuousOn_const
  refine N25_2Pin.fld_ext fun φ => ?_
  have hPφ : P φ = testIncl D U φ := by
    apply DFunLike.ext
    intro w
    rw [coe_testIncl hDU]
    by_cases hw : w ∈ points D
    · have := hP4 φ w hw
      simpa using this
    · have h1 : (P φ : ℂ → ℝ) w = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hc
        exact hw (by simpa using hP1 φ hc)
      have h2 : (φ : ℂ → ℝ) w = 0 :=
        image_eq_zero_of_notMem_tsupport fun hc => hw (φ.tsupport_subset hc)
      rw [h1, h2]
  have hci : LocallyIntegrableOn (fun _ : ℂ => c) (points D) := locallyIntegrableOn_const c
  unfold shift
  rw [hP2 h φ, hPφ, ContinuousLinearMap.add_apply, N25_2.regular_apply hci,
    restrictField_eq hDU, restrictDist_apply]

/-- A constant shift may be applied in two steps. -/
theorem shift_two_steps {D : Window} (g : Fld D) {f : ℂ → ℝ}
    (c r : ℝ) :
    shift (g + regular D f) (c + r) = shift (shift g c + regular D f) r := by
  have hc : ∀ a : ℝ, LocallyIntegrableOn (fun _ : ℂ => a) (points D) :=
    fun a => locallyIntegrableOn_const a
  have e : regular D (fun _ => c + r) = regular D (fun _ => c) + regular D (fun _ => r) := by
    refine N25_2Pin.fld_ext fun φ => ?_
    rw [ContinuousLinearMap.add_apply, N25_2.regular_apply (hc _), N25_2.regular_apply (hc _),
      N25_2.regular_apply (hc _), ← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      ring
    · exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
    · exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul r
  unfold shift
  rw [e]
  abel

/-- A compact part of a proper domain lies in all late members of an exhaustion. -/
theorem exhaust_contains {U : Window} {V : ℕ → Window} (hE : Exhausts U V) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ points U) : ∃ n, ∀ i, n ≤ i → K ⊆ points (V i) := by
  have hmono : Monotone fun i => points (V i) := monotone_nat_of_le_succ fun i z hz =>
    (hE.1 i).2.2 (subset_closure hz)
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun i => points (V i)) (fun i => (V i).isOpen)
    (by rw [hE.2]; exact hKU) hmono.directed_le
  exact ⟨n, fun i hi => hn.trans (hmono hi)⟩

/-- A fresh time of a lifted ray is a clear time of the underlying planar ray. -/
theorem clearTime_of_isolated {e : PlaneRay} {a : Passage} {z : ℂ} {s T : ℝ}
    (hpos : ∀ t ≤ T, a.pos t = e.η t + z) (hne : ∀ t ≤ T, e.η t ≠ 0)
    (hlive : ∀ t ≤ T, t ∈ a.I) {d : ℝ} (hd : 0 < d) (hsT : s + d ≤ T)
    (hcont : ContinuousOn a.pos (Icc (s - d) (s + d)))
    (hinj : InjOn a.pos (Icc (s - d) (s + d)))
    (hiso : ∀ N ∈ 𝓝 s, a.pos s ∉ closure (a.pos '' ((a.I ∩ Iic s) \ N))) :
    ClearTime e s T := by
  have hN : Ioo (s - d) (s + d) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have h1 := hiso _ hN
  rw [Metric.mem_closure_iff] at h1
  push Not at h1
  obtain ⟨ε, hε, hfar⟩ := h1
  have hsI : Icc (s - d) (s + d) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt hsI) ε hε
  set η := min (δ / 2) (d / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηd : η ≤ d / 2 := min_le_right _ _
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hsub : Icc (s - η) (s + η) ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hval : ∀ t ≤ T, e.η t = a.pos t - z := fun t ht => by
    rw [hpos t ht, add_sub_cancel_right]
  refine ⟨s - η, s + η, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro u hu v hv huv
    have huT : u ≤ T := by linarith [hu.2]
    have hvT : v ≤ T := by linarith [hv.2]
    apply hinj (hsub hu) (hsub hv)
    rw [hpos u huT, hpos v hvT, huv]
  · rw [Set.disjoint_left]
    rintro w ⟨u, hu, rfl⟩ hw
    have huT : u ≤ T := by linarith [hu.2]
    rcases hw with h0 | ⟨t, ht, htu⟩
    · exact hne u huT h0
    have htle : t ≤ s - η := ht
    have htT : t ≤ T := by linarith
    have hpt : a.pos t = a.pos u := by rw [hpos t htT, hpos u huT, htu]
    have huI : u ∈ Icc (s - η) (s + η) := ⟨hu.1.le, hu.2⟩
    by_cases h : s - d < t
    · have htI : t ∈ Icc (s - d) (s + d) := ⟨h.le, by linarith⟩
      have := hinj htI (hsub huI) hpt
      linarith [hu.1]
    · have hmem : a.pos t ∈ a.pos '' ((a.I ∩ Iic s) \ Ioo (s - d) (s + d)) :=
        ⟨t, ⟨⟨hlive t htT, show t ≤ s by linarith⟩, fun hc => h hc.1⟩, rfl⟩
      have hdist : dist u s < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      have := hfar _ hmem
      rw [hpt, dist_comm] at this
      exact absurd (hclose hdist) (not_lt.2 this)

/-- **27.5**, proper domains. -/
theorem properSignals {k : ℝ} {R : Test} (hk : flowing k) (he : ExitLight k R)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (O : Window) (a : View Ω)
    (ha : a.valid P k O) (hu : a.b.U ≠ ⊤) : Signals R P O a := by
  obtain ⟨hpg, hpq, hfit, -, hsample, hOU, hOl⟩ := ha
  intro D hD hDO
  obtain ⟨hzU, -, hlaw⟩ := hsample
  dsimp only at hlaw
  rw [if_neg hu] at hlaw
  set z := a.l.z with hz
  set c := a.θ * a.p.σ with hc
  set V := around a.b.U z with hVdef
  set m' : ℂ → ℝ := fun w => a.b.m (w + z) + c with hm'
  have hm : properData V m' :=
    IGBlueprint.Lib.N25_1.properData_around hfit.1 hfit.2.1 hu hzU c
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hEx : Exhausts V (exhauster V) := N27_1.exhausts_exhauster h22 hpg hm
  have hMax := N27_1.maximal_spec h22 hpg hm
  set J := maximal a.p V m' with hJ
  have hspec : ∀ i, ExitPrescription a.p m' (exhauster V i)
      (exitJoint a.p m' (exhauster V i) V) :=
    fun i => N27_1.exitJoint_spec h22 hpg hm (hEx.1 i).1
  have hq : a.p.q < 4 := by rw [hpq]; exact hk.2
  have hord := N25_6.maximal_ordinary_levels hEx hMax
    (fun W hW => (IGBlueprint.n23_1 a.p hpg hq).2.1 V W m' hm hW)
  have hadm : ∀ᵐ y ∂J, ∀ i, (y.1 i).admissibleTo (Ray.endTime V y.1 i) := by
    rw [ae_all_iff]
    intro i
    have h1 := hMax.2.2 i
    have h2 := (hspec i).2.1
    rw [← h1.2] at h2
    exact (ae_of_ae_map h1.1 h2).mono fun y hy => hy.2.1
  -- geometry of the disk
  have hDOs : points D ⊆ points O := fun w hw => hDO.2 (subset_closure hw)
  have hDle : D ≤ O := fun w hw => hDOs hw
  have hzO : z ∉ points O := fun h => by
    have := hOl.2 z h
    rw [sub_self] at this
    exact Complex.exp_ne_zero _ this
  have hzD : z ∉ closure (points D) := fun h => hzO (hDO.2 h)
  have hDtop : D ≠ ⊤ := fun h => hzD (subset_closure (by rw [h]; exact mem_univ z))
  have haround : points (around D z) = {w | w + z ∈ points D} := by
    unfold around
    rw [if_neg hDtop]
    exact (D.isOpen.preimage (continuous_add_const z)).interior_eq
  set K : Set ℂ := (Homeomorph.addRight z) ⁻¹' closure (points D) with hKdef
  have hKc : IsCompact K := (Homeomorph.addRight z).isCompact_preimage.2 hDO.1
  have hKV : K ⊆ points V := by
    intro w hw
    have hw' : w + z ∈ points a.b.U := hOU (hDO.2 hw)
    have hV : points V = {w | w + z ∈ points a.b.U} := by
      rw [hVdef]
      unfold around
      rw [if_neg hu]
      exact (a.b.U.isOpen.preimage (continuous_add_const z)).interior_eq
    rw [hV]
    exact hw'
  have hclK : closure (points (around D z)) ⊆ K := by
    refine closure_minimal (fun w hw => ?_) (hKc.isClosed)
    rw [haround] at hw
    exact subset_closure hw
  obtain ⟨n0, hn0⟩ := exhaust_contains hEx hKc hKV
  have hin : ∀ i, n0 ≤ i → insideCompactly (around D z) (exhauster V i) := fun i hi =>
    ⟨hKc.of_isClosed_subset isClosed_closure hclK, hclK.trans (hn0 i hi)⟩
  have hOlD : a.l.«over» D :=
    ⟨hOl.1.mono hDOs, fun w hw => hOl.2 w (hDOs hw)⟩
  have hlight : ∀ᵐ y ∂J, ∀ i, n0 ≤ i → ∀ (j : ℤ) (s : ℝ),
      ClearTime (y.1 i) s ((y.1 i).exitTime (exhauster V i)) →
      (y.1 i).η s + z ∈ points D →
      a.l.log ((y.1 i).η s + z) = deck j ((y.1 i).tipLog s) →
      ∃ a' b' : ℚ, (a' : ℝ) < s ∧ s < (b' : ℝ) ∧
        (b' : ℝ) < (y.1 i).exitTime (exhauster V i) ∧
        let v := fun t => (y.1 i).η t + z
        MapsTo v (Icc (a' : ℝ) (b' : ℝ)) (points D) ∧
        InjOn v (Icc (a' : ℝ) (b' : ℝ)) ∧
        AreaHit R (shift (moveField D (-z) 0 y.2 + regular D (a.l.insertion a.p))
          ((j : ℝ) * a.p.r)) (Curve.ofFun fun t => pt (v (a' + ((b' : ℝ) - a') * t))) := by
    rw [ae_all_iff]
    intro i
    by_cases hi : n0 ≤ i
    · have h1 := hMax.2.2 i
      have h2 := he a.p V (exhauster V i) m' hpg hpq hm (hEx.1 i).1 a.l D hD (hin i hi)
        hOlD hzD
      rw [← h1.2] at h2
      exact (ae_of_ae_map h1.1 h2).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h => absurd h hi
  have hall : ∀ᵐ x ∂P,
      (Ray.consistent (exhauster V) (a.γ x) ∧
        ∀ n, (a.γ x n).ordinaryTo (Ray.endTime V (a.γ x) n)) ∧
      (∀ i, (a.γ x i).admissibleTo (Ray.endTime V (a.γ x) i)) ∧
      ∀ i, n0 ≤ i → ∀ (j : ℤ) (s : ℝ),
        ClearTime (a.γ x i) s ((a.γ x i).exitTime (exhauster V i)) →
        (a.γ x i).η s + z ∈ points D →
        a.l.log ((a.γ x i).η s + z) = deck j ((a.γ x i).tipLog s) →
        ∃ a' b' : ℚ, (a' : ℝ) < s ∧ s < (b' : ℝ) ∧
          (b' : ℝ) < (a.γ x i).exitTime (exhauster V i) ∧
          let v := fun t => (a.γ x i).η t + z
          MapsTo v (Icc (a' : ℝ) (b' : ℝ)) (points D) ∧
          InjOn v (Icc (a' : ℝ) (b' : ℝ)) ∧
          AreaHit R (shift (moveField D (-z) 0 (moveField V z c (a.h x)) +
              regular D (a.l.insertion a.p)) ((j : ℝ) * a.p.r))
            (Curve.ofFun fun t => pt (v (a' + ((b' : ℝ) - a') * t))) := by
    have h := hord.and (hadm.and hlight)
    rw [← hlaw.2] at h
    exact ae_of_ae_map hlaw.1 h
  refine hall.mono fun x hx m s hfresh hposD hmark => ?_
  obtain ⟨⟨hcons, hordx⟩, hadmx, hlightx⟩ := hx
  set γ := a.γ x with hγ
  set line := a.line x m with hline
  obtain ⟨⟨d, hd, hdI, hcont, hinj, -⟩, -, hiso⟩ := hfresh
  have hmono : ∀ i j, i ≤ j → Ray.endTime V γ i ≤ Ray.endTime V γ j := fun i j hij =>
    (N25_6.ordered_absolute_record hEx hcons hadmx hij).1
  have hsd : Ray.live V γ (s + d) := hdI (show s + d ∈ Icc (s - d) (s + d) from
    ⟨by linarith, le_rfl⟩)
  obtain ⟨n, hn⟩ := hsd
  set i := max n n0 with hi
  set e := γ i with hedef
  set T := Ray.endTime V γ i with hT
  have hsT : s + d ≤ T := hn.trans (hmono n i (le_max_left _ _))
  have hclock : ∀ t ≤ T, Ray.atClock V γ t = e.absolute t := by
    intro t ht
    have hne : {n | t ≤ Ray.endTime V γ n}.Nonempty := ⟨i, ht⟩
    set n1 := sInf {n | t ≤ Ray.endTime V γ n} with hn1
    have h1 : t ≤ Ray.endTime V γ n1 := Nat.sInf_mem hne
    have h2 : n1 ≤ i := Nat.sInf_le ht
    exact (N25_6.ordered_absolute_record hEx hcons hadmx h2).2 t h1
  have hgeo := (hadmx i).1
  have hne : ∀ t ≤ T, e.η t ≠ 0 := fun t ht => ((hordx i).2.2 t ht).1
  have htip : ∀ t ≤ T, Ray.logPath V γ t = e.tipLog t := by
    intro t ht
    unfold Ray.logPath
    rw [hclock t ht]
    exact N29_1.tipLog_absolute le_rfl
  have heta : ∀ t ≤ T, (Ray.atClock V γ t).η t = e.η t := by
    intro t ht
    rw [hclock t ht]
    show e.η (min t t) = e.η t
    rw [min_self]
  have hpos : ∀ t ≤ T, line.pos t = e.η t + z := by
    intro t ht
    have h1 : line.pos t = Complex.exp (deck m (Ray.logPath V γ t)) + z := rfl
    rw [h1, htip t ht, N29_1.exp_deck,
      N29_1.exp_tipLog ((hgeo.2.2.2 t ht).2.1) (hne t ht)]
  have hlive : ∀ t ≤ T, t ∈ line.I := fun t ht => ⟨i, ht⟩
  have hclear : ClearTime e s T :=
    clearTime_of_isolated hpos hne hlive hd hsT hcont hinj hiso
  have hsle : s ≤ T := by linarith
  have hD' : e.η s + z ∈ points D := by rw [← hpos s hsle]; exact hposD
  have hmark' : a.l.log (e.η s + z) = deck m (e.tipLog s) := by
    have h1 : a.l.log ((Ray.atClock V γ s).η s + z) = deck m (Ray.logPath V γ s) := hmark
    rw [heta s hsle, htip s hsle] at h1
    exact h1
  obtain ⟨a', b', has, hsb, hbT, hmaps, hvinj, harea⟩ :=
    hlightx i (le_max_right _ _) m s hclear hD' hmark'
  have hbT' : (b' : ℝ) < T := hbT
  have heq : EqOn line.pos (fun t => e.η t + z) (Icc (a' : ℝ) b') := fun t ht =>
    hpos t (ht.2.trans hbT'.le)
  refine ⟨a', b', has, hsb, fun t ht => hlive t (ht.2.trans hbT'.le),
    hmaps.congr heq.symm, hvinj.congr heq.symm, ?_⟩
  have hab : (a' : ℝ) ≤ b' := by linarith
  have hpiece : line.piece a' b' = Curve.ofFun fun t =>
      pt (e.η (a' + ((b' : ℝ) - a') * t) + z) := by
    refine N27_1.CurveSplit.ofFun_congr_I fun u => ?_
    have hu : (a' : ℝ) + ((b' : ℝ) - a') * (u : ℝ) ≤ T := by
      have h1 : ((b' : ℝ) - a') * (u : ℝ) ≤ ((b' : ℝ) - a') * 1 :=
        mul_le_mul_of_nonneg_left u.2.2 (by linarith)
      linarith
    exact congrArg pt (hpos _ hu)
  have hins : LocallyIntegrableOn (a.l.insertion a.p) (points O) := by
    have h1 : ContinuousOn a.l.log (points O) := hOl.1.continuousOn
    have h2 : ContinuousOn (a.l.insertion a.p) (points O) :=
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).sub
        (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))
    exact h2.locallyIntegrableOn O.isOpen.measurableSet
  have hread : restrictField D (a.read O x) =
      restrictField D (a.h x) + regular D (a.l.insertion a.p) := by
    show restrictField D (restrictField O (a.h x) + regular O (a.l.insertion a.p)) = _
    rw [N4_1.restrictField_add hDle, N21_2.restrictField_trans hDle hOU,
      N4_1.restrictField_regular hDle hins]
  have hoff : -line.offset = c + (m : ℝ) * a.p.r := by
    have h1 : line.offset = -a.θ * a.p.σ - (m : ℝ) * a.p.r := rfl
    rw [h1, hc]
    ring
  rw [hpiece, hread, hoff, shift_two_steps,
    ← moveField_readback hu (hDle.trans hOU) z c]
  exact harea

end IGBlueprint.Lib.N27_5
