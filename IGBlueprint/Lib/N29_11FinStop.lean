import IGBlueprint.Lib.N29_11FinSide
import IGBlueprint.Lib.N28_4FinTwin

/-!
# Node 29.11: stopped traces and local fields

`Few z w c c'`: at most one crossing for stopped rays with traces `c`, `c'`. It holds for the
stopped traces of two rays which cross at most once (`few_of_full`). `stop_facts`: a time of a fine
ray in any window is seen by one of countably many stopped traces. `ae_local`: a property of the
plane field in a window, up to constants, passes to every proper field (25.2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_11Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin
  IGBlueprint.Lib.N22_1Fin

/-! ### Stopped rays -/

/-- A ray stopped at `T` whose trace is `c`. -/
structure Stp (e : PlaneRay) (T : ℝ) (c : Curve) : Prop where
  geo : e.geometricTo T
  arc : ∀ s < T, LocArc e.η s
  pre : e.prefixTo T = c

/-- At most one crossing before the stopping times. -/
def Few (z w : ℂ) (c c' : Curve) : Prop := ∀ e T e' T', Stp e T c → Stp e' T' c' →
  {q : ℝ × ℝ | q.1 < T ∧ q.2 < T' ∧ XP (pos e z) (pos e' w) q.1 q.2}.Subsingleton

theorem Stp.iso {e e' : PlaneRay} {T T' : ℝ} {c : Curve} (h : Stp e T c) (h' : Stp e' T' c)
    (z : ℂ) : ∃ g : Iic T ≃o Iic T', ∀ s (hs : s < T),
      Germ (pos e z) (pos e' z) s (g ⟨s, hs.le⟩) := by
  obtain ⟨g, hg⟩ := iso_of_prefix h.geo h'.geo h.arc h'.arc (h.pre.trans h'.pre.symm)
  exact ⟨g, fun s hs => (germ_of_iso g hg ⟨s, hs.le⟩ hs).add z⟩

theorem few_of_full {z w : ℂ} {e e' : PlaneRay} {T T' : ℝ} {c c' : Curve} (h : Stp e T c)
    (h' : Stp e' T' c')
    (hf : {q : ℝ × ℝ | XP (pos e z) (pos e' w) q.1 q.2}.Subsingleton) : Few z w c c' := by
  rintro d S d' S' hd hd' ⟨s, t⟩ ⟨h1, h2, h3⟩ ⟨s', t'⟩ ⟨h1', h2', h3'⟩
  obtain ⟨g, hg⟩ := hd.iso h z
  obtain ⟨g', hg'⟩ := hd'.iso h' w
  have h5 : XP (pos e z) (pos e' w) (g ⟨s, h1.le⟩) (g' ⟨t, h2.le⟩) := XP.germ (hg s h1) (hg' t h2) h3
  have h6 : XP (pos e z) (pos e' w) (g ⟨s', h1'.le⟩) (g' ⟨t', h2'.le⟩) :=
    XP.germ (hg s' h1') (hg' t' h2') h3'
  have h4 := @hf (_, _) h5 (_, _) h6
  clear h5 h6
  obtain ⟨h5, h6⟩ := Prod.mk.inj h4
  have h7 := congrArg Subtype.val (g.injective (Subtype.ext h5))
  have h8 := congrArg Subtype.val (g'.injective (Subtype.ext h6))
  exact Prod.ext h7 h8

theorem stp_of_nice {e : PlaneRay} (h : Nice e) (V : Window) :
    Stp e (e.exitTime V) (e.exitPath V) :=
  ⟨gen_geo h _, fun s _ => LocArc.shiftBy ((h.ridge 0).arc s) 0 (Eventually.of_forall fun q => by
    simp [pos]), rfl⟩
where
  gen_geo {e : PlaneRay} (h : Nice e) : ∀ T, e.geometricTo T := fun T => (h.full.can.2 T).1

theorem germ_of_eq {x y : ℝ → ℂ} {s : ℝ} (h : ∀ᶠ r in 𝓝 s, y r = x r) : Germ x y s s := by
  obtain ⟨ε, hε, hN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
  rw [Real.closedBall_eq_Icc] at hN
  exact ⟨ε, hε, id, rfl, continuousOn_id, fun a _ b _ h => h, fun r hr => hN hr⟩

/-- **A live time is seen by a stopped trace of the countable family.** -/
theorem stop_facts {p : Seed} {V : Window} {γ : Ray} (hrg : Rg p V γ) (hfi : Fine V γ) {v : ℝ}
    (hv : v ∈ N25_6Fin.Alive V γ) (hloc : ∀ s ∈ N25_6Fin.Alive V γ,
      LocArc (N25_6Fin.posAt V γ) s) :
    ∃ a b, Pr (cw a) (cw b) ∧ insideCompactly (cw b) V ∧ ∃ T, v < T ∧
      Stp (Ray.stop V (cw a) γ) T ((Ray.stop V (cw a) γ).exitPath (cw a)) ∧
      ∀ q ≤ T, (Ray.stop V (cw a) γ).η q = N25_6Fin.posAt V γ q := by
  obtain ⟨n, hvn, -, hpos⟩ := hfi.at_live hv
  have hKO : (γ n).trace v ⊆ points V := by
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    · have h1 := (hrg.adm n).tendsto
      exact subset_closure.trans (hrg.ex.1 n).1.2.2.2 (hrg.ex.1 n).1.1
    · exact hfi.walks.inside n q (le_trans hq hvn)
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_cw ((hrg.adm n).compact_trace v)
    (connected_trace (hrg.adm n).tendsto (hrg.adm n).continuous_η v) V.isOpen hKO
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_cw (compact_cw a) ha2.closure V.isOpen ha3
  have h0a : (0 : ℂ) ∈ points (cw a) := ha1 (mem_insert _ _)
  have hPr : Pr (cw a) (cw b) := ⟨h0a, ha2, hb2, ⟨compact_cw a, hb1⟩, compact_cw b⟩
  have haV : insideCompactly (cw a) V := ⟨compact_cw a, ha3⟩
  refine ⟨a, b, hPr, ⟨compact_cw b, hb3⟩, ?_⟩
  obtain ⟨N, hN⟩ := exists_level hrg.ex haV
  have hadm := hrg.adm_stop h0a haV
  set e1 := Ray.stop V (cw a) γ with he1
  have hstop : e1 = (γ N).exitRay (cw a) := hrg.stop_eq h0a haV (subset_closure.trans hN)
  have hNl := (hrg.adm N).leaves
  have hNout : (γ N).η ((γ N).exitTime (exhauster V N)) ∉ points (cw a) :=
    fun h1 => hNl.1 (hN (subset_closure h1))
  have hNW : Leaves (cw a) (γ N) :=
    leaves_of h0a (hrg.adm N).tendsto (hrg.adm N).continuous_η ⟨_, hNout⟩
  set T := (γ N).exitTime (cw a) with hT
  have hTe : T ≤ Ray.endTime V γ N := exitTime_le h0a (hrg.adm N).tendsto hNout
  have hT1 : e1.exitTime (cw a) = T := by
    rw [hstop]; exact exitTime_congr (SamePast.absolute (γ N) _) hNW le_rfl
  have heη : ∀ q ≤ T, e1.η q = N25_6Fin.posAt V γ q := fun q hq => by
    rw [(hfi.walks.read (hq.trans hTe)).2, hstop]
    show (γ N).η (min T q) = _
    rw [min_eq_right hq]
  have hvT : v < T := by
    by_contra hcon
    have h1 : N25_6Fin.posAt V γ T ∈ points (cw a) := by
      rw [hpos T (not_lt.1 hcon)]
      exact ha1 (mem_insert_of_mem _ ⟨T, not_lt.1 hcon, rfl⟩)
    rw [(hfi.walks.read hTe).2] at h1
    exact hNW.1 h1
  refine ⟨T, hvT, ⟨?_, fun q hq => ?_, ?_⟩, heη⟩
  · have := hadm.geometricTo_le le_rfl
    rwa [hT1] at this
  · refine LocArc.shiftBy (hloc q ⟨N, hq.le.trans hTe⟩) 0 ?_
    filter_upwards [Iio_mem_nhds hq] with q' hq'
    rw [heη q' (le_of_lt hq'), add_zero]
  · show e1.prefixTo T = e1.prefixTo (e1.exitTime (cw a))
    rw [hT1]

/-! ### Local fields -/

/-- An almost sure property passes to an image law on a standard Borel space, measurable or not. -/
theorem ae_map_of_ae {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {Φ : X → Y} (hΦ : Measurable Φ)
    {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (Φ x)) : ∀ᵐ y ∂μ.map Φ, p y := by
  let _ := upgradeStandardBorel Y
  set N := toMeasurable μ {x | ¬ p (Φ x)}
  have hN : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hA : AnalyticSet (Φ '' Nᶜ) := hNm.compl.analyticSet_image hΦ
  have hAn : NullMeasurableSet (Φ '' Nᶜ)ᶜ (μ.map Φ) :=
    (QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hA (μ.map Φ)).compl
  have h0 : (μ.map Φ) (Φ '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hΦ.aemeasurable hAn]
    refine measure_mono_null (fun x hx => ?_) hN
    by_contra hx'
    exact hx ⟨x, hx', rfl⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
  have hy' : y ∈ Φ '' Nᶜ := by simpa using hy
  obtain ⟨x, hx, rfl⟩ := hy'
  by_contra hp
  exact hx (subset_toMeasurable _ _ hp)

variable {k : ℝ}

/-- The field in a window up to the period. -/
def pf (k : ℝ) {U : Window} (O : Window) (h : Fld U) : Fld O := (Gauge.turns (sd k).r).localize O h

/-- **Transfer.** An almost sure property of the plane field in `O` holds for every proper field. -/
theorem ae_local (hk : flowing k) {U O : Window} {m : ℂ → ℝ} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hO : insideCompactly O U) (hne : (points O).Nonempty)
    {p : Fld O → Prop} (hp : ∀ᵐ h ∂plaw (sd k), p (pf k O h)) :
    ∀ᵐ h ∂gffLaw U m, p (pf k O h) := by
  have hr := N21_2.seed_r_pos (good hk)
  have hs1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hs2 : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have := isProb_plaw (good hk)
  have hmeas : ∀ {W : Window}, O ≤ W → Measurable (pf k O : Fld W → Fld O) := fun h =>
    (N25_2Pin.measurable_pin hne (g := .turns (sd k).r) hr).comp (N2_3R.measurable_restrictField h)
  have h1 := ae_map_of_ae (hmeas le_top) hp
  have h2 : (plaw (sd k)).map (pf k O) = (Gauge.turns (sd k).r).planeLaw O := by
    rw [plaw, N28_3.plane_background_law (good hk),
      Measure.map_map (hmeas le_top) (N21_2.measurable_rep hr)]
    rfl
  rw [h2] at h1
  have h3 := (N25_2.clause_one (g := .turns (sd k).r) hr hU hm hO).1.ae_le h1
  exact ae_of_ae_map (hmeas (subset_closure.trans hO.2)).aemeasurable h3

/-- The moved local field, up to the period. -/
def rd (k : ℝ) {O : Window} (W : Window) (z : ℂ) (c : ℝ) (H : Fld O) : ModField W (sd k).r :=
  reduceField (sd k).r (moveField W z c H)

theorem move_restrict {U V O W : Window} {z : ℂ} {c : ℝ} (hOU : O ≤ U) (hWV : W ≤ V)
    (hV : ∀ w ∈ points V, w + z ∈ points U) (hW : ∀ w ∈ points W, w + z ∈ points O) (h : Fld U) :
    moveField W z c (restrictField O h) = restrictField W (moveField V z c h) := by
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply hW, N25_2.restrictField_eq hOU, InteractingSLE.GFF.restrictDist_apply,
    N25_2.restrictField_eq hWV, InteractingSLE.GFF.restrictDist_apply, moveField_apply hV]
  have e2 : InteractingSLE.GFF.testIncl O U (bk z hW φ) =
      bk z hV (InteractingSLE.GFF.testIncl W V φ) := by
    ext v
    rw [bk_apply]
    refine (congrFun (InteractingSLE.GFF.coe_testIncl hOU (bk z hW φ)) v).trans ?_
    exact (congrFun (InteractingSLE.GFF.coe_testIncl hWV φ) (v - z)).symm
  have e3 : mass (InteractingSLE.GFF.testIncl W V φ) = mass φ := by
    unfold mass
    exact integral_congr_ae (ae_of_all _ fun v =>
      congrFun (InteractingSLE.GFF.coe_testIncl hWV φ) v)
  rw [e2, e3]

theorem rd_pf (hk : flowing k) {U V O W : Window} {z : ℂ} {c : ℝ} (hne : (points O).Nonempty)
    (hOU : O ≤ U) (hWV : W ≤ V) (hV : ∀ w ∈ points V, w + z ∈ points U)
    (hW : ∀ w ∈ points W, w + z ∈ points O) (h : Fld U) :
    rd k W z c (pf k O h) = reduceField (sd k).r (restrictField W (moveField V z c h)) := by
  have hr := N21_2.seed_r_pos (good hk)
  have : Fact (points O).Nonempty := ⟨hne⟩
  obtain ⟨j, hj⟩ : fieldCongr (sd k).r (restrictField O h) (pf k O h) := by
    have h1 : pf k O h = _ := N21_2Fin.rep_reduce hr (restrictField O h)
    rw [h1]; exact N21_2Fin.canon_rel _ _
  rw [hj, ← move_restrict (c := c) hOU hWV hV hW h]
  unfold rd
  rw [← reduce_shift_int (sd k).r (moveField W z c (restrictField O h)) j]
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, moveField_apply hW, moveField_apply hW, N25_2Pin.shift_apply, mass_bk]
  ring

end IGBlueprint.Lib.N29_11Fin
