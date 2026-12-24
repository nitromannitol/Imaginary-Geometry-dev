import IGBlueprint.TipGraphs
import IGBlueprint.Capacity
import IGBlueprint.Lib.PrintedP4UnionLaw
import IGBlueprint.Lib.PrintedP4LineLocal
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N43_1FinGr
import IGBlueprint.Lib.N27_1FinDsB
import IGBlueprint.Lib.N30_4Fin
import IGBlueprint.Lib.N30_4FinRel
import IGBlueprint.Lib.N30_4FinCur

/-!
# The interior line at its free tip, when a boundary line is in the record

Record: a boundary flow line of angle `φ` stopped at `σ` and an interior flow line of angle `θ`
stopped at `τ`, both of one field `h` in the upper half plane, in an adapted order. At a tip which is
off the stopped boundary line, the interior line starts as the flow line of the field read in the cap
chart at the tip (`union_free_tip_germ`).

The field far from a small ball at the tip is replaced by a function of the part of the ray before it
and, through `LineLocal.linePast_of_farField`, of the stopped boundary line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω]

/-- The closed trace of the boundary line up to `σ`. -/
def lineSeen (η : Ω → ℝ≥0 → ℂ) (σ : Ω → ℝ≥0∞) (ω : Ω) : Set ℂ :=
  closure (η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ ω})

/-- The closed trace of the interior line up to ray time `τ`. -/
def raySeen (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (τ : Ω → ℝ) (ω : Ω) : Set ℂ :=
  let A := Passage.ray hWin z (γ ω) k θ
  closure (A.pos '' (A.I ∩ Iic (τ ω)))

/-- The interior line `γ` from `z` leaves its position at time `s` as the flow line of `h`, read in
the cap charts at that point: the cap domains lie in `Z` and the line stays off `T` meanwhile. -/
def tipGerm (z : ℂ) (γ : Ray) (k θ : ℝ) (h : HField) (T Z : Set ℂ) (s : ℝ) : Prop :=
  let V := around hWin z
  let p : Seed := .flow k 0 0
  let e := Ray.atClock V γ s
  let A := Passage.ray hWin z γ k θ
  ∀ᶠ j : ℕ in atTop,
    let R := (1/2 : ℝ)^j
    let o := e.tipChart p s R
    let a := e.capField p s R z θ h
    o.valid ∧ o.unforced ∧ o.calibration p.q p.b p.C = 0 ∧
    (∀ w ∈ halfDisk (2*R), e.capMap p s R w + z ∈ Z) ∧
    ∃ t > s, (∀ v ∈ Icc s t, v ∈ A.I ∧ A.pos v ∉ T) ∧
      let β := (Ray.atClock V γ t).inward s
      o.time β = (t-s).toNNReal ∧
      o.cut β = capGraph p.q (o.word, R, ⟨hCap (2*R), a⟩)

/-- `B` stays in `Z` until some time, and from that time runs along the curve `c`. -/
def joinedBy (B : Passage) (Z : Set ℂ) (c : Curve) : Prop :=
  ∃ s u : ℝ, s < u ∧ Icc s u ⊆ B.I ∧ (∀ v ∈ B.I, v ≤ s → B.pos v ∈ Z) ∧ B.piece s u = c

/-- The piece of the boundary line between the times `a` and `b`. -/
def linePiece (η : ℝ≥0 → ℂ) (a b : ℝ≥0) : Curve :=
  Curve.ofFun fun u => pt (η ((a : ℝ) + ((b : ℝ) - a) * u).toNNReal)

namespace UnionFree

open IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinJoi
  IGBlueprint.Lib.N30_2FinA1 IGBlueprint.Lib.N30_4FinCur

/-! ### The logarithm of the tip -/

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The reciprocal exterior chart at a fixed capacity cut has a Borel readout on rays which are
regular at that cut. -/
theorem exists_measurable_recip_tip (s : ℝ) :
    ∃ F : PlaneRay → ℂ → ℂ, Measurable F ∧
      ∀ e : PlaneRay, N21_3.GoodRay e → e.atTip s → ∀ z ∈ D, F e z = N21_3.recipChart (e.inv s) z := by
  let grid (η : ℝ → ℂ) (n : ℕ) := N21_3.finNC fun i : Fin (n+1) => η (N21_3.tq s i)
  let hull (η : ℝ → ℂ) : TopologicalSpace.NonemptyCompacts ℂ := limUnder atTop (grid η)
  have hgrid (n : ℕ) : Measurable fun η : ℝ → ℂ => grid η n :=
    (N21_3.continuous_finNC _).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply (N21_3.tq s i))
  have hHullMeas : Measurable hull :=
    (StronglyMeasurable.limUnder fun n => (hgrid n).stronglyMeasurable).measurable
  have hex (z : ℂ) : ∃ ψ : TopologicalSpace.NonemptyCompacts ℂ → ℂ, Measurable ψ ∧
      ∀ K ∈ N21_3.chartSet s, z ∈ D → ψ K = N21_3.chartFn s z K := by
    by_cases hz : z ∈ D
    · obtain ⟨ψ, hm, he⟩ := N21_3.exists_measurable_chartFn s hz
      exact ⟨ψ, hm, fun K hK _ => he K hK⟩
    · exact ⟨fun _ => 0, measurable_const, fun _ _ h => (hz h).elim⟩
  choose ψ hm he using hex
  refine ⟨fun e z => ψ z (hull e.η), (Measurable.of_eval (fun z => (hm z).comp hHullMeas)).comp
    N20_0.measurable_planeη, fun e hgood hfin z hz => ?_⟩
  have hHull : (hull e.η : Set ℂ) = e.trace s := by
    have hclosed := N21_3.isClosed_trace e s hgood.2 hgood.1.continuousOn
    rw [show hull e.η = N21_3.hullNC e s from (N21_3.tendsto_gridNC hgood s).limUnder_eq,
      N21_3.coe_hullNC hgood s, hclosed.closure_eq]
  have hmem : hull e.η ∈ N21_3.chartSet s := by
    change (0 : ℂ) ∈ (hull e.η : Set ℂ) ∧
      reciprocalDisk (hull e.η : Set ℂ) s (exteriorInverse (hull e.η : Set ℂ) s)
    rw [hHull]
    exact ⟨N24_5Ray.zero_mem_trace e s, hfin.1⟩
  change ψ z (hull e.η) = _
  rw [he z (hull e.η) hmem hz, N21_3.chartFn, hHull]
  rfl

section

open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- The logarithm of the tip at capacity time `t` is a Borel function of a ray which is regular at
the tip. -/
theorem exists_measurable_tipLog_tip (t : ℝ) :
    ∃ M : PlaneRay → ℂ, Measurable M ∧
      ∀ e : PlaneRay, N21_3.GoodRay e → e.atTip t → e.η t ≠ 0 → M e = e.tipLog t := by
  obtain ⟨F, hF, hf⟩ := exists_measurable_recip_tip t
  let E := {e : PlaneRay // N21_3.GoodRay e ∧ e.atTip t}
  let B := fun (e : E) (z : ℂ) => diskB t (e.1.inv t) z
  have hB_value (z : D) : Measurable fun e : E => B e z := by
    by_cases h0 : (z : ℂ) = 0
    · simp [B, diskB, h0]
    · have he (e : E) : B e z = (Real.exp (-t) : ℂ) * (z : ℂ) * (F e.1 z)⁻¹ := by
        simp only [B, diskB, if_neg h0, hf e.1 e.2.1 e.2.2 z z.2]
        rw [show N21_3.recipChart (e.1.inv t) z = (localCoord (e.1.inv t) z)⁻¹ from
          N24_5Ray.recip_apply _ _, inv_inv]
      simp_rw [he]
      exact (((measurable_pi_apply (z : ℂ)).comp hF).comp measurable_subtype_coe).inv.const_mul _
  have hB : Measurable fun p : E × D => B p.1 p.2 := by
    have hm : Measurable (Function.uncurry fun (z : D) (e : E) => B e z) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun e => continuousOn_iff_continuous_domRestrict.1
          (diskB_diffOn e.2.2.1 (N24_5Ray.zero_mem_trace e.1 t)).continuousOn)
        hB_value
    exact hm.comp measurable_swap
  let ξ (e : E) := cis (-e.1.U t)
  have hξ (e : E) : ‖ξ e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hξm : Measurable ξ := N21_2.continuous_cis.measurable.comp
    (((N24_5.measurable_rayU t).comp measurable_subtype_coe).neg)
  let r := fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : r n ∈ Ico 0 1 := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    exact ⟨sub_nonneg.2 ((div_le_one hpos).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])),
      sub_lt_self _ (one_div_pos.2 hpos)⟩
  let z (n : ℕ) (e : E) : D := ⟨r n • ξ e, by
    change r n • ξ e ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr n).1, hξ, mul_one]
    exact (hr n).2⟩
  let K (e : E) := (t : ℂ) + limUnder atTop (fun n => normalizedLogRead (B e) (z n e))
    + e.1.U t * Complex.I
  have hK : Measurable K := by
    have hm (n : ℕ) : Measurable fun e : E => normalizedLogRead (B e) (z n e) :=
      measurable_normalizedLogRead_of_family hB ((hξm.const_smul (r n)).subtype_mk)
    have hlim : Measurable (fun e : E => limUnder (atTop : Filter ℕ)
        (fun n => normalizedLogRead (B e) (z n e))) :=
      (StronglyMeasurable.limUnder fun n : ℕ => (hm n).stronglyMeasurable).measurable
    exact (hlim.const_add _).add ((Complex.continuous_ofReal.measurable.comp
      ((N24_5.measurable_rayU t).comp measurable_subtype_coe)).mul_const _)
  obtain ⟨M, hM, hext⟩ := hK.exists_eq_measurable_comp (f := (Subtype.val : E → PlaneRay))
  refine ⟨M, hM, fun e he hfin hne => ?_⟩
  let e' : E := ⟨e, he, hfin⟩
  have htrace := N24_5Ray.zero_mem_trace e t
  have hlog := logAt_diskB hfin.1 htrace
  have heq (n : ℕ) : normalizedLogRead (B e') (z n e') = logAt D (B e') 0 0 (z n e') :=
    normalizedLogRead_eq (z n e').2 hlog.1.continuousOn hlog.2.1 hlog.2.2
  have hξcl : ξ e' ∈ closure D := by
    change ξ e' ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hξ]
  have hptcl : pt (ξ e') ∈ closure disc :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨ξ e', hξcl, rfl⟩
  have hpoint : e.inv t (pt (ξ e')) = pt (e.η t) := by
    have ha := hfin.2
    rw [cpt, PlaneRay.w, cis_neg_fracTurn] at ha
    exact ha
  obtain ⟨W, hW, -⟩ := tendsto_logAt_diskB hfin.1 htrace (hξ e') hne hpoint
    (hfin.1.1.2 _ hptcl)
  haveI : (𝓝[D] ξ e').NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξcl
  have hrLim : Tendsto r atTop (𝓝 1) := by
    simpa only [r, sub_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  have hzLim : Tendsto (fun n : ℕ => (z n e' : ℂ)) atTop (𝓝[D] ξ e') := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (z n e').2⟩
    have hc : Tendsto (fun _ : ℕ => ξ e') atTop (𝓝 (ξ e')) := tendsto_const_nhds
    simpa only [z, one_smul] using hrLim.smul hc
  have hrw : (fun n => normalizedLogRead (B e') (z n e')) =
      fun n => logAt D (B e') 0 0 (z n e') := funext heq
  have hreadlim : (limUnder atTop fun n => logAt D (B e') 0 0 (z n e')) = W :=
    (hW.comp hzLim).limUnder_eq
  have hK_eq := congrFun hext e'
  change K e' = M e at hK_eq
  rw [← hK_eq]
  change (t : ℂ) + limUnder atTop (fun n => normalizedLogRead (B e') (z n e'))
    + e.U t * Complex.I = _
  rw [hrw, hreadlim, tipLog_eq, hW.limUnder_eq]

end

/-- Stopping a ray later than the cut does not change the regularity at the cut. -/
theorem atTip_absolute {e : PlaneRay} {q t : ℝ} (ht : t ≤ q) (h : e.atTip t) :
    (e.absolute q).atTip t := by
  have h1 : (e.absolute q).trace t = e.trace t := by
    show insert 0 ((e.η ∘ min q) '' Iic t) = insert 0 (e.η '' Iic t)
    refine congrArg _ (image_congr fun v hv => ?_)
    show e.η (min q v) = e.η v
    rw [min_eq_right ((show v ≤ t from hv).trans ht)]
  have h2 : (e.absolute q).inv t = e.inv t := by unfold PlaneRay.inv; rw [h1]
  have h3 : (e.absolute q).w t = e.w t := by
    show -fracTurn (e.U (min q t)) = -fracTurn (e.U t)
    rw [min_eq_right ht]
  have h4 : (e.absolute q).η t = e.η t := by
    show e.η (min q t) = e.η t
    rw [min_eq_right ht]
  unfold PlaneRay.atTip
  rw [h1, h2, h3, h4]
  exact h

theorem goodRay_absolute {e : PlaneRay} (hc : Continuous e.η) (hb : Tendsto e.η atBot (𝓝 0))
    (q : ℝ) : N21_3.GoodRay (e.absolute q) := by
  refine ⟨hc.comp (continuous_const.min continuous_id), hb.congr' ?_⟩
  filter_upwards [Iic_mem_atBot q] with v hv
  show e.η v = e.η (min q v)
  rw [min_eq_right (show v ≤ q from hv)]

/-! ### The values of a regular ray -/

/-- What is used of a sampled ray. -/
structure Sound (p : Seed) (V : Window) (γ : Ray) : Prop where
  rg : Rg p V γ
  fine : N28_2Fin.Fine V γ

namespace Sound

variable {p : Seed} {V : Window} {γ : Ray} {m : ℕ} {v : ℝ}

theorem good (S : Sound p V γ) : γ m ∈ Good := (S.rg.adm m).good

theorem geo (S : Sound p V γ) : (γ m).geometricTo (Ray.endTime V γ m) := S.fine.walks.geo m

theorem atTip (S : Sound p V γ) (hv : v ≤ Ray.endTime V γ m) : (γ m).atTip v :=
  (S.geo.2.2.2 v hv).2.1

theorem ne (S : Sound p V γ) (hv : v ≤ Ray.endTime V γ m) : (γ m).η v ≠ 0 :=
  ((S.fine.ord m).2.2 v hv).1

theorem logPath (S : Sound p V γ) (hv : v ≤ Ray.endTime V γ m) :
    Ray.logPath V γ v = (γ m).tipLog v := N27_1Fin.logPath_level S.rg hv

theorem exp (S : Sound p V γ) (hv : v ≤ Ray.endTime V γ m) :
    Complex.exp (Ray.logPath V γ v) = (γ m).η v := by
  rw [S.logPath hv, N29_1.exp_tipLog (S.atTip hv) (S.ne hv)]

end Sound

/-- The position of the interior line, read from a level which covers the time. -/
theorem pos_level {p : Seed} {z : ℂ} {k θ : ℝ} {γ : Ray} (S : Sound p (around hWin z) γ) {m : ℕ}
    {v : ℝ} (hv : v ≤ Ray.endTime (around hWin z) γ m) :
    (Passage.ray hWin z γ k θ).pos v = (γ m).η v + z := by
  show Complex.exp (deck 0 (Ray.logPath (around hWin z) γ v)) + z = _
  rw [show deck 0 (Ray.logPath (around hWin z) γ v) = Ray.logPath (around hWin z) γ v by
    simp [deck], S.exp hv]

theorem mem_H_level {p : Seed} {z : ℂ} {k θ : ℝ} {γ : Ray} (S : Sound p (around hWin z) γ) {m : ℕ}
    {v : ℝ} (hv : v ≤ Ray.endTime (around hWin z) γ m) :
    (Passage.ray hWin z γ k θ).pos v ∈ H := by
  rw [pos_level S hv]
  exact mem_around.1 (S.fine.walks.inside m v hv)

/-! ### From the start of the cap graph to the germ -/

/-- At a tip off a closed set `T`, the start of the cap graph gives the germ off `T`. -/
theorem germ_of_starts {k θ : ℝ} {z : ℂ} {γ : Ray} {h : HField} {s : ℝ}
    (S : Sound (.flow k 0 0) (around hWin z) γ) (hl : Ray.live (around hWin z) γ s)
    {T : Set ℂ} (hT : IsClosed T) (htip : (Passage.ray hWin z γ k θ).pos s ∉ T)
    (hst : Starts (.flow k 0 0) hWin z θ γ h s) :
    tipGerm z γ k θ h T
      (H \ (T ∪ closure ((Passage.ray hWin z γ k θ).pos ''
        ((Passage.ray hWin z γ k θ).I ∩ Iic s)))) s := by
  set V := around hWin z with hV
  obtain ⟨m, hm⟩ := hl
  set e := Ray.atClock V γ s with he
  have he' : e = (γ m).absolute s := clock_eq S.rg hm
  have heta : ∀ v ≤ s, e.η v = (γ m).η v := fun v hv => by
    rw [he']
    show (γ m).η (min s v) = _
    rw [min_eq_right hv]
  have htr : e.trace s = (γ m).trace s := by
    show insert 0 (e.η '' Iic s) = insert 0 ((γ m).η '' Iic s)
    rw [image_congr fun v (hv : v ∈ Iic s) => heta v hv]
  have htrc : IsClosed ((γ m).trace s) :=
    N21_3.isClosed_trace _ _ S.geo.1 S.good.2.1.continuousOn
  have hpos : (Passage.ray hWin z γ k θ).pos s = e.η s + z := by
    rw [pos_level S hm, heta s le_rfl]
  have hsub : closure ((Passage.ray hWin z γ k θ).pos '' ((Passage.ray hWin z γ k θ).I ∩ Iic s))
      ⊆ (fun w => w + z) '' e.trace s := by
    rw [htr]
    refine closure_minimal ?_ ((Homeomorph.addRight z).isClosedMap _ htrc)
    rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    refine ⟨(γ m).η v, Or.inr ⟨v, hv, rfl⟩, ?_⟩
    exact (pos_level (k := k) (θ := θ) S ((show v ≤ s from hv).trans hm)).symm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT.isOpen_compl _ htip
  have hfar : ∀ w, ‖w - e.η s‖ < ε → w + z ∉ T := fun w hw => by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, hpos, add_sub_add_right_eq_sub]
    exact hw
  unfold tipGerm
  filter_upwards [hst ε hε] with j hj
  obtain ⟨h1, h2, h3, h4, t, ht, h5, h6, h7⟩ := hj
  have hlive : Ray.live V γ t := h5
  obtain ⟨m', hm'⟩ := hlive
  refine ⟨h1, h2, h3, fun w hw => ?_, t, ht, fun v hv => ?_, h7⟩
  · obtain ⟨h8, h9, h10⟩ := h4 w hw
    refine ⟨h8, fun h11 => ?_⟩
    rcases h11 with h11 | h11
    · exact hfar _ h10 h11
    · obtain ⟨y, hy, hyw⟩ := hsub h11
      exact h9 ((add_right_cancel hyw : y = _) ▸ hy)
  · have hvm : v ≤ Ray.endTime V γ m' := hv.2.trans hm'
    refine ⟨⟨m', hvm⟩, ?_⟩
    rw [pos_level S hvm]
    refine hfar _ ?_
    have h12 := h6 v hv
    rw [clock_eq S.rg hvm] at h12
    have h13 : ((γ m').absolute v).η v = (γ m').η v := by
      show (γ m').η (min v v) = _
      rw [min_self]
    rwa [h13] at h12

/-! ### The survey of one ray -/

/-- The survey of the interior line alone. -/
def tipSurvey (k θ : ℝ) (b : Steps) (z : ℂ) : Survey 1 :=
  ⟨.proper hWin b.mean, .flow k 0 0, fun _ => z, fun _ => θ⟩

theorem ne_top : hWin ≠ ⊤ := N43_1Fin.half_greenian.2.1

variable {P : Measure Ω} [IsProbabilityMeasure P] {k θ : ℝ} {b : Steps} {z : ℂ} {h : Ω → HField}
  {γ : Ω → Ray}

omit [IsProbabilityMeasure P] in
theorem ae_sound (hk : flowing k) (hb : b.valid)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, Sound (.flow k 0 0) (around hWin z) (γ ω) := by
  have hp := N26_1Fin.flow_good k hk
  have hfits := N43_1Fin.half_fits (k := k) hb
  filter_upwards [N43_1Fin.ae_rg_one hp hfits hγ,
    N28_2Fin.ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hfits hγ] with ω h1 h2
  exact ⟨h1, h2⟩

theorem tip_samples (hk : flowing k) (hb : b.valid) (hlaw : HasLawOn P h b.law)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    (tipSurvey k θ b z).samples P h (fun ω _ => γ ω) := by
  have hl : (Background.proper hWin b.mean).law = b.law := ite_eq_right ne_top
  refine ⟨N26_1Fin.flow_good k hk, hk.2, Or.inl rfl, N43_1Fin.half_fits hb, inferInstance,
    ⟨hlaw.1, hlaw.2.trans hl.symm⟩, fun _ => hγ, ?_⟩
  have hm : AEMeasurable (fun ω => (γ ω, h ω)) P := hγ.2.1.prodMk hlaw.1
  set J := P.map (fun ω => (γ ω, h ω)) with hJ
  have hJp : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have hstd : N22_1Fin.StdAe J := by
    have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have hms : MeasurableSet {x : Ray × HField | ∀ n, x.1 n ∈ Good} := by
      rw [show {x : Ray × HField | ∀ n, x.1 n ∈ Good} = ⋂ n, (fun x : Ray × HField => x.1 n) ⁻¹' Good by
        ext; simp]
      exact MeasurableSet.iInter fun n =>
        ((measurable_pi_apply n).comp measurable_fst) N22_1Fin.measurableSet_good
    have hgood : ∀ᵐ x ∂J, ∀ n, x.1 n ∈ Good := (ae_map_iff hm hms).2
      ((ae_sound hk hb hγ).mono fun ω H n => H.good)
    exact ⟨N28_2Fin.RayStd × HField, inferInstance, inferInstance, Prod.map N28_2Fin.encR id,
      Prod.map N28_2Fin.decR id, N28_2Fin.measurable_encR.prodMap measurable_id,
      N28_2Fin.measurable_decR.prodMap measurable_id,
      hgood.mono fun x hx => Prod.ext (N28_2Fin.decR_encR hx) rfl⟩
  have : Nonempty (Ray × HField) := nonempty_of_isProbabilityMeasure J
  obtain ⟨κ, hκ, hg⟩ := N25_6Fin.exists_kernel hstd
    (measurable_snd (α := Ray) (β := HField)).aemeasurable
  have hG : Measurable fun x : Ray × HField => fun _ : Fin 1 => x.1 := Measurable.of_eval fun _ => measurable_fst
  have hK := N29_2.given_comp_output hg.given hG
  set K : HField → Measure (Fin 1 → Ray) := fun f => (κ f).map fun x : Ray × HField => fun _ : Fin 1 => x.1
    with hKdef
  have hKm : Measurable K := (Measure.measurable_map _ hG).comp κ.measurable
  have hKp : ∀ f, IsProbabilityMeasure (K f) := fun f =>
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 (hκ.isProbabilityMeasure f)
  refine ⟨K, ⟨hlaw.1, hG.comp_aemeasurable hm,
    hKm.aemeasurable, ae_of_all _ hKp, fun (A : Set HField) B (hA : MeasurableSet A) hB => ?_⟩,
    ae_of_all _ fun f => ?_⟩
  · have h1 := hK.2.2.2.2 A B hA hB
    show P {ω | h ω ∈ A ∧ (fun _ : Fin 1 => γ ω) ∈ B} = ∫⁻ ω in h ⁻¹' A, K (h ω) B ∂P
    have h2 : J {x | x.2 ∈ A ∧ (fun _ : Fin 1 => x.1) ∈ B} = P {ω | h ω ∈ A ∧ (fun _ : Fin 1 => γ ω) ∈ B} :=
      Measure.map_apply_of_aemeasurable hm ((measurable_snd hA).inter (hG hB))
    have h3 : ∫⁻ x in Prod.snd ⁻¹' A, K x.2 B ∂J = ∫⁻ ω in h ⁻¹' A, K (h ω) B ∂P := by
      have hmA : NullMeasurableSet (h ⁻¹' A) P := hlaw.1.nullMeasurable hA
      rw [← lintegral_indicator (measurable_snd hA), ← lintegral_indicator₀ hmA]
      have hf : Measurable ((Prod.snd ⁻¹' A : Set (Ray × HField)).indicator fun x => K x.2 B) :=
        ((Measure.measurable_coe hB).comp (hKm.comp measurable_snd)).indicator (measurable_snd hA)
      refine (lintegral_map' hf.aemeasurable hm).trans (lintegral_congr fun ω => ?_)
      rfl
    rw [← h2, ← h3]
    exact h1
  · have := hKp f
    exact iIndepFun.of_subsingleton

/-! ### The continuation at one stop -/

section Stop

variable {n : ℕ} [NeZero n] {d : Survey n} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} {i : Fin n}
  {k : ℕ} {s₀ ρ s t : ℝ} {c : ℂ}

/-- A time `T` which is read, after the first stop, from the two reports and the field far from the
ball, on an event `E`, is a time at which the cap graph of the field starts. -/
theorem starts_at (hSM : StartsMeas d.p) (hO : OwnStops d)
    (hC : CapVersion d.p.q (capGraph d.p.q)) (ho : d.ordinary) (hs : d.samples P h γ) (i : Fin n)
    (k : ℕ) (s₀ : ℝ) (c : ℂ) (h01 : ρ < s) (h12 : s < t) (T : Ω → ℝ) (E : Set Ω)
    (hE : ∀ q : ℚ, ∃ A : Set (Reports n × Fld (win (points d.b.U \ Metric.closedBall c t))),
      MeasurableSet A ∧ ∀ᵐ x ∂P, x ∈ E → sg d γ i k s₀ x < q → (q : ℝ) < tT d γ i k s₀ ρ c x →
        ((Ph d.b.U i q ((run2 h γ i k s₀ ρ c).R x),
          restrictField (win (points d.b.U \ Metric.closedBall c t))
            ((run2 h γ i k s₀ ρ c).field x)) ∈ A ↔ T x < q)) :
    ∀ᵐ x ∂P, x ∈ E → sg d γ i k s₀ x < T x → T x < tT d γ i k s₀ ρ c x →
      Starts d.p d.b.U (d.z i) (d.θ i) (γ x i) (h x) (T x) := by
  have hz : d.z i ∈ points d.b.U := (hs.2.2.2.2.2.2.1 i).1
  have hOs : points (win (points d.b.U \ Metric.closedBall c t)) = points d.b.U \ Metric.closedBall c t :=
    points_win (d.b.U.isOpen.sdiff Metric.isClosed_closedBall)
  have hBs : points (win (points d.b.U ∩ Metric.ball c s)) = points d.b.U ∩ Metric.ball c s :=
    points_win (d.b.U.isOpen.inter Metric.isOpen_ball)
  set O := win (points d.b.U \ Metric.closedBall c t)
  set B := win (points d.b.U ∩ Metric.ball c s)
  have hOU : O ≤ d.b.U := by show points _ ⊆ points _; rw [hOs]; exact sdiff_subset
  have hBU : B ≤ d.b.U := by show points _ ⊆ points _; rw [hBs]; exact inter_subset_left
  choose A hA hAe using hE
  obtain ⟨S, hS, hSe⟩ := hSM hC hs.1 d.b.U B (d.z i) (d.θ i) hBU
  have hτ : Measurable (tq d.b.U i A) := measurable_tq hA
  let bad : Set (Reports n × Fld B × Fld O) := {p | tc 0 p.1 < tq d.b.U i A (p.1, p.2.2) ∧
    tq d.b.U i A (p.1, p.2.2) < tc 1 p.1 ∧
    ((entry p.1 1).2.2.2 k, p.2.1, tq d.b.U i A (p.1, p.2.2)) ∈ Sᶜ}
  have hτ' : Measurable fun p : Reports n × Fld B × Fld O => tq d.b.U i A (p.1, p.2.2) :=
    hτ.comp (measurable_fst.prodMk measurable_snd.snd)
  have hbad : MeasurableSet bad := by
    refine (measurableSet_lt ((measurable_tc 0).comp measurable_fst) hτ').inter
      ((measurableSet_lt hτ' ((measurable_tc 1).comp measurable_fst)).inter ?_)
    have h1 : Measurable fun p : Reports n × Fld B × Fld O =>
        ((entry p.1 1).2.2.2 k, p.2.1, tq d.b.U i A (p.1, p.2.2)) :=
      ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_entry 1).comp measurable_fst))))).prodMk (measurable_snd.fst.prodMk hτ')
    exact h1 hS.compl
  have key := far_field (i := i) (k := k) (s₀ := s₀) (ρ := ρ) (c := c) h01 h12 hBU hOU
    (by rw [hBs]; exact inter_subset_right.trans Metric.ball_subset_closedBall) (by rw [hBs])
    (by rw [hOs]; exact disjoint_left.2 fun w hw hw' => hw.2 (Metric.ball_subset_closedBall hw'))
    hbad hs (fun g hg => by
      have hT := hO hC ho P h γ hs i
        (fun x => tq d.b.U i A ((run2 h γ i k s₀ ρ c).R x, g ((run1 h γ i k s₀).R x)))
        (hτ.comp_aemeasurable ((aem_R2 hs).prodMk (hg.comp_aemeasurable (aem_R1 hs))))
        (fun t => known_iff.2 (rd_tq hs hA hg t))
      filter_upwards [hT, ae_rays' hs] with x h1 hx
      rintro ⟨h2, h3, h4⟩
      dsimp only at h2 h3 h4
      rw [tc0] at h2
      rw [tc1] at h3
      exact h4 ((good_iff hs.1 h01 (by rw [hBs]) hSe (hx i) hz h2 h3).2
        (h1 ⟨k, h3.le.trans (tT_le x)⟩)))
  filter_upwards [key, ae_rays' hs, ae_all_iff.2 hAe] with x h1 hx h2 hxE h3 h4
  have h7 : tq d.b.U i A ((run2 h γ i k s₀ ρ c).R x,
      restrictField O ((run2 h γ i k s₀ ρ c).field x)) = T x := by
    refine tq_eq (by rw [tc0]; exact h3) (by rw [tc1]; exact h4) fun q h8 h9 => ?_
    rw [tc0] at h8
    rw [tc1] at h9
    exact h2 q hxE h8 h9
  have h8 : ((entry ((run2 h γ i k s₀ ρ c).R x) 1).2.2.2 k,
      restrictField B ((run2 h γ i k s₀ ρ c).field x), T x) ∈ S := by
    by_contra h9
    refine h1 ⟨?_, ?_, ?_⟩
    · dsimp only; rw [h7, tc0]; exact h3
    · dsimp only; rw [h7, tc1]; exact h4
    · dsimp only; rw [h7]; exact h9
  exact (good_iff hs.1 h01 (by rw [hBs]) hSe (hx i) hz h3 h4).1 h8

end Stop

/-! ### The germ at a tip off the other lines -/

section General

variable {τ : Ω → ℝ} {T : Ω → Set ℂ}

/-- **The free tip, for any number of other lines.** `T` is the union of the other traces. The one
thing used of the time `τ` is this: on the event that `T` misses a disk, `τ` is a stopping time of
the field off the disk together with the past of its own line. -/
theorem tip_germ_of_local (hk : flowing k) (hb : b.valid) (hlaw : HasLawOn P h b.law)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (hT : ∀ ω, IsClosed (T ω))
    (hloc : ∀ (c : ℂ) (t r : ℝ), 0 < t → t < r → r < c.im → ∀ q : ℝ,
      ∃ F : Set (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)), MeasurableSet F ∧
        ∀ᵐ ω ∂P, Disjoint (T ω) (Metric.ball c r) →
          (τ ω ≤ q ↔ (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω),
            rayPast z γ k θ q ω) ∈ F)) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      τ ω ∈ A.I → A.pos (τ ω) ∉ T ω →
        tipGerm z (γ ω) k θ (h ω) (T ω) (H \ (T ω ∪ closure (A.pos '' (A.I ∩ Iic (τ ω))))) (τ ω) := by
  set d := tipSurvey k θ b z with hd
  set γ' : Ω → Fin 1 → Ray := fun ω _ => γ ω with hγ'
  let h' : Ω → Fld d.b.U := h
  have hs : d.samples P h' γ' := tip_samples hk hb hlaw hγ
  have hSM := startsMeas d.p
  have hO := ownStops_of (IGBlueprint.Lib.N30_4FinOwR.ownRight d) (ownReads d)
    (ownGraph_of (IGBlueprint.Lib.N30_4FinOwG.planeCont d.p))
  have hC := Classical.epsilon_spec (capExists d.p.q ⟨hk.1, hk.2⟩)
  choose M hM hMe using exists_measurable_tipLog_tip
  have key : ∀ (m k' : ℕ) (s₀ ρ s t r : ℚ), ρ < s → s < t → (0 : ℝ) < t → (t : ℝ) < r →
      (r : ℝ) < (TopologicalSpace.denseSeq ℂ m).im →
      ∀ᵐ ω ∂P, Disjoint (T ω) (Metric.ball (TopologicalSpace.denseSeq ℂ m) r) →
        sg d γ' 0 k' s₀ ω < τ ω → τ ω < tT d γ' 0 k' s₀ ρ (TopologicalSpace.denseSeq ℂ m) ω →
        Starts d.p d.b.U (d.z 0) (d.θ 0) (γ' ω 0) (h ω) (τ ω) := by
    intro m k' s₀ ρ s t r h1 h2 ht htr hr
    refine starts_at (s := (s : ℝ)) (t := (t : ℝ)) hSM hO hC rfl hs 0 k' s₀
      (TopologicalSpace.denseSeq ℂ m) (by exact_mod_cast h1) (by exact_mod_cast h2) τ _ fun q => ?_
    choose F hF hFe using fun q' : ℚ => hloc (TopologicalSpace.denseSeq ℂ m) t r ht htr hr q'
    let Φ : ℚ → Reports 1 → ℚ → ℂ := fun q' L v => M (min (v : ℝ) q') ((entry L 1).2.2.2 k')
    have hΦ : ∀ q', Measurable (Φ q') := fun q' => measurable_pi_iff.2 fun v =>
      (hM _).comp ((measurable_pi_apply k').comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_entry 1)))))
    refine ⟨⋃ q' : ℚ, ⋃ _ : q' < q, {p | (p.2, Φ q' p.1) ∈ F q'},
      MeasurableSet.iUnion fun q' => MeasurableSet.iUnion fun _ =>
        (measurable_snd.prodMk ((hΦ q').comp measurable_fst)) (hF q'), ?_⟩
    filter_upwards [ae_all_iff.2 hFe, ae_sound hk hb hγ, ae_rays' hs] with x h3 S hx hE _ hq
    have S0 : Rg d.p (around d.b.U (d.z 0)) (γ' x 0) := S.rg
    have hN : ∀ v, oN d (γ' x) 0 v = 0 := fun v => by
      show Request.origin d.b.U d.z (γ' x) _ = 0
      unfold Request.origin
      exact if_neg ne_top
    have e1 : (run2 h' γ' 0 k' s₀ ρ (TopologicalSpace.denseSeq ℂ m)).field x = h x := by
      show shift (h' x) (-(((run2 h' γ' 0 k' s₀ ρ (TopologicalSpace.denseSeq ℂ m)).origin x : ℤ) : ℝ)
        * d.p.r) = h x
      rw [origin2, hN, Int.cast_zero, neg_zero, zero_mul]
      exact N21_2.shift_zero_window (h' x)
    have e2 : ∀ q' : ℚ, q' < q → Φ q' (Ph d.b.U 0 q
        ((run2 h' γ' 0 k' s₀ ρ (TopologicalSpace.denseSeq ℂ m)).R x)) = rayPast z γ k θ q' x := by
      intro q' hq'
      rw [ph_eq S0 hq.le, hN]
      funext v
      have hent : (entry [eN (γ' x) 0 0 (sg d γ' 0 k' s₀ x), eN (γ' x) 0 0 q] 1).2.2.2 k'
          = (γ x k').absolute q := by
        show Ray.addIndex (fun j => (γ x j).absolute q) (-0) k' = _
        rw [neg_zero, IGBlueprint.Lib.N25_1.addIndex_zero]
      show M (min (v : ℝ) q') _ = _
      rw [hent]
      have h4 : min (v : ℝ) q' ≤ q := (min_le_right _ _).trans (by exact_mod_cast hq'.le)
      have h5 : min (v : ℝ) q' ≤ Ray.endTime (around hWin z) (γ x) k' :=
        h4.trans (hq.le.trans (tT_le x))
      have h6 : ((γ x k').absolute q).η (min (v : ℝ) q') = (γ x k').η (min (v : ℝ) q') := by
        show (γ x k').η (min (q : ℝ) (min (v : ℝ) q')) = _
        rw [min_eq_right h4]
      rw [hMe _ _ (goodRay_absolute S.good.2.1 S.geo.1 q) (atTip_absolute h4 (S.atTip h5))
        (by rw [h6]; exact S.ne h5), N29_1.tipLog_absolute h4]
      show _ = if min (v : ℝ) q' ∈ (Passage.ray hWin z (γ x) k θ).I then
        Ray.logPath (around hWin z) (γ x) (min (v : ℝ) q') else 0
      rw [if_pos (show min (v : ℝ) q' ∈ (Passage.ray hWin z (γ x) k θ).I from ⟨k', h5⟩),
        S.logPath h5]
    simp only [mem_iUnion, mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨q', hq', hF'⟩
      rw [e1, e2 q' hq'] at hF'
      exact ((h3 q' hE).2 hF').trans_lt (by exact_mod_cast hq')
    · intro h4
      obtain ⟨q', h5, h6⟩ := exists_rat_btwn h4
      have hq' : q' < q := by exact_mod_cast h6
      refine ⟨q', hq', ?_⟩
      rw [e1, e2 q' hq']
      exact (h3 q' hE).1 h5.le
  have hkey : ∀ᵐ ω ∂P, ∀ (m k' : ℕ) (s₀ ρ s t r : ℚ), ρ < s → s < t → (0 : ℝ) < t → (t : ℝ) < r →
      (r : ℝ) < (TopologicalSpace.denseSeq ℂ m).im →
      Disjoint (T ω) (Metric.ball (TopologicalSpace.denseSeq ℂ m) r) →
        sg d γ' 0 k' s₀ ω < τ ω → τ ω < tT d γ' 0 k' s₀ ρ (TopologicalSpace.denseSeq ℂ m) ω →
        Starts d.p d.b.U (d.z 0) (d.θ 0) (γ' ω 0) (h ω) (τ ω) := by
    simp only [ae_all_iff]
    intro m k' s₀ ρ s t r h1 h2 ht htr hr
    exact key m k' s₀ ρ s t r h1 h2 ht htr hr
  filter_upwards [hkey, ae_sound hk hb hγ] with ω hk' S
  intro A hl htip
  have hst : Starts (.flow k 0 0) hWin z θ (γ ω) (h ω) (τ ω) := by
    obtain ⟨k1, hk1⟩ := hl
    have hE : τ ω < Ray.endTime (around hWin z) (γ ω) (k1+1) :=
      hk1.trans_lt (IGBlueprint.Lib.N30_4FinCut.endTime_lt S.rg k1)
    set k' := k1+1
    have hpos : A.pos (τ ω) = (γ ω k').η (τ ω) + z := pos_level S hE.le
    have hH : A.pos (τ ω) ∈ H := mem_H_level S hE.le
    have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hHo.inter (hT ω).isOpen_compl)
      (A.pos (τ ω)) ⟨hH, htip⟩
    set tip := A.pos (τ ω) with htipdef
    have him : ε ≤ tip.im := by
      by_contra h1
      have h2 : (⟨tip.re, 0⟩ : ℂ) ∈ Metric.ball tip ε := by
        rw [Metric.mem_ball, Complex.dist_of_re_eq (by rfl), Real.dist_eq]
        show |0 - tip.im| < ε
        rw [zero_sub, abs_neg, abs_of_pos (show 0 < tip.im from hH)]
        exact not_le.1 h1
      exact lt_irrefl (0 : ℝ) (hball h2).1
    obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt tip
      (show 0 < ε/8 by positivity)
    set c := TopologicalSpace.denseSeq ℂ m with hc
    have hcim : tip.im - ε/8 < c.im := by
      have h1 : |tip.im - c.im| ≤ dist tip c := by
        rw [dist_eq_norm, ← Complex.sub_im]
        exact Complex.abs_im_le_norm _
      linarith [(abs_le.1 h1).2]
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show ε/8 < ε/4 by linarith)
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show ε/4 < 3*ε/8 by linarith)
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show 3*ε/8 < ε/2 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε/2 < 5*ε/8 by linarith)
    have hdis : Disjoint (T ω) (Metric.ball c r) := by
      refine disjoint_left.2 fun w hw hw' => (hball ?_).2 hw
      rw [Metric.mem_ball]
      calc dist w tip ≤ dist w c + dist c tip := dist_triangle _ _ _
        _ < r + ε/8 := add_lt_add (Metric.mem_ball.1 hw') (by rwa [dist_comm])
        _ < ε := by linarith
    have hG : γ ω k' ∈ Good := S.good
    have hcn : Continuous fun v => ‖(γ ω k').η v + (z - c)‖ :=
      (hG.2.1.add continuous_const).norm
    have h8 : ‖(γ ω k').η (τ ω) + (z - c)‖ < ρ := by
      have h1 : (γ ω k').η (τ ω) + (z - c) = tip - c := by rw [hpos]; ring
      rw [h1, ← dist_eq_norm]
      exact hm.trans hρ1
    obtain ⟨δ, hδ, h9⟩ := Metric.eventually_nhds_iff.1
      (hcn.continuousAt.eventually_lt_const h8)
    obtain ⟨s₀, h10, h11⟩ := exists_rat_btwn (show τ ω - δ < τ ω by linarith)
    have hsg : sg d γ' 0 k' s₀ ω = s₀ := min_eq_left (h11.trans hE).le
    have hT2 : τ ω < tT d γ' 0 k' s₀ ρ c ω := by
      refine lt_tx hG.2.1 (sg_le ω) hE fun u hu => h9 ?_
      rw [hsg] at hu
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hu.1, hu.2]
    exact hk' m k' s₀ ρ s t r (by exact_mod_cast hρ2.trans hs1)
      (by exact_mod_cast hs2.trans ht1) (by linarith) (ht2.trans hr1) (by linarith) hdis
      (by rw [hsg]; exact h11) hT2
  exact germ_of_starts S hl (hT ω) htip hst

end General

end UnionFree

/-- **The interior line at its free tip.** If the tip at `τ` is off the stopped boundary line, the
line leaves it as the flow line of the field, inside the complement of both stopped lines. -/
theorem union_free_tip_germ (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) (hσ : AEMeasurable σ P) (hτ : AEMeasurable τ P)
    (hσζ : ∀ᵐ ω ∂P, σ ω ≤ ζ ω)
    (hord : LineThenRay P η ζ z γ k θ σ τ ∨ RayThenLine P η ζ z γ k θ σ τ) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      τ ω ∈ A.I → A.pos (τ ω) ∉ lineSeen η σ ω →
        tipGerm z (γ ω) k θ (h ω) (lineSeen η σ ω) (unionRest η z γ k θ σ τ ω) (τ ω) := by
  refine UnionFree.tip_germ_of_local (τ := τ) (T := lineSeen η σ) hk hb hlaw hγ
    (fun _ => isClosed_closure) fun c t r ht htr hr q => ?_
  rcases hord with hord | hord
  · have hOp : IsOpen (points hWin \ Metric.closedBall c t) :=
      hWin.isOpen.sdiff Metric.isClosed_closedBall
    have hO : ∀ w : ℂ, 0 < w.im → w ∉ Metric.closedBall c t →
        w ∈ points (win (points hWin \ Metric.closedBall c t)) := fun w h1 h2 => by
      rw [IGBlueprint.Lib.N30_4FinCur.points_win hOp]
      exact ⟨h1, h2⟩
    have hOH : win (points hWin \ Metric.closedBall c t) ≤ hWin := by
      show points _ ⊆ points _
      rw [IGBlueprint.Lib.N30_4FinCur.points_win hOp]
      exact sdiff_subset
    obtain ⟨G, hG, hGe⟩ := LineLocal.linePast_of_farField P k x φ hk b hb h hh η ζ hη σ hσζ
      hord.1 c t r ht htr hr _ hO hOH
    obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := hord.2 q
    refine ⟨(fun p => ((G p.1).1, (G p.1).2, p.2)) ⁻¹' C,
      ((hG.comp measurable_fst).fst.prodMk ((hG.comp measurable_fst).snd.prodMk
        measurable_snd)) hC, ?_⟩
    filter_upwards [hGe, hB] with ω h1 h2 hdis
    have h3 := h1 fun s hs hsb => disjoint_left.1 hdis
      (subset_closure (mem_image_of_mem _ (show s ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ ω} from hs))) hsb
    refine h2.trans ?_
    show (σ ω, linePast η ζ (σ ω) ω, rayPast z γ k θ q ω) ∈ C ↔ _
    rw [mem_preimage, h3]
  · obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := hord.1 q
    exact ⟨Prod.snd ⁻¹' C, measurable_snd hC, hB.mono fun ω h1 _ => h1⟩

end IGBlueprint.PrintedIV
