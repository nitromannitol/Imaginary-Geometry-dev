import IGBlueprint.Lib.N9_4FinCnjE
import IGBlueprint.Lib.N3_2FullBranch

/-!
# Node 9.4: the reversal of a shield is an identity of direct laws

`flip_inSide`: the turned wall seen from the pocket of the reversed path is the turned seen wall.
`star_iff`: the reversal of the left shield of a path and a wall is the reversal `Dd` of the direct law
of the wall seen from the pocket.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Side1)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {u : Wall} {M : Curve}

/-- The reversal of the direct law. -/
def Dd (k : ℝ) (v : Wall) : Prop := (dirLaw k .left v).map changeEnds = dirLaw k .right v.flip

/-- The reversal of the left shield. -/
def Ss (k : ℝ) (u : Wall) (M : Curve) : Prop :=
  (shieldLaw k .left u M).map changeEnds = shieldLaw k .right u.flip (changeEnds M)

theorem fold_pt (z : ℂ) : fold (pt z) = pt ⟨z.re, |z.im|⟩ := rfl

theorem fold_exch (p : Sph) : fold (exchange p) = exchange (fold p) := by
  induction p using OnePoint.rec with
  | infty =>
    show fold (exchange pole) = exchange pole
    rw [N17_2Ends.exchange_pole]
    exact fold_eq N17_2Chart.pt_zero_mem
  | coe z =>
    show fold (exchange (pt z)) = exchange (fold (pt z))
    by_cases hz : z = 0
    · subst hz
      have h0 : fold (pt 0) = pt 0 := fold_eq N17_2Chart.pt_zero_mem
      rw [h0, N7_1C.exchange_zero]; rfl
    · have hz' : (⟨z.re, |z.im|⟩ : ℂ) ≠ 0 := fun h => by
        have h1 : z.re = 0 := congrArg Complex.re h
        have h2 : |z.im| = 0 := congrArg Complex.im h
        exact hz (Complex.ext h1 (abs_eq_zero.1 h2))
      rw [N6_3.exchange_pt hz, fold_pt, fold_pt, N6_3.exchange_pt hz']
      congr 1
      have hn : Complex.normSq (⟨z.re, |z.im|⟩ : ℂ) = Complex.normSq z := by
        simp [Complex.normSq_apply]
      refine Complex.ext ?_ ?_
      · simp [Complex.inv_re, hn]
      · simp only [Complex.neg_im, Complex.inv_im, hn, neg_div, neg_neg]
        rw [abs_div, abs_of_nonneg (Complex.normSq_nonneg z)]

/-- The pocket charts of a path and of its reversal. -/
theorem ends_chart (hM : Middle M) : EqOn (incident (changeEnds M) 1).chart
    (exchange ∘ (incident M (-1)).chart ∘ exchange) (closure half) := by
  have h1 : N9_8.ispec M (-1) (incident M (-1)) := PocketExist.incident_spec_middle hM .left
  have h2 : N9_8.ispec (changeEnds M) 1 (incident (changeEnds M) 1) :=
    PocketExist.incident_spec_middle (middle_ends hM) .right
  have h3 : (1 : ℝ) = -(-1 : ℝ)⁻¹ := by norm_num
  exact N6_5Fin.conj_chart N6_5Fin.sym_exchange (N6_6Pocket.trace_changeEnds M) h1 (by
    show N9_8.ispec (changeEnds M) (-(-1 : ℝ)⁻¹) _
    rw [← h3]; exact h2)

theorem exch_real {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := N6_5Fin.sym_exchange.real x hx

/-- **The turned wall seen from the reversed path.** -/
theorem flip_inSide (hM : Middle M) (hu : u.valid) :
    u.flip.inSide (incident (changeEnds M) 1) = (u.inSide (incident M (-1))).flip := by
  have h1 : Side1 .right M (incident M (-1)) := middle_opp hM .left
  have h1' : Side1 .left (changeEnds M) (incident (changeEnds M) 1) := middle_opp (middle_ends hM) .right
  have hv : (u.inSide (incident M (-1))).valid := inSide_valid (s := .left) hM hu
  have ht : (u.inSide (incident M (-1))).top = u.top := by
    rw [top_eq, top_eq]
    simp [Wall.inSide, List.map_map, Function.comp_def]
  rw [flip_eq hu, flip_eq hv, ht]
  unfold Wall.inSide
  simp only [List.map_map, ← List.map_reverse]
  congr 1
  refine List.map_congr_left fun m hm => Prod.ext ?_ rfl
  have hm0 : 0 < m.1 := ((N7_3Fin.valid_iff u).1 hu).2 m (List.mem_reverse.1 hm)
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_theta h1
  have h0'' : Θ.symm 0 = 0 := by rw [← hΘ0, Θ.symm_apply_apply, hΘ0]
  have sL : (incident M (-1)).side.sign = -1 := by rw [h1.side]; rfl
  have sR : (incident (changeEnds M) 1).side.sign = 1 := by rw [h1'.side]; rfl
  set y := Θ.symm (-1 * m.1) with hy
  have hy0 : y < 0 := by
    rw [hy, ← h0'']
    exact Θ.symm.lt_iff_lt.2 (by linarith)
  have h4 : (incident M (-1)).chart (realPt y) = realPt (-1 * m.1) := by
    rw [hΘ y (by show 0 ≤ (-1 : ℝ) * y; linarith), Θ.apply_symm_apply]
  have h5 : (incident (changeEnds M) 1).chart (realPt (-y⁻¹)) = realPt (1 * (m.1)⁻¹) := by
    rw [ends_chart hM (N7_3Fin.realPt_mem _)]
    show exchange ((incident M (-1)).chart (exchange (realPt (-y⁻¹)))) = _
    rw [exch_real (neg_ne_zero.2 (inv_ne_zero hy0.ne)), inv_neg, inv_inv, neg_neg, h4,
      exch_real (by linarith)]
    congr 1
    rw [neg_one_mul, inv_neg, neg_neg, one_mul]
  show |(incident (changeEnds M) 1).realInv ((incident (changeEnds M) 1).side.sign * (m.1)⁻¹)| =
    |(incident M (-1)).realInv ((incident M (-1)).side.sign * m.1)|⁻¹
  rw [sL, sR]
  unfold Pocket.realInv
  rw [← h5, ← h4, N6_4Fin.inverseOn_eq h1'.emb.inj (N7_3Fin.realPt_mem _),
    N6_4Fin.inverseOn_eq h1.emb.inj (N7_3Fin.realPt_mem _)]
  show |((-y⁻¹ : ℝ) : ℂ).re| = |((y : ℝ) : ℂ).re|⁻¹
  rw [Complex.ofReal_re, Complex.ofReal_re, abs_neg, abs_inv]

/-- A measurable map which is injective where two measures live does not identify them. -/
theorem map_cancel {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated Y] {μ ν : Measure X} {f : X → Y} (hf : Measurable f) {Z : Set X}
    (hZ : MeasurableSet Z) (hi : InjOn f Z) (hμ : ∀ᵐ x ∂μ, x ∈ Z) (hν : ∀ᵐ x ∂ν, x ∈ Z)
    (h : μ.map f = ν.map f) : μ = ν := by
  refine Measure.ext fun B hB => ?_
  have h1 : MeasurableSet (f '' (B ∩ Z)) :=
    (hB.inter hZ).image_of_measurable_injOn hf (hi.mono inter_subset_right)
  have key : ∀ {ρ : Measure X}, (∀ᵐ x ∂ρ, x ∈ Z) → ρ B = ρ.map f (f '' (B ∩ Z)) := fun {ρ} hρ => by
    rw [Measure.map_apply hf h1]
    refine measure_congr (hρ.mono fun x hx => propext ⟨fun hb => ⟨x, ⟨hb, hx⟩, rfl⟩, ?_⟩)
    rintro ⟨y, ⟨hy, hyZ⟩, e⟩
    have := hi hyZ hx e
    rw [← this]; exact hy
  rw [key hμ, key hν, h]

/-- Reading curves of the closed half-plane in an injective chart loses nothing. -/
theorem map_inj' {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {c d : Curve}
    (hc : c.trace ⊆ closure half) (hd : d.trace ⊆ closure half) (h : c.map f = d.map f) : c = d := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hL : IsCompact (f '' closure half) := hK.image_of_continuousOn hf
  have hg : ContinuousOn (InverseOn f (closure half)) (f '' closure half) :=
    N14_1.continuousOn_inverseOn hK hf hi
  have key : ∀ {c : Curve}, c.trace ⊆ closure half → (c.map f).map (InverseOn f (closure half)) = c :=
    fun {c} hc => by
      rw [N17_2Chart.map_map hK hL hc hf (mapsTo_image _ _) hg]
      refine (N17_2Chart.map_congr hc fun p hp => ?_).trans (N1_1.map_id c)
      exact N6_4Fin.inverseOn_eq hi hp
  rw [← key hc, h, key hd]

/-- The image of a curve in the pocket. -/
def Phi (χ : SphereMap) (d : Curve) : Curve := (d.rev.map (χ ∘ fold)).rev

theorem Phi_meas {χ : SphereMap} (hc : ContinuousOn χ (closure half)) : Measurable (Phi χ) :=
  (continuous_shield.comp ((N17_2Chart.continuous_mapCurve
    (hc.comp_continuous continuous_fold fold_mem)).comp continuous_shield)).measurable

theorem Phi_ends {χ χ' : SphereMap} (hc : ContinuousOn χ (closure half)) (hc' : ContinuousOn χ' (closure half))
    (he : EqOn χ' (exchange ∘ χ ∘ exchange) (closure half)) (d : Curve) :
    changeEnds (Phi χ d) = Phi χ' (changeEnds d) := by
  have hg : Continuous (χ ∘ fold) := hc.comp_continuous continuous_fold fold_mem
  have hg' : Continuous (χ' ∘ fold) := hc'.comp_continuous continuous_fold fold_mem
  have hx := N17_2Rev.continuous_exchange
  have hU : IsCompact (univ : Set Sph) := isCompact_univ
  have rm : ∀ {c : Curve} {g : SphereMap}, Continuous g → (c.map g).rev = c.rev.map g := fun {c g} hg =>
    N3_2.rev_map hU (subset_univ _) hg.continuousOn
  have mm : ∀ {c : Curve} {h g : SphereMap}, Continuous h → Continuous g → (c.map h).map g = c.map (g ∘ h) :=
    fun {c h g} hh hg => N17_2Chart.map_map hU hU (subset_univ _) hh.continuousOn (mapsTo_univ _ _) hg.continuousOn
  unfold Phi changeEnds
  rw [N6_5Fin.rev_rev, mm hg hx, rm hx, N6_5Fin.rev_rev, mm hx hg', rm (hg'.comp hx)]
  congr 1
  funext p
  show exchange (χ (fold p)) = χ' (fold (exchange p))
  rw [fold_exch, he (N17_2Raw.mapsTo_exchange (fold_mem p))]
  show _ = exchange (χ (exchange (exchange (fold p))))
  rw [N3_2.exchange_exchange]

theorem Phi_inj {χ : SphereMap} (hc : ContinuousOn χ (closure half)) (hi : InjOn χ (closure half)) :
    InjOn (Phi χ) {d | d.trace ⊆ closure half} := by
  intro c h1 d h2 h
  have h3 : c.rev.trace ⊆ closure half := by rw [N14_1.trace_rev_eq]; exact h1
  have h4 : d.rev.trace ⊆ closure half := by rw [N14_1.trace_rev_eq]; exact h2
  have h5 : c.rev.map (χ ∘ fold) = d.rev.map (χ ∘ fold) := by
    have := congrArg Curve.rev h
    unfold Phi at this
    rwa [N6_5Fin.rev_rev, N6_5Fin.rev_rev] at this
  rw [map_fold h3, map_fold h4] at h5
  have h6 := congrArg Curve.rev (map_inj' hc hi h3 h4 h5)
  rwa [N6_5Fin.rev_rev, N6_5Fin.rev_rev] at h6

theorem dir_sub (hk : ordinary k) (s : Side) {v : Wall} (hv : v.valid) :
    ∀ᵐ d ∂dirLaw k s v, d.trace ⊆ closure half := by
  have hcl := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  refine (ae_map_iff measurable_shield.aemeasurable hcl).2 ?_
  filter_upwards [dwl_sub ((fam hk).base s v hv)] with W hW
  show W.2.rev.trace ⊆ _
  rw [N14_1.trace_rev_eq]; exact hW.2

/-- **The reversal of a left shield is the reversal of the direct law of the seen wall.** -/
theorem star_iff (hk : ordinary k) (hM : Middle M) (hu : u.valid) :
    Ss k u M ↔ Dd k (u.inSide (incident M (-1))) := by
  have hF := fam hk
  have h1 : Side1 .right M (incident M (-1)) := middle_opp hM .left
  have h1' : Side1 .left (changeEnds M) (incident (changeEnds M) 1) := middle_opp (middle_ends hM) .right
  have hv : (u.inSide (incident M (-1))).valid := inSide_valid (s := .left) hM hu
  obtain ⟨T, h0, hT⟩ := inSide_eq_mv hM .left
  obtain ⟨T', h0', hT'⟩ := inSide_eq_mv (middle_ends hM) .right
  have e1 : shieldLaw k .left u M = (dirLaw k .left (u.inSide (incident M (-1)))).map
      (Phi (incident M (-1)).chart) := by
    rw [show u.inSide (incident M (-1)) = mvU T u from hT u hu]
    exact shieldLaw_eq (fun u hu => hF.base .left u hu) h0 hT h1.emb.cont hu
  have e2 : shieldLaw k .right u.flip (changeEnds M) = (dirLaw k .right (u.inSide (incident M (-1))).flip).map
      (Phi (incident (changeEnds M) 1).chart) := by
    rw [← flip_inSide hM hu, show u.flip.inSide (incident (changeEnds M) 1) = mvU T' u.flip from
      hT' _ (flip_valid hu)]
    exact shieldLaw_eq (fun u hu => hF.base .right u hu) h0' hT' h1'.emb.cont (flip_valid hu)
  have m1 := Phi_meas h1.emb.cont
  have m2 := Phi_meas h1'.emb.cont
  have hm := N17_2Rev.measurable_changeEnds
  have e3 : (shieldLaw k .left u M).map changeEnds =
      ((dirLaw k .left (u.inSide (incident M (-1)))).map changeEnds).map
        (Phi (incident (changeEnds M) 1).chart) := by
    rw [e1, Measure.map_map hm m1, Measure.map_map m2 hm]
    congr 1
    funext d
    exact Phi_ends h1.emb.cont h1'.emb.cont (ends_chart hM) d
  unfold Ss Dd
  rw [e3, e2]
  constructor
  · intro h
    refine map_cancel m2 (Z := {d | d.trace ⊆ closure half})
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet (Phi_inj h1'.emb.cont h1'.emb.inj)
      ?_ (dir_sub hk .right (flip_valid hv)) h
    refine (ae_map_iff hm.aemeasurable (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    exact (dir_sub hk .left hv).mono fun d hd => N17_2Ends.trace_changeEnds_subset hd
  · intro h; rw [h]

end IGBlueprint.Lib.N9_4Fin
