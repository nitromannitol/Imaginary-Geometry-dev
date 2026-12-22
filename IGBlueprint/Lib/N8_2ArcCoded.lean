import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N17_2

/-! Joining a small initial curve to a curve in a chart close to the identity (node 8.2). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode CursorGeom)
open IGBlueprint.Lib.N8_2PassPrem (codedArc PassCont)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N8_2Prox (Near)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)


private theorem exists_match_of_matchCost_zero {f g : RawCurve} (h : matchCost f g = 0) {η : ℝ}
    (hη : 0 < η) : ∃ e : unitInterval ≃o unitInterval, ∀ u, sdist (f u) (g (e u)) ≤ η := by
  have hne : {r | ∃ e : unitInterval ≃o unitInterval,
      r = sSup (range fun u => sdist (f u) (g (e u)))}.Nonempty := ⟨_, OrderIso.refl _, rfl⟩
  unfold matchCost at h
  obtain ⟨r, ⟨e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne (h.trans_lt hη)
  refine ⟨e, fun u => le_of_lt (lt_of_le_of_lt ?_ hr)⟩
  refine le_csSup ⟨Real.pi, ?_⟩ ⟨u, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact IGBlueprint.Lib.sdist_le_pi _ _

/-- The reparametrisation which spends the first half on `[0,δ]`. -/
private theorem exists_shift_iso (e : unitInterval ≃o unitInterval) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) : ∃ E : unitInterval ≃o unitInterval,
      (∀ t : unitInterval, (t:ℝ) ≤ 1/2 → (E t : ℝ) = 2 * δ * t) ∧
      (∀ t : unitInterval, 1/2 < (t:ℝ) →
        (E t : ℝ) = δ + (1 - δ) * (e (projIcc 0 1 zero_le_one (2 * (t:ℝ) - 1)) : ℝ)) := by
  let φ : unitInterval → ℝ := fun t =>
    if (t:ℝ) ≤ 1/2 then 2 * δ * t
    else δ + (1 - δ) * (e (projIcc 0 1 zero_le_one (2 * (t:ℝ) - 1)) : ℝ)
  have h1δ : 0 < 1 - δ := by linarith
  have hmem : ∀ t, φ t ∈ unitInterval := by
    intro t
    simp only [φ]
    split_ifs with h
    · constructor
      · have := t.2.1; positivity
      · nlinarith [t.2.1]
    · have h0 := (e (projIcc 0 1 zero_le_one (2 * (t:ℝ) - 1))).2
      constructor
      · have := mul_nonneg h1δ.le h0.1; linarith
      · have := mul_le_mul_of_nonneg_left h0.2 h1δ.le; linarith
  have hproj : ∀ t : unitInterval, 1/2 ≤ (t:ℝ) →
      ((projIcc (0:ℝ) 1 zero_le_one (2 * (t:ℝ) - 1) : unitInterval) : ℝ) = 2 * t - 1 := by
    intro t ht
    rw [projIcc_of_mem]
    constructor <;> linarith [t.2.2]
  have hpos : ∀ t : unitInterval, 1/2 < (t:ℝ) →
      0 < (e (projIcc 0 1 zero_le_one (2 * (t:ℝ) - 1)) : ℝ) := by
    intro t ht
    have h0 : (⊥ : unitInterval) < projIcc 0 1 zero_le_one (2 * (t:ℝ) - 1) := by
      show (0:ℝ) < _
      rw [hproj t ht.le]; linarith
    have := e.strictMono h0
    rw [e.map_bot] at this
    exact this
  have hmono : StrictMono φ := by
    intro a b hab
    have hab' : (a:ℝ) < b := hab
    simp only [φ]
    split_ifs with ha hb hb
    · exact mul_lt_mul_of_pos_left hab' (by linarith)
    · have h1 := hpos b (not_le.1 hb)
      have h2 : 2 * δ * (a:ℝ) ≤ δ := by nlinarith
      have h3 := mul_pos h1δ h1
      linarith
    · exact absurd (hab'.le.trans hb) ha
    · have ha' : 1/2 ≤ (a:ℝ) := (not_le.1 ha).le
      have hb' : 1/2 ≤ (b:ℝ) := (not_le.1 hb).le
      have h0 : projIcc (0:ℝ) 1 zero_le_one (2 * (a:ℝ) - 1) < projIcc 0 1 zero_le_one (2 * (b:ℝ) - 1) := by
        show ((projIcc (0:ℝ) 1 zero_le_one (2 * (a:ℝ) - 1) : unitInterval) : ℝ) < _
        rw [hproj a ha', hproj b hb']; linarith
      have h2 : (e (projIcc 0 1 zero_le_one (2 * (a:ℝ) - 1)) : ℝ) <
          e (projIcc 0 1 zero_le_one (2 * (b:ℝ) - 1)) := e.strictMono h0
      have := mul_lt_mul_of_pos_left h2 h1δ
      linarith
  let ψ : unitInterval → unitInterval := fun t => ⟨φ t, hmem t⟩
  have hψ : StrictMono ψ := fun a b h => hmono h
  have hsurj : Function.Surjective ψ := by
    intro y
    by_cases hy : (y:ℝ) ≤ δ
    · have ht0 : 0 ≤ (y:ℝ) / (2 * δ) := div_nonneg y.2.1 (by linarith)
      have ht1 : (y:ℝ) / (2 * δ) ≤ 1/2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      refine ⟨⟨(y:ℝ) / (2 * δ), ht0, by linarith⟩, Subtype.ext ?_⟩
      show φ _ = (y:ℝ)
      simp only [φ, if_pos ht1]
      field_simp
    · have hy' : δ < (y:ℝ) := not_le.1 hy
      have hz0 : 0 < ((y:ℝ) - δ) / (1 - δ) := div_pos (by linarith) h1δ
      have hz1 : ((y:ℝ) - δ) / (1 - δ) ≤ 1 := by
        rw [div_le_one h1δ]; linarith [y.2.2]
      let z : unitInterval := ⟨_, hz0.le, hz1⟩
      set u := e.symm z with hu
      have hu0 : 0 < (u:ℝ) := by
        have h0 : (⊥ : unitInterval) < z := hz0
        have := e.symm.strictMono h0
        rw [e.symm.map_bot] at this
        exact this
      have ht : 1/2 < ((u:ℝ) + 1) / 2 := by linarith
      have htm : ((u:ℝ) + 1) / 2 ∈ unitInterval :=
        ⟨by linarith, by linarith [u.2.2]⟩
      refine ⟨⟨_, htm⟩, Subtype.ext ?_⟩
      show φ _ = (y:ℝ)
      have hp : projIcc (0:ℝ) 1 zero_le_one (2 * (((u:ℝ) + 1) / 2) - 1) = u := by
        have : 2 * (((u:ℝ) + 1) / 2) - 1 = (u:ℝ) := by ring
        rw [this, projIcc_val]
      simp only [φ]
      rw [if_neg (not_le.2 ht), hp, hu, e.apply_symm_apply]
      show δ + (1 - δ) * (((y:ℝ) - δ) / (1 - δ)) = y
      field_simp
      ring
  refine ⟨StrictMono.orderIsoOfSurjective ψ hψ hsurj, fun t ht => ?_, fun t ht => ?_⟩
  · show φ t = _
    simp only [φ, if_pos ht]
  · show φ t = _
    simp only [φ, if_neg (not_le.2 ht)]

private theorem continuous_sdist_pair {X : Type*} [TopologicalSpace X] {f g : X → Sph}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => sdist (f x) (g x) :=
  CurveRepMeasurable.continuous_sdist.comp (hf.prodMk hg)

theorem fd_join_map_le {c₀ c : Curve} {F : C(K,Sph)} {ε : ℝ} (h0 : ∀ z ∈ c₀.trace, sdist z (pt 0) ≤ ε)
    (hc : c.start = pt 0) (hct : c.trace ⊆ closure half) (hF : ∀ z : K, sdist (F z) (z : Sph) ≤ ε)
    (hj : c₀.finish = (mapCurve F c).start) :
    Curve.fd (c₀.join (mapCurve F c)) c ≤ 2 * ε := by
  have hε : 0 ≤ ε := by
    have h := h0 c₀.start ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact (IGBlueprint.Lib.sdist_nonneg _ _).trans h
  set D := mapCurve F c with hD
  set d := N4_6RandomMap.rawImage F c with hd
  have hdval : ∀ u : unitInterval, d u = F ⟨c.rep u, hct (N17_2Chart.rep_mem_trace c u)⟩ := by
    intro u
    rw [hd]
    unfold N4_6RandomMap.rawImage
    rw [dif_pos hct]
    rfl
  have hDd : matchCost D.rep d = 0 := by
    have h1 : Curve.fd (Curve.ofRaw D.rep) (Curve.ofRaw d) = 0 := by
      rw [N17_2Chart.ofRaw_rep]
      show D.fd D = 0
      exact IGBlueprint.Lib.fd_self D
    rwa [IGBlueprint.Lib.fd_ofRaw] at h1
  have hjoin : c₀.join D = Curve.ofRaw (N1_1J.conc (c₀.rep, D.rep)) :=
    (N1_1J.joinC_eq_join hj).symm
  have hcc : Curve.ofRaw c.rep = c := N17_2Chart.ofRaw_rep c
  have hfd : Curve.fd (c₀.join D) c = matchCost (N1_1J.conc (c₀.rep, D.rep)) c.rep := by
    rw [hjoin]
    conv_lhs => rw [← hcc]
    exact IGBlueprint.Lib.fd_ofRaw _ _
  have hj' : c₀.rep 1 = D.rep 0 := by
    rw [← N1_2.run_eq_rep c₀ 1, ← N1_2.run_eq_rep D 0]; exact hj
  have h0rep : c.rep 0 = pt 0 := by rw [← N6_3.start_eq_rep]; exact hc
  refine le_trans ?_ (by linarith : ε ≤ 2 * ε)
  rw [hfd]
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  set η := θ / 2 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨e, he⟩ := exists_match_of_matchCost_zero hDd hη
  have huc : ∃ τ : ℝ, 0 < τ ∧ ∀ u v : unitInterval, |(u:ℝ) - v| < τ → sdist (c.rep u) (c.rep v) < η := by
    have hcont : Continuous fun p : unitInterval × unitInterval => sdist (c.rep p.1) (c.rep p.2) := by
      exact continuous_sdist_pair (c.rep.continuous.comp continuous_fst)
        (c.rep.continuous.comp continuous_snd)
    have h := CompactSpace.uniformContinuous_of_continuous hcont
    obtain ⟨τ, hτ, H⟩ := Metric.uniformContinuous_iff.1 h η hη
    refine ⟨τ, hτ, fun u v huv => ?_⟩
    have hd' : dist (u, v) (v, v) < τ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ (by simpa using hτ)
      rwa [Subtype.dist_eq, Real.dist_eq]
    have h2 := H hd'
    rw [IGBlueprint.Lib.sdist_self, Real.dist_eq, sub_zero,
      abs_of_nonneg (IGBlueprint.Lib.sdist_nonneg _ _)] at h2
    exact h2
  obtain ⟨τ, hτ, huc⟩ := huc
  set δ := min (τ / 2) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδτ : δ < τ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨E, hE1, hE2⟩ := exists_shift_iso e hδ hδ1
  refine IGBlueprint.Lib.matchCost_le _ _ E _ fun t => ?_
  have hval : (N1_1J.conc (c₀.rep, D.rep)) t = N1_1J.concF c₀.rep D.rep t := by
    simp [N1_1J.conc, dif_pos hj']
  rw [hval]
  unfold N1_1J.concF
  split_ifs with ht
  · set u : unitInterval := projIcc 0 1 zero_le_one (2 * (t:ℝ))
    have h1 : sdist (c₀.rep u) (pt 0) ≤ ε := h0 _ (N17_2Chart.rep_mem_trace c₀ u)
    have h2 : sdist (pt 0) (c.rep (E t)) ≤ η := by
      rw [← h0rep]
      refine (huc 0 (E t) ?_).le
      rw [hE1 t ht]
      show |(0:ℝ) - 2 * δ * t| < τ
      rw [zero_sub, abs_neg, abs_of_nonneg (by have := t.2.1; positivity)]
      nlinarith [t.2.1]
    calc sdist (c₀.rep u) (c.rep (E t))
        ≤ sdist (c₀.rep u) (pt 0) + sdist (pt 0) (c.rep (E t)) := IGBlueprint.Lib.sdist_triangle _ _ _
      _ ≤ ε + θ := by linarith
  · have ht' : 1/2 < (t:ℝ) := not_le.1 ht
    set u : unitInterval := projIcc 0 1 zero_le_one (2 * (t:ℝ) - 1) with hu
    have h1 := he u
    have h2 : sdist (d (e u)) (c.rep (e u)) ≤ ε := by
      rw [hdval]; exact hF _
    have h3 : sdist (c.rep (e u)) (c.rep (E t)) ≤ η := by
      refine (huc (e u) (E t) ?_).le
      rw [hE2 t ht', ← hu]
      have h01 := (e u).2
      have : (e u : ℝ) - (δ + (1 - δ) * e u) = -(δ * (1 - e u)) := by ring
      rw [this, abs_neg, abs_of_nonneg (mul_nonneg hδ.le (by linarith [h01.2]))]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hδ.le (by linarith [h01.1])) hδτ
    calc sdist (D.rep u) (c.rep (E t))
        ≤ sdist (D.rep u) (d (e u)) + sdist (d (e u)) (c.rep (E t)) := IGBlueprint.Lib.sdist_triangle _ _ _
      _ ≤ sdist (D.rep u) (d (e u)) + (sdist (d (e u)) (c.rep (e u)) + sdist (c.rep (e u)) (c.rep (E t))) :=
          add_le_add le_rfl (IGBlueprint.Lib.sdist_triangle _ _ _)
      _ ≤ η + (ε + η) := add_le_add h1 (add_le_add h2 h3)
      _ = ε + θ := by rw [hηdef]; ring

end IGBlueprint.Lib.N8_2Arc
