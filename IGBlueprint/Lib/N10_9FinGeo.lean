import IGBlueprint.Lib.N10_9FinMi
import IGBlueprint.Lib.N10_9SpFin
import IGBlueprint.Lib.N13_3FinKer

/-!
# Node 10.9: closeness of the curves near a level

`mid_gp`: the next middle path lies between the shields. `geo_sep`, `geo_wall`, `geo_ps`, `geo_far`: how closeness of two curves,
or of a curve and a wall, near a level follows from closeness of the pairs whose estimates are known.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_4Fin (GP rd Btw)
open IGBlueprint.Lib.N9_3Fin (lg lg_spec logPoint_mem continuous_logPoint)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {p : Profile} {k : ℝ}

/-- The next middle path of a row lies between the shields. -/
theorem mid_gp (hp : p.valid) (hw : p.one = none) (hk : ordinary k) {P : Measure Chain} (hP : StripChain p k P) (j : ℤ) :
    ∀ᵐ X ∂P, (X.old (j + 1), (X.visible p k j).2.1) ∈ GP := by
  have hPp := hP.1
  have h1 := rows_middles p k hp hw hk hP le_rfl (E := fun _ => {x | (x.2, x.1) ∉ GP})
    (fun _ => (measurable_swap N9_4Fin.measurableSet_gp).compl) fun M Z hZ S => ?_
  · have h2 := h1 {(j, 0)}
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one, ENNReal.ofReal_zero] at h2
    exact ae_iff.2 (le_antisymm h2 zero_le)
  · have hpr : IsProbabilityMeasure (rd k Z) := N9_4Fin.rd_prob hk (z := (M, Z)) hZ
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have h2 := (N13_1Fin.P0_mid (N13_3Fin.good_gp hZ) hp hw hk).2
      have h3 : ∀ᵐ x ∂rd k Z, (x, Z) ∈ GP := by
        exact h2.mono fun x hx => N13_3Fin.gp_region (N13_3Fin.gp_usable hZ) hx.1 hx.2
      refine le_trans (le_trans (measure_mono ?_) (ae_iff.1 h3).le) zero_le
      exact fun N hN => hN i hi

/-! ### Short connected sets -/

theorem short_arc (A : ℝ) {ω : ℝ} (hω : 0 < ω) : ∃ η : ℝ, 0 < η ∧ ∀ {h : ℝ} {p q : Sph}, p ∈ closure half →
    q ∈ closure half → dl h p ∈ Wd A → dist (dl h p) (dl h q) < η → ∃ F : Set Sph, IsPreconnected F ∧
      F ⊆ closure half ∧ p ∈ F ∧ q ∈ F ∧ ∀ x ∈ F, dl h x ∈ Wd (A + 1) ∧ dist (dl h p) (dl h x) < ω ∧
        dist (dl h q) (dl h x) < ω := by
  obtain ⟨δ, hδ, H⟩ := log_dist A (show 0 < ω / 3 by positivity)
  obtain ⟨η, hη, H'⟩ := near_dist A (show 0 < min δ (1 / 2) by positivity)
  refine ⟨min η (ω / 3), by positivity, fun {h p q} hp hq hA hd => ?_⟩
  obtain ⟨z, hz, e⟩ := mem_Wd (dl_half hp) hA
  have hq' := dl_half (h := h) hq
  rw [e] at hd
  obtain ⟨n0, n1, h3⟩ := H' z hz _ hq' (hd.le.trans (min_le_left _ _))
  obtain ⟨hw, ew⟩ := lg_spec hq' n0 n1
  set w := lg (dl h q) with hwdef
  have hcv : Convex ℝ Sclosed := by
    have e2 : Sclosed = Complex.imLm ⁻¹' Icc 0 π := rfl
    rw [e2]; exact (convex_Icc 0 π).linear_preimage _
  refine ⟨(fun ζ => dl (-h) (logPoint ζ)) '' segment ℝ z w, ?_, ?_, ⟨z, left_mem_segment ℝ z w, ?_⟩,
    ⟨w, right_mem_segment ℝ z w, ?_⟩, ?_⟩
  · exact (convex_segment z w).isPreconnected.image _ ((dil_cont (-h)).comp continuous_logPoint).continuousOn
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact dl_half (logPoint_mem (hcv.segment_subset hz.1 hw hζ))
  · show dl (-h) (logPoint z) = p
    rw [← e, dl_neg]
  · show dl (-h) (logPoint w) = q
    rw [ew, dl_neg]
  · rintro _ ⟨ζ, hζ, rfl⟩
    have e3 : dl h (dl (-h) (logPoint ζ)) = logPoint ζ := by
      have := dl_neg (-h) (logPoint ζ); rwa [neg_neg] at this
    have hn : ‖z - ζ‖ ≤ ‖z - w‖ := by
      have := norm_sub_le_of_mem_segment hζ
      rwa [norm_sub_rev, norm_sub_rev w z] at this
    have h4 := H z hz ζ (hcv.segment_subset hz.1 hw hζ) (hn.trans (h3.trans (min_le_left _ _)))
    have h5 := (Complex.abs_re_le_norm (z - ζ)).trans (hn.trans (h3.trans (min_le_right _ _)))
    rw [Complex.sub_re] at h5
    have h6 : dist (logPoint z) (dl h q) < ω / 3 := hd.trans_le (min_le_right _ _)
    simp only [e3, e]
    refine ⟨Wd_log.2 ?_, by linarith, ?_⟩
    · have a1 := abs_le.1 h5; have a2 := abs_le.1 hz.2
      rw [abs_lt]; constructor <;> linarith
    · have := dist_triangle (dl h q) (logPoint z) (logPoint ζ)
      rw [dist_comm (dl h q) (logPoint z)] at this
      linarith

/-- The two walls are apart in a window. -/
theorem wall_gap (A : ℝ) : ∃ d : ℝ, 0 < d ∧ ∀ q ∈ closure half, q ∈ Wd A →
    ¬ (infDist q (closure Side.left.physicalRay) ≤ 2 * d ∧ infDist q (closure Side.right.physicalRay) ≤ 2 * d) := by
  set K := logPoint '' win0 A
  have hK : IsCompact K := (isCompact_win0 A).image continuous_logPoint
  set f : Sph → ℝ := fun q => infDist q (closure Side.left.physicalRay) + infDist q (closure Side.right.physicalRay)
  have hf : Continuous f := (continuous_infDist_pt _).add (continuous_infDist_pt _)
  have hne : ∀ s : Side, (closure s.physicalRay).Nonempty := fun s => ⟨pt 0, by rw [closure_ray]; exact Or.inl rfl⟩
  have hpos : ∀ q ∈ K, 0 < f q := by
    rintro _ ⟨z, hz, rfl⟩
    have h0 : ∀ s : Side, 0 ≤ infDist (logPoint z) (closure s.physicalRay) := fun s => infDist_nonneg
    refine lt_of_le_of_ne (add_nonneg (h0 _) (h0 _)) fun h => ?_
    have a1 : infDist (logPoint z) (closure Side.left.physicalRay) = 0 := by
      have := h0 .left; have := h0 .right; have h' : (0 : ℝ) = _ + _ := h; linarith
    have a2 : infDist (logPoint z) (closure Side.right.physicalRay) = 0 := by
      have h' : (0 : ℝ) = _ + _ := h; linarith
    have b1 := ray_im hz.1 ((isClosed_closure.mem_iff_infDist_zero (hne _)).2 a1)
    have b2 := ray_im hz.1 ((isClosed_closure.mem_iff_infDist_zero (hne _)).2 a2)
    rw [b1] at b2
    have : bankCoord Side.left = π ∧ bankCoord Side.right = 0 := ⟨rfl, rfl⟩
    rw [this.1, this.2] at b2
    exact Real.pi_pos.ne' b2
  obtain ⟨m, hm, H⟩ : ∃ m : ℝ, 0 < m ∧ ∀ q ∈ K, m ≤ f q := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => absurd hq (by rw [h]; exact notMem_empty _)⟩
    · obtain ⟨q, hq, h1⟩ := hK.exists_isMinOn h hf.continuousOn
      exact ⟨f q, hpos q hq, fun x hx => h1 hx⟩
  refine ⟨m / 5, by positivity, fun q hq hA hn => ?_⟩
  obtain ⟨z, hz, rfl⟩ := mem_Wd hq hA
  have : m ≤ _ + _ := H _ ⟨z, hz, rfl⟩
  linarith [hn.1, hn.2]

/-! ### Closeness of two curves from closeness of other pairs -/

theorem rep_tr (c : Curve) (t : I) : c.rep t ∈ c.trace := ⟨t, t.2, N17_2Chart.run_coe c t⟩

theorem gp_half {M : Curve} {Z : Shields} (hZ : (M, Z) ∈ GP) (s : Side) : (s.select Z.1 Z.2).trace ⊆ closure half := by
  cases s
  · exact hZ.1.2.chord.2.2
  · exact hZ.2.2.chord.2.2

/-- A point of a curve near a point near the level. -/
theorem mem_pc {A d δ h : ℝ} {s : Side} {M S : Curve} (hn : ¬ Occ S.rep (PC A d δ h s M)) {t : I} {x : Sph}
    (hx : x ∈ M.trace) (hA : dl h (S.rep t) ∈ Wd A) (hd : dist (dl h (S.rep t)) (dl h x) < δ) :
    infDist (dl h (S.rep t)) (closure s.physicalRay) ≤ d := by
  by_contra h1
  exact hn (occ_onP (f := fun t => dl h (S.rep t)).2 ⟨t, hA, ⟨_, ⟨x, hx, rfl⟩, hd⟩, not_le.1 h1⟩)

theorem geo_sep (A : ℝ) : ∃ d₁ : ℝ, 0 < d₁ ∧ ∀ {δ₁ : ℝ}, 0 < δ₁ → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {M : Curve} {Z : Shields} {h : ℝ},
    (M, Z) ∈ GP → (∀ s : Side, ¬ Occ (s.select Z.1 Z.2).rep (PC (A + 1) d₁ δ₁ h s M)) → Ap Z A δ₀ h := by
  obtain ⟨d, hd, H⟩ := wall_gap A
  refine ⟨d, hd, fun {δ₁} hδ₁ => ?_⟩
  obtain ⟨η, hη, H1⟩ := short_arc A hδ₁
  refine ⟨min η d, by positivity, fun {M Z h} hZ hn => ?_⟩
  rintro ⟨t, t', h1, h2, h3⟩
  change dl h (Z.1.rep t) ∈ Wd A at h1
  change dl h (Z.2.rep t') ∈ Wd (A + 1) at h2
  change dist (dl h (Z.1.rep t)) (dl h (Z.2.rep t')) < _ at h3
  have p1 := gp_half hZ .left (rep_tr Z.1 t)
  have p2 := gp_half hZ .right (rep_tr Z.2 t')
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := H1 p1 p2 h1 (h3.trans_le (min_le_left _ _))
  obtain ⟨x, hx, hxM⟩ := sep_shields hZ f1 f2 f3 f4 (rep_tr _ _) (rep_tr _ _)
  obtain ⟨a1, a2, a3⟩ := f5 x hx
  have b1 := mem_pc (hn .left) hxM (wd_mono (by linarith) h1) a2
  have b2 := mem_pc (hn .right) hxM h2 a3
  change infDist (dl h (Z.1.rep t)) _ ≤ d at b1
  change infDist (dl h (Z.2.rep t')) _ ≤ d at b2
  have h4 := h3.trans_le (min_le_right _ _)
  have b3 := infDist_le_infDist_add_dist (s := closure Side.right.physicalRay) (x := dl h (Z.1.rep t)) (y := dl h (Z.2.rep t'))
  exact H _ (dl_half p1) h1 ⟨by linarith, by linarith⟩

theorem geo_wall (A : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ {M : Curve} {Z : Shields} {h : ℝ}, (M, Z) ∈ GP →
    ¬ Occ (zm h M) (OnP (NrP A δ (dl h '' (Z.1.trace ∪ Z.2.trace)))) → ¬ Occ M.rep (FW A δ₂ h) := by
  obtain ⟨η, hη, H1⟩ := short_arc A hδ
  refine ⟨η, hη, fun {M Z h} hZ hn ho => ?_⟩
  obtain ⟨t, h1, y, hy, h2⟩ := (occ_onP (f := fun t => dl h (M.rep t))).1 ho
  have key : ∀ s : Side, y ∈ closure s.physicalRay → False := fun s hs => by
    rw [← dl_rays h s] at hs
    obtain ⟨q, hq, rfl⟩ := hs
    obtain ⟨F, f1, f2, f3, f4, f5⟩ := H1 (hZ.1.1.1.2.2 (rep_tr M t)) (N5_2Fin.ray_closure_half s hq) h1 h2
    obtain ⟨x, hx, hxS⟩ := sep_wall hZ s f1 f2 f3 f4 (rep_tr _ _) hq
    refine hn (occ_onP.2 ⟨t, h1, _, ⟨x, ?_, rfl⟩, (f5 x hx).2.1⟩)
    cases s
    · exact Or.inl hxS
    · exact Or.inr hxS
  exact hy.elim (key .left) (key .right)

theorem geo_ps {A δ₂ d₃ δ₃ h : ℝ} (hd : d₃ + δ₃ ≤ δ₂) {s : Side} {M S : Curve}
    (h1 : ¬ Occ S.rep (PC (A + 1) d₃ δ₃ h s M)) (h2 : ¬ Occ M.rep (FW A δ₂ h)) :
    ¬ Mt (zm h M) (zm h S) (PrP A δ₃) := by
  rintro ⟨t, t', a1, a2, a3⟩
  change dl h (M.rep t) ∈ Wd A at a1
  change dl h (S.rep t') ∈ Wd (A + 1) at a2
  change dist (dl h (M.rep t)) (dl h (S.rep t')) < _ at a3
  have b1 := mem_pc h1 (rep_tr M t) a2 (by rwa [dist_comm])
  have hne : (closure s.physicalRay).Nonempty := ⟨pt 0, by rw [closure_ray]; exact Or.inl rfl⟩
  obtain ⟨y, hy, e⟩ := isClosed_closure.exists_infDist_eq_dist hne (dl h (S.rep t'))
  rw [e] at b1
  refine h2 (occ_onP (f := fun t => dl h (M.rep t)).2 ⟨t, a1, y, mem_Ws s hy, ?_⟩)
  linarith [dist_triangle (dl h (M.rep t)) (dl h (S.rep t')) y]

theorem geo_far (A : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ' : ℝ, 0 < δ' ∧ ∀ {M : Curve} {Z : Shields} {h : ℝ} {s : Side},
    (M, Z) ∈ GP → ¬ Mt (zm h M) (zm h (s.select Z.1 Z.2)) (PrP (A + 1) δ) →
      ∀ t, zm h (s.select Z.1 Z.2) t ∉ NrP A δ' (closure s.opp.physicalRay) := by
  obtain ⟨η, hη, H1⟩ := short_arc A hδ
  refine ⟨η, hη, fun {M Z h s} hZ hn t ht => ?_⟩
  obtain ⟨h1, y, hy, h2⟩ := ht
  rw [← dl_rays h s.opp] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := H1 (gp_half hZ s (rep_tr _ t)) (N5_2Fin.ray_closure_half s.opp hq) h1 h2
  obtain ⟨x, hx, ⟨u, hu, rfl⟩⟩ := sep_far hZ s f1 f2 f3 f4 (rep_tr _ _) hq
  obtain ⟨a1, a2, -⟩ := f5 _ hx
  refine hn ⟨⟨u, hu⟩, t, ?_⟩
  rw [N17_2Chart.run_coe M ⟨u, hu⟩] at a1 a2
  exact ⟨a1, wd_mono (by linarith) h1, by rw [dist_comm] at a2; exact a2⟩

end IGBlueprint.Lib.N10_9Fin
