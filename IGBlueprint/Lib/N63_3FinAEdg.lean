import IGBlueprint.Lib.N63_3FinARec
import IGBlueprint.Lib.N15_1Grow
import IGBlueprint.Lib.N57_1Fin

/-!
# Node 63.3: the cut of the lower disk visits both half-lines

`ray_ae`: the chord of the critical pair visits both half-lines at arbitrarily early times (15.1). `edge_pos`: so each hull of it has a real point on both
sides. `phi_foot`: in the lower disk the switch is a finite point of the wall of its side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_2Fin (vp Fc)
open IGBlueprint.Lib.N29_4Fin (Kf)
open IGBlueprint.Lib.N50_2Fin (Fits Stg)
open IGBlueprint (criticalStage)
open IGBlueprint.Host (cut driver toV)
open IGBlueprint.Lib.N36_2Fin (usr usr_mem usr_inv)

variable {d : Host} {s : Side} {K : ℝ}

theorem ray_ae (hK : 4 < K) : ∀ᵐ g ∂(criticalPair K).field K, RayStart (graphPath K (criticalPair K) g) := by
  have hK0 : 0 < K := by linarith
  have hw := N42_4Fin.crit_legal hK
  refine N57_1Fin.of_graph hK0 hw.1 (N15_6.fieldGraph_graphPath hK0 hw.1) ?_
  filter_upwards [(n15_1 K hK).1 (criticalPair K) (N5_2.ready_of_legal hw)] with c h
  refine (h.2 fun s => ?_).1
  have h1 := N42_4Fin.crit_gt hK
  have h2 : crit K < avoid K := by unfold crit avoid; linarith
  show (Word.adjacent (crit K) (crit K)).cum s 0 ∈ _
  rw [N3_2.cum_adjacent_side _ _ _ le_rfl]
  cases s <;> exact ⟨h1, h2⟩

/-- **Both extents of a hull are positive.** -/
theorem edge_pos {A : Curve} {b : Stage} {T : ℝ≥0} (F : Fits A b T) (hr : RayStart b.path) (e : Side) : 0 < (vp A).extent e 1 := by
  have hg := F.good.1
  have hW : Continuous b.W := F.good.2.2.1.1
  have hN : N16_1Fin.Nice b := N16_1Fin.nice_of_goodSt F.good
  obtain ⟨φ, h⟩ := N33_1FinHo.clocked hN
  have hgrow : ∀ {r u : ℝ≥0}, r < u → ¬ b.η '' Icc r u ⊆ b.η '' Icc 0 r ∪ {z | z.im = 0} := fun {r u} hru =>
    N15_1.eta_grows hg.1 hW F.good.2.2.2 hru (by rw [F.good.2.1]; exact ENNReal.coe_lt_top)
  obtain ⟨hu0, hu1⟩ := usr_mem T.coe_nonneg
  have z0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have φ0 := N33_1FinHo.clock_zero h
  -- the clock is positive at the time of the hull
  have hpos : 0 < φ (usr T) := by
    refine lt_of_le_of_ne (h.maps hu0).1 fun e0 => hgrow F.pos ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' := usr_mem t.coe_nonneg
    have hle : usr t ≤ usr T := by
      have h1 : (t : ℝ) ≤ T := by exact_mod_cast ht.2
      unfold usr
      rw [div_le_div_iff₀ (by linarith [t.coe_nonneg]) (by linarith [T.coe_nonneg])]
      nlinarith [t.coe_nonneg, T.coe_nonneg]
    have h2 : φ (usr t) = φ 0 := le_antisymm ((h.mono ht'.1 hu0 hle).trans (by rw [← e0, φ0])) (h.mono z0 ht'.1 ht'.1.1)
    have h3 := h.run _ ht'.1
    rw [h2, h.run 0 z0] at h3
    have h4 : ∀ x : ℝ≥0, b.fromTime (usr x) = pt (b.η x) := fun x => by
      unfold Stage.fromTime
      rw [ite_eq_left (usr_mem x.coe_nonneg).2, usr_inv x.coe_nonneg, Real.toNNReal_coe]
    have h5 : b.fromTime 0 = pt (b.η 0) := by
      have := h4 0
      rwa [show usr ((0 : ℝ≥0) : ℝ) = 0 by simp [usr]] at this
    rw [h5, h4 t] at h3
    exact Or.inl ⟨0, ⟨le_rfl, le_rfl⟩, OnePoint.coe_injective h3⟩
  obtain ⟨r, hr1, x, hx, hxr⟩ := hr e _ hpos
  obtain ⟨u, hu, rfl⟩ := h.surj ⟨hr1.1.le, hr1.2.le.trans (min_le_right _ _)⟩
  have huT : u < usr T := by
    by_contra hn
    exact absurd (h.mono hu0 hu (not_lt.1 hn)) (not_le.2 (hr1.2.trans_le (min_le_left _ _)))
  have hu1' : u < 1 := huT.trans hu1
  have hd0 : 0 ≤ u / (1 - u) := div_nonneg hu.1 (by linarith)
  set t : ℝ≥0 := (u / (1 - u)).toNNReal with ht
  have hxt : b.η t = (x : ℂ) := by
    rw [h.run u hu] at hxr
    unfold Stage.fromTime at hxr
    rw [ite_eq_left hu1'] at hxr
    exact (OnePoint.coe_injective hxr).symm
  have htT : t < T := by
    rw [← NNReal.coe_lt_coe, ht, Real.coe_toNNReal _ hd0]
    have h1 : (T : ℝ) = usr T / (1 - usr T) := (usr_inv T.coe_nonneg).symm
    rw [h1, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  by_contra hn
  have hn' : (vp A).extent e 1 < e.sign * x := (not_lt.1 hn).trans_lt hx
  obtain ⟨ρ, hρ, hdj⟩ := N29_4Fin.free F.cut.valid hn'
  rw [F.hull, F.hullT F.pos] at hdj
  -- the path leaves the line near this time
  have hc : b.η ⁻¹' ball (x : ℂ) ρ ∈ 𝓝 t := F.etaC.continuousAt.preimage_mem_nhds (by rw [hxt]; exact ball_mem_nhds _ hρ)
  obtain ⟨u', hu', hsub⟩ := exists_Ico_subset_of_mem_nhds hc ⟨T, htT⟩
  obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min hu' htT)
  refine hgrow hv1 ?_
  rintro _ ⟨τ, hτ, rfl⟩
  refine Or.inr ?_
  by_contra him
  have h1 : 0 < (b.η τ).im := lt_of_le_of_ne (hg.2.1 τ (by rw [F.good.2.1]; exact le_top)) (Ne.symm him)
  have hτu : τ < min u' T := hτ.2.trans_lt hv2
  exact disjoint_left.1 hdj (hsub ⟨hτ.1, hτu.trans_le (min_le_left _ _)⟩)
    ⟨h1, Or.inl (subset_closure ⟨τ, ⟨zero_le, (hτu.trans_le (min_le_right _ _)).le⟩, rfl⟩)⟩

/-- **Both extents of the cut of a host.** -/
def Edg (d : Host) : Prop := ∀ e, 0 < (vp (cut d)).extent e 1

theorem edg_host (I : Inp) : Every Edg := by
  intro K z L R hK hR
  filter_upwards [N50_2Fin.mk_ae I K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR, N50_2Fin.blo_ae I K z L R hK hR,
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (N50_2Fin.rv_ae I hK),
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (N50_2Fin.stg_ae hK.1),
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (I.h483 K hK).1,
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (ray_ae hK.1)] with h hM hS hB hV hG hf hr i j hc
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q, θ, B⟩ := hB i j hc
  have G := hG j _ S.walls S.scaled
  obtain ⟨s, C⟩ := N50_2Fin.cfg_of M hc S B
  obtain ⟨r₁, T⟩ := N50_2Fin.tip_of B C
  obtain ⟨A₀, V⟩ := hV j _ S.walls S.scaled
  have hqV : (hst K z L R h i j).qV ∈ H := by
    obtain ⟨g1, g2⟩ := N50_2Fin.chart_mem S.walls.1.1 (show (hst K z L R h i j).z ∈ points ((hst K z L R h i j).V.window (hst K z L R h i j).u) by
      rw [N34_5FinPrj.points_window]; exact ⟨_, S.z_mem, sub_add_cancel _ _⟩)
    have h1 : ∃ x, x ∈ half ∧ (hst K z L R h i j).inV x = pt (hst K z L R h i j).z := ⟨_, N63_1Fin.exch_up g1, by
      show (hst K z L R h i j).V.chartAt _ (exchange (exchange _)) = _
      rw [N3_2.exchange_exchange]; exact g2⟩
    obtain ⟨⟨w, hw, e⟩, -⟩ := Classical.epsilon_spec h1
    show value (InverseOn (hst K z L R h i j).inV half (pt (hst K z L R h i j).z)) ∈ H
    rw [show InverseOn (hst K z L R h i j).inV half (pt (hst K z L R h i j).z) = pt w from e.symm]; exact hw
  obtain ⟨t1, t2⟩ := V.time hqV
  obtain ⟨T₀, F, -, -⟩ := N50_2Fin.ident G.good G.path B.cho.prj V.pole (hf j _ S.walls S.scaled).2.2.2 hqV t1 t2 S.bdd
  exact edge_pos F (by rw [G.path]; exact hr j _ S.walls S.scaled)

/-- **In the lower disk the switch is a finite point of the wall of its side.** -/
theorem phi_foot (C : Ctx d) (E : Edg d) (s : Side) : ∃ φ ∈ s.ray, N63_1Fin.Phi d (foot d s) = realPt φ := by
  have hs := N63_1Fin.sign_opp s
  set p : ℝ := s.opp.sign * (vp (cut d)).extent s.opp 1 with hp
  have h1 : toV d (realPt (depth d s.opp)) = realPt p := by
    show (cut d).hydroChart (translate (driver d) (realPt ((cut d).endImage s.opp - driver d))) = _
    rw [N7_3Fin.translate_realPt, sub_add_cancel, C.S.bdd.f_line, N48_2Fin.Fc_eq, ← N48_2Fin.vp_edge, N29_8Fin.Fi_edge C.S.bdd.valid]
    rfl
  have hp1 : s.sign * p < 0 := by
    rw [hp, hs, ← mul_assoc, mul_neg, N63_1Fin.sign_mul]; linarith [E s.opp]
  have hp0 : p ≠ 0 := fun h => by rw [h, mul_zero] at hp1; exact lt_irrefl _ hp1
  refine ⟨-p⁻¹, ?_, ?_⟩
  · show 0 < s.sign * -p⁻¹
    cases s
    · have h2 : (-1 : ℝ) * p < 0 := hp1
      have := inv_pos.2 (show 0 < p by linarith)
      show 0 < (-1 : ℝ) * -p⁻¹; linarith
    · have h2 : (1 : ℝ) * p < 0 := hp1
      have := inv_lt_zero.2 (show p < 0 by linarith)
      show 0 < (1 : ℝ) * -p⁻¹; linarith
  · show exchange (toV d (exchange (exchange (realPt (depth d s.opp))))) = _
    rw [N3_2.exchange_exchange, h1]
    exact N9_4Fin.exch_real hp0

end IGBlueprint.Lib.N63_3Fin
