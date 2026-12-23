import IGBlueprint.Lib.N50_2FinTip
import IGBlueprint.Lib.N50_2FinCri

/-!
# Node 50.2: the chord of the lower disk restarts when it swallows the first label

`resStep`: the step `ResStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj Lnk fw vis Fit fld trv)

/-- A word with one weight on each side. -/
theorem legal_one {x y c : ℝ} (hc : -2 < c) (h : (⟨[(x, c)], [(y, c)]⟩ : Word).ordered) : (⟨[(x, c)], [(y, c)]⟩ : Word).legal := by
  refine ⟨h, fun s r _ => ?_⟩
  cases s
  · show -2 < ∑ i : Fin 1, _
    rw [Fin.sum_univ_one]
    split_ifs
    · exact hc
    · norm_num
  · show -2 < ∑ i : Fin 1, _
    rw [Fin.sum_univ_one]
    split_ifs
    · exact hc
    · norm_num

/-- **The restart**: the time at which the chord swallows the label, its future, its chart, and its clock. -/
structure Swi (d : Host) (Q : ℝ → ℝ) (T₀ : ℝ≥0) : Prop where
  pos : 0 < T₀
  good : criticalStage d.K d.v ∈ StrongMarkov.GoodSt
  fut : closing d = (criticalStage d.K d.v).liftedFuture T₀
  chart : EqOn (toV d) ((criticalStage d.K d.v).zipChart T₀) (closure half)
  clk : ∃ φ, N17_3Fin.Clocked (graphPath d.K (criticalPair d.K) d.v) (criticalStage d.K d.v).fromTime φ ∧
    φ (N36_2Fin.usr T₀) = Q ((pairedFill d.K d.v).firstTime {pt d.qV})

/-- **The chord of the lower disk restarts**, for one host. -/
theorem res_det {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} {Q : ℝ → ℝ} {θ : unitInterval → ℝ} (hK : narrow d.K) (M : Mk d q L R a b)
    (hc : d.clean) (S : Site d) (B : Blo d Q θ) (G : Stg d.K d.v) (V : ∃ A₀, Rv A₀ (pairedFill d.K d.v))
    (hf : (pairedFill d.K d.v).fillsBefore half pole) (h2K : 2 < d.k)
    (h0 : (d.C.traversalOf d.z (d.c.side d.z .right)).times (pt 0) = {0}) : resolved d ∧ ∃ T₀, Swi d Q T₀ := by
  obtain ⟨s, C⟩ := cfg_of M hc S B
  obtain ⟨r₁, T⟩ := tip_of B C
  have DC : d.c.onDisks d.k (d.b.walls d.i) d.z .right := by
    have := M.geo.many h2K a .right
    rw [M.wz, M.z] at this; exact this
  have hcpt : IsCompact (closure (points d.C.dom)) := (DC.2.2 _ hc.2.1).1
  obtain ⟨g, N⟩ : ∃ g, Lnk (d.C.traversalOf d.z (d.c.side d.z .right)) d.inC (fw d.c d.z) (vis d.C d.z) g := by
    have := N36_2Fin.link M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)
    rw [M.z] at this; exact this
  obtain ⟨ha, -⟩ := tip_a B C T N
  have hne := tip_ne N hcpt
  have hw := a_ne_w B C T N hc.2.2.2.1 h0
  obtain ⟨A₀, V⟩ := V
  have hqV : d.qV ∈ H := by
    obtain ⟨g1, g2⟩ := chart_mem S.walls.1.1 (show d.z ∈ points (d.V.window d.u) by
      rw [N34_5FinPrj.points_window]; exact ⟨d.z - d.u, S.z_mem, sub_add_cancel _ _⟩)
    have h1 : ∃ x, x ∈ half ∧ d.inV x = pt d.z := ⟨_, exch_half g1, by
      show d.V.chartAt d.u (exchange (exchange _)) = _
      rw [N3_2.exchange_exchange]; exact g2⟩
    obtain ⟨⟨w, hw, e⟩, -⟩ := Classical.epsilon_spec h1
    show value (InverseOn d.inV half (pt d.z)) ∈ H
    rw [show InverseOn d.inV half (pt d.z) = pt w from e.symm]; exact hw
  obtain ⟨t1, t2⟩ := V.time hqV
  obtain ⟨T₀, F, e1, e2, e3⟩ := ident_clk G.good G.path B.cho.prj V.pole hf hqV t1 t2 S.bdd
  have hA : d.inV (pt ((stage d).η T₀)) = d.a := by
    show d.inV (pt ((criticalStage d.K d.v).η T₀)) = d.a
    rw [← e2, ← C.eq, T.run, C.img, ha]
  have hη : (criticalStage d.K d.v).η T₀ ≠ d.qV := fun h => by
    refine hne ?_
    rw [← hA]
    show d.inV (pt ((criticalStage d.K d.v).η T₀)) = _
    rw [h, C.lab]
  obtain ⟨o, gr⟩ := G.gra d.qV hqV T₀ e1 hη
  obtain ⟨BB, hp⟩ := G.sle
  have et : d.τ = T₀ := F.cap
  have ed : driver d = (criticalStage d.K d.v).W T₀ := by unfold driver; rw [et]; rfl
  have ew : word d = (criticalStage d.K d.v).reword (criticalPair d.K) T₀ := by
    rw [F.word hp]; unfold word depth; rw [ed]; rfl
  have ef : field d = (criticalStage d.K d.v).active d.K d.v T₀ := by
    rw [← F.field d.K d.v]; unfold field; rw [ed]; rfl
  have ec : closing d = (criticalStage d.K d.v).liftedFuture T₀ := by
    unfold closing; rw [ew, ef]; exact gr
  have eV : EqOn (toV d) ((criticalStage d.K d.v).zipChart T₀) (closure half) := by
    unfold toV; rw [ed]; exact F.chartC
  obtain ⟨p1, p2, p3, p4⟩ := split_path G.good F.pos
  have m0 : pt 0 ∈ closure half := StrongMarkov.pt_mem_closure_half' le_rfl
  have hd := F.mem
  refine ⟨?_, T₀, F.pos, G.good, ec, eV, e3⟩
  refine ⟨S.q_mem, hqV, S.walls, hw, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, G.good.1, ?_⟩
  · exact disk_chart C S.bdd (driver d)
  · show d.inV (toV d (pt 0)) = _
    rw [eV m0, p3]; exact hA
  · show d.inV (toV d pole) = _
    rw [eV N1_1.pole_mem_closure_half, p4]; rfl
  · rw [← ew] at o
    exact legal_one (N42_4Fin.crit_gt hK.1) o
  · show (cut d).endImage .left - driver d ≤ 0
    rw [ed]; exact sub_nonpos.2 hd.1
  · show 0 ≤ (cut d).endImage .right - driver d
    rw [ed]; exact sub_nonneg.2 hd.2
  · exact sub_lt_sub_right F.lt _
  · have hh := S.bdd.hydroAt.hydro
    rw [← S.bdd.hydroAt.ext] at hh
    exact hh
  · rw [ec, et, N17_2Chart.map_congr p2 eV]
    exact p1

/-- **The chord of the lower disk restarts when it swallows the first label.** -/
theorem resStep : ResStep := by
  intro I K z L R hK hR
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  have hv := (I.h483 K hK).1
  have hu : ∀ i, ∀ᵐ h ∂N28_4Fin.plaw (N28_4Fin.sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l →
      (trv (dual K) (z i) l h).times (pt 0) = {0} := fun i => by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i),
      N36_2Fin.ae_fit I.h343 I.h344 hK.1 (hR.two i) (N48_3Fin.bare_zero hK hF)] with h h1 h2 l hl
    rw [h1 l hl]; exact h2 l hl
  filter_upwards [mk_ae I K z L R hK hR, siteStep I K z L R hK hR, blo_ae I K z L R hK hR,
    ae_all_iff.2 fun j => low_ae I hK (hR.two j) (rv_ae I hK),
    ae_all_iff.2 fun j => low_ae I hK (hR.two j) (stg_ae hK.1),
    ae_all_iff.2 fun j => low_ae I hK (hR.two j) hv, ae_all_iff.2 hu] with h hM hS hB hV hG hf h0 i j hc
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q, θ, B⟩ := hB i j hc
  exact (res_det hK M hc S B (hG j _ S.walls S.scaled) (hV j _ S.walls S.scaled) (hf j _ S.walls S.scaled).2.2.2 (N48_1Fin.dual_wide hK)
    (h0 i _ ⟨hc.2.1, hc.2.2.1⟩)).1

end IGBlueprint.Lib.N50_2Fin
