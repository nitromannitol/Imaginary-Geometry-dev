import IGBlueprint.Lib.N50_2FinChd
import IGBlueprint.Lib.N50_2FinJoi
import IGBlueprint.Lib.N63_1FinUms
import IGBlueprint.Lib.N11_3FinStp

/-!
# Node 50.2: the band inside the common disk

`band_move`: a chord of the half-plane with its two boundary paths, moved to a Jordan disk by a chart. `swi_ae`, `clo_ends`: the closing chord is the
future of the critical stage. `one_ae`: the band of the first chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Pre gaps band_pre gap_sub pre_map closed_map closed_eq Emb walk_closed)
open IGBlueprint.Lib.N36_2Fin (Fit)
open IGBlueprint.Lib.N63_1Fin (Arcs outer arcsStep)

local notation "I" => unitInterval

/-- The two boundary paths of the closing chord. -/
def bnk (d : Host) : BankPair := fun s => outer d.K (depth d) (field d) s

/-- **A chord with its boundary paths, moved by a chart.** -/
theorem band_move {F : SphereMap} {U : Region} {a b : Sph} {c : Curve} {Z : BankPair} (hF : StripChart F U a b) (hU : U ⊆ half)
    (hZ : frontierOrder (Z .left) (Z .right) (c.map exchange)) (h0 : c.start = pt 0) (h1 : c.finish = pole) (hc : c.trace ⊆ closure half) :
    Pre (Z.projected (F ∘ exchange)) ((fun C => C.image (F ∘ exchange)) '' gaps Z) (c.map F) ∧
      (Z.projected (F ∘ exchange)).closed ⊆ closure U ∧ ∀ C ∈ gaps Z, (C.image (F ∘ exchange)).U ⊆ U := by
  have hcE := N17_2Rev.continuous_exchange
  have hG := N15_7Fin.chart_exchange hF
  obtain ⟨e0, e1⟩ := N43_4Fin.map_ends hc hcE.continuousOn
  rw [h0, N33_1Fin.exchange_zero] at e0
  rw [h1, N33_1Fin.exchange_pole] at e1
  have hP := band_pre hZ e0 e1
  have hcl : Z.closed ⊆ closure half := by
    rw [closed_eq hP]
    refine union_subset (iUnion₂_subset fun C hC => (gap_sub hC).1.trans subset_closure) (union_subset ?_ ?_)
    · exact hZ.2.2.1.2.2
    · exact hZ.2.2.2.1.2.2
  have hE : Emb (F ∘ exchange) Z (gaps Z) := by
    refine ⟨hG.1.1.2.mono hcl, hG.2.mono hcl, fun C hC hp => ?_, fun C hC z hz => ?_⟩
    · obtain ⟨z, -, e⟩ := (gap_sub hC).1 hp; exact OnePoint.coe_ne_infty z e
    · have h3 : (F ∘ exchange) (pt z) ∈ half := hU (hG.1.1.1.2.2.1.mapsTo ((gap_sub hC).1 hz))
      have h4 : (F ∘ exchange) (pt z) ≠ pole := fun h => by
        rw [h] at h3
        obtain ⟨v, -, e⟩ := h3; exact OnePoint.coe_ne_infty v e
      exact ⟨h4, hG.1.1.1.2.2.2.2 z ((gap_sub hC).1 hz) h4⟩
  have h2 := pre_map hP hE
  have e3 : (c.map exchange).map (F ∘ exchange) = c.map F := by
    rw [N17_2Chart.map_map (K := closure half) isClosed_closure.isCompact isClosed_closure.isCompact hc hcE.continuousOn N3_2.mapsTo_exchange hG.1.1.2]
    congr 1; funext x; show F (exchange (exchange x)) = _; rw [N3_2.exchange_exchange]
  rw [e3] at h2
  refine ⟨h2, ?_, fun C hC => ?_⟩
  · rw [closed_map hP hE]
    rintro _ ⟨x, hx, rfl⟩
    exact (hG.1.1.1.2.2.1.mapsTo.closure_of_continuousOn hG.1.1.2) (hcl hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact hG.1.1.1.2.2.1.mapsTo ((gap_sub hC).1 hx)

/-- **The closing chord is a future of the critical stage.** -/
theorem swi_ae (A : Inp) : Every fun d => ∃ Q T₀, Swi d Q T₀ := by
  intro K z L R hK hR
  have hF := N48_3Fin.fill_dev hK.1 A.h362
  have hv := (A.h483 K hK).1
  have h2K := N48_1Fin.dual_wide hK
  have hu : ∀ i, ∀ᵐ h ∂N28_4Fin.plaw (N28_4Fin.sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l →
      (N36_2Fin.trv (dual K) (z i) l h).times (pt 0) = {0} := fun i => by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i),
      N36_2Fin.ae_fit A.h343 A.h344 hK.1 (hR.two i) (N48_3Fin.bare_zero hK hF)] with h h1 h2 l hl
    rw [h1 l hl]; exact h2 l hl
  filter_upwards [mk_ae A K z L R hK hR, siteStep A K z L R hK hR, blo_ae A K z L R hK hR,
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) (rv_ae A hK),
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) (stg_ae hK.1),
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) hv, ae_all_iff.2 hu] with h hM hS hB hV hG hf h0 i j hc
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q, θ, B⟩ := hB i j hc
  obtain ⟨-, T₀, W⟩ := res_det hK M hc S B (hG j _ S.walls S.scaled) (hV j _ S.walls S.scaled) (hf j _ S.walls S.scaled).2.2.2 h2K
    (h0 i _ ⟨hc.2.1, hc.2.2.1⟩)
  exact ⟨Q, T₀, W⟩

theorem clo_ends {d : Host} {Q : ℝ → ℝ} {T₀ : ℝ≥0} (W : Swi d Q T₀) :
    (closing d).start = pt 0 ∧ (closing d).finish = pole ∧ (closing d).trace ⊆ closure half := by
  obtain ⟨f, ψ, f1, f2, f3, f4, f5, f6, -, -⟩ := fut_run W.good W.pos
  obtain ⟨g1, g2⟩ := N11_3Fin.ends_ofFun f1
  rw [W.fut, f2, g1, g2, f3, f4, N5_2.trace_ofFun f1]
  exact ⟨rfl, rfl, by rintro _ ⟨u, hu, rfl⟩; exact f6 u hu⟩

/-- The common disk is in the half-plane. -/
theorem Fra.sub {d : Host} {F : SphereMap} {C : Chamber} (hF : Fra d F C) : C.U ⊆ half := fun y hy => by
  obtain ⟨v, -, e⟩ := hF.comp
  rw [e] at hy
  exact (connectedComponentIn_subset _ _ hy).1

/-- **The band inside the common disk.** -/
structure One (d : Host) (F : SphereMap) (C : Chamber) (Z : BankPair) (G : Set Chamber) : Prop where
  eq : Z = (bnk d).projected (F ∘ exchange)
  pre : Pre Z G ((closing d).map F)
  sub : Z.closed ⊆ closure C.U
  ins : ∀ T ∈ G, T.U ⊆ C.U
  gap : ∀ T ∈ G, ∃ B ∈ gaps (bnk d), T = B.image (F ∘ exchange)

theorem one_ae (A : Inp) : Every fun d => ∀ F C, Fra d F C → ∃ Z G, One d F C Z G := by
  intro K z L R hK hR
  filter_upwards [swi_ae A K z L R hK hR, arcsStep A K z L R hK hR] with h h1 h2 i j hc F C hF
  obtain ⟨Q, T₀, W⟩ := h1 i j hc
  obtain ⟨e0, e1, e2⟩ := clo_ends W
  obtain ⟨a, b, c⟩ := band_move (Z := bnk (hst K z L R h i j)) hF.strip hF.sub (h2 i j hc).band e0 e1 e2
  exact ⟨_, _, rfl, a, b, by rintro _ ⟨B, hB, rfl⟩; exact c B hB, by rintro _ ⟨B, hB, rfl⟩; exact ⟨B, hB, rfl⟩⟩

end IGBlueprint.Lib.N50_2Fin
