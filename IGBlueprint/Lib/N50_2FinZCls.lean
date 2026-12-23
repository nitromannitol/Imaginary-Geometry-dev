import IGBlueprint.Lib.N50_2FinZPrd
import IGBlueprint.Lib.N50_2FinZStc
import IGBlueprint.Lib.N50_2FinZHst
import IGBlueprint.Lib.N50_2FinZOnd
import IGBlueprint.Lib.N50_2FinYBlk

/-!
# Node 50.2, step `LastStep`: the closing chords of two hosts with the same disks

`Rdy`: what is used of one host. `clo_swe`: the closing chord is the future of the critical stage at the swallowing time of the label.
`closing_dil`: two hosts with the same first label and the same lower disk (with two other marks) have the same closing chord up to a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj Lnk fw vis)

/-- What is used of one host. -/
structure Rdy (d : Host) : Prop where
  narrow : narrow d.K
  clean : d.clean
  mks : ∃ q L R a b, Mk d q L R a b
  site : Site d
  blo : ∃ Q θ, Blo d Q θ
  stg : Stg d.K d.v
  rv : ∃ A₀, Rv A₀ (pairedFill d.K d.v)
  fills : (pairedFill d.K d.v).fillsBefore half pole
  zero : (d.C.traversalOf d.z (d.c.side d.z .right)).times (pt 0) = {0}

/-- **The restart at the swallowing time.** -/
theorem clo_swe {d : Host} (R : Rdy d) : d.qV ∈ H ∧ d.inV (pt d.qV) = pt d.z ∧
    ∃ T : ℝ≥0, 0 < T ∧ swE d.qV (criticalStage d.K d.v) = T ∧ closing d = (criticalStage d.K d.v).liftedFuture T := by
  obtain ⟨hK, hc, ⟨q, L, R', a, b, M⟩, S, ⟨Q, θ, B⟩, G, ⟨A₀, V⟩, hf, h0⟩ := R
  have h2K : 2 < d.k := N48_1Fin.dual_wide hK
  obtain ⟨s, C⟩ := cfg_of M hc S B
  obtain ⟨r₁, T⟩ := tip_of B C
  have DC := M.right h2K
  have hcpt : IsCompact (closure (points d.C.dom)) := (DC.2.2 _ hc.2.1).1
  obtain ⟨g, N⟩ : ∃ g, Lnk (d.C.traversalOf d.z (d.c.side d.z .right)) d.inC (fw d.c d.z) (vis d.C d.z) g := by
    have := N36_2Fin.link M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)
    rw [M.z] at this; exact this
  obtain ⟨ha, -⟩ := tip_a B C T N
  have hne := tip_ne N hcpt
  have hqV : d.qV ∈ H := by
    obtain ⟨g1, g2⟩ := chart_mem S.walls.1.1 (show d.z ∈ points (d.V.window d.u) from phy.2 S.z_mem)
    have h1 : ∃ x, x ∈ half ∧ d.inV x = pt d.z := ⟨_, exch_half g1, by
      show d.V.chartAt d.u (exchange (exchange _)) = _
      rw [N3_2.exchange_exchange]; exact g2⟩
    obtain ⟨⟨w, hw, e⟩, -⟩ := Classical.epsilon_spec h1
    show value (InverseOn d.inV half (pt d.z)) ∈ H
    rw [show InverseOn d.inV half (pt d.z) = pt w from e.symm]; exact hw
  obtain ⟨t1, t2⟩ := V.time hqV
  obtain ⟨T₀, F, e1, e2, -⟩ := ident_clk G.good G.path B.cho.prj V.pole hf hqV t1 t2 S.bdd
  have hA : d.inV (pt ((stage d).η T₀)) = d.a := by
    show d.inV (pt ((criticalStage d.K d.v).η T₀)) = d.a
    rw [← e2, ← C.eq, T.run, C.img, ha]
  have hη : (criticalStage d.K d.v).η T₀ ≠ d.qV := fun h => by
    refine hne ?_
    rw [← hA]
    show d.inV (pt ((criticalStage d.K d.v).η T₀)) = _
    rw [h, C.lab]
  obtain ⟨-, gr⟩ := G.gra d.qV hqV T₀ e1 hη
  obtain ⟨BB, hp⟩ := G.sle
  have ed : driver d = (criticalStage d.K d.v).W T₀ := by unfold driver; rw [show Host.τ d = T₀ from F.cap]; rfl
  have ew : word d = (criticalStage d.K d.v).reword (criticalPair d.K) T₀ := by
    rw [F.word hp]; unfold word depth; rw [ed]; rfl
  have ef : field d = (criticalStage d.K d.v).active d.K d.v T₀ := by
    rw [← F.field d.K d.v]; unfold field; rw [ed]; rfl
  exact ⟨hqV, C.lab, T₀, F.pos, e1, by unfold closing; rw [ew, ef]; exact gr⟩

/-- **A lower disk of a host**, as a lens of its contour. -/
theorem mk_len {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} (M : Mk d q L R a b) (h2K : 2 < d.k) {l : Lens}
    (hl : l.atWalls d.k (d.b.walls d.j) .left) : LowY.Len d.c d.u d.k (d.b.walls d.j) .left l := by
  obtain ⟨e, e', W, F, -, -⟩ := M.geo.world
  have hu : d.u ∈ range q := ⟨b, M.u⟩
  obtain ⟨t1, t2⟩ := thr F hu
  exact ⟨F.area, t2, M.left h2K, side_eq W M.sites.dy F hu .left, hl⟩

theorem inV_scale {d e : Host} {s : ℝ} (hs : 0 < s) (vd : d.V.valid) (ve : e.V.valid)
    (hx : ∀ x ∈ H, e.V.project x + e.u = d.V.project (s * x) + d.u) {y : ℂ} (hy : y ∈ H) :
    d.inV (pt (((s⁻¹ : ℝ) : ℂ) * y)) = e.inV (pt y) := by
  have h0 : y ≠ 0 := fun h => by rw [h] at hy; exact lt_irrefl (0:ℝ) hy
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  obtain ⟨w, hw, ew⟩ : exchange (pt y) ∈ half := exch_half ⟨y, hy, rfl⟩
  have e1 : exchange (pt (((s⁻¹ : ℝ) : ℂ) * y)) = pt (s * w) := by
    have h1 := N17_2Rev.dilation_exchange hs (pt y)
    rw [← ew] at h1
    exact h1.symm
  show d.V.chartAt d.u (exchange _) = e.V.chartAt e.u (exchange _)
  rw [e1, ← ew]
  have hw' : (s * w : ℂ) ∈ H := N36_2Fin.Scl.smul_H hs hw
  exact (N34_5FinPrj.chartAt_pt vd d.u hw').trans ((congrArg pt (hx w hw).symm).trans (N34_5FinPrj.chartAt_pt ve e.u hw).symm)

/-- **The closing chords of two hosts with the same lower disk.** -/
theorem closing_dil {d e : Host} (Rd : Rdy d) (Re : Rdy e) (hK : e.K = d.K) (hh : e.b.h = d.b.h) (hz : e.z = d.z)
    (hV : points (d.V.window d.u) = points (e.V.window e.u)) : ∃ s : ℝ, 0 < s ∧ closing d = (closing e).map (dilation s) := by
  obtain ⟨q, L, R, a, b, M⟩ := Rd.mks
  obtain ⟨q', L', R', a', b', M'⟩ := Re.mks
  have hc : e.c = d.c := by unfold Host.c Host.k; rw [hK, hh]
  have l₁ := mk_len M (N48_1Fin.dual_wide Rd.narrow) Rd.site.walls
  have l₂ := mk_len M' (N48_1Fin.dual_wide Re.narrow) Re.site.walls
  have hct : ∀ t, (1 : ℂ) * e.c.η t + 0 = d.c.η (1 * t + 0) := fun t => by rw [hc, one_mul, add_zero, one_mul, add_zero]
  have hV' : points (d.V.window d.u) = (fun z : ℂ => 1 * z + 0) '' points (e.V.window e.u) := by simp only [one_mul, add_zero, image_id']; exact hV
  obtain ⟨σ, hσ, hx⟩ := l₁.chart l₂ one_ne_zero one_pos hct hV'
  have hb := l₁.lower l₂ one_ne_zero one_pos hct hV' hσ hx
  simp only [one_mul, add_zero] at hx
  obtain ⟨Q, θ, B⟩ := Rd.blo
  obtain ⟨Q', θ', B'⟩ := Re.blo
  rw [B.low, B'.low] at hb
  have hi : 0 < σ⁻¹ := inv_pos.2 hσ
  set s : ℝ≥0 := ⟨σ⁻¹, hi.le⟩ with hsd
  have hs : 0 < s := NNReal.coe_pos.1 hi
  obtain ⟨A₀, V⟩ := Re.rv
  have hp : graphPath d.K (criticalPair d.K) d.v = (graphPath e.K (criticalPair e.K) e.v).map (dilation s) := by
    refine prj_dil (A := pairedFill e.K e.v) hs V.trace.subset ?_ B'.cho.prj (Q' := Q) ?_
    · have h1 : (pairedFill e.K e.v).run 1 = pole := by
        have : (1 : ℝ) ∈ (pairedFill e.K e.v).times pole := by rw [V.pole]; rfl
        exact this.2
      rw [h1, show (pairedFill e.K e.v).run 0 = pt 0 from V.start]; exact OnePoint.coe_ne_infty _
    · show Prj ((pairedFill e.K e.v).map (dilation σ⁻¹)) _ _ _ _
      rw [hb]; exact B.cho.prj
  have hSc := scaled_good hs Re.stg.good Rd.stg.good (by rw [Rd.stg.path, Re.stg.path]; exact hp)
  obtain ⟨m1, m2, T, T0, T1, T2⟩ := clo_swe Rd
  obtain ⟨n1, n2, T', T0', T1', T2'⟩ := clo_swe Re
  have hq : d.qV = ((s : ℝ) : ℂ) * e.qV := by
    have h1 : d.inV (pt (((s : ℝ) : ℂ) * e.qV)) = pt d.z := by
      rw [← hz, ← n2]; exact inV_scale hσ Rd.site.walls.1.1 Re.site.walls.1.1 hx n1
    have h2 : InjOn d.inV half := fun x hx y hy he => by
      obtain ⟨x', hx', ex⟩ := exch_half hx
      obtain ⟨y', hy', ey⟩ := exch_half hy
      have h3 : d.V.chartAt d.u (exchange x) = d.V.chartAt d.u (exchange y) := he
      rw [← ex, ← ey] at h3
      have h4 := OnePoint.coe_injective (((N34_5FinPrj.chartAt_pt Rd.site.walls.1.1 d.u hx').symm.trans h3).trans
        (N34_5FinPrj.chartAt_pt Rd.site.walls.1.1 d.u hy'))
      have h5 := Rd.site.inj hx' hy' (add_right_cancel h4)
      rw [← N3_2.exchange_exchange x, ← N3_2.exchange_exchange y, ← ex, ← ey, h5]
    exact OnePoint.coe_injective (h2 ⟨_, m1, rfl⟩ ⟨_, N36_2Fin.Scl.smul_H hi n1, rfl⟩ (m2.trans h1.symm))
  have hT : T = s ^ 2 * T' := by
    have h1 := swE_scaled hs Re.stg.good Rd.stg.good hSc n1 T1'
    have h2 : (((s : ℝ) : ℂ)) * e.qV = d.qV := hq.symm
    rw [show ((s : ℂ)) * e.qV = d.qV from h2, T1] at h1
    exact ENNReal.coe_injective h1
  exact ⟨s, hi, by rw [T2, T2', hT]; exact fut_scaled hs Re.stg.good Rd.stg.good hSc T0'⟩

end IGBlueprint.Lib.N50_2Fin.LastZ
