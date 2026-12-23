import IGBlueprint.Lib.N47_3FinTrk
import IGBlueprint.Lib.N47_3FinCos
import IGBlueprint.Lib.N47_3FinHat
import IGBlueprint.Lib.N59_1FinInr

/-!
# Node 47.3, `ContStep`: a letter rides on the rays of the field

`Rides`: the pieces of the strands of a plan follow the rays of a dense list of seeds. `Run.rides`: near an interior time of a letter which is held for
ever the path runs along one of these rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N47_2Fin.Pie (Fol)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Flow Clk part_of_map inj_path arc_cut arc_run arc_image arc_simple ride half_open half_val real_not_half)
open IGBlueprint.Lib.N43_4Fin (Clock)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)

local notation "𝕀" => unitInterval

/-- The rays with the angle `θ` of the field `ω`, from the seeds `z`. -/
def rays (k θ : ℝ) (b' : Steps) (z : ℕ → ℂ) (ω : HField) (j : ℕ × ℕ) : Curve :=
  Ray.geometry hWin (z j.1) (halfRay k θ b' (z j.1) ω) j.2

/-- The strands of the turn `i₀` of a plan follow the rays. -/
structure Rides (k : ℝ) (b' : Steps) (V : BoundaryPlan) (i₀ : BoundaryTurn) (r : ℝ) (c : Outward) (z : ℕ → ℂ) (ω : HField) : Prop where
  seed : ∀ j, z j ∈ H
  sub : ∀ j, (rays k i₀.θ b' z ω j).trace ⊆ closure half
  fine : ∀ j, N28_2Fin.Fine (around hWin (z j)) (halfRay k i₀.θ b' (z j) ω)
  fol : ∀ T : ℚ, 0 < rt T → ∀ m, Act k V i₀ (rt T) (runL k V c m) →
    Fol (half \ (stem r c).trace) ((far k V i₀ (rt T) m c).map (translate (r : ℂ))).run (rays k i₀.θ b' z ω)

variable {k : ℝ} {C : Set Sample} {b b' : Steps} {r : ℝ} {V : BoundaryPlan} {i₀ : BoundaryTurn} {c : Outward} {ω : HField} {m n N : ℕ} {z : ℕ → ℂ}
  {τ τ' : ℝ}

/-- The piece of a strand up to a time is a piece of the path. -/
theorem flow_piece {A S : Curve} {g : HField} {i : BoundaryTurn} {F : SphereMap} {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0}
    (hF : Flow k C b i r g S A τ τ' F q w l f θ X κ) {T : ℝ≥0} (hT : 0 < T) (hTl : (T : ℝ≥0∞) < X.life) :
    ∃ s ∈ Ioo τ τ', κ s = T ∧ (X.segment T).map (translate (r : ℂ) ∘ F) = A.part τ s := by
  obtain ⟨s, hs, hsT⟩ := hF.clk.surj T hTl
  have h0 : τ < s := lt_of_le_of_ne hs.1 fun e => by
    rw [← e, hF.clk.zero] at hsT; exact hT.ne hsT
  have hs1 : s < 1 := hs.2.trans_le hF.clk.le_one
  have hg := hF.ok.reg.geo hT hTl.le
  have hsub := hg.sub
  have hLp : 0 < Curve.clock (PathMeasurable.raw X) 1 :=
    N10_6Fin.Lpos (show X ∈ N10_6Fin.GSt from ⟨hF.ok.reg.gen, hF.ok.reg.fr.1, hF.ok.reg.zero⟩) hF.ok.pos
  have htr : (X.segment T).trace ⊆ X.path.trace :=
    N49_3Fin.trace_prefix (N4_6PrefixGeom.segment_prefix_path_alive hF.ok.reg.gen hLp T)
  have hne : (X.segment T).Nontrivial := by
    refine ⟨_, mem_segment hF.ok.reg T bot_le, _, mem_segment hF.ok.reg T le_rfl, fun e => ?_⟩
    have := hF.ok.reg.inj (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ X.life by simp) hTl.le (OnePoint.coe_injective e)
    exact hT.ne this
  refine ⟨s, ⟨h0, hs.2⟩, hsT, part_of_map hF.simple hF.clk.zero_le h0 hs1.le (hg.simple hne) hsub
    ((N5_2.continuous_translate _).comp_continuousOn hF.pos.fit.geo.cont) ((inj_path hF.hk hF.pos hF.ok).mono htr) ?_ ?_⟩
  · rw [hg.start, hF.clk.run τ ⟨le_rfl, hF.clk.lt_end.le⟩ (h0.trans hs1), hF.clk.zero, hF.ok.reg.gen.1.1]
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, rfl⟩ := segment_pt hF.ok.reg T hx
      obtain ⟨t, ht, e⟩ := hF.clk.surj u ((ENNReal.coe_le_coe.2 hu).trans_lt hTl)
      have hts : t ≤ s := by
        by_contra hc
        have := hF.clk.mono s ⟨hs.1, hs.2.le⟩ t ⟨ht.1, ht.2.le⟩ (not_le.1 hc) (ht.2.trans_le hF.clk.le_one)
        rw [hsT, e] at this; exact absurd hu (not_le.2 this)
      exact ⟨t, ⟨ht.1, hts⟩, by rw [hF.clk.run t ⟨ht.1, ht.2.le⟩ (ht.2.trans_le hF.clk.le_one), e]⟩
    · rintro ⟨t, ht, rfl⟩
      have ht1 : t < 1 := ht.2.trans_lt hs1
      refine ⟨_, mem_segment hF.ok.reg T (r := κ t) ?_, (hF.clk.run t ⟨ht.1, ht.2.trans hs.2.le⟩ ht1).symm⟩
      rcases ht.2.eq_or_lt with e | e
      · rw [e, hsT]
      · rw [← hsT]; exact (hF.clk.mono t ⟨ht.1, ht.2.trans hs.2.le⟩ s ⟨hs.1, hs.2.le⟩ e hs1).le

/-- **A letter runs along the rays.** -/
theorem Run.rides (H : Run k C b r (after V c.log) c ω N m (shiftT c.log i₀)) (hV : V[m]? = some i₀) (hR : Rides k b' V i₀ r c z ω)
    {n₀ : ℕ} {σ₀ : ℝ} (hidx : (runOf k (after V c.log) c n₀).index = m) (h0 : Time k r (after V c.log) c N n₀ σ₀) (hN : n₀ ≤ N) {t : ℝ}
    (ht : t ∈ Ioo σ₀ 1) (hh : (way k r (after V c.log) c N).run t ∈ half) :
    ∃ j, ∃ τ ∈ Lv k i₀.θ b' (z j) ω, Germ (fun x => value ((way k r (after V c.log) c N).run x)) (Xr k i₀.θ b' (z j) ω) t τ := by
  set v := after V c.log with hv
  set A := way k r v c N with hA
  obtain ⟨⟨n, τ, τ', hS, htS⟩, -⟩ := H.cover hidx h0 hN ⟨ht.1.le, ht.2⟩
  have hτt : τ < t := lt_of_le_of_ne htS.1 fun e => by
    subst e; exact (H.prev hidx h0 hS ht.1 ht.2).1 hh
  obtain ⟨-, hd, hi, h1, h2⟩ := hS
  obtain ⟨q, f, θ, ha⟩ := H.prg.exists_at hd
  by_cases hr : (runOf k v c n).state.runs k (shiftT c.log i₀).θ
  swap
  · exfalso
    obtain ⟨s, ξ, hL⟩ := H.walk_stage hd hi hr ha h1 h2
    obtain ⟨y, h3, -⟩ := hL.real ⟨hτt, htS.2.le⟩ ht.2
    exact real_not_half y (h3 ▸ hh)
  obtain ⟨κ, hF, -⟩ := H.flow_stage hd hi hr ha h1 h2
  set X := (runOf k v c n).state.strand k (shiftT c.log i₀).θ with hX
  have hκ := hF.clk.lt t ⟨hτt.le, htS.2⟩
  have hκ0 : 0 < κ t := by rw [← hF.clk.zero]; exact hF.clk.mono τ ⟨le_rfl, hF.clk.lt_end.le⟩ t ⟨hτt.le, htS.2.le⟩ hτt ht.2
  -- a rational time
  obtain ⟨T, hT1, hT2⟩ : ∃ T : ℚ, κ t < rt T ∧ ((rt T : ℝ≥0) : ℝ≥0∞) < X.life := by
    obtain ⟨T', h3, h4⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hκ
    exact ⟨T', ENNReal.coe_lt_coe.1 h4.1, h4.2⟩
  have hT0 : 0 < rt T := hκ0.trans hT1
  have hAct : Act k V i₀ (rt T) (runL k V c n) := by
    refine ⟨hd, ?_, hr.2, hT2.le⟩
    show V[(runOf k v c n).index]? = some i₀
    rw [hi]; exact hV
  have hfol := hR.fol T hT0 n hAct
  obtain ⟨s, hs, hsT, hseg⟩ := flow_piece hF hT0 hT2
  have hs1 : s < 1 := hs.2.trans_le hF.clk.le_one
  have hts : t < s := by
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · rw [← e, hsT] at hT1; exact lt_irrefl _ hT1
    · have := hF.clk.mono s ⟨hs.1.le, hs.2.le⟩ t ⟨hτt.le, htS.2.le⟩ e ht.2
      rw [hsT] at this; exact lt_asymm this hT1
  -- the followed curve is a piece of the path
  have hY : (far k V i₀ (rt T) n c).map (translate (r : ℂ)) = A.part τ s := by
    rw [← hseg]
    have hfit := ((H.prg.st n).live hd).1
    have hc := H.prg.fit.geo
    have hsub := (hF.ok.reg.geo hT0 hT2.le).sub
    show (((X.segment (rt T)).map (runOf k v c n).state.chart).map c.state.chart).map _ = _
    rw [N17_2Chart.map_map N47_2Fin.compact_chalf N47_2Fin.compact_chalf hsub hfit.geo.cont hfit.geo.maps hc.cont,
      N17_2Chart.map_map N47_2Fin.compact_chalf N47_2Fin.compact_chalf hsub (hc.cont.comp hfit.geo.cont hfit.geo.maps) (hc.maps.comp hfit.geo.maps)
        (N5_2.continuous_translate _).continuousOn]
  rw [hY] at hfol
  set Y := A.part τ s with hYd
  have hτ0 : 0 ≤ τ := h1.mem.1
  have hA1 := H.simple
  have hYs : Y.Simple := arc_simple hA1 hτ0 hs.1 hs1.le
  have hYe : Y.part 0 1 = A.part τ s := N1_1.part_zero_one Y
  -- a window around the time
  obtain ⟨ε, hε, hw⟩ := Metric.mem_nhds_iff.1 (inter_mem ((N17_2Window.continuous_run A).continuousAt.preimage_mem_nhds (half_open.mem_nhds hh))
    (Ioo_mem_nhds hτt hts))
  rw [Real.ball_eq_Ioo] at hw
  have hw' : ∀ x ∈ Icc (t - ε / 2) (t + ε / 2), A.run x ∈ half ∧ x ∈ Ioo τ s := fun x hx => hw ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set c₁ := t - ε / 2 with hc₁
  set c₂ := t + ε / 2 with hc₂
  have m1 := (hw' c₁ ⟨le_rfl, by linarith⟩).2
  have m2 := (hw' c₂ ⟨by linarith, le_rfl⟩).2
  have h12 : c₁ < c₂ := by linarith
  obtain ⟨y₂, hy₂, e1, -, e2⟩ := arc_cut hYs hA1 le_rfl one_pos le_rfl hτ0 hs.1 hs1.le hYe (c := c₂) ⟨m2.1.le, m2.2⟩
  obtain ⟨hy₂0, e2⟩ := e2 m2.1
  obtain ⟨y₁, hy₁, e3, e4, e5⟩ := arc_cut hYs hA1 le_rfl hy₂0 hy₂.2.le hτ0 m2.1 (m2.2.le.trans hs1.le) e2 (c := c₁) ⟨m1.1.le, h12⟩
  obtain ⟨hy₁0, -⟩ := e5 m1.1
  have hop : IsOpen (half \ (stem r c).trace) := half_open.sdiff (N9_8.isClosed_trace _)
  obtain ⟨j, a, ha, a', ha', e6, -⟩ := N47_2Fin.Pie.fol_final hfol hop (fun r v hr hv _ => InjOn.mono (s₂ := 𝕀) (Icc_subset_Icc hr.le hv.le) hYs)
    hy₁0 hy₁.2 hy₂.2 (by
      rw [arc_image hy₁0.le hy₁.2.le hy₂.2.le (hτ0.trans m1.1.le) h12.le (m2.2.le.trans hs1.le) e4]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h3, h4⟩ := hw' x hx
      exact ⟨h3, H.off ⟨hτ0.trans_lt h4.1, h4.2.trans hs1⟩⟩)
  rw [e4] at e6
  -- the ride
  have hfi := hR.fine j.1
  obtain ⟨hβ, hg⟩ := N43_2Fin.trk_fine hfi j.2
  have hid : ∀ B : Curve, B.map id = B := N7_4Fin.map_ident
  have hlow : Iic (Ray.endTime (around hWin (z j.1)) (halfRay k i₀.θ b' (z j.1) ω) j.2) ⊆ Lv k i₀.θ b' (z j.1) ω := fun t ht => ⟨j.2, ht⟩
  obtain ⟨τ₀, hτ₀, hG⟩ := ride hβ (f := id) continuousOn_id (injOn_id _)
    (fun τ hτ => subset_closure ⟨_, (N43_2Fin.path_of_fine hfi).maps (hlow hτ), rfl⟩) (subset_closure ⟨_, hR.seed j.1, rfl⟩)
    hA1 (H.prg.way_sub N) (hτ0.trans m1.1.le) h12 (m2.2.le.trans hs1.le) ha.1 ha'.1 ha'.2
    (by rw [hid, hid, ← hg]; exact e6) (φ := id) (by rw [hid]; exact ⟨continuous_id, monotone_id, rfl, rfl, fun _ _ => rfl⟩) (x₀ := t)
    ⟨hτ0.trans_lt hτt, ht.2⟩ ⟨by show t - ε / 2 < t; linarith, by show t < t + ε / 2; linarith⟩ fun τ hτ => N61_4Fin.ray_moves hfi (hlow hτ.le)
  exact ⟨j.1, τ₀, hlow hτ₀, hG⟩

end IGBlueprint.Lib.N47_3Fin
