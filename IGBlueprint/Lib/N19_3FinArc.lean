import IGBlueprint.Lib.N19_3FinTurn
import IGBlueprint.Lib.N19_3FinFront
import IGBlueprint.Lib.N9_4FinLnd
import IGBlueprint.Lib.N7_4FinBS
import IGBlueprint.Lib.N17_3FinRead

/-!
# Node 19.3: the law of the reflected arc

`arm_turn`: two simple paths which follow each other in the coordinates of the two targets have reflected arms.
`arc_step`: the arc of `w` has the law of the reflected arc of its mate `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N17_1Fin (dual_pos')
open IGBlueprint.Lib.N19_1Cor (arcW dual_flow arc_reads cum_swap swap_swap)
open IGBlueprint.Lib.N19_1Rep (arm farS farS_closed ArcOK measurable_arm mirror_maps mirror_pt ccl)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {K : ℝ} {w v : Word}

/-! ### The reflection and the change of the target -/

theorem up_mirror_up (z : Sph) : up (mirror (up z)) = mirror z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (-(star (z + ((1 : ℝ) : ℂ))) + ((1 : ℝ) : ℂ)) = pt (-(star z))
    congr 1
    simp

/-- The reflection of the reflected image is the inverse of the change of the target. -/
theorem sm_turn (z : Sph) : stripMirror (mirror (up (turn z))) = z := by
  have h1 : ∀ q, stripMirror q = down (antiExchange (up q)) := fun q => by
    show translate (-1) (antiExchange (translate 1 q)) = translate _ (antiExchange (translate _ q))
    simp
  rw [h1, up_mirror_up]
  show down (antiExchange (mirror (exchange (up z)))) = z
  rw [show mirror (exchange (up z)) = antiExchange (up z) from rfl, N3_2.anti_invol, down_up]

/-- The far part of the boundary in the mirror. -/
def farM : Set Sph := mirror ⁻¹' farS

theorem farM_closed : IsClosed farM := farS_closed.preimage N3_2.continuous_mirror

theorem mem_farM {x : ℝ} : realPt x ∈ farM ↔ 1 ≤ x := by
  show mirror (realPt x) ∈ farS ↔ _
  rw [mirror_pt]
  constructor
  · rintro (h | ⟨y, hy, h⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have h1 : y = -x := N9_8.realPt_injective h
      have hy : y ≤ -1 := hy
      linarith
  · exact fun h => Or.inr ⟨-x, by show -x ≤ -1; linarith, rfl⟩

theorem pole_farM : pole ∈ farM := Or.inl rfl

theorem far_turn {z : Sph} (h : z ∈ farS) : up (turn z) ∈ farM := by
  rcases h with rfl | ⟨x, hx, rfl⟩
  · rw [turn_pole, up_zero]; exact mem_farM.2 le_rfl
  · have hx : x ≤ -1 := hx
    rcases hx.lt_or_eq with h1 | rfl
    · rw [up_turn_real h1.ne, mem_farM]
      have : (x + 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
      linarith
    · rw [turn_mark, up_pole]; exact pole_farM

theorem run_first {c : Curve} {F : Set Sph} (hF : IsClosed F) {t : ℝ} (ht : t ∈ I) (h : c.run t ∈ F) :
    c.run (c.firstTime F) ∈ F := by
  have h1 := N15_4Fin.rep_ft (K := F) (c := c) hF ⟨⟨t, ht⟩, by rw [← N17_2Chart.run_coe]; exact h⟩
  rwa [← N17_2Chart.run_coe] at h1

/-- **The arms of paths which follow each other.** -/
theorem arm_turn {e d : Curve} (hec : e.trace ⊆ closure half) (he0 : e.run 0 = pt 0)
    (hdc : d.trace ⊆ closure half) (hd0 : d.run 0 = pt 0) (hds : d.Simple) (hL : landed (arm (e.map mirror)))
    (hAl : ∀ m, Along (koe (-1) 1) (koe 1 1) e d (rad (3 / 4) m)) :
    arm d = (arm (e.map mirror)).map stripMirror := by
  have hmc := N3_2.continuous_mirror
  -- the arm of the mirror image
  have hb : arm (e.map mirror) = (e.through farM).map mirror :=
    N7_4Fin.map_through hec hmc.continuousOn farM_closed fun q _ => Iff.rfl
  set b := e.through farM with hbd
  set τ := e.firstTime farM with hτ
  have hτI : τ ∈ I := N15_4Fin.ft_mem _ _
  have hbt : b.trace = e.run '' Icc 0 τ := N15_1.trace_part e le_rfl hτI.1 hτI.2
  have hbe : b.trace ⊆ e.trace := by rw [hbt]; exact image_mono (Icc_subset_Icc_right hτI.2)
  have hbb : (b.map mirror).map mirror = b := by
    rw [N15_8Fin.map_comp hmc hmc]
    exact N15_8Fin.map_ident b fun q => N1_1.mirror_mirror q
  rw [hb] at hL ⊢
  have hbs : b.Simple := by
    rw [← hbb]
    exact N9_3Fin.simple_map' (N37_3.isCompact_trace _) hL.1 subset_rfl hmc.continuousOn
      (Function.LeftInverse.injective N1_1.mirror_mirror).injOn
  have hb0 : b.start = pt 0 := (N31_6.start_part e 0 τ).trans he0
  have hb1 : b.finish = e.run τ := N31_6.finish_part e 0 τ
  obtain ⟨y, hy, hye⟩ := hL.2.2.1
  have hy : y < -1 := hy
  have heτ : e.run τ = realPt (-y) := by
    rw [N6_3Fin.map_finish_of hmc, hb1] at hye
    rw [← mirror_pt, hye, N1_1.mirror_mirror]
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτI.1 fun h0 => ?_
    rw [← h0, he0] at heτ
    have := N9_8.realPt_injective (show realPt 0 = realPt (-y) from heτ)
    linarith
  have hoff : ∀ t ∈ Ico 0 τ, e.run t ∉ farM := fun t ht hm =>
    absurd (N4_1.firstTime_le ⟨ht.1, ht.2.le.trans hτI.2⟩ hm) (not_le.2 ht.2)
  have hin : ∀ t ∈ Ico 0 τ, ∃ z ∈ ball (0 : ℂ) 1, e.run t = pt (koe (-1) 1 z) := by
    intro t ht
    have key : ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ 0 < -1 * ζ.re) → e.run t = pt (ζ + 1) →
        ∃ z ∈ ball (0 : ℂ) 1, e.run t = pt (koe (-1) 1 z) := by
      intro ζ hζ he
      obtain ⟨z, hz, -, hze⟩ := koe_surj (σ := -1) (by norm_num) one_pos hζ
      refine ⟨z, hz, he.trans ?_⟩
      rw [← hze]
      congr 1
      push_cast
      ring
    rcases closure_cases (hec ⟨t, ⟨ht.1, ht.2.le.trans hτI.2⟩, rfl⟩) with h | ⟨ζ, hζ, h⟩ | ⟨x, h⟩
    · exact absurd (h ▸ pole_farM) (hoff t ht)
    · refine key (ζ - 1) (Or.inl ?_) ?_
      · have : 0 < ζ.im := hζ
        simpa using this
      · rw [sub_add_cancel]; exact h.symm
    · have h2 : x < 1 := by
        by_contra hn
        exact hoff t ht (h ▸ mem_farM.2 (not_lt.1 hn))
      refine key ((x : ℂ) - 1) (Or.inr ⟨by simp, ?_⟩) ?_
      · simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
        linarith
      · rw [sub_add_cancel]; exact h
  have hcov := cover_disk (e := e) (σ := -1) (by norm_num) (rad_mono (θ := 3 / 4) (by norm_num))
    (fun x hx => by
      obtain ⟨m, hm⟩ := rad_exists hx
      exact ⟨m, hm.trans (rad_lt (by norm_num) m)⟩) hτI hin
  have hMc : Continuous (up ∘ turn) := cont_up.comp cont_turn
  have hchg : ∀ m, ∀ z ∈ N6_3Nest.cdisk (rad (3 / 4) m), up (turn (pt (koe 1 1 z))) = pt (koe (-1) 1 z) := by
    intro m z hz
    have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.2.trans_lt (rad_lt_one (by norm_num) m))
    obtain ⟨h1, h2⟩ := koe_change hzb
    rw [up_turn h1, h2]
  obtain ⟨υ, hυ, h1, h2⟩ := reach_gen (e := e) (d := d) (A := id) (B := up ∘ turn)
    (run_cont e) (hMc.comp_continuousOn (run_cont d)) hτ0 hτI fun S hS => by
      obtain ⟨m, hm⟩ := hcov S hS
      obtain ⟨s, hs, ⟨z, hz, hz1, hz2⟩, h3⟩ := hAl m S ⟨hS.1, hS.2.le.trans hτI.2⟩ hm
      refine ⟨s, hs, ?_, fun u hu => ?_⟩
      · show up (turn (d.run s)) = e.run S
        rw [hz1, hz2, hchg m z hz]
      · obtain ⟨u', hu', z', hz', h4, h5⟩ := h3 u hu
        refine ⟨u', hu', ?_⟩
        show up (turn (d.run u)) = e.run u'
        rw [h4, h5, hchg m z' hz']
  have h1 : up (turn (d.run υ)) = e.run τ := h1
  have h2 : ∀ u ∈ Ico 0 υ, ∃ u' ∈ Ico 0 τ, up (turn (d.run u)) = e.run u' := h2
  set G : SphereMap := stripMirror ∘ mirror with hG
  have hGc : Continuous G := N15_8Fin.sm_cont.comp hmc
  have hGi : Function.Injective G := fun p q h =>
    Function.LeftInverse.injective N1_1.mirror_mirror (Function.LeftInverse.injective N15_8Fin.sm_invol h)
  have hGt : ∀ {u u' : ℝ}, up (turn (d.run u)) = e.run u' → d.run u = G (e.run u') := fun h => by
    rw [← h]; exact (sm_turn _).symm
  have hυ0 : 0 < υ := by
    refine lt_of_le_of_ne hυ.1 fun h => ?_
    rw [← h, hd0, turn_zero, up_real, heτ] at h1
    have := N9_8.realPt_injective h1
    linarith
  have h10 : d.run 0 = G b.start := by
    rw [hd0, hb0, hG]
    show _ = stripMirror (mirror (pt 0))
    rw [show mirror (pt 0) = pt 0 by show pt (-(star (0 : ℂ))) = pt 0; simp, sm_zero]
  have hmap : b.map G = d.part 0 υ :=
    map_eq_part hbs (hbe.trans hec) hGc.continuousOn hGi.injOn hds hυ0 hυ.2 h10 (by rw [hb1]; exact hGt h1)
      fun u hu => by
        obtain ⟨u', hu', h3⟩ := h2 u hu
        exact ⟨e.run u', by rw [hbt]; exact ⟨u', ⟨hu'.1, hu'.2.le⟩, rfl⟩, (hGt h3).symm⟩
  -- the time of the arm
  have hdυ : d.run υ ∈ farS := by
    rw [hGt h1, heτ]
    show stripMirror (mirror (realPt (-y))) ∈ farS
    rw [mirror_pt, neg_neg]
    have h3 : (y : ℂ) ≠ -1 := fun h => by
      have : y = -1 := by exact_mod_cast h
      linarith
    refine Or.inr ⟨(1 + y)⁻¹ - 1, ?_, ?_⟩
    · show (1 + y)⁻¹ - 1 ≤ -1
      have : (1 + y)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
      linarith
    · show _ = stripMirror (pt (y : ℂ))
      rw [N17_3Fin.sm_pt h3]
      show pt (((1 + y)⁻¹ - 1 : ℝ) : ℂ) = _
      congr 1
      rw [map_add, map_one, Complex.conj_ofReal]
      push_cast; ring
  have hft : d.firstTime farS = υ := by
    refine le_antisymm (N4_1.firstTime_le hυ hdυ) ?_
    by_contra hlt
    obtain ⟨u', hu', h3⟩ := h2 _ ⟨(N15_4Fin.ft_mem farS d).1, not_le.1 hlt⟩
    exact hoff u' hu' (h3 ▸ far_turn (run_first farS_closed hυ hdυ))
  rw [N15_8Fin.map_comp hmc N15_8Fin.sm_cont]
  show d.part 0 (d.firstTime farS) = b.map G
  rw [hft, hmap]

/-! ### The laws -/

theorem arcW_ready (hK : 4 < K) (hw : w.filling K) : (arcW K w 1).ready := by
  obtain ⟨r1, r2, -, -⟩ := arc_reads hK hw one_pos
  exact ready_of_cum arcW_ordered fun s => by
    cases s
    · exact r2
    · exact r1 0 le_rfl

/-- **The arc of a word has the law of the reflected arc of its mate.** -/
theorem arc_step : ArcStep := by
  intro K hK w v h
  have hK4 : 4 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hk := (dual_flow hK4).1
  set k := dual K with hkd
  have ho : (arcW K v 1).ordered := arcW_ordered
  have hW : (arcW K v 1).swap.ready := ready_of_cum (N15_3.ordered_swap ho) fun s => by
    rw [cum_swap]
    obtain ⟨r1, r2, -, -⟩ := arc_reads hK4 h.fillR one_pos
    cases s
    · exact r1 0 le_rfl
    · exact r2
  have hV : (turned K v).ready := N9_4Fin.tgt_ready hW
  have hT := turned_turned (v := v) hK0
  obtain ⟨m1, m2⟩ := N9_4Fin.field_chord hk hW.1
  obtain ⟨m3, m4⟩ := N9_4Fin.field_chord hk hV.1
  have mm : Measurable fun c : Curve => c.map mirror := N17_3Fin.measurable_mir
  have ms : Measurable fun c : Curve => c.map stripMirror := N61_1.measurable_cmap N15_8Fin.sm_cont
  have mt := measurable_through (c := 1) (d := 1) (chi k)
  -- the mirror image of the first path
  have e1 : (((arcW K v 1).swap).field k).map (fun g => (graphPath k (arcW K v 1).swap g).map mirror) =
      chordal k (arcW K v 1) := by
    have h1 := N19_1Rep.chord_swap hk hW.1
    rw [swap_swap] at h1
    rw [h1, ← m2, inChart, Measure.map_map mm m1]
    rfl
  have e2 : ((arcW K v 1).swap.field k).map
      (fun g => graphPath k (turned K v) (through 1 1 (chi k) g)) = chordal k (arcW K w 1) := by
    rw [← turn_law hK0 h, ← m4, ← turned_law hT, Measure.map_map m3 mt]
    rfl
  have m5 : Measurable fun g => (graphPath k (arcW K v 1).swap g).map mirror := mm.comp m1
  have m6 : Measurable fun g => graphPath k (turned K v) (through 1 1 (chi k) g) := m3.comp mt
  have a1 : ∀ᵐ c ∂chordal k (arcW K v 1), landed (arm c) := (arcW_ok hK4 h.fillR).mono fun c hc => hc.land
  have a2 : ∀ᵐ c ∂chordal k (arcW K w 1), c.Simple :=
    (N19_1Rep.arcW_end hK4 h.fillL one_pos).mono fun c hc => hc.1
  rw [← e1] at a1
  rw [← e2] at a2
  have key : ∀ᵐ g ∂(arcW K v 1).swap.field k, arm (graphPath k (turned K v) (through 1 1 (chi k) g)) =
      (arm ((graphPath k (arcW K v 1).swap g).map mirror)).map stripMirror := by
    filter_upwards [ae_of_ae_map m5.aemeasurable a1, ae_of_ae_map m6.aemeasurable a2,
      target_steps hk (local41 hk) hW hV hT] with g g1 g2 g3
    exact arm_turn g3.1.2 g3.1.1 g3.2.1.2 g3.2.1.1 g2 g1 g3.2.2
  unfold arcLaw
  rw [← hkd, ← e1, ← e2, Measure.map_map measurable_arm m6, Measure.map_map measurable_arm m5,
    Measure.map_map ms (measurable_arm.comp m5)]
  exact Measure.map_congr key

end IGBlueprint.Lib.N19_3Fin
