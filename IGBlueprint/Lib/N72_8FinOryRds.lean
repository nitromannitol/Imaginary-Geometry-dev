import IGBlueprint.Lib.N59_1FinInr
import IGBlueprint.Lib.N72_5FinBnd
import IGBlueprint.Lib.N72_2FinChB

/-!
# Node 72.8, `OldRay`: the walks of a chord ride on listed rays

`leg_rides`: the walks from the tip of a candidate of a chord of a legal word ride on the listed rays of the outward field. `Cho K z v g d`: the candidate `d` has the band of
72.5 and its walks ride. `cho_ae`: the tips of such candidates are dense on the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Ory

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N43_4Fin (Clock)
open IGBlueprint.Lib.N61_4Fin (Arm clock_all)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N72_5Fin (Chd chd_ae tp)

local notation "𝕀" => unitInterval

/-- **A walk of a chord of a legal word rides on the listed rays** near its interior times. (ADAPTED COPY of `N59_1Fin.walk_rides`: `Leg d w` for `w.branching K`.) -/
theorem leg_rides {K : ℝ} (hK : 4 < K) {w : Word} {d : Candidate} (hw : N72_2Fin.Ch.Leg d w) {z : ℕ → ℂ} (hz : denseList hWin z) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ s : Side, (d.front K w g s).Simple ∧ ∀ t ∈ Ioo (0 : ℝ) 1, (d.front K w g s).run t ∈ half →
      ∃ i, ∃ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
        Germ (fun x => value ((d.front K w g s).run x)) (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) t τ := by
  have hk := N47_2Fin.dual_flowing hK
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hfine : ∀ᵐ g ∂w.field K, ∀ i, ∀ s : Side,
      N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => ?_
    refine ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable (f := centeredOut (dual K))
      (p := fun g => N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) g)) ?_
    rw [N56_9Fin.out_law]
    exact N43_2Fin.ae_fine_half hk (N47_2Fin.outerSteps_valid K w) (hz.1 (mem_range_self i))
  filter_upwards [N72_2Fin.Ch.pieceFresh K w Complex.I z d hK hw hI hz hd, N72_2Fin.Ch.slitStep K w d hK hw hd, hfine,
    N72_2Fin.Ch.slit_ae hK hw hd (N72_2Fin.Ch.slit_state hK hw hd), N72_2Fin.Ch.slit_ae hK hw hd (N72_2Fin.Ch.slit_path hK hw hd .left),
    N72_2Fin.Ch.slit_ae hK hw hd (N72_2Fin.Ch.slit_path hK hw hd .right)] with g h1 h2 h3 h4 h5 h6 ha s
  have hl := N47_2Fin.live_of_available (K := K) (w := w) h4 ha
  have hS := h2 ha
  have hP : N42_1Fin.Path (dual K) ((d.slit K w g).stepMean (dual K)) [foreverTurn s.θ s] (d.slit K w g).state.h := by
    cases s
    · exact h5 hl
    · exact h6 hl
  have hA : Arm (d.outward ∘ (d.slit K w g).state.chart) (d.walks K w g s) := by
    obtain ⟨a1, a2, a3, a4⟩ := N61_4Fin.walk_done hk hP
    exact N61_4Fin.arm_of hS.geo (N47_2Fin.turn_frame hd.1 hd.2.1) (N47_2Fin.frame_pole hd.1 hd.2.1) a1 a2 a3 a4 (hS.off s)
  set φ := d.outward ∘ (d.slit K w g).state.chart with hφ
  set f := roundOut Complex.I with hf
  have hfront : d.front K w g s = (d.walks K w g s).map φ := rfl
  have hsimp : (d.front K w g s).Simple := N61_4Fin.map_simple hA.sub hA.cont hA.inj hA.simple
  have htr : (d.front K w g s).trace ⊆ closure half := by
    rw [hfront, N19_2.trace_map_eq hA.sub hA.cont]; exact (hA.maps.mono_left hA.sub).image_subset
  have hbank : d.banks K w Complex.I g s = (d.front K w g s).map f := by
    have e : d.chart K w Complex.I g = f ∘ φ := funext fun x => by
      show roundIn _ _ = roundIn _ (exchange (exchange _))
      rw [N3_2.exchange_exchange]
    rw [hfront, N17_2Chart.map_map N47_2Fin.compact_chalf N47_2Fin.compact_chalf hA.sub hA.cont hA.maps (N61_4Fin.cont_out hI), ← e]
    rfl
  refine ⟨hsimp, fun t ht hh => ?_⟩
  set A := d.front K w g s with hAd
  have hAm : ∀ x ∈ 𝕀, A.run x ∈ closure half := fun x hx => htr ⟨x, hx, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Clock (A.map f) (f ∘ A.run) ψ := clock_all ((N61_4Fin.cont_out hI).comp (N5_2Fin.continuousOn_run A) hAm)
  have hψs := hψ.strict fun x hx y hy e => hsimp hx hy (N61_4Fin.inj_out hI (hAm x hx) (hAm y hy) e)
  have htI : t ∈ 𝕀 := Ioo_subset_Icc_self ht
  have h01 : ψ t ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← hψ.zero]; exact hψs N43_4Fin.mem0 htI ht.1, by rw [← hψ.one]; exact hψs htI N43_4Fin.mem1 ht.2⟩
  have hdisc : (A.map f).run (ψ t) ∈ disc := by
    rw [hψ.run t htI]
    exact (N47_2Fin.bijOn_roundIn hI).mapsTo (N47_2Fin.turn_exchange.maps hh)
  have ho : IsOpen disc := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨ε, hε, h7⟩ := Metric.mem_nhds_iff.1 (inter_mem ((N17_2Window.continuous_run (A.map f)).continuousAt.preimage_mem_nhds (ho.mem_nhds hdisc))
    (Ioo_mem_nhds h01.1 h01.2))
  rw [Real.ball_eq_Ioo] at h7
  have h8 : ∀ y ∈ Icc (ψ t - ε / 2) (ψ t + ε / 2), (A.map f).run y ∈ disc ∧ y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    h7 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hp := (h8 (ψ t - ε / 2) ⟨le_rfl, by linarith⟩).2
  have hq := (h8 (ψ t + ε / 2) ⟨by linarith, le_rfl⟩).2
  obtain ⟨i, n, r, hr, t', ht', heq, -⟩ := h1 ha s (ψ t - ε / 2) hp (ψ t + ε / 2) ⟨by linarith, hq.2⟩ (by
    rw [hbank, N15_1.trace_part _ hp.1.le (by linarith) hq.2.le]
    rintro _ ⟨y, hy, rfl⟩
    exact (h8 y hy).1)
  have hfi := h3 i s
  obtain ⟨hβ, hg⟩ := N43_2Fin.trk_fine hfi n
  rw [hg, hbank] at heq
  have hlow : Iic (Ray.endTime (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n) ⊆
    Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) := fun t ht => ⟨n, ht⟩
  obtain ⟨τ, hτ, hG⟩ := ride hβ (N61_4Fin.cont_out hI) (N61_4Fin.inj_out hI)
    (fun τ hτ => subset_closure ⟨_, (N43_2Fin.path_of_fine hfi).maps (hlow hτ), rfl⟩) (subset_closure ⟨_, hz.1 (mem_range_self i), rfl⟩)
    hsimp htr hp.1.le (by linarith) hq.2.le hr.1 ht'.1 ht'.2 heq hψ ht ⟨by linarith, by linarith⟩
    fun τ hτ => N61_4Fin.ray_moves hfi (hlow hτ.le)
  exact ⟨i, τ, hlow hτ, hG⟩

/-- The walks of the candidate `d` ride on the listed rays. -/
def Rds (K : ℝ) (z : ℕ → ℂ) (v : Word) (g : HField) (d : Candidate) : Prop := ∀ s : Side, (d.front K v g s).Simple ∧ ∀ t ∈ Ioo (0 : ℝ) 1, (d.front K v g s).run t ∈ half →
  ∃ i, ∃ τ ∈ Lv (dual K) s.θ (v.outerSteps K) (z i) (centeredOut (dual K) g),
    Germ (fun x => value ((d.front K v g s).run x)) (Xr (dual K) s.θ (v.outerSteps K) (z i) (centeredOut (dual K) g)) t τ

/-- **Candidates whose walks ride are dense on the chord.** (ADAPTED COPY of `N72_5Fin.chord_ae`, with the rides and without tests.) -/
theorem cho_ae (h42 : N72_2Fin.Open42_2L) {K : ℝ} (hK : 4 < K) {v : Word} (hv : v.legal) {z : ℕ → ℂ} (hz : denseList hWin z) :
    ∀ᵐ g ∂v.field K, (graphPath K v g).start = pt 0 ∧ (graphPath K v g).trace ⊆ closure half ∧ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ d, Chd K (fun _ _ => univ) v g d ∧ Rds K z v g d ∧ (graphPath K v g).firstTime {tp d K v g} ∈ Ioo a b := by
  have hK0 : 0 < K := by linarith
  obtain ⟨B, hBc, hB, hBd⟩ := N72_2Fin.Ch.tipStep h42 K v Complex.I pole hK hv N72_2Fin.I_mem rfl (OnePoint.infty_ne_coe _)
  have e1 : ∀ᵐ g ∂v.field K, ∀ d ∈ B, d.available K v g → Chd K (fun _ _ => univ) v g d ∧ Rds K z v g d :=
    (ae_ball_iff hBc).2 fun d hd => by
      filter_upwards [chd_ae h42 hK ⟨hv, (hB d hd).1⟩ (hB d hd).2 (S := fun _ _ => univ) (fun _ _ _ _ _ => Eventually.of_forall fun _ => mem_univ _),
        leg_rides hK ⟨hv, (hB d hd).1⟩ hz (hB d hd).2] with g h1 h2 ha
      exact ⟨h1 ha, h2 ha⟩
  filter_upwards [N49_3Fin.graph_side hK0 hv, hBd, e1] with g ⟨g2, _, g3⟩ g4 g5
  refine ⟨g2, g3, fun a b ha hab hb => ?_⟩
  obtain ⟨α, hα⟩ := N72_2Fin.seenH N72_2Fin.round (graphPath K v g)
  have haI : a ∈ unitInterval := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ unitInterval := ⟨ha.trans hab.le, hb⟩
  obtain ⟨d, hd, hav, hft⟩ := g4 (α a) (α b) (hα.mem haI).1 (hα.mono haI hbI hab) (hα.mem hbI).2
  obtain ⟨hc, hr⟩ := g5 d hd hav
  rw [N72_2Fin.Ch.branch_eq rfl, N72_2Fin.map_round g3, hc.tip_eq] at hft
  have ht := hc.tp_on g3
  rw [hα.first ht] at hft
  have hτ := N4_1.firstTime_mem (graphPath K v g) {tp d K v g}
  exact ⟨d, hc, hr, (hα.mono.lt_iff_lt haI hτ).1 hft.1, (hα.mono.lt_iff_lt hτ hbI).1 hft.2⟩

/-- The front of a candidate of the pole is the side of its band, seen from the pole. -/
theorem front_eq {K : ℝ} {S : N72_5Fin.WalkTests} {v : Word} {g : HField} {d : Candidate} (h : Chd K S v g d) (s : Side) :
    d.front K v g s = (N72_5Fin.sd d K v g s).map exchange := by
  have hc := h.slt.geo.cont.mono (h.walk_sub s)
  unfold N72_5Fin.sd
  rw [N60_4Fin.map_comp hc (N72_5Fin.turn_fr d.x).cont.continuousOn,
    N60_4Fin.map_comp ((N72_5Fin.turn_fr d.x).cont.comp_continuousOn hc) N17_2Rev.continuous_exchange.continuousOn]
  show (d.walks K v g s).map _ = _
  congr 1
  funext y
  show exchange (d.frame _) = exchange (N72_5Fin.fr d.x _)
  classical
  have e : (if d.e = pole then id else targetMap (value d.e).re) = id := ite_eq_left h.e
  refine congrArg exchange ?_
  exact congrFun e _

end IGBlueprint.Lib.N72_8Fin.Ory
