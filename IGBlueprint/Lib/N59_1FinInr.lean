import IGBlueprint.Lib.N59_1FinInn
import IGBlueprint.Lib.N59_1FinArc
import IGBlueprint.Lib.N47_2FinPie

/-!
# Node 59.1, step 2: two walks which arrive together at an interior point go on together

`half_keep`: a common incoming arc of two rays of the same angle continues. `walk_rides`: a walk rides on rays near its interior times.
**`innerStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint
open IGBlueprint.Lib.N43_4Fin (Clock)
open IGBlueprint.Lib.N61_4Fin (Arm clock_all)
open IGBlueprint.Lib.N28_4Fin (Germ CR)
open IGBlueprint.Lib.N28_2Fin (Co Fol neg)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)

local notation "𝕀" => unitInterval

variable {A B : Curve} {t v : ℝ} {k θ : ℝ} {b : Steps}

/-- **A common incoming arc of two rays of the half-plane continues.** -/
theorem half_keep (hk : flowing k) (hb : b.valid) (θ : ℝ) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    ∀ᵐ h ∂b.law, ∀ s ∈ Lv k θ b w h, ∀ t ∈ Lv k θ b z h, Xr k θ b w h s = Xr k θ b z h t →
      Co (neg (Xr k θ b w h)) (neg (Xr k θ b z h)) (-s) (-t) → Co (Xr k θ b w h) (Xr k θ b z h) s t := by
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion (N28_4Fin.sd k) F :=
    (N28_4Fin.graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).2.1
  have h0 := (N28_4Fin.ae_contact N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk
    (N28_4Fin.graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).1 hF θ w z).mono fun g h s t hst => (h s t hst).1.keep
  have h1 := N43_2Fin.copy_plane (ι := Bool) hk hF hb (fun i => if i then w else z) (fun _ => θ) (fun i => by cases i <;> simpa) h0
  filter_upwards [h1, N43_2Fin.ae_fine_half (θ := θ) hk hb hz, N43_2Fin.ae_fine_half (θ := θ) hk hb hw] with h h2 h3 h4 s hs t ht hst hc
  obtain ⟨n₁, hn₁⟩ := N43_2Fin.before_exit hw h4 hs
  obtain ⟨n₂, hn₂⟩ := N43_2Fin.before_exit hz h3 ht
  obtain ⟨g, hg, -, h5⟩ := h2 (max n₁ n₂)
  obtain ⟨w1, a1⟩ := hn₁ _ (le_max_left _ _)
  obtain ⟨z1, a2⟩ := hn₂ _ (le_max_right _ _)
  obtain ⟨T, hT, b1, b2, b3⟩ := h5 true w1
  obtain ⟨T', hT', c1, c2, c3⟩ := h5 false z1
  simp only [ite_true] at hT b1 b2 b3
  simp only [Bool.false_eq_true, ite_false] at hT' c1 c2 c3
  have d1 := a1 T b2
  have d2 := a2 T' c2
  have g1 := N43_2Fin.germ_of_eq ((gt_mem_nhds d1).mono fun r hr => b3 r (le_of_lt hr))
  have g2 := N43_2Fin.germ_of_eq ((gt_mem_nhds d2).mono fun r hr => c3 r (le_of_lt hr))
  exact (g1.co.trans (hg s t (by rw [← b3 s d1.le, ← c3 t d2.le]; exact hst) ((g1.co_neg.symm.trans hc).trans g2.co_neg))).trans g2.co.symm

theorem half_open : IsOpen half := N17_2Far.isOpen_half

theorem half_val {p : Sph} (h : p ∈ half) : pt (value p) = p := by
  obtain ⟨z, -, rfl⟩ := h; rfl

theorem half_ne {p : Sph} (h : p ∈ half) : p ≠ pole := by
  obtain ⟨z, -, rfl⟩ := h; exact OnePoint.coe_ne_infty z

theorem run_cont (A : Curve) {s : Set ℝ} (h : ∀ x ∈ s, A.run x ∈ half) : ContinuousOn (fun x => value (A.run x)) s := fun x hx =>
  ((N4_5.continuousAt_value (half_ne (h x hx))).comp (N17_2Window.continuous_run A).continuousAt).continuousWithinAt

/-- A common incoming piece at an interior point, for the paths. -/
theorem co_of_meet (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hm : Meet A B t v)
    (hh : A.run t ∈ half) : Co (neg fun x => value (A.run x)) (neg fun x => value (B.run x)) (-t) (-v) := by
  obtain ⟨a, ha, b, hb, h⟩ := hm
  have hhB : B.run v ∈ half := (arc_run h).2 ▸ hh
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run B).continuousAt.preimage_mem_nhds (half_open.mem_nhds hhB))
  rw [Real.ball_eq_Ioo] at h1
  obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt hb.2 (show v - ε < v by linarith))
  obtain ⟨c', hc', e1, e2, -⟩ := arc_cut hA hB ha.1 ha.2 ht.2.le hb.1 hb.2 hv.2.le h (c := c) ⟨(le_max_left _ _).trans hc1.le, hc2⟩
  have hc0 : 0 ≤ c := hb.1.trans ((le_max_left _ _).trans hc1.le)
  have him := arc_image (ha.1.trans hc'.1) hc'.2.le ht.2.le hc0 hc2.le hv.2.le e2
  have inB : ∀ x ∈ Icc c v, B.run x ∈ half := fun x hx => h1 ⟨by linarith [hx.1, (le_max_right b (v - ε)).trans hc1.le, (le_max_right b (v - ε)).trans_lt hc1], by linarith [hx.2]⟩
  have inA : ∀ x ∈ Icc c' t, A.run x ∈ half := fun x hx => by
    obtain ⟨y, hy, e⟩ := him.subset ⟨x, hx, rfl⟩
    exact e ▸ inB y hy
  have flip : ∀ {p q x : ℝ}, x ∈ Icc (-q) (-p) → -x ∈ Icc p q := fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
  have inj : ∀ {A : Curve} {p q : ℝ}, A.Simple → 0 ≤ p → q ≤ 1 → (∀ x ∈ Icc p q, A.run x ∈ half) →
      InjOn (neg fun x => value (A.run x)) (Icc (-q) (-p)) := fun hA hp hq hin x hx y hy e => by
    have h2 := flip hx
    have h3 := flip hy
    exact neg_injective (hA ⟨hp.trans h2.1, h2.2.trans hq⟩ ⟨hp.trans h3.1, h3.2.trans hq⟩ (by
      rw [← half_val (hin _ h2), ← half_val (hin _ h3)]; exact congrArg pt e))
  obtain ⟨σ, s1, s2, s3, -, s5⟩ := N28_2Fin.follow_of_subset (α := neg fun x => value (A.run x)) (β := neg fun x => value (B.run x))
    (s := -t) (u := -c') (t := -v) (v := -c) (by linarith [hc'.2]) (by linarith)
    ((run_cont A inA).comp continuousOn_neg fun x hx => flip hx) ((run_cont B inB).comp continuousOn_neg fun x hx => flip hx)
    (inj hA (ha.1.trans hc'.1) ht.2.le inA) (inj hB hc0 hv.2.le inB) (by simp only [neg, neg_neg]; rw [(arc_run h).2])
    (fun x hx => by
      obtain ⟨y, hy, e⟩ := him.subset ⟨-x, flip hx, rfl⟩
      refine ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
      simp only [neg, neg_neg]; rw [e])
  exact ⟨-c', by linarith [hc'.2], σ, s3, s1, s2, s5⟩

/-- A common outgoing arc of the paths is a common piece. -/
theorem ahead_of_co (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hh : A.run t ∈ half) (hhB : B.run v ∈ half) (h : Co (fun x => value (A.run x)) (fun x => value (B.run x)) t v) : Ahead A B t v := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := h
  have nb : ∀ (A : Curve) {t : ℝ}, t < 1 → A.run t ∈ half → ∃ ε > 0, ∀ x ∈ Icc t (t + ε), x ≤ 1 ∧ A.run x ∈ half := fun A t ht hh => by
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (inter_mem ((N17_2Window.continuous_run A).continuousAt.preimage_mem_nhds (half_open.mem_nhds hh)) (Iio_mem_nhds ht))
    rw [Real.ball_eq_Ioo] at h1
    refine ⟨ε / 2, by linarith, fun x hx => ?_⟩
    have := h1 (show x ∈ Ioo (t - ε) (t + ε) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ⟨le_of_lt this.2, this.1⟩
  obtain ⟨ε, hε, h1⟩ := nb A ht.2 hh
  obtain ⟨δ, hδ, h2⟩ := nb B hv.2 hhB
  obtain ⟨u', hu', a1, a2⟩ := hσ.short hu (ε := min ε δ) (lt_min hε hδ)
  have hσ' := hσ.mono' le_rfl hu'.2
  have a1' : u' ≤ t + ε := a1.trans (by linarith [min_le_left ε δ])
  have a2' : σ u' ≤ σ t + δ := a2.trans (by linarith [min_le_right ε δ])
  have hlt : σ t < σ u' := hσ'.mono ⟨le_rfl, hu'.1.le⟩ ⟨hu'.1.le, le_rfl⟩ hu'.1
  have hpos : ∀ x ∈ Icc t u', B.run (σ x) = A.run x := fun x hx => by
    have h3 := hσ'.maps hx
    rw [← half_val (h1 x ⟨hx.1, hx.2.trans a1'⟩).2, ← half_val (h2 (σ x) ⟨h3.1, h3.2.trans a2'⟩).2]
    exact congrArg pt (hσ'.pos x hx)
  refine ⟨u', ⟨hu'.1, (h1 u' ⟨hu'.1.le, a1'⟩).1⟩, σ u', ⟨hlt, (h2 _ ⟨hlt.le, a2'⟩).1⟩, ?_⟩
  refine arc_eq hA hB ht.1.le hu'.1 (h1 u' ⟨hu'.1.le, a1'⟩).1 hv.1.le hlt (h2 _ ⟨hlt.le, a2'⟩).1 (hpos t ⟨le_rfl, hu'.1.le⟩).symm ?_
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨σ x, hσ'.maps hx, hpos x hx⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hu'.1.le hσ'.cont hy
    exact ⟨x, hx, (hpos x hx).symm⟩

/-- **A walk rides on the rays near its interior times.** -/
theorem walk_rides {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.branching K) {z : ℕ → ℂ} (hz : denseList hWin z) {d : Candidate} (hd : d.valid K w) :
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
  filter_upwards [N47_2Fin.pieceFresh K w Complex.I z d hK hw hI hz hd, N47_2Fin.slitStep K w d hK hw hd, hfine,
    N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_state hK hw hd), N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_path hK hw hd .left),
    N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_path hK hw hd .right)] with g h1 h2 h3 h4 h5 h6 ha s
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

/-- **Step 2.** -/
theorem innerStep {K : ℝ} (hK : 4 < K) : InnerStep K := by
  intro w hw d e hd he s
  have hk := N47_2Fin.dual_flowing hK
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z :=
    N28_2Fin.exists_dense_seeds hWin ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
  have hkeep := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    half_keep hk (N47_2Fin.outerSteps_valid K w) s.θ (hz.1 (mem_range_self i)) (hz.1 (mem_range_self j))
  rw [← N56_9Fin.out_law] at hkeep
  filter_upwards [walk_rides hK hw hz hd, walk_rides hK hw hz he, ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable hkeep]
    with g h1 h2 h3 ha hb t ht v hv hm hh
  obtain ⟨hA, r1⟩ := h1 ha s
  obtain ⟨hB, r2⟩ := h2 hb s
  have hhB : (e.front K w g s).run v ∈ half := by
    obtain ⟨a, -, b, -, h⟩ := hm
    exact (arc_run h).2 ▸ hh
  obtain ⟨i, τ, hτ, g1⟩ := r1 t ht hh
  obtain ⟨j, τ', hτ', g2⟩ := r2 v hv hhB
  have hc := co_of_meet hA hB ht hv hm hh
  have hst := g1.pos.trans ((show value ((d.front K w g s).run t) = value ((e.front K w g s).run v) by
    obtain ⟨a, -, b, -, h⟩ := hm
    rw [(arc_run h).2]).trans g2.pos.symm)
  have hc' := h3 j i τ hτ τ' hτ' hst ((g1.co_neg.symm.trans hc).trans g2.co_neg)
  exact ahead_of_co hA hB ht hv hh hhB ((g1.co.trans hc').trans g2.co.symm)

end IGBlueprint.Lib.N59_1Fin
