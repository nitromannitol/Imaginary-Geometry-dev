import IGBlueprint.Lib.N61_4FinGer
import IGBlueprint.Lib.N47_2FinPieDefs
import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N47_2FinPla
import IGBlueprint.Lib.N47_2FinPieRun
import IGBlueprint.Lib.N43_2FinCls
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N56_9FinAsm

/-!
# Node 61.4, step 1: near a point of an arm the arm is the first visit of a ray

`walk_facts`: the two walks at the tip of a slit are simple curves from `0` to infinity, on which the chart of the slit is injective.
`germ_ray`: the first visit of a point by a ray is a fresh time. `germStep`: `GermStep` from `PieceFresh`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (Slit)
open IGBlueprint.Lib.N25_6Fin (Alive)

local notation "𝕀" => unitInterval

/-! ### The walks at the tip -/

section Walk

variable {k θ : ℝ} {s : Side} {b : Steps} {h : HField}

theorem push_forever (c : Outward) (x : SwitchState) (i : BoundaryTurn) (a : Option Stage) (e : Option Side) (L : ℝ≥0∞)
    (hc : c.index = 0) : (c.push x i a e ⊤ L).index = 0 ∨ (c.push x i a e ⊤ L).state.done = true := by
  by_cases hL : L = ⊤
  · right; subst hL; simp [Outward.push]
  · left
    have : ¬ (⊤ : ℝ≥0∞) ≤ L := fun h => hL (top_le_iff.1 h)
    simp [Outward.push, this, hc]

/-- The turn which runs forever ends with the path. -/
theorem index_forever (n : ℕ) : (Outward.atStage k b [foreverTurn θ s] h n).index = 0 ∨
    (Outward.atStage k b [foreverTurn θ s] h n).state.done = true := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [atStage_succ]
    set c := Outward.atStage k b [foreverTurn θ s] h n
    by_cases he : c.ended [foreverTurn θ s]
    · rw [step_ended he]; exact ih
    obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
    obtain rfl := List.mem_singleton.1 hi
    have h0 : c.index = 0 := ih.resolve_right (by rw [hd]; simp)
    by_cases hr : c.state.runs k (foreverTurn θ s).θ
    · rw [step_flow he hidx hr]; exact push_forever _ _ _ _ _ _ h0
    · rw [step_walk he hidx hr]; exact push_forever _ _ _ _ _ _ h0

theorem walk_done (hk : flowing k) (hP : N42_1Fin.Path k b [foreverTurn θ s] h) :
    let q := (Outward.result k b [foreverTurn θ s] h).state.past
    q.start = pt 0 ∧ q.finish = pole ∧ q.trace ⊆ closure half ∧ q.Simple := by
  have hu : ∀ i ∈ [foreverTurn θ s], ∀ j ∈ [foreverTurn θ s], |i.θ - j.θ| ≤ π := fun i hi j hj => by
    rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le
  intro q
  have hq : q = (Outward.atStage k b [foreverTurn θ s] h (bound b [foreverTurn θ s])).state.past := by
    show (Outward.result _ _ _ _).state.past = _
    rw [result_eq hk hu hP]
  have hS := hP.st (bound b [foreverTurn θ s])
  have hd : (Outward.atStage k b [foreverTurn θ s] h (bound b [foreverTurn θ s])).state.done = true := by
    rcases ended_bound hk hu hP with h1 | h1
    · exact h1
    · refine (index_forever _).resolve_left fun h2 => ?_
      rw [h2] at h1; simp at h1
  have h1 := hS.dead hd
  have h2 := hS.tame
  rw [← hq] at h1 h2
  refine ⟨h2.start, h1, h2.sub, h2.simple ?_⟩
  by_contra h3
  have h4 : q.trace ⊆ {q.start} := by
    intro x hx
    by_contra h5
    exact h3 ⟨x, hx, q.start, N7_3Fin.start_mem q, h5⟩
  have h5 := h4 (N7_3Fin.finish_mem q)
  rw [h1, h2.start] at h5
  exact OnePoint.coe_ne_infty _ (mem_singleton_iff.1 h5).symm

end Walk

/-! ### The arms outside and in the disc -/

section Arm

variable {f φ : SphereMap} {q Z : Curve} {d : Candidate}

/-- The outer chart of a slit. -/
structure Arm (φ : SphereMap) (Z : Curve) : Prop where
  cont : ContinuousOn φ (closure half)
  maps : MapsTo φ (closure half) (closure half)
  inj : InjOn φ Z.trace
  pol : φ pole = pole
  start : Z.start = pt 0
  finish : Z.finish = pole
  sub : Z.trace ⊆ closure half
  simple : Z.Simple

theorem arm_of (hG : Geo f q) (hT : N47_2Fin.Turn d.frame) (hp : d.frame pole = pt 0) (h0 : Z.start = pt 0) (h1 : Z.finish = pole)
    (hs : Z.trace ⊆ closure half) (hZ : Z.Simple) (hoff : ∀ x : ℝ, x ≠ 0 → realPt x ∈ Z.trace → f (realPt x) ∉ q.trace) :
    Arm (d.outward ∘ f) Z where
  cont := (N47_2Fin.turn_exchange.cont.comp hT.cont).comp_continuousOn hG.cont
  maps := (N47_2Fin.turn_exchange.maps'.comp hT.maps').comp hG.maps
  inj := by
    have h2 := Geo.seen_of (f := f) (q := q) hs fun s x hx hm => hoff x (N7_2Fin.ray_ne hx) hm
    exact (N47_2Fin.turn_exchange.inj.comp hT.inj).comp_injOn (hG.inj_seen.mono h2)
  pol := by
    show exchange (d.frame (f pole)) = pole
    rw [hG.inf, hp]; exact N7_1C.exchange_zero
  start := h0
  finish := h1
  sub := hs
  simple := hZ

theorem cont_out {u : ℂ} (hu : u ∈ H) : ContinuousOn (roundOut u) (closure half) :=
  (N47_2Fin.continuousOn_roundIn hu).comp N47_2Fin.turn_exchange.cont.continuousOn N47_2Fin.turn_exchange.maps'

theorem inj_out {u : ℂ} (hu : u ∈ H) : InjOn (roundOut u) (closure half) :=
  (N47_2Fin.injOn_roundIn hu).comp N47_2Fin.turn_exchange.inj.injOn N47_2Fin.turn_exchange.maps'

theorem map_simple {c : Curve} {g : SphereMap} (hc : c.trace ⊆ closure half) (hg : ContinuousOn g (closure half)) (hi : InjOn g c.trace)
    (hs : c.Simple) : (c.map g).Simple := by
  have h1 : ∀ u ∈ 𝕀, c.run u ∈ c.trace := fun u hu => ⟨u, hu, rfl⟩
  obtain ⟨σ, hσ⟩ := clock_all (γ := g ∘ c.run) (hg.comp (N5_2Fin.continuousOn_run c) fun u hu => hc (h1 u hu))
  exact hσ.simple fun u hu v hv h => hs hu hv (hi (h1 u hu) (h1 v hv) h)

/-- **An inner stretch of the arm in the disc**, around the image of a point `e` of the arm outside. -/
theorem Arm.stretch (h : Arm φ Z) {u : ℂ} (hu : u ∈ H) {e : ℂ} (he : e ∈ H) (hm : pt e ∈ (Z.map φ).trace)
    (hne : pt e ≠ (Z.map φ).start) : (Z.map (roundOut u ∘ φ)).Simple ∧ (Z.map φ).trace ⊆ closure half ∧
      (Z.map (roundOut u ∘ φ)).trace = roundOut u '' (Z.map φ).trace ∧ ∃ p x q : ℝ, 0 < p ∧ x ∈ Ioo p q ∧ q < 1 ∧
        (Z.map (roundOut u ∘ φ)).run x = roundOut u (pt e) ∧ ((Z.map (roundOut u ∘ φ)).part p q).trace ⊆ disc := by
  have hc : ContinuousOn (roundOut u ∘ φ) (closure half) := (cont_out hu).comp h.cont h.maps
  have hi : InjOn (roundOut u ∘ φ) Z.trace := (inj_out hu).comp h.inj (h.maps.mono_left h.sub)
  have t1 : (Z.map φ).trace = φ '' Z.trace := N19_2.trace_map_eq h.sub h.cont
  have t2 : (Z.map (roundOut u ∘ φ)).trace = (roundOut u ∘ φ) '' Z.trace := N19_2.trace_map_eq h.sub hc
  obtain ⟨a1, a2⟩ := N43_4Fin.map_ends h.sub h.cont
  obtain ⟨b1, b2⟩ := N43_4Fin.map_ends h.sub hc
  have hs := map_simple h.sub hc hi h.simple
  have hec : pt e ∈ closure half := subset_closure ⟨e, he, rfl⟩
  have hpc : Z.finish ∈ closure half := h.sub (N7_3Fin.finish_mem Z)
  rw [h.finish] at hpc
  have hF : (Z.map φ).trace ⊆ closure half := by rw [t1]; exact (h.maps.mono_left h.sub).image_subset
  have hBF : (Z.map (roundOut u ∘ φ)).trace = roundOut u '' (Z.map φ).trace := by rw [t1, t2, image_comp]
  refine ⟨hs, hF, hBF, ?_⟩
  set B := Z.map (roundOut u ∘ φ) with hB
  obtain ⟨x, hx, hxe⟩ : roundOut u (pt e) ∈ B.trace := by rw [hBF]; exact ⟨_, hm, rfl⟩
  have hx0 : 0 < x := hx.1.lt_of_ne fun h0 => hne (inj_out hu hec (hF (N7_3Fin.start_mem _)) (by
    rw [← hxe, ← h0, a1]; exact b1))
  have hx1 : x < 1 := hx.2.lt_of_ne fun h0 => by
    have h1 : roundOut u (pt e) = roundOut u pole := by
      rw [← hxe, h0]; refine b2.trans ?_
      rw [h.finish]; show roundOut u (φ pole) = _; rw [h.pol]
    exact OnePoint.coe_ne_infty e (inj_out hu hec hpc h1)
  have hd : roundOut u (pt e) ∈ disc := (N47_2Fin.bijOn_roundIn hu).mapsTo (N47_2Fin.turn_exchange.maps ⟨e, he, rfl⟩)
  have ho : IsOpen disc := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hn : B.run ⁻¹' disc ∈ 𝓝 x := (N17_2Window.continuous_run B).continuousAt.preimage_mem_nhds (ho.mem_nhds (by rw [hxe]; exact hd))
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (inter_mem hn (Ioo_mem_nhds hx0 hx1))
  rw [Real.ball_eq_Ioo] at h1
  have h2 : ∀ y ∈ Icc (x - ε / 2) (x + ε / 2), B.run y ∈ disc ∧ y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    h1 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hp := (h2 (x - ε / 2) ⟨le_rfl, by linarith⟩).2
  have hq := (h2 (x + ε / 2) ⟨by linarith, le_rfl⟩).2
  refine ⟨x - ε / 2, x, x + ε / 2, hp.1, ⟨by linarith, by linarith⟩, hq.2, hxe, ?_⟩
  rw [N15_1.trace_part B hp.1.le (by linarith) hq.2.le]
  rintro _ ⟨y, hy, rfl⟩
  exact (h2 y hy).1

end Arm

/-! ### The ray -/

section Ray

variable {γ : Ray} {z e : ℂ} {k θ T τ : ℝ} {X : Set ℂ}

theorem trk_half {β : ℝ → ℂ} (h : N43_1Fin.Trk β z T) (hs : h.crv.trace ⊆ closure half) : ∀ t ≤ T, pt (β t) ∈ closure half := fun t ht => by
  refine hs ?_
  rw [N43_1Fin.Trk.trace_crv]
  exact ⟨β t, Or.inr ⟨t, ht, rfl⟩, rfl⟩

/-- **The first visit is fresh, and the germ of the ray is the germ of its path.** -/
theorem germ_ray (hf : N28_2Fin.Fine (around hWin z) γ) (hT : T ∈ Alive (around hWin z) γ) (hτ : τ < T)
    (hez : e ≠ z) (h1 : N43_1Fin.pos hWin z γ τ = e) (h2 : ∀ t < τ, N43_1Fin.pos hWin z γ t ≠ e)
    (h3 : ∃ N ∈ 𝓝 τ, N43_1Fin.pos hWin z γ '' N ⊆ X) (h4 : ∀ N ∈ 𝓝 τ, ∃ O ∈ 𝓝 e, X ∩ O ⊆ N43_1Fin.pos hWin z γ '' N) :
    let a := Passage.fromRay hWin z γ (.flow k 0 0) θ 0
    a.fresh τ ∧ a.pos τ = e ∧ Germ a τ X := by
  intro a
  have hA : Iic T ⊆ Alive (around hWin z) γ := N28_2Fin.low_alive hT
  have hp : ∀ t ∈ Alive (around hWin z) γ, a.pos t = N43_1Fin.pos hWin z γ t := fun t ht => hf.pos_eq ht
  have hn : Iio T ∈ 𝓝 τ := Iio_mem_nhds hτ
  have im : ∀ N : Set ℝ, a.pos '' (N ∩ Iio T) = N43_1Fin.pos hWin z γ '' (N ∩ Iio T) := fun N =>
    image_congr fun t ht => hp t (hA (mem_Iic.2 (le_of_lt ht.2)))
  have hτA := hA hτ.le
  have hpe : a.pos τ = e := (hp τ hτA).trans h1
  refine ⟨?_, hpe, ?_, fun N hN => ?_⟩
  · have hP : N28_2Fin.IsPath a := hf.isPath
    obtain ⟨d, hd, hI, hc, hi, -⟩ := hP.arc τ hτA
    refine N28_2Fin.fresh_of hP (r := τ - d) (by linarith) (hI ⟨le_rfl, by linarith⟩) hτA
      (hi.mono (Icc_subset_Icc le_rfl (by linarith))) fun h5 => ?_
    rcases hf.earlier_subset (hA (show τ - d ≤ T by linarith)) h5 with h6 | ⟨t, ht, h6⟩
    · exact hez (hpe.symm.trans h6)
    · have ht : t ≤ τ - d := ht
      exact h2 t (by linarith) ((hp t (hA (show t ≤ T by linarith))).symm.trans (h6.trans hpe))
  · obtain ⟨N, hN, h5⟩ := h3
    exact ⟨_, inter_mem hN hn, by rw [im]; exact (image_mono inter_subset_left).trans h5⟩
  · obtain ⟨O, hO, h5⟩ := h4 _ (inter_mem hN hn)
    exact ⟨O, hpe ▸ hO, h5.trans (by rw [← im]; exact image_mono inter_subset_left)⟩

/-- A ray does not stop. -/
theorem ray_moves (hf : N28_2Fin.Fine (around hWin z) γ) (hτ : τ ∈ Alive (around hWin z) γ) :
    ∀ᶠ t in 𝓝[>] τ, N43_1Fin.pos hWin z γ t ≠ N43_1Fin.pos hWin z γ τ := by
  have hP : N28_2Fin.IsPath (Passage.fromRay hWin z γ (.flow 0 0 0) 0 0) := hf.isPath
  obtain ⟨d, hd, hI, hc, hi, -⟩ := hP.arc τ hτ
  filter_upwards [Ioo_mem_nhdsGT (show τ < τ + d by linarith)] with t ht h
  have h1 : t ∈ Icc (τ - d) (τ + d) := ⟨by linarith [ht.1], ht.2.le⟩
  have h2 : τ ∈ Icc (τ - d) (τ + d) := ⟨by linarith, by linarith⟩
  have h3 := hi h1 h2 (((hf.pos_eq (hI h1)).trans h).trans (hf.pos_eq hτ).symm)
  exact ht.1.ne' h3

end Ray

/-- **Step 1** from `PieceFresh`. -/
theorem germStep (h : N47_2Fin.PieceFresh) : GermStep := by
  intro K w z d hK hw hz hd
  have hk := N47_2Fin.dual_flowing hK
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hfine : ∀ᵐ g ∂w.field K, ∀ i, ∀ s : Side,
      N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 : ∀ s : Side, ∀ᵐ g ∂w.field K,
        N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) := fun s => by
      refine ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable (f := centeredOut (dual K))
        (p := fun g => N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) g)) ?_
      rw [N56_9Fin.out_law]
      exact N43_2Fin.ae_fine_half hk (N47_2Fin.outerSteps_valid K w) (hz.1 (mem_range_self i))
    filter_upwards [h1 .left, h1 .right] with g a1 a2 s
    cases s
    · exact a1
    · exact a2
  filter_upwards [h K w Complex.I z d hK hw hI hz hd, N47_2Fin.slitStep K w d hK hw hd, hfine,
    N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_state hK hw hd), N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_path hK hw hd .left),
    N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_path hK hw hd .right)] with g h1 h2 h3 h4 h5 h6 ha
  have hl := N47_2Fin.live_of_available (K := K) (w := w) h4 ha
  have hS := h2 ha
  have hP : ∀ s : Side, N42_1Fin.Path (dual K) ((d.slit K w g).stepMean (dual K)) [foreverTurn s.θ s] (d.slit K w g).state.h := fun s => by
    cases s
    · exact h5 hl
    · exact h6 hl
  have hA : ∀ s, Arm (d.outward ∘ (d.slit K w g).state.chart) (d.walks K w g s) := fun s => by
    obtain ⟨a1, a2, a3, a4⟩ := walk_done hk (hP s)
    exact arm_of hS.geo (N47_2Fin.turn_frame hd.1 hd.2.1) (N47_2Fin.frame_pole hd.1 hd.2.1) a1 a2 a3 a4 (hS.off s)
  have hbank : ∀ s, d.banks K w Complex.I g s = (d.walks K w g s).map (roundOut Complex.I ∘ d.outward ∘ (d.slit K w g).state.chart) := fun s => by
    have : d.chart K w Complex.I g = roundOut Complex.I ∘ d.outward ∘ (d.slit K w g).state.chart := funext fun x => by
      show roundIn _ _ = roundIn _ (exchange (exchange _))
      rw [N3_2.exchange_exchange]
    show (d.walks K w g s).map (d.chart K w Complex.I g) = _
    rw [this]
  refine ⟨d.outward ((d.slit K w g).state.chart (pt 0)), fun s => ?_, fun s e he hm hne => ?_⟩
  · refine (N43_4Fin.map_ends (hA s).sub (hA s).cont).1.trans ?_
    rw [(hA s).start]; rfl
  have hst : (d.front K w g s).start = d.outward ((d.slit K w g).state.chart (pt 0)) := by
    refine (N43_4Fin.map_ends (hA s).sub (hA s).cont).1.trans ?_
    rw [(hA s).start]; rfl
  obtain ⟨hB, hF, hBF, p, x, q, hp, hx, hq, hex, hin⟩ := (hA s).stretch hI he hm (by rw [← hst] at hne; exact hne)
  rw [← hbank] at hB hBF hex hin
  obtain ⟨i, n, r, hr, t, ht, heq, hfr⟩ := h1 ha s p ⟨hp, hx.1.trans (hx.2.trans hq)⟩ q ⟨hx.1.trans hx.2, hq⟩ hin
  have hf := h3 i s
  obtain ⟨hβ, hg⟩ := N43_2Fin.trk_fine hf n
  rw [hg] at heq hfr
  have hlow : Iic (Ray.endTime (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n) ⊆
    Alive (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) := fun t ht => ⟨n, ht⟩
  obtain ⟨hez, τ, hτ, e1, e2, e3, e4⟩ := germ_core hβ (cont_out hI) (inj_out hI)
    (fun τ hτ => subset_closure ⟨_, (N43_2Fin.path_of_fine hf).maps (hlow hτ), rfl⟩) (subset_closure ⟨_, hz.1 (mem_range_self i), rfl⟩) hB hF hBF hp.le hq.le
    hr.1 ht.1 ht.2 heq hfr hx hex (subset_closure ⟨e, he, rfl⟩) fun τ hτ => ray_moves hf (hlow hτ.le)
  exact ⟨i, τ, hez, germ_ray hf (hlow (mem_Iic.2 le_rfl)) hτ hez e1 e2 e3 e4⟩

end IGBlueprint.Lib.N61_4Fin
