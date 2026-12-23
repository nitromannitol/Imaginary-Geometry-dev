import IGBlueprint.Lib.N59_1FinTrk
import IGBlueprint.Lib.N67_1FinLap
import IGBlueprint.Lib.N65_4FinCdn

/-!
# Node 65.4, the lap rule: the walks of the comparisons

`Wlk.land_both`: at a landing of the walk of a candidate the heights on both banks of the last excursion are known (`LandBoth`). `ae_front`: almost surely the walk
of a candidate is a `Track` of 59.1 with `LandBoth`; the proof is the one of `N59_1Fin.trackStep`. `spot_of_track`: such a walk has at each real point all that is
asked in `Spot`, with no turns and the side of the root on which the point lies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N67_1Fin (LandBoth)

/-- **The landings of the walk of a candidate**, with the heights on both banks. -/
theorem walk_land {k : ℝ} {C : Set Sample} {b : Steps} {s : Side} {r : ℝ} {c : Outward} {g ω : HField} {S A : Curve} {N : ℕ} {t y : ℝ}
    (h : Wlk k C b s r c g ω S A N) (ht : t ∈ Ioo (0 : ℝ) 1) (hy : A.run t = realPt y) {σ : Side} (hσ : 0 < σ.sign * (y - r)) :
    LandBoth k g r σ S A t y := by
  intro a ha hup
  obtain ⟨n, hn, T, T', h0, h1, htI, hAt, hd, hS⟩ := h.ioc N le_rfl 1 zero_le_one le_rfl h.at_end t ⟨ht.1, ht.2.le⟩
  rcases hS with ⟨hr, f, θ, q, κ, hq, hF, hm⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
  · refine hF.land_both ?_ htI ht.2 hy hσ ha hup
    rcases h0.eq_or_lt with e | e
    · exact Or.inl e.symm
    · right
      have hT1 := htI.1.trans ht.2
      obtain ⟨m, -, -, -, T₀, hT₀, f', θ', q', ξ, hL⟩ := h.before hn.le e hT1.le hAt hr
      obtain ⟨z, hz, -⟩ := hL.real ⟨hT₀, le_rfl⟩ hT1
      exact ⟨z, hz⟩
  · exact (hL.no_land htI ht.2 ha hup).elim

/-- What is used about the walk `A` with the stem `S` and the root `r`. -/
def Front (C : Set Sample) (k θ : ℝ) (b : Steps) (g : HField) (r : ℝ) (S A : Curve) : Prop :=
  Track C k θ b g r S A ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) → LandBoth k g r σ S A t y

/-- **The walks of the candidates.** -/
theorem ae_front {K : ℝ} (hK : 4 < K) {C : Set Sample} (hC : Carrier (dual K) C) {w : Word} (hw : w.branching K) {d : Candidate} (hd : d.valid K w) (s : Side) :
    ∀ᵐ g ∂w.field K, d.available K w g →
      Front C (dual K) s.θ (clean (w.outerSteps K)) (shift (centeredOut (dual K) g) (s.θ * chi (dual K))) d.root (d.stem K w g) (d.front K w g s) := by
  have hk := N47_2Fin.dual_flowing hK
  have hbv := N47_2Fin.outerSteps_valid K w
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  filter_upwards [walk_launchE hK hw hd s hE hf, slit_good hK hw hd, N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_state hK hw hd),
    N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_path hK hw hd s)] with g h1 h2 h3 h4 ha
  have hl := N47_2Fin.live_of_available (K := K) (w := w) h3 ha
  have hP : Path (dual K) ((d.slit K w g).stepMean (dual K)) [ev s] (d.slit K w g).state.h := h4 hl
  obtain ⟨hSt, hview⟩ := h2
  have hfit : Fit (dual K) (own K w d) [ev s] (d.slit K w g).state.chart (d.slit K w g).state.past (d.slit K w g).state.w
      (d.slit K w g).state.last := N47_2Fin.fit_mono (hSt.live hl).1 fun i hi => by
    rw [List.mem_singleton.1 hi]; exact List.mem_append_right _ (N47_2Fin.side_mem s)
  set c := d.slit K w g with hc
  set r := N47_2Fin.Pie.root d with hr
  -- the number of stages
  set N := Outward.count (dual K) (c.stepMean (dual K)) [ev s] c.state.h with hN
  have hwalk : d.walks K w g s = (runOf (dual K) [ev s] c N).state.past := rfl
  have hlive : ∀ n < N, (runOf (dual K) [ev s] c n).state.done = false := fun n hn => by
    have h5 : ¬ (runOf (dual K) [ev s] c n).ended [ev s] := Nat.notMem_of_lt_sInf hn
    by_contra h6
    exact h5 (Or.inl (by simpa using h6))
  obtain ⟨a1, a2, a3, a4⟩ := N61_4Fin.walk_done hk hP
  change (runOf (dual K) [ev s] c N).state.past.start = _ at a1
  change (runOf (dual K) [ev s] c N).state.past.finish = _ at a2
  change (runOf (dual K) [ev s] c N).state.past.trace ⊆ _ at a3
  change (runOf (dual K) [ev s] c N).state.past.Simple at a4
  have hcont : ContinuousOn (translate (r : ℂ) ∘ c.state.chart) (closure half) :=
    (N5_2.continuous_translate _).comp_continuousOn hfit.geo.cont
  have hinj : InjOn (translate (r : ℂ) ∘ c.state.chart) (runOf (dual K) [ev s] c N).state.past.trace :=
    (N5_2L.translate_injective _).comp_injOn (hfit.geo.inj_seen.mono (Geo.seen_of a3 fun σ x hx hm =>
      (N47_3Fin.run_offV hk (self_turn (ev s)) hfit hP N).1 x (N7_2Fin.ray_ne hx) hm))
  have hfront : d.front K w g s = (runOf (dual K) [ev s] c N).state.past.map (translate (r : ℂ) ∘ c.state.chart) := by
    show (d.walks K w g s).map (d.outward ∘ c.state.chart) = _
    rw [outward_eq hd.1 hd.2.1, hwalk]
  have hstem : d.stem K w g = c.state.past.map (translate (r : ℂ)) := by
    show c.state.past.map d.outward = _
    rw [outward_eq hd.1 hd.2.1]
  rw [root_eq hd.1 hd.2.1]
  have hW : Wlk (dual K) C (clean (w.outerSteps K)) s r c (shift (centeredOut (dual K) g) (s.θ * chi (dual K))) (centeredOut (dual K) g)
      (d.stem K w g) (d.front K w g s) N :=
    { hk := hk
      fit := hfit
      path := hP
      view := hview
      test := fun n hn hr => hT _ _ _ (h1 ha n (ev s) (Wlk.step n hn).2 hr)
      shft := rfl
      stem := hstem
      simple := by rw [hfront]; exact N61_4Fin.map_simple a3 hcont hinj a4
      finish := by
        rw [hfront, (N7_3Fin.map_facts a3 hcont).2.1, a2]
        show translate (r : ℂ) (c.state.chart pole) = pole
        rw [hfit.geo.inf]; rfl
      last := hfront.symm
      live := hlive }
  exact ⟨hW.track (clean_valid hbv) fun y c h5 h6 => clean_jump hbv h6 h5, fun t ht y hy σ hσ => walk_land hW ht hy hσ⟩

theorem turn_none (s σ : Side) : turnAngle s σ 0 = s.θ := by simp [turnAngle]

/-- **The walk of a candidate at a real point.** -/
theorem spot_of_track {C : Set Sample} {k θ : ℝ} {b : Steps} {g : HField} {r : ℝ} {S A : Curve} (h : Front C k θ b g r S A) {t y : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hy : A.run t = realPt y) {σ : Side} (hσ : 0 < σ.sign * (y - r)) : Spot C k θ b g r S A σ t y := by
  obtain ⟨h1, h2⟩ := h
  have h3 : ∀ {u x : ℝ}, u ∈ Ioo (0 : ℝ) 1 → A.run u = realPt x → 0 < σ.sign * (x - r) → Landed k g r σ S A u x := fun hu hx hx' => h1.land _ hu _ hx σ hx'
  refine ⟨h1.simple, h1.sub, ht, hy, hy ▸ h1.off t ht, hσ, h1.arr t ht y hy, fun _ => h3 ht hy hσ, fun _ => ?_, h1.go t ht y hy σ hσ⟩
  have h4 : ∀ᶠ u in 𝓝 t, 0 < σ.sign * ((value (A.run u)).re - r) :=
    (re_cont A hy).eventually ((isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))).mem_nhds hσ)
  obtain ⟨a, ha, h5⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds (s := Iio t) h4)
  refine ⟨max a 0, max_lt ha ht.1, fun u hu _ x hx => ?_⟩
  have h6 : 0 < σ.sign * ((value (A.run u)).re - r) := h5 ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
  rw [hx, show (value (realPt x)).re = x from Complex.ofReal_re x] at h6
  exact ⟨h6, h3 ⟨(le_max_right _ _).trans_lt hu.1, hu.2.trans ht.2⟩ hx h6⟩

end IGBlueprint.Lib.N65_4Fin
