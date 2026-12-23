import IGBlueprint.Lib.N30_4FinDefs
import IGBlueprint.Lib.N29_12FinRead
import IGBlueprint.Lib.N29_12FinTest
import IGBlueprint.Lib.N29_6FinStop
import IGBlueprint.Lib.N27_5FinHR
import IGBlueprint.S28Graph

/-!
# Node 30.4: the first piece of an ordinary ray

`initialReads`: the first piece of an ordinary ray, up to its exit from a small disc centred at its seed,
is read by the frozen graph of the travel disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin N25_1Fin N28_2Fin N28_4Fin N29_11Fin N29_12Fin

variable {k : ℝ} {U V O : Window} {z : ℂ}

/-- **The first exit of a regular ray**: its time is live, the ray stays in the closure of the window before it,
and the front at this time is the stopped trace. -/
theorem first_exit {p : Seed} {A : Window} {γ : Ray} (hrg : Rg p A γ) (h0 : (0 : ℂ) ∈ points V)
    (hV : insideCompactly V A) :
    ∃ t, Ray.live A γ t ∧ (∀ v ≤ t, (Ray.atClock A γ v).η v ∈ closure (points V)) ∧
      (Ray.atClock A γ t).prefixTo t = (Ray.stop A V γ).exitPath V := by
  obtain ⟨N, hN⟩ := exists_level hrg.ex hV
  have hstop := hrg.stop_eq h0 hV (subset_closure.trans hN)
  have hNout : (γ N).η ((γ N).exitTime (exhauster A N)) ∉ points V :=
    fun h1 => (hrg.adm N).leaves.1 (hN (subset_closure h1))
  have hNW : Leaves V (γ N) := leaves_of h0 (hrg.adm N).tendsto (hrg.adm N).continuous_η ⟨_, hNout⟩
  set T := (γ N).exitTime V with hT
  have hTe : T ≤ Ray.endTime A γ N := N22_1Fin.exitTime_le h0 (hrg.adm N).tendsto hNout
  have hT1 : (Ray.stop A V γ).exitTime V = T := by
    rw [hstop]; exact N22_1Fin.exitTime_congr (SamePast.absolute (γ N) _) hNW le_rfl
  have hpos : ∀ v ≤ T, (Ray.atClock A γ v).η v = (γ N).η v := fun v hv =>
    ((walks_of_rg hrg).read (hv.trans hTe)).2
  refine ⟨T, ⟨N, hTe⟩, fun v hv => ?_, ?_⟩
  · rw [hpos v hv]
    have hcl : v ∈ closure (Iio T) := by rw [closure_Iio]; exact hv
    exact map_mem_closure (hrg.adm N).continuous_η hcl fun s hs => hNW.2 s hs
  · unfold PlaneRay.exitPath
    rw [hT1]
    refine N29_6Fin.prefixTo_congr (T := T) (fun u hu => ?_) le_rfl
    rw [N30_1ClockConsistency.atClock_past_eq (fun i => exhausts_mono hrg.ex (Nat.le_succ i)) hrg.cons hu ⟨N, hTe⟩,
      hpos u hu, hstop]
    show _ = (γ N).η (min T u)
    rw [min_eq_right hu]

/-- Two maps which read the exits of proper fields agree on the plane field. -/
theorem ae_spc_plane (hk : flowing k) {W : Window} (hP : Pr V O) (hW : properData W fun _ => 0)
    (hOW : insideCompactly O W) {G G' : ModField O (sd k).r → Curve} (hG : Spc k V O W G) (hG' : Spc k V O W G') :
    ∀ᵐ y ∂wpField (sd k).r, G (reduceField (sd k).r (restrictField O y.rep)) =
      G' (reduceField (sd k).r (restrictField O y.rep)) := by
  have hr := N21_2.seed_r_pos (good hk)
  have h := ae_eq_plane hk hP hW hOW hG.1 hG'.1 hG.2 hG'.2 0 0
  have hS : MeasurableSet {y : WPField (sd k).r | G (y.part O) = G' (y.part O)} :=
    measurableSet_eq_fun (hG.1.comp (measurable_part hr O)) (hG'.1.comp (measurable_part hr O))
  rw [← law_nf (good hk) 0 0]
  exact (ae_map_iff (measurable_nf _ _ _).aemeasurable hS).2 h

/-- The same for the field of a proper window. -/
theorem ae_spc_proper (hk : flowing k) {W A : Window} {m : ℂ → ℝ} (hP : Pr V O) (hW : properData W fun _ => 0)
    (hOW : insideCompactly O W) {G G' : ModField O (sd k).r → Curve} (hG : Spc k V O W G) (hG' : Spc k V O W G')
    (hA : properData A m) (hOA : insideCompactly O A) :
    ∀ᵐ H ∂gffLaw A m, G (reduceField (sd k).r (restrictField O H)) =
      G' (reduceField (sd k).r (restrictField O H)) := by
  have hr := N21_2.seed_r_pos (good hk)
  have hne : (points O).Nonempty := ⟨0, hP.2.2.2.1.2 (subset_closure hP.1)⟩
  have hred : ∀ {B : Window} (H : Fld B), reduceField (sd k).r (restrictField O H) = reduceField (sd k).r (pf k O H) :=
    fun H => Quot.sound (pf_congr hk hne H)
  have hS : MeasurableSet {H : PlaneField | G (reduceField (sd k).r (restrictField O H)) =
      G' (reduceField (sd k).r (restrictField O H))} := by
    have h1 : Measurable fun H : PlaneField => reduceField (sd k).r (restrictField O H) :=
      (measurable_reduceField _).comp (N2_3R.measurable_restrictField le_top)
    exact measurableSet_eq_fun (hG.1.comp h1) (hG'.1.comp h1)
  have h1 : ∀ᵐ H ∂plaw (sd k), G (reduceField (sd k).r (restrictField O H)) =
      G' (reduceField (sd k).r (restrictField O H)) := by
    rw [plaw, N28_3.plane_background_law (good hk)]
    exact (ae_map_iff (N21_2.measurable_rep hr).aemeasurable hS).2 (ae_spc_plane hk hP hW hOW hG hG')
  have h2 := N29_11Fin.ae_local hk (m := m) hA.1 hA.2.2.2.2 hOA hne
    (p := fun f => G (reduceField (sd k).r f) = G' (reduceField (sd k).r f))
    (h1.mono fun H hH => by rw [← hred]; exact hH)
  exact h2.mono fun H hH => by rw [hred]; exact hH

/-- **A map which reads the exits of the fields of one window reads the ray of every background.** -/
theorem ae_sample_read (hk : flowing k) {b : Background} (hb : b.fits (sd k)) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b (sd k) P z θ h γ)
    {W : Window} (hP : Pr V O) (hW : properData W fun _ => 0) (hOW : insideCompactly O W)
    {G : ModField O (sd k).r → Curve} (hG : Spc k V O W G) (hO : insideCompactly O (around b.U z)) :
    ∀ᵐ x ∂P, G (reduceField (sd k).r (moveField O z (θ * (sd k).σ) (h x))) =
      (Ray.stop (around b.U z) V (γ x)).exitPath V := by
  have hgr : PlaneGraph (sd k) := (IGBlueprint.n28_3 k 0 0 hk (by linarith [chi_pos' hk])).2.2.1
  have hlg := spc_lg hk hgr hP hW hOW
  have hr := N21_2.seed_r_pos (good hk)
  have hOle : O ≤ around b.U z := subset_closure.trans hO.2
  have hmv : ∀ g : Fld b.U, restrictField O (moveField (around b.U z) z (θ * (sd k).σ) g) =
      moveField O z (θ * (sd k).σ) g := fun g => restrict_moveField hOle around_maps g
  obtain ⟨hz, -, hs⟩ := hs
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * (sd k).σ) (h x)))
        (maximal (sd k) (around U z) fun w => m (w + z) + θ * (sd k).σ) := by
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact hs'
    have hpd := N30_2Around.properData_around (θ * (sd k).σ) h1 hU h3 h2 hz
    have E := exitLaws_of N22_1Fin.n22_1_of (good hk) hpd
    have hVW : exitWindow V (around U z) := ⟨hP.1, hP.2.1, hP.2.2.2.1.1, hP.2.2.2.1.2.trans hOle⟩
    have h4 := law_stop E hs' hVW
    have h5 := ae_exit_local hk hgr hpd hP hO
    rw [← h4.2] at h5
    have h6 := ae_spc_proper hk hP hW hOW hG hlg hpd hO
    rw [← maximal_snd E, ← hs'.2] at h6
    filter_upwards [ae_of_ae_map h4.1 h5, ae_of_ae_map hs'.1 (ae_of_ae_map measurable_snd.aemeasurable h6)] with x h7 h8
    rw [← hmv]
    exact h8.trans h7
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hfull := (entLaws_of (fun p hp => IGBlueprint.n21_2 p hp) (good hk)).full
    have h5 := ae_lg hk hgr hP
    have h6 := ae_spc_plane hk hP hW hOW hG hlg
    rw [← N24_5.Closed.map_snd_entrance (good hk)] at h6
    have h7 := ae_of_ae_map measurable_snd.aemeasurable h6
    rw [← he.2] at hfull h5 h7
    filter_upwards [hal, ae_of_ae_map he.1 hfull, ae_of_ae_map he.1 h5, ae_of_ae_map he.1 h7] with x ⟨j, _, hj⟩ a1 a2 a3
    have hc : IsCompact (closure (points V)) := hP.2.2.2.1.1
    have e1 : (reduceField (sd k).r (moveField ⊤ z (θ * (sd k).σ) (h x))).part O =
        reduceField (sd k).r (moveField O z (θ * (sd k).σ) (h x)) :=
      (part_nf hr z (θ * (sd k).σ) (h x) O).trans
        (congrArg _ (restrict_moveField (U := ⊤) (V := ⊤) le_top (maps_top z) (h x)))
    have h9 := stop_plane a1 j 0 hP.1 hc
    rw [addIndex_zero', add_zero] at h9
    have h10 : (Ray.stop (around (⊤ : Window) z) V (γ x)).exitPath V = (e x).exitPath V := by
      rw [hj, around_top rfl, h9]
      exact N26_3Fin.exitPath_sequence (a1.lv _ hP.1 hc) j
    rw [← e1]
    exact (a3.trans a2).trans h10.symm

/-- The windows of a small travel disc at the seed. -/
theorem travel_at {ρ : ℝ} (hρ : 0 < ρ) (h : insideCompactly (TravelDisk.outer ⟨z, ρ⟩) U) :
    let D : TravelDisk := ⟨z, ρ⟩
    Pr (around D.inside z) (around D.collar z) ∧ properData (around D.outer z) (fun _ => 0) ∧
      insideCompactly (around D.collar z) (around D.outer z) ∧ insideCompactly (around D.collar z) (around U z) := by
  have hz : z ∈ points (TravelDisk.inside ⟨z, ρ⟩) := by
    show z ∈ points (ballWin z ρ)
    rw [points_ball]; exact Metric.mem_ball_self hρ
  obtain ⟨h1, h2, h3⟩ := travel_windows (d := ⟨z, ρ⟩) hρ hz
  exact ⟨h1, h2, h3, h3.1, fun w hw => N25_1Fin.mem_around.2 (h.2 (subset_closure (N25_1Fin.mem_around.1 (h3.2 hw))))⟩

/-- **The first piece of one ordinary ray.** -/
theorem ae_first_piece {p : Seed} (hpk : p = sd k) (hk : flowing k) {b : Background} (hb : b.fits p) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b p P z θ h γ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ x ∂P,
      let D : TravelDisk := ⟨z, ρ⟩
      let g := moveField (around D.collar z) z (θ * p.σ) (h x)
      let c := D.graph k z (reduceField (sd k).r g)
      insideCompactly D.outer b.U →
      ∃ t, Ray.live (around b.U z) (γ x) t ∧ (∀ v ≤ t, Ray.atPoint b.U z (γ x) v ∈ points D.outer) ∧
        Ray.front b.U z (γ x) t = c.map (translate z) := by
  subst hpk
  by_cases hin : insideCompactly (TravelDisk.outer ⟨z, ρ⟩) b.U
  swap
  · exact ae_of_all _ fun _ h => absurd h hin
  obtain ⟨hP, hW, hOW, hOU⟩ := travel_at hρ hin
  have hgr : PlaneGraph (sd k) := (IGBlueprint.n28_3 k 0 0 hk (by linarith [chi_pos' hk])).2.2.1
  filter_upwards [ae_sample_read hk hb hs hP hW hOW (spc_graph hk hgr ⟨z, ρ⟩ hP hW hOW) hOU,
    N27_5FinHR.ae_rg1 (good hk) hb hs] with x h1 h2
  intro D g c _
  have hV : insideCompactly (around (TravelDisk.inside ⟨z, ρ⟩) z) (around b.U z) :=
    ⟨hP.2.2.2.1.1, hP.2.2.2.1.2.trans (subset_closure.trans hOU.2)⟩
  obtain ⟨t, h3, h4, h5⟩ := first_exit h2 hP.1 hV
  refine ⟨t, h3, fun v hv => ?_, ?_⟩
  · exact N25_1Fin.mem_around.1 (hOW.2 (subset_closure (hP.2.2.2.1.2 (h4 v hv))))
  · unfold Ray.front
    rw [h5, ← h1]

/-- **`InitialReads`.** -/
theorem initialReads {n : ℕ} (d : Survey n) : InitialReads d := by
  intro ho Ω _ P h γ hs
  obtain ⟨hp, hq, -, hf⟩ := hs
  have hk : flowing d.p.q := ⟨hp.1, hq⟩
  have h1 : ∀ᵐ x ∂P, ∀ (i : Fin n) (j : ℕ), _ := ae_all_iff.2 fun i => ae_all_iff.2 fun j : ℕ =>
    ae_first_piece ho hk hf.1 (hf.2.2.2.1 i) (ρ := (1/2 : ℝ)^j) (by positivity)
  filter_upwards [h1] with x hx i
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 d.b.U.isOpen _ (hf.2.2.2.1 i).1
  have hsmall : ∀ᶠ j : ℕ in atTop, 3 * (1/2 : ℝ)^j < ε := by
    have h1 : Tendsto (fun j : ℕ => 3 * (1/2 : ℝ)^j) atTop (𝓝 (3 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 3
    rw [mul_zero] at h1
    exact h1.eventually_lt_const hε
  filter_upwards [hsmall] with j hj
  have hin : insideCompactly (TravelDisk.outer ⟨d.z i, (1/2 : ℝ)^j⟩) d.b.U := by
    have h2 := inside_disc (q := d.z i) hj
    refine ⟨h2.1, h2.2.trans fun w hw => hball ?_⟩
    rwa [points_ball] at hw
  exact ⟨hin, hx i j hin⟩

end IGBlueprint.Lib.N30_4Fin
