import IGBlueprint.Lib.N64_3FinLcs
import IGBlueprint.Lib.N64_3FinMea
import IGBlueprint.Lib.N56_9FinStem
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 57.2, `RayStep`: a ray in a chart is a start of the ray

`loc_ray`: the image of a ray under a chart is an initial part of the ray of the larger domain. No case is excluded: the image can end in the
half-plane, or be the whole ray. The first part of the proof is the one of `N64_3Fin.localStep` (node 64.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_4Fin (Phys trk_live trk_compact ae_reads ae_phys)
open IGBlueprint.Lib.N25_6Fin (Alive tendsto_of_lands)
open IGBlueprint.Lib.N64_3Fin (Good ae_good stem_closed crv_limit late_code strict_stage part_time Good.tr)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- **The starts of a curve are a closed set.** -/
theorem prefix_closed (R : Curve) : IsClosed {c : Curve | c.Prefix R} := by
  have e : {c : Curve | c.Prefix R} = range fun s : unitInterval => Curve.ofRaw (CurveMeas.partOf R.rep 0 s) := by
    ext c
    constructor
    · rintro ⟨t, ht, h⟩; exact ⟨⟨t, ht⟩, (CurveMeas.part_eq_partOf R 0 t).symm.trans h⟩
    · rintro ⟨t, h⟩; exact ⟨t, t.2, (CurveMeas.part_eq_partOf R 0 t).trans h⟩
  rw [e]; exact (isCompact_range (part_time R)).isClosed

/-- A stopped ray is a start of the closed ray. -/
theorem crv_prefix {k θ : ℝ} {b : Steps} {v : ℂ} {h : HField} (hk : flowing k) (hb : b.valid) (hv : v ∈ H) (hG : Good k θ b v h) {S : ℝ}
    (hS : S ∈ Lv k θ b v h) (y : Trk (Xr k θ b v h) v S) : y.crv.Prefix (halfPath k θ b v h) := by
  obtain ⟨i, h1, -⟩ := strict_stage hv hG hS y
  obtain ⟨⟨hf, -⟩, q, hq, hl⟩ := hG
  rw [N56_9Fin.geometry_through hf hl (N56_9Fin.exhausts_half hk hb hv) i] at h1
  exact StrongMarkov.prefix_trans h1 ⟨_, N4_1.firstTime_mem _ _, rfl⟩

/-- **A ray in a chart is a start of the ray.** -/
theorem loc_ray {k θ : ℝ} {b b₀ : Steps} {u v : ℂ} {f : SphereMap} {α : ℂ → ℝ} (hk : flowing k) (hb : b.valid) (hb₀ : b₀.valid) (hu : u ∈ H) (hv : v ∈ H)
    (hc : ContinuousOn f (closure half)) (hU : IsUniformization f half (f '' half)) (hV : f '' half ⊆ half) (hL : Lift H (localCoord f) α)
    (huv : f (pt u) = pt v) : ∀ᵐ g ∂b.law, ∀ h, g = coordField hWin (localCoord f) α (chi k) h → Good k θ b₀ v h →
      ((halfPath k θ b u g).map f).Prefix (halfPath k θ b₀ v h) := by
  obtain ⟨hf, V, hVU, C⟩ := cell_chart (U := hWin) hU hV hL
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hw := ratW_basis (points hWin)
  set F := localCoord f
  set G := Function.invFunOn F (points hWin)
  have hFu : F u = v := OnePoint.coe_injective ((hf u hu).symm.trans huv)
  have hvV : v ∈ points V := hFu ▸ C.bij.mapsTo hu
  have hGv : G v = u := by rw [← hFu]; exact C.inv.1 hu
  have hHm : Harmonic (points hWin) b.mean := (N25_6Fin.mean_spec hb).1
  have f1 := ae_chart hk (version_of frozen28_3 hk) C hHG hHt hHc le_rfl hHm θ hw hVU (q := fun _ => v) (e := fun _ => 0)
  have f2 := ae_reads (θ := θ) (v := G v) hk hb (hGv.symm ▸ hu) (C.pull_basis hw hVU).pair
  have f1' : ∀ᵐ g ∂b.law, _ := f1
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (V.isOpen.mem_nhds hvV)
  filter_upwards [f1', f2, ae_good (θ := θ) hk hb hu] with g g1 g2 g3 h hx hGh
  rw [hGv] at g2
  have hch : ChartOk k (θ * (Seed.flow k 0 0).σ) hWin V F G (fun _ => v) (fun _ => 0) (ratW (points hWin)) g h :=
    g1 hWin h hVU fun O' _ hO' => by
      have hO'' : O' ≤ hWin := subset_closure.trans hO'
      rw [hx, ← N27_3Fin.pullAdd_self hO'']
      have q4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := O') (f := F)
        (g := fun v => v) (a := fun v => -chi k * α v) (b := fun _ => 0) C.fd C.bij.injOn
        (fun v hv => hVU (C.bij.mapsTo hv)) (continuousOn_const.mul C.acont) differentiableOn_id (injOn_id _)
        (fun v hv => hO'' hv) continuousOn_const h
      exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) h)
  obtain ⟨q₀, t₀⟩ := g3.tr hu
  obtain ⟨q, t⟩ := hGh.tr hv
  -- the two rays at the exits from a growing list of windows
  have key : ∀ n : ℕ, ∃ T ∈ Lv k θ b₀ v h, Xr k θ b₀ v h T ∉ Metric.closedBall v r₀ ∧ ∃ x : Trk (Xr k θ b₀ v h) v T,
      ∃ c : Curve, c.trace ⊆ closure half ∧ dist c (halfPath k θ b u g) < 1 / ((n : ℝ) + 1) ∧ x.crv = c.map f := by
    intro n
    obtain ⟨a, ha, h1⟩ := crv_limit hu g3 (show (0:ℝ) < 1 / ((n:ℝ) + 1) by positivity)
    obtain ⟨c1, c2, c3⟩ := t₀.run ha
    have hFc : ContinuousOn F (insert u (Xr k θ b u g '' Iic a)) := C.fd.continuousOn.mono c3
    have hvm : v ∈ F '' insert u (Xr k θ b u g '' Iic a) := ⟨u, mem_insert _ _, hFu⟩
    obtain ⟨l, l1, l2⟩ := hw.ex (F '' insert u (Xr k θ b u g '' Iic a) ∪ Metric.closedBall v r₀) (points V)
      ((c1.image_of_continuousOn hFc).union (isCompact_closedBall _ _))
      ⟨⟨v, Or.inl hvm⟩, (c2.2.image F hFc).union v hvm (Metric.mem_closedBall_self hr₀.le) (convex_closedBall _ _).isPreconnected⟩ V.isOpen
      (union_subset (by rintro _ ⟨y, hy, rfl⟩; exact C.bij.mapsTo (c3 hy)) hball) hVU
    have hvl : v ∈ points (ratW (points hWin) l).1 := l1 (Or.inl hvm)
    obtain ⟨T, hT, -, hT3, x, e1⟩ := hGh.1.2 l hvl
    have hP := (C.pull_basis hw hVU).pair ⟨l, l2⟩
    have e2 := hch.eq 0 ⟨l, l2⟩ hvl
    have s1 : points (ratW (points hWin) l).1 ⊆ points V :=
      (subset_closure.trans (hw.pair l).ins.2).trans (subset_closure.trans l2)
    have hpt : points (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).1 = G '' points (ratW (points hWin) l).1 := by
      show points (imW G _) = _
      exact C.homeo.symm.points_imW s1
    have hul : u ∈ points (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).1 := by rw [hpt]; exact ⟨v, hvl, hGv⟩
    obtain ⟨S, hS, -, hS3, y, e3⟩ := g2 ⟨l, l2⟩ hul
    have haS : a < S := late_code (X := Xr k θ b u g) (v := u) (W := (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).1)
      (by rw [hpt]; exact fun p hp => ⟨F p, l1 (Or.inl ⟨p, hp, rfl⟩), C.inv.1 (c3 hp)⟩) hS3
    obtain ⟨-, -, d3⟩ := t₀.run hS
    have hy : y.crv.trace ⊆ pt '' H := by rw [Trk.trace_crv]; exact image_mono d3
    refine ⟨T, hT, fun hh => hT3 (l1 (Or.inr hh)), x, y.crv, hy.trans subset_closure, h1 S hS haS.le y, ?_⟩
    rw [hGv] at e2
    refine (e1.symm.trans (e2.symm.trans (congrArg (fun c : Curve => c.map (atInfinity F)) e3))).trans ?_
    refine N17_2Chart.map_congr hy ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hf p hp).symm
  choose T hT hTb x c hc1 hc2 hc3 using key
  have hstem := stem_closed hu g3
  have hlim : Tendsto c atTop (𝓝[{c : Curve | c.trace ⊆ closure half}] halfPath k θ b u g) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hc2 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat), Eventually.of_forall hc1⟩
  have hQ : Tendsto (fun n => (x n).crv) atTop (𝓝 ((halfPath k θ b u g).map f)) := by
    have := (N17_2Chart.continuousOn_map isClosed_closure.isCompact hc _ hstem).tendsto.comp hlim
    exact this.congr fun n => (hc3 n).symm
  exact (prefix_closed _).mem_of_tendsto hQ (Eventually.of_forall fun n => crv_prefix hk hb₀ hv hGh (hT n) (x n))

end IGBlueprint.Lib.N57_2Fin
