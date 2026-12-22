import IGBlueprint.Lib.N27_4_CutLaunch
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N27_4_RealFuture
import IGBlueprint.Lib.N27_4_ArcRead
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N5_2P

/-!
# Node 27.4: the clock of a cap segment after a cut

The chart carries the visible segment after a cut into the chord that was cut. The time on the chord is
a continuous strictly increasing function of the time on the segment, up to the last point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)

theorem unzip_read {S : Stage} {s : ℝ≥0}
    (hg : S.generated) (hw : Continuous S.W) (h0 : S.W 0 = 0) (hl : S.life = ⊤)
    {B : Set ℂ} (hab : InteractingSLE.fillH (S.track s) ⊆ B)
    {f F : ℂ → ℂ} (hf : MapsTo f H (H \ B)) (he : EqOn F f H)
    {x : ℝ} {z : ℂ} (hz : z ∈ H) :
    S.unzip s (localCoord (postCutEmbed S s F x) z) = f (z + (x : ℂ)) := by
  let W : ℝ → ℝ := S.toDrive.realDriver
  have hWc : Continuous W := hw.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by
    change S.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, h0]
  have hhull : QuantumZipper.fwdHull W (s : ℝ) = InteractingSLE.fillH (S.track s) :=
    Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 (alive_of_life_top hl s)
  have hHP : InteractingSLE.IsHPHull (InteractingSLE.fillH (S.track s)) := by
    rw [← hhull]
    exact isHPHull_fwdHull hWc s.coe_nonneg
  have hmo := isMapOut_fwdMap hWc hW0 s.coe_nonneg
  rw [hhull] at hmo
  have hp : f (z + (x : ℂ)) ∈ QuantumZipper.H \ InteractingSLE.fillH (S.track s) := by
    have h1 := hf (add_real_mem_H (x := x) hz)
    exact ⟨h1.1, fun h => h1.2 (hab h)⟩
  have h1 := localCoord_postCutEmbed_eq (x₀ := x) hab hf he hz
  have h2 : ConformalImage.mapOut (InteractingSLE.fillH (S.track s)) (f (z + (x : ℂ))) =
      QuantumZipper.fwdMap W s (f (z + (x : ℂ))) + (W s : ℂ) :=
    IsMapOut.eqOn hHP (ConformalImage.isMapOut_mapOut hHP) hmo hp
  have h3 : W s = S.W s := by
    change S.W (s : ℝ).toNNReal = S.W s
    rw [Real.toNNReal_coe]
  rw [h1, h2, h3, add_sub_cancel_right]
  exact QuantumZipper.RS.fwdMapInv_fwdMap hWc hW0 s.coe_nonneg (by rw [hhull]; exact hp)

/-- The points of the visible segment after a cut, the last one included, are carried by the chart to
later points of the chord. -/
theorem post_points {S : Stage} {s : ℝ≥0} {x : ℝ} {B : Set ℂ}
    {f F : ℂ → ℂ} {a : ℂ → ℝ} {w : Word} {N : Nest} {c : Curve}
    (hS : S.generated ∧ Continuous S.W ∧ S.W 0 = 0 ∧ S.life = ⊤ ∧
      S.path.Simple ∧ halfChord S.path ∧ MapsTo S.path.run (Ioo 0 1) half)
    (hs : 0 < s)
    (hab : InteractingSLE.fillH (S.track s) ⊆ B)
    (hf : MapsTo f H (H \ B)) (he : EqOn F f H)
    (hn : N.valid) (hv : (postCutLaunch w S s f F a x).valid N)
    (hr : c = ((postCutLaunch w S s f F a x).segment N (S.liftedFuture s)).map (translate x)) :
    c.Simple ∧ c.start = realPt x ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, ∃ ζ ∈ H, c.run u = pt ζ ∧ ∃ t > s, F ζ = S.η t := by
  obtain ⟨hl0, hlt, hls, hlp⟩ := stage_liftedFuture_points hS hs
  obtain ⟨hg, hW, h00, hlf, -, -, -⟩ := id hS
  have hhalf : ∀ p ∈ (S.liftedFuture s).trace, p ≠ pt 0 → p ≠ pole → p ∈ half := fun p hp h0 h1 => by
    obtain ⟨z, hz, hze, -⟩ := hlp p hp h0 h1
    exact ⟨z, hz, hze⟩
  obtain ⟨hd0, hds, hdr⟩ := arc_read hn hv hl0 hlt hls hhalf
  let d : Curve := (postCutLaunch w S s f F a x).segment N (S.liftedFuture s)
  have hd0' : d.start = pt 0 := hd0
  have htc : ContinuousOn (translate (x : ℂ)) univ := (N5_2.continuous_translate (x : ℂ)).continuousOn
  have hti : InjOn (translate (x : ℂ)) univ := (N5_2L.translate_injective (x : ℂ)).injOn
  obtain ⟨hcs, hct⟩ := map_simple_trace isCompact_univ (subset_univ d.trace) htc hti hds
  have ht0 : translate (x : ℂ) (pt 0) = realPt x := by
    show pt (0 + (x : ℂ)) = pt (x : ℂ)
    rw [zero_add]
  have hc0 : (d.map (translate (x : ℂ))).start = realPt x := by
    rw [start_map_eq isCompact_univ (subset_univ d.trace) htc, hd0', ht0]
  have hr' : c = d.map (translate (x : ℂ)) := hr
  rw [← hr'] at hcs hct hc0
  refine ⟨hcs, hc0, fun u hu => ?_⟩
  have hu01 : u ∈ unitInterval := ⟨hu.1.le, hu.2⟩
  have hm : c.run u ∈ translate (x : ℂ) '' d.trace := by
    rw [← hct]
    exact ⟨u, hu01, rfl⟩
  obtain ⟨_, ⟨v, hv01, rfl⟩, hve⟩ := hm
  have hv0 : 0 < v := by
    refine lt_of_le_of_ne hv01.1 fun h => ?_
    have h1 : d.run v = pt 0 := by
      rw [← h]
      exact hd0'
    have h2 : c.run u = c.run 0 := by
      rw [← hve, h1, ht0]
      exact hc0.symm
    exact hu.1.ne' (hcs hu01 ⟨le_rfl, zero_le_one⟩ h2)
  obtain ⟨z, hz, hzr, hzt, hz0, hzp⟩ := hdr v ⟨hv0, hv01.2⟩
  obtain ⟨z', hz', hze, t, ht, hun⟩ := hlp _ hzt hz0 hzp
  have hzH : z ∈ H := N4_1.inside_le_hWin hn.2.2.1 hz
  have hloc : localCoord (postCutEmbed S s F x) z = z' := (congrArg value hze).symm
  have hf1 := unzip_read (x := x) hg hW h00 hlf hab hf he hzH
  rw [hloc, hun] at hf1
  have hzx : z + (x : ℂ) ∈ H := add_real_mem_H hzH
  refine ⟨z + (x : ℂ), hzx, ?_, t, ht, (he hzx).trans hf1.symm⟩
  have h3 : d.run v = pt z := hzr
  rw [← hve, h3]
  rfl

theorem post_read {S : Stage} {s : ℝ≥0} {x : ℝ} {B : Set ℂ}
    {f F : ℂ → ℂ} {a : ℂ → ℝ} {w : Word} {N : Nest} {c : Curve}
    (hS : S.generated ∧ Continuous S.W ∧ S.W 0 = 0 ∧ S.life = ⊤ ∧
      S.path.Simple ∧ halfChord S.path ∧ MapsTo S.path.run (Ioo 0 1) half)
    (hs : 0 < s)
    (hab : InteractingSLE.fillH (S.track s) ⊆ B)
    (hf : MapsTo f H (H \ B)) (hi : InjOn f H)
    (he : EqOn F f H) (hc : ContinuousOn F Hbar) (hx : F x = S.η s)
    (hn : N.valid) (hv : (postCutLaunch w S s f F a x).valid N)
    (hr : c = ((postCutLaunch w S s f F a x).segment N (S.liftedFuture s)).map (translate x)) :
    c.Simple ∧ c.start = realPt x ∧ MapsTo c.run (Ioc 0 1) half ∧
      ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 1) ∧ StrictMonoOn τ (Icc 0 1) ∧
        MapsTo τ (Icc 0 1) (Ioo 0 1) ∧ τ 0 = StrongMarkov.cl S s ∧
        ∀ u ∈ Icc (0 : ℝ) 1, pt (F (value (c.run u))) = S.path.run (τ u) := by
  obtain ⟨hcs, hc0, hkey⟩ := post_points hS hs hab hf he hn hv hr
  obtain ⟨hg, hW, h00, hlf, hsi, hch, -⟩ := hS
  have hz0 : c.run 0 = pt (x : ℂ) := hc0
  have hall : ∀ u : ℝ, ∃ t : ℝ≥0, u ∈ Icc (0 : ℝ) 1 →
      (value (c.run u) ∈ Hbar ∧ c.run u = pt (value (c.run u)) ∧ F (value (c.run u)) = S.η t ∧
        (0 < u → value (c.run u) ∈ H ∧ s < t) ∧ (u = 0 → t = s)) := by
    intro u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · rcases hu.1.eq_or_lt with h | h
      · refine ⟨s, fun _ => ?_⟩
        rw [← h, hz0]
        exact ⟨show (0 : ℝ) ≤ ((x : ℂ)).im from (Complex.ofReal_im x).ge, rfl, hx,
          fun h' => absurd h' (lt_irrefl 0), fun _ => rfl⟩
      · obtain ⟨ζ, hζ, hrun, t, ht, hF⟩ := hkey u ⟨h, hu.2⟩
        refine ⟨t, fun _ => ?_⟩
        rw [hrun]
        exact ⟨QuantumZipper.H_subset_Hbar hζ, rfl, hF, fun _ => ⟨hζ, ht⟩, fun h' => absurd h' h.ne'⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose T hT using hall
  have hcm := cl_strictMono_of_eta_inj hg hW h00 hlf
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hT0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 = u → T u = s := fun u hu h => (hT u hu).2.2.2.2 h.symm
  have hTs : ∀ u ∈ Icc (0 : ℝ) 1, 0 < u → s < T u := fun u hu h => ((hT u hu).2.2.2.1 h).2
  have hsT : ∀ u ∈ Icc (0 : ℝ) 1, s ≤ T u := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · exact (hT0 u hu h).ge
    · exact (hTs u hu h).le
  have hread : ∀ u ∈ Icc (0 : ℝ) 1,
      pt (F (value (c.run u))) = S.path.run (StrongMarkov.cl S (T u)) := fun u hu => by
    rw [(hT u hu).2.2.1]
    exact (run_cl_eq_pt_eta hg hlf (T u)).symm
  have hτm : MapsTo (fun u => StrongMarkov.cl S (T u)) (Icc 0 1) (Ioo 0 1) := fun u hu => by
    refine ⟨(StrongMarkov.cl_mem S 0).1.trans_lt (hcm (hs.trans_le (hsT u hu))),
      lt_of_le_of_ne (StrongMarkov.cl_mem S (T u)).2 fun h => ?_⟩
    have h2 := run_cl_eq_pt_eta hg hlf (T u)
    rw [show StrongMarkov.cl S (T u) = 1 from h, show S.path.run 1 = S.path.finish from rfl,
      hch.2.1] at h2
    exact OnePoint.coe_ne_infty _ h2.symm
  have hvc : ContinuousOn (fun u => value (c.run u)) (Icc 0 1) := fun u hu => by
    have h1 := N1_1.continuousAt_value (value (c.run u))
    rw [← (hT u hu).2.1] at h1
    exact ContinuousAt.comp_continuousWithinAt (f := c.run) (g := value) h1
      (N17_2Window.continuous_run c).continuousWithinAt
  have hYc : ContinuousOn (fun u => pt (F (value (c.run u)))) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (hc.comp hvc fun u hu => (hT u hu).1)
  have hτc : ContinuousOn (fun u => StrongMarkov.cl S (T u)) (Icc 0 1) :=
    continuousOn_clock hsi (fun u hu => ⟨(hτm hu).1.le, (hτm hu).2.le⟩) hYc hread
  have hτi : InjOn (fun u => StrongMarkov.cl S (T u)) (Icc 0 1) := by
    intro u hu v hv' huv
    have hTT : T u = T v := hcm.injective huv
    rcases hu.1.eq_or_lt with h0u | h0u <;> rcases hv'.1.eq_or_lt with h0v | h0v
    · exact h0u.symm.trans h0v
    · exact absurd ((hT0 u hu h0u).symm.trans hTT) (hTs v hv' h0v).ne
    · exact absurd ((hT0 v hv' h0v).symm.trans hTT.symm) (hTs u hu h0u).ne
    · have hu' := ((hT u hu).2.2.2.1 h0u).1
      have hv'' := ((hT v hv').2.2.2.1 h0v).1
      have e : f (value (c.run u)) = f (value (c.run v)) := by
        rw [← he hu', ← he hv'', (hT u hu).2.2.1, (hT v hv').2.2.1, hTT]
      have e2 := hi hu' hv'' e
      exact hcs hu hv' ((hT u hu).2.1.trans ((congrArg pt e2).trans (hT v hv').2.1.symm))
  have h01 : StrongMarkov.cl S (T 0) ≤ StrongMarkov.cl S (T 1) := by
    refine hcm.monotone ?_
    rw [hT0 0 h0m rfl]
    exact (hTs 1 h1m zero_lt_one).le
  refine ⟨hcs, hc0, fun u hu => ?_, fun u => StrongMarkov.cl S (T u), hτc,
    hτc.strictMonoOn_of_injOn_Icc zero_le_one h01 hτi, hτm, ?_, hread⟩
  · obtain ⟨ζ, hζ, hrun, -⟩ := hkey u hu
    rw [hrun]
    exact ⟨ζ, hζ, rfl⟩
  · exact congrArg (StrongMarkov.cl S) (hT0 0 h0m rfl)

/-- The initial value of a segment that starts at a real point is real. Its start is the second clause of
`post_read`. -/
theorem im_run_zero_of_start {c : Curve} {x : ℝ} (h : c.start = realPt x) :
    (value (c.run 0)).im = 0 := by
  rw [show c.run 0 = realPt x from h]
  exact Complex.ofReal_im x

end IGBlueprint.Lib.N27_4
