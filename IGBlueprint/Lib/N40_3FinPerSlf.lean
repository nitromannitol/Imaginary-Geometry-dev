import IGBlueprint.Lib.N40_3FinPerCnt
import IGBlueprint.Lib.N40_3FinPerPla
import IGBlueprint.Lib.N40_3FinPerRet
import IGBlueprint.Lib.N40_3FinRecruit
import IGBlueprint.Lib.PlaneFieldChart

/-!
# Node 40.3: a run is read from the field after its returns

`ownP`: the passage of a run, with its own logarithm. `run_self`: almost surely every time after the last change has a
labelled disc on which the run is read from the field after its returns shortly before this time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC over_mono points_ball)
open IGBlueprint.Lib.N29_12Fin (Lab exists_lab)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N28_2P10 (Zero)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {K : ℝ} {e : PlaneRay}

/-- The passage of a ray with its own logarithm. -/
def ownP (e : PlaneRay) (c : ℝ) : Passage :=
  (⟨univ, e.tipLog, logSecants univ e.tipLog, c⟩ : Passage).project 0

theorem whole_ownP (hl : ProperLine e.tipLog) (he : ∀ t, Complex.exp (e.tipLog t) = e.η t) (c : ℝ) : Whole e (ownP e c) := by
  refine ⟨⟨ordConnected_univ, fun s hs => ?_⟩, rfl, funext fun t => ?_⟩
  · exact N28_2Fin.localArc_of_logArc (a := ⟨univ, e.tipLog, logSecants univ e.tipLog, c⟩)
      ⟨isOpen_univ, fun _ _ => subset_univ _, hl.cont.continuousOn, hl.inj.injOn, hl.lo⟩ rfl 0 hs
  · show Complex.exp (e.tipLog t) + 0 = _
    rw [add_zero, he]

theorem Whole.earlier {a : Passage} (ha : Whole e a) (h : GoodPlane e) (h0 : Tendsto e.η atBot (𝓝 0)) (t : ℝ) :
    a.earlier t = e.trace t := by
  refine Subset.antisymm (ha.earlier_sub h t) ?_
  unfold Passage.earlier
  rw [ha.all, ha.pos, univ_inter]
  rintro x (rfl | hx)
  · exact mem_closure_of_tendsto h0 ((eventually_le_atBot t).mono fun s hs => mem_image_of_mem _ hs)
  · exact subset_closure hx

theorem coord_shift {U V : Window} {χ : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ χ (points V))
    (hi : InjOn χ (points V)) (hm : MapsTo χ (points V) (points U)) (hα : ContinuousOn α (points V)) (σ : ℝ) (h : Fld U)
    (c : ℝ) : coordField V χ α σ (shift h c) = shift (coordField V χ α σ h) c := by
  unfold coordField
  rw [PlaneTurn.pullAdd_shift hd hi hm (g := fun z => -σ * α z) (continuousOn_const.mul hα) c 0 (fun z _ => (sub_zero _).symm) h, sub_zero]

/-- **A run is read from the field near every later time.** -/
theorem run_self (hp : p.sector K) (hk : flowing p.q) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) {𝒩 : Set Nest}
    (h𝒩 : 𝒩.Countable) (hN : ∀ N ∈ 𝒩, N.valid) :
    ∀ᵐ x ∂wpField p.r, (runF F u p x.rep).stages ≠ [] → ∀ s, (∀ i ∈ (runF F u p x.rep).stages, i.2 < s) →
      ∀ (z : ℂ), Complex.exp z = (runF F u p x.rep).e.η s → ∀ B ∈ 𝓝 ((runF F u p x.rep).e.η s), ∀ a : Passage, Whole (runF F u p x.rep).e a →
        ∃ L : Lab, L.ok ⊤ ∧ (runF F u p x.rep).e.η s ∈ points L.win ∧ L.sh.log ((runF F u p x.rep).e.η s) = z ∧
          points L.win ⊆ B ∧ SelfNear 𝒩 p.q (L.sh.field L.win p x.rep) a s := by
  let V : ℕ → Window := fun n => ballWin 0 (n + 1)
  have hV0 : ∀ n, (0 : ℂ) ∈ points (V n) := fun n => by
    show (0 : ℂ) ∈ points (ballWin 0 (n + 1 : ℝ)); rw [points_ball]; exact mem_ball_self (by positivity)
  have hVc : ∀ n, IsCompact (closure (points (V n))) := fun n => by
    show IsCompact (closure (points (ballWin 0 (n + 1 : ℝ)))); rw [points_ball]; exact isBounded_ball.isCompact_closure
  filter_upwards [run_lnr hp hk hF hu h𝒩 hN hV0 hVc, run_marks hp hF hu, ae_fl hp hF hu] with x a1 a2 a3
  intro hne s hs z hz B hB a ha
  set c := runF F u p x.rep with hc
  have hgp := goodPlane_of_nice a3.gen a3.ne a3.nice
  have hη := continuous_eta hgp
  obtain ⟨r, hr, Q, hQ, hsQ, hmk⟩ := a2 hne s hs
  -- the disc
  obtain ⟨L₀, hL₀, hx₀, hlog₀⟩ := lab_at z
  rw [hz] at hx₀ hlog₀
  obtain ⟨B', hB', hBo, hsB⟩ := _root_.mem_nhds_iff.1 hB
  let N₀ : Window := L₀.win ⊓ ⟨B' ∩ Qᶜ, hBo.inter hQ.isClosed.isOpen_compl⟩
  obtain ⟨L, hL, hxL, hEq⟩ := exists_lab (N := N₀) (l := L₀.sh) rfl (over_mono inf_le_left hL₀.over)
    (x := c.e.η s) ⟨hx₀, hsB, hsQ⟩ (hgp.ne s)
  have hLQ : ∀ w ∈ points L.win, w ∈ B' ∧ w ∉ Q := fun w hw => (hL.le hw).2
  have hLok : L.ok ⊤ := hL.mono le_top
  refine ⟨L, hLok, hxL, (hEq hxL).symm.trans hlog₀, fun w hw => hB' (hLQ w hw).1, ?_⟩
  obtain ⟨ℓ, hℓ, hℓs⟩ := exists_above c.stages hs hr
  refine ⟨s - ℓ, sub_pos.2 hℓ, fun τ hτ hR D hD hDb hDL N hNN i E χ α hla hα => ?_⟩
  rw [sub_sub_cancel] at hτ
  have hlast : ∀ i ∈ c.stages, i.2 < τ := fun i hi => (hℓs.2 i hi).trans_lt hτ.1
  rw [ha.earlier hgp a3.tendsto, ha.pos] at hla
  have hF1 : Fst c.e τ := by
    obtain ⟨-, q, hq, -, h1, h2⟩ := hR
    rw [ha.earlier hgp a3.tendsto, ha.pos] at h1
    rw [ha.pos] at h2
    simp only [ha.earlier hgp a3.tendsto] at h2
    exact ⟨q, hq, h1, h2⟩
  have hZ : Zero c.e τ := by
    obtain ⟨q, hq, h1, -⟩ := hF1
    exact collision_of_trace hgp hq h1
  obtain ⟨n, hn1, hn2⟩ := exists_exit a3 (s + 1) D hDb
  have hDsub := subset_closure.trans hDL
  obtain ⟨τ', hτ', h5⟩ := a1 hne τ hlast hF1 n (by have := hτ.2; show τ < c.e.exitTime (ballWin 0 (n + 1 : ℝ)); linarith) L hLok D hD
    (subset_closure.trans hn2) hDsub N hNN i
    (fun k hk' h6 => (hLQ _ (hDsub h6)).2 (hmk τ ⟨hℓs.1.trans_lt hτ.1, hτ.2⟩ hZ k hk')) E χ α hla hα
  have hNv := hN N hNN
  have hDo := N27_5Fin.regions_open hD
  have hmD : MapsTo χ H D := fun w hw => (connectedComponentIn_subset _ _ (hla.bij.mapsTo hw)).1
  have hwD : points (win D) = D := hDo.interior_eq
  have hsub : win D ≤ L.win := show points (win D) ⊆ points L.win by rw [hwD]; exact hDsub
  have hmid := N28_2P8a.middle_sub hNv
  refine ⟨τ', by rw [ha.all]; trivial, ?_⟩
  rw [ha.pos]
  refine N28_2P3.landRead_congr (c₀ := c.angle * p.σ) h5 ?_ fun _ _ => rfl
  rw [N29_12Fin.field_shift le_top, coord_shift (hla.holo.mono hmid) (hla.bij.injOn.mono hmid)
    (fun w hw => by rw [hwD]; exact hmD (hmid hw)) (hα.1.mono hmid)]
  congr 1
  rw [← N28_2P8a.chart_field hsub hNv hla.holo hla.bij.injOn (fun w hw => by rw [hwD]; exact hmD hw) hα]
  rw [N28_2Fin.restrict_field hsub le_top hLok.over]

end IGBlueprint.Lib.N40_3Fin
