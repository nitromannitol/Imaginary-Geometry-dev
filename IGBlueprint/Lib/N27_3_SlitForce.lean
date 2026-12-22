import IGBlueprint.Lib.N27_3ArmRays
import IGBlueprint.Lib.N27_3ArmOwn
import IGBlueprint.Lib.N27_3ForceInterior
import IGBlueprint.Lib.N27_3SlitChartDefs
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.RadSewC
import IGBlueprint.Lib.N27_3ReportActual

/-!
# The force point at the tip of a cut slit (node 27.3, slit transition)

Every stored stage of an ordinary ray is admissible up to its exit.  Along a cut whose first
contact with the slit disk is behind it, the trace after a rational time runs in the exterior of
the past, so the force point stays off the driver up to the tip.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
  IGBlueprint.Lib.N27_1.Q025.Items.Versions
open IGBlueprint.Lib.N27_5 (GoodRay ae_rayGood maximal_good_sources)

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

theorem slit_admissible_of_source {e : PlaneRay} (h : GoodRay e) (j : ℤ) (W : Window) :
    ((e.addIndex j).exitRay W).admissibleTo (((e.addIndex j).exitRay W).exitTime W) := by
  have hη : Continuous (e.addIndex j).η := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (h.generated (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))
  have hT : ((e.addIndex j).exitRay W).exitTime W = (e.addIndex j).exitTime W :=
    N30_2Cpl.exitTime_absolute_self hη _
  rw [hT]
  exact N22_1.admissibleTo_absolute
    (N26_1.addIndex_admissibleTo (h.adm.2 ((e.addIndex j).exitTime W)) j) le_rfl

/-- Every stored stage is admissible up to its exit. -/
theorem slit_admissible (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ i m,
      (γ x i m).admissibleTo (Ray.endTime (around d.U (z i)) (γ x i) m) := by
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨hk, hfits, _, _, hSam, _⟩ := hF
  set p : Seed := .flow k 0 0 with hpd
  have hp : p.good := ⟨hk.1, by
    simp [p, Seed.flow]
    linarith [hk.2]⟩
  have hq4 : p.q < 4 := hk.2
  by_cases htop : d.U = ⊤
  · have hS := hSam i
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨_, _, e, heLaw, hseq⟩ := hS
    have hfst : HasLawOn P e p.rayLaw := by
      refine ⟨heLaw.1.fst, ?_⟩
      have h := congrArg (fun m => m.map Prod.fst) heLaw.2
      rw [N24_5.map_fst_entrance hp,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable heLaw.1] at h
      exact h
    have har : around d.U (z i) = ⊤ := by simp [around, htop]
    rw [har]
    have h3 : ∀ᵐ x ∂P, (e x).generated ∧ e x ∈ N20_0.planeCont :=
      ae_of_ae_map (p := fun a : PlaneRay => a.generated ∧ a ∈ N20_0.planeCont) hfst.1
        (hfst.2.symm ▸ (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => by
          have hl : Continuous a.U := by
            refine continuous_iff_continuousAt.2 fun t => ?_
            exact (ha.1 (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
          exact ⟨ha.1, ⟨hl, by
            exact continuous_iff_continuousAt.2 fun t =>
              (ha.1 (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))⟩, ha.2.1⟩)
    have h4 : ∀ᵐ x ∂P, GoodRay (e x) :=
      ae_of_ae_map hfst.1 (hfst.2.symm ▸ ae_rayGood hp hq4)
    filter_upwards [h3, h4, hseq] with x hx hg hs m
    obtain ⟨j, _, hγx⟩ := hs
    change γ x i = _ at hγx
    have hc := hx.2
    have he : γ x i = turnedRay j (e x) := by
      rw [hγx]
      funext m
      show ((e x).addIndex j).exitRay (exhauster ⊤ m)
        = (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ m)
      rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
    have hb : turnedRay j (e x) m = ((e x).addIndex j).exitRay (exhauster ⊤ m) := by
      show (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ m) = _
      rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
    show (γ x i m).admissibleTo ((γ x i m).exitTime (exhauster ⊤ m))
    rw [he, hb]
    exact slit_admissible_of_source hg j _
  · have hsample := hSam i
    obtain ⟨hzU, -, hs⟩ := hsample
    dsimp only at hs
    rw [if_neg htop] at hs
    set V := around d.U (z i) with hVdef
    set mV : ℂ → ℝ := fun w => d.m (w + z i) + θ i * p.σ with hmV
    have hlaw : HasLawOn P (fun x => (γ x i, moveField V (z i) (θ i * p.σ) (h x)))
        (maximal p V mV) := hs
    obtain ⟨hprop, hEx, hMax, -⟩ := N26_3.proper_sample hk hfits htop (hSam i)
    have hsrc := maximal_good_sources hp hq4 hprop hEx hMax
    rw [← hlaw.2] at hsrc
    filter_upwards [ae_of_ae_map hlaw.1 hsrc] with x hx m
    obtain ⟨e, hg, j, he⟩ := hx m
    change γ x i m = _ at he
    show (γ x i m).admissibleTo ((γ x i m).exitTime (exhauster V m))
    rw [he]
    exact slit_admissible_of_source hg j _

theorem slit_mem_exterior {a : PlaneRay} {s t : ℝ} (hst : s ≤ t) {T : ℝ} (hg : a.geometricTo T) (hU : Continuous a.U)
    (htT : t ≤ T) (h0 : a.η t ≠ 0) (hne : ∀ s' ≤ s, a.η s' ≠ a.η t) :
    a.η t ∈ a.exterior s := by
  have hsT : s ≤ T := hst.trans htT
  obtain ⟨-, htip, -, hstep⟩ := hg.2.2.2 s hsT
  have htime : s + ((t - s).toNNReal : ℝ) = t := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]
    ring
  obtain ⟨hgen, heq, -⟩ := hstep (t - s).toNNReal (htime.le.trans htT)
  rw [htime] at heq
  obtain ⟨hext, -, -⟩ := htip.1
  have hW : Continuous (a.inward s).W :=
    continuous_const.sub
      ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hw := IGBlueprint.Lib.RadSew.tip_mem_closure hW hgen
  have hpw : pt ((a.inward s).tip (t - s).toNNReal) ∈ closure disc :=
    image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hw)
  have hcl : pt (a.η t) ∈ closure (a.domain s) := by
    rw [← heq]
    exact closure_mono hext.1.2.2.1.image_eq.le
      (hext.2.image_closure (mem_image_of_mem _ hpw))
  have hnot : pt (a.η t) ∉ pt '' a.trace s := by
    rintro ⟨w, hw, hwe⟩
    have hwη : w = a.η t := OnePoint.coe_injective hwe
    rcases hw with hw | ⟨s', hs', hw⟩
    · exact h0 (hwη ▸ hw)
    · exact hne s' hs' (hw.trans hwη)
  have hpole : (pole : Sph) ∈ (pt '' a.trace s)ᶜ := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hconn : IsPreconnected (insert (pt (a.η t)) (a.domain s)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hcl subset_closure)
  exact hconn.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hpole))
    (insert_subset hnot (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-- Up to the tip of a cut the trace after a time behind the slit disk stays in the exterior of
the past, so the force point is still off the driver at the tip. -/
theorem slit_gap {z : ℂ} {γ : Ray} {k θ : ℝ} {c : SlitCode} {r : ℚ} {u τ σ : ℝ}
    {m : ℕ} {U : Window} (hreg : Transfer.regular U z γ)
    (hcut : Cut (Passage.ray U z γ k θ) c r u τ σ) (hz : z ∉ closure c.out.disk)
    (hτ : τ ≤ Ray.endTime (around U z) γ m)
    (hadm : (γ m).admissibleTo (Ray.endTime (around U z) γ m))
    (hX : ∀ s : ℚ, (s : ℝ) ≤ Ray.endTime (around U z) γ m → (γ m).X s ∈ Ioo 0 (2 * π)) :
    (γ m).X τ ∈ Ioo 0 fullTurn := by
  have hpos : ∀ t ≤ Ray.endTime (around U z) γ m,
      (Passage.ray U z γ k θ).pos t = (γ m).η t + z := by
    intro t ht
    rw [Transfer.passage_pos hreg ⟨m, ht⟩]
    exact Transfer.atPoint_stage hreg ht
  obtain ⟨d, hrd, hdτ⟩ := exists_rat_btwn hcut.rτ
  have hud : u < (d : ℝ) := hcut.ur.trans hrd
  have hdT : (d : ℝ) ≤ Ray.endTime (around U z) γ m := hdτ.le.trans hτ
  have hout : ∀ t ∈ Ioc (d : ℝ) τ, (Passage.ray U z γ k θ).pos t ∈ c.out.disk := by
    intro t ht
    rcases ht.2.lt_or_eq with h | rfl
    · exact hcut.sub (subset_closure (hcut.inner t ⟨(hrd.trans ht.1).le, h⟩))
    · exact hcut.outer t ⟨le_rfl, hcut.τσ⟩
  have hsub : Icc (d : ℝ) τ ⊆ Icc u σ := fun t ht => ⟨hud.le.trans ht.1, ht.2.trans hcut.τσ.le⟩
  have hinj : InjOn (γ m).η (Icc (d : ℝ) τ) := by
    intro s hs s' hs' h
    refine hcut.simple (hsub hs) (hsub hs') ?_
    rw [hpos s (hs.2.trans hτ), hpos s' (hs'.2.trans hτ), h]
  refine force_interior hadm hdτ hτ hinj (fun t ht => ?_) (hX d hdT)
  have htT : t ≤ Ray.endTime (around U z) γ m := ht.2.trans hτ
  have htot := hout t ht
  refine slit_mem_exterior ht.1.le hadm.1 (hreg.2.2.1 m).1.1.1 htT ?_ ?_
  · intro h
    rw [hpos t htT, h, zero_add] at htot
    exact hz (subset_closure htot)
  · intro s' hs' h
    have hsT : s' ≤ Ray.endTime (around U z) γ m := hs'.trans hdT
    have he : (Passage.ray U z γ k θ).pos s' = (Passage.ray U z γ k θ).pos t := by
      rw [hpos s' hsT, hpos t htT, h]
    rcases lt_or_ge s' u with hu | hu
    · exact hcut.before s' ⟨m, hsT⟩ hu (he ▸ subset_closure htot)
    · have htI : t ∈ Icc u σ := hsub ⟨ht.1.le, ht.2⟩
      have hsI : s' ∈ Icc u σ := ⟨hu, by linarith [hs', hdτ, hcut.τσ]⟩
      linarith [hcut.simple hsI htI he, ht.1]

end IGBlueprint.Lib.N27_3
