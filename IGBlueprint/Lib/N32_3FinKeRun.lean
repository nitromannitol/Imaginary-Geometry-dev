import IGBlueprint.Lib.N32_3FinDefs
import IGBlueprint.Lib.N30_5FinMk
import IGBlueprint.Lib.N30_5FinFamRun
import IGBlueprint.Lib.N29_7FinKer
import IGBlueprint.Lib.N29_9FinCore
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N28_4FinHist

/-!
# Node 32.3, step `KernelStep`: the run of finitely many complete rays

The sample space is the space of fields with the law `plaw`. `Fam`: measurable samples `S i` of the rays of the angles `θ i`
from the points `u i`. `srv`, `run`: the survey and its run which completes every ray. `Fam.samples`, `Fam.adapted`: the run
satisfies the hypotheses of `N30_5Fin.markedOn`. `Fam.outside`: the open set of the run.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N30_5Fin (famRun)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {N : ℕ}

/-- Measurable samples of finitely many rays. -/
structure Fam (k : ℝ) (F : WPField (sd k).r → PlaneRay) (u : Fin N → ℂ) (θ : Fin N → ℝ) (S : Fin N → PlaneField → Ray) :
    Prop where
  flow : flowing k
  ver : PlaneVersion (sd k) F
  meas : ∀ i, Measurable (S i)
  smp : ∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (u i) (θ i) id (S i)

/-- The survey of the rays. -/
def srv (k : ℝ) (u : Fin N → ℂ) (θ : Fin N → ℝ) : Survey N := ⟨.plane (sd k).r, sd k, u, θ⟩

/-- The run which completes every ray. -/
def run (k : ℝ) (u : Fin N → ℂ) (θ : Fin N → ℝ) (S : Fin N → PlaneField → Ray) : SurveyRun (srv k u θ) N PlaneField :=
  famRun (srv k u θ) id fun h i => S i h

/-- **The complete range of a ray from any point.** -/
theorem range_ray {e : PlaneRay} (he : Nice e) (j : ℤ) (z : ℂ) :
    Ray.rangeAt ⊤ z (e.addIndex j).sequence = tr (pos e z) z := by
  have hA : around ⊤ z = ⊤ := N25_1Fin.around_top rfl z
  have hr := N25_1Fin.rg_plane (p := default) he.full j
  have hT : ∀ n, (Ray.geometry ⊤ z (e.addIndex j).sequence n).finiteTrace =
      insert z (pos e z '' Iic (e.exitTime (exhauster ⊤ n))) := fun n => by
    have h1 := N25_1Fin.Rg.geometry_trace (U := ⊤) (z := z) (p := default) (by rw [hA]; exact hr) n
    rw [h1, hA, he.endTime]
    have h2 : ((e.addIndex j).sequence n).η '' Iic (e.exitTime (exhauster ⊤ n)) =
        e.η '' Iic (e.exitTime (exhauster ⊤ n)) := image_congr fun s hs => congrArg e.η (min_eq_right hs)
    show (fun w : ℂ => w + z) '' insert 0 _ = _
    rw [h2, image_insert_eq, zero_add, image_image]
    rfl
  unfold Ray.rangeAt tr
  simp only [hT]
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, h1⟩
    exact insert_subset_insert (image_subset_range _ _) h1
  · rintro (rfl | ⟨s, rfl⟩)
    · exact ⟨0, mem_insert _ _⟩
    · obtain ⟨n, hn⟩ := he.exit_unbounded s
      exact ⟨n, Or.inr ⟨s, (hn n le_rfl).le, rfl⟩⟩

namespace Fam

variable {u : Fin N → ℂ} {θ : Fin N → ℝ} {S : Fin N → PlaneField → Ray}

theorem samples (H : Fam k F u θ S) : (srv k u θ).samples (plaw (sd k)) id fun h i => S i h := by
  have hP := isProb_plaw (good H.flow)
  exact ⟨good H.flow, H.flow.2, Or.inl rfl, fits_plane H.flow, hP, ⟨aemeasurable_id, Measure.map_id⟩, H.smp,
    indep_graph measurable_id (measurable_pi_iff.2 H.meas)⟩

/-- **The samples are the rays, up to their ground index.** -/
theorem nice (H : Fam k F u θ S) : ∀ᵐ h ∂plaw (sd k), ∀ i, Nice (ray F (θ i) (u i) h) ∧
    S i h = ((ray F (θ i) (u i) h).addIndex (-(S i h).groundIndex)).sequence := by
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [ae_ray H.flow H.ver (θ i) (u i),
    sample_ray H.flow H.ver (P := plaw (sd k)) ⟨aemeasurable_id, Measure.map_id⟩ (H.smp i)] with h h1 ⟨j, h2⟩
  refine ⟨h1, ?_⟩
  have h3 : (S i h).groundIndex = -j := by rw [h2]; exact N29_7Fin.groundIndex_sequence h1 j
  rw [h3, neg_neg]; exact h2

theorem live (H : Fam k F u θ S) : ∀ᵐ h ∂plaw (sd k), ∀ i t, Ray.live (around ⊤ (u i)) (S i h) t := by
  filter_upwards [H.nice] with h h1 i t
  rw [(h1 i).2]
  have h2 : t ∈ N25_6Fin.Alive (around ⊤ (u i)) ((ray F (θ i) (u i) h).addIndex (-(S i h).groundIndex)).sequence := by
    rw [(h1 i).1.alive]; trivial
  exact h2

/-- **The schedule of complete requests is adapted.** -/
theorem adapted (H : Fam k F u θ S) : Schedule.adapted (srv k u θ).b.U (srv k u θ).z (plaw (sd k)) (run k u θ S).γ
    (run k u θ S).s .all := by
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays H.samples
  have hG := hrg.mono fun x hx => N30_2FinG.gfam_of_rg hx
  let sch : Schedule N N := fun i => ⟨i, .full, false⟩
  refine ⟨aemeasurable_const, fun j => ⟨ae_of_all _ fun _ => trivial, ?_, ?_, fun t => ?_⟩⟩
  · obtain ⟨f, hf, hfe⟩ := N30_2FinG.exists_old (srv k u θ).b.U (srv k u θ).z (m := N) j
    refine ⟨?_, fun _ => (j, false), measurable_const, ae_of_all _ fun x => ?_⟩
    · refine (hf.comp_aemeasurable (hγ.prodMk (aemeasurable_const (b := sch)))).congr ?_
      filter_upwards [hG] with x hx
      exact hfe _ hx sch
    · exact Prod.ext rfl (by simp [run, famRun])
  · obtain ⟨f, hf, hfe⟩ := N30_2FinG.exists_now (srv k u θ).b.U (srv k u θ).z (m := N) j
    refine ⟨?_, fun _ => false, measurable_const, ae_of_all _ fun x => rfl⟩
    refine (hf.comp_aemeasurable ((hγ.prodMk (aemeasurable_const (b := sch))).prodMk
      (aemeasurable_const (b := RayCut.full)))).congr ?_
    filter_upwards [hG] with x hx
    exact hfe _ hx sch .full
  · refine ⟨∅, @MeasurableSet.empty _ (_), ?_⟩
    filter_upwards [H.live] with x hx
    exact ⟨fun h => h (hx j t), fun h => h.elim⟩

/-- **The open set of the run.** -/
theorem outside (H : Fam k F u θ S) : ∀ᵐ h ∂plaw (sd k),
    (run k u θ S).complement h = win (⋃ i, tr (pos (ray F (θ i) (u i) h) (u i)) (u i))ᶜ := by
  filter_upwards [H.nice] with h h1
  refine TopologicalSpace.Opens.ext ?_
  have h2 := N25_1Fin.points_outside (srv k u θ).b.U (srv k u θ).z ((run k u θ S).γ h) ((run k u θ S).s h)
  refine h2.trans ?_
  have h3 : ∀ i, ((run k u θ S).s h i).seen (srv k u θ).b.U (srv k u θ).z ((run k u θ S).γ h) =
      tr (pos (ray F (θ i) (u i) h) (u i)) (u i) := fun i => by
    show Ray.rangeAt ⊤ (u i) (S i h) = _
    rw [(h1 i).2]; exact range_ray (h1 i).1 _ _
  rw [iUnion_congr h3]
  show univ \ _ = interior _
  rw [interior_compl, compl_eq_univ_sdiff]

end Fam

end IGBlueprint.Lib.N32_3Fin
