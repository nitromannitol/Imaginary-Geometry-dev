import IGBlueprint.Lib.N79_1RulRsdLoc
import IGBlueprint.Lib.N79_1RulGau
import IGBlueprint.Lib.N79_1RulLocMea
import IGBlueprint.Lib.N79_1CloSep
import IGBlueprint.Lib.N25_1FinGerm
import IGBlueprint.Lib.N25_1FinFd
import IGBlueprint.Lib.N25_2GffLaw

/-!
# Node 79.1, `SidesStep`: the ray is a local set, and its mean

`ae_rays`: almost every field reads its local ray in small windows. `aem_ray`: the local ray is measurable.
`exists_mean`: the mean of the field off a local ray, given the ray and the mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Rsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulMet IGBlueprint.Lib.N79_1Plane
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window greenian_window harmonic_mean)
open IGBlueprint.Lib.N79_1Pos (corr harmonic_corr reads_epsilon)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {c z : ℂ} {δ η ε : ℝ}

theorem ae_rays (hp : p.good) (hI : I.marked) (hq : flowing p.q) (hG : PlaneGraph (sd p.q)) (s : Bool) (hz : z ∈ ball c δ) (h1 : δ < η)
    (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) :
    ∀ᵐ h ∂I.gaussian p, Rays p I hq hG s c z δ η h (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h) := by
  obtain ⟨F, hF⟩ := (IGBlueprint.n28_3 p.q 0 0 hq (N79_1.flow_zero hq)).2.2.2.1
  have hη : 0 < η := (pos_of_mem_ball hz).trans h1
  obtain ⟨ρ, G, hρ, b, -⟩ := exists_beside hp hI hη h2 h3 hU hη h2 h3 hU ⟨c, mem_ball_self (hη.trans h2), mem_ball_self (hη.trans h2)⟩
  have : Nonempty PlaneField := ⟨0⟩
  have : Nonempty (Fld I.window) := ⟨0⟩
  rw [← b.law.2]
  refine N79_1Angle.ae_map_of_ae measurable_fst ?_
  set θ := AnnularCut.pathAngle p s with hθ
  have hr := N79_1Angle.r_pos hq
  have hnf : ∀ (g : PlaneField) (n : ℤ), nf (sd p.q).r z (θ * (sd p.q).σ) (shift g (n * (sd p.q).r)) = nf (sd p.q).r z (θ * (sd p.q).σ) g := fun g n => by
    unfold nf
    rw [N29_12Fin.move_shift (U := ⊤) (W := ⊤) (fun _ _ => trivial), reduce_shift_int]
  have hB : points (win (ball c η)) = ball c η := N79_1.points_disc _ _
  filter_upwards [ae_seen (s := s) hp hI hz h1 h2 h3 hU hF b, ae_of_class hq (ae_ray hq hF θ z)
      (fun g n hg => by rw [ray_shift]; exact hg) b.meas b.ac,
    ae_of_class hq (ae_plane_local hq hG hF θ z) (fun g n hg i j hij => by rw [ray_shift, hnf]; exact hg i j hij) b.meas b.ac, b.eq]
    with ω e hn hl he
  refine ⟨ray F θ z (G ω), hn, by rw [e, N79_1.around_disc], fun i j hij hj => ?_⟩
  rw [← hl i j hij, part_nf hr, N29_12Fin.restrict_moveField (U := ⊤) (V := ⊤) le_top (fun _ _ => trivial), ← he]
  congr 2
  refine N27_3.pullAdd_restrict_any (fun w hw => ?_) le_top (differentiableOn_id.add_const z) (add_left_injective z).injOn continuousOn_const _
  rw [hB, mem_ball_iff_norm]
  have h4 := hj hw
  rw [mem_ball_iff_norm] at h4
  show ‖w + z - c‖ < η
  rwa [show w + z - c = w - (c - z) by ring]

theorem aem_ray (hI : I.marked) (hq : flowing p.q) (s : Bool) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π)
    (hU : ball c ε ⊆ I.openStrip) :
    AEMeasurable (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z) (I.gaussian p) := by
  have hm := N79_1Angle.moved_ac hq (AnnularCut.pathAngle p s * chi p.q) (greenian_window hI).2 (harmonic_mean p hI) hz h1 h2
    ((map_facts hI).1.mono hU) (inj_disc hI h3 hU) ((maps_window hI).mono_left hU) (β := corr p I) (fun x hx => harmonic_corr p hI x (hU hx))
  have h4 := (reads_epsilon hq hz h1 h2).1.comp_aemeasurable hm.1
  exact (N17_2Chart.aemeasurable_map isCompact_univ (N5_2.continuous_translate z).continuousOn (ae_of_all _ fun _ => subset_univ _)).comp_aemeasurable h4

/-- **The mean off a local ray.** -/
theorem exists_mean (hp : p.good) (hI : I.marked) (s : Bool) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π)
    (hU : ball c ε ⊆ I.openStrip) {R : Fld I.window → Curve}
    (hR : R = I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z) :
    AEMeasurable R (I.gaussian p) ∧ ∃ N : Fld I.window → Fld I.window, AEMeasurable N (I.gaussian p) ∧
      SplitMean (bg p I) (I.gaussian p) (readSigma (I.gaussian p) fun h => (R h, N h)) (fun h => h) (fun h => off I (R h)) N := by
  have hq : flowing p.q := hp.1
  have hG : PlaneGraph (sd p.q) := (IGBlueprint.n28_3 p.q 0 0 hq (N79_1.flow_zero hq)).2.2.1
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hRm : AEMeasurable R (I.gaussian p) := hR ▸ aem_ray hI hq s hz h1 h2 h3 hU
  have hfine := ae_rays hp hI hq hG s hz h1 h2 h3 hU
  rw [← hR] at hfine
  have hUη : ball c η ⊆ I.openStrip := (ball_subset_ball h2.le).trans hU
  have hi : InjOn (E I) (ball c η) := inj_disc hI (by linarith) hUη
  have hN := greenian_window hI
  have hm := harmonic_mean p hI
  have hmi : LocallyIntegrableOn (I.physicalMean p) (points I.window) := hm.continuousOn.locallyIntegrableOn I.window.isOpen.measurableSet
  have hrec : Recovers (I.gaussian p) R (fun h => off I (R h)) := ⟨hRm, off I, Loc.measurable_offWindow hI, ae_of_all _ fun _ => rfl⟩
  have sv : N25_1Fin.Srv (bg p I) (I.gaussian p) (fun h => h) R (fun h => off I (R h)) := by
    refine ⟨hrec, fun O hO => ⟨N25_1Fin.sees (bg p I) (fun h => h) O, ?_, fun B hB => ?_⟩⟩
    · have hO1 : N25_1Fin.sees (bg p I) (fun h => h) O ≤ observed (fun h : Fld I.window => h) := by
        rintro _ ⟨S, hS, rfl⟩
        exact ⟨_, N2_3R.measurable_restrictField hO hS, rfl⟩
      have hH : observed (fun h : Fld I.window => h) ≤ LQGMetric.DistOn.measurableSpace I.window := by
        rintro _ ⟨S, hS, rfl⟩
        exact hS
      refine (N25_1Fin.locS_iff (P := I.gaussian p) hO1 hH).2 ⟨hO1.trans hH, fun D hD => ?_⟩
      have h4 : StronglyMeasurable[N25_1Fin.sees (bg p I) (fun h => h) O] (D.indicator fun _ => (1 : ℝ)) := stronglyMeasurable_const.indicator hD
      have h5 : MeasurableSet D := (hO1.trans hH) _ hD
      have h6 : Integrable (D.indicator fun _ => (1 : ℝ)) (I.gaussian p) := (integrable_const 1).indicator h5
      have h7 : N25_1Fin.cp (observed (fun h : Fld I.window => h)) (I.gaussian p) D = D.indicator fun _ => (1 : ℝ) :=
        condExp_of_stronglyMeasurable hH (h4.mono hO1) h6
      rw [h7]
      exact h4.aestronglyMeasurable
    · have hw : MeasurableSet {C : Curve | (bg p I).wall (off I C) ⊆ points O ∧ C ∈ B} :=
        (Loc.measurable_offWindow hI (N25_1Fin.measurableSet_wall_sub I.window O)).inter hB
      obtain ⟨S, hS, hae⟩ := N79_1Clo.read_off (N2_3R.measurable_restrictField hO) (hRm.nullMeasurable hw) hfine
        fun x y hx hy e hxB => by
          have h4 : R x = R y := same_ray hI hq hG hz h1 hUη hi hO hx hy e hxB.1
          show R y ∈ {C : Curve | (bg p I).wall (off I C) ⊆ points O ∧ C ∈ B}
          rw [← h4]; exact hxB
      exact ⟨restrictField O ⁻¹' S, ⟨S, hS, rfl⟩, hae.mono fun x hx => hx.symm⟩
  have hg : GFF (I.gaussian p) (fun h => h) (I.physicalMean p) := N25_2.gff_gffLaw hN.2 hmi
  have fd : N25_1Fin.Fd (bg p I) (I.gaussian p) (fun h => h) 0 := N25_1Fin.fdProper (P := I.gaussian p) hN hm hg
  obtain ⟨N, hN'⟩ := N25_1Fin.exists_germMean (Ω := Fld I.window) (P := I.gaussian p) (b := bg p I) (h := fun h => h) (r := 0) fd
    (Or.inl ⟨rfl, rfl⟩) sv ⟨ae_of_all _ fun h => off_le I (R h), ae_of_all _ fun h => InteractingSLE.GFF.zbAdmissible_mono (off_le I (R h)) hN.2⟩
  have h5 := (hN' R hrec ⟨id, measurable_id, ae_of_all _ fun _ => rfl⟩).2
  exact ⟨hRm, N, h5.2.1, h5⟩

end IGBlueprint.Lib.N79_1Rul.Rsd
