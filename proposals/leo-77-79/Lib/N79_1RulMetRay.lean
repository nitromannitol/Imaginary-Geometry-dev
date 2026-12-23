import IGBlueprint.Lib.N79_1RulMetStr
import IGBlueprint.Lib.N79_1RulMetRef
import IGBlueprint.Lib.N79_1RulOrdGrf

/-!
# Node 79.1, `MeetStep`: a graph line rides on the ray of the plane field

`ae_seen`: a local ray of the strip is the ray of the plane field beside it, stopped at the exit from the disc.
`exists_clock`: a piece of a graph line on a local ray has a clock along the ray of the plane field.
`ae_ride`: with `CalStep` the line rides on that ray, with the same turns. `ae_ride_copy`: the same for lift `j`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulMet

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1Plane
open IGBlueprint.Lib.N79_1Pos (corr harmonic_corr reads_epsilon subarc_eq part_time)
open IGBlueprint.Lib.N79_1PosSta (map_facts maps_window greenian_window harmonic_mean E)
open IGBlueprint.Lib.N79_1 (points_disc)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {c z : ℂ} {δ η ε : ℝ} {F : WPField (sd p.q).r → PlaneRay}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld I.window} {G : Ω → PlaneField}

/-- A property of the plane field which does not feel whole periods. -/
theorem ae_of_class {q : ℝ} (hq : flowing q) {Q : PlaneField → Prop} (hQ : ∀ᵐ g ∂plaw (sd q), Q g)
    (hi : ∀ g (n : ℤ), Q g → Q (shift g (n * (sd q).r))) {G : Ω → PlaneField} (hG : AEMeasurable G P)
    (hac : P.map (fun ω => reduceField (sd q).r (G ω)) ≪ wpField (sd q).r) : ∀ᵐ ω ∂P, Q (G ω) := by
  have hr := N21_2.seed_r_pos (good hq)
  have h2 : ∀ᵐ y ∂wpField (sd q).r, Q y.rep := by
    unfold plaw at hQ
    rw [N28_3.plane_background_law (good hq)] at hQ
    exact ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable hQ
  filter_upwards [ae_of_ae_map ((N21_2.measurable_reduce _).comp_aemeasurable hG) (hac.ae_le h2)] with ω h3
  obtain ⟨m, hm⟩ := N21_2Fin.reduce_eq_iff.1 (N21_2Fin.reduce_rep hr (reduceField (sd q).r (G ω)))
  rw [hm]
  exact hi _ m h3

/-- **The local ray is the stopped ray of the plane field.** -/
theorem ae_seen (hp : p.good) (hI : I.marked) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip)
    (hF : PlaneVersion (sd p.q) F) (b : Beside p I (win (ball c η)) P h G) :
    ∀ᵐ ω ∂P, I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω) =
      seen (ray F (AnnularCut.pathAngle p s) z (G ω)) z
        ((ray F (AnnularCut.pathAngle p s) z (G ω)).exitTime (around (win (ball c δ)) z)) := by
  have hq : flowing p.q := hp.1
  have hG : PlaneGraph (sd p.q) := (IGBlueprint.n28_3 p.q 0 0 hq (N79_1.flow_zero hq)).2.2.1
  set θ := AnnularCut.pathAngle p s with hθ
  have hm := N79_1Angle.moved_ac hq (θ * chi p.q) (greenian_window hI).2 (harmonic_mean p hI) hz h1 h2 ((map_facts hI).1.mono hU)
    (inj_disc hI h3 hU) ((maps_window hI).mono_left hU) (β := corr p I) (fun x hx => harmonic_corr p hI x (hU hx))
  have hR := N79_1Angle.ae_reads hq hG hz h1 h2 (reads_epsilon hq hz h1 h2)
  have e1 := ae_of_ae_map hm.1 (hm.2.ae_le hR)
  have hgl : P.map h = gffLaw I.window (I.physicalMean p) := b.law.2
  rw [← hgl] at e1
  have e2 := ae_of_ae_map b.law.1 e1
  have hpl : ∀ᵐ g ∂plaw (sd p.q), (N28_4Fin.lg hq hG (around (win (ball c δ)) z) (around (win (ball c η)) z)
      (reduceField (sd p.q).r (moveField (around (win (ball c η)) z) z (θ * chi p.q) (restrictField (win (ball c η)) g)))).map (translate z) =
        seen (ray F θ z g) z ((ray F θ z g).exitTime (around (win (ball c δ)) z)) := by
    have hne : (points (win (ball c η))).Nonempty := ⟨z, by rw [points_disc]; exact ball_subset_ball h1.le hz⟩
    filter_upwards [N79_1Angle.ae_read_plane hq hG hF θ (θ * chi p.q) rfl hz h1 hne le_rfl] with g hg
    rw [← hg]
    unfold N79_1Angle.read
    rw [N79_1Angle.reduce_move_code (N79_1Angle.r_pos hq) (θ * chi p.q) hne hne le_rfl le_top]
  have e3 := ae_of_class hq hpl (fun g n hg => by
    rw [ray_shift, N29_12Fin.restrict_shift le_top, N29_12Fin.move_shift (fun w hw => N79_1Angle.mapsTo_around c z η w hw)]
    refine Eq.trans ?_ hg
    congr 2
    exact Quot.sound ⟨-n, by rw [N21_2Fin.shift_shift]; push_cast; rw [neg_mul, add_neg_cancel, N21_2Fin.shift_zero]⟩) b.meas b.ac
  filter_upwards [e2, e3, b.eq] with ω h4 h5 h6
  rw [← h5, h6]
  exact congrArg (fun C : Curve => C.map (translate z)) h4

/-- A piece of a graph line on a stopped ray has a clock along the ray. -/
theorem exists_clock {M : ℝ} {W : ℂ} {A : Curve} {e : PlaneRay} {T : ℝ} (g : Graph M A W) (hA : A.Simple) (hn : Nice e) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (hs : (A.part a b).subarc (seen e z T)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioo a b) ∧ StrictMonoOn f (Ioo a b) ∧ ∀ u ∈ Ioo a b, N79_1Cross.ext A u = pos e z (f u) ∧ f u ≤ T := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := subarc_eq hA ha.le hab hb.le hs
  obtain ⟨τ, t1, t2, t3⟩ := seen_part (hn.ridge z) T h1 h2 h3
  obtain ⟨k, k0, k1, kc, km, kr, -⟩ := part_time hA ha.le hab hb.le
  have hk : MapsTo k (Ioo a b) (Ioc 0 1) := fun u hu =>
    ⟨k0 ▸ km ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self hu) hu.1, k1 ▸ km.monotoneOn (Ioo_subset_Icc_self hu) ⟨hab.le, le_rfl⟩ hu.2.le⟩
  refine ⟨τ ∘ k, t1.comp (kc.mono Ioo_subset_Icc_self) hk, fun u hu v hv huv => t2 (hk hu) (hk hv)
    (km (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv), fun u hu => ?_⟩
  obtain ⟨h5, h6⟩ := t3 _ (hk hu)
  refine ⟨OnePoint.coe_injective ?_, h6⟩
  have h7 := g.pt_ext (t := u) ⟨(ha.trans hu.1).le, (hu.2.trans hb).le⟩
  exact h7.trans ((kr u (Ioo_subset_Icc_self hu)).symm.trans (by rw [← h4]; exact h5))

/-- The pieces of the graph lines on a local ray stay in the larger disc. -/
theorem ae_near (hp : p.good) (hI : I.marked) (s : Bool) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) :
    ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, I.graphAt p h s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h) →
        ∀ u ∈ Ioo a b, N79_1Cross.ext A u ∈ ball c ε := by
  have hq : flowing p.q := hp.1
  obtain ⟨F, hF⟩ := (IGBlueprint.n28_3 p.q 0 0 hq (N79_1.flow_zero hq)).2.2.2.1
  have hη : 0 < η := (pos_of_mem_ball hz).trans h1
  obtain ⟨ρ, G, hρ, b, -⟩ := exists_beside hp hI hη h2 h3 hU hη h2 h3 hU ⟨c, mem_ball_self (hη.trans h2), mem_ball_self (hη.trans h2)⟩
  have hs1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hs2 : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty PlaneField := ⟨0⟩
  have : Nonempty (Fld I.window) := ⟨0⟩
  rw [← b.law.2]
  refine N79_1Angle.ae_map_of_ae measurable_fst ?_
  have hz0 : (0 : ℂ) ∈ ball (c - z) δ := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  filter_upwards [ae_seen (s := s) hp hI hz h1 h2 h3 hU hF b, ae_of_class hq (ae_ray hq hF (AnnularCut.pathAngle p s) z)
    (fun g n hg => by rw [ray_shift]; exact hg) b.meas b.ac] with ω e hn A hA a' b' ha hab hb hs u hu
  rw [e] at hs
  have g := graph_of hI.2.2.2.1 hA
  obtain ⟨x, y, x1, x2, x3, x4⟩ := subarc_eq hA.1 ha.le hab hb.le hs
  obtain ⟨k, k0, k1, -, km, kr, -⟩ := part_time hA.1 ha.le hab hb.le
  have hu' := Ioo_subset_Icc_self hu
  have hk : k u ∈ Icc (0:ℝ) 1 := ⟨k0 ▸ km.monotoneOn ⟨le_rfl, hab.le⟩ hu' hu.1.le, k1 ▸ km.monotoneOn hu' ⟨hab.le, le_rfl⟩ hu.2.le⟩
  rw [N79_1.around_disc] at x4
  obtain ⟨w, hw, hw'⟩ := N79_1Angle.seen_mem (hn.ridge z) hz0 x1 x2 x3 (k u) hk
  rw [x4, kr u hu', ← g.pt_ext ⟨(ha.trans hu.1).le, (hu.2.trans hb).le⟩] at hw'
  rw [← OnePoint.coe_injective hw']
  exact closedBall_subset_ball (h1.trans h2) hw

/-- **With the calibration a graph line rides on the ray of the plane field.** -/
theorem ae_ride (hC : CalStep) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated)
    (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) (hF : PlaneVersion (sd p.q) F)
    [IsProbabilityMeasure P] (b : Beside p I (win (ball c η)) P h G) :
    ∀ᵐ ω ∂P, ∀ A : Curve, I.graphAt p (h ω) s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) →
        ∀ i : ℤ, Turned F (AnnularCut.pathAngle p s) z (G ω) i → ∃ f : ℝ → ℝ, Ride (full p s 0 A) (lay F (AnnularCut.pathAngle p s) z (G ω) i) a b f := by
  have hq : flowing p.q := hp.1
  filter_upwards [hC p hp hL I hI hs s c z δ η ε hz h1 h2 h3 hU F hF Ω P h G b, ae_seen (s := s) hp hI hz h1 h2 h3 hU hF b,
    ae_of_class hq (ae_ray hq hF (AnnularCut.pathAngle p s) z) (fun g n hg => by rw [ray_shift]; exact hg) b.meas b.ac]
    with ω hc e hn A hA a' b' ha hab hb hs i hi
  obtain ⟨f, f1, f2, f3⟩ := exists_clock (z := z) (graph_of hI.2.2.2.1 hA) hA.1 hn ha hab hb (e ▸ hs)
  refine ⟨f, f1, f2, fun u hu => ?_, hc A hA a' b' ha hab hb hs i hi f f1 f2 f3⟩
  rw [lay_pos hn]
  show _ = deck 0 (N79_1Cross.ext A u)
  rw [deck_zero, (f3 u hu).1]; rfl

/-- **The same for lift `j`**: it rides on a ray of the plane field near its own place, whose angle is raised by `j * p.r`. -/
theorem ae_ride_copy (hC : CalStep) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked)
    (hs : I.separated) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) (hF : PlaneVersion (sd p.q) F)
    [IsProbabilityMeasure P] (j : ℤ) (b : Beside p I (win (ball (deck j c) η)) P h G) {φ : ℝ}
    (hφ : φ * (sd p.q).σ = AnnularCut.pathAngle p s * (sd p.q).σ + j * p.r) :
    ∀ᵐ ω ∂P, ∀ A : Curve, I.graphAt p (h ω) s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) →
        ∀ i : ℤ, Turned F φ (deck j z) (G ω) i → ∃ f : ℝ → ℝ, Ride (full p s j A) (lay F φ (deck j z) (G ω) i) a b f := by
  have hη : ball c η ⊆ I.openStrip := (ball_subset_ball h2.le).trans hU
  filter_upwards [ae_ride (s := s) hC hp hL hI hs hz h1 h2 h3 hU hF (b.move hp hI j (by linarith) hη)] with ω hr A hA a' b' ha hab hb hsub i hi
  have hm : moveField ⊤ z (AnnularCut.pathAngle p s * (sd p.q).σ) (moveField ⊤ (deck j 0) (j * p.r) (G ω)) =
      moveField ⊤ (deck j z) (φ * (sd p.q).σ) (G ω) := by
    have hd : z + deck j 0 = deck j z := by unfold deck; ring
    refine N25_2.fld_ext fun ψ => ?_
    rw [moveField_apply (maps_top z), moveField_apply (maps_top _), moveField_apply (maps_top _), mass_bk]
    have : bk (deck j 0) (maps_top _) (bk z (maps_top z) ψ) = bk (deck j z) (maps_top _) ψ := by
      ext w; rw [bk_apply, bk_apply, bk_apply, ← hd]; congr 1; ring
    rw [this, hφ]; ring
  have er : ray F (AnnularCut.pathAngle p s) z (moveField ⊤ (deck j 0) (j * p.r) (G ω)) = ray F φ (deck j z) (G ω) := by
    unfold ray nf; rw [hm]
  obtain ⟨f, r⟩ := hr A hA a' b' ha hab hb hsub i (by unfold Turned at hi ⊢; rw [er, hm]; exact hi)
  refine ⟨f, r.cont, r.mono, fun u hu => ?_, fun u v h4 h5 h6 => ?_⟩
  · have h7 := r.pos u hu
    unfold lay at h7 ⊢
    rw [er] at h7
    have h8 : ∀ (x : ℂ) (θ t : ℝ), (Passage.fromRay ⊤ x ((ray F φ (deck j z) (G ω)).addIndex i).sequence (sd p.q) θ 0).pos t =
        Complex.exp (deck 0 (Ray.logPath ⊤ ((ray F φ (deck j z) (G ω)).addIndex i).sequence t)) + x := fun x θ t => by
      show Complex.exp (deck 0 (Ray.logPath (around ⊤ x) _ t)) + x = _
      rw [N25_1Fin.around_top rfl]
    rw [h8] at h7 ⊢
    have h9 : deck 0 (N79_1Cross.ext A u) = N79_1Cross.ext A u := deck_zero _
    replace h7 := h7.trans h9
    show _ = deck j (N79_1Cross.ext A u)
    rw [← h7]; unfold deck; ring
  · have h7 := r.arg u v h4 h5 h6
    refine Eq.trans h7 ?_
    unfold lay
    rw [er]
    unfold Passage.fromRay Passage.logLine Passage.project
    simp only [N25_1Fin.around_top rfl]

end IGBlueprint.Lib.N79_1RulMet
