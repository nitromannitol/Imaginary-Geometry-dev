import IGBlueprint.Lib.N79_1FedTrnRay
import IGBlueprint.Lib.N79_1TrwBas

/-!
# Second line of node 79.1: the heights along the local rays

`ae_seenS`, `ae_holdS`: `N79_1Fed.ae_seen_ref` and `N79_1Fed.ae_ref_hold` for the rays of the angle `pathAngle p s` of either line. Same proofs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulMet IGBlueprint.Lib.N79_1Plane
open IGBlueprint.Lib.N79_1PosSta (E)
open IGBlueprint.Lib.N79_1Pos (inj_near reads_epsilon subarc_eq part_time)
open IGBlueprint.Lib.N66_1Fin (Sided)
open IGBlueprint.Lib.N79_1RulCal (Hold ae_sees ray_hold Sees)

variable {p : PairParameters} {I : AnnularCut} {x' : ℝ} {c z : ℂ} {δ η ε : ℝ} {s : Bool}

/-- **The local ray is the stopped ray of the plane field.** -/
theorem ae_seenS (hp : p.good) (hI : I.marked) (ht : TipRead I) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π)
    (hU : ball c ε ⊆ I.openStrip) {F : WPField (sd p.q).r → PlaneRay} (hF : PlaneVersion (sd p.q) F) {ρ : Measure (DiskField × PlaneField)}
    {G : DiskField × PlaneField → PlaneField} (b1 : ρ.map Prod.fst = refLaw p I) (b2 : AEMeasurable G ρ)
    (b3 : ρ.map (fun ω => reduceField (sd p.q).r (G ω)) ≪ wpField (sd p.q).r)
    (b4 : ∀ᵐ ω ∂ρ, restrictField (win (ball c η)) (G ω) = discField p I c η ω.1) :
    ∀ᵐ ω ∂ρ, ∀ h : Fld I.window, I.angularField p h (win (ball c η)) = discField p I c η ω.1 →
      I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h =
      seen (ray F (pathAngle p s) z (G ω)) z ((ray F (pathAngle p s) z (G ω)).exitTime (around (win (ball c δ)) z)) := by
  have hq : flowing p.q := hp.1
  have hG : PlaneGraph (sd p.q) := (IGBlueprint.n28_3 p.q 0 0 hq (N79_1.flow_zero hq)).2.2.1
  set θ := pathAngle p s with hθ
  obtain ⟨d1, d2, d3, d4⟩ := disc_chart p hI ht h3 hU
  have hm := N79_1Angle.moved_ac hq (θ * chi p.q) N40_2Rep.greenian_dWin.2 (ref_harmonic p I) hz h1 h2 d1 d2 d3 d4
  have hR := N79_1Angle.ae_reads hq hG hz h1 h2 (reads_epsilon hq hz h1 h2)
  have e1 := ae_of_ae_map hm.1 (hm.2.ae_le hR)
  have hgl : ρ.map Prod.fst = gffLaw dWin (refMean p I) := b1
  rw [← hgl] at e1
  have e2 := ae_of_ae_map measurable_fst.aemeasurable e1
  have hpl : ∀ᵐ g ∂plaw (sd p.q), (N28_4Fin.lg hq hG (around (win (ball c δ)) z) (around (win (ball c η)) z)
      (reduceField (sd p.q).r (moveField (around (win (ball c η)) z) z (θ * chi p.q) (restrictField (win (ball c η)) g)))).map (translate z) =
        seen (ray F θ z g) z ((ray F θ z g).exitTime (around (win (ball c δ)) z)) := by
    have hne : (points (win (ball c η))).Nonempty := ⟨z, by rw [N79_1.points_disc]; exact ball_subset_ball h1.le hz⟩
    filter_upwards [N79_1Angle.ae_read_plane hq hG hF θ (θ * chi p.q) rfl hz h1 hne le_rfl] with g hg
    rw [← hg]
    unfold N79_1Angle.read
    rw [N79_1Angle.reduce_move_code (N79_1Angle.r_pos hq) (θ * chi p.q) hne hne le_rfl le_top]
  have e3 := ae_of_class hq hpl (fun g n hg => by
    rw [ray_shift, N29_12Fin.restrict_shift le_top, N29_12Fin.move_shift (fun w hw => N79_1Angle.mapsTo_around c z η w hw)]
    refine Eq.trans ?_ hg
    congr 2
    exact Quot.sound ⟨-n, by rw [N21_2Fin.shift_shift]; push_cast; rw [neg_mul, add_neg_cancel, N21_2Fin.shift_zero]⟩) b2 b3
  filter_upwards [e2, e3, b4] with ω h4 h5 h6 h hh
  rw [← h5, h6]
  unfold AnnularCut.localRay
  rw [hh]
  exact congrArg (fun C : Curve => C.map (translate z)) h4

/-- **Along a local ray**, for the field of the reference. -/
theorem ae_holdS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x' ∈ Ioo 0 I.modulus) (hz : z ∈ ball c δ) (h1 : δ < η)
    (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 x'}) :
    ∀ᵐ φ ∂refLaw p I, ∀ h : Fld I.window, restrictField (collar I x') h = toCollar p I x' φ →
      ∀ (M : ℝ) (W : ℂ) (A : Curve), Graph M A W → A.Simple → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
        (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h) →
          ∀ t ∈ Ioo a b, ∃ m : ℤ, ∀ᶠ u in 𝓝 t, Hold p I s A h u m ∧ Sided univ (full p s 0 A) u := by
  have hq : flowing p.q := hp.1
  obtain ⟨F, hF⟩ := (IGBlueprint.n28_3 p.q 0 0 hq (N79_1.flow_zero hq)).2.2.2.1
  have hη : 0 < η := (pos_of_mem_ball hz).trans h1
  have hUs : ball c ε ⊆ I.openStrip := fun u hu => ⟨(hU hu).1, (hU hu).2.trans hx.2⟩
  have hz0 : (0 : ℂ) ∈ ball (c - z) δ := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  obtain ⟨ρ, G, hρ, b1, b2, b3, b4⟩ := exists_beside_ref hp hI ht hη h2 h3 hUs
  have hs1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hs2 : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty PlaneField := ⟨0⟩
  have : Nonempty DiskField := ⟨0⟩
  rw [← b1]
  refine N79_1Angle.ae_map_of_ae measurable_fst ?_
  filter_upwards [ae_seenS (s := s) hp hI ht hz h1 h2 h3 hUs hF b1 b2 b3 b4, ae_of_class hq (ae_sees hq hF (pathAngle p s) z)
    (fun g n hg => hg.shift hq n) b2 b3, ae_good_of_ac hq hF (pathAngle p s) (pathAngle p s) z z b2 b3, b4]
    with ω e S hG he h hh M W A g hA a' b' ha hab hb hsub t ht'
  have hfld : I.angularField p h (win (ball c η)) = discField p I c η ω.1 :=
    angular_is_read hp hI hs ht hx (by linarith) ((ball_subset_ball h2.le).trans hU) hh
  rw [e h hfld] at hsub
  have near : ∀ u ∈ Ioo a' b', N79_1Cross.ext A u ∈ ball c η := fun u hu => by
    obtain ⟨x, y, x1, x2, x3, x4⟩ := subarc_eq hA ha.le hab hb.le hsub
    obtain ⟨k, k0, k1, -, km, kr, -⟩ := part_time hA ha.le hab hb.le
    have hu' := Ioo_subset_Icc_self hu
    have hk : k u ∈ Icc (0:ℝ) 1 := ⟨k0 ▸ km.monotoneOn ⟨le_rfl, hab.le⟩ hu' hu.1.le, k1 ▸ km.monotoneOn hu' ⟨hab.le, le_rfl⟩ hu.2.le⟩
    rw [N79_1.around_disc] at x4
    obtain ⟨w, hw, hw'⟩ := N79_1Angle.seen_mem (S.1.ridge z) hz0 x1 x2 x3 (k u) hk
    rw [x4, kr u hu', ← g.pt_ext ⟨(ha.trans hu.1).le, (hu.2.trans hb).le⟩] at hw'
    rw [← OnePoint.coe_injective hw']
    exact closedBall_subset_ball h1 hw
  obtain ⟨i, hi⟩ := hG.has₁
  obtain ⟨f, f1, f2, f3⟩ := exists_clock (z := z) g hA S.1 ha hab hb hsub
  obtain ⟨m, -, hm⟩ := ray_hold (s := s) hp g ((ball_subset_ball h2.le).trans hUs) (by linarith) S (he.trans hfld.symm) hi f1 f2
    (fun u hu => (f3 u hu).1) near ht'
  exact ⟨m, hm⟩

end IGBlueprint.Lib.N79_1Trw
