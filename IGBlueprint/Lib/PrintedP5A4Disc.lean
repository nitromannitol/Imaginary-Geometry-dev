import IGBlueprint.Lib.PrintedP5A4Local
import IGBlueprint.Lib.N30_4FinCutRd
import IGBlueprint.Lib.N27_1StoppedRead
import IGBlueprint.Lib.N43_2FinAsm

/-!
# IG IV, Theorem 1.7: the ray in a small disc

The label is the disc with centre `q` and radius `2ρ`; the ray starts at the seed `sk w i` in the disc
with radius `ρ` and is stopped when it leaves this disc. The new background is the disc `rayDisc q ρ` with centre `q`
and radius `3ρ/2`, with boundary data any harmonic function `m` on it. In the comparison with a small disc the field of the label, given
what it is outside this disc, is `Z + m` there, with `m` random.

The lemma says two things with one measurable function `G` of the field on the disc `readDisc q ρ`, of radius `5ρ/4`:
`G` is the stopped ray of every good plane field which fits the field of the background, and, for every `m`, it is the
stopped ray of a ray sample of the new background.

Two points for the proof.

* The field on which the graph of the ray is read lives on a collar of the label, of radius `2ρ`: the disc of the new
  background does not contain it. The ray up to its exit must be read again, by `exists_turnread`, with the disc of the
  ray as inner window and `readDisc` around it. This reading and the graph agree for almost every plane field; the
  identity goes into the property `Q` of `ae_lift` (`seedCut_agree` gives the same curve for every good plane field).
* `read_other` speaks of a ray sample which is given. So first a ray sample with the field of the new background has to
  be made, by the conditional law of the ray given the field under `maximal`, on the product with `Ray`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {b : Background}

/-- The disc on which the ray is read from the field. -/
abbrev readDisc (q : ℚ × ℚ) (ρ : ℚ) : Window := ballWin (ratC q) (5 / 4 * (ρ : ℝ))

/-- The disc of the new background. Its closure lies in the disc of the label. -/
abbrev rayDisc (q : ℚ × ℚ) (ρ : ℚ) : Window := ballWin (ratC q) (3 / 2 * (ρ : ℝ))

/-- Moving a field commutes with adding a constant. -/
theorem move_shift {U : Window} (z : ℂ) (c a : ℝ) (f : Fld U) :
    moveField (around U z) z c (shift f a) = shift (moveField (around U z) z c f) a := by
  refine N25_2.fld_ext fun ψ => ?_
  rw [N25_2Pin.shift_apply, N28_2Fin.moveField_apply N28_2Fin.around_maps,
    N28_2Fin.moveField_apply N28_2Fin.around_maps, N25_2Pin.shift_apply, N28_2Fin.mass_bk]
  ring

/-- Restriction commutes with adding a constant. -/
theorem restrict_shift {V U : Window} (h : V ≤ U) (f : Fld U) (a : ℝ) :
    restrictField V (shift f a) = shift (restrictField V f) a := by
  refine N25_2.fld_ext fun ψ => ?_
  rw [N2_3R.restrictField_apply h, N25_2Pin.shift_apply, N25_2Pin.shift_apply, N2_3R.restrictField_apply h]
  have e : mass (asTest U ψ) = mass ψ := by
    unfold mass
    exact integral_congr_ae (ae_of_all _ fun w => N4_7.asTest_apply h ψ w)
  rw [e]

/-- **The ray in a small disc.** -/
theorem disc_ray (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ)
    (hL : (cl q ρ N).ok b.U) (hz : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)) :
    ∃ G : Fld (readDisc q ρ) → PlaneRay, Measurable G ∧
      (∀ (f : Fld (readDisc q ρ)) (l : ℤ), G (shift f (l * (sd p.q).r)) = (G f).addIndex l) ∧
      (∀ᵐ h ∂b.law, ∀ g : PlaneField, Gd hk hG F φ w g → Gr F φ w g → Fits p.q p h (cl q ρ N) g →
        ∃ l : ℤ, (ray F φ (sk w i) g).exitRay (around (TravelDisk.inside ⟨ratC q, ρ⟩) (sk w i)) =
          (G (restrictField (readDisc q ρ) ((cl q ρ N).sh.field (cl q ρ N).win p h))).addIndex l) ∧
      ∀ m : ℂ → ℝ, Harmonic (points (rayDisc q ρ)) m →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld (rayDisc q ρ)) (γ : Ω → Ray),
          IsProbabilityMeasure P ∧ AEMeasurable h P ∧ HasLawOn P h (gffLaw (rayDisc q ρ) m) ∧
          RaySample (.proper (rayDisc q ρ) m) (sd p.q) P (sk w i) φ h γ ∧
          ∀ᵐ x ∂P, Ray.stop (around (rayDisc q ρ) (sk w i)) (around (TravelDisk.inside ⟨ratC q, ρ⟩) (sk w i)) (γ x) =
            G (restrictField (readDisc q ρ) (h x)) := by
  have hρ : 0 < (ρ : ℝ) := by
    have h1 : 0 < ((2 * ρ : ℚ) : ℝ) := hL.1
    push_cast at h1
    linarith
  have hzρ : sk w i ∈ Metric.ball (ratC q) (ρ : ℝ) := by
    have h1 : sk w i ∈ points (ballWin (ratC q) (ρ : ℝ)) := hz
    rwa [N28_2Fin.points_ball] at h1
  set V := around (TravelDisk.inside ⟨ratC q, ρ⟩) (sk w i) with hVdef
  set c := φ * (sd p.q).σ with hc
  have h0V : (0 : ℂ) ∈ points V := mem_seedWin.2 (by rwa [zero_add])
  have hVball : points V = Metric.ball (ratC q - sk w i) (ρ : ℝ) := by
    ext v
    rw [hVdef, mem_seedWin, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  have hVc : IsConnected (points V) := by
    rw [hVball]
    exact (convex_ball _ _).isConnected (Metric.nonempty_ball.2 hρ)
  have hVcl : closure (points V) ⊆ Metric.closedBall (ratC q - sk w i) (ρ : ℝ) := by
    rw [hVball]
    exact Metric.closure_ball_subset_closedBall
  have hO : points (readDisc q ρ) = Metric.ball (ratC q) (5 / 4 * (ρ : ℝ)) := N28_2Fin.points_ball _ _
  have hVO : insideCompactly V (around (readDisc q ρ) (sk w i)) := by
    refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hVcl, fun v hv => ?_⟩
    have h1 := hVcl hv
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub] at h1
    refine N25_1Fin.mem_around.2 ?_
    rw [hO, Metric.mem_ball, dist_eq_norm]
    linarith
  have hzO : sk w i ∈ points (readDisc q ρ) := by
    rw [hO]
    exact Metric.ball_subset_ball (by linarith) hzρ
  have hOcl : closure (points (readDisc q ρ)) ⊆ Metric.closedBall (ratC q) (5 / 4 * (ρ : ℝ)) := by
    rw [hO]
    exact Metric.closure_ball_subset_closedBall
  have hOc : IsCompact (closure (points (readDisc q ρ))) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hOcl
  -- the ray up to its exit is a function of the field on the disk `readDisc`
  obtain ⟨G₀, hG₀, hG₀s, hR⟩ := N30_4FinCut.exists_turnread (k := p.q) hk h0V hVc hVO
  set G : Fld (readDisc q ρ) → PlaneRay := fun f => G₀ (moveField (around (readDisc q ρ) (sk w i)) (sk w i) c f)
    with hGdef
  have hGm : Measurable G := hG₀.comp (N28_2Fin.measurable_moveField N28_2Fin.around_maps)
  have hGs : ∀ (f : Fld (readDisc q ρ)) (l : ℤ), G (shift f (l * (sd p.q).r)) = (G f).addIndex l := by
    intro f l
    simp only [hGdef]
    rw [move_shift, hG₀s]
  -- the same for almost every plane field
  have hQ1 : ∀ᵐ g ∂plaw (sd p.q), ∃ j : ℤ, (ray F φ (sk w i) g).exitRay V =
      (G (restrictField (readDisc q ρ) g)).addIndex j := by
    obtain ⟨S, -, hSs, hSray⟩ := exists_ray_sample (F := F) hk hF φ (sk w i)
    have hOb : N27_3K8.Ob (Background.plane (sd p.q).r) (sk w i) V (readDisc q ρ) :=
      ⟨hzO, h0V, hVc, hVO, ⟨hOc, subset_univ _⟩⟩
    have hup := N27_3K8.upper_plane (N28_4Fin.good hk) hSs hOb (R := fun f a => a = G₀ f) hR
    filter_upwards [hup, hSray, ae_rd hk hG hF φ (sk w i)] with g h1 ⟨j, h2⟩ hrd
    have h3 := N25_1Fin.stop_plane hrd.nice.full j 0 h0V hVO.1
    rw [N25_1Fin.addIndex_zero', add_zero] at h3
    have e0 : around (⊤ : Window) (sk w i) = ⊤ := if_pos rfl
    have h4 : ((ray F φ (sk w i) g).exitRay V).addIndex j = G (restrictField (readDisc q ρ) g) := by
      have h5 : Ray.stop (around ⊤ (sk w i)) V (S g) =
          G₀ (N27_3K8.seen (Background.plane (sd p.q).r) (sd p.q) (sk w i) φ (readDisc q ρ) g) := h1
      have h6 : N27_3K8.seen (Background.plane (sd p.q).r) (sd p.q) (sk w i) φ (readDisc q ρ) g =
          moveField (around (readDisc q ρ) (sk w i)) (sk w i) c (restrictField (readDisc q ρ) g) :=
        N30_4FinCut.seen_eq (b := Background.plane (sd p.q).r) (le_top : readDisc q ρ ≤ ⊤) g
      rw [e0, h2, h3, h6] at h5
      exact h5
    refine ⟨-j, ?_⟩
    rw [← h4, N25_1Fin.addIndex_addIndex, add_neg_cancel, N25_1Fin.addIndex_zero']
  refine ⟨G, hGm, hGs, ?_, ?_⟩
  · have hbg : Bgd b p := hb.imp_left fun h => h.1
    filter_upwards [hbg.lift hp hk ((ae_rd hk hG hF φ (sk w i)).and hQ1)] with h hh g hgd _ hfit
    obtain ⟨g₀, ⟨hrd₀, j, hj⟩, hfit₀⟩ := hh (cl q ρ N) hL
    have hrd := hgd.rd i
    have hWpts : points (cl q ρ N).win = Metric.ball (ratC q) ((2 * ρ : ℚ) : ℝ) := Lab.points_win _
    have h2ρ : (ρ : ℝ) < ((2 * ρ : ℚ) : ℝ) := by push_cast; linarith
    have hDW : Metric.closedBall (ratC q) (ρ : ℝ) ⊆ points (cl q ρ N).win := by
      rw [hWpts]
      exact Metric.closedBall_subset_ball h2ρ
    have hOW : readDisc q ρ ≤ (cl q ρ N).win := by
      show points (readDisc q ρ) ⊆ points (cl q ρ N).win
      rw [hO, hWpts]
      refine Metric.ball_subset_ball ?_
      push_cast
      linarith
    have hcg : fieldCongr (sd p.q).r (restrictField (cl q ρ N).win g₀) (restrictField (cl q ρ N).win g) :=
      (N25_2Pin.fieldCongr_equivalence _).trans ((N25_2Pin.fieldCongr_equivalence _).symm hfit₀) hfit
    -- the two fields have the same ray up to the exit
    have hclosed := seed_closed (q := q) (ρ := ρ) (o := none) hrd₀.nice hzρ
    set T := seedStop q ρ (sk w i) none (ray F φ (sk w i) g₀) with hT
    have hη : ∀ s ≤ T, (ray F φ (sk w i) g).η s = (ray F φ (sk w i) g₀).η s :=
      ray_agree hrd₀ hrd hcg (hDW (Metric.ball_subset_closedBall hzρ)) fun s hs => hDW (hclosed s hs)
    have hT' : seedStop q ρ (sk w i) none (ray F φ (sk w i) g) = T :=
      seedStop_agree hrd₀.nice hrd.nice hzρ hη
    have hcan := hrd.nice.full.can.2 T
    have hcan₀ := hrd₀.nice.full.can.2 T
    obtain ⟨n, hn⟩ := N27_1.StoppedRead.U_shift_of_prefix_to hcan.1 hcan₀.1 (fun s hs => hη s hs)
    have hX := N27_1.StoppedRead.X_eq_of_prefix_canonical hcan hcan₀ hrd.nice.full.st.1.1
      hrd₀.nice.full.st.1.1 hrd.nice.full.st.1.2.2 hrd₀.nice.full.st.1.2.2 (fun s hs => hη s hs)
    have he : (ray F φ (sk w i) g).exitRay V = ((ray F φ (sk w i) g₀).exitRay V).addIndex n := by
      have e1 : (ray F φ (sk w i) g).exitTime V = T := hT'
      have e2 : (ray F φ (sk w i) g₀).exitTime V = T := rfl
      unfold PlaneRay.exitRay
      rw [e1, e2]
      unfold PlaneRay.absolute PlaneRay.addIndex
      congr 1
      · funext s; exact hn _ (min_le_left _ _)
      · funext s; exact hX (min_le_left T s)
      · funext s; exact hη _ (min_le_left _ _)
    obtain ⟨m, hm⟩ := hfit₀
    have hgm : restrictField (readDisc q ρ) g₀ = shift (restrictField (readDisc q ρ)
        ((cl q ρ N).sh.field (cl q ρ N).win p h)) (m * (sd p.q).r) := by
      rw [← N28_2Fin.restrict_restrict hOW le_top g₀, hm, restrict_shift hOW]
    refine ⟨m + j + n, ?_⟩
    rw [he, hj, hgm, hGs, N25_1Fin.addIndex_addIndex, N25_1Fin.addIndex_addIndex, ← add_assoc m j n]
  · intro m hm
    have h32 : (0 : ℝ) < 3 / 2 * (ρ : ℝ) := by linarith
    obtain ⟨g1, g2, g3⟩ := N28_2Fin.disc_facts (q := ratC q) h32
    have hD : points (rayDisc q ρ) = Metric.ball (ratC q) (3 / 2 * (ρ : ℝ)) := N28_2Fin.points_ball _ _
    have hzD : sk w i ∈ points (rayDisc q ρ) := by
      rw [hD]
      exact Metric.ball_subset_ball (by linarith) hzρ
    obtain ⟨Γ, -, hΓ⟩ := N43_1Fin.ray_known N29_12Fin.frozen27_3 N43_2Fin.frozen28_3 hk g1 g2 g3 hm hzD φ
    have hfit : (Background.proper (rayDisc q ρ) m).fits (sd p.q) :=
      ⟨Or.inl ⟨g1, g2, hm, rfl⟩, g3, fun h => absurd h g2⟩
    have hlaw : (Background.proper (rayDisc q ρ) m).law = gffLaw (rayDisc q ρ) m := ite_eq_right g2
    have hprob : IsProbabilityMeasure (gffLaw (rayDisc q ρ) m) := by
      rw [← hlaw]
      exact N29_12Fin.isProb_bg (N28_4Fin.good hk) hfit
    have hOD : readDisc q ρ ≤ rayDisc q ρ := by
      show points (readDisc q ρ) ⊆ points (rayDisc q ρ)
      rw [hO, hD]
      exact Metric.ball_subset_ball (by linarith)
    have hOb : N27_3K8.Ob (Background.proper (rayDisc q ρ) m) (sk w i) V (readDisc q ρ) := by
      refine ⟨hzO, h0V, hVc, hVO, ⟨hOc, fun v hv => ?_⟩⟩
      show v ∈ points (rayDisc q ρ)
      rw [hD]
      exact Metric.closedBall_subset_ball (by linarith) (hOcl hv)
    refine ⟨Fld (rayDisc q ρ), inferInstance, gffLaw (rayDisc q ρ) m, id, Γ, hprob, aemeasurable_id,
      ⟨aemeasurable_id, Measure.map_id⟩, hΓ, ?_⟩
    have hup := N27_3K8.upper (N28_4Fin.good hk) hfit hΓ hOb (R := fun f a => a = G₀ f) hR
    refine hup.mono fun x h1 => ?_
    have h2 : N27_3K8.seen (Background.proper (rayDisc q ρ) m) (sd p.q) (sk w i) φ (readDisc q ρ) x =
        moveField (around (readDisc q ρ) (sk w i)) (sk w i) c (restrictField (readDisc q ρ) x) :=
      N30_4FinCut.seen_eq (b := Background.proper (rayDisc q ρ) m) hOD x
    exact h1.trans (congrArg G₀ h2)

end IGBlueprint.PrintedP5
