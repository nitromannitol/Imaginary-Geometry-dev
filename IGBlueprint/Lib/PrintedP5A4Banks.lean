import IGBlueprint.Lib.PrintedP5A4Bank
import IGBlueprint.Lib.PrintedP5A4Local
import IGBlueprint.Lib.PrintedP5A4Disc
import IGBlueprint.Lib.PrintedP5A4Rcd
import IGBlueprint.Lib.PrintedP5A4Transfer
import IGBlueprint.Lib.PrintedP5A4Fixed
import IGBlueprint.Lib.PrintedP5A4Pair
import IGBlueprint.Lib.PrintedP5A4Beside
import IGBlueprint.Lib.PrintedP5Local
import IGBlueprint.Lib.N29_7TerminalSetup
import IGBlueprint.Lib.N22_1FinCongr
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N27_1StoppedRead

/-!
# The banks of a stopped ray and the mean beside its curve

A ray of the plane field is started at a point of a small disk and stopped when it leaves this disk. Its stopped
curve `C` is a local set of the background field, with a mean `M` on the complement of the curve. The theorem of this
file says that, for almost every background field, the ray has banks up to its stop, and that near the curve the mean
`M` behaves like the mean of the ray on its banks, corrected by the constant of the start angle, by the insertion of
the sheet of the large disk and by an integer number of full turns.

The proof compares `M` with a second mean `M'`, taken on a smaller set: the disk with radius `3ρ/2` without the curve.
On this smaller set the field near the curve is a field on a fixed disk, so the mean `M'` is identified with the mean
of the ray in the background of this disk. Two means of nested sets agree at the common banks, which turns the
statement for `M'` into the statement for `M`. To use the smaller set we first make every half disk small, so that its
image lies inside the disk with radius `3ρ/2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real
namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {b : Background}
variable {X₁ X₂ : Type} [MeasurableSpace X₁] [MeasurableSpace X₂] {R₁ : Fld b.U → X₁} {R₂ : Fld b.U → X₂}
  {A₁ A₂ : Fld b.U → Window} {M₁ M₂ : Fld b.U → Fld b.U}

namespace PrintedP5A4Banks

/-- For almost every background field the stopped curve is a compact connected set with at least two points, inside
the closed disk with radius `ρ`. -/
theorem walls (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ)
    (hL : (cl q ρ N).ok b.U) (hz : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)) (o : Option ℝ)
    {C : Fld b.U → Curve}
    (hf : ∀ᵐ h ∂b.law, Follows hk hG F φ w i q ρ N o h (C h)) :
    ∀ᵐ h ∂b.law, IsCompact (C h).finiteTrace ∧ IsConnected (C h).finiteTrace ∧
      (C h).finiteTrace ⊆ Metric.closedBall (ratC q) ρ ∧
      ∃ x ∈ (C h).finiteTrace, ∃ y ∈ (C h).finiteTrace, y ≠ x := by
  have hbg : Bgd b p := hb.imp And.left id
  have hzρ : sk w i ∈ Metric.ball (ratC q) (ρ : ℝ) := by
    have h1 : sk w i ∈ points (ballWin (ratC q) (ρ : ℝ)) := hz
    rwa [N28_2Fin.points_ball] at h1
  filter_upwards [hbg.lift hp hk ((ae_gd frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF φ w).and
    (ae_gr hk hG hF φ w)), hf] with h h1 h2
  obtain ⟨g, ⟨hgd, hgr⟩, hfit⟩ := h1 (cl q ρ N) hL
  have e : C h = seedCut q ρ (sk w i) o (ray F φ (sk w i) g) := h2 g hgd hgr hfit
  obtain ⟨f1, f2, f3, -, f5⟩ := seedCut_facts (q := q) (ρ := ρ) (o := o) (hgd.rd i).nice hzρ
  rw [e]
  exact ⟨f1, f2, f3, f5⟩

/-- **The banks of the stopped ray.** For almost every background field, the ray of every good plane field which fits
it on the large disk has banks up to its stop.

Almost every plane field gives a ray with banks at all times. For almost every background field one such plane field
fits it. Any other good plane field which fits it gives the same ray up to the stop, up to a whole number of turns, and
banks only see the ray up to the time at which they are taken. -/
theorem banks (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ)
    (hL : (cl q ρ N).ok b.U) (hz : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)) (o : Option ℝ) :
    ∀ᵐ h ∂b.law, ∀ g : PlaneField, Gd hk hG F φ w g → Fits p.q p h (cl q ρ N) g →
      (ray F φ (sk w i) g).hasBanks (sd p.q) (seedStop q ρ (sk w i) o (ray F φ (sk w i) g)) := by
  have hbg : Bgd b p := hb.imp And.left id
  have hzρ : sk w i ∈ Metric.ball (ratC q) (ρ : ℝ) := by
    have h1 : sk w i ∈ points (ballWin (ratC q) (ρ : ℝ)) := hz
    rwa [N28_2Fin.points_ball] at h1
  have hρ : 0 < (ρ : ℝ) := Metric.pos_of_mem_ball hzρ
  -- almost every plane field gives a ray with banks at all times
  have hQ : ∀ᵐ g ∂plaw (sd p.q), ∀ t, (ray F φ (sk w i) g).hasBanks (sd p.q) t := by
    have h1 := N29_7.Setup.ae_hasBanks (sd p.q) (good hk)
    rw [← N24_5.Closed.map_fst_entrance (good hk)] at h1
    have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
    exact N28_4Fin.ae_read (good hk) hF (sk w i) _ (Q := fun y => ∀ t, y.1.hasBanks (sd p.q) t) h2
  filter_upwards [hbg.lift hp hk ((ae_rd hk hG hF φ (sk w i)).and hQ)] with h hh g hgd hfit
  obtain ⟨g₀, ⟨hrd₀, hban₀⟩, hfit₀⟩ := hh (cl q ρ N) hL
  have hrd := hgd.rd i
  have hWpts : points (cl q ρ N).win = Metric.ball (ratC q) ((2 * ρ : ℚ) : ℝ) := Lab.points_win _
  have h2ρ : (ρ : ℝ) < ((2 * ρ : ℚ) : ℝ) := by push_cast; linarith
  have hDW : Metric.closedBall (ratC q) (ρ : ℝ) ⊆ points (cl q ρ N).win := by
    rw [hWpts]
    exact Metric.closedBall_subset_ball h2ρ
  have hcg : fieldCongr (sd p.q).r (restrictField (cl q ρ N).win g₀) (restrictField (cl q ρ N).win g) :=
    (N25_2Pin.fieldCongr_equivalence _).trans ((N25_2Pin.fieldCongr_equivalence _).symm hfit₀) hfit
  -- the two plane fields give the same ray up to the stop
  have hclosed := seed_closed (q := q) (ρ := ρ) (o := o) hrd₀.nice hzρ
  set T := seedStop q ρ (sk w i) o (ray F φ (sk w i) g₀)
  have hη : ∀ s ≤ T, (ray F φ (sk w i) g).η s = (ray F φ (sk w i) g₀).η s :=
    ray_agree hrd₀ hrd hcg (hDW (Metric.ball_subset_closedBall hzρ)) fun s hs => hDW (hclosed s hs)
  have hT' : seedStop q ρ (sk w i) o (ray F φ (sk w i) g) = T :=
    seedStop_agree hrd₀.nice hrd.nice hzρ hη
  have hcan := hrd.nice.full.can.2 T
  have hcan₀ := hrd₀.nice.full.can.2 T
  obtain ⟨n, hn⟩ := N27_1.StoppedRead.U_shift_of_prefix_to hcan.1 hcan₀.1 (fun s hs => hη s hs)
  have hX := N27_1.StoppedRead.X_eq_of_prefix_canonical hcan hcan₀ hrd.nice.full.st.1.1
    hrd₀.nice.full.st.1.1 hrd.nice.full.st.1.2.2 hrd₀.nice.full.st.1.2.2 (fun s hs => hη s hs)
  have hsp : N22_1Fin.SamePast ((ray F φ (sk w i) g₀).addIndex n) (ray F φ (sk w i) g) T :=
    ⟨fun s hs => (hn s hs).symm, fun s hs => (hX hs).symm, fun s hs => (hη s hs).symm⟩
  -- the banks of the first ray are banks of the turned ray, hence of the second ray
  have ht0 : Tendsto (ray F φ (sk w i) g₀).η atBot (𝓝 0) := N22_1Fin.Starts.tendsto hrd₀.nice.full.st
  have hc0 : ContinuousOn (ray F φ (sk w i) g₀).η (Iic T) := hrd₀.nice.cont.continuousOn
  have hb0 := N26_1Fin.hasBanks_addIndex (ray F φ (sk w i) g₀) n (sd p.q) hk.1 (hban₀ T)
    (N21_3.isClosed_trace _ T ht0 hc0).isOpen_compl
  rw [hT']
  exact hsp.hasBanks ht0 hc0 le_rfl (sd p.q) hb0

/-- **The mean on the disk without the curve.** There is a split mean `M'` on a set `A` inside the complement of the
curve, with respect to a sigma algebra which knows the curve and the mean `M`, such that `A` contains the disk with
radius `3ρ/2` without the curve, and such that near the curve `M'` behaves like the mean of the ray on its banks. -/
theorem disc_mean (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ)
    (hL : (cl q ρ N).ok b.U) (hz : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)) (o : Option ℝ)
    {C : Fld b.U → Curve}
    (hf : ∀ᵐ h ∂b.law, Follows hk hG F φ w i q ρ N o h (C h)) {M : Fld b.U → Fld b.U}
    (hM : LocalRecord b C (fun h => win (points b.U \ (C h).finiteTrace)) M) :
    ∃ (G : Iic (inferInstance : MeasurableSpace (Fld b.U))) (A : Fld b.U → Window) (M' : Fld b.U → Fld b.U),
      (readSigma b.law fun h => (C h, b.gauge.pin (M h))) ≤ G.1 ∧ SplitMean b b.law G.1 id A M' ∧
      (∀ h, points (A h) ⊆ points (win (points b.U \ (C h).finiteTrace))) ∧
      ∀ᵐ h ∂b.law, points (rayDisc q ρ) \ (C h).finiteTrace ⊆ points (A h) ∧
        ∀ g : PlaneField, Gd hk hG F φ w g → Gr F φ w g → Fits p.q p h (cl q ρ N) g →
          let e := ray F φ (sk w i) g
          let T := seedStop q ρ (sk w i) o e
          ∃ j : ℤ, ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
            (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ (C h).finiteTrace) →
            MapsTo f (halfDisk R) (points (A h)) → ∀ y ∈ Ioo (-R) R,
              Tendsto (fun x => hvalue (M' h) (f x) -
                  (e.mean (sd p.q) T (f x - sk w i) - φ * (sd p.q).σ - (cl q ρ N).sh.insertion p (f x) +
                    j * (sd p.q).r)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) :=
  PrintedP5A4Beside.beside hb hp hk hG hF φ w i q ρ N hL hz o hf hM
    ((walls hb hp hk hG hF φ w i q ρ N hL hz o hf).mono fun _ h => ⟨h.1, h.2.2.1⟩)
    (banks hb hp hk hG hF φ w i q ρ N hL hz o)

end PrintedP5A4Banks

/-- **The banks of a stopped ray.** For almost every background field, every plane field which fits it on the large
disk gives a ray with banks up to its stop, and there is an integer `j` such that along every chart of the stopped
curve the mean beside the curve differs from the mean of the ray on its banks, corrected by the start angle, the
insertion of the sheet and `j` full turns, by a quantity which tends to zero at the curve. -/
theorem seed_ray_banks (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ)
    (hL : (cl q ρ N).ok b.U) (hz : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)) (o : Option ℝ)
    {C : Fld b.U → Curve}
    (hf : ∀ᵐ h ∂b.law, Follows hk hG F φ w i q ρ N o h (C h)) {M : Fld b.U → Fld b.U}
    (hM : LocalRecord b C (fun h => win (points b.U \ (C h).finiteTrace)) M) :
    ∀ᵐ h ∂b.law, ∀ g : PlaneField, Gd hk hG F φ w g → Gr F φ w g → Fits p.q p h (cl q ρ N) g →
      let e := ray F φ (sk w i) g
      let T := seedStop q ρ (sk w i) o e
      e.hasBanks (sd p.q) T ∧ ∃ j : ℤ, ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
        (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ (C h).finiteTrace) →
        MapsTo f (halfDisk R) (points b.U \ (C h).finiteTrace) → ∀ y ∈ Ioo (-R) R,
          Tendsto (fun x => hvalue (M h) (f x) -
              (e.mean (sd p.q) T (f x - sk w i) - φ * (sd p.q).σ - (cl q ρ N).sh.insertion p (f x) +
                j * (sd p.q).r))
            (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  have hzρ : sk w i ∈ Metric.ball (ratC q) (ρ : ℝ) := by
    have h1 : sk w i ∈ points (ballWin (ratC q) (ρ : ℝ)) := hz
    rwa [N28_2Fin.points_ball] at h1
  have hρ : 0 < (ρ : ℝ) := Metric.pos_of_mem_ball hzρ
  have h2ρ : (ρ : ℝ) < ((2 * ρ : ℚ) : ℝ) := by push_cast; linarith
  -- the closed disk with radius `ρ` lies in the window of the background and in the disk with radius `3ρ/2`
  have hDU : Metric.closedBall (ratC q) (ρ : ℝ) ⊆ points b.U := fun x hx =>
    (hL.2 (Metric.closedBall_subset_closedBall h2ρ.le hx)).1
  have hDp : points (rayDisc q ρ) = Metric.ball (ratC q) (3 / 2 * (ρ : ℝ)) := N28_2Fin.points_ball _ _
  have hDD : Metric.closedBall (ratC q) (ρ : ℝ) ⊆ points (rayDisc q ρ) := by
    rw [hDp]
    exact Metric.closedBall_subset_ball (by linarith)
  have hwall := PrintedP5A4Banks.walls hb hp hk hG hF φ w i q ρ N hL hz o hf
  obtain ⟨G, A, M', hle, hS, hsub, hdisc⟩ :=
    PrintedP5A4Banks.disc_mean hb hp hk hG hF φ w i q ρ N hL hz o hf hM
  -- the complement of the curve is an allowed set whose wall is the curve
  have ha : ∀ᵐ h ∂b.law, b.allowed (win (points b.U \ (C h).finiteTrace)) ∧
      IsCompact (b.wall (win (points b.U \ (C h).finiteTrace))) ∧
      IsConnected (b.wall (win (points b.U \ (C h).finiteTrace))) := by
    filter_upwards [hwall] with h hh
    obtain ⟨h1, h2, h3, h4⟩ := hh
    rw [wall_win h1.isClosed (h3.trans hDU)]
    exact ⟨allowed_win h1 h2 h4, h1, h2⟩
  -- the two means agree at the banks of the curve
  have hbank := bank_against hb hp hk hM ha G hle hS hsub
  have hbanks := PrintedP5A4Banks.banks hb hp hk hG hF φ w i q ρ N hL hz o
  filter_upwards [hbank, hdisc, hwall, hbanks] with h hB hD hW hBk
  intro g hgd hgr hfit
  obtain ⟨hDA, hDg⟩ := hD
  have hD3 := hDg g hgd hgr hfit
  dsimp only at hD3 ⊢
  obtain ⟨j, hj⟩ := hD3
  refine ⟨hBk g hgd hfit, j, fun f R hc hon hmaps y hy => ?_⟩
  have hcl : IsClosed (C h).finiteTrace := hW.1.isClosed
  -- make the half disk small, so that its image lies in the disk with radius `3ρ/2`
  have hfy : f (y : ℂ) ∈ points (rayDisc q ρ) := hDD (hW.2.2.1 (hon y hy))
  obtain ⟨d, hd, hdr, hc', hmV⟩ := chart_zoom hc hy (rayDisc q ρ).isOpen hfy
  have hon' : ∀ t ∈ Ioo (-1 : ℝ) 1, (f ∘ zoom y d) (t : ℂ) ∈ (C h).finiteTrace := fun t ht => by
    rw [Function.comp_apply, zoom_real]
    exact hon _ (zoom_param hd hdr ht)
  have hwl : ∀ t ∈ Ioo (-1 : ℝ) 1,
      (f ∘ zoom y d) (t : ℂ) ∈ b.wall (win (points b.U \ (C h).finiteTrace)) := by
    rw [wall_win hcl (hW.2.2.1.trans hDU)]
    exact hon'
  have hmA : MapsTo (f ∘ zoom y d) (halfDisk 1) (points (A h)) := fun u hu =>
    hDA ⟨hmV hu, (hmaps (zoom_maps hd hdr hu)).2⟩
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have t1 := hj (f ∘ zoom y d) 1 hc' hon' hmA 0 h0
  have t2 := hB (f ∘ zoom y d) 1 hc' hwl hmA 0 h0
  have t3 := t1.sub t2
  rw [sub_zero] at t3
  refine tendsto_of_zoom hd (t3.congr fun u => ?_)
  dsimp only [Function.comp_apply]
  ring

end IGBlueprint.PrintedP5
