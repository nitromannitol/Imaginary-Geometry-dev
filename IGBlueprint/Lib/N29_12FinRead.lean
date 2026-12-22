import IGBlueprint.Lib.N29_12FinFlow
import IGBlueprint.Lib.N29_12FinArc
import IGBlueprint.RegularStarts

/-!
# Node 29.12: the maps of the travel discs

`ae_gr`: the Borel maps of `TravelDisk.graph` read the ordinary rays of the plane field.
`read_eq`: hence `TravelDisk.read` is, for a conic field and the good plane field of the disc, the
ordinary ray up to the exit of the disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {φ : ℝ} {w : ℂ} {p : Seed} {U : Window}

theorem around_ball (q z : ℂ) (ρ : ℝ) : around (ballWin q ρ) z = ballWin (q - z) ρ := by
  refine TopologicalSpace.Opens.ext (Set.ext fun v => ?_)
  show v ∈ points _ ↔ v ∈ points _
  rw [N25_1Fin.mem_around, points_ball, points_ball, Metric.mem_ball, Metric.mem_ball,
    dist_eq_norm, dist_eq_norm]
  congr! 2; ring

theorem disc_pr {q z : ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (h : ρ < ρ') (hz : z ∈ points (ballWin q ρ)) :
    Pr (around (ballWin q ρ) z) (around (ballWin q ρ') z) := by
  rw [around_ball, around_ball]
  refine ⟨?_, (disc_facts hρ).2.2, (disc_facts (hρ.trans h)).2.2, inside_disc h, ?_⟩
  · rw [points_ball] at hz ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rwa [show (0 : ℂ) - (q - z) = z - q by ring]
  · exact (inside_disc (show ρ' < ρ' + 1 by linarith)).1

/-- Maps which agree for a proper field agree for the plane field. -/
theorem ae_eq_plane (hk : flowing k) {V O W : Window} (hP : Pr V O) (hW : properData W fun _ => 0)
    (hOW : insideCompactly O W) {G G' : ModField O (sd k).r → Curve} (hG : Measurable G)
    (hG' : Measurable G')
    (h : ∀ᵐ x ∂exitJoint (sd k) (fun _ => 0) V W,
      G (reduceField (sd k).r (restrictField O x.2)) = x.1.exitPath V)
    (h' : ∀ᵐ x ∂exitJoint (sd k) (fun _ => 0) V W,
      G' (reduceField (sd k).r (restrictField O x.2)) = x.1.exitPath V) (z : ℂ) (c : ℝ) :
    ∀ᵐ g ∂plaw (sd k), G ((nf (sd k).r z c g).part O) = G' ((nf (sd k).r z c g).part O) := by
  have hr := N21_2.seed_r_pos (good hk)
  have hOW' : O ≤ W := subset_closure.trans hOW.2
  have hVW : exitWindow V W := ⟨hP.1, hP.2.1, hP.2.2.2.1.1, hP.2.2.2.1.2.trans hOW'⟩
  have hJ := (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hW).pres V hVW
  have hA : MeasurableSet {H : Fld O | G (reduceField (sd k).r H) = G' (reduceField (sd k).r H)} :=
    measurableSet_eq_fun (hG.comp (N22_1Fin.measurable_reduceField _))
      (hG'.comp (N22_1Fin.measurable_reduceField _))
  have h1 : ∀ᵐ H ∂(gffLaw W fun _ => 0).map (restrictField O),
      G (reduceField (sd k).r H) = G' (reduceField (sd k).r H) := by
    rw [← N22_1Fin.gff_map_eq hW hJ.1, Measure.map_map (N2_3R.measurable_restrictField hOW')
      measurable_snd]
    refine (ae_map_iff ((N2_3R.measurable_restrictField hOW').comp measurable_snd).aemeasurable hA).2 ?_
    filter_upwards [h, h'] with x h1 h2 using h1.trans h2.symm
  have h2 := (plane_ac hr hW.1 ⟨0, hP.2.2.2.1.2 (subset_closure hP.1)⟩ hOW.1 hOW.2).ae_le h1
  have h3 := ae_of_ae_map (N2_3R.measurable_restrictField le_top).aemeasurable h2
  have h4 := ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h3
  rw [← law_nf (good hk) z c] at h4
  exact ae_of_ae_map (measurable_nf _ _ _).aemeasurable h4

/-- The maps of the travel discs read the ordinary rays. -/
def Gr (F : WPField (sd k).r → PlaneRay) (φ : ℝ) (w : ℂ) (g : PlaneField) : Prop :=
  ∀ (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) →
    let d : TravelDisk := ⟨ratC q, ρ⟩
    sk w i ∈ points d.inside →
      d.graph k (sk w i) ((nf (sd k).r (sk w i) (φ * (sd k).σ) g).part (around d.collar (sk w i))) =
        (ray F φ (sk w i) g).exitPath (around d.inside (sk w i))

/-- The property which defines the map of a travel disc. -/
def Spc (k : ℝ) (V O W : Window) (G : ModField O (Seed.flow k 0 0).r → Curve) : Prop :=
  Measurable G ∧ ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) (fun _ => 0) V W,
    G (reduceField (Seed.flow k 0 0).r (restrictField O x.2)) = x.1.exitPath V

theorem spc_lg (hk : flowing k) (hG : PlaneGraph (sd k)) {V O W : Window} (hP : Pr V O)
    (hW : properData W fun _ => 0) (hOW : insideCompactly O W) : Spc k V O W (lg hk hG V O) :=
  ⟨measurable_lg hk hG V O, ae_exit_local hk hG hW hP hOW⟩

theorem spc_graph (hk : flowing k) (hG : PlaneGraph (sd k)) (d : TravelDisk) {z : ℂ}
    (hP : Pr (around d.inside z) (around d.collar z))
    (hW : properData (around d.outer z) fun _ => 0)
    (hO : insideCompactly (around d.collar z) (around d.outer z)) :
    Spc k (around d.inside z) (around d.collar z) (around d.outer z) (d.graph k z) :=
  Classical.epsilon_spec (p := Spc k (around d.inside z) (around d.collar z) (around d.outer z))
    ⟨_, spc_lg hk hG hP hW hO⟩

/-- The windows of a travel disc. -/
theorem travel_windows {d : TravelDisk} (hd : 0 < d.r) {z : ℂ} (hz : z ∈ points d.inside) :
    Pr (around d.inside z) (around d.collar z) ∧ properData (around d.outer z) (fun _ => 0) ∧
      insideCompactly (around d.collar z) (around d.outer z) := by
  refine ⟨disc_pr (q := d.z) hd (show d.r < 2 * d.r by linarith) hz, ?_, ?_⟩
  · have h1 : 0 < 3 * d.r := by linarith
    have h2 := disc_facts (q := d.z - z) h1
    show properData (around (ballWin d.z (3 * d.r)) z) _
    rw [around_ball]
    refine ⟨h2.1, h2.2.2, ?_, h2.2.1, fun _ _ => InnerProductSpace.harmonicAt_const 0⟩
    have h3 : z ∈ points (ballWin d.z d.r) := hz
    rw [points_ball, Metric.mem_ball, dist_eq_norm] at h3
    rw [points_ball, Metric.mem_ball, dist_eq_norm, show (0 : ℂ) - (d.z - z) = z - d.z by ring]
    linarith
  · show insideCompactly (around (ballWin d.z _) z) (around (ballWin d.z _) z)
    rw [around_ball, around_ball]
    exact inside_disc (by linarith)

theorem ae_gr (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (φ : ℝ)
    (w : ℂ) : ∀ᵐ g ∂plaw (sd k), Gr F φ w g := by
  unfold Gr
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ?_
  by_cases h : 0 < (ρ : ℝ) ∧ sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)
  swap
  · exact ae_of_all _ fun g h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨hρ, hz⟩ := h
  set d : TravelDisk := ⟨ratC q, ρ⟩ with hd
  obtain ⟨hP, hW, hO⟩ := travel_windows (d := d) hρ hz
  have hs := spc_graph hk hG d hP hW hO
  have hread := ae_read (good hk) hF (sk w i) (φ * (sd k).σ)
    (Q := fun x => lg hk hG (around d.inside (sk w i)) (around d.collar (sk w i))
      (x.2.part (around d.collar (sk w i))) = x.1.exitPath (around d.inside (sk w i)))
    (ae_lg hk hG hP)
  have h1 := ae_eq_plane hk hP hW hO hs.1 (measurable_lg hk hG _ _) hs.2
    (ae_exit_local hk hG hW hP hO) (sk w i) (φ * (sd k).σ)
  filter_upwards [h1, hread] with g g1 g2
  intro _ _ _
  exact g1.trans g2

/-- The label of the collar of a travel disc. -/
def cl (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ) : Lab := ⟨q, 2 * ρ, N⟩

theorem cl_win (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ) :
    (cl q ρ N).win = TravelDisk.collar ⟨ratC q, ρ⟩ := by
  show ballWin (ratC q) ((2 * ρ : ℚ) : ℝ) = ballWin (ratC q) (2 * (ρ : ℝ))
  push_cast; rfl

/-- **The regular reading is an ordinary ray up to its exit.** -/
theorem read_eq (hk : flowing p.q) {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ}
    (hv : φ * (sd p.q).σ = v) {h : Fld U} {q : ℚ × ℚ}
    {ρ : ℚ} {N : ℤ} (hρ : 0 < (ρ : ℝ)) {g : PlaneField} (hg : Fits p.q p h (cl q ρ N) g)
    (hgr : Gr F φ w g) {i : ℕ} (hz : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)) {l : Sheet}
    (hl : EqOn l.log (discSheet 0 (ratC q) N).log (points (TravelDisk.collar ⟨ratC q, ρ⟩))) :
    TravelDisk.read ⟨ratC q, ρ⟩ p (sk w i) v l h =
      ((ray F φ (sk w i) g).exitPath (around (TravelDisk.inside ⟨ratC q, ρ⟩) (sk w i))).map
        (translate (sk w i)) := by
  subst hv
  unfold TravelDisk.read
  rw [← hgr i q ρ hρ hz]
  have h1 : fieldCongr (sd p.q).r ((cl q ρ N).sh.field (cl q ρ N).win p h)
    (restrictField (cl q ρ N).win g) := hg
  rw [cl_win] at h1
  rw [part_eq hk (N := TravelDisk.collar ⟨ratC q, ρ⟩) (fun v hv => N25_1Fin.mem_around.1 hv),
    ← fc_move (fun v hv => N25_1Fin.mem_around.1 hv) h1]
  have h2 : l.field (TravelDisk.collar ⟨ratC q, ρ⟩) p h =
      (cl q ρ N).sh.field (TravelDisk.collar ⟨ratC q, ρ⟩) p h := field_eq hl p h
  dsimp only
  rw [h2]

end IGBlueprint.Lib.N29_12Fin
