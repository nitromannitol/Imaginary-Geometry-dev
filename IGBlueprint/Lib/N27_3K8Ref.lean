import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N27_5FinLRRead

/-!
# Node 27.3, piece K8: the local field and the stopped ray, compared with plane pairs

`RefAe`: a property of the pair (field on `O`, ray stopped at the exit from `V`) holds for almost every
plane pair with every turn. `upper`: then it holds for every ray sample, in the plane and in every proper
window. `lower`: in a proper window the converse is true. So all ray samples have equivalent local laws,
with the lift of the ray included.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_3K8

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

variable {p : Seed}

/-- The property `R` of a field on `O` and a stopped ray holds for almost every plane pair, with the turns
of the field and of the ray adapted to each other. -/
def RefAe (p : Seed) (V O : Window) (R : Fld O → PlaneRay → Prop) : Prop :=
  ∀ (M : PlanePair p → PlaneField) (n : PlanePair p → ℤ), StopData (entrance p) (fun _ => 0) M n →
    ∀ᵐ y ∂entrance p, ∀ l : ℤ, R (shift (restrictField O y.2.rep) (l * p.r))
      ((y.1.addIndex (idx M n y + l)).exitRay V)

theorem pres (hp : p.good) : PlanePrescription p (entrance p) := (isEntrance hp).2.1

section Proper

variable {m : ℂ → ℝ} {V O U : Window} {T : ℝ} {M₁ : PlanePair p → PlaneField}

/-- The integer between the proper field and the plane field is the turn of the stopped ray. -/
theorem gap_turn (S : Setup p (entrance p) m V O U T M₁) {M : PlanePair p → PlaneField}
    {n : PlanePair p → ℤ} (h0 : StopData (entrance p) (fun _ => 0) M n) :
    ∀ᵐ x ∂S.Q, ∃ l : ℤ, restrictField O x.2 = shift (restrictField O x.1.2.rep) (l * p.r) ∧
      lvl T M₁ x = idx M n x.1 + l := by
  have hOU : O ≤ U := subset_closure.trans S.hOU.2
  filter_upwards [lev_spec S.hp S.hJ S.hsnd S.hU S.hOU S.hO S.h0 h0,
    S.lvl_eq h0 (ae_of_all _ fun _ => S.hT0)] with x ⟨l, hl, hl', _⟩ h2
  refine ⟨l, N25_2.fld_ext fun φ => ?_, ?_⟩
  · have h3 := hl (asTest ⊤ φ) (by
      rw [show ((asTest ⊤ φ : TestC) : ℂ → ℝ) = φ from funext fun w => N4_7.asTest_apply le_top φ w]
      exact φ.tsupport_subset)
    rw [N2_3R.restrictField_apply hOU, N25_2Pin.shift_apply, N2_3R.restrictField_apply le_top]
    have e1 : toW U (asTest ⊤ φ : TestC) = asTest U φ := by
      unfold toW
      rw [show ((asTest ⊤ φ : TestC) : ℂ → ℝ) = φ from funext fun w => N4_7.asTest_apply le_top φ w]
    have e2 : mass (asTest ⊤ φ : TestC) = mass φ := by
      unfold mass
      rw [show ((asTest ⊤ φ : TestC) : ℂ → ℝ) = φ from funext fun w => N4_7.asTest_apply le_top φ w]
    rw [e1, e2] at h3
    rw [h3]; ring
  · rw [← h2, hl']
    unfold idx
    omega

theorem upper_Q (S : Setup p (entrance p) m V O U T M₁) {R : Fld O → PlaneRay → Prop}
    (hR : RefAe p V O R) : ∀ᵐ x ∂S.Q, R (restrictField O x.2) (ray V T M₁ x) := by
  obtain ⟨M, n, h0⟩ := exists_stopData S.hJ (N22_1Fin.stop_const (ν := entrance p) 0)
  filter_upwards [gap_turn S h0, S.ae_of_plane (hR M n h0)] with x ⟨l, h1, h2⟩ h3
  unfold ray
  rw [h1, h2]; exact h3 l

theorem restrict_dir (hOU : O ≤ U) {ψ : zsSub (U : Set ℂ)} (hψ : ∀ z ∈ points O, ψ.1 z = 1) (h : Fld U)
    (c : ℝ) : restrictField O (h + dirFld U ψ c) = shift (restrictField O h) c := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N2_3R.restrictField_apply hOU, N2_3R.restrictField_apply hOU]
  show h _ + dirFld U ψ _ _ = _
  rw [dirFld_apply]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show asTest U φ z * ψ.1 z = φ z
  rw [N4_7.asTest_apply hOU]
  by_cases hz : z ∈ points O
  · rw [hψ z hz, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), zero_mul]

theorem shift_shift {W : Window} (h : Fld W) (a b : ℝ) : shift (shift h a) b = shift h (a + b) :=
  N25_2.fld_ext fun φ => by simp only [N25_2Pin.shift_apply]; ring

theorem lower_Q (S : Setup p (entrance p) m V O U T M₁) {R : Fld O → PlaneRay → Prop}
    (hR : ∀ᵐ x ∂S.Q, R (restrictField O x.2) (ray V T M₁ x)) : RefAe p V O R := by
  intro M n h0
  have := S.prob
  have := S.hJ.1
  have hOU : O ≤ U := subset_closure.trans S.hOU.2
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau (U := U) S.hOU.1 S.hOU.2
  obtain ⟨hψ1, hψ2, hψ3, W, -, hW, hψ4⟩ := hψ
  let θ : zsSub (U : Set ℂ) := ⟨ψ, hψ1, hψ2, hψ3⟩
  have hθ : ∀ z ∈ points O, θ.1 z = 1 := fun z hz => hψ4 (hW (subset_closure hz))
  have h2 : ∀ᵐ x ∂S.Q, ∀ i : ℤ, R (shift (restrictField O x.2) (i * p.r))
      ((x.1.1.addIndex (lvl T M₁ x + i)).exitRay V) := by
    refine ae_all_iff.2 fun i => ?_
    have h3 := (paste_shift S.hp S.hJ S.hsnd S.hU S.hOU S.hO θ hθ i).ae_le hR
    have hm : Measurable (Prod.map (id : PlanePair p → PlanePair p)
        fun h : Fld U => h + dirFld U θ (i * p.r)) :=
      measurable_id.prodMap (N25_2.measurable_add_fld _)
    filter_upwards [ae_of_ae_map hm.aemeasurable h3,
      lev_shift S.hp S.hJ S.hsnd S.hU S.hOU S.hO S.h0 S.base θ hθ i] with x h4 h5
    have h6 : lvl T M₁ (x.1, x.2 + dirFld U θ (i * p.r)) = lvl T M₁ x + i := by
      unfold lvl; rw [h5]; ring
    rw [← h6, ← restrict_dir hOU hθ]; exact h4
  have h3 : ∀ᵐ x ∂S.Q, ∀ l : ℤ, R (shift (restrictField O x.1.2.rep) (l * p.r))
      ((x.1.1.addIndex (idx M n x.1 + l)).exitRay V) := by
    filter_upwards [h2, gap_turn S h0] with x x1 ⟨l₀, x2, x3⟩ l
    have h4 := x1 (l - l₀)
    rw [x2, x3, shift_shift] at h4
    have e1 : (l₀ : ℝ) * p.r + ((l - l₀ : ℤ) : ℝ) * p.r = l * p.r := by push_cast; ring
    have e2 : idx M n x.1 + l₀ + (l - l₀) = idx M n x.1 + l := by ring
    rwa [e1, e2] at h4
  have hg : ∀ᵐ y ∂S.Q.map Prod.fst, y.1 ∈ Good :=
    (ae_map_iff measurable_fst.aemeasurable (measurable_fst N22_1Fin.measurableSet_good)).2
      (S.ae_of_plane S.ae_good_plane)
  exact (paste_fst' S.hp S.hJ S.hsnd S.hU S.hOU S.hO).ae_le
    (ae_map_of_ae' measurable_fst S.std (stdAe_plane S.hp hg) (p := fun y => ∀ l : ℤ,
      R (shift (restrictField O y.2.rep) (l * p.r)) ((y.1.addIndex (idx M n y + l)).exitRay V)) h3)

end Proper

/-! ### Ray samples -/

theorem h22 : H22 := N22_1Fin.n22_1_of
theorem h21 : H21 := fun p hp => IGBlueprint.n21_2 p hp

/-- An observation window `V` (seen from `z`) inside the window `O` of the domain. -/
structure Ob (b : Background) (z : ℂ) (V O : Window) : Prop where
  mem : z ∈ points O
  zero : (0 : ℂ) ∈ points V
  conn : IsConnected (points V)
  inO : insideCompactly V (around O z)
  inU : insideCompactly O b.U

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U}
  {γ : Ω → Ray} {V O : Window}

/-- The field in `O`, seen from the seed `z`, with the constant of the angle. -/
def seen (b : Background) (p : Seed) (z : ℂ) (θ : ℝ) (O : Window) (h : Fld b.U) : Fld (around O z) :=
  restrictField (around O z) (moveField (around b.U z) z (θ * p.σ) h)

theorem Ob.exit (hO : Ob b z V O) : exitWindow V (around b.U z) :=
  ⟨hO.zero, hO.conn, hO.inO.1, hO.inO.2.trans (subset_closure.trans (N27_5FinLR.inside_around hO.inU z).2)⟩

theorem upper_proper (hp : p.good) {U : Window} {m : ℂ → ℝ} (h1 : Greenian U) (hU : U ≠ ⊤)
    (h2 : Harmonic (points U) m) (h3 : IsConnected (points U)) {h : Ω → Fld U}
    (hs : RaySample (.proper U m) p P z θ h γ) (hO : Ob (.proper U m) z V O)
    {R : Fld (around O z) → PlaneRay → Prop} (hR : RefAe p V (around O z) R) :
    ∀ᵐ x ∂P, R (seen (.proper U m) p z θ O (h x)) (Ray.stop (around U z) V (γ x)) := by
  obtain ⟨hz, -, hs⟩ := hs
  have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
  have hU' := N30_2Around.properData_around (θ * p.σ) h1 hU h3 h2 hz
  have hl := law_stop (exitLaws_of h22 hp hU') hs' hO.exit
  obtain ⟨T, M₁, S⟩ := exists_setup hp hU' hO.zero (N27_5FinLR.inside_around hO.inU z) hO.inO
  have h4 : ∀ᵐ y ∂S.law, R (restrictField (around O z) y.2) y.1 := S.ae_law (upper_Q S hR)
  rw [eq_exitJoint (uniqueExit p hp _ _ hU' V hO.exit) S.prescription, ← hl.2] at h4
  exact ae_of_ae_map hl.1 h4

theorem lower_proper (hp : p.good) {U : Window} {m : ℂ → ℝ} (h1 : Greenian U) (hU : U ≠ ⊤)
    (h2 : Harmonic (points U) m) (h3 : IsConnected (points U)) {h : Ω → Fld U}
    (hs : RaySample (.proper U m) p P z θ h γ) (hO : Ob (.proper U m) z V O)
    {R : Fld (around O z) → PlaneRay → Prop}
    (hRm : MeasurableSet {q : Fld (around O z) × PlaneRay | R q.1 q.2})
    (hR : ∀ᵐ x ∂P, R (seen (.proper U m) p z θ O (h x)) (Ray.stop (around U z) V (γ x))) :
    RefAe p V (around O z) R := by
  obtain ⟨hz, -, hs⟩ := hs
  have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
  have hU' := N30_2Around.properData_around (θ * p.σ) h1 hU h3 h2 hz
  have hl := law_stop (exitLaws_of h22 hp hU') hs' hO.exit
  obtain ⟨T, M₁, S⟩ := exists_setup hp hU' hO.zero (N27_5FinLR.inside_around hO.inU z) hO.inO
  refine lower_Q S (S.of_law (R := fun y => R (restrictField (around O z) y.2) y.1) ?_)
  rw [eq_exitJoint (uniqueExit p hp _ _ hU' V hO.exit) S.prescription, ← hl.2]
  have hm : Measurable fun y : ExitPair (around U z) => (restrictField (around O z) y.2, y.1) :=
    ((N25_2.measurable_restrictField (subset_closure.trans (N27_5FinLR.inside_around hO.inU z).2)).comp
      measurable_snd).prodMk measurable_fst
  exact (ae_map_iff hl.1 (hm hRm)).2 hR

/-- One plane ray with its aligned turn, read on `O`. -/
theorem plane_one (hp : p.good) {O : Window} {e : PlaneRay} {X : PlaneField} {i j : ℤ}
    {R : Fld O → PlaneRay → Prop} (x1 : ∀ l : ℤ, R (shift (restrictField O (reduceField p.r X).rep) (l * p.r))
      ((e.addIndex (j + l)).exitRay V))
    (x2 : ∀ i m : ℤ, (e.addIndex i).aligned p (shift (reduceField p.r X).rep (m * p.r)) → i = j + m)
    (x3 : Full e) (x4 : (e.addIndex i).aligned p X) (hV0 : (0 : ℂ) ∈ points V)
    (hV : IsCompact (closure (points V))) :
    R (restrictField O X) (Ray.stop ⊤ V (e.addIndex i).sequence) := by
  obtain ⟨m, hm⟩ := exists_turn_rep (r_pos hp) X
  have h5 : i = j + m := x2 i m (by rw [← hm]; exact x4)
  have h6 : restrictField O X = shift (restrictField O (reduceField p.r X).rep) (m * p.r) := by
    refine N25_2.fld_ext fun φ => ?_
    have h7 := congrArg (fun g : PlaneField => g (asTest ⊤ φ)) hm
    simp only [N25_2Pin.shift_apply] at h7
    rw [N25_2Pin.shift_apply, N2_3R.restrictField_apply le_top, N2_3R.restrictField_apply le_top, h7]
    congr 2
    unfold mass
    exact integral_congr_ae (ae_of_all _ fun w => N4_7.asTest_apply le_top φ w)
  have h7 := stop_plane x3 i 0 hV0 hV
  rw [addIndex_zero', add_zero] at h7
  rw [h6, h7, h5]
  exact x1 m

theorem upper_plane (hp : p.good) {h : Ω → PlaneField}
    (hs : RaySample (.plane p.r) p P z θ h γ) (hO : Ob (.plane p.r) z V O)
    {R : Fld (around O z) → PlaneRay → Prop} (hR : RefAe p V (around O z) R) :
    ∀ᵐ x ∂P, R (seen (.plane p.r) p z θ O (h x)) (Ray.stop (around ⊤ z) V (γ x)) := by
  obtain ⟨hz, -, hs⟩ := hs
  obtain ⟨e, he, hal⟩ := (ite_eq_left rfl ▸ hs : ∃ e : Ω → PlaneRay, _)
  obtain ⟨M, n, h0⟩ := exists_stopData (pres hp) (N22_1Fin.stop_const (ν := entrance p) 0)
  have h1 := hR M n h0
  have h2 := align_idx hp (pres hp) h0
  have h3 := (entLaws_of h21 hp).full
  rw [← he.2] at h1 h2 h3
  unfold seen
  rw [show around (Background.plane p.r).U z = ⊤ from around_top rfl z, around_top rfl z]
  filter_upwards [ae_of_ae_map he.1 h1, ae_of_ae_map he.1 h2, ae_of_ae_map he.1 h3, hal]
    with x x1 x2 x3 ⟨i, x4, x5⟩
  rw [x5]
  exact plane_one hp x1 x2 x3 x4 hO.zero hO.inO.1

/-- **The local law of a ray sample is dominated by the plane pairs.** -/
theorem upper (hp : p.good) (hb : b.fits p) (hs : RaySample b p P z θ h γ) (hO : Ob b z V O)
    {R : Fld (around O z) → PlaneRay → Prop} (hR : RefAe p V (around O z) R) :
    ∀ᵐ x ∂P, R (seen b p z θ O (h x)) (Ray.stop (around b.U z) V (γ x)) := by
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · exact upper_proper hp h1 hU h2 h3 hs hO hR
  · exact upper_plane hp hs hO hR

end IGBlueprint.Lib.N27_3K8
