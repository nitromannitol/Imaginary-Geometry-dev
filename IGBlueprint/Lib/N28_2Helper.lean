import IGBlueprint.Lib.N28_2Defs
import IGBlueprint.Lib.N28_2SeenShift
import IGBlueprint.Lib.N27_5Link
import IGBlueprint.Lib.N27_5ExitPullAC
import IGBlueprint.Lib.N27_5ExitMarginal
import IGBlueprint.Lib.N27_5ExitLocal
import IGBlueprint.Lib.N27_5Travel
import IGBlueprint.Lib.N27_5TravelLight
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N27_4_ShiftLaw
import IGBlueprint.Lib.N27_1_RegularPairs
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.PlaneFieldChartCore

/-! A test for the ordinary helpers of node 28.2 which almost every helper passes. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 IGBlueprint.Lib.N27_5

/-- The field of a helper sample, in the coordinates of its disk. -/
def helperField (V : Window) (z : ℂ) (y : MaxPair (around V z)) : Fld V :=
  moveField V (-z) 0 y.2

/-- The helper records itself on every rational disk which avoids its start. -/
def HelperRecords (R : N27_5.Test) {V : Window} (H : Fld V) (z : ℂ) (b : Passage) : Prop :=
  ∀ A : Window, QBall A → closure (points A) ⊆ points V → z ∉ closure (points A) →
    ∀ s, b.fresh s → b.pos s ∈ points A →
      ∃ r t : ℚ, (r : ℝ) < s ∧ s < t ∧ Icc (r : ℝ) t ⊆ b.I ∧
        ContinuousOn b.pos (Icc (r : ℝ) t) ∧ MapsTo b.pos (Icc (r : ℝ) t) (points A) ∧ InjOn b.pos (Icc (r : ℝ) t) ∧
        AreaHit R (restrictField A H) (b.piece r t)

/-- A recorded curve keeps its subarcs recorded on every larger rational disk. -/
def HelperTrims (R : N27_5.Test) {V : Window} (H : Fld V) : Prop :=
  ∀ A E : Window, QBall A → QBall E → insideCompactly E V → insideCompactly A E →
    ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere A →
      AreaHit R (restrictField A H) K → ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
        AreaHit R (restrictField E H) (K.part u v)

def helperTest (R : N27_5.Test) (k : ℝ) : HelperTest := fun V z θ =>
  {y | Disk V → z ∈ points V →
    HelperRecords R (helperField V z y) z (Passage.ray V z y.1 k θ) ∧
      HelperTrims R (helperField V z y)}

/-- The disk with rational centre and radius. -/
def qwin (t : ℚ × ℚ × ℚ) : Window :=
  win (Metric.ball (⟨t.1, t.2.1⟩ : ℂ) (t.2.2 : ℝ))

theorem qball_eq {A : Window} (h : QBall A) : ∃ t : ℚ × ℚ × ℚ, A = qwin t := by
  obtain ⟨u, v, r, -, hA⟩ := h
  refine ⟨(u, v, r), TopologicalSpace.Opens.ext ?_⟩
  have h2 : points (qwin (u, v, r)) = Metric.ball (⟨u, v⟩ : ℂ) (r : ℝ) := isOpen_ball.interior_eq
  exact hA.trans h2.symm

theorem qball_disk {A : Window} (h : QBall A) : Disk A := by
  obtain ⟨u, v, r, hr, hA⟩ := h
  exact ⟨⟨u, v⟩, r, by exact_mod_cast hr, hA⟩

theorem helper_law {k : ℝ} (hk : flowing k) {V : Window} (hV : Disk V) {z : ℂ}
    (hz : z ∈ points V) (c : ℝ) :
    (Seed.flow k 0 0).good ∧ properData (around V z) (fun _ => c) ∧
      IsProbabilityMeasure (maximal (.flow k 0 0) (around V z) (fun _ => c)) ∧
      (maximal (.flow k 0 0) (around V z) (fun _ => c)).map Prod.snd =
        gffLaw (around V z) (fun _ => c) := by
  have hp : (Seed.flow k 0 0).good := ⟨hk.1, by
    show -2 < 2 - k + fullTurn * 0 / lam k
    rw [mul_zero, zero_div]
    linarith [hk.2]⟩
  obtain ⟨htop, hadm, hconn⟩ := disk_facts hV
  have hG : Greenian V := ⟨⟨z, hz⟩, hadm⟩
  have hdata : properData (around V z) (fun _ => c) := by
    simpa only [zero_add] using
      N30_2Around.properData_around (m := fun _ => (0 : ℝ)) (z := z) c hG htop hconn
        (fun x _ => InnerProductSpace.harmonicAt_const 0) hz
  obtain ⟨hex, hprob, -, -⟩ := maximal_exit_law hp hdata
  refine ⟨hp, hdata, hprob, ?_⟩
  obtain ⟨hloc, hexh, hmax, -⟩ := n22_1 (Seed.flow k 0 0) (around V z) (fun _ => c) hp hdata
  have hM : Maximal (.flow k 0 0) (around V z) (fun _ => c) (exhauster (around V z))
      (maximal (.flow k 0 0) (around V z) (fun _ => c)) :=
    Classical.epsilon_spec (hmax _ hex).exists
  have hspec : ExitPrescription (.flow k 0 0) (fun _ => c) (exhauster (around V z) 0)
      (exitJoint (.flow k 0 0) (fun _ => c) (exhauster (around V z) 0) (around V z)) :=
    Classical.epsilon_spec (hloc _ (hex.1 0).1).1.exists
  have h2 := (hM.2.2 0)
  have h3 := proper_field_marginal (m := fun _ => c)
    ((continuousOn_const (c := c)).locallyIntegrableOn (around V z).isOpen.measurableSet)
    (disk_facts (disk_around hV z)).2.1 hspec.1
  rw [← h3, ← h2.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h2.1]
  rfl

theorem helper_maps {V : Window} {z : ℂ} :
    MapsTo (fun w : ℂ => w + -z) (points V) (points (around V z)) := fun w hw =>
  points_around_iff.2 (by rwa [neg_add_cancel_right])

theorem measurable_helperField (V : Window) (z : ℂ) : Measurable (helperField V z) :=
  (N25_1.measurable_moveField (-z) 0 helper_maps).comp measurable_snd

theorem measurable_shift_window (W : Window) (c : ℝ) : Measurable (fun h : Fld W => shift h c) :=
  N25_2.measurable_add_fld _

/-- The field of a helper is a free field on its disk. -/
theorem helper_field_law {k : ℝ} (hk : flowing k) {V : Window} (hV : Disk V) {z : ℂ}
    (hz : z ∈ points V) (c : ℝ) :
    (maximal (.flow k 0 0) (around V z) (fun _ => c)).map (helperField V z) =
      gffLaw V (fun _ => c) := by
  have hW : Disk (around V z) := disk_around hV z
  have hGV : Greenian V := ⟨⟨z, hz⟩, (disk_facts hV).2.1⟩
  have hGW : Greenian (around V z) :=
    ⟨⟨0, points_around_iff.2 (by rwa [zero_add])⟩, (disk_facts hW).2.1⟩
  have hm2 : MapsTo (fun w : ℂ => w + z) (points (around V z)) (points V) :=
    fun w hw => points_around_iff.1 hw
  have hT : Measurable (moveField (U := around V z) V (-z) 0) :=
    N25_1.measurable_moveField (-z) 0 helper_maps
  have h0 : (gffLaw (around V z) fun _ => 0).map (moveField V (-z) 0) = gffLaw V fun _ => 0 := by
    rw [← gffLaw_moveField hV z, Measure.map_map hT (N25_1.measurable_moveField z 0 hm2)]
    have hid : (moveField (U := around V z) V (-z) 0) ∘
        (moveField (U := V) (around V z) z 0) = id := by
      funext h
      have := N25_1.moveField_inv (U := V) (V := around V z) z 0 hm2 helper_maps h
      simpa using this
    rw [hid, Measure.map_id]
  have hs : (gffLaw (around V z) fun _ => c) =
      (gffLaw (around V z) fun _ => 0).map (fun h => shift h c) := by
    rw [N27_4.shifted_gff hGW (m := fun _ => 0)
      (fun x _ => InnerProductSpace.harmonicAt_const 0) c]
    simp only [zero_add]
  have hcomp : helperField V z = moveField (U := around V z) V (-z) 0 ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map hT measurable_snd, (helper_law hk hV hz c).2.2.2, hs,
    Measure.map_map hT (measurable_shift_window _ c)]
  have hc : (moveField (U := around V z) V (-z) 0) ∘ (fun h => shift h c) =
      (fun h => shift h c) ∘ moveField V (-z) 0 := by
    funext h
    exact N21_2.pullAdd_shift_window (differentiable_id.add_const (-z)).differentiableOn
      (add_left_injective (-z)).injOn helper_maps continuousOn_const h c
  rw [hc, ← Measure.map_map (measurable_shift_window _ c) hT, h0,
    N27_4.shifted_gff hGV (m := fun _ => 0) (fun x _ => InnerProductSpace.harmonicAt_const 0) c]
  simp only [zero_add]

/-- The shifted translate is the translate, shifted. -/
theorem helper_shifted {V : Window} {z : ℂ} (c : ℝ) (y : MaxPair (around V z)) :
    moveField V (-z) (-c) y.2 = shift (helperField V z y) (-c) := by
  have h := PlaneTurn.pullAdd_shift (f := fun w : ℂ => w + -z) (V := V) (U := around V z)
    (differentiable_id.add_const (-z)).differentiableOn (add_left_injective (-z)).injOn
    helper_maps (g := fun _ => (0 : ℝ)) (g' := fun _ => -c) continuousOn_const 0 c
    (fun w _ => by simp) y.2
  rw [N21_2.shift_zero_window, zero_sub] at h
  exact h

theorem helper_records_at {k : ℝ} (hk : flowing k) {R : N27_5.Test} (hr : Sites k R)
    (hs : ShortHelpers k) {V : Window} (hV : Disk V) {z : ℂ} (hz : z ∈ points V) (θ : ℝ)
    {A : Window} (hA : Disk A) (hcl : closure (points A) ⊆ points V)
    (hzA : z ∉ closure (points A)) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around V z) (fun _ => θ * chi k),
      ∀ s, (Passage.ray V z y.1 k θ).fresh s → (Passage.ray V z y.1 k θ).pos s ∈ points A →
        ∃ r t : ℚ, (r : ℝ) < s ∧ s < t ∧ Icc (r : ℝ) t ⊆ (Passage.ray V z y.1 k θ).I ∧
          ContinuousOn (Passage.ray V z y.1 k θ).pos (Icc (r : ℝ) t) ∧
          MapsTo (Passage.ray V z y.1 k θ).pos (Icc (r : ℝ) t) (points A) ∧
          InjOn (Passage.ray V z y.1 k θ).pos (Icc (r : ℝ) t) ∧
          AreaHit R (restrictField A (helperField V z y)) ((Passage.ray V z y.1 k θ).piece r t) := by
  obtain ⟨hp, hdata, hprob, -⟩ := helper_law hk hV hz (θ * chi k)
  set P := maximal (.flow k 0 0) (around V z) (fun _ => θ * chi k) with hP
  obtain ⟨htop, hadm, hconn⟩ := disk_facts hV
  have hG : Greenian V := ⟨⟨z, hz⟩, hadm⟩
  -- a larger disk which still avoids the start
  obtain ⟨c, ρ, hρ, hAb⟩ := hA
  have hclA : closure (points A) = closedBall c ρ := by rw [hAb, closure_ball c hρ.ne']
  have hopen : IsOpen (points V \ {z}) := V.isOpen.sdiff isClosed_singleton
  have hsubA : closedBall c ρ ⊆ points V \ {z} := by
    intro w hw
    rw [← hclA] at hw
    exact ⟨hcl hw, fun h => hzA (by rw [mem_singleton_iff] at h; exact h ▸ hw)⟩
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c ρ).exists_cthickening_subset_open hopen hsubA
  rw [cthickening_closedBall hδ.le hρ.le] at hsub
  set σ := ρ + δ / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  set O : Window := win (ball c σ) with hO
  have hOp : points O = ball c σ := isOpen_ball.interior_eq
  have hOcl : closure (points O) = closedBall c σ := by rw [hOp, closure_ball c hσ0.ne']
  have hAO : insideCompactly A O := by
    refine ⟨hclA ▸ isCompact_closedBall c ρ, ?_⟩
    rw [hclA, hOp]
    exact closedBall_subset_ball (by linarith)
  have hOV : O ≤ V := fun w hw => by
    have hw' : w ∈ ball c σ := by rw [← hOp]; exact hw
    exact (hsub (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)) hw')).1
  have hfar : δ + ρ < dist z c := by
    by_contra h
    exact (hsub (mem_closedBall.2 (not_lt.1 h))).2 rfl
  have hcz : c - z ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    rw [h, dist_self] at hfar
    linarith
  have hslit : ∀ w ∈ points O, (w - z) / (c - z) ∈ Complex.slitPlane := by
    intro w hw
    rw [hOp, mem_ball, dist_eq_norm] at hw
    have h1 : (w - z) / (c - z) = 1 + (w - c) / (c - z) := by
      field_simp
      ring
    rw [h1]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 hcz), ← dist_eq_norm c z, dist_comm]
    linarith
  set L : ℂ → ℂ := fun w => Complex.log ((w - z) / (c - z)) + Complex.log (c - z) with hL
  have hLd : DifferentiableOn ℂ L (points O) := by
    intro w hw
    exact ((((differentiableAt_id.sub_const z).div_const (c - z)).clog
      (hslit w hw)).add_const _).differentiableWithinAt
  have hLe : ∀ w ∈ points O, Complex.exp (L w) = w - z := by
    intro w hw
    have h1 := Complex.slitPlane_ne_zero (hslit w hw)
    simp only [hL, Complex.exp_add, Complex.exp_log h1, Complex.exp_log hcz]
    exact div_mul_cancel₀ _ hcz
  set h : MaxPair (around V z) → Fld V := fun y => moveField V (-z) (-(θ * chi k)) y.2 with hh
  have hfield : Measurable h :=
    (N25_1.measurable_moveField (-z) (-(θ * chi k)) helper_maps).comp measurable_snd
  have hlaw : P.map h = gffLaw V (fun _ => 0) := by
    have e : h = (fun x => shift x (-(θ * chi k))) ∘ helperField V z :=
      funext fun y => helper_shifted (θ * chi k) y
    rw [e, ← Measure.map_map (measurable_shift_window _ _) (measurable_helperField V z), hP,
      helper_field_law hk hV hz,
      N27_4.shifted_gff hG (m := fun _ => θ * chi k)
        (fun x _ => InnerProductSpace.harmonicAt_const _)]
    simp only [add_neg_cancel]
  have hm2 : MapsTo (fun w : ℂ => w + - -z) (points (around V z)) (points V) := fun w hw => by
    rw [neg_neg]; exact points_around_iff.1 hw
  have hback : ∀ y : MaxPair (around V z), moveField (around V z) z (θ * chi k) (h y) = y.2 := by
    intro y
    have := N25_1.moveField_inv (U := around V z) (V := V) (-z) (-(θ * chi k)) helper_maps hm2 y.2
    simpa only [neg_neg] using this
  have hfits : (Background.proper V fun _ => 0).fits (.flow k 0 0) :=
    ⟨Or.inl ⟨hG, htop, fun x _ => InnerProductSpace.harmonicAt_const 0, rfl⟩, hconn,
      fun e => absurd e htop⟩
  have hsample : RaySample (Background.proper V fun _ => 0) (.flow k 0 0) P z θ h Prod.fst := by
    refine ⟨hz, measurable_fst.aemeasurable, ?_⟩
    dsimp only
    split_ifs with h'
    · exact absurd h' htop
    show HasLawOn P (fun x => (x.1, moveField (around V z) z (θ * chi k) (h x)))
      (maximal (.flow k 0 0) (around V z) (fun _ => 0 + θ * chi k))
    have e : (fun x : MaxPair (around V z) =>
        (x.1, moveField (around V z) z (θ * chi k) (h x))) = id :=
      funext fun x => by rw [hback x]; rfl
    rw [e]
    simp only [zero_add]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hbg : HasLawOn P h (Background.proper V fun _ => 0).law := by
    refine ⟨hfield.aemeasurable, ?_⟩
    unfold Background.law
    split_ifs with h'
    · exact absurd h' htop
    · exact hlaw
  set sheet : ℤ → Sheet := fun n => ⟨z, fun w => L w + n * (2 * π * Complex.I)⟩ with hsheet
  have hover : ∀ n, (sheet n).«over» O := fun n =>
    ⟨hLd.add_const _, fun w hw => by
      show Complex.exp (L w + n * (2 * π * Complex.I)) = w - z
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hLe w hw]⟩
  have hsig : ∀ n : ℤ, ∀ᵐ y ∂P, ∀ s, (Passage.ray V z y.1 k θ).fresh s →
      (Passage.ray V z y.1 k θ).pos s ∈ points A →
      (sheet n).marked V y.1 s 0 →
      N27_5.Visible R (restrictField A ((sheet n).field O (.flow k 0 0) (h y)))
        (Passage.ray V z y.1 k θ) s := by
    intro n
    have hsigA := signals hk hr hs P hprob O
      ⟨Background.proper V fun _ => 0, .flow k 0 0, sheet n, θ, h, Prod.fst⟩
      ⟨hp, rfl, hfits, hbg, hsample, hOV, hover n⟩ A ⟨c, ρ, hρ, hAb⟩ hAO
    filter_upwards [hsigA] with y hy s hf hpA hm
    exact hy 0 s hf hpA hm
  have hexh := (maximal_exit_law hp hdata).1
  have hreg : ∀ᵐ y ∂P, N27_1.Q025.Items.Transfer.regular V z y.1 := by
    have h1 := N27_1.Q025.Items.Versions.proper_goodRay hp
      (show (Seed.flow k 0 0).q < 4 from hk.2) hdata hexh
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with y hy
    exact N27_1.Q025.Items.Versions.regular_of_goodRay hexh hy
  filter_upwards [ae_all_iff.2 hsig, hreg] with y hy hry s hf hpA
  have hsI : s ∈ {t | Ray.live (around V z) y.1 t} := hf.2.1.1
  have hexp : Complex.exp (Ray.logPath (around V z) y.1 s) =
      (Ray.atClock (around V z) y.1 s).η s :=
    hry.2.2.2.2.2.2.2.2.2.2 s hsI
  have hpos : (Passage.ray V z y.1 k θ).pos s = Ray.atPoint V z y.1 s := by
    show Complex.exp (deck 0 (Ray.logPath (around V z) y.1 s)) + z =
      (Ray.atClock (around V z) y.1 s).η s + z
    rw [show deck 0 (Ray.logPath (around V z) y.1 s) = Ray.logPath (around V z) y.1 s by
      simp [deck], hexp]
  have hwO : Ray.atPoint V z y.1 s ∈ points O := by
    rw [← hpos]
    exact hAO.2 (subset_closure hpA)
  have hex : Complex.exp (Ray.logPath (around V z) y.1 s) =
      Complex.exp (L (Ray.atPoint V z y.1 s)) := by
    rw [hLe _ hwO, hexp]
    show _ = (Ray.atClock (around V z) y.1 s).η s + z - z
    rw [add_sub_cancel_right]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hex
  have hmk : (sheet n).marked V y.1 s 0 := by
    show L (Ray.atPoint V z y.1 s) + n * (2 * π * Complex.I) =
      deck 0 (Ray.logPath (around V z) y.1 s)
    rw [show deck 0 (Ray.logPath (around V z) y.1 s) = Ray.logPath (around V z) y.1 s by
      simp [deck], ← hn]
  obtain ⟨r, t, hrs, hst, hI, hmap, hinj, hvol⟩ := hy n s hf hpA hmk
  have hcont : ContinuousOn (Passage.ray V z y.1 k θ).pos (Icc (r : ℝ) t) := by
    have hv : ContinuousOn (Ray.logPath (around V z) y.1)
        {t | Ray.live (around V z) y.1 t} := hry.2.2.2.2.2.2.2.1
    have e : (Passage.ray V z y.1 k θ).pos =
        fun t => Complex.exp (Ray.logPath (around V z) y.1 t) + z := by
      funext q
      show Complex.exp (deck 0 (Ray.logPath (around V z) y.1 q)) + z = _
      simp [deck]
    rw [e]
    exact ((Complex.continuous_exp.comp_continuousOn hv).add continuousOn_const).mono hI
  refine ⟨r, t, hrs, hst, hI, hcont, hmap, hinj, ?_⟩
  have hAleO : A ≤ O := fun w hw => hAO.2 (subset_closure hw)
  have hfieldA : restrictField A ((sheet n).field O (.flow k 0 0) (h y)) =
      restrictField A (h y) := by
    rw [restrict_sheet (sheet n) (.flow k 0 0) (hover n) hOV hAleO]
    have hA0 : (Seed.flow k 0 0).A = 0 := (N24_3.ordinary_flow_coefficients hk.1).1
    have hb0 : (Seed.flow k 0 0).b = 0 := rfl
    have hins : (sheet n).insertion (.flow k 0 0) = fun _ => 0 := by
      funext w
      simp [Sheet.insertion, hA0, hb0]
    unfold Sheet.field
    rw [hins, N25_2.regular_zero, add_zero]
  have hoff : -(Passage.ray V z y.1 k θ).offset = θ * chi k := by
    show -(-θ * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r) = θ * chi k
    have e : (Seed.flow k 0 0).σ = chi k := rfl
    rw [e]
    push_cast
    ring
  have hshift : shift (restrictField A ((sheet n).field O (.flow k 0 0) (h y)))
      (-(Passage.ray V z y.1 k θ).offset) = restrictField A (helperField V z y) := by
    have hAV : A ≤ V := hAleO.trans hOV
    rw [hfieldA, hoff, show h y = shift (helperField V z y) (-(θ * chi k)) from
      helper_shifted (θ * chi k) y, restrictField_shift_le hAV, N21_2.shift_shift_window,
      neg_add_cancel, N21_2.shift_zero_window]
  rw [hshift] at hvol
  exact hvol

theorem helper_records {k : ℝ} (hk : flowing k) {R : N27_5.Test} (hr : Sites k R) (hs : ShortHelpers k)
    {V : Window} (hV : Disk V) {z : ℂ} (hz : z ∈ points V) (θ : ℝ) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around V z) (fun _ => θ * chi k),
      HelperRecords R (helperField V z y) z (Passage.ray V z y.1 k θ) := by
  have h : ∀ t : ℚ × ℚ × ℚ, ∀ᵐ y ∂maximal (.flow k 0 0) (around V z) (fun _ => θ * chi k),
      Disk (qwin t) → closure (points (qwin t)) ⊆ points V → z ∉ closure (points (qwin t)) →
      ∀ s, (Passage.ray V z y.1 k θ).fresh s →
        (Passage.ray V z y.1 k θ).pos s ∈ points (qwin t) →
        ∃ r u : ℚ, (r : ℝ) < s ∧ s < u ∧ Icc (r : ℝ) u ⊆ (Passage.ray V z y.1 k θ).I ∧
          ContinuousOn (Passage.ray V z y.1 k θ).pos (Icc (r : ℝ) u) ∧
          MapsTo (Passage.ray V z y.1 k θ).pos (Icc (r : ℝ) u) (points (qwin t)) ∧
          InjOn (Passage.ray V z y.1 k θ).pos (Icc (r : ℝ) u) ∧
          AreaHit R (restrictField (qwin t) (helperField V z y))
            ((Passage.ray V z y.1 k θ).piece r u) := by
    intro t
    by_cases hq : Disk (qwin t) ∧ closure (points (qwin t)) ⊆ points V ∧
        z ∉ closure (points (qwin t))
    · filter_upwards [helper_records_at hk hr hs hV hz θ hq.1 hq.2.1 hq.2.2] with y hy _ _ _
      exact hy
    · exact Eventually.of_forall fun y h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq
  filter_upwards [ae_all_iff.2 h] with y hy A hA h1 h2
  have hd := qball_disk hA
  obtain ⟨t, rfl⟩ := qball_eq hA
  exact hy t hd h1 h2

theorem helper_trims_at {k : ℝ} (hk : flowing k) {R : N27_5.Test} (hr : Sites k R)
    {V : Window} (hV : Disk V) {z : ℂ} (hz : z ∈ points V) (c : ℝ)
    {A E : Window} (hA : Disk A) (hE : Disk E) (hEV : insideCompactly E V)
    (hAE : insideCompactly A E) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around V z) (fun _ => c),
      ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere A →
        AreaHit R (restrictField A (helperField V z y)) K → ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
          AreaHit R (restrictField E (helperField V z y)) (K.part u v) := by
  obtain ⟨D1, hD1, hE1, h1V⟩ := buffer_disk hE hEV
  obtain ⟨D2, hD2, h12, h2V⟩ := buffer_disk hD1 h1V
  have hE2 : insideCompactly E D2 := ⟨hE1.1, hE1.2.trans (subset_closure.trans h12.2)⟩
  have hEV' : E ≤ V := fun w hw => hEV.2 (subset_closure hw)
  have hAE' : A ≤ E := fun w hw => hAE.2 (subset_closure hw)
  have hne : (points D1).Nonempty := by
    obtain ⟨c1, r1, hr1, hb1⟩ := hD1
    exact ⟨c1, by rw [hb1]; exact mem_ball_self hr1⟩
  have hac : (gffLaw V fun _ => c).map (restrictField (U := V) E) ≪
      (gffLaw D2 fun _ => 0).map (restrictField (U := D2) E) := by
    have h := exit_pull_ac (N := V) (E := E) (E'' := D1) (E' := D2) (m := fun _ => c)
      (β := fun _ => 0) (g := id) (disk_facts hV).2.1
      (fun x _ => InnerProductSpace.harmonicAt_const _) hne hE1 h12 (disk_facts hD2).2.1
      differentiableOn_id (injOn_id _) (fun w hw => h2V.2 (subset_closure hw))
      (fun x _ => InnerProductSpace.harmonicAt_const _)
    have e : pullAdd (U := V) E id (fun _ => 0) = restrictField (U := V) E :=
      funext fun x => N21_2.pullAdd_id_restrict hEV' x
    rwa [e] at h
  have hres : Measurable (restrictField (U := V) E) := measurable_restrict_window hEV'
  have hfield := measurable_helperField V z
  have hlaw : (maximal (.flow k 0 0) (around V z) (fun _ => c)).map
      (restrictField E ∘ helperField V z) ≪
      (gffLaw D2 fun _ => 0).map (restrictField (U := D2) E) := by
    rw [← Measure.map_map hres hfield, helper_field_law hk hV hz]
    exact hac
  have hlift : Lift (points E) id (fun _ => 0) :=
    ⟨continuousOn_const, fun w _ => ⟨by simp, by simp [cis]⟩⟩
  have htr := exit_ac_travel (travelLight hk hr) (A := A) (D := E) (D' := D2) (B := E)
    hA hE hD2 hE2 (disk_facts hD2).2.1 hAE (f := id) (α := fun _ => 0)
    differentiableOn_id (injOn_id _) (mapsTo_id _) hlift hlaw
  filter_upwards [ae_of_ae_map (hres.comp hfield).aemeasurable htr] with y hy K hS hN hK hhit
    u v hu huv hv
  have hcoord : coordField A id (fun _ => 0) (chi k) (restrictField E (helperField V z y)) =
      restrictField A (helperField V z y) := by
    unfold coordField
    simp only [mul_zero]
    rw [N21_2.pullAdd_id_restrict hAE', N21_2.restrictField_trans hAE' hEV']
  have h := hy K hS hN hK (by
    show AreaHit R (coordField A id (fun _ => 0) (chi k) (restrictField E (helperField V z y))) K
    rw [hcoord]
    exact hhit) u v hu huv hv
  rwa [exit_atInfinity_id] at h

theorem helper_trims {k : ℝ} (hk : flowing k) {R : N27_5.Test} (hr : Sites k R)
    {V : Window} (hV : Disk V) {z : ℂ} (hz : z ∈ points V) (c : ℝ) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around V z) (fun _ => c),
      HelperTrims R (helperField V z y) := by
  have h : ∀ t : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ),
      ∀ᵐ y ∂maximal (.flow k 0 0) (around V z) (fun _ => c),
        Disk (qwin t.1) → Disk (qwin t.2) → insideCompactly (qwin t.2) V →
        insideCompactly (qwin t.1) (qwin t.2) →
        ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere (qwin t.1) →
          AreaHit R (restrictField (qwin t.1) (helperField V z y)) K →
          ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
            AreaHit R (restrictField (qwin t.2) (helperField V z y)) (K.part u v) := by
    intro t
    by_cases hq : Disk (qwin t.1) ∧ Disk (qwin t.2) ∧ insideCompactly (qwin t.2) V ∧
        insideCompactly (qwin t.1) (qwin t.2)
    · filter_upwards [helper_trims_at hk hr hV hz c hq.1 hq.2.1 hq.2.2.1 hq.2.2.2]
        with y hy _ _ _ _
      exact hy
    · exact Eventually.of_forall fun y h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hq
  filter_upwards [ae_all_iff.2 h] with y hy A E hA hE h1 h2
  have hdA := qball_disk hA
  have hdE := qball_disk hE
  obtain ⟨a, rfl⟩ := qball_eq hA
  obtain ⟨e, rfl⟩ := qball_eq hE
  exact hy (a, e) hdA hdE h1 h2

theorem typical_helperTest {k : ℝ} (hk : flowing k) {R : N27_5.Test} (hr : Sites k R)
    (hs : ShortHelpers k) : typicalHelper k (helperTest R k) := by
  intro V z θ hz _ _
  by_cases hV : Disk V
  · filter_upwards [helper_records hk hr hs hV hz θ, helper_trims hk hr hV hz (θ * chi k)]
      with y h1 h2
    exact fun _ _ => ⟨h1, h2⟩
  · exact Eventually.of_forall fun y h => absurd h hV

end IGBlueprint.Lib.N28_2
