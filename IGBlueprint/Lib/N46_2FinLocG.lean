import IGBlueprint.Lib.N46_2FinLocF
import IGBlueprint.Lib.N46_2FinDefs
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 46.2: the rays are local (`LocStep`)

`ae_add`: a property of almost every field modulo the period holds after adding a test function. `height_shift`: the
height of a section. `locStep`: the two rays and their marks do not see the field off the rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

/-! ### Sections of the field -/

theorem top_ne : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩

instance : Fact (points (⊤ : Window)).Nonempty := ⟨top_ne⟩

theorem dir_test (ψ : PlaneTest) : ∃ θ : LQGMetric.MarkovZB.zsSub ((⊤ : Window) : Set ℂ),
    N22_1Fin.dirFld ⊤ θ 1 = regular ⊤ ψ :=
  ⟨⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩, one_smul _ _⟩

theorem measurable_add {r : ℝ} (hr : 0 < r) (ψ : PlaneTest) : Measurable (add (r := r) ψ) :=
  N22_1Fin.measurable_slide hr _

/-- Cameron--Martin: adding a test function keeps null sets. -/
theorem map_add_ac {r : ℝ} (hr : 0 < r) (ψ : PlaneTest) : (wpField r).map (add ψ) ≪ wpField r := by
  obtain ⟨θ, hθ⟩ := dir_test ψ
  have h := N22_1Fin.map_slide (r := r) hr θ 1
  rw [hθ] at h
  show (wpField r).map (N22_1Fin.slide (regular ⊤ ψ)) ≪ _
  rw [h]; exact withDensity_absolutelyContinuous _ _

theorem ae_add {r : ℝ} (hr : 0 < r) (ψ : PlaneTest) {S : WPField r → Prop} (h : ∀ᵐ g ∂wpField r, S g) :
    ∀ᵐ g ∂wpField r, S (add ψ g) :=
  ae_of_ae_map (measurable_add hr ψ).aemeasurable ((map_add_ac hr ψ).ae_le h)

theorem reduce_shift {r : ℝ} (hr : 0 < r) (g : WPField r) (n : ℤ) : reduceField r (shift g.rep (n * r)) = g := by
  conv_rhs => rw [← (N25_2Pin.rep_spec top_ne hr g).1]
  exact (N25_2Pin.reduce_eq_iff.2 ⟨n, rfl⟩).symm

theorem shift_inj {r : ℝ} (hr : 0 < r) {h : PlaneField} {m n : ℤ} (e : shift h (m * r) = shift h (n * r)) : m = n := by
  have h1 := congrArg (fun k : PlaneField => k (unitTest ⊤)) e
  simp only [N25_2Pin.shift_apply, N21_2.mass_unitTest, mul_one, add_right_inj] at h1
  exact_mod_cast mul_right_cancel₀ hr.ne' h1

theorem height_shift {p : Seed} (hr : 0 < p.r) (g : WPField p.r) (n : ℤ) : heightFrom p (shift g.rep (n * p.r)) = n := by
  unfold heightFrom
  rw [reduce_shift hr]
  have := Classical.epsilon_spec (p := fun j : ℤ => shift g.rep (n * p.r) = shift g.rep (j * p.r)) ⟨n, rfl⟩
  exact (shift_inj hr this).symm

/-- The representative after adding a test function. -/
theorem rep_add {r : ℝ} (hr : 0 < r) (ψ : PlaneTest) (g : WPField r) :
    ∃ k : ℤ, (add ψ g).rep = shift (g.rep + regular ⊤ ψ) (k * r) := by
  have h : reduceField r (g.rep + regular ⊤ ψ) = reduceField r (add ψ g).rep :=
    (N25_2Pin.rep_spec top_ne hr (add ψ g)).1.symm
  exact N25_2Pin.reduce_eq_iff.1 h

theorem shift_add_reg (h : PlaneField) (ψ : PlaneTest) (c : ℝ) :
    shift (h + regular ⊤ ψ) c = shift h c + regular ⊤ ψ := by
  unfold shift; abel

theorem start_shift {p : Seed} (hr : 0 < p.r) (g : WPField p.r) (n : ℤ) (u : ℂ) (v : ℝ) :
    regularStart p (shift g.rep (n * p.r)) u v =
      (offGraph (.plane p.r) p (deck (-n) u) v g.rep).translated n := by
  unfold regularStart
  dsimp only
  rw [height_shift hr, reduce_shift hr]

theorem gh_shift {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ}
    {w : ℂ} {U : Window} {h : Fld U} (hh : Gh hk hG F φ w h) (m : ℤ) : Gh hk hG F φ w (shift h (m * p.r)) := by
  intro L hL
  obtain ⟨g, hg, hf⟩ := hh ⟨L.q, L.ρ, L.N - m⟩ hL
  refine ⟨g, hg, ?_⟩
  have e : L.sh = lift m (discSheet 0 (ratC L.q) (L.N - m)) := by
    show discSheet 0 _ _ = _
    unfold discSheet lift deck
    congr 1; funext z; push_cast; ring
  have hov : (discSheet 0 (ratC L.q) (L.N - m)).over L.win :=
    discSheet_over hL.1 (Lab.ok.notMem hL) _
  show fieldCongr _ (L.sh.field L.win p (shift h (m * p.r))) _
  rw [e, field_lift (Lab.ok.le hL) hov]
  refine fc_trans ⟨-m, ?_⟩ hf
  have hrσ : (sd p.q).r = fullTurn * p.σ := sd_r hk
  rw [N25_2Pin.shift_shift, hrσ]
  refine (N25_2Pin.shift_zero _).symm.trans ?_
  congr 1; push_cast; ring

/-! ### The step -/

theorem front_translated (a : OffRay) (n : ℤ) : (a.translated n).front = a.front := by
  funext s
  show (a.translated n).passage.piece 0 s = a.passage.piece 0 s
  rw [passage_eq (translated_pos a n)]

theorem same_translated {a b : OffRay} (h : a.same b) (m n : ℤ) : (a.translated m).same (b.translated n) := by
  unfold OffRay.same
  rw [front_translated, front_translated]; exact h

theorem arcy_translated {a : OffRay} (h : Arcy a) (n : ℤ) : Arcy (a.translated n) :=
  ⟨by show Continuous fun t => a.u t + _; exact h.1.add continuous_const, by rw [translated_pos]; exact h.2⟩

/-- The graph of one angle on all sheets, with the good plane fields. -/
theorem ae_graph (p : Seed) (hp : p.good) (hk : p.q < 4) (u : ℂ) (v : ℝ) :
    ∃ (F : WPField (sd p.q).r → PlaneRay) (hG : PlaneGraph (sd p.q)) (φ : ℝ), φ * (sd p.q).σ = v ∧
      ∀ᵐ g ∂wpField p.r, Gh (flowing_of hp hk) hG F φ (Complex.exp u) g.rep ∧ ∀ m : ℤ,
        (offGraph (.plane p.r) p (deck m u) v g.rep).continuation p (deck m u) v g.rep ∧
        ∀ a : OffRay, a.continuation p (deck m u) v g.rep → (offGraph (.plane p.r) p (deck m u) v g.rep).same a := by
  have hf := flowing_of hp hk
  have hr := N21_2.seed_r_pos hp
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hf
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  refine ⟨F, hG, v / (sd p.q).σ, div_mul_cancel₀ v hσ, ?_⟩
  have h1 := ae_gh frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hf (fits_conic hp) hG hF (v / (sd p.q).σ)
    (Complex.exp u)
  have h2 := fun m : ℤ => (part_one frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hk (fits_conic hp) (u := deck m u) v
    trivial).2
  rw [N28_3.plane_background_law hp] at h1
  simp only [N28_3.plane_background_law hp] at h2
  exact (ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h1).and
    (ae_all_iff.2 fun m => ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable (h2 m))

/-- One ray before and after a test function off the ray. -/
theorem ae_ray (p : Seed) (hp : p.good) (hk : p.q < 4) (u : ℂ) (v : ℝ) (n : ℤ) (ψ : PlaneTest) :
    ∀ᵐ g ∂wpField p.r, Disjoint (closure (range (regularStart p (shift g.rep (n * p.r)) u v).pos)) (tsupport ψ) →
      (regularStart p (shift g.rep (n * p.r) + regular ⊤ ψ) u v).mark p (shift g.rep (n * p.r) + regular ⊤ ψ) =
        (regularStart p (shift g.rep (n * p.r)) u v).mark p (shift g.rep (n * p.r)) := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨F, hG, φ, hv, h1⟩ := ae_graph p hp hk u v
  filter_upwards [h1, ae_add hr ψ h1] with g ⟨g1, g2⟩ ⟨g3, g4⟩ hd
  obtain ⟨k, hk'⟩ := rep_add hr ψ g
  set b := regularStart p (shift g.rep (n * p.r)) u v with hb
  rw [start_shift hr] at hb
  set a := offGraph (.plane p.r) p (deck (-n) u) v g.rep with ha
  have hac := (g2 (-n)).1
  rw [← ha] at hac
  have hd' : Disjoint (range a.pos) (tsupport ψ) := by
    rw [hb, translated_pos] at hd; exact hd.mono_left subset_closure
  -- the field after the test function, on the first section
  have hs : g.rep + regular ⊤ ψ = shift (add ψ g).rep ((-k : ℤ) * p.r) := by
    rw [hk', N25_2Pin.shift_shift]
    conv_lhs => rw [← N25_2Pin.shift_zero (g.rep + regular ⊤ ψ)]
    congr 1; push_cast; ring
  have hgh := gh_shift g3 (-k)
  rw [← hs] at hgh
  have hoff : Off (tsupport ψ) g.rep (g.rep + regular ⊤ ψ) := fun N hN hdN => by
    refine N25_2.fld_ext fun ξ => ?_
    rw [N25_2.restrictField_eq hN, N25_2.restrictField_eq hN, InteractingSLE.GFF.restrictDist_apply,
      InteractingSLE.GFF.restrictDist_apply]
    show g.rep _ + regular ⊤ ψ _ = g.rep _
    rw [add_eq_left, N25_2.regular_apply (ψ.continuous.locallyIntegrable.locallyIntegrableOn _)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    change ψ z * _ = 0
    by_cases hz : z ∈ tsupport ψ
    · have : z ∉ points N := fun h => Set.disjoint_left.1 hdN h hz
      rw [show _ = ξ z from congrFun (InteractingSLE.GFF.coe_testIncl hN ξ) z,
        image_eq_zero_of_notMem_tsupport fun h => this (ξ.tsupport_subset h), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hw := exp_deck (-n) u
  have hc1 : a.continuation p (deck (-n) u) v (g.rep + regular ⊤ ψ) :=
    cont_move hv (isClosed_tsupport ψ) hoff g1 hgh hw hac (beg_of_cont hv g1 hw trivial hac) hd'
  have hc2 := cont_deck (flowing_of hp hk) hc1 k
  rw [← hk', deck_add'] at hc2
  obtain ⟨g5, g6⟩ := g4 (k + -n)
  have hsame := (g6 _ hc2)
  -- the start for the new field
  have hn : shift g.rep (n * p.r) + regular ⊤ ψ = shift (add ψ g).rep ((n - k : ℤ) * p.r) := by
    rw [← shift_add_reg, hs, N25_2Pin.shift_shift]
    congr 1; push_cast; ring
  have hst : regularStart p (shift g.rep (n * p.r) + regular ⊤ ψ) u v =
      (offGraph (.plane p.r) p (deck (k + -n) u) v (add ψ g).rep).translated (n - k) := by
    rw [hn, start_shift hr, neg_sub, sub_eq_add_neg]
  rw [hst]
  have h0 : b.u 0 = u := by
    rw [hb]; show deck n (a.u 0) = u
    rw [hac.1.2.1 0 le_rfl, deck_add', add_neg_cancel]; simp [deck]
  refine mark_add (a := b) (by rw [hb]; exact arcy_translated (arcy_of_cont hac) n)
    (arcy_translated (arcy_of_cont g5) _) ?_ ?_ p _ ψ (hd.mono_left subset_closure)
  · rw [h0]; show u = deck (n - k) ((offGraph (.plane p.r) p (deck (k + -n) u) v (add ψ g).rep).u 0)
    rw [g5.1.2.1 0 le_rfl, deck_add', show n - k + (k + -n) = 0 by ring]
    simp [deck]
  · rw [hb]
    have h2 : a.same (offGraph (.plane p.r) p (deck (k + -n) u) v (add ψ g).rep) := by
      unfold OffRay.same at hsame ⊢
      rw [front_translated] at hsame; exact hsame.symm
    exact same_translated h2 _ _

/-- **The rays do not see the field off the rays.** -/
theorem locStep : LocStep := by
  intro p hp hk u n ψ
  filter_upwards [ae_ray p hp hk u (period p.q/4) n ψ, ae_ray p hp hk u (3*period p.q/4) n ψ] with g h1 h2
  intro h a hd
  rw [closure_union, disjoint_union_left] at hd
  exact Prod.ext (h1 hd.1) (h2 hd.2)

end IGBlueprint.Lib.N46_2Fin
