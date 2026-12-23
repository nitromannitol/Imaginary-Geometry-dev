import IGBlueprint.Lib.S2_N11_4DepartureDesign
import IGBlueprint.Lib.N27_4_CutVisible
import IGBlueprint.Lib.N10_8FinSym
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N1_1LiftChart
import IGBlueprint.Lib.N14_2FinReturn
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N10_7Connector

/-!
# Node 11.4: the departure design for the walk-free shape does not see the chord

For `Shape.free` neither flank has a label, so both flanks run along the real line in the window of
the end. The window is then part of the region of every chord, and `DepartureDesign` follows from a
model, `FreeModel`, in which no chord occurs: one alternative chord, one core and one gate.
-/

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

/-! ### The window -/

theorem near_dil (e : End) (h d : ℝ) (w : Sph) :
    dilation (Real.exp (-(e.sign * h))) w ∈ e.near d ↔ w ∈ e.near (d + h) := by
  have key : ∀ (a : ℝ) (z : ℂ), 0 < a → z ≠ 0 → Real.log ‖(a : ℂ) * z‖ = Real.log a + Real.log ‖z‖ := by
    intro a z ha hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Real.log_mul ha.ne' (norm_ne_zero_iff.2 hz)]
  have low_pt : ∀ (c : ℝ) (z : ℂ), low c (pt z) ↔ z = 0 ∨ Real.log ‖z‖ < c := by
    intro c z
    constructor
    · rintro (h0 | ⟨-, h1⟩)
      · exact Or.inl (OnePoint.coe_injective h0)
      · exact Or.inr h1
    · rintro (h0 | h1)
      · exact Or.inl (congrArg pt h0)
      · exact Or.inr ⟨OnePoint.coe_ne_infty z, h1⟩
  have low_pole : ∀ c : ℝ, ¬ low c pole := by
    rintro c (h0 | ⟨h1, -⟩)
    · exact OnePoint.infty_ne_coe 0 h0
    · exact h1 rfl
  have low_zero : ∀ c : ℝ, low c (pt 0) := fun c => Or.inl rfl
  cases e with
  | bottom =>
    have hs : -(End.sign .bottom * h) = h := by
      show -((-1 : ℝ) * h) = h
      ring
    rw [hs]
    show low (-d) (dilation (Real.exp h) w) ↔ low (-(d + h)) w
    induction w using OnePoint.rec with
    | infty =>
      show low (-d) pole ↔ low (-(d + h)) pole
      exact iff_of_false (low_pole _) (low_pole _)
    | coe z =>
      show low (-d) (pt ((Real.exp h : ℂ) * z)) ↔ low (-(d + h)) (pt z)
      rw [low_pt, low_pt]
      by_cases hz : z = 0
      · simp [hz]
      have ha : (Real.exp h : ℂ) * z ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos h).ne') hz
      rw [key _ z (Real.exp_pos h) hz, Real.log_exp]
      simp only [ha, hz, false_or]
      constructor <;> intro H <;> linarith
  | top =>
    have hs : -(End.sign .top * h) = -h := by
      show -((1 : ℝ) * h) = -h
      ring
    rw [hs]
    show low (-d) (exchange (dilation (Real.exp (-h)) w)) ↔ low (-(d + h)) (exchange w)
    have ex_pole : exchange pole = pt 0 := by
      show dilation (-1) (invert pole) = pt 0
      have : invert pole = pt 0 := by
        unfold invert
        rfl
      rw [this]
      show pt ((((-1 : ℝ)) : ℂ) * 0) = pt 0
      rw [mul_zero]
    have ex_zero : exchange (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      have : invert (pt 0) = pole := if_pos rfl
      rw [this]
      rfl
    have ex_pt : ∀ z : ℂ, z ≠ 0 → exchange (pt z) = pt (-z⁻¹) := by
      intro z hz
      show dilation (-1) (invert (pt z)) = pt (-z⁻¹)
      have : invert (pt z) = pt z⁻¹ := by
        show (if z = 0 then pole else pt z⁻¹) = pt z⁻¹
        rw [if_neg hz]
      rw [this]
      show pt ((((-1 : ℝ)) : ℂ) * z⁻¹) = pt (-z⁻¹)
      rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    have lex : ∀ (c : ℝ) (z : ℂ), z ≠ 0 → (low c (exchange (pt z)) ↔ -Real.log ‖z‖ < c) := by
      intro c z hz
      rw [ex_pt z hz, low_pt, norm_neg, norm_inv, Real.log_inv]
      simp [hz]
    induction w using OnePoint.rec with
    | infty =>
      show low (-d) (exchange pole) ↔ low (-(d + h)) (exchange pole)
      rw [ex_pole]
      exact iff_of_true (low_zero _) (low_zero _)
    | coe z =>
      show low (-d) (exchange (pt ((Real.exp (-h) : ℂ) * z))) ↔ low (-(d + h)) (exchange (pt z))
      by_cases hz : z = 0
      · rw [hz, mul_zero, ex_zero]
        exact iff_of_false (low_pole _) (low_pole _)
      have ha : (Real.exp (-h) : ℂ) * z ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hz
      rw [lex _ _ ha, lex _ _ hz, key _ z (Real.exp_pos _) hz, Real.log_exp]
      constructor <;> intro H <;> linarith

theorem low_disc (c : ℝ) : {p : Sph | low c p} = pt '' Metric.ball (0 : ℂ) (Real.exp c) := by
  ext p
  induction p using OnePoint.rec with
  | infty =>
    constructor
    · rintro (h0 | ⟨h1, -⟩)
      · exact absurd h0 (OnePoint.infty_ne_coe 0)
      · exact absurd rfl h1
    · rintro ⟨w, -, e⟩
      exact absurd e (OnePoint.coe_ne_infty w)
  | coe z =>
    have : pt z ∈ pt '' Metric.ball (0 : ℂ) (Real.exp c) ↔ ‖z‖ < Real.exp c := by
      constructor
      · rintro ⟨w, hw, e⟩
        obtain rfl := OnePoint.coe_injective e
        exact mem_ball_zero_iff.1 hw
      · exact fun h => ⟨z, mem_ball_zero_iff.2 h, rfl⟩
    rw [show ((z : Sph)) = pt z from rfl, this]
    constructor
    · rintro (h0 | ⟨-, h1⟩)
      · rw [OnePoint.coe_injective h0, norm_zero]
        exact Real.exp_pos c
      · by_cases hz : z = 0
        · rw [hz, norm_zero]
          exact Real.exp_pos c
        exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).1 h1
    · intro h1
      by_cases hz : z = 0
      · exact Or.inl (congrArg pt hz)
      exact Or.inr ⟨OnePoint.coe_ne_infty z, (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).2 h1⟩

/-- The exchange of the ends, or nothing: the coordinates in which the end is at `0`. -/
noncomputable def turnHomeo (e : End) : Sph ≃ₜ Sph where
  toFun := e.turn
  invFun := e.turn
  left_inv := fun z => by
    cases e
    · rfl
    · exact N3_2.exchange_exchange z
  right_inv := fun z => by
    cases e
    · rfl
    · exact N3_2.exchange_exchange z
  continuous_toFun := by
    cases e
    · exact continuous_id
    · exact N17_2Rev.continuous_exchange
  continuous_invFun := by
    cases e
    · exact continuous_id
    · exact N17_2Rev.continuous_exchange

theorem near_eq_preimage (e : End) (d : ℝ) :
    e.near d = turnHomeo e ⁻¹' (pt '' Metric.ball (0 : ℂ) (Real.exp (-d))) := by
  rw [← low_disc]
  rfl

theorem isOpen_near (e : End) (d : ℝ) : IsOpen (e.near d) := by
  rw [near_eq_preimage]
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).preimage
    (turnHomeo e).continuous

theorem closure_near_subset (e : End) (d : ℝ) :
    closure (e.near d) ⊆ turnHomeo e ⁻¹' (pt '' Metric.closedBall (0 : ℂ) (Real.exp (-d))) := by
  rw [near_eq_preimage]
  refine closure_minimal (preimage_mono (image_mono Metric.ball_subset_closedBall)) ?_
  exact (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed).preimage
    (turnHomeo e).continuous

theorem closedBall_subset_closure_near (e : End) (d : ℝ) :
    turnHomeo e ⁻¹' (pt '' Metric.closedBall (0 : ℂ) (Real.exp (-d))) ⊆ closure (e.near d) := by
  rw [near_eq_preimage, ← (turnHomeo e).preimage_closure,
    ← closure_ball (0 : ℂ) (Real.exp_pos (-d)).ne']
  exact preimage_mono (image_closure_subset_closure_image OnePoint.continuous_coe)

/-! ### Removing a set from a region -/

/-- What is left of an open connected plane set is connected when each of its points is either in one
connected part of it or far from what was removed. -/
theorem preconnected_sdiff {Ω D A Z : Set ℂ} (hΩo : IsOpen Ω) (hΩ : IsPreconnected Ω)
    (hD : IsClosed D) (hZ : IsClosed Z) (hDZ : Disjoint D Z) (hA : IsPreconnected A)
    (hAΩ : A ⊆ Ω \ D) (hAne : A.Nonempty) (hcov : Ω \ D ⊆ A ∪ Z) : IsPreconnected (Ω \ D) := by
  have hO : IsOpen (Ω \ D) := hΩo.sdiff hD
  obtain ⟨a, ha⟩ := hAne
  suffices h : ∀ x ∈ Ω \ D, a ∈ connectedComponentIn (Ω \ D) x by
    refine isPreconnected_of_forall a fun x hx => ?_
    refine ⟨connectedComponentIn (Ω \ D) x, connectedComponentIn_subset _ _, h x hx,
      mem_connectedComponentIn hx, isPreconnected_connectedComponentIn⟩
  intro x hx
  set C := connectedComponentIn (Ω \ D) x with hC
  have hCo : IsOpen C := hO.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  by_cases hCA : (C ∩ A).Nonempty
  · obtain ⟨y, hyC, hyA⟩ := hCA
    have hAC : A ⊆ connectedComponentIn (Ω \ D) y := hA.subset_connectedComponentIn hyA hAΩ
    rw [← connectedComponentIn_eq hyC] at hAC
    exact hAC ha
  exfalso
  have hCZ : C ⊆ Z := fun y hy =>
    (hcov (connectedComponentIn_subset _ _ hy)).resolve_left fun hyA => hCA ⟨y, hy, hyA⟩
  have hcl : closure C ⊆ Z := closure_minimal hCZ hZ
  have hback : ∀ y ∈ Ω, y ∈ closure C → y ∈ C := by
    intro y hyΩ hy
    have hyD : y ∈ Ω \ D := ⟨hyΩ, fun hyD => disjoint_left.1 hDZ hyD (hcl hy)⟩
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff.1 hy _ (hO.connectedComponentIn (x := y))
      (mem_connectedComponentIn hyD)
    have h1 := connectedComponentIn_eq hz
    have h2 := connectedComponentIn_eq hzC
    rw [show C = connectedComponentIn (Ω \ D) y from h2.trans h1.symm]
    exact mem_connectedComponentIn hyD
  have hsub : Ω ⊆ C ∪ (closure C)ᶜ := fun y hy => by
    by_cases h : y ∈ closure C
    · exact Or.inl (hback y hy h)
    · exact Or.inr h
  have haΩ : a ∈ Ω := (hAΩ ha).1
  have haC : a ∈ (closure C)ᶜ := fun h => hCA ⟨a, hback a haΩ h, ha⟩
  obtain ⟨y, -, h1, h2⟩ := hΩ C (closure C)ᶜ hCo isClosed_closure.isOpen_compl hsub
    ⟨x, (connectedComponentIn_subset _ _ hxC).1, hxC⟩ ⟨a, haΩ, haC⟩
  exact h2 (subset_closure h1)

theorem exchange_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  show dilation (-1) (invert (pt z)) = pt (-z⁻¹)
  have : invert (pt z) = pt z⁻¹ := by
    show (if z = 0 then pole else pt z⁻¹) = pt z⁻¹
    rw [if_neg hz]
  rw [this]
  show pt ((((-1 : ℝ)) : ℂ) * z⁻¹) = pt (-z⁻¹)
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]

theorem turn_mem_half (e : End) (p : Sph) : e.turn p ∈ half ↔ p ∈ half := by
  have one : ∀ q : Sph, q ∈ half → exchange q ∈ half := by
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ (show (0 : ℂ).im > 0 from hz)
    rw [exchange_pt hz0]
    refine mem_image_of_mem _ (show 0 < (-z⁻¹).im from ?_)
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.2 hz0)
  cases e
  · exact Iff.rfl
  · refine ⟨fun h => ?_, one p⟩
    have h2 := one _ h
    rwa [show exchange (End.turn .top p) = p from N3_2.exchange_exchange p] at h2

/-! ### Facts about every free chord -/

section Chord

variable {J : Junction} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

local notation "W" => End.near J.e (-(20 * J.L))

theorem zoomed_region (x : DepChord) :
    (x.zoomed J .free).region = depShift J .free x '' x.d.region := by
  show (depShift J .free x ∘ x.d.f) '' half = depShift J .free x '' (x.d.f '' half)
  rw [image_comp]

/-- In the window a flank is on the real line. -/
theorem free_window (ok : x.OK J .free r N₀ B₀) (t : Side) :
    depShift J .free x '' (x.c t).trace ∩ W ⊆ closure t.physicalRay := by
  rintro _ ⟨⟨w, hw, rfl⟩, hz⟩
  have hf : (x.c t).trace ∩ J.e.near (x.height J .free - 20 * J.L) ⊆ closure t.physicalRay :=
    ok.flanks t
  have hw' : w ∈ J.e.near (-(20 * J.L) + x.height J .free) := (near_dil _ _ _ _).1 hz
  rw [neg_add_eq_sub] at hw'
  have hmem := hf ⟨hw, hw'⟩
  refine closure_mono ?_ (image_closure_subset_closure_image
    (depShift J .free x).continuous (mem_image_of_mem _ hmem))
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have ha : (0 : ℝ) < Real.exp (-(J.e.sign * x.height J .free)) := Real.exp_pos _
  refine ⟨Real.exp (-(J.e.sign * x.height J .free)) * u, ?_, ?_⟩
  · show 0 < t.sign * (Real.exp (-(J.e.sign * x.height J .free)) * u)
    rw [mul_left_comm]
    exact mul_pos ha hu
  · show pt ((Real.exp (-(J.e.sign * x.height J .free)) * u : ℝ) : ℂ) =
      pt ((Real.exp (-(J.e.sign * x.height J .free)) : ℂ) * (u : ℂ))
    rw [Complex.ofReal_mul]

theorem physicalRay_compl_half (t : Side) : closure t.physicalRay ⊆ halfᶜ := by
  refine closure_minimal ?_ (OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).isClosed_compl
  rintro _ ⟨u, -, rfl⟩ ⟨w, hw, e⟩
  obtain rfl := OnePoint.coe_injective e
  exact lt_irrefl _ (show ((u : ℂ)).im > 0 from hw)

/-- The launch point lies on both flanks. -/
theorem depCut_eq (x : DepChord) :
    depCut J .free x = halfᶜ ∪ ⋃ t, depShift J .free x '' (x.c t).trace := by
  unfold depCut
  rw [image_union, depShift_compl_half, image_iUnion]

theorem free_launch_mem (ok : x.OK J .free r N₀ B₀) (t : Side) :
    J.e.turn (pt 0) ∈ depShift J .free x '' (x.c t).trace := by
  have hg := ok.good.2.1
  have hts : departSide J.e (departSide J.e t) = t := by
    unfold departSide
    split_ifs
    · rfl
    · cases t <;> rfl
  have hclosed : IsClosed (depShift J .free x '' (x.c t).trace) :=
    ((isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).image
      (depShift J .free x).continuous).isClosed
  have h0 : pt 0 ∈ closure (departSide J.e t).physicalRay :=
    N10_7.realPt_mem_closure_ray (departSide J.e t) (t := 0) (by rw [mul_zero])
  have h0h : pt 0 ∈ closure half := N2_9.realPt_mem_closure_half 0
  have hmaps : MapsTo (x.zoomed J .free).f (departSide J.e t).physicalRay
      (depShift J .free x '' (x.c t).trace) := by
    rintro _ ⟨u, hu, rfl⟩
    have := depFlank_banks ok (departSide J.e t) u hu
    unfold depFlank at this
    rwa [hts] at this
  have hsub : (departSide J.e t).physicalRay ⊆ closure half := by
    rintro _ ⟨u, -, rfl⟩
    exact N2_9.realPt_mem_closure_half u
  have hcont : ContinuousWithinAt (x.zoomed J .free).f (departSide J.e t).physicalRay (pt 0) :=
    (hg.2 (pt 0) h0h).mono hsub
  have hmem := hcont.mem_closure h0 hmaps
  rw [hclosed.closure_eq] at hmem
  rwa [show (x.zoomed J .free).f (pt 0) = J.e.turn (pt 0) from ok.launch] at hmem

theorem half_window (e : End) (d : ℝ) : half ∩ e.near d =
    (turnHomeo e).symm '' (pt '' (QuantumZipper.H ∩ Metric.ball 0 (Real.exp (-d)))) := by
  have himg : pt '' (QuantumZipper.H ∩ Metric.ball 0 (Real.exp (-d))) =
      half ∩ pt '' Metric.ball 0 (Real.exp (-d)) :=
    image_inter OnePoint.coe_injective
  rw [(turnHomeo e).image_symm, himg, preimage_inter, near_eq_preimage]
  congr 1
  ext p
  exact (turn_mem_half e p).symm

/-- The window lies in the region of every chord. -/
theorem window_subset (hJ : J.OK) (ok : x.OK J .free r N₀ B₀) :
    half ∩ W ⊆ (x.zoomed J .free).region := by
  obtain ⟨p, hp, harea⟩ := ok.meets
  have hlb := hJ.models.midBox J.i
  have hA := hJ.valid.1 J.i
  have harea' : p ∈ (J.A.mid J.i).B.area := by
    rw [← hlb.box]
    exact harea
  have hph : p ∈ half := hA.1.2.2 harea'
  have hpW : p ∈ W := by
    have hb := hA.2.1 harea'
    have hL : J.L / 2 < 20 * J.L := by linarith [hJ.pos]
    have h0 : p ≠ pt 0 := by
      rintro rfl
      obtain ⟨w, hw, e⟩ := hph
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
    have hpo : p ≠ pole := by
      rintro rfl
      obtain ⟨w, -, e⟩ := hph
      exact OnePoint.coe_ne_infty w e
    have h1 : level p ≤ J.L / 2 := by
      by_contra h
      exact hb.1 (Or.inr ⟨h0, by rw [zero_add]; exact not_le.1 h⟩)
    have h2 : -(J.L / 2) ≤ level p := by
      by_contra h
      exact hb.2 (Or.inr ⟨hpo, by rw [zero_sub]; exact not_le.1 h⟩)
    show low (-(-(20 * J.L))) (J.e.turn p)
    rw [neg_neg]
    have hturn : J.e.turn p ∈ half := (turn_mem_half _ _).2 hph
    have hne : J.e.turn p ≠ pole := by
      intro h
      obtain ⟨w, -, e'⟩ := hturn
      exact OnePoint.coe_ne_infty w (e'.trans h)
    refine Or.inr ⟨hne, ?_⟩
    cases he : J.e
    · show level p < 20 * J.L
      linarith
    · show level (exchange p) < 20 * J.L
      rw [N10_8Fin.level_exch h0 hpo]
      linarith
  have hsub : half ∩ W ⊆ (depCut J .free x)ᶜ := by
    rintro q ⟨hqh, hqW⟩ hq
    rw [depCut_eq] at hq
    obtain h | h := hq
    · exact h hqh
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      exact physicalRay_compl_half t (free_window ok t ⟨ht, hqW⟩) hqh
  have hpre : IsPreconnected (half ∩ W) := by
    rw [half_window]
    exact ((((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected).image _
      OnePoint.continuous_coe.continuousOn).image _ (turnHomeo J.e).symm.continuous.continuousOn
  obtain ⟨z, -, e⟩ := isComp_depCut ok
  rw [e] at hp ⊢
  rw [connectedComponentIn_eq hp]
  exact hpre.subset_connectedComponentIn ⟨hph, hpW⟩ hsub

theorem turn_pole_notMem (e : End) : e.turn pole ∉ half := fun h => by
  obtain ⟨w, -, h'⟩ := (turn_mem_half e pole).1 h
  exact OnePoint.coe_ne_infty w h'

/-- The chart takes no value of a point inside twice. -/
theorem free_uni (ok : x.OK J .free r N₀ B₀) {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ half)
    (hpq : (x.zoomed J .free).f p = (x.zoomed J .free).f q) : p = q := by
  have hg := ok.good.2.1
  have hreg : (x.zoomed J .free).region ⊆ half := ok.good.2.2
  by_cases hph : p ∈ half
  · exact hg.1.2.2.1.injOn hph hq hpq
  exfalso
  have hfq : (x.zoomed J .free).f q ∈ (x.zoomed J .free).region := mem_image_of_mem _ hq
  have hpole : pole ∉ (x.zoomed J .free).region := fun h => by
    obtain ⟨w, -, e⟩ := hreg h
    exact OnePoint.coe_ne_infty w e
  obtain h | h | ⟨side, u, -, rfl⟩ := boundary_cases hp hph
  · rw [h, show (x.zoomed J .free).f (pt 0) = J.e.turn (pt 0) from ok.launch] at hpq
    rw [← hpq] at hfq
    obtain ⟨w, hw, e⟩ := (turn_mem_half _ _).1 (hreg hfq)
    obtain rfl := OnePoint.coe_injective e
    exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  · subst h
    rw [← hpq, show (x.zoomed J .free).f pole = J.e.turn pole from ok.goal] at hfq
    exact turn_pole_notMem _ (hreg hfq)
  · refine N14_2Fin.boundary_notMem hpole hg (fun h => ?_) (hpq ▸ hfq)
    obtain ⟨w, -, e⟩ := hreg (hpq ▸ hfq)
    exact OnePoint.coe_ne_infty w (e.trans h)

theorem free_maps_closure (ok : x.OK J .free r N₀ B₀) :
    MapsTo (x.zoomed J .free).f (closure half) (closure half) := fun u hu =>
  closure_mono (show (x.zoomed J .free).f '' half ⊆ half from ok.good.2.2)
    (ok.good.2.1.2.image_closure (mem_image_of_mem _ hu))

/-- A point of the closed half plane which the chart sends into the window has no other preimage. -/
theorem free_unique (hJ : J.OK) (ok : x.OK J .free r N₀ B₀) {u v : Sph} (hu : u ∈ closure half)
    (hv : v ∈ closure half) (hW : (x.zoomed J .free).f u ∈ W)
    (h : (x.zoomed J .free).f v = (x.zoomed J .free).f u) : v = u := by
  have hg := ok.good.2.1
  by_cases hph : (x.zoomed J .free).f u ∈ half
  · obtain ⟨q, hq, e⟩ : (x.zoomed J .free).f u ∈ (x.zoomed J .free).region :=
      window_subset hJ ok ⟨hph, hW⟩
    exact (free_uni ok hv hq (h.trans e.symm)).trans (free_uni ok hu hq e.symm).symm
  set p := (x.zoomed J .free).f u with hp
  have hcl : p ∈ closure half := free_maps_closure ok hu
  have hplow : p ∉ pt '' {z : ℂ | z.im < 0} := by
    intro hl
    obtain ⟨q, hql, hqh⟩ := mem_closure_iff.1 hcl _
      (OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_lt Complex.continuous_im continuous_const)) hl
    obtain ⟨a, ha, rfl⟩ := hql
    obtain ⟨b, hb, e⟩ := hqh
    obtain rfl := OnePoint.coe_injective e
    exact lt_asymm (show b.im < 0 from ha) hb
  have hpF : p ∈ depCut J .free x := halfCompl_subset_depCut J .free x hph
  have hreach : ∀ t, Reach p (depShift J .free x '' (x.c t).trace) := by
    intro t
    have htr : ((x.c t).map (depShift J .free x)).trace = depShift J .free x '' (x.c t).trace :=
      N6_3Fin.map_trace_of (depShift J .free x).continuous (x.c t)
    by_cases hpt : p ∈ depShift J .free x '' (x.c t).trace
    · rw [← htr]
      refine reach_near (htr.symm ▸ hpt) ?_
      filter_upwards [(isOpen_near J.e (-(20 * J.L))).mem_nhds hW] with z hz hzt
      exact physicalRay_compl_half t (free_window ok t ⟨htr ▸ hzt, hz⟩)
    · intro y hy _
      refine ⟨depShift J .free x '' (x.c t).trace, fun z hz => ⟨hz, fun e => hpt ?_⟩,
        ?_, hy, J.e.turn (pt 0), free_launch_mem ok t, ?_⟩
      · exact (show z = p from e) ▸ hz
      · exact (isPreconnected_Icc.image _ (N1_2.continuousOn_run _)).image _
          (depShift J .free x).continuous.continuousOn
      · intro h'
        obtain ⟨w, hw, e⟩ := (turn_mem_half _ _).1 h'
        obtain rfl := OnePoint.coe_injective e
        exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  have hFp : IsPreconnected (depCut J .free x \ {p}) := by
    rw [depCut_eq]
    exact punctured_preconnected hplow _ hreach
  exact preimage_unique (isClosed_depCut J .free x) (isComp_depCut ok) hg hpF hFp hv hu h hp.symm

/-- The preimage of what is in the region beyond a half disc of the window is connected and reaches
the goal of the chart. -/
theorem free_far (hJ : J.OK) (ok : x.OK J .free r N₀ B₀) {d : ℝ} (hd : d < 20 * J.L)
    {y : Sph} (hy : y ∈ half ∩ W) (hyd : y ∉ closure (J.e.near (-d))) :
    ∃ S : Set Sph, IsPreconnected S ∧ S ⊆ closure half ∧ pole ∈ S ∧
      (∃ u ∈ S, (x.zoomed J .free).f u = y) ∧
      Disjoint ((x.zoomed J .free).f '' S) (J.e.near (-d)) := by
  have hg := ok.good.2.1
  have hreg : (x.zoomed J .free).region ⊆ half := ok.good.2.2
  set f := (x.zoomed J .free).f with hf
  set τ := turnHomeo J.e with hτ
  set g : ℂ → ℂ := fun z => value (τ (f (pt z))) with hg'
  set a : ℝ := Real.exp d with ha
  set b : ℝ := Real.exp (20 * J.L) with hb
  have hab : a < b := Real.exp_lt_exp.2 hd
  have hfh : ∀ z ∈ QuantumZipper.H, f (pt z) ∈ half := fun z hz =>
    hreg (mem_image_of_mem _ (mem_image_of_mem pt hz))
  have hτh : ∀ z ∈ QuantumZipper.H, τ (f (pt z)) ∈ half := fun z hz =>
    (turn_mem_half _ _).2 (hfh z hz)
  have hptg : ∀ z ∈ QuantumZipper.H, pt (g z) = τ (f (pt z)) := by
    intro z hz
    obtain ⟨w, -, e⟩ := hτh z hz
    show pt (value (τ (f (pt z)))) = _
    rw [← e]
    rfl
  have hlc : DifferentiableOn ℂ (localCoord f) QuantumZipper.H := by
    intro z hz
    have hne : f (pt z) ≠ pole := by
      intro h
      obtain ⟨w, -, e⟩ := hfh z hz
      exact OnePoint.coe_ne_infty w (e.trans h)
    exact (hg.1.2.2.2.2 z (mem_image_of_mem pt hz) hne).differentiableWithinAt
  have hptf : ∀ z ∈ QuantumZipper.H, f (pt z) = pt (localCoord f z) := by
    intro z hz
    obtain ⟨w, -, e⟩ := hfh z hz
    show f (pt z) = pt (value (f (pt z)))
    rw [← e]
    rfl
  have hlcH : ∀ z ∈ QuantumZipper.H, localCoord f z ∈ QuantumZipper.H := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hfh z hz
    rw [hptf z hz] at e
    exact OnePoint.coe_injective e ▸ hw
  have hgd : DifferentiableOn ℂ g QuantumZipper.H := by
    cases he : J.e
    · refine hlc.congr fun z _ => ?_
      show value (τ (f (pt z))) = value (f (pt z))
      congr 1
      show J.e.turn (f (pt z)) = f (pt z)
      rw [he]
      rfl
    · have h0 : ∀ z ∈ QuantumZipper.H, localCoord f z ≠ 0 := fun z hz h => by
        have := hlcH z hz
        rw [h] at this
        exact lt_irrefl _ (show (0 : ℂ).im > 0 from this)
      refine ((hlc.inv h0).neg).congr fun z hz => ?_
      show value (τ (f (pt z))) = -(localCoord f z)⁻¹
      have h1 : τ (f (pt z)) = pt (-(localCoord f z)⁻¹) := by
        show J.e.turn (f (pt z)) = _
        rw [he, hptf z hz]
        exact exchange_pt (h0 z hz)
      rw [h1]
      rfl
  have hgi : InjOn g QuantumZipper.H := by
    intro z hz w hw e
    have h1 : τ (f (pt z)) = τ (f (pt w)) := by rw [← hptg z hz, ← hptg w hw, e]
    exact OnePoint.coe_injective (hg.1.2.2.1.injOn (mem_image_of_mem pt hz)
      (mem_image_of_mem pt hw) (τ.injective h1))
  have hHo : IsOpen QuantumZipper.H := N1_1.isOpen_H
  have hHc : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  have hHn : QuantumZipper.H.Nontrivial :=
    ⟨I, show (0 : ℝ) < I.im by simp, 2 * I, show (0 : ℝ) < (2 * I).im by simp,
      fun h => by simpa using congrArg Complex.im h⟩
  have hinv := N27_4.continuousOn_invFunOn_of_univalent hHo hHc hHn hgd hgi
  have hΩo : IsOpen (g '' QuantumZipper.H) := N24_3Fin.isOpen_image hHo hgd hgi
  have hΩc : IsPreconnected (g '' QuantumZipper.H) := hHc.image _ hgd.continuousOn
  -- the window is part of the turned region
  have hwin : ∀ z : ℂ, z ∈ QuantumZipper.H → ‖z‖ < b → z ∈ g '' QuantumZipper.H := by
    intro z hz hzb
    have hmem : τ.symm (pt z) ∈ half ∩ W := by
      rw [half_window, neg_neg]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hz, mem_ball_zero_iff.2 hzb⟩)
    obtain ⟨u, ⟨w, hw, rfl⟩, e⟩ := window_subset hJ ok hmem
    refine ⟨w, hw, OnePoint.coe_injective ?_⟩
    show pt (g w) = pt z
    rw [hptg w hw, show f (pt w) = τ.symm (pt z) from e, τ.apply_symm_apply]
  set D := Metric.closedBall (0 : ℂ) a with hD
  set A : Set ℂ := Complex.exp '' {w : ℂ | w.re ∈ Ioo d (20 * J.L) ∧ w.im ∈ Ioo 0 Real.pi} with hA
  have hAc : IsPreconnected A := by
    refine (Convex.isPreconnected ?_).image _ Complex.continuous_exp.continuousOn
    exact ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have hAsub : A ⊆ g '' QuantumZipper.H \ D := by
    rintro _ ⟨w, ⟨hre, him⟩, rfl⟩
    have hn : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
    refine ⟨hwin _ ?_ (hn ▸ Real.exp_lt_exp.2 hre.2), fun h => ?_⟩
    · show 0 < (Complex.exp w).im
      rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi him.1 him.2)
    · rw [hD, mem_closedBall_zero_iff, hn] at h
      exact not_lt.2 h (Real.exp_lt_exp.2 hre.1)
  have hAmem : ∀ z : ℂ, z ∈ QuantumZipper.H → a < ‖z‖ → ‖z‖ < b → z ∈ A := by
    intro z hz h1 h2
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ (show (0 : ℂ).im > 0 from hz)
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    refine ⟨Complex.log z, ⟨?_, ?_⟩, Complex.exp_log hz0⟩
    · rw [Complex.log_re]
      exact ⟨(Real.lt_log_iff_exp_lt hn).2 h1, (Real.log_lt_iff_lt_exp hn).2 h2⟩
    · rw [Complex.log_im]
      have him : 0 < z.im := hz
      refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h => ?_,
        lt_of_le_of_ne (Complex.arg_le_pi z) fun h => ?_⟩
      · exact him.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
      · exact him.ne' (Complex.arg_eq_pi_iff.1 h).2
  have hAne : A.Nonempty := by
    refine ⟨_, ⟨(((d + 20 * J.L) / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℝ) * I, ⟨?_, ?_⟩, rfl⟩⟩
    · rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      exact ⟨by linarith, by linarith⟩
    · rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hfar : IsPreconnected (g '' QuantumZipper.H \ D) := by
    refine preconnected_sdiff (Z := {z : ℂ | b ≤ ‖z‖}) hΩo hΩc Metric.isClosed_closedBall
      (isClosed_le continuous_const continuous_norm) ?_ hAc hAsub hAne ?_
    · refine disjoint_left.2 fun z hz hzb => ?_
      rw [hD, mem_closedBall_zero_iff] at hz
      exact not_lt.2 (le_trans hzb hz) hab
    · rintro z ⟨⟨w, hw, rfl⟩, hzD⟩
      rw [hD, mem_closedBall_zero_iff, not_le] at hzD
      by_cases h : ‖g w‖ < b
      · refine Or.inl (hAmem _ ?_ hzD h)
        have h1 := hτh w hw
        rw [← hptg w hw] at h1
        obtain ⟨v, hv, e⟩ := h1
        exact OnePoint.coe_injective e ▸ hv
      · exact Or.inr (not_lt.1 h)
  set T := Function.invFunOn g QuantumZipper.H '' (g '' QuantumZipper.H \ D) with hT
  have hTH : ∀ z ∈ T, z ∈ QuantumZipper.H ∧ a < ‖g z‖ := by
    rintro _ ⟨w, ⟨hw, hwD⟩, rfl⟩
    refine ⟨Function.invFunOn_mem hw, ?_⟩
    rw [Function.invFunOn_eq hw]
    rwa [hD, mem_closedBall_zero_iff, not_le] at hwD
  have hTmem : ∀ z ∈ QuantumZipper.H, a < ‖g z‖ → z ∈ T := fun z hz h =>
    ⟨g z, ⟨mem_image_of_mem _ hz, by rwa [hD, mem_closedBall_zero_iff, not_le]⟩,
      hgi.leftInvOn_invFunOn hz⟩
  have hTc : IsPreconnected T := hfar.image _ (hinv.mono sdiff_subset)
  -- the disc and its closure, seen in the sphere
  have hnear : ∀ p ∈ half, p ∈ J.e.near (-d) → ∀ z : ℂ, pt z = τ p → ‖z‖ < a := by
    intro p _ hp z e
    rw [near_eq_preimage, neg_neg, mem_preimage, ← hτ, ← e] at hp
    obtain ⟨w, hw, e'⟩ := hp
    obtain rfl := OnePoint.coe_injective e'
    exact mem_ball_zero_iff.1 hw
  have hclose : ∀ z : ℂ, a < ‖z‖ → τ.symm (pt z) ∉ closure (J.e.near (-d)) := by
    intro z hz h
    obtain ⟨w, hw, e⟩ := closure_near_subset _ _ h
    rw [← hτ, τ.apply_symm_apply, neg_neg] at *
    obtain rfl := OnePoint.coe_injective e
    exact not_lt.2 (mem_closedBall_zero_iff.1 hw) hz
  have hpole : pole ∈ closure (pt '' T) := by
    have hcl : pole ∈ closure half := N1_1.pole_mem_closure_half
    have hfp : f pole = J.e.turn pole := ok.goal
    set E := τ ⁻¹' (pt '' Metric.closedBall (0 : ℂ) a) with hE
    have hEc : IsClosed E := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.preimage
      τ.continuous
    have hgoal : f pole ∈ Eᶜ := by
      rw [hfp]
      rintro ⟨w, -, e⟩
      rw [show τ (J.e.turn pole) = pole from τ.symm.injective (by
        rw [τ.symm_apply_apply]; rfl)] at e
      exact OnePoint.coe_ne_infty w e
    have hev : ∀ᶠ u in 𝓝[half] pole, u ∈ pt '' T := by
      have h1 : ∀ᶠ u in 𝓝[closure half] pole, f u ∈ Eᶜ :=
        (hg.2 pole hcl).eventually_mem (hEc.isOpen_compl.mem_nhds hgoal)
      filter_upwards [nhdsWithin_mono _ subset_closure h1, self_mem_nhdsWithin] with u hu huh
      obtain ⟨z, hz, rfl⟩ := huh
      refine ⟨z, hTmem z hz ?_, rfl⟩
      by_contra hle
      exact hu ⟨g z, mem_closedBall_zero_iff.2 (not_lt.1 hle), hptg z hz⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact mem_closure_of_frequently_of_tendsto (hev.frequently) (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine ⟨insert pole (pt '' T), ?_, ?_, mem_insert _ _, ?_, ?_⟩
  · exact (hTc.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hpole subset_closure)
  · refine insert_subset (closure_mono (image_mono fun z hz => (hTH z hz).1) hpole) ?_
    exact (image_mono fun z hz => (hTH z hz).1).trans subset_closure
  · have h1 : τ y ∈ half := (turn_mem_half _ _).2 hy.1
    obtain ⟨z, hz, e⟩ := h1
    have hya : a < ‖z‖ := by
      by_contra h
      refine hyd (closedBall_subset_closure_near _ _ ?_)
      rw [neg_neg]
      exact ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h), e⟩
    have hyW := hy.2
    rw [near_eq_preimage, neg_neg, mem_preimage, ← hτ, ← e] at hyW
    obtain ⟨w, hw, e'⟩ := hyW
    obtain rfl := OnePoint.coe_injective e'
    obtain ⟨u, hu, eu⟩ := hwin w hz (mem_ball_zero_iff.1 hw)
    refine ⟨pt u, mem_insert_of_mem _ (mem_image_of_mem _ (hTmem u hu (eu ▸ hya))), τ.injective ?_⟩
    rw [← hptg u hu, eu, e]
  · rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hn
    obtain rfl | ⟨z, hz, rfl⟩ := hu
    · rw [show f pole = J.e.turn pole from ok.goal, near_eq_preimage, mem_preimage, ← hτ,
        show τ (J.e.turn pole) = pole from τ.symm.injective (by rw [τ.symm_apply_apply]; rfl)] at hn
      obtain ⟨w, -, e⟩ := hn
      exact OnePoint.coe_ne_infty w e
    · obtain ⟨hzH, hza⟩ := hTH z hz
      exact not_lt.2 hza.le (hnear _ (hfh z hzH) hn (g z) (hptg z hzH))

end Chord

/-! ### The model -/

/-- **The model of the walk-free departure.** One alternative chord `a`, one core and one gate, in
the coordinates of the box; no flank occurs. `W` is the window of the end, the half disc of radius
`exp (20 L)`. -/
def FreeModel (J : Junction) (r : Side → ℝ) : Prop :=
  ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
    ∃ (a : ChordData) (core : SphereMap) (gate : Fin 1 → Gate),
      let F := (J.box .free).F
      let Q : Partition 1 := ⟨a, core, gate⟩
      let W := J.e.near (-(20 * J.L))
      -- the alternative chord, the gate and the reverse comparison
      (Partition.validW Q N B δ ∧
        a.launch = F.point ∧
        F.changes a r δ ∧
        (∀ c, F.front c → a.launch = c.start → F.small.beyond a (fun _ => 0) δ c) ∧
        (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
          E.before.d = a.reverse ∧ E.alt.d = F.fixed ∧ E.shieldsAll F.rear) ∧
        ((∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
          ∀ c ∈ F.K, ∀ u, F.rear u → F.segment u = c →
            (J.box .free).X.longer.beyond a.reverse (r ∘ Side.opp) δ u) ∧
        (∀ i, |level (a.f (gate i rCenter))| ≤ H)) ∧
      -- the images of the alternative chart
      (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ a.region ∧ a.f pole ∈ K ∧
        (∃ q ∈ fitDom Q, a.f q ∈ half) ∧
        (∀ q ∈ fitDom Q, a.f q ∈ W) ∧
        (∀ q ∈ fitDom Q, a.f q ∈ K → a.f q ∉ half ∧ IsPreconnected (K \ {a.f q}))) ∧
      -- the line
      (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
        a.f (realPt y) ∉ closure (departSide J.e s.opp).physicalRay ∧
        a.f (realPt y) ≠ J.e.turn (pt 0) ∧ a.f (realPt y) ≠ J.e.turn pole ∧
        a.w.cum s |y| = r s) ∧
      -- the goal is cut off by the gate
      (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
        ∃ d < 20 * J.L, a.f '' (gate i '' transverse) ⊆ J.e.near (-d) ∧
          a.f (gate i (1 + rCenter)) ∈ half ∩ W ∧
          a.f (gate i (1 + rCenter)) ∉ closure (J.e.near (-d))) ∧
      -- the fronts
      (∀ c : Curve, F.front c → c.trace ⊆ closure half → c.start = J.e.turn (pt 0) →
        c.trace ⊆ W) ∧
      (∀ c : Curve, F.front c → c.trace ⊆ W ∩ closure half → c.start = J.e.turn (pt 0) →
        c.Simple → ∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
          c'.map a.f = c) ∧
      (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half → F.front (c.map a.f) →
        c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded)

/-- **The walk-free departure from its model**: the body of `DepartureDesign` for `Shape.free`,
with a chord, a core and a gate which do not depend on the key. -/
theorem departureDesign_free (J : Junction) (hJ : J.OK) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ)
    (h : FreeModel J r) : ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate),
        Measurable alt ∧
        ∀ x : DepChord, x.OK J .free r N₀ B₀ →
          let k := x.key J
          let Q := altPart alt core gate k
          (Partition.validW Q N B δ ∧
            (alt k).launch = (J.box .free).F.point ∧
            (J.box .free).F.changes (alt k) r δ ∧
            (∀ c, (J.box .free).F.front c → (alt k).launch = c.start →
              (J.box .free).F.small.beyond (alt k) (fun _ => 0) δ c) ∧
            (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
              E.before.d = (alt k).reverse ∧ E.alt.d = (J.box .free).F.fixed ∧
              E.shieldsAll (J.box .free).F.rear) ∧
            (Shape.free = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box .free).F.K, ∀ u, (J.box .free).F.rear u →
                (J.box .free).F.segment u = c →
                (J.box .free).X.longer.beyond (alt k).reverse (r ∘ Side.opp) δ u) ∧
            (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
          (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ (alt k).region ∧ (alt k).f pole ∈ K ∧
            (∃ q ∈ fitDom Q, (alt k).f q ∈ (x.zoomed J .free).region) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∉ closure (depCut J .free x \ K)) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∈ K →
              (alt k).f q ∈ depCut J .free x ∧ IsPreconnected (K \ {(alt k).f q}))) ∧
          (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
            (alt k).f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
            (alt k).f (realPt y) ∉ depFlank J .free x s.opp ∧
            (alt k).f (realPt y) ≠ (x.zoomed J .free).launch ∧
            (alt k).f (realPt y) ≠ (x.zoomed J .free).goal ∧
            (alt k).w.cum s |y| = r s) ∧
          (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
            ∃ S : Set Sph, IsPreconnected S ∧ S ⊆ closure half ∧ pole ∈ S ∧
              (∃ u ∈ S, (x.zoomed J .free).f u = (alt k).f (gate k i (1 + rCenter))) ∧
              Disjoint ((x.zoomed J .free).f '' S) ((alt k).f '' (gate k i '' transverse))) ∧
          (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
            ((J.box .free).F.front (c.map (alt k).f) →
              c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded) ∧
            ((J.box .free).F.front (c.map (x.zoomed J .free).f) →
              (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
                c'.map (alt k).f = c.map (x.zoomed J .free).f ∧
                (x.zoomed J .free).f '' c.trace ⊆ (alt k).f '' c'.trace) ∧
              ∀ u ∈ c.trace, ∀ v ∈ closure half,
                (x.zoomed J .free).f v = (x.zoomed J .free).f u → v = u)) := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, a, core, gate, hA, hIm, hLine, hGoal, hFr1, hFr2, hFr3⟩ := h
  refine ⟨N, B, δ, H, hB, hδ, hH, fun _ => a, fun _ => core, fun _ => gate, measurable_const,
    fun x ok => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hA
  refine ⟨⟨h1, h2, h3, h4, h5, fun _ => h6, h7⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨K, hK, hKh, hKc, hKp, ⟨q, hq, hqh⟩, hW, hKq⟩ := hIm
    refine ⟨K, hK, hKh, hKc, hKp, ⟨q, hq, window_subset hJ ok ⟨hqh, hW q hq⟩⟩,
      fun q hq hcl => ?_, fun q hq hqK => ?_⟩
    · obtain ⟨z, hzW, hz, hzK⟩ := mem_closure_iff.1 hcl _ (isOpen_near _ _) (hW q hq)
      have hzh : z ∈ half := by
        by_contra h
        exact hzK (hKh h)
      rw [depCut_eq] at hz
      obtain hz | hz := hz
      · exact hz hzh
      · obtain ⟨t, ht⟩ := mem_iUnion.1 hz
        exact physicalRay_compl_half t (free_window ok t ⟨ht, hzW⟩) hzh
    · exact ⟨halfCompl_subset_depCut J .free x (hKq q hq hqK).1, (hKq q hq hqK).2⟩
  · intro s y hy hfit
    obtain ⟨l1, l2, l3, l4⟩ := hLine s y hy hfit
    have hW : a.f (realPt y) ∈ J.e.near (-(20 * J.L)) := by
      obtain ⟨-, -, -, -, -, -, hW, -⟩ := hIm
      exact hW _ hfit
    refine ⟨hW, fun hf => l1 ?_, ?_, ?_, l4⟩
    · refine free_window ok _ ⟨?_, hW⟩
      exact hf
    · rwa [show (x.zoomed J .free).launch = J.e.turn (pt 0) from ok.launch]
    · rwa [show (x.zoomed J .free).goal = J.e.turn pole from ok.goal]
  · obtain ⟨hp, i, hi, d, hd, hwall, hfar, hfar'⟩ := hGoal
    obtain ⟨S, hSc, hSh, hSp, hSu, hSd⟩ := free_far hJ ok hd hfar hfar'
    exact ⟨hp, i, hi, S, hSc, hSh, hSp, hSu, hSd.mono_right hwall⟩
  · intro c hc hc0 hch
    refine ⟨hFr3 c hc hc0 hch, fun hfront => ?_⟩
    have hg := ok.good.2.1
    have hcont : ContinuousOn (x.zoomed J .free).f c.trace := hg.2.mono hch
    have htr : (c.map (x.zoomed J .free).f).trace = (x.zoomed J .free).f '' c.trace :=
      N53_2Fin.trace_map_on hcont
    have hst : (c.map (x.zoomed J .free).f).start = J.e.turn (pt 0) := by
      rw [N53_2Fin.start_map_on hcont, hc0]
      exact ok.launch
    have hcl : (c.map (x.zoomed J .free).f).trace ⊆ closure half := by
      rw [htr]
      rintro _ ⟨u, hu, rfl⟩
      exact free_maps_closure ok (hch hu)
    have hW : (c.map (x.zoomed J .free).f).trace ⊆ J.e.near (-(20 * J.L)) :=
      hFr1 _ hfront hcl hst
    have huniq : ∀ u ∈ c.trace, ∀ v ∈ closure half,
        (x.zoomed J .free).f v = (x.zoomed J .free).f u → v = u := fun u hu v hv e =>
      free_unique hJ ok (hch hu) hv (hW (htr.symm ▸ mem_image_of_mem _ hu)) e
    have htc : IsCompact c.trace :=
      isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)
    have hsim : (c.map (x.zoomed J .free).f).Simple :=
      (N27_4.map_simple_trace htc subset_rfl hcont
        (fun u hu v hv e => huniq v hv u (hch hu) e) hc).1
    obtain ⟨c', hc's, hc'0, hc'h, hc'e⟩ := hFr2 _ hfront (subset_inter hW hcl) hst hsim
    refine ⟨⟨c', hc's, hc'0, hc'h, hc'e, ?_⟩, huniq⟩
    have htr' : (c'.map a.f).trace = a.f '' c'.trace :=
      N53_2Fin.trace_map_on (h1.1.2.1.2.mono hc'h)
    show (x.zoomed J .free).f '' c.trace ⊆ a.f '' c'.trace
    rw [← htr, ← htr', hc'e]

/-- The same, where the model may use a chord of the walk-free departure: without one there is
nothing to compare. -/
theorem departureDesign_free_of_chord (J : Junction) (hJ : J.OK) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ)
    (h : (∃ x : DepChord, x.OK J .free r N₀ B₀) → FreeModel J r) :
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate),
        Measurable alt ∧
        ∀ x : DepChord, x.OK J .free r N₀ B₀ →
          let k := x.key J
          let Q := altPart alt core gate k
          (Partition.validW Q N B δ ∧
            (alt k).launch = (J.box .free).F.point ∧
            (J.box .free).F.changes (alt k) r δ ∧
            (∀ c, (J.box .free).F.front c → (alt k).launch = c.start →
              (J.box .free).F.small.beyond (alt k) (fun _ => 0) δ c) ∧
            (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
              E.before.d = (alt k).reverse ∧ E.alt.d = (J.box .free).F.fixed ∧
              E.shieldsAll (J.box .free).F.rear) ∧
            (Shape.free = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box .free).F.K, ∀ u, (J.box .free).F.rear u →
                (J.box .free).F.segment u = c →
                (J.box .free).X.longer.beyond (alt k).reverse (r ∘ Side.opp) δ u) ∧
            (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
          (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ (alt k).region ∧ (alt k).f pole ∈ K ∧
            (∃ q ∈ fitDom Q, (alt k).f q ∈ (x.zoomed J .free).region) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∉ closure (depCut J .free x \ K)) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∈ K →
              (alt k).f q ∈ depCut J .free x ∧ IsPreconnected (K \ {(alt k).f q}))) ∧
          (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
            (alt k).f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
            (alt k).f (realPt y) ∉ depFlank J .free x s.opp ∧
            (alt k).f (realPt y) ≠ (x.zoomed J .free).launch ∧
            (alt k).f (realPt y) ≠ (x.zoomed J .free).goal ∧
            (alt k).w.cum s |y| = r s) ∧
          (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
            ∃ S : Set Sph, IsPreconnected S ∧ S ⊆ closure half ∧ pole ∈ S ∧
              (∃ u ∈ S, (x.zoomed J .free).f u = (alt k).f (gate k i (1 + rCenter))) ∧
              Disjoint ((x.zoomed J .free).f '' S) ((alt k).f '' (gate k i '' transverse))) ∧
          (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
            ((J.box .free).F.front (c.map (alt k).f) →
              c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded) ∧
            ((J.box .free).F.front (c.map (x.zoomed J .free).f) →
              (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
                c'.map (alt k).f = c.map (x.zoomed J .free).f ∧
                (x.zoomed J .free).f '' c.trace ⊆ (alt k).f '' c'.trace) ∧
              ∀ u ∈ c.trace, ∀ v ∈ closure half,
                (x.zoomed J .free).f v = (x.zoomed J .free).f u → v = u)) := by
  by_cases hx : ∃ x : DepChord, x.OK J .free r N₀ B₀
  · exact departureDesign_free J hJ r N₀ B₀ (h hx)
  · exact ⟨0, 1, 1, 1, one_pos, one_pos, one_pos, fun _ => default, fun _ => id,
      fun _ _ _ => default, measurable_const, fun x ok => absurd ⟨x, ok⟩ hx⟩

end Lib.N11_4F
end IGBlueprint
