import IGBlueprint.Lib.N11_4ArrivalDesign
import IGBlueprint.Lib.N11_4DepartureDesign
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N11_3FinGeo
import IGBlueprint.Lib.N15_3Sole
import IGBlueprint.Lib.N14_1RecordLimit

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R
open MeasureTheory Set Filter Topology Complex

noncomputable section

/-- From the coordinates of `nearArc (J.deep D)` to the coordinates of the box of the shape `κ`. -/
def flankShift (J : Junction) (κ : Shape) : Sph ≃ₜ Sph :=
  dilationHomeo (Real.exp_pos
    (-(J.e.sign * ((J.box κ).off - ((max J.a J.b : ℕ) : ℝ) * J.L)))).ne'

namespace Window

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

theorem hit {c : Curve} {A : Set Sph} (hA : IsClosed A) (h : c.firstTime A < 1) :
    c.run (c.firstTime A) ∈ A := by
  have h1 : IsClosed {t | t ∈ unitInterval ∧ c.run t ∈ A} :=
    (N11_3Fin.run_cont c).preimage_isClosed_of_isClosed isClosed_Icc hA
  have h2 : c.firstTime A ∈ insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ A} := by
    have h3 : IsClosed (insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ A}) := by
      rw [insert_eq]
      exact isClosed_singleton.union h1
    refine h3.csInf_mem (insert_nonempty _ _) ⟨0, ?_⟩
    rintro x (rfl | hx)
    exacts [zero_le_one, hx.1.1]
  rcases h2 with h2 | h2
  · exact absurd h2 h.ne
  · exact h2.2

/-- The change of height by `h` at the end `e`. -/
def M (e : End) (h : ℝ) : Sph → Sph := dilation (Real.exp (-(e.sign * h)))

theorem M_cont (e : End) (h : ℝ) : Continuous (M e h) :=
  (dilationHomeo (Real.exp_pos (-(e.sign * h))).ne').continuous

theorem M_near (e : End) (h d : ℝ) (w : Sph) : M e h w ∈ e.near d ↔ w ∈ e.near (d + h) :=
  near_dil e h d w

theorem dil_dil (a b : ℝ) (p : Sph) : dilation a (dilation b p) = dilation (a * b) p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show OnePoint.some ((a : ℂ) * ((b : ℂ) * z)) = OnePoint.some (((a * b : ℝ) : ℂ) * z)
    rw [ofReal_mul, mul_assoc]

theorem M_M (e : End) (a b : ℝ) (p : Sph) : M e a (M e b p) = M e (a + b) p := by
  unfold M
  rw [dil_dil, ← Real.exp_add]
  congr 2
  ring_nf

theorem low_mono {h h' : ℝ} (hh : h ≤ h') {p : Sph} (hp : low h p) : low h' p :=
  Or.imp id (And.imp id fun hl => lt_of_lt_of_le hl hh) hp

theorem near_mono (e : End) {d d' : ℝ} (hd : d' ≤ d) {p : Sph} (hp : p ∈ e.near d) :
    p ∈ e.near d' :=
  low_mono (neg_le_neg hd) hp

theorem not_near (e : End) {d d' : ℝ} (hd : d' ≤ d) {p : Sph} (hp : p ∉ e.near d') : p ∉ e.near d :=
  fun h => hp (near_mono e hd h)

theorem not_near_level (e : End) {d : ℝ} {p : Sph} (hp : p ∈ extendedLevel e (-d)) :
    p ∉ e.near (-d) := by
  intro hn
  have hn' : low (- -d) (e.turn p) := hn
  rw [neg_neg] at hn'
  have hp' : p ∈ atLevel (e.sign * -d) := hp
  cases e
  · have h : End.bottom.sign * -d = d := by simp [End.sign]
    rw [h] at hp'
    exact hp'.2 hn'
  · have h : End.top.sign * -d = -d := by simp [End.sign]
    rw [h] at hp'
    have ht : End.top.turn p = exchange p := rfl
    rw [ht] at hn'
    induction p using OnePoint.rec with
    | infty => exact hp'.1 (Or.inl rfl)
    | coe z =>
      by_cases hz : z = 0
      · subst hz; exact hp'.2 (Or.inl rfl)
      have e1 : exchange (OnePoint.some z) = pt (-z⁻¹) := by
        simp [exchange, invert, hz, dilation, atInfinity, pt]
      rw [e1] at hn'
      rcases hn' with h0 | ⟨-, hl⟩
      · exact neg_ne_zero.2 (inv_ne_zero hz) (OnePoint.coe_injective h0)
      refine hp'.1 (Or.inr ⟨fun h0 => hz (OnePoint.coe_injective h0), ?_⟩)
      have hl' : Real.log ‖-z⁻¹‖ < d := hl
      rw [norm_neg, norm_inv, Real.log_inv] at hl'
      show -d < Real.log ‖z‖
      linarith

/-- A path on a new clock: what holds on the clock of `G` holds on the clock of the curve. -/
theorem transfer {G : ℝ → Sph} (hG : ContinuousOn G unitInterval) {P Q : Sph → Prop}
    (h : ∀ u0 ∈ unitInterval, ∀ u ∈ unitInterval, u0 ≤ u → P (G u0) → Q (G u))
    (hr : ∀ u ∈ unitInterval, P (G u) → Q (G u)) :
    ∀ s0 ∈ unitInterval, ∀ s ∈ unitInterval, s0 ≤ s →
      P ((Curve.ofFun G).run s0) → Q ((Curve.ofFun G).run s) := by
  obtain ⟨φ, h1, -, -, -, -, hsur, h6⟩ := N11_1FinFin.clock_exists hG
  intro s0 hs0 s hs hss hP
  obtain ⟨u0, hu0, rfl⟩ := hsur s0 hs0
  obtain ⟨u, hu, rfl⟩ := hsur s hs
  rcases le_or_gt u0 u with hle | hlt
  · rw [h6 _ hu0] at hP; rw [h6 _ hu]; exact h u0 hu0 u hu hle hP
  · have e : φ u = φ u0 := le_antisymm (h1 hu hu0 hlt.le) hss
    rw [e, h6 _ hu0]; rw [h6 _ hu0] at hP; exact hr u0 hu0 hP

/-- A staged tail: once above `8 L`, never below `6 L`. -/
theorem staged_of_startIn {K : Set Curve} {e : End} {L : ℝ} (hL : 0 < L) (b : Curve)
    (hK : ∀ c ∈ K, Staged e L c) (hs : startIn K e (20 * L) (15 * L) b) :
    ∀ s0 ∈ unitInterval, ∀ s ∈ unitInterval, s0 ≤ s → b.run s0 ∉ e.near (-(8 * L)) →
      b.run s ∉ e.near (-(6 * L)) := by
  obtain ⟨t, ht, hmem, -, htail⟩ := hs
  intro s0 hs0 s hs hss h0
  have h6 : b.run s0 ∉ e.near (-(6 * L)) := not_near e (by linarith) h0
  rcases lt_or_ge t s with hts | hst
  · exact not_near e (by linarith) (htail s ⟨hts.le, hs.2⟩)
  rcases ht.1.eq_or_lt with h | htpos
  · have h1 : s = s0 := le_antisymm (le_trans hst (h ▸ hs0.1)) hss
    rwa [h1]
  set G : ℝ → Sph := fun x => b.run (0 + (t - 0) * x) with hGdef
  have hGc : ContinuousOn G unitInterval :=
    N11_3Fin.seg_cont (N11_3Fin.run_cont b) N11_3Fin.I0 ht
  have hc : b.part 0 t = Curve.ofFun G := rfl
  obtain ⟨φ, h1, -, h3, -, -, -, h7⟩ := N11_1FinFin.clock_exists hGc
  have hx : ∀ r ∈ unitInterval, r ≤ t → r / t ∈ unitInterval ∧ G (r / t) = b.run r := by
    intro r hr hrt
    refine ⟨⟨div_nonneg hr.1 htpos.le, (div_le_one htpos).2 hrt⟩, ?_⟩
    simp only [hGdef, sub_zero, zero_add]
    rw [mul_div_cancel₀ _ htpos.ne']
  obtain ⟨m0, e0⟩ := hx s0 hs0 (hss.trans hst)
  obtain ⟨m1, e1⟩ := hx s hs hst
  have hst' := (hK _ hmem).2 (φ (s0 / t)) (h3 m0) (φ (s / t)) (h3 m1)
    (h1 m0 m1 (div_le_div_of_nonneg_right hss htpos.le))
  rw [hc, h7 _ m0, h7 _ m1, e0, e1] at hst'
  exact hst' h0

/-- The part of the sphere off the upper half plane holds the physical rays. -/
theorem ray_subset (t : Side) : closure t.physicalRay ⊆ halfᶜ := by
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  refine closure_minimal ?_ hhalf.isClosed_compl
  rintro _ ⟨y, -, rfl⟩ ⟨w, hw, e'⟩
  obtain rfl := OnePoint.coe_injective e'
  exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hw)

/-- What the labels of a flank and of a box give. -/
structure Good (J : Junction) (P : Piece) : Prop where
  off0 : 0 ≤ P.off
  off1 : P.off ≤ J.L
  valid : P.X.B.valid
  low : ∀ c, halfChord c → c.Simple → P.X.uses J.e false c →
    (P.X.B.toV (J.e.outward c)).trace ⊆ J.e.near (-J.L)
  staged : ∀ c ∈ P.K, Staged J.e J.L c

variable {J : Junction} (hJ : J.OK)
include hJ

theorem max_le_one : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by
  exact_mod_cast max_le hJ.small.1 hJ.small.2.1

theorem good_mid : Good J J.midPiece := by
  have hv := hJ.valid.1 J.i
  have ha : ((J.a : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hJ.pos.le, mul_le_of_le_one_left hJ.pos.le ha, hv.1,
    fun c h1 h2 h3 => (hv.2.2.2.2.2.1 c h1 h2 h3).1, fun c hc => ?_⟩
  exact ((hJ.central.midCompact J.i).2 c hc).2.2.2.2.1

theorem good_edge (s : Side) (hw : J.e.wallValue (J.p.wall s) ≠ 0) : Good J (J.edgePiece s) := by
  have hv := hJ.valid.2.1 J.h s hw
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hJ.pos.le, mul_le_of_le_one_left hJ.pos.le (max_le_one hJ),
    hv.1, fun c h1 h2 h3 => (hv.2.2.2.2.2.1 c h1 h2 h3).1, fun c hc => ?_⟩
  exact ((hJ.central.edgeCompact J.h s hw).2 c hc).2.2.2.1

theorem good_box (κ : Shape) (hκ : J.allows κ) : Good J (J.box κ) := by
  cases κ with
  | redraw => exact good_mid hJ
  | walk s => exact good_edge hJ s hκ
  | free => exact good_mid hJ

theorem good_flank (κ : Shape) (t : Side) (P : Piece) (h : J.flank κ t = some P) : Good J P := by
  cases κ with
  | redraw =>
    simp only [Junction.flank] at h
    split at h
    · rename_i hw
      exact Option.some.inj h ▸ good_edge hJ t hw
    · exact absurd h (by simp)
  | walk s =>
    simp only [Junction.flank] at h
    split at h
    · exact absurd h (by simp)
    · exact Option.some.inj h ▸ good_mid hJ
  | free => simp [Junction.flank] at h

omit hJ in
theorem outward_map (e : End) (c : Curve) (h : ℝ) :
    e.outward (zoomEnd e h c) = Curve.ofFun (M e h ∘ (e.outward c).run) := by
  have hz : zoomEnd e h c = c.map (M e (h)) := rfl
  cases e
  · rfl
  · show (zoomEnd End.top h c).rev = (c.rev).map (M End.top h)
    rw [hz]
    exact N3_2.rev_map isCompact_univ (subset_univ _) (M_cont _ _).continuousOn

omit hJ in
theorem trace_map (e : End) (c : Curve) (h : ℝ) :
    (Curve.ofFun (M e h ∘ c.run)).trace = M e h '' c.trace := by
  rw [N5_2.trace_ofFun ((M_cont e h).comp_continuousOn (N11_3Fin.run_cont c)), image_comp]
  rfl

omit hJ in
theorem trace_outward (e : End) (c : Curve) : (e.outward c).trace = c.trace := by
  cases e
  · rfl
  · exact N14_1.trace_rev_eq c

/-- Once a flank has been above `19 L` of its label, it stays above `6 L`. -/
theorem flank_high (P : Piece) (hP : Good J P) (z : Curve) (hu : Uses P.X J.e z)
    (hs : startIn P.K J.e (20 * J.L) (15 * J.L) (centralPart P.X J.e z)) :
    ∀ s0 ∈ unitInterval, ∀ s ∈ unitInterval, s0 ≤ s → (J.e.outward z).run s0 ∉ J.e.near (-(19 * J.L)) →
      (J.e.outward z).run s ∉ J.e.near (-(6 * J.L)) := by
  have hL := hJ.pos
  set a := J.e.outward z with ha
  have haC := N11_3Fin.run_cont a
  obtain ⟨T, σ, c, -, -⟩ := N11_3Fin.exists_cut hP.valid a
  have hσ : σ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hf : P.X.B.fromV a = N11_3Fin.seg a.run σ 1 := by
    unfold EndBox.fromV; rw [c.toV]
    have h := N11_3Fin.seg_after (F := a.run) haC N11_3Fin.I0 N11_3Fin.I1 hσ
    rw [← N11_3Fin.seg_run a, show (0:ℝ)+(1-0)*σ = σ by ring] at h
    exact h
  have hlow : ∀ s ∈ unitInterval, s ≤ σ → a.run s ∈ J.e.near (-J.L) := by
    intro s hs hsσ
    have := hP.low z hu.1 hu.2.1 hu.2.2
    rw [← ha, c.toV, N11_3Fin.seg_trace haC N11_3Fin.I0 hσ] at this
    exact this ⟨s, by rw [uIcc_of_le hσ.1]; exact ⟨hs.1, hsσ⟩, rfl⟩
  have hst := staged_of_startIn hL (centralPart P.X J.e z) hP.staged hs
  unfold centralPart at hst
  rw [← ha, hf] at hst
  set G : ℝ → Sph := fun x => a.run (σ + (1 - σ) * x) with hGdef
  have hGc : ContinuousOn G unitInterval := N11_3Fin.seg_cont haC hσ N11_3Fin.I1
  have hb : N11_3Fin.seg a.run σ 1 = Curve.ofFun G := rfl
  obtain ⟨φ, h1, -, h3, -, -, -, h7⟩ := N11_1FinFin.clock_exists hGc
  intro s0 hs0 s hs1 hss h0
  have hσ0 : σ < s0 := by
    by_contra h
    exact h0 (near_mono J.e (by linarith) (hlow s0 hs0 (not_lt.1 h)))
  have hσ1 : 0 < 1 - σ := by linarith [hs0.2]
  have hx : ∀ r ∈ unitInterval, σ ≤ r → (r - σ) / (1 - σ) ∈ unitInterval ∧ G ((r - σ) / (1 - σ)) = a.run r := by
    intro r hr hσr
    refine ⟨⟨div_nonneg (by linarith) hσ1.le, (div_le_one hσ1).2 (by linarith [hr.2])⟩, ?_⟩
    simp only [hGdef]
    rw [mul_div_cancel₀ _ hσ1.ne', add_sub_cancel]
  obtain ⟨m0, e0⟩ := hx s0 hs0 hσ0.le
  obtain ⟨m1, e1⟩ := hx s hs1 (hσ0.le.trans hss)
  have := hst (φ _) (h3 m0) (φ _) (h3 m1)
    (h1 m0 m1 (div_le_div_of_nonneg_right (by linarith) hσ1.le))
  rw [hb, h7 _ m0, h7 _ m1, e0, e1] at this
  exact this (not_near J.e (by linarith) h0)

/-- A flank beyond its near arc is outside the window of the box. -/
theorem flank_window (κ : Shape) (hκ : J.allows κ) (t : Side) (D : ℝ) (c : Curve)
    (hf : J.flankOK (J.flank κ t) t D (D + (J.box κ).off) c) (p : Sph) (hp : p ∈ c.trace)
    (hn : M J.e (D + (J.box κ).off) p ∈ J.e.near (-(4 * J.L))) :
    p ∈ halfᶜ ∨ M J.e (J.deep D) p ∈ (J.nearArc (J.deep D) c).trace := by
  have hL := hJ.pos
  have hbox := good_box hJ κ hκ
  cases hfl : J.flank κ t with
  | none =>
    rw [hfl] at hf
    left
    refine ray_subset t (hf ⟨hp, ?_⟩)
    exact near_mono J.e (by linarith) ((M_near _ _ _ _).1 hn)
  | some P =>
    rw [hfl] at hf
    right
    have hP := good_flank hJ κ t P hfl
    have hm1 : ((max J.a J.b : ℕ) : ℝ) * J.L ≤ J.L := mul_le_of_le_one_left hL.le (max_le_one hJ)
    set a := J.e.outward c with ha
    have haC := N11_3Fin.run_cont a
    have hcont : ∀ h, ContinuousOn (M J.e h ∘ a.run) unitInterval :=
      fun h => (M_cont J.e h).comp_continuousOn haC
    -- the flank in the coordinates of its label, on the clock of `a`
    have hfar : ∀ u0 ∈ unitInterval, ∀ u ∈ unitInterval, u0 ≤ u →
        a.run u0 ∉ J.e.near (-(19 * J.L) + (D + P.off)) → a.run u ∉ J.e.near (-(6 * J.L) + (D + P.off)) := by
      intro u0 hu0 u hu huu h0
      have hh := flank_high hJ P hP (zoomEnd J.e (D + P.off) c) hf.1 hf.2
      rw [outward_map, ← ha] at hh
      obtain ⟨φ, h1, -, h3, -, -, -, h7⟩ := N11_1FinFin.clock_exists (hcont (D + P.off))
      have := hh (φ u0) (h3 hu0) (φ u) (h3 hu) (h1 hu0 hu huu)
      rw [h7 _ hu0, h7 _ hu] at this
      exact fun k => this (fun k' => h0 ((M_near _ _ _ _).1 k')) ((M_near _ _ _ _).2 k)
    unfold Junction.nearArc
    rw [outward_map, ← ha]
    set A := extendedLevel J.e (-(20 * J.L)) with hA
    have hAc : IsClosed A := N14_1.isClosed_atLevel _
    set y := Curve.ofFun (M J.e (J.deep D) ∘ a.run) with hy
    have hmem : M J.e (J.deep D) p ∈ y.trace := by
      rw [hy, trace_map, ha, trace_outward]; exact mem_image_of_mem _ hp
    obtain ⟨s, hs, hsp⟩ := hmem
    rw [N15_3Acc.trace_through_eq]
    refine ⟨s, ⟨hs.1, ?_⟩, hsp⟩
    by_contra hlt
    rw [not_le] at hlt
    have hmemf := N15_3G1Cut.firstTime_mem y A
    have hfA : y.run (y.firstTime A) ∈ A :=
      hit hAc (hlt.trans_le hs.2)
    have h20 : y.run (y.firstTime A) ∉ J.e.near (-(20 * J.L)) := not_near_level J.e hfA
    have key := transfer (G := M J.e (J.deep D) ∘ a.run) (hcont _)
      (P := fun q => q ∉ J.e.near (-(20 * J.L)))
      (Q := fun q => q ∉ J.e.near (-(4 * J.L) + (J.box κ).off - ((max J.a J.b : ℕ) : ℝ) * J.L))
      (fun u0 hu0 u hu huu h0 => by
        rw [Function.comp, M_near] at h0 ⊢
        have h1 := hfar u0 hu0 u hu huu (not_near J.e
          (by unfold Junction.deep; linarith [hP.off0, hm1]) h0)
        exact not_near J.e (by unfold Junction.deep; linarith [hP.off1, hbox.off0]) h1)
      (fun u _ h0 => by
        exact not_near J.e (by linarith [hbox.off0, hm1]) h0)
      (y.firstTime A) hmemf s hs hlt.le h20
    rw [← hy, hsp, M_near] at key
    exact key (near_mono J.e
      (by unfold Junction.deep; linarith) ((M_near _ _ _ _).1 hn))

omit hJ in
theorem through_sub (c : Curve) (A : Set Sph) : (c.through A).trace ⊆ c.trace :=
  (N15_3G1Cut.trace_through_subset c A).trans
    (image_mono (Icc_subset_Icc_right (N15_3G1Cut.firstTime_mem c A).2))

omit hJ in
/-- What a path keeps beyond a first hit lies in its part up to the hit. -/
theorem through_covers {y : Curve} {A S : Set Sph} (hA : IsClosed A)
    (h : ∀ f ∈ unitInterval, ∀ s ∈ unitInterval, f ≤ s → y.run f ∈ A → y.run s ∉ S) :
    y.trace ∩ S ⊆ (y.through A).trace := by
  rintro w ⟨⟨s, hs, rfl⟩, hn⟩
  rw [N15_3Acc.trace_through_eq]
  refine ⟨s, ⟨hs.1, ?_⟩, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  exact h _ (N15_3G1Cut.firstTime_mem y A) s hs hlt.le
    (hit hA (hlt.trans_le hs.2)) hn


omit hJ in
theorem shift_deep (κ : Shape) (D : ℝ) (p : Sph) :
    flankShift J κ (M J.e (J.deep D) p) = M J.e (D + (J.box κ).off) p := by
  show M J.e ((J.box κ).off - ((max J.a J.b : ℕ) : ℝ) * J.L) (M J.e (J.deep D) p) = _
  rw [M_M]
  congr 1
  unfold Junction.deep
  ring

omit hJ in
theorem nearArc_sub (D : ℝ) (c : Curve) :
    (J.nearArc (J.deep D) c).trace ⊆ M J.e (J.deep D) '' c.trace := by
  unfold Junction.nearArc
  refine (through_sub _ _).trans ?_
  rw [outward_map, trace_map, trace_outward]

end Window

open Window in
theorem depCut_window (J : Junction) (hJ : J.OK) (κ : Shape) (hκ : J.allows κ) (r : Side → ℝ)
    (N₀ : ℕ) (B₀ : ℝ) (x : DepChord) (ok : x.OK J κ r N₀ B₀) :
    depCut J κ x ∩ J.e.near (-(4 * J.L)) =
      (halfᶜ ∪ ⋃ t, flankShift J κ '' ((x.key J).1 t).trace) ∩ J.e.near (-(4 * J.L)) := by
  have hhalf : ∀ p ∈ halfᶜ, M J.e (x.D + (J.box κ).off) p ∈ halfᶜ := fun p hp => by
    have h : depShift J κ x p ∈ depShift J κ x '' halfᶜ := mem_image_of_mem _ hp
    rwa [depShift_compl_half] at h
  have hkey : ∀ t, (x.key J).1 t = J.nearArc (J.deep x.D) (x.c t) := fun _ => rfl
  ext z
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hn⟩
    refine ⟨?_, hn⟩
    rcases hp with hp | hp
    · exact Or.inl (hhalf p hp)
    obtain ⟨t, hp⟩ := mem_iUnion.1 hp
    rcases flank_window hJ κ hκ t x.D (x.c t) (ok.flanks t) p hp hn with h | h
    · exact Or.inl (hhalf p h)
    exact Or.inr (mem_iUnion.2 ⟨t, _, h, shift_deep κ x.D p⟩)
  · rintro ⟨hz, hn⟩
    refine ⟨?_, hn⟩
    rcases hz with hz | hz
    · exact halfCompl_subset_depCut J κ x hz
    obtain ⟨t, w, hw, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨p, hp, rfl⟩ := nearArc_sub x.D (x.c t) hw
    rw [shift_deep]
    exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨t, hp⟩))

open Window in
theorem arrCut_window (J : Junction) (hJ : J.OK) (κ : Shape) (hκ : J.allows κ) (r : Side → ℝ)
    (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord) (ok : x.OK J κ r N₀ B₀) :
    arrCut J κ x ∩ J.e.near (-(4 * J.L)) =
      (halfᶜ ∪ ((⋃ t, flankShift J κ '' ((x.key J κ).1 t).trace) ∪ ((x.key J κ).2).trace)) ∩
        J.e.near (-(4 * J.L)) := by
  have hL := hJ.pos
  have hhalf : M J.e (x.D + (J.box κ).off) '' halfᶜ = halfᶜ :=
    depShift_compl_half J κ ⟨x.D, x.d, x.c⟩
  set h := x.D + (J.box κ).off with hh
  have hshift : ∀ p, arrShift J κ x p = M J.e h p := fun _ => rfl
  have hback : x.back J κ = Curve.ofFun (M J.e h ∘ x.P.rev.run) := rfl
  have htr : (x.back J κ).trace = M J.e h '' x.P.trace := by
    rw [hback, trace_map, N14_1.trace_rev_eq]
  have hslit : (x.key J κ).2 = (x.back J κ).through (extendedLevel J.e (-(20 * J.L))) := rfl
  have hcov : (x.back J κ).trace ∩ J.e.near (-(4 * J.L)) ⊆ ((x.key J κ).2).trace := by
    rw [hslit]
    refine through_covers (N14_1.isClosed_atLevel _) fun f hf s hs hfs hfA hn => ?_
    exact staged_of_startIn hL _ (good_box hJ κ hκ).staged ok.central f hf s hs hfs
      (not_near J.e (by linarith) (not_near_level J.e hfA)) (near_mono J.e (by linarith) hn)
  have hsl : ((x.key J κ).2).trace ⊆ (x.back J κ).trace := by
    rw [hslit]; exact through_sub _ _
  have hkey : ∀ t, (x.key J κ).1 t = J.nearArc (J.deep x.D) (x.c t) := fun _ => rfl
  have hsd : ∀ p, flankShift J κ (M J.e (J.deep x.D) p) = M J.e h p := fun p => shift_deep κ x.D p
  ext z
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hn⟩
    refine ⟨?_, hn⟩
    rw [hshift] at hn ⊢
    have hH : ∀ q ∈ halfᶜ, M J.e h q ∈ halfᶜ := fun q hq => hhalf ▸ mem_image_of_mem _ hq
    rcases hp with hp | hp | hp
    · exact Or.inl (hH p hp)
    · obtain ⟨t, hp⟩ := mem_iUnion.1 hp
      rcases flank_window hJ κ hκ t x.D (x.c t) (ok.flanks t) p hp hn with k | k
      · exact Or.inl (hH p k)
      exact Or.inr (Or.inl (mem_iUnion.2 ⟨t, _, k, hsd p⟩))
    · exact Or.inr (Or.inr (hcov ⟨htr ▸ mem_image_of_mem _ hp, hn⟩))
  · rintro ⟨hz, hn⟩
    refine ⟨?_, hn⟩
    rcases hz with hz | hz | hz
    · rw [← hhalf] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact mem_image_of_mem _ (Or.inl hp)
    · obtain ⟨t, w, hw, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨p, hp, rfl⟩ := nearArc_sub x.D (x.c t) hw
      rw [hsd]
      exact mem_image_of_mem _ (Or.inr (Or.inl (mem_iUnion.2 ⟨t, hp⟩)))
    · have k := hsl hz
      rw [htr] at k
      obtain ⟨p, hp, rfl⟩ := k
      exact mem_image_of_mem _ (Or.inr (Or.inr hp))

end

end Lib.N11_4F
end IGBlueprint
