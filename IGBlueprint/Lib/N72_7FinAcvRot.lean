import IGBlueprint.Lib.N72_7FinAcvMap
import IGBlueprint.Lib.N72_7FinAcvGd
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N72_7FinAcnNear
import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N60_4FinCvr

/-!
# Node 72.7, `WinStep`: one chart for all words

The openings of two words with the same far angle differ by a rotation (`chS_rot`, `inv_rot`). So after the rotation by the tip the relation between the path and the chord uses one
chart `mb e`, a homeomorphism of the sphere; `Af`: the turned path; `Ke`: the points out of the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_2Fin.Fo (chS ze ze_im chS_cont diff_inv wp Vp)
open IGBlueprint.Lib.N61_2Fin (rotH rotH_pt rotH_pole)
open IGBlueprint.Lib.SphereTopology (toPole toPole_apply_pt invert_pt_of_ne)
open IGBlueprint.Lib.SphereRiemann (toPole_pole)

variable {e : ℝ} {b : CircleWord} {l : List ℂ} {M c : ℝ} {r : Radial}

/-- The word without marks, with the tip at the angle `0`. -/
def b0 : CircleWord := ⟨0, []⟩

theorem pole_rot : (opb b e).poleImage = cis b.w * (opb b0 e).poleImage := by
  rw [pole_opb, pole_opb, cis_mul]; show _ = cis (b.w + (0 + e)); rw [zero_add]

theorem chS_rot (q : Sph) : chS (opb b e) q = rotH b.w (chS (opb b0 e) q) := by
  induction q using OnePoint.rec with
  | infty => show pt (opb b e).poleImage = pt (cis b.w * (opb b0 e).poleImage); rw [pole_rot]
  | coe w =>
    show pt ((opb b e).poleImage * _ / _) = pt (cis b.w * ((opb b0 e).poleImage * _ / _))
    rw [pole_rot, mul_assoc, mul_div_assoc]; rfl

theorem inv_rot (v : ℂ) : (opb b0 e).inv (cis (-b.w) * v) = (opb b e).inv v := by
  have h : cis (-b.w) * cis b.w = 1 := by rw [cis_mul, neg_add_cancel]; simp [cis]
  have h1 : (opb b0 e).poleImage = cis (-b.w) * (opb b e).poleImage := by rw [pole_rot (b := b), ← mul_assoc, h, one_mul]
  show (cis (-b.w) * v * star (ze e) - (opb b0 e).poleImage * ze e) / (cis (-b.w) * v - (opb b0 e).poleImage) = (v * star (ze e) - (opb b e).poleImage * ze e) / (v - (opb b e).poleImage)
  rw [h1, mul_assoc, mul_assoc, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ (cis_ne _)]

/-- The chart as a homeomorphism of the sphere. -/
theorem exists_mb (he : e ∈ Ioo 0 (2 * π)) : ∃ F : Sph → Sph, Continuous F ∧ ∀ q ∈ closure half, F q = chS (opb b0 e) q := by
  have hz : 0 < (ze e).im := ze_im he
  set P := (opb b0 e).poleImage with hP
  have hP0 : P ≠ 0 := by rw [hP, pole_opb]; exact cis_ne _
  have hd : star (ze e) - ze e ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have ha : P * (star (ze e) - ze e) ≠ 0 := mul_ne_zero hP0 hd
  set A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ _ ha).trans (Homeomorph.addRight P) with hA
  refine ⟨fun q => A.onePointCongr (toPole (star (ze e)) q), A.onePointCongr.continuous.comp (toPole _).continuous, fun q hq => ?_⟩
  rcases N5_3Fin.closed_half_cases hq with rfl | ⟨w, hw, rfl⟩
  · beta_reduce
    rw [toPole_pole]
    show pt (P * (star (ze e) - ze e) * 0 + P) = pt P
    rw [mul_zero, zero_add]
  · have hn : w - star (ze e) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this; linarith
    beta_reduce
    rw [toPole_apply_pt, invert_pt_of_ne hn]
    show pt (P * (star (ze e) - ze e) * (w - star (ze e))⁻¹ + P) = pt (P * (w - ze e) / (w - star (ze e)))
    congr 1
    field_simp
    ring

/-- **Beginnings through a chart.** -/
theorem pre_iff {A C : Curve} {F : Sph → Sph} (hF : Continuous F) : A.Prefix (C.map F) ↔ ∃ τ ∈ Icc (0 : ℝ) 1, A = (C.part 0 τ).map F := by
  obtain ⟨φ, -, h2, -, h4, -, h6⟩ := IGBlueprint.Lib.N77_3Fin.Sup.map_clock (c := C) hF.continuousOn
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := h4 t ht
    exact ⟨s, hs, (h6 s hs).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨φ τ, h2 hτ, (h6 τ hτ).symm⟩

/-! ### The turned path -/

/-- The path up to `t`, turned by the tip. -/
def Af (t : ℝ≥0) (q : CircleWord × DiskPair) : Curve := Curve.ofFun fun v => pt (cis (-q.1.w) * q.2.1.tip ((t : ℝ) * v).toNNReal)

theorem af_eq (hr : Whole r) (t : ℝ≥0) (h : DiskField) : Af t (b, (r, h)) = (r.arc t).map (rotH (-b.w)) :=
  (N47_2Fin.map_ofFun (hr.cont_arc t) (rotH (-b.w)).continuous.continuousOn).symm

theorem af_trace (hr : Whole r) (t : ℝ≥0) (h : DiskField) : (Af t (b, (r, h))).trace = (fun v => pt (cis (-b.w) * v)) '' r.trace t := by
  rw [af_eq hr, tr_map (subset_univ _) (rotH (-b.w)).continuous.continuousOn, hr.arc_trace, image_image]; rfl

theorem af_meas {m : Measure (CircleWord × DiskPair)} (h : ∀ᵐ q ∂m, Gd q.1 q.2.1) (t : ℝ≥0) : AEMeasurable (Af t) m := by
  have hb : BorelSpace Sph := PathMeasurable.sph_borel
  have mc : Measurable fun q : CircleWord × DiskPair => cis (-q.1.w) :=
    (Complex.continuous_exp.measurable.comp (Complex.measurable_ofReal.mul_const _)).comp (RMk.measurable_cw.comp measurable_fst).neg
  refine N28_2P3.aemeas_curve (E := fun (v : ℝ) (q : CircleWord × DiskPair) => pt (cis (-q.1.w) * q.2.1.tip ((t : ℝ) * v).toNNReal)) (fun u => ?_) ?_
  · have h3 := N28_2P3.aemeas_tip (P := m) (R := fun q : CircleWord × DiskPair => q.2.1) measurable_snd.fst.aemeasurable (t := fun _ => ((t : ℝ) * u).toNNReal) aemeasurable_const (by
      filter_upwards [h] with q hq
      obtain ⟨h1, h2, -⟩ := gd_good hq
      exact ⟨h2.cont, h1.tip_cont.continuousOn, fun v _ => h2.gen0 v⟩)
    exact PathMeasurable.measurable_pt.comp_aemeasurable (mc.aemeasurable.mul h3)
  · filter_upwards [h] with q hq
    obtain ⟨h1, -, -⟩ := gd_good hq
    exact OnePoint.continuous_coe.comp (continuous_const.mul (h1.tip_cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val))))

/-! ### The window -/

/-- The points out of the window. -/
def Ke (e : ℝ) (l : List ℂ) (M c : ℝ) : Set Sph := (pt '' {u : ℂ | u ≠ (opb b0 e).poleImage ∧ (opb b0 e).inv u ∈ Vp (ze e) l M c})ᶜ

theorem ke_compact : IsCompact (Ke e l M c) := by
  refine IsClosed.isCompact (IsOpen.isClosed_compl (OnePoint.isOpenMap_coe _ ?_))
  have h1 : IsOpen {u : ℂ | u ≠ (opb b0 e).poleImage} := isOpen_ne
  have h2 : ContinuousOn (opb b0 e).inv {u : ℂ | u ≠ (opb b0 e).poleImage} := fun u hu =>
    (diff_inv (o := wp b0 (ze e) [] 0 0) hu).continuousAt.continuousWithinAt
  exact h2.isOpen_inter_preimage h1 (N72_2Fin.Fo.isOpen_Vp (ze e) l M c)

theorem ke_iff (hr : Whole r) (t : ℝ≥0) (h : DiskField) : Disjoint (Af t (b, (r, h))).trace (Ke e l M c) ↔
    ∀ v ∈ r.trace t, v ≠ (opb b e).poleImage ∧ (opb b e).inv v ∈ Vp (ze e) l M c := by
  rw [af_trace hr, Ke, disjoint_compl_right_iff_subset]
  have key : ∀ v : ℂ, pt (cis (-b.w) * v) ∈ pt '' {u : ℂ | u ≠ (opb b0 e).poleImage ∧ (opb b0 e).inv u ∈ Vp (ze e) l M c} ↔
      v ≠ (opb b e).poleImage ∧ (opb b e).inv v ∈ Vp (ze e) l M c := fun v => by
    refine (OnePoint.coe_injective.mem_set_image (f := (OnePoint.some : ℂ → Sph))).trans ?_
    refine and_congr (not_congr ?_) (by rw [inv_rot])
    have h1 : (opb b0 e).poleImage = cis (-b.w) * (opb b e).poleImage := by
      rw [pole_rot (b := b), ← mul_assoc, cis_mul, neg_add_cancel]; simp [cis]
    rw [h1]
    exact mul_right_inj' (cis_ne _)
  exact ⟨fun h v hv => (key v).1 (h ⟨v, hv, rfl⟩), fun h => by rintro _ ⟨v, hv, rfl⟩; exact (key v).2 (h v hv)⟩

end IGBlueprint.Lib.N72_7Fin.Acn
