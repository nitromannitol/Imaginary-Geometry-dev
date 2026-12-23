import IGBlueprint.Lib.S2_N11_4ProtectedStroke
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N77_3FinFirstRay

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-!
# The departure chord of the protected stroke

The word clauses of `Pieces` and the field `depart` of `ChordAt`: the protected chord leaves the lower end with
the word of the wall data, the two real rays as flanks.
-/

namespace IGBlueprint.Lib.N11_4ProtectedStroke

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected

/-! ### The two rays as curves -/

private theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

/-- The ray from `0` to the pole on the side `s`: up to `±1` in the plane, then in the chart at the pole. -/
def rayFun (s : Side) (t : ℝ) : Sph :=
  if t ≤ 1/2 then pt ((s.sign * (2*t) : ℝ) : ℂ) else exchange (pt ((-s.sign * (2 - 2*t) : ℝ) : ℂ))

def rayC (s : Side) : Curve := Curve.ofFun (rayFun s)

private theorem exch {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := N33_1Fin.exchange_pt hz

private theorem ray_far (s : Side) {t : ℝ} (ht : 1/2 < t) (ht1 : t < 1) :
    rayFun s t = pt ((s.sign / (2 - 2*t) : ℝ) : ℂ) := by
  have h2 : (0:ℝ) < 2 - 2*t := by linarith
  have hs : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
  have hz : ((-s.sign * (2 - 2*t) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero (neg_ne_zero.2 hs) h2.ne')
  unfold rayFun
  rw [if_neg (not_le.2 ht), exch hz, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
  congr 2
  have : s.sign⁻¹ = s.sign := inv_eq_of_mul_eq_one_left (sign_sq s)
  rw [show -s.sign * (2 - 2*t) = -(s.sign * (2 - 2*t)) by ring, inv_neg, neg_neg, mul_inv, this, div_eq_mul_inv]

theorem continuous_rayFun (s : Side) : Continuous (rayFun s) := by
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · exact OnePoint.continuous_coe.comp (by fun_prop)
  · exact N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp (by fun_prop))
  · intro t ht
    change t = 1/2 at ht
    subst ht
    have hs : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
    have hz : ((-s.sign * (2 - 2*(1/2)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_ne_zero (neg_ne_zero.2 hs) (by norm_num))
    rw [exch hz, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
    congr 2
    have : s.sign⁻¹ = s.sign := inv_eq_of_mul_eq_one_left (sign_sq s)
    rw [show -s.sign * (2 - 2*(1/2)) = -s.sign by ring, inv_neg, neg_neg, this]
    ring

theorem rayC_trace (s : Side) : (rayC s).trace = rayFun s '' unitInterval :=
  N30_2Trace.trace_ofFun (continuous_rayFun s).continuousOn

theorem ray_sub_rayC (s : Side) : s.physicalRay ⊆ (rayC s).trace := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : 0 < s.sign * x := hx
  rw [rayC_trace]
  set r := s.sign * x with hr
  have e : s.sign * r = x := by rw [hr, ← mul_assoc, sign_sq, one_mul]
  by_cases h : r ≤ 1
  · refine ⟨r/2, ⟨by linarith, by linarith⟩, ?_⟩
    unfold rayFun
    rw [if_pos (by linarith), show (2:ℝ)*(r/2) = r by ring, e]
    rfl
  · have h1 : 1 < r := not_le.1 h
    have i0 : (0:ℝ) < r⁻¹ := inv_pos.2 hx'
    have i1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    refine ⟨1 - r⁻¹/2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [ray_far s (by linarith) (by linarith), show (2:ℝ) - 2*(1 - r⁻¹/2) = r⁻¹ by ring, div_inv_eq_mul, e]
    rfl

theorem rayC_sub_closure (s : Side) : (rayC s).trace ⊆ closure s.physicalRay := by
  rw [rayC_trace]
  have h : rayFun s '' Ioo 0 1 ⊆ s.physicalRay := by
    rintro _ ⟨t, ⟨t0, t1⟩, rfl⟩
    have hp : ∀ a : ℝ, 0 < a → (s.sign * a) ∈ s.ray := fun a ha => by
      show 0 < s.sign * (s.sign * a)
      rw [← mul_assoc, sign_sq, one_mul]
      exact ha
    by_cases h : t ≤ 1/2
    · refine ⟨s.sign * (2*t), hp _ (by linarith), ?_⟩
      unfold rayFun
      rw [if_pos h]
      rfl
    · have h2 : (0:ℝ) < 2 - 2*t := by linarith
      refine ⟨s.sign * (2 - 2*t)⁻¹, hp _ (inv_pos.2 h2), ?_⟩
      rw [ray_far s (not_le.1 h) t1, div_eq_mul_inv]
      rfl
  have e : (unitInterval : Set ℝ) = closure (Ioo 0 1) := (closure_Ioo zero_ne_one).symm
  rw [e]
  exact (image_closure_subset_closure_image (continuous_rayFun s)).trans (closure_mono h)

theorem rayC_off_half (s : Side) : Disjoint (rayC s).trace half := by
  refine Set.disjoint_left.2 fun q hq hh => ?_
  rcases N14_1.closure_physicalRay s (rayC_sub_closure s hq) with rfl | ⟨x, -, rfl⟩
  · exact N15_1.pole_notMem_half hh
  · exact N15_1.pt_notMem_half (z := (x:ℂ)) (by simp) hh

theorem half_off_rays : (half \ ⋃ t, (rayC t).trace) = half := by
  refine sdiff_eq_left.2 ?_
  exact Set.disjoint_iUnion_right.2 fun t => (rayC_off_half t).symm

/-! ### The word -/

/-- Marks away from the base point sit at distances `exp` of less than `E`. -/
theorem mark_far {p : Profile} (hp : p.valid) {k E : ℝ} (hE : p.clearEnds E) (s : Side) (m : ℝ × ℝ)
    (hm : m ∈ (p.protectedWord k).atSide s) (h0 : m.1 ≠ 0) : Real.exp (-E) < |m.1| := by
  have e : (p.protectedWord k).atSide s = p.wallWeights k abs s := by
    cases s <;> rfl
  rw [e] at hm
  unfold Profile.wallWeights at hm
  split_ifs at hm with h
  · unfold Wall.marks at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact absurd rfl h0
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    have hx' : x ∈ (p.wall s).steps.map fun x => (x.1, (fun y => avoid k + |y|) ((p.wall s).val x.1) -
        (fun y => avoid k + |y|) ((p.wall s).prior x.1)) := hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hy
    have pos : 0 < y.1 := by
      have := (hp.1 s).2 i
      rw [← hi]
      exact this
    have far : |Real.log y.1| < E := by
      have := hE.2 s i
      rw [← hi]
      exact this
    have hs : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
    show Real.exp (-E) < |s.sign * y.1|
    rw [abs_mul, hs, one_mul, abs_of_pos pos]
    calc Real.exp (-E) < Real.exp (Real.log y.1) := Real.exp_lt_exp.2 (abs_lt.1 far).1
      _ = y.1 := Real.exp_log pos
  · rcases List.mem_singleton.1 hm with rfl
    exact absurd rfl h0

/-- Below the first mark the reading is the reading at the base point. -/
theorem cum_near {w : Word} {s : Side} {a r : ℝ} (hw : ∀ m ∈ w.atSide s, m.1 ≠ 0 → a < |m.1|) (hr : 0 ≤ r)
    (hra : r ≤ a) : w.cum s r = w.cum s 0 := by
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  have hm := List.get_mem (w.atSide s) i
  constructor
  · intro h
    by_contra h0
    have h1 : ((w.atSide s).get i).1 ≠ 0 := by
      intro h1
      exact h0 (by rw [h1, abs_zero])
    exact absurd (hw _ hm h1) (not_lt.2 (h.trans hra))
  · intro h
    exact h.trans hr

theorem cum_bound (w : Word) (s : Side) (r : ℝ) : |w.cum s r| ≤ ((w.atSide s).map fun m => |m.2|).sum := by
  unfold Word.cum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

/-! ### The departure -/

/-- The number of marks of a word. -/
def sizeN (w : Word) : ℕ := (w.atSide .left).length + (w.atSide .right).length

/-- The sum of the absolute weights of a word. -/
def sizeB (w : Word) : ℝ :=
  ((w.atSide .left).map fun m => |m.2|).sum + ((w.atSide .right).map fun m => |m.2|).sum

theorem extended_dil {a : ℝ} (ha : 0 < a) : Extended (dilation a) half half := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc : Continuous (dilation a) := N17_2Rev.continuous_dilation ha
  have hmap : ∀ {b : ℝ}, 0 < b → MapsTo (dilation b) half half := by
    rintro b hb _ ⟨z, hz, rfl⟩
    refine ⟨(b : ℂ) * z, ?_, rfl⟩
    show 0 < ((b : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hb hz
  have hbij : BijOn (dilation a) half half := by
    refine ⟨hmap ha, ?_, ?_⟩
    · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
      have h' : (a : ℂ) * z = (a : ℂ) * w := OnePoint.coe_injective h
      rw [mul_left_cancel₀ haC h']
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨pt ((a⁻¹ : ℝ) * z), hmap (inv_pos.2 ha) (mem_image_of_mem _ hz), ?_⟩
      show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
      rw [Complex.ofReal_inv, mul_inv_cancel_left₀ haC]
  refine ⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, hbij, hc.continuousOn, fun z _ _ => ?_⟩, hc.continuousOn⟩
  change DifferentiableAt ℂ (fun w : ℂ => (a : ℂ) * w) z
  exact differentiableAt_id.const_mul _

/-- The departure clause of `ChordAt`, for every junction at the lower end once the levels are high. -/
theorem depart_ok {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) :
    (base k p).good ∧ (p.protectedWord k).legal ∧
      ∀ J : Junction, J.OK → J.e = .bottom → J.p = p → ∀ D : ℝ, 0 ≤ D → p.clearEnds (D - 40*J.L) →
        DepChord.OK J .free ⟨D, base k p, rayC⟩ (fun s => (p.protectedWord k).cum s 0)
          (sizeN (p.protectedWord k)) (sizeB (p.protectedWord k)) := by
  have hleg := N7_2Algebra.Profile.protectedWord_legal hp hk.1
  have hready := N7_2Algebra.Profile.protectedWord_ready hp hk.1
  set w := p.protectedWord k with hw
  have img : dilation (1:ℝ) = id := by
    funext q
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((1:ℝ):ℂ) * z) = pt z
               rw [Complex.ofReal_one, one_mul]
  have idext : Extended id half half := img ▸ extended_dil one_pos
  have good : (base k p).good := by
    refine ⟨hready, ?_, ?_⟩
    · show Extended id half (id '' half)
      rw [image_id]
      exact idext
    · show id '' half ⊆ half
      rw [image_id]
  refine ⟨good, hleg, ?_⟩
  intro J hJ hbot hJp D hD hclear
  have hL := hJ.pos
  have off : (J.box .free).off = (J.a : ℝ) * J.L := rfl
  set h : ℝ := D + (J.box .free).off with hh
  have hD' : D ≤ h := by
    rw [hh, off]
    have : 0 ≤ (J.a : ℝ) * J.L := mul_nonneg (Nat.cast_nonneg _) hL.le
    linarith
  set F : SphereMap := dilation (Real.exp h) with hF
  have zf : (zoomData J.e h (base k p)) = ⟨w, F⟩ := by
    show (⟨w, dilation (Real.exp (-(J.e.sign * h))) ∘ id⟩ : ChordData) = _
    rw [hbot, show End.sign .bottom = -1 from rfl, neg_one_mul, neg_neg, hF]
    rfl
  have Fhalf : F '' half = half := (extended_dil (Real.exp_pos h)).1.2.2.1.image_eq
  have turn : J.e.turn = id := by rw [hbot]; rfl
  -- a point of the real line which the zoom puts in the window is below every mark
  have small : ∀ u : ℝ, F (realPt u) ∈ J.e.near (-(20 * J.L)) → |u| ≤ Real.exp (-(D - 40*J.L)) := by
    intro u hu
    change low (- -(20 * J.L)) (J.e.turn (F (realPt u))) at hu
    rw [turn, neg_neg] at hu
    change low (20 * J.L) (dilation (Real.exp h) (pt (u:ℂ))) at hu
    rw [N11_4.low_dil, N77_3Fin.Sup.low_pt, Complex.norm_real, Real.norm_eq_abs] at hu
    exact hu.le.trans (Real.exp_le_exp.2 (by linarith))
  refine
    { good := ?_
      bounded := ?_
      launch := ?_
      goal := ?_
      flanks := ?_
      region := ?_
      banks := ?_
      meets := ?_
      readings := ?_
      clean := ?_ }
  all_goals simp only [DepChord.zoomed, DepChord.height]
  all_goals try rw [← hh, zf]
  · refine ⟨hready, ?_, ?_⟩
    · show Extended F half (F '' half)
      rw [Fhalf]
      exact extended_dil (Real.exp_pos h)
    · show F '' half ⊆ half
      rw [Fhalf]
  · intro s
    refine ⟨?_, fun r _ => (cum_bound w s r).trans ?_⟩
    · show (w.atSide s).length ≤ sizeN w
      unfold sizeN
      cases s <;> omega
    · have nn : ∀ s, 0 ≤ ((w.atSide s).map fun m => |m.2|).sum := fun s =>
        List.sum_nonneg fun x hx => by
          obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
          exact abs_nonneg _
      have := nn .left
      have := nn .right
      unfold sizeB
      cases s <;> linarith
  · rw [turn]
    show dilation (Real.exp h) (pt 0) = pt 0
    show pt (((Real.exp h : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  · rw [turn]
    rfl
  · intro t
    show (rayC t).trace ∩ _ ⊆ closure t.physicalRay
    exact inter_subset_left.trans (rayC_sub_closure t)
  · show IsComp (half \ ⋃ t, (rayC t).trace) (id '' half)
    rw [half_off_rays, image_id]
    have hc := N1_2.isRegion_half.2
    obtain ⟨z, hz⟩ := hc.nonempty
    exact ⟨z, hz, (hc.isPreconnected.connectedComponentIn hz).symm⟩
  · intro s
    have e : departSide J.e s = s := by rw [departSide, if_pos hbot]
    show id '' s.physicalRay ⊆ (rayC (departSide J.e s)).trace
    rw [image_id, e]
    exact ray_sub_rayC s
  · have hv : (J.box .free).F.box.valid := by
      have := (hJ.models.midBox J.i).valid.1
      exact this
    show (F '' half ∩ (J.box .free).F.box.area).Nonempty
    rw [Fhalf]
    have ne : (J.box .free).F.box.area.Nonempty :=
      ⟨_, mem_image_of_mem _ (show (0:ℂ) ∈ EndBox.frame by constructor <;> norm_num)⟩
    obtain ⟨q, hq⟩ := ne
    exact ⟨q, hv.2.2 hq, hq⟩
  · intro s u _ hu
    show w.cum s |u| = w.cum s 0
    refine cum_near (a := Real.exp (-(D - 40*J.L))) (fun m hm h0 => ?_) (abs_nonneg _) (small u hu)
    exact mark_far hp hclear s m hm h0
  · intro u hu h0 hmem
    have hsm := small u hmem
    have : ∃ s : Side, ∃ m ∈ w.atSide s, m.1 = u := by
      unfold Word.marks InteractingSLE.forceJumpSet at hu
      rcases hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact absurd rfl h0
      · exact ⟨.left, _, List.get_mem w.left i, rfl⟩
      · exact ⟨.right, _, List.get_mem w.right i, rfl⟩
    obtain ⟨s, m, hm, rfl⟩ := this
    exact absurd (mark_far hp hclear s m hm h0) (not_lt.2 hsm)

end IGBlueprint.Lib.N11_4ProtectedStroke

end
