import IGBlueprint.Lib.N19_4FinRim
import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N37_4FinPck
import IGBlueprint.Lib.N40_3FinWall
import IGBlueprint.Lib.N47_2FinWalDet
import IGBlueprint.Lib.N60_3FinWor
import IGBlueprint.Lib.N79_1RingUnique
import MoT.S08AB
import MoT.Sk15Def

/-!
# 15.A62, part C: the reversed arm is a chord, and its components are those of the path

`turn x` is the map `J_x(z) = 1 - x/z` on the sphere. For the chord `a`, a contact time `T > 0` and `x = η(T)`, the reversed arm
`armOf x (η[0,T])` is a simple chord of the half-plane (`arm_good`), its trace is the image of `η[0,T]` (`arm_trace`), and the components
beside it are the images of the components beside `η[0,T]` (`comp_turn`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal

namespace MoT.S15A6

open MoT.Anc MoT.Sk15 MoT.Anc8 MoT.S08A

variable {x : ℝ}

/-- `J_x(z) = 1 - x/z` on the sphere. -/
def turn (x : ℝ) : SphereMap := exchange ∘ toContact x

theorem turn_pole (x : ℝ) : turn x pole = pt 1 := by
  show exchange (pt ((-1 : ℝ) : ℂ)) = _
  rw [N6_3.exchange_pt (by norm_num)]
  norm_num

theorem turn_zero (hx : 0 < x) : turn x (pt 0) = pole := by
  show exchange (toContact x (pt 0)) = _
  rw [toContact_zero hx.ne', N6_3.exchange_zero]

theorem turn_pt (hx : 0 < x) {z : ℂ} (hz : z ≠ 0) : turn x (pt z) = pt (1 - x / z) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  by_cases h : z = x
  · subst h
    show exchange (toContact x (realPt x)) = _
    rw [toContact_self, N6_3.exchange_pole, div_self hx', sub_self]
  · exact exchange_toContact hz h

theorem turn_eq (hx : 0 < x) : turn x = IGBlueprint.translate 1 ∘ dilation x ∘ exchange := by
  funext z
  induction z using OnePoint.rec with
  | infty =>
    refine (turn_pole x).trans ?_
    show _ = IGBlueprint.translate 1 (dilation x (exchange pole))
    rw [N6_3.exchange_pole]
    show _ = pt ((x : ℂ) * 0 + 1)
    rw [mul_zero, zero_add]
  | coe z =>
    by_cases h0 : z = 0
    · subst h0
      refine (turn_zero hx).trans ?_
      show _ = IGBlueprint.translate 1 (dilation x (exchange (pt 0)))
      rw [N6_3.exchange_zero]; rfl
    · refine (turn_pt hx h0).trans ?_
      show _ = IGBlueprint.translate 1 (dilation x (exchange (pt z)))
      rw [N6_3.exchange_pt h0]
      show _ = pt ((x : ℂ) * -z⁻¹ + 1)
      congr 1; ring

theorem continuous_turn (hx : 0 < x) : Continuous (turn x) := by
  rw [turn_eq hx]
  exact (N5_2.continuous_translate _).comp ((N61_1.continuous_dilation hx.ne').comp N17_2Rev.continuous_exchange)

theorem continuous_contact (hx : 0 < x) : Continuous (toContact x) := by
  have e : toContact x = exchange ∘ turn x := funext fun z => (N3_2.exchange_exchange _).symm
  rw [e]
  exact N17_2Rev.continuous_exchange.comp (continuous_turn hx)

/-- The inverse of `J_x`. -/
theorem turn_from (hx : 0 < x) {w : ℂ} (hw : w ≠ 1) : turn x (pt (fromContact x w)) = pt w := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  unfold fromContact
  rw [turn_pt hx (div_ne_zero hx' h1)]
  congr 1
  rw [div_div_cancel₀ hx']
  ring

theorem from_turn (hx : 0 < x) (z : ℂ) : fromContact x (1 - x / z) = z := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  unfold fromContact
  rw [sub_sub_cancel, div_div_cancel₀ hx']

theorem turn_bij (hx : 0 < x) : Function.Bijective (turn x) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  constructor
  · rw [turn_eq hx]
    have h1 : Function.Injective (IGBlueprint.translate 1) := fun a b e => by
      have : ∀ c, IGBlueprint.translate (-1) (IGBlueprint.translate 1 c) = c := fun c => by
        induction c using OnePoint.rec with
        | infty => rfl
        | coe c => exact congrArg pt (by ring)
      rw [← this a, e, this b]
    have h2 : Function.Injective (dilation x) := fun a b e => by
      have : ∀ c, dilation x⁻¹ (dilation x c) = c := fun c => by
        induction c using OnePoint.rec with
        | infty => rfl
        | coe c => exact congrArg pt (by push_cast; field_simp)
      rw [← this a, e, this b]
    exact h1.comp (h2.comp N7_1C.exchange_injective)
  · intro w
    induction w using OnePoint.rec with
    | infty => exact ⟨pt 0, turn_zero hx⟩
    | coe w =>
      by_cases h : w = 1
      · exact ⟨pole, h ▸ turn_pole x⟩
      · exact ⟨_, turn_from hx h⟩

/-- `J_x` as a homeomorphism of the sphere. -/
def turnH (hx : 0 < x) : Sph ≃ₜ Sph := (isHomeomorph_iff_continuous_bijective.2 ⟨continuous_turn hx, turn_bij hx⟩).homeomorph

theorem turnH_apply (hx : 0 < x) (z : Sph) : turnH hx z = turn x z := rfl

theorem im_turn (hx : 0 < x) {z : ℂ} (hz : z ∈ H) : 1 - (x : ℂ) / z ∈ H := by
  have h1 : 0 < z.im := hz
  have h2 : 0 < Complex.normSq z := Complex.normSq_pos.2 fun e => by simp [e] at h1
  show 0 < (1 - (x : ℂ) / z).im
  rw [Complex.sub_im, Complex.one_im, Complex.div_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div, zero_sub, neg_neg]
  positivity

theorem conf_from (hx : 0 < x) : Conf (fromContact x) hWin hWin := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : ∀ z ∈ H, 1 - z ≠ 0 := fun z hz e => by
    have h2 : 0 < z.im := hz
    have := congrArg Complex.im e
    simp at this
    linarith
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_⟩
  · exact ((differentiableAt_const _).div ((differentiableAt_const _).sub differentiableAt_id) (h1 z hz)).differentiableWithinAt
  · have h2 := h1 z hz
    have h3 := h1 w hw
    unfold fromContact at e
    rw [div_eq_div_iff h2 h3] at e
    linear_combination (mul_left_cancel₀ hx' e)
  · have h0 : 0 < z.im := hz
    have h2 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (h1 z hz)
    show 0 < ((x : ℂ) / (1 - z)).im
    rw [Complex.div_im]
    simp only [Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div, zero_sub, Complex.sub_im, Complex.one_im, mul_neg, neg_div, neg_neg]
    positivity

theorem turn_half (hx : 0 < x) : turn x '' half = half := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have h0 : z ≠ 0 := fun e => by have h1 : 0 < z.im := hz; simp [e] at h1
    exact ⟨_, im_turn hx hz, (turn_pt hx h0).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨_, ⟨_, (conf_from hx).maps hw, rfl⟩, turn_from hx fun e => ?_⟩
    have h1 : 0 < w.im := hw
    simp [e] at h1

theorem turn_closure (hx : 0 < x) : turn x '' closure half = closure half := by
  have h := (turnH hx).image_closure half
  rw [show turnH hx '' half = half from turn_half hx] at h
  exact h

/-! ### The arm -/

variable {a : Stage} {T : ℝ≥0}

theorem seg_cont (h : Chord a) (T : ℝ≥0) : ContinuousOn (fun u : ℝ => pt (a.η ((T : ℝ) * u).toNNReal)) unitInterval :=
  (OnePoint.continuous_coe.comp (h.cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn

theorem seg_eq (h : Chord a) (T : ℝ≥0) : a.segment T = Curve.ofRaw (N1_1.rawOf (seg_cont h T)) := N1_1.ofFun_eq_rawOf _

theorem seg_simple (h : Chord a) (h0 : 0 < T) : (a.segment T).Simple := by
  rw [seg_eq h]
  refine N4_5B.simple_ofRaw fun u v e => ?_
  have e1 : a.η ((T : ℝ) * u).toNNReal = a.η ((T : ℝ) * v).toNNReal := OnePoint.coe_injective e
  have h1 : (0 : ℝ) < T := h0
  have e2 := (Real.toNNReal_eq_toNNReal_iff (mul_nonneg h1.le u.2.1) (mul_nonneg h1.le v.2.1)).1 (h.inj e1)
  exact Subtype.ext (mul_left_cancel₀ h1.ne' e2)

theorem seg_start (h : Chord a) (T : ℝ≥0) : (a.segment T).start = pt 0 := by
  rw [seg_eq h, N4_3Rep.start_ofRaw]
  show pt (a.η ((T : ℝ) * (0 : ℝ)).toNNReal) = _
  rw [mul_zero, Real.toNNReal_zero, h.start]

theorem seg_finish (h : Chord a) (T : ℝ≥0) : (a.segment T).finish = pt (a.η T) := by
  rw [seg_eq h, N4_3Rep.finish_ofRaw]
  show pt (a.η ((T : ℝ) * (1 : ℝ)).toNNReal) = _
  rw [mul_one, Real.toNNReal_coe]

theorem seg_trace (h : Chord a) (h0 : 0 < T) : (a.segment T).trace = pt '' a.track T := by
  have h1 : (0 : ℝ) < T := h0
  rw [seg_eq h, N19_2.trace_ofRaw]
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨_, ⟨((T : ℝ) * u).toNNReal, ⟨bot_le, ?_⟩, rfl⟩, rfl⟩
    exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right h1.le u.2.2)
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨⟨(t : ℝ) / T, by positivity, (div_le_one h1).2 ht.2⟩, ?_⟩
    show pt (a.η ((T : ℝ) * ((t : ℝ) / T)).toNNReal) = _
    rw [mul_div_cancel₀ _ h1.ne', Real.toNNReal_coe]

theorem start_map {f : SphereMap} (hf : Continuous f) (c : Curve) : (c.map f).start = f c.start := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hf.continuousOn, N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
  exact congrArg f (N17_2Chart.run_coe c 0).symm

theorem finish_map {f : SphereMap} (hf : Continuous f) (c : Curve) : (c.map f).finish = f c.finish := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hf.continuousOn, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
  exact congrArg f (N17_2Chart.run_coe c 1).symm

/-- The contact `x = η(T)`. -/
theorem tip_pos (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) : 0 < (a.η T).re := h.re_pos h0 ((mem_zeros h).1 hT)

theorem arm_trace (h : Chord a) (h0 : 0 < T) (hx : 0 < x) : (armOf x (a.segment T)).trace = turn x '' (pt '' a.track T) := by
  unfold armOf
  rw [N6_6Pocket.trace_changeEnds, N7_1C.trace_map _ (continuous_contact hx), image_image, seg_trace h h0]
  rfl

/-- **The reversed arm is a simple chord.** -/
theorem arm_good (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) : N5_3Fin.Good (armOf (a.η T).re (a.segment T)) := by
  have hx := tip_pos h h0 hT
  have hi : Function.Injective (toContact (a.η T).re) := (turn_bij hx).1.of_comp
  have hc := (continuous_contact hx).continuousOn (s := univ)
  have hs := N9_3Fin.simple_map' isCompact_univ (seg_simple h h0) (subset_univ _) hc hi.injOn
  refine ⟨N6_6Pocket.simple_changeEnds hs, ?_, ?_, ?_⟩
  · refine (N17_2Ends.start_changeEnds _).trans ?_
    rw [finish_map (continuous_contact hx), seg_finish h,
      show pt (a.η T) = realPt (a.η T).re from congrArg pt (real_eq ((mem_zeros h).1 hT)), toContact_self, N6_3.exchange_pole]
  · refine (N17_2Ends.finish_changeEnds _).trans ?_
    rw [start_map (continuous_contact hx), seg_start h]
    exact turn_zero hx
  · rw [arm_trace h h0 hx]
    rintro _ ⟨_, ⟨_, ⟨t, -, rfl⟩, rfl⟩, rfl⟩
    rw [← turn_closure hx]
    exact mem_image_of_mem _ (StrongMarkov.pt_mem_closure_half' (h.im_nonneg t))

/-- The components beside the arm are the images of the components beside the path. -/
theorem comp_turn (h : Chord a) (h0 : 0 < T) (hx : 0 < x) {U : Region} :
    IsComp (half \ (armOf x (a.segment T)).trace) U ↔ ∃ B, IsComp (H \ a.track T) B ∧ U = turn x '' (pt '' B) := by
  have e : half \ (armOf x (a.segment T)).trace = turnH hx '' (pt '' (H \ a.track T)) := by
    have e1 : pt '' (H \ a.track T) = half \ pt '' a.track T := image_sdiff OnePoint.coe_injective _ _
    rw [arm_trace h h0 hx, e1, image_sdiff (turnH hx).injective]
    show _ = turn x '' half \ _
    rw [turn_half hx]; rfl
  have key : ∀ z ∈ H \ a.track T, connectedComponentIn (turnH hx '' (pt '' (H \ a.track T))) (turnH hx (pt z)) =
      turnH hx '' (pt '' connectedComponentIn (H \ a.track T) z) := fun z hz => by
    rw [HydroTrack.pt_image_connectedComponentIn, (turnH hx).image_connectedComponentIn (mem_image_of_mem _ hz)]
  rw [e]
  constructor
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, key z hz⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hz), (key z hz).symm⟩

end MoT.S15A6
