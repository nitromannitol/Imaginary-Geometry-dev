import IGBlueprint.Lib.N50_2FinNva
import IGBlueprint.Lib.N47_4FinInh

/-!
# Node 50.2, `InnerStep` and `LaterStep`: the cells of the band are valid

`crb`: the values of critical walls. `val_of`: a normalized chart of a disk of the band, with the lift of its secants from the walks (`Grd`), gives a valid cell
without an interval of the original boundary, after a dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (clH_half gi coverOut_pt gi_mem neg_inv_mem)
open IGBlueprint.Lib.N47_2FinLaw (br ar0 cl_iff isOpen_H convex_H first_mem strip_dil)
open IGBlueprint.Lib.N47_4Fin (dg inh_mk)
open IGBlueprint.Lib.N49_1Fin (RT)

/-! ### Critical walls -/

/-- The values of critical walls. -/
def crb (K : ℝ) : Steps := ⟨fun x => if x < 0 then lam K else -lam K, {0}⟩

theorem crb_val (K : ℝ) (s : Side) {x : ℝ} (hx : x ∈ s.ray) : (crb K).value x = -s.sign * lam K := by
  cases s
  · have h : x < 0 := by have h1 : 0 < (-1 : ℝ) * x := hx; linarith
    show (if x < 0 then lam K else -lam K) = -(-1) * lam K
    rw [ite_eq_left h]; ring
  · have h : ¬ x < 0 := by have h1 : 0 < (1 : ℝ) * x := hx; linarith
    show (if x < 0 then lam K else -lam K) = -(1) * lam K
    rw [ite_eq_right h]; ring

theorem crb_valid (K : ℝ) : (crb K).valid := fun x hx => by
  have h0 : x ≠ 0 := fun h => hx (Finset.mem_singleton.2 h)
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [gt_mem_nhds h] with y hy
    show (if y < 0 then lam K else -lam K) = if x < 0 then lam K else -lam K
    rw [ite_eq_left hy, ite_eq_left h]
  · filter_upwards [lt_mem_nhds h] with y hy
    show (if y < 0 then lam K else -lam K) = if x < 0 then lam K else -lam K
    rw [ite_eq_right (not_lt.2 (le_of_lt hy)), ite_eq_right (not_lt.2 (le_of_lt h))]

theorem crb_inh {K : ℝ} (hK : narrow K) {c : RoundCell} {w : Word} {u : ℂ} (hb : c.b = crb K) (hg : c.genuine u = ∅) : c.inherits K w u := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  refine inh_mk hK0 (hb ▸ crb_valid K) (by rw [hg]; simp) (fun x hx => absurd (hg ▸ hx) (notMem_empty x)) (fun s x hx _ _ => by rw [hb]; exact crb_val K s hx)
    fun s x hx _ => ?_
  rw [hb, crb_val K s hx]
  have h1 : s.sign * (-s.sign * lam K) = -lam K := by cases s <;> simp [Side.sign]
  rw [h1]
  refine ⟨?_, le_rfl⟩
  unfold crit
  nlinarith [hK.1]

/-! ### The dilation -/

theorem ar0_dil {a : ℝ} (ha : 0 < a) (w : ℂ) : ar0 ((a : ℂ) * w) = ar0 w := by
  unfold ar0
  rw [Complex.log_im, Complex.log_im, show -Complex.I * ((a : ℂ) * w) = (a : ℂ) * (-Complex.I * w) by ring, Complex.arg_real_mul _ ha]

theorem dil_cl {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ closure H) : (a : ℂ) * z ∈ closure H := cl_iff.2 (by
  rw [Complex.im_ofReal_mul]; exact mul_nonneg ha.le (cl_iff.1 hz))

variable {Z : BankPair} {X : Curve} {T : Chamber} {f : SphereMap} {τ : ℂ → ℂ → ℝ}

theorem Gst.dil (h : Gst Z X T f) {a : ℝ} (ha : 0 < a) : Gst Z X T (f ∘ dilation a) where
  ord := h.ord
  arc := h.arc
  fin := h.fin
  dsk := h.dsk
  sub := h.sub
  fit := fits_of_strip h.dsk (fun e => N17_2Comp.pole_not_mem_half (h.sub e)) (strip_dil h.fit.1 ha)

theorem Grd.dil (h : Grd Z f τ) {a : ℝ} (ha : 0 < a) : Grd Z (f ∘ dilation a) fun z w => τ (a * z) (a * w) where
  pair := by
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have h0 : ArgOf 0 (a : ℂ) := ⟨ha', by unfold cis; simp [abs_of_pos ha]⟩
    have h1 : PairLift (closure H) (fun z : ℂ => (a : ℂ) * z) fun _ _ => 0 := ⟨continuousOn_const, fun z _ w _ hzw => ⟨by
      rw [← mul_sub, mul_div_cancel_right₀ _ (sub_ne_zero.2 hzw.symm)]; exact h0, rfl⟩⟩
    have h2 := N27_3Fin.pairLift_comp h1 (continuous_const.mul continuous_id).continuousOn h.pair fun z hz => dil_cl ha hz
    simp only [zero_add] at h2
    exact h2
  arg := fun s x hx t ht e z hz hzx hoff => by
    have h1 := h.arg s (a * x) (by rw [mul_left_comm]; exact mul_nonneg ha.le hx) t ht (by rw [e, Complex.ofReal_mul]; rfl) (a * z) (dil_cl ha hz)
      (fun e1 => hzx (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (by rw [e1, Complex.ofReal_mul]))) hoff
    rw [Complex.ofReal_mul, ← mul_sub, ar0_dil ha] at h1
    exact h1

/-! ### The lift over the target -/

theorem proj_lift {q : ℂ} (hq : q ∈ H) {c : RoundCell} (hd : DifferentiableOn ℂ (localCoord c.f) H) (hi : InjOn (localCoord c.f) H)
    (hm : MapsTo (localCoord c.f) H H) (hv : ∀ z ∈ H, pt (localCoord c.f z) = c.f (pt z)) (hP : PairLift H (localCoord c.f) c.turn) :
    Lift H (localCoord ((c.projected q).chart q)) (c.projected q).arg := by
  have l1 := dg_lift hd hi hP
  have l2 := N59_2Fin.lift_cover hq
  have e1 : ∀ z ∈ H, (c.projected q).arg z = dg c.turn z + coverArgument (localCoord c.f z) := fun z hz => by
    show limUnder (𝓝[≠] z) (fun w => c.turn z w + coverArgument (localCoord c.f z)) = _
    exact ((dg_tendsto hd hi hP hz).add_const _).limUnder_eq
  refine ⟨(l1.1.add (l2.1.comp hd.continuousOn hm)).congr e1, fun z hz => ?_⟩
  have k2 := l2.2 _ (hm hz)
  have e2 : localCoord ((c.projected q).chart q) =ᶠ[𝓝 z] localCoord (coverOut q) ∘ localCoord c.f := by
    filter_upwards [isOpen_H.mem_nhds hz] with w hw
    show value (coverOut q (c.f (pt w))) = value (coverOut q (pt (localCoord c.f w)))
    rw [hv w hw]
  have dd : DifferentiableAt ℂ (localCoord (coverOut q)) (localCoord c.f z) := by
    by_contra hn; exact k2.1 (deriv_zero_of_not_differentiableAt hn)
  rw [e1 z hz, e2.deriv_eq, deriv_comp z dd (hd.differentiableAt (isOpen_H.mem_nhds hz)), add_comm]
  exact N49_1Fin.ArgOf.mul' k2 (l1.2 z hz)

/-! ### The genuine set -/

variable {d : Host}

/-- **No side of a cell runs along the real line.** -/
theorem gen_empty (hq : d.q ∈ H) (Rr : Rgd d.q (RT d.K d.q d.g)) (hm : Mis (RT d.K d.q d.g)) {c : RoundCell} (h : Gst Z (pth d) T c.f) :
    (c.projected d.q).genuine d.q = ∅ := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.2 hne
  have ho : IsOpen ((c.projected d.q).genuine d.q) := isOpen_interior
  obtain ⟨a₀, b₀, ⟨h1, h2⟩, h3⟩ := (mem_nhds_iff_exists_Ioo_subset).1 (ho.mem_nhds hx₀)
  obtain ⟨s, a, b, hab, hsub⟩ : ∃ (s : Side) (a b : ℝ), a < b ∧ ∀ x ∈ Icc a b, x ∈ s.ray ∧ x ∈ (c.projected d.q).genuine d.q := by
    rcases le_or_gt 0 x₀ with h4 | h4
    · refine ⟨.right, (2 * x₀ + b₀) / 3, (x₀ + 2 * b₀) / 3, by linarith, fun x hx => ⟨?_, h3 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩⟩
      show 0 < (1 : ℝ) * x; linarith [hx.1]
    · refine ⟨.left, (2 * x₀ + a₀) / 3, x₀, by linarith, fun x hx => ⟨?_, h3 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩⟩
      show 0 < (-1 : ℝ) * x; linarith [hx.2]
  -- the side is real there
  have him : ∀ x ∈ Icc a b, (localCoord c.f x).im = 0 := fun x hx => by
    have h5 : (c.projected d.q).chart d.q (realPt x) ∈ frontier half :=
      (interior_subset : interior {x : ℝ | (c.projected d.q).chart d.q (realPt x) ∈ frontier half} ⊆ _) (hsub x hx).2
    refine le_antisymm (not_lt.1 fun h6 => ?_) (cl_iff.1 (h.maps (real_cl' x)))
    have h7 : (c.projected d.q).chart d.q (realPt x) = pt (-(gi d.q (localCoord c.f x))⁻¹) := by
      show coverOut d.q (c.f (pt (x : ℂ))) = _
      rw [← h.val (real_cl' x), coverOut_pt hq h6]
    rw [h7, N60_1Fin.half_open.frontier_eq] at h5
    exact h5.2 ⟨_, neg_inv_mem (gi_mem hq h6), rfl⟩
  have hre : ∀ x ∈ Icc a b, localCoord c.f x = (((localCoord c.f x).re : ℝ) : ℂ) := fun x hx => Complex.ext rfl (by rw [him x hx, Complex.ofReal_im])
  obtain ⟨l, e, hl, -, he, -, -, -, h8⟩ := h.times s
  have hrun : ∀ x ∈ Icc a b, ∃ t ∈ Ioo l e, (Z s).run t = pt (((localCoord c.f x).re : ℝ) : ℂ) := fun x hx => by
    have h9 : c.f (realPt x) ∈ c.f '' (realPt '' s.ray) := ⟨_, ⟨x, (hsub x hx).1, rfl⟩, rfl⟩
    rw [h8] at h9
    obtain ⟨t, ht, e1⟩ := h9
    refine ⟨t, ht, e1.trans ?_⟩
    rw [← hre x hx, h.val (real_cl' x)]; rfl
  refine no_seg Rr hm (v := fun x => (localCoord c.f x).re) hab ?_ (fun x hx y hy e1 => ?_) (fun x hx e1 => ?_) fun x hx => ?_
  · exact Complex.continuous_re.comp_continuousOn (h.cont.comp Complex.continuous_ofReal.continuousOn fun x _ => real_cl' x)
  · have e2 : localCoord c.f x = localCoord c.f y := by rw [hre x hx, hre y hy]; exact congrArg _ e1
    exact Complex.ofReal_injective (h.inj (real_cl' x) (real_cl' y) e2)
  · obtain ⟨t, ht, e2⟩ := hrun x hx
    have e1' : (localCoord c.f x).re = 0 := e1
    rw [e1', Complex.ofReal_zero, ← (h.arc s).zero] at e2
    have h9 := (h.arc s).simple ⟨hl.trans ht.1.le, ht.2.le.trans he⟩ ⟨le_rfl, zero_le_one⟩ e2
    linarith [ht.1]
  · obtain ⟨t, ht, e2⟩ := hrun x hx
    refine N47_2Fin.rim_trace (N47_2Fin.pre_of_ordered h.ord) ?_
    show pt (((localCoord c.f x).re : ℝ) : ℂ) ∈ _
    rw [← e2]
    have h9 : (Z s).run t ∈ (Z s).trace := ⟨t, ⟨hl.trans ht.1.le, ht.2.le.trans he⟩, rfl⟩
    cases s
    · exact .inl h9
    · exact .inr h9

/-- **The cells of the band are valid.** -/
theorem val_of (hK : narrow d.K) (hq : d.q ∈ H) (Rr : Rgd d.q (RT d.K d.q d.g)) (hm : Mis (RT d.K d.q d.g)) (h : Gst Z (pth d) T f) (hτ : Grd Z f τ) :
    ∃ (c : RoundCell) (a : ℝ), 0 < a ∧ c.f = f ∘ dilation a ∧ (∀ z w, c.turn z w = τ (a * z) (a * w)) ∧ Val d Z T c := by
  have hb := h.fit.1.1.1.1.2.2.1
  have hU : IsOpen T.U := h.fit.1.1.1.1.2.1.1
  have hpt := first_mem hU ⟨_, h.memU I_mem⟩ fun e => N17_2Comp.pole_not_mem_half (h.sub e)
  have hpt' : pt (planeList (sInf {i | pt (planeList i) ∈ T.U})) ∈ f '' half := by rw [hb.image_eq]; exact hpt
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, e0⟩ := hpt'
  have hz1 : z₀ ≠ 0 := fun e => by rw [e] at hz₀; exact lt_irrefl (0:ℝ) hz₀
  have ha : 0 < ‖z₀‖ := norm_pos_iff.2 hz1
  have ha' : ((‖z₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  set c : RoundCell := ⟨f ∘ dilation ‖z₀‖, fun z w => τ ((‖z₀‖ : ℝ) * z) ((‖z₀‖ : ℝ) * w), crb d.K⟩ with hc
  have h' : Gst Z (pth d) T c.f := h.dil ha
  have hτ' : Grd Z c.f c.turn := hτ.dil ha
  have hg := gen_empty hq Rr hm h'
  refine ⟨c, ‖z₀‖, ha, rfl, fun _ _ => rfl, ⟨h'.fit, ⟨((‖z₀‖ : ℝ) : ℂ)⁻¹ * z₀, ?_, ?_, ?_⟩, h'.grounded hτ' _, crb_inh hK rfl hg, ?_⟩, hg⟩
  · show 0 < (((‖z₀‖ : ℝ) : ℂ)⁻¹ * z₀).im
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]; exact mul_pos (inv_pos.2 ha) hz₀
  · rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ha.ne']
  · show f (pt (((‖z₀‖ : ℝ) : ℂ) * (((‖z₀‖ : ℝ) : ℂ)⁻¹ * z₀))) = _
    rw [mul_inv_cancel_left₀ ha']; exact e0
  · exact proj_lift hq h'.diff (h'.inj.mono subset_closure) (fun z hz => h'.mapsH hz) (fun z hz => h'.val (subset_closure hz))
      (N27_3Fin.pairLift_mono hτ'.pair subset_closure)

end IGBlueprint.Lib.N50_2Fin
