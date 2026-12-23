import IGBlueprint.Lib.N63_6FinStm
import IGBlueprint.Lib.N43_2FinTal
import IGBlueprint.Lib.N43_4FinJrt
import IGBlueprint.Lib.N63_7FinRay

/-!
# Node 63.6: no landing at a change without a jump

`Lvl b x c`: next to `x` the heights are `c`. `ae_jmp`: almost surely the stem does not end at a listed change `x` next to which the
heights are constant. `ae_rdy`: almost every sample is as in `Rdy`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- Next to `x` the heights are `c`. -/
def Lvl (b : Steps) (x c : ℝ) : Prop := ∀ᶠ y in 𝓝[≠] x, b.value y = c

/-- The stem does not end at a listed change without a jump. -/
def Jmp (a : Arrival) : Prop := ∀ x ∈ a.b.changes, a.stem.finish = realPt x → ∀ c, ¬ Lvl a.b x c

open Classical in
/-- The data without the changes at which nothing changes. -/
def sol (b : Steps) : Steps :=
  ⟨fun x => if h : ∃ c, Lvl b x c then h.choose else b.value x, b.changes.filter fun x => ¬ ∃ c, Lvl b x c⟩

theorem Lvl.uniq {x c c' : ℝ} (h : Lvl b x c) (h' : Lvl b x c') : c = c' := by
  obtain ⟨y, h1, h2⟩ := (h.and h').exists; exact h1.symm.trans h2

theorem lvl_of (hb : b.valid) {x : ℝ} (hx : x ∉ b.changes) : Lvl b x (b.value x) := (hb x hx).filter_mono nhdsWithin_le_nhds

theorem sol_lvl {x c : ℝ} (h : Lvl b x c) : (sol b).value x = c := by
  classical
  have h1 : ∃ c, Lvl b x c := ⟨c, h⟩
  show (if h : ∃ c, Lvl b x c then h.choose else b.value x) = c
  rw [dite_eq_left h1]; exact h1.choose_spec.uniq h

theorem sol_val (hb : b.valid) {x : ℝ} (hx : x ∉ b.changes) : (sol b).value x = b.value x := sol_lvl (lvl_of hb hx)

theorem mem_sol {x : ℝ} : x ∈ (sol b).changes ↔ x ∈ b.changes ∧ ¬ ∃ c, Lvl b x c := by
  classical
  unfold sol; rw [Finset.mem_filter]

theorem ev_ne (s : Finset ℝ) (x : ℝ) : ∀ᶠ y in 𝓝[≠] x, y ∉ s := by
  have h1 : (((s : Set ℝ) \ {x})ᶜ) ∈ 𝓝 x := (s.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y h2 h3 h4
  exact h2 ⟨h4, h3⟩

theorem sol_valid (hb : b.valid) : (sol b).valid := fun x hx => by
  have h1 : ∃ c, Lvl b x c := by
    by_contra h
    by_cases h2 : x ∈ b.changes
    · exact hx (mem_sol.2 ⟨h2, h⟩)
    · exact h ⟨_, lvl_of hb h2⟩
  obtain ⟨c, hc⟩ := h1
  have h2 : ∀ᶠ y in 𝓝[≠] x, (sol b).value y = (sol b).value x := by
    filter_upwards [hc, ev_ne b.changes x] with y h3 h4
    rw [sol_val hb h4, h3, sol_lvl hc]
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h2] with y h3
  by_cases h4 : y = x
  · rw [h4]
  · exact h3 h4

/-- **Almost surely the stem does not end at a listed change without a jump.** -/
theorem ae_jmp (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, Jmp ⟨k,θ,b,z,h⟩ := by
  have hs := sol_valid hb
  obtain ⟨h1, h2⟩ := N63_7Fin.rayStep k θ θ b (sol b) z 0 hk hb hs hz fun x hx _ => by
    rw [sol_val hb hx]; push_cast; ring
  have e : ∀ h : HField, shift h (θ * chi k - θ * chi k - (0:ℤ) * period k) = h := fun h => by
    rw [show θ * chi k - θ * chi k - ((0:ℤ):ℝ) * period k = 0 by push_cast; ring]; exact N43_4Fin.shift_zero' h
  simp only [e] at h1 h2
  have e2 : b.law = (sol b).law := by
    have h3 := h1.2
    have h4 : b.law.map (fun h => h) = b.law := Measure.map_id
    rw [← h4]; exact h3
  have h5 : ∀ᵐ h ∂(sol b).law, ∃ q, N62_2Fin.Wlk z (halfRay k θ (sol b) z h) (halfPath k θ (sol b) z h) q := N62_2Fin.ae_wlk hk hs hz
  let A : Set ℝ := {x | x ∈ b.changes ∧ ∃ c, Lvl b x c}
  have hA : Disjoint A ((sol b).changes : Set ℝ) := Set.disjoint_left.2 fun x hx h => (mem_sol.1 h).2 hx.2
  have h6 := N43_2Fin.nullStep N31_2Fin.n31_2 k θ (sol b) z hk hs hz A hA
    ((b.changes.finite_toSet.subset fun x hx => hx.1).measure_zero _)
  rw [← e2] at h5 h6
  filter_upwards [h2, h5, h6] with h g1 ⟨q, g2⟩ g3 x hx hf c hc
  refine g3 x ⟨hx, c, hc⟩ (N43_2Fin.lands_iff.2 ?_)
  have h7 : q = realPt x := by
    rw [← g2.finish, ← g1.1]; exact hf
  rw [← h7]; exact g2.lim

/-- **Almost every sample is ready.** -/
theorem ae_rdy (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, Rdy ⟨k,θ,b,z,h⟩ := by
  filter_upwards [ae_rdb (θ := θ) hk hb hz, N62_2Fin.ae_wlk (θ := θ) hk hb hz, ae_pre (θ := θ) hk hb hz] with h h1 h2 h3
  refine ⟨h1, h2, fun i => ?_⟩
  obtain ⟨q, w⟩ := h2
  obtain ⟨x, hx⟩ := N43_2Fin.trk_fine w.fine i
  show (Ray.geometry hWin z (halfRay k θ b z h) i).Prefix _
  rw [hx]
  exact h3 _ (N25_6Fin.endTime_alive i) x

/-! ### Real points of a window -/

variable {E : SharedEnd} {G : ℂ → ℂ}

theorem Win.sym (w : Win E G) : N5_2Fin.Sym 2 (fun z => G z - G 0) := by
  have h2 : (0:ℂ) ∈ ball (0:ℂ) 2 := mem_ball_self two_pos
  refine ⟨two_pos, w.hol.sub_const _, fun x hx y hy e => w.inj hx hy (sub_left_injective e), fun x hx => ?_, fun z hz h0 => ?_, by simp⟩
  · have h3 := w.re (x:ℂ) (by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx) (by simp)
    simp [h3, w.re 0 h2 (by simp)]
  · have h3 := w.up z hz h0
    simpa [w.re 0 h2 (by simp)] using h3

/-- The place of a real point. -/
def plc (E : SharedEnd) (x : ℝ) : ℝ := (value (E.place (realPt x))).re

theorem place_real (w : Win E G) {x : ℝ} (hx : |x| < 2) : E.place (realPt x) = realPt (plc E x) ∧ plc E x = E.ori.sign * (G x).re := by
  have hb : (x:ℂ) ∈ ball (0:ℂ) 2 := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx
  have h0 := w.re x hb (Complex.ofReal_im x)
  have h1 : G x = (((G x).re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
  have h2 : E.place (realPt x) = realPt (E.ori.sign * (G x).re) := by
    show E.ori.toRight (E.f (pt x)) = _
    rw [w.eq x hb (by simp), h1]
    cases E.ori
    · show mirror (pt _) = _
      rw [N1_1.mirror_pt]
      show pt _ = pt _
      congr 1; simp [Side.sign]
    · show pt _ = pt _
      congr 1; simp [Side.sign]
  have h3 : plc E x = E.ori.sign * (G x).re := by unfold plc; rw [h2]; rfl
  exact ⟨by rw [h2, h3], h3⟩

/-- The place of the real points is locally a homeomorphism. -/
theorem plc_nhds (w : Win E G) {x : ℝ} (hx : |x| < 2) :
    map (plc E) (𝓝 x) = 𝓝 (plc E x) ∧ ∀ᶠ y in 𝓝[≠] x, plc E y ≠ plc E x := by
  have hb : (x:ℂ) ∈ ball (0:ℂ) 2 := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx
  have h1 := w.sym.deriv_re_pos hx
  have h2 : HasStrictDerivAt (fun z => G z - G 0) (deriv (fun z => G z - G 0) x) x :=
    ((w.hol.sub_const _).analyticAt (isOpen_ball.mem_nhds hb)).hasStrictDerivAt
  have h3 := h2.real_of_complex.const_mul E.ori.sign
  have hs : E.ori.sign ≠ 0 := by cases E.ori <;> simp [Side.sign]
  have h4 := h3.map_nhds_eq (mul_ne_zero hs h1.ne')
  have hev : ∀ᶠ y : ℝ in 𝓝 x, |y| < 2 := (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  have h5 : (fun y : ℝ => E.ori.sign * (G y - G 0).re + E.ori.sign * (G 0).re) =ᶠ[𝓝 x] plc E := by
    filter_upwards [hev] with y hy
    rw [(place_real w hy).2, Complex.sub_re]; ring
  constructor
  · rw [← map_congr h5, show (fun y : ℝ => E.ori.sign * (G y - G 0).re + E.ori.sign * (G 0).re) =
      (fun u => u + E.ori.sign * (G 0).re) ∘ fun y : ℝ => E.ori.sign * (G y - G 0).re from rfl, ← map_map, h4, map_add_right_nhds]
    congr 1
    exact h5.self_of_nhds
  · filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hne he
    rw [(place_real w hy).2, (place_real w hx).2] at he
    have h6 := mul_left_cancel₀ hs he
    have hb' : (y:ℂ) ∈ ball (0:ℂ) 2 := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hy
    exact hne (Complex.ofReal_injective (w.inj hb' hb (Complex.ext h6 (by
      rw [w.re _ hb' (by simp), w.re _ hb (by simp)]))))

end IGBlueprint.Lib.N63_6Fin
