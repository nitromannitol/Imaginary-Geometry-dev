import IGBlueprint.Lib.N65_3FinCvb
import IGBlueprint.Lib.N63_3FinCOrd
import IGBlueprint.Lib.N64_4FinLoc

/-!
# Node 65.3: the chart of the last copy near a point beyond the far corner

`far_inj`: there the chart of the copy is injective up to the reals. `outv_mono`: it is increasing on the reals (`outv` is its real value).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit place_facts)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nmap_last nmap_place out_mono)
open IGBlueprint.Lib.N59_2Fin (hf)

/-- The points of the closed cap. -/
theorem rim_pt {d : Receiver} {p : Sph} (hp : p ∈ d.rim) : ∃ z : ℂ, 0 ≤ z.im ∧ ‖z - d.center‖ ≤ d.radius ∧ p = pt z := by
  have h1 : IsClosed (pt '' ({z : ℂ | 0 ≤ z.im} ∩ closedBall (d.center : ℂ) d.radius)) :=
    (((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)).image OnePoint.continuous_coe).isClosed
  have h2 : d.rim ⊆ pt '' ({z : ℂ | 0 ≤ z.im} ∩ closedBall (d.center : ℂ) d.radius) := by
    refine closure_minimal ?_ h1
    rintro _ ⟨z, hz, rfl⟩
    rw [N62_8Fin.cap_points] at hz
    have h0 : 0 < z.im := hz.1
    exact ⟨z, ⟨h0.le, ball_subset_closedBall hz.2⟩, rfl⟩
  obtain ⟨z, ⟨h3, h4⟩, rfl⟩ := h2 hp
  exact ⟨z, h3, by rwa [mem_closedBall, dist_eq_norm] at h4, rfl⟩

theorem im_real {z : ℂ} (h : z.im = 0) : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h)

theorem rim_cases {d : Receiver} {p : Sph} (hp : p ∈ d.rim) : p ∈ half ∨ ∃ x ∈ Icc (d.center - d.radius) (d.center + d.radius), p = realPt x := by
  obtain ⟨z, h1, h2, rfl⟩ := rim_pt hp
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨z, h, rfl⟩
  · right
    have e := im_real h.symm
    rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
    exact ⟨z.re, ⟨by linarith [h2.1], by linarith [h2.2]⟩, congrArg pt e⟩

theorem rim_cl {d : Receiver} : d.rim ⊆ closure half := fun p hp => by
  rcases rim_cases hp with h | ⟨x, -, rfl⟩
  · exact subset_closure h
  · exact Slit.realPt_closure x

/-- The real value of the last chart. -/
def outv (a : Arrival) (x : ℝ) : ℝ := (hf a.stem ((a.port a.chosen + x : ℝ) : ℂ)).re

variable {a : Arrival}

theorem outv_out (_S : Slit a.stem a.z a.x a.port a.seam) {x : ℝ} (hx : a.chosen.sign * x < -a.width) :
    a.port a.chosen + x ∉ Icc (a.port .left) (a.port .right) ∧ a.chosen.opp.sign * a.port a.chosen.opp < a.chosen.opp.sign * (a.port a.chosen + x) := by
  have h1 := N64_4Fin.port_far a
  have key : ∀ s : Side, a.port s + s.sign * (-a.width) = a.port s.opp → s.sign * x < -a.width →
      a.port s + x ∉ Icc (a.port .left) (a.port .right) ∧ s.opp.sign * a.port s.opp < s.opp.sign * (a.port s + x) := fun s h hx => by
    cases s with
    | left =>
      simp only [Side.sign, Side.opp] at h hx ⊢
      exact ⟨fun h2 => by linarith [h2.2], by linarith⟩
    | right =>
      simp only [Side.sign, Side.opp] at h hx ⊢
      exact ⟨fun h2 => by linarith [h2.1], by linarith⟩
  exact key _ h1 hx

theorem outv_eq (S : Slit a.stem a.z a.x a.port a.seam) {x : ℝ} (hx : a.chosen.sign * x < -a.width) : nmap a a.turns (realPt x) = realPt (outv a x) := by
  rw [nmap_last, S.f_real]
  exact congrArg pt (S.out_real (outv_out S hx).1).2

theorem outv_mono (S : Slit a.stem a.z a.x a.port a.seam) {x y : ℝ} (hx : a.chosen.sign * x < -a.width) (hy : a.chosen.sign * y < -a.width) (h : x < y) :
    outv a x < outv a y := by
  have h1 := (outv_out S hx).2
  have h2 := (outv_out S hy).2
  have key : ∀ s : Side, s.sign * a.port s < s.sign * (a.port a.chosen + x) → s.sign * a.port s < s.sign * (a.port a.chosen + y) → outv a x < outv a y := fun s h1 h2 => by
    cases s with
    | left =>
      have := out_mono S .left (v' := a.port a.chosen + x) h2 (by simp only [Side.sign]; linarith)
      simp only [Side.sign] at this; unfold outv; linarith
    | right =>
      have := out_mono S .right (v' := a.port a.chosen + y) h1 (by simp only [Side.sign]; linarith)
      simp only [Side.sign] at this; unfold outv; linarith
  exact key _ h1 h2

theorem outv_cont (S : Slit a.stem a.z a.x a.port a.seam) : Continuous (outv a) := by
  have h2 : Continuous fun t : ℝ => hf a.stem ((a.port a.chosen + t : ℝ) : ℂ) :=
    S.cont.comp_continuous (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)) fun t => by show 0 ≤ (((a.port a.chosen + t : ℝ) : ℂ)).im; simp
  exact Complex.continuous_re.comp h2

/-- **The last chart beyond the far corner.** -/
theorem far_inj (S : Slit a.stem a.z a.x a.port a.seam) {d : Receiver} (hx : ∀ x ∈ Icc (d.center - d.radius) (d.center + d.radius), a.chosen.sign * x < -a.width) :
    InjOn (nmap a a.turns) d.rim := by
  have hw := N62_7Fin.width_pos S
  have hnr : ∀ y : ℝ, realPt y ∈ a.chosen.toRight '' d.rim → y < -a.width := by
    rintro y ⟨p, hp, e⟩
    have e2 : p = realPt (a.chosen.sign * y) := by rw [← N1_1.toRight_invol a.chosen p, e, N64_4Fin.toRight_real]
    rcases rim_cases hp with h | ⟨x, h, e3⟩
    · rw [e2] at h; exact absurd h (Slit.real_notMem_half _)
    · have e4 : a.chosen.sign * y = x := N43_3Fin.realPt_injective (e2.symm.trans e3)
      have := hx x h
      rwa [← e4, N64_4Fin.sign_mul] at this
  have hinj := (place_facts S a.chosen).2.2.2 (a.chosen.toRight '' d.rim) (by rintro _ ⟨p, hp, rfl⟩; exact N63_6Fin.toRight_cl _ (rim_cl hp)) (fun y hy h => by
    have h1 := hnr y h
    have hm := S.mid
    have hw' : a.width = a.port .right - a.port .left := rfl
    have h2 : -a.width < a.chosen.sign * (a.seam - a.port a.chosen) := by
      cases a.chosen
      · simp only [Side.sign]; linarith [hm.2]
      · simp only [Side.sign]; linarith [hm.1]
    linarith [hy.1]) (.inl fun h => by
      have := hnr 0 (by rwa [show realPt 0 = pt 0 by unfold realPt; rw [Complex.ofReal_zero]])
      linarith)
  intro p hp q hq e
  rw [nmap_place, nmap_place, ite_eq_right (lt_irrefl _)] at e
  have := hinj ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ e
  exact (Function.LeftInverse.injective (N1_1.toRight_invol a.chosen)) this

end IGBlueprint.Lib.N65_3Fin
