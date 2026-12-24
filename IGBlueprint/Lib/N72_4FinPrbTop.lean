import IGBlueprint.Lib.N72_4FinUseRst
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 72.4, `ProbeStep`: the first contact is on the arc

`cross_sph`: in the closed half-plane an arc from `x_b` to `x_a` meets each connected set which contains a real point between them and a far point. `first_on`:
a curve which starts at a real point between the ends of an excursion `(a, b)` of the wall `A` meets `A` for the first time, off the real line, at a time in `(a, b)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Prb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont)

/-- The points of a set of the sphere in the coordinate at `y`. -/
theorem shift_conn {P : Set Sph} (hP : IsPreconnected P) (hp : pole ∉ P) (y : ℝ) : IsPreconnected {z : ℂ | pt (z + y) ∈ P} := by
  have h1 : IsPreconnected (pt ⁻¹' P) := hP.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap fun q hq => by
    induction q using OnePoint.rec with
    | infty => exact absurd hq hp
    | coe z => exact ⟨z, rfl⟩
  exact h1.preimage_of_isOpenMap (f := fun z : ℂ => z + y) (add_left_injective _) (Homeomorph.addRight (y : ℂ)).isOpenMap fun z _ => ⟨z - y, sub_add_cancel _ _⟩

/-- **A connected set from a point under the arc to a far point meets the arc.** -/
theorem cross_sph {J K : Set Sph} (hJ : IsCompact J) (hJc : IsPreconnected J) (hJh : J ⊆ closure half) (hJp : pole ∉ J) {xb y xa : ℝ} (hb : xb < y) (ha : y < xa)
    (mb : realPt xb ∈ J) (ma : realPt xa ∈ J) (hK : IsPreconnected K) (hKh : K ⊆ closure half) (hKp : pole ∉ K) (my : realPt y ∈ K) {β : ℂ} (mβ : pt β ∈ K)
    (hfar : ∀ z, pt z ∈ J → ‖z - y‖ < ‖β - y‖) : (K ∩ J).Nonempty := by
  have hJk : IsCompact {z : ℂ | pt (z + y) ∈ J} := by
    refine Metric.isCompact_of_isClosed_isBounded (hJ.isClosed.preimage (OnePoint.continuous_coe.comp (continuous_id.add continuous_const : Continuous fun z : ℂ => z + y))) ?_
    refine (Metric.isBounded_ball (x := (0:ℂ)) (r := ‖β - y‖)).subset fun z hz => ?_
    rw [mem_ball_zero_iff]
    simpa using hfar _ hz
  have hc : ∀ {P : Set Sph} {x : ℝ}, realPt x ∈ P → ((x - y : ℝ) : ℂ) ∈ {z : ℂ | pt (z + y) ∈ P} := fun {P x} h => by
    show pt (((x - y : ℝ) : ℂ) + y) ∈ P
    have : ((x - y : ℝ) : ℂ) + y = (x : ℂ) := by push_cast; ring
    rw [this]; exact h
  have him : ∀ {P : Set Sph}, P ⊆ closure half → ∀ z ∈ {z : ℂ | pt (z + y) ∈ P}, 0 ≤ z.im := fun {P} h z hz => by
    have := N10_8Fin.mem_closed.1 (h hz)
    simpa using this
  obtain ⟨z, h1, h2⟩ := N10_8Fin.cross_far hJk (shift_conn hJc hJp y) (him hJh) (xL := xb - y) (xR := xa - y) (by linarith) (by linarith) (hc mb) (hc ma)
    (shift_conn hK hKp y) (him hKh) (by have := hc my; rwa [sub_self, Complex.ofReal_zero] at this) (b := β - y)
    (by show pt (β - y + y) ∈ K; rwa [sub_add_cancel]) fun z hz => by simpa using hfar _ hz
  exact ⟨_, h1, h2⟩

/-- **The first contact is on the arc of the excursion.** `P` is the probe until its first contact. -/
theorem first_on {A : Curve} (hs : A.start = pole) (hA : A.Simple) (hAh : A.trace ⊆ closure half) {q : ℝ} (hq : A.finish = realPt q) {a b xa xb y v : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hxa : A.run a = realPt xa) (hxb : A.run b = realPt xb) (ho : ∀ r ∈ Ioo a b, A.run r ∈ half) (hqb : q < xb)
    (hby : xb < y) (hya : y < xa) {P : Set Sph} (hP : IsPreconnected P) (hPh : P ⊆ closure half) (hPp : pole ∉ P) (my : realPt y ∈ P) (hv : v ∈ Ioo (0:ℝ) 1)
    (mv : A.run v ∈ P) (hvh : A.run v ∈ half) (hd : ∀ x ∈ P, x ∈ A.trace → x = A.run v) : v ∈ Ioo a b := by
  have hne : ∀ x, A.run v ≠ realPt x := fun x e => N7_3Fin.realPt_not_half x (e ▸ hvh)
  have hp0 : ∀ r ∈ Icc (0:ℝ) 1, A.run r = pole → r = 0 := fun r hr e => hA hr ⟨le_rfl, zero_le_one⟩ (e.trans hs.symm)
  by_contra hn
  have hvn : v < a ∨ b < v := by
    by_contra h
    push Not at h
    refine hn ⟨lt_of_le_of_ne h.1 fun e => hne xa (e ▸ hxa), lt_of_le_of_ne h.2 fun e => hne xb (e ▸ hxb)⟩
  set J := A.run '' Icc a b with hJd
  have hI : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.le hb.le
  have hJ : IsCompact J := isCompact_Icc.image (run_cont A)
  have hJc : IsPreconnected J := isPreconnected_Icc.image _ (run_cont A).continuousOn
  have hJh : J ⊆ closure half := by rintro _ ⟨r, hr, rfl⟩; exact hAh ⟨r, hI hr, rfl⟩
  have hJp : pole ∉ J := by
    rintro ⟨r, hr, e⟩
    have := hp0 r (hI hr) e
    linarith [hr.1]
  have hPJ : ∀ x ∈ P, x ∉ J := by
    rintro x hx ⟨r, hr, rfl⟩
    have := hA (hI hr) ⟨hv.1.le, hv.2.le⟩ (hd _ hx ⟨r, hI hr, rfl⟩)
    rcases hvn with h | h
    · linarith [hr.1]
    · linarith [hr.2]
  have hreal : ∀ x : ℝ, realPt x ∈ J → x = xa ∨ x = xb := by
    rintro x ⟨r, hr, e⟩
    rcases hr.1.eq_or_lt with h | h
    · left; rw [← h, hxa] at e; exact (N43_3Fin.realPt_injective e).symm
    rcases hr.2.eq_or_lt with h' | h'
    · right; rw [h', hxb] at e; exact (N43_3Fin.realPt_injective e).symm
    · exact absurd (e ▸ ho r ⟨h, h'⟩) (N7_3Fin.realPt_not_half x)
  -- a bound for the arc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z, pt z ∈ J → ‖z - y‖ < M := by
    have h1 : IsCompact (value '' J) := hJ.image_of_continuousOn fun x hx => by
      induction x using OnePoint.rec with
      | infty => exact absurd hx hJp
      | coe z => exact ((OnePoint.continuousAt_coe (f := value)).2 (by exact continuousAt_id)).continuousWithinAt
    obtain ⟨M, hM⟩ := h1.isBounded.subset_ball (y : ℂ)
    exact ⟨M, fun z hz => by have := hM ⟨pt z, hz, rfl⟩; rwa [N59_2Fin.value_pt, Metric.mem_ball, dist_eq_norm] at this⟩
  have mb : realPt xb ∈ J := ⟨b, ⟨hab.le, le_rfl⟩, hxb⟩
  have ma : realPt xa ∈ J := ⟨a, ⟨le_rfl, hab.le⟩, hxa⟩
  rcases hvn with h | h
  · -- back to the pole
    have h1 : Tendsto A.run (𝓝[>] 0) (𝓝 pole) := by
      have := (run_cont A).tendsto 0
      rw [show A.run 0 = pole from hs] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : (pt '' Metric.closedBall (y : ℂ) M)ᶜ ∈ 𝓝 pole := by
      refine ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e
    obtain ⟨r, hr, hr2⟩ := ((h1.eventually h2).and (Ioo_mem_nhdsGT hv.1)).exists
    have hrI : Icc r v ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hr2.1.le hv.2.le
    have h3 : A.run r ≠ pole := fun e => hr2.1.ne' (hp0 r (hrI ⟨le_rfl, hr2.2.le⟩) e)
    obtain ⟨β, hβ⟩ : ∃ β : ℂ, A.run r = pt β := by
      revert h3; generalize A.run r = x
      induction x using OnePoint.rec with
      | infty => exact fun h => absurd rfl h
      | coe z => exact fun _ => ⟨z, rfl⟩
    have h4 : M < ‖β - y‖ := by
      by_contra h5
      exact hr ⟨β, by rw [Metric.mem_closedBall, dist_eq_norm]; exact not_lt.1 h5, hβ.symm⟩
    obtain ⟨x, hx, hxJ⟩ := cross_sph (K := P ∪ A.run '' Icc r v) hJ hJc hJh hJp hby hya mb ma
      (hP.union _ mv ⟨v, ⟨hr2.2.le, le_rfl⟩, rfl⟩ (isPreconnected_Icc.image _ (run_cont A).continuousOn))
      (union_subset hPh (by rintro _ ⟨s, hs, rfl⟩; exact hAh ⟨s, hrI hs, rfl⟩))
      (by
        rintro (h | ⟨s, hs, e⟩)
        · exact hPp h
        · have := hp0 s (hrI hs) e
          linarith [hs.1, hr2.1])
      (Or.inl my) (β := β) (Or.inr ⟨r, ⟨le_rfl, hr2.2.le⟩, hβ⟩) fun z hz => (hM z hz).trans h4
    rcases hx with hx | ⟨s, hs, rfl⟩
    · exact hPJ x hx hxJ
    · obtain ⟨s', hs', e⟩ := hxJ
      have := hA (hI hs') (hrI hs) e
      linarith [hs'.1, hs.2]
  · -- along the wall to its end, then on the real line to the left
    set R := min q (y - |M| - 1) with hR
    have hvI : Icc v 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hv.1.le le_rfl
    have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    have hfin : A.run 1 = realPt q := hq
    have hcR : IsPreconnected (P ∪ A.run '' Icc v 1 ∪ realPt '' Icc R q) :=
      IsPreconnected.union (realPt q) (Or.inr ⟨1, ⟨hv.2.le, le_rfl⟩, hfin⟩) ⟨q, ⟨min_le_left _ _, le_rfl⟩, rfl⟩
        (hP.union _ mv ⟨v, ⟨le_rfl, hv.2.le⟩, rfl⟩ (isPreconnected_Icc.image _ (run_cont A).continuousOn)) (isPreconnected_Icc.image _ hrc.continuousOn)
    obtain ⟨x, hx, hxJ⟩ := cross_sph (K := P ∪ A.run '' Icc v 1 ∪ realPt '' Icc R q) hJ hJc hJh hJp hby hya mb ma hcR
      (union_subset (union_subset hPh (by rintro _ ⟨s, hs, rfl⟩; exact hAh ⟨s, hvI hs, rfl⟩)) (by
        rintro _ ⟨s, -, rfl⟩; exact N10_8Fin.mem_closed.2 (by simp)))
      (by
        rintro ((h | ⟨s, hs, e⟩) | ⟨s, -, e⟩)
        · exact hPp h
        · have := hp0 s (hvI hs) e
          linarith [hs.1, hv.1]
        · exact OnePoint.coe_ne_infty _ e)
      (Or.inl (Or.inl my)) (β := (R : ℂ)) (Or.inr ⟨R, ⟨le_rfl, min_le_left _ _⟩, rfl⟩) fun z hz => (hM z hz).trans (by
        have h1 : R ≤ y - |M| - 1 := min_le_right _ _
        have h2 : ‖(R : ℂ) - y‖ = |R - y| := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [h2]
        have h3 := neg_abs_le (R - y)
        linarith [le_abs_self M])
    rcases hx with (hx | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩
    · exact hPJ x hx hxJ
    · obtain ⟨s', hs', e⟩ := hxJ
      have := hA (hI hs') (hvI hs) e
      linarith [hs'.2, hs.1]
    · rcases hreal s hxJ with e | e <;> linarith [hs.2]

end IGBlueprint.Lib.N72_4Fin.Prb
