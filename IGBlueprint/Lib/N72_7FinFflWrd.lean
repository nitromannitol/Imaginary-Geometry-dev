import IGBlueprint.Lib.N72_7FinFflLoc
import IGBlueprint.Lib.N42_1FinCum

/-!
# Node 72.7, `FlowStep`: the heights

`Tre.word`: the heights of the two transported words correspond off finitely many points. `Tre.zero`: the weights at the origin agree.
`Tre.far`: the heights beyond `e'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin

variable {v v' : Word} {a a' : Stage} {e κ e' κ' k : ℝ} {T T' : ℝ≥0}

theorem marks_fin (w : Word) : w.marks.Finite := ((finite_range _).union (finite_range _)).insert _

theorem off_marks {w : Word} {z : ℝ} (hz : z ∉ w.marks) (s : Side) : ∀ m ∈ w.atSide s, m.1 ≠ z := fun m hm he =>
  hz ((N7_1H.mem_marks w z).2 (by cases s; exacts [Or.inr (Or.inl ⟨m, hm, he⟩), Or.inr (Or.inr ⟨m, hm, he⟩)]))

theorem pre_fin (he : 0 < e) (hκ : 0 < κ) {F : Set ℝ} (hF : F.Finite) : {x : ℝ | e + κ * x ≠ 0 ∧ mr e κ x ∈ F}.Finite :=
  Set.Finite.of_injOn (f := mr e κ) (t := F) (fun _ hx => hx.2) (fun _ hx _ hy h => mr_inj he hκ hx.1 hy.1 h) hF

namespace Tre

variable (h : Tre v v' a a' e κ T T' e' κ')
include h

/-- **The heights of the two transported words.** -/
theorem word (hv : v.ordered) (hv' : v'.ordered) (c : ℝ) (hw : ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, v'.heights k x = v.heights k (mr e κ x) + if e + κ * x < 0 then c else 0) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, (pushed v' (dr a') T').heights k x = (pushed v (dr a) T).heights k (mr e' κ' x) + if e' + κ' * x < 0 then c else 0 := by
  obtain ⟨E₀, hE₀, hw⟩ := hw
  have he := h.he
  have hκ := h.hκ
  have he' := h.pe'
  have hκ' := h.pk'
  have hd := h.o.drv
  have hd' := h.o'.drv
  set F₁ : Set ℝ := E₀ ∪ v'.marks ∪ {x : ℝ | e + κ * x ≠ 0 ∧ mr e κ x ∈ v.marks} with hF₁
  refine ⟨{0} ∪ {-(e' / κ')} ∪ (locs v' (dr a') T' : Set ℝ) ∪ {x : ℝ | e' + κ' * x ≠ 0 ∧ mr e' κ' x ∈ (locs v (dr a) T : Set ℝ)} ∪ img (dr a') T' '' F₁, ?_, fun x hx => ?_⟩
  · exact ((((finite_singleton _).union (finite_singleton _)).union (Finset.finite_toSet _)).union (pre_fin he' hκ' (Finset.finite_toSet _))).union
      (((hE₀.union (marks_fin _)).union (pre_fin he hκ (marks_fin _))).image _)
  simp only [mem_union, mem_singleton_iff, not_or] at hx
  obtain ⟨⟨⟨⟨x0, xb⟩, xl⟩, xl'⟩, xi⟩ := hx
  have hb : e' + κ' * x ≠ 0 := fun hb => xb (by field_simp; linear_combination hb)
  have xl2 : mr e' κ' x ∉ locs v (dr a) T := fun h1 => xl' ⟨hb, h1⟩
  obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.sign * x := by
    rcases lt_or_gt_of_ne x0 with h1 | h1
    · exact ⟨.left, by simpa [Side.sign] using h1⟩
    · exact ⟨.right, by simpa [Side.sign] using h1⟩
  by_cases hi : ∃ z, 0 < s.sign * z ∧ Al (dr a') T' z ∧ img (dr a') T' z = x
  · obtain ⟨z, hz, ha, hzx⟩ := hi
    have zF : z ∉ F₁ := fun h1 => xi ⟨z, h1, hzx⟩
    simp only [hF₁, mem_union, not_or] at zF
    obtain ⟨⟨z1, z2⟩, z3⟩ := zF
    have hzb : e + κ * z ≠ 0 := fun h1 => hb (by rw [← hzx]; exact h.img_bad h1)
    have z4 : mr e κ z ∉ v.marks := fun h1 => z3 ⟨hzb, h1⟩
    rw [hd'.heights_alive k s v' hz ha hzx hs xl (off_marks z2 s), hw z z1]
    obtain ⟨-, h2⟩ := h.img_mr ha hzb
    have h3 := h.al_mr ha hzb
    rw [hzx] at h2
    have hsg := h.sgn ha
    rw [hzx] at hsg
    obtain ⟨s', hs'⟩ : ∃ s' : Side, 0 < s'.sign * mr e κ z := by
      rcases lt_or_gt_of_ne (h.o.ne0 h3) with h1 | h1
      · exact ⟨.left, by simpa [Side.sign] using h1⟩
      · exact ⟨.right, by simpa [Side.sign] using h1⟩
    have h4 := img_side hd hs' h3
    rw [h2] at h4
    rw [hd.heights_alive k s' v hs' h3 h2 h4 xl2 (off_marks z4 s')]
    congr 1
    exact if_congr hsg.2 rfl rfl
  · push Not at hi
    have hR : 0 < e' + κ' * x := by
      by_contra hn
      have hn' : e' + κ' * x < 0 := lt_of_le_of_ne (not_lt.1 hn) hb
      have hbd := h.bad
      have hbd' := h.img_bad hbd
      set p := -(e / κ) with hp
      have hap := h.al' hbd.le
      have hp0 : p < 0 := by rw [hp]; exact neg_neg_of_pos (by positivity)
      have hxp : x < img (dr a') T' p := by
        by_contra h1
        have := mul_le_mul_of_nonneg_left (not_lt.1 h1) hκ'.le
        linarith
      have hp1 : 0 < Side.left.sign * p := by simpa [Side.sign] using hp0
      obtain ⟨z, h1, h2, h3⟩ := hd'.surj (s := .left) (m := p) (y := x) hp1.le (by rw [hd'.loc_self hp1 hap]; simpa [Side.sign] using hxp)
      have hz0 := hp1.trans h1
      have h4 := img_side hd' hz0 h2
      rw [h3] at h4
      have hsl : s = .left := by
        cases s
        · rfl
        · simp only [Side.sign] at hs h4; linarith
      subst hsl
      exact hi z hz0 h2 h3
    have hs2 : 0 < s.sign * mr e' κ' x := (mr_sign he' hκ' hR s).2 hs
    rw [hd'.heights_flank k s v' hs xl (fun m hm => ordered_side hv' hm) hi, hd.heights_flank k s v hs2 xl2 (fun m hm => ordered_side hv hm) fun y hy ha hyx => ?_,
      ite_eq_right (not_lt.2 hR.le), add_zero]
    have h1 : y < e := h.img_lt ha (by rw [hyx]; exact mr_lt he' hR)
    obtain ⟨h2, h3⟩ := mi_pos he hκ h1
    have h4 := h.al_mi ha h1.ne
    obtain ⟨h5, h6⟩ := h.img_mr h4 h3.ne'
    rw [h2, hyx] at h6
    exact hi _ ((mr_sign he hκ h3 s).1 (by rwa [h2])) h4 (mr_inj he' hκ' hb h5 h6).symm

/-- **The heights beyond `e'`.** -/
theorem far (c : ℝ) (hw : ∃ E : Set ℝ, E.Finite ∧ ∀ y ∉ E, e < y → v.heights k y = c) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ y ∉ E, e' < y → (pushed v (dr a) T).heights k y = c := by
  obtain ⟨E₀, hE₀, hw⟩ := hw
  have hd := h.o.drv
  have he1 : 0 < Side.right.sign * e := by simpa [Side.sign] using h.he
  refine ⟨(locs v (dr a) T : Set ℝ) ∪ img (dr a) T '' (E₀ ∪ v.marks), (Finset.finite_toSet _).union ((hE₀.union (marks_fin _)).image _), fun y hy hey => ?_⟩
  simp only [mem_union, not_or] at hy
  obtain ⟨z, h1, h2, h3⟩ := hd.surj (s := .right) (m := e) (y := y) he1.le (by rw [hd.loc_self he1 (h.al le_rfl), h.ee]; simpa [Side.sign] using hey)
  have hz : z ∉ E₀ ∪ v.marks := fun h4 => hy.2 ⟨z, h4, h3⟩
  simp only [mem_union, not_or] at hz
  rw [hd.heights_alive k .right v (he1.trans h1) h2 h3 (by simpa [Side.sign] using h.pe'.trans hey) hy.1 (off_marks hz.2 _)]
  exact hw z hz.1 (by simpa [Side.sign] using h1)

end Tre

/-- **The weights at the origin** are read from the heights near the origin. -/
theorem zero_eq {w w' : Word} (hk : 0 < k) (he : 0 < e) (hκ : 0 < κ) (hw : w.ordered) (hw' : w'.ordered) (c : ℝ)
    (hE : ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, w'.heights k x = w.heights k (mr e κ x) + if e + κ * x < 0 then c else 0) (s : Side) : w'.cum s 0 = w.cum s 0 := by
  obtain ⟨E, hE, h1⟩ := hE
  have inj : ∀ {F : Set ℝ}, F.Finite → ((fun r => s.sign * r) ⁻¹' F).Finite := fun hF => hF.preimage fun a _ b _ h => mul_left_cancel₀ (sign_ne s) h
  have t0 : Tendsto (fun r : ℝ => s.sign * r) (𝓝[>] 0) (𝓝 0) := by
    have := (by fun_prop : Continuous fun r : ℝ => s.sign * r).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < e + κ * (s.sign * r) := by
    have h2 : ContinuousAt (fun x : ℝ => e + κ * x) 0 := by fun_prop
    exact t0.eventually (h2.eventually (lt_mem_nhds (by simpa using he)))
  have t1 : Tendsto (fun r : ℝ => |mr e κ (s.sign * r)|) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : ContinuousAt (mr e κ) 0 := cont_mr (by simpa using he.ne')
      have h3 := (h2.tendsto.comp t0).abs
      simpa [mr] using h3
    · filter_upwards [e1, self_mem_nhdsWithin] with r h2 hr
      refine abs_pos.2 (mr_ne he hκ h2.ne' (mul_ne_zero (sign_ne s) (show (0:ℝ) < r from hr).ne'))
  have m1 := (inj hE).union ((inj (marks_fin w')).union (inj (pre_fin he hκ (marks_fin w))))
  have e2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr0, h2, h3, h4, h5⟩ := (e2.and (e1.and ((avoid_finite m1 0).and ((cum_right w' s 0).and (t1.eventually (cum_right w s 0)))))).exists
  simp only [mem_union, mem_preimage, not_or] at h3
  obtain ⟨g1, g2, g3⟩ := h3
  have hx : s.sign * r ∈ s.ray := by
    show 0 < s.sign * (s.sign * r)
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hr0
  have hx' : mr e κ (s.sign * r) ∈ s.ray := (mr_sign he hκ h2 s).2 hx
  have g4 : mr e κ (s.sign * r) ∉ w.marks := fun h => g3 ⟨h2.ne', h⟩
  have h6 := h1 _ g1
  rw [ite_eq_right (not_lt.2 h2.le), add_zero, heights_cum hw' hx g2, heights_cum hw hx' g4] at h6
  have h7 : s.sign * lam k ≠ 0 := mul_ne_zero (sign_ne s) (N42_1Fin.lam_pos hk).ne'
  have h8 := add_left_cancel (mul_left_cancel₀ h7 h6)
  rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, abs_of_pos hr0] at h8
  rw [← h4, h8, h5]

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl
