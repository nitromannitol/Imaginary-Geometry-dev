import IGBlueprint.Lib.N72_7FinFflRea
import IGBlueprint.Lib.N42_1FinFlowP

/-!
# Node 72.7, `FlowStep`: the marks

`Tre.loc_mr`: the transported marks of the two words correspond under `mr e' κ'`, also those which were swallowed. `Tre.sites`: the sites of the two
transported words, `Tre.none`, `Tre.none'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin
open InteractingSLE.MartChar.RealFlow

variable {v v' : Word} {a a' : Stage} {e κ e' κ' : ℝ} {T T' : ℝ≥0}

theorem img_side {W : ℝ → ℝ} {t : ℝ} (hd : Drv W t) {s : Side} {z : ℝ} (hz : 0 < s.sign * z) (ha : Al W t z) : 0 < s.sign * img W t z := by
  cases s
  · obtain ⟨u, hu⟩ := Drv.al_neg.2 ha
    have h1 := InteractingSLE.re_fwdMap_pos hd.neg.cont hd.neg.zero (by simpa [Side.sign] using hz) hu ⟨hd.pos.le, le_rfl⟩
    have h2 : 0 < img (fun s => -W s) t (-z) := h1
    rw [hd.img_neg] at h2
    simpa [Side.sign] using h2
  · obtain ⟨u, hu⟩ := id ha
    have h2 : 0 < img W t z := InteractingSLE.re_fwdMap_pos hd.cont hd.zero (by simpa [Side.sign] using hz) hu ⟨hd.pos.le, le_rfl⟩
    simpa [Side.sign] using h2

theorem loc_side {W : ℝ → ℝ} {t : ℝ} (hd : Drv W t) (s : Side) (m : ℝ) : 0 ≤ s.sign * loc s W t m := by
  have key : ∀ {W : ℝ → ℝ} (_ : Drv W t) (m : ℝ), 0 ≤ loc .right W t m := fun {W} hd m => by
    show 0 ≤ rightImg W m t - W t
    exact sub_nonneg.2 (le_rightImg hd.cont m hd.pos.le)
  cases s
  · rw [Drv.loc_left]; simpa [Side.sign] using key hd.neg (-m)
  · simpa [Side.sign] using key hd m

/-- A mark is moved at most to the image of a point beyond it, through a correspondence of the points beyond. -/
theorem loc_le {W W' : ℝ → ℝ} {t t' : ℝ} (hd : Drv W t) (hd' : Drv W' t') {s : Side} {m m' : ℝ} (hm' : 0 ≤ s.sign * m') {φ : ℝ → ℝ}
    (hφ : ContinuousAt φ (loc s W' t' m')) (H : ∀ᶠ Y in 𝓝 (loc s W' t' m'), ∀ z, s.sign * m' < s.sign * z → Al W' t' z → img W' t' z = Y →
      ∃ y, Al W t y ∧ s.sign * m < s.sign * y ∧ 0 < s.sign * y ∧ img W t y = φ Y) :
    s.sign * loc s W t m ≤ s.sign * φ (loc s W' t' m') := by
  set L := loc s W' t' m' with hL
  have t0 : Tendsto (fun r : ℝ => L + s.sign * r) (𝓝[>] 0) (𝓝 L) := by
    have h1 : Tendsto (fun r : ℝ => L + s.sign * r) (𝓝 0) (𝓝 (L + s.sign * 0)) := (by fun_prop : Continuous fun r : ℝ => L + s.sign * r).tendsto 0
    rw [mul_zero, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ((hφ.tendsto.comp t0).const_mul s.sign) ?_
  filter_upwards [t0.eventually H, self_mem_nhdsWithin] with r h1 hr
  have h2 : s.sign * L < s.sign * (L + s.sign * r) := by
    have h3 : s.sign * (L + s.sign * r) = s.sign * L + r := by linear_combination r * sign_sq s
    rw [h3]; linarith [show (0:ℝ) < r from hr]
  obtain ⟨z, hz, ha, he⟩ := hd'.surj hm' h2
  obtain ⟨y, h3, h4, h5, h6⟩ := h1 z hz ha he
  show _ ≤ s.sign * φ (L + s.sign * r)
  rw [← h6]
  exact (hd.order h5 h3 fun h => h4.ne (by rw [h])).2 h4

theorem mr_ord (he : 0 < e) (hκ : 0 < κ) {x y : ℝ} (hx : 0 < e + κ * x) (hy : 0 < e + κ * y) (s : Side) : s.sign * mr e κ x < s.sign * mr e κ y ↔ s.sign * x < s.sign * y := by
  cases s
  · simp only [Side.sign, neg_mul, one_mul, neg_lt_neg_iff]; exact mr_mono he hκ (mul_pos hx hy)
  · simp only [Side.sign, one_mul]; exact mr_mono he hκ (mul_pos hy hx)

theorem mi_pos (he : 0 < e) (hκ : 0 < κ) {y : ℝ} (hy : y < e) : mr e κ (mi e κ y) = y ∧ 0 < e + κ * mi e κ y := by
  obtain ⟨h1, h2⟩ := mr_inv he hκ hy.ne
  refine ⟨h1, ?_⟩
  unfold mi; rw [h2]
  have : 0 < e - y := by linarith
  positivity

theorem mi_mr (he : 0 < e) (hκ : 0 < κ) {x : ℝ} (hx : 0 < e + κ * x) : mi e κ (mr e κ x) = x := by
  obtain ⟨h1, h2⟩ := mi_pos he hκ (mr_lt he hx)
  exact mr_inj he hκ h2.ne' hx.ne' h1

theorem cont_mr {x : ℝ} (hx : e + κ * x ≠ 0) : ContinuousAt (mr e κ) x := by
  unfold mr
  exact ContinuousAt.div (by fun_prop) (by fun_prop) hx

theorem cont_mi (hκ : 0 < κ) {y : ℝ} (hy : y ≠ e) : ContinuousAt (mi e κ) y := by
  unfold mi
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hκ.ne' (sub_ne_zero.2 hy.symm))

theorem mem_pushed {W : ℝ → ℝ} {t : ℝ} {w : Word} {s : Side} {x : ℝ} : x ∈ (pushed w W t).sites s ↔ ∃ m ∈ w.sites s, loc s W t m = x := by
  show (∃ b, (x, b) ∈ (pushed w W t).atSide s) ↔ _
  rw [atSide_pushed]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨p, hp, h1⟩ := List.mem_map.1 hb
    exact ⟨p.1, ⟨p.2, hp⟩, congrArg Prod.fst h1⟩
  · rintro ⟨m, ⟨b, hb⟩, rfl⟩
    exact ⟨b, List.mem_map.2 ⟨(m, b), hb, rfl⟩⟩

theorem site_side {w : Word} (hw : w.ordered) {s : Side} {m : ℝ} (hm : m ∈ w.sites s) : 0 ≤ s.sign * m := by
  obtain ⟨b, hb⟩ := hm
  exact ordered_side hw hb

namespace Tre

variable (h : Tre v v' a a' e κ T T' e' κ')
include h

theorem img_lt {y : ℝ} (ha : Al (dr a) T y) (hy : img (dr a) T y < e') : y < e := by
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h1 | h1
  · rw [← h1, h.ee] at hy; exact lt_irrefl _ hy
  · have h2 := h.o.drv.mono (s := .right) (z := e) (z' := y) (by simpa [Side.sign] using h.he) (by simpa [Side.sign] using h1) (h.al le_rfl) ha
    simp only [Side.sign, one_mul, h.ee] at h2
    linarith

/-- **The transported marks correspond.** -/
theorem loc_mr {s : Side} {m : ℝ} (hm : 0 ≤ s.sign * m) (hR : 0 < e + κ * m) :
    0 < e' + κ' * loc s (dr a') T' m ∧ loc s (dr a) T (mr e κ m) = mr e' κ' (loc s (dr a') T' m) := by
  have he := h.he
  have hκ := h.hκ
  have he' := h.pe'
  have hκ' := h.pk'
  have hd := h.o.drv
  have hd' := h.o'.drv
  set L := loc s (dr a') T' m with hL
  have hR' : 0 < e' + κ' * L := by
    cases s
    · have hb := h.bad
      have hb' := h.img_bad hb
      set p := -(e / κ) with hp
      have hap := h.al' hb.le
      have hp0 : p < 0 := by rw [hp]; exact neg_neg_of_pos (by positivity)
      have hpm : p < m := by
        by_contra hn
        have := mul_le_mul_of_nonneg_left (not_lt.1 hn) hκ.le
        linarith
      have h1 := (hd'.order (s := .left) (m := m) (z := p) (by simpa [Side.sign] using hp0) hap hpm.ne').2 (by simpa [Side.sign] using hpm)
      have h2 : loc .left (dr a') T' m ≠ img (dr a') T' p := fun h2 =>
        hpm.ne' (eq_of_loc hd' (s := .left) (show 0 < Side.left.sign * p by simpa [Side.sign] using hp0) hap h2)
      have h3 : img (dr a') T' p < L := lt_of_le_of_ne (by simpa [Side.sign] using h1) h2.symm
      have := mul_lt_mul_of_pos_left h3 hκ'
      linarith
    · have h1 := loc_side hd' .right m
      simp only [Side.sign, one_mul] at h1
      have := mul_nonneg hκ'.le h1
      linarith
  have cR : ContinuousAt (fun Y => e' + κ' * Y) L := by fun_prop
  have hA : s.sign * loc s (dr a) T (mr e κ m) ≤ s.sign * mr e' κ' L := by
    refine loc_le hd hd' hm (cont_mr hR'.ne') ?_
    filter_upwards [cR.eventually (lt_mem_nhds hR')] with Y hY z hz ha hzY
    have hz0 : 0 < s.sign * z := hm.trans_lt hz
    have h1 : 0 < e + κ * z := (h.sgn ha).1.2 (by rw [hzY]; exact hY)
    exact ⟨mr e κ z, h.al_mr ha h1.ne', (mr_ord he hκ hR h1 s).2 hz, (mr_sign he hκ h1 s).2 hz0, by rw [(h.img_mr ha h1.ne').2, hzY]⟩
  have hl : loc s (dr a) T (mr e κ m) < e' := by
    cases s
    · have h1 := loc_side hd .left (mr e κ m)
      simp only [Side.sign, neg_mul, one_mul] at h1
      linarith
    · simp only [Side.sign, one_mul] at hA
      exact hA.trans_lt (mr_lt he' hR')
  have hm1 : 0 ≤ s.sign * mr e κ m := by
    by_contra hn
    rcases hm.eq_or_lt with h1 | h1
    · have h2 : m = 0 := (mul_eq_zero.1 h1.symm).resolve_left (sign_ne s)
      rw [h2] at hn; simp [mr] at hn
    · exact hn ((mr_sign he hκ hR s).2 h1).le
  have hB : s.sign * L ≤ s.sign * mi e' κ' (loc s (dr a) T (mr e κ m)) := by
    refine loc_le hd' hd hm1 (cont_mi hκ' hl.ne) ?_
    filter_upwards [gt_mem_nhds hl] with Y hY y hy ha hyY
    have h1 : y < e := h.img_lt ha (by rw [hyY]; exact hY)
    obtain ⟨h2, h3⟩ := mi_pos he hκ h1
    have h4 := h.al_mi ha h1.ne
    have h5 : s.sign * m < s.sign * mi e κ y := by
      rw [← mr_ord he hκ hR h3 s, h2]; exact hy
    refine ⟨mi e κ y, h4, h5, hm.trans_lt h5, ?_⟩
    have h6 := (h.img_mr h4 h3.ne').2
    rw [h2, hyY] at h6
    rw [h6, mi_mr he' hκ' ((h.sgn h4).1.1 h3)]
  refine ⟨hR', ?_⟩
  obtain ⟨h1, h2⟩ := mi_pos he' hκ' hl
  have h3 : s.sign * mr e' κ' L ≤ s.sign * loc s (dr a) T (mr e κ m) := by
    rcases hB.eq_or_lt with h4 | h4
    · rw [mul_left_cancel₀ (sign_ne s) h4, h1]
    · have h5 := (mr_ord he' hκ' hR' h2 s).2 h4
      rw [h1] at h5; exact h5.le
  exact mul_left_cancel₀ (sign_ne s) (le_antisymm hA h3)

variable (hv : v.ordered) (hv' : v'.ordered) (hs : ∀ (s : Side) (x : ℝ), 0 ≤ s.sign * x → 0 < e + κ * x → (x ∈ v'.sites s ↔ mr e κ x ∈ v.sites s))
  (hn : ∀ y ∈ v.sites .right, y < e) (hn' : ∀ x ∈ v'.sites .left, 0 ≤ e + κ * x)
include hv hv' hs hn hn'

omit hv hs hn in
theorem reg' {s : Side} {m : ℝ} (hm : m ∈ v'.sites s) : 0 ≤ e + κ * m := by
  cases s
  · exact hn' m hm
  · have h1 := site_side hv' hm
    simp only [Side.sign, one_mul] at h1
    have := mul_nonneg h.hκ.le h1
    linarith [h.he]

omit hv' hs hn' in
theorem reg {s : Side} {m : ℝ} (hm : m ∈ v.sites s) : m < e := by
  cases s
  · have h1 := site_side hv hm
    simp only [Side.sign, neg_mul, one_mul] at h1
    linarith [h.he]
  · exact hn m hm

/-- **The sites of the two transported words.** -/
theorem sites (s : Side) {x : ℝ} (hx : 0 < e' + κ' * x) : x ∈ (pushed v' (dr a') T').sites s ↔ mr e' κ' x ∈ (pushed v (dr a) T).sites s := by
  have he := h.he
  have hκ := h.hκ
  rw [mem_pushed, mem_pushed]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have h0 := site_side hv' hm
    have hR : 0 < e + κ * m := by
      refine lt_of_le_of_ne (h.reg' hv' hn' hm) fun h1 => ?_
      have h2 := h.img_bad h1.symm
      have h3 : 0 < s.sign * m := lt_of_le_of_ne h0 fun h3 => by
        have h4 : m = 0 := (mul_eq_zero.1 h3.symm).resolve_left (sign_ne s)
        rw [h4, mul_zero, add_zero] at h1; exact he.ne h1
      rw [← h.o'.drv.loc_self h3 (h.al' h1.symm.le)] at h2
      exact hx.ne' h2
    exact ⟨_, (hs s m h0 hR).1 hm, (h.loc_mr h0 hR).2⟩
  · rintro ⟨m, hm, h1⟩
    have h0 := site_side hv hm
    obtain ⟨h2, h3⟩ := mi_pos he hκ (h.reg hv hn hm)
    have h4 : 0 ≤ s.sign * mi e κ m := by
      rcases h0.eq_or_lt with h4 | h4
      · have h5 : m = 0 := (mul_eq_zero.1 h4.symm).resolve_left (sign_ne s)
        rw [h5]; simp [mi]
      · refine ((mr_sign he hκ h3 s).1 ?_).le
        rwa [h2]
    refine ⟨mi e κ m, (hs s _ h4 h3).2 (by rwa [h2]), ?_⟩
    obtain ⟨h5, h6⟩ := h.loc_mr h4 h3
    rw [h2, h1] at h6
    exact (mr_inj h.pe' h.pk' hx.ne' h5.ne' h6).symm

omit hv hv' hs hn' in
theorem none {y : ℝ} (hy : y ∈ (pushed v (dr a) T).sites .right) : y < e' := by
  obtain ⟨m, hm, rfl⟩ := mem_pushed.1 hy
  have h1 := hn m hm
  have h2 : 0 < Side.right.sign * e := by simpa [Side.sign] using h.he
  have h3 := (h.o.drv.order (s := .right) h2 (h.al le_rfl) h1.ne).2 (by simpa [Side.sign] using h1)
  simp only [Side.sign, one_mul, h.ee] at h3
  refine lt_of_le_of_ne h3 fun h4 => h1.ne (eq_of_loc h.o.drv (s := .right) h2 (h.al le_rfl) ?_)
  rw [h4, h.ee]

omit hv hs hn in
theorem none' {x : ℝ} (hx : x ∈ (pushed v' (dr a') T').sites .left) : 0 ≤ e' + κ' * x := by
  obtain ⟨m, hm, rfl⟩ := mem_pushed.1 hx
  have h0 := site_side hv' hm
  rcases (h.reg' hv' hn' hm).eq_or_lt with h1 | h1
  · have h2 := h.img_bad h1.symm
    have h3 : 0 < Side.left.sign * m := lt_of_le_of_ne h0 fun h3 => by
      have h4 : m = 0 := (mul_eq_zero.1 h3.symm).resolve_left (sign_ne _)
      rw [h4, mul_zero, add_zero] at h1; exact h.he.ne h1
    rw [h.o'.drv.loc_self h3 (h.al' h1.symm.le), h2]
  · exact (h.loc_mr h0 h1).1.le

end Tre

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl
