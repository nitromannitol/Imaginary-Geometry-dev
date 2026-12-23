import IGBlueprint.Lib.N72_7FinFflCht

/-!
# Node 72.7, `FlowStep`: the real points at the matched times

`Tre`: the two stages with the chart identity `mv e κ ∘ zip' = zip ∘ mv e' κ'`. Alive points go to alive points under `mr e κ`, and their images
correspond under `mr e' κ'` (`Tre.img_mr`); the point `-e/κ`, which goes to infinity, has the image `-e'/κ'` (`Tre.img_bad`), and sides are kept (`Tre.sgn`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.N17_2Chart (mem_half)
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)

variable {v v' : Word} {a a' : Stage} {e κ e' κ' : ℝ} {T T' : ℝ≥0}

structure Tre (v v' : Word) (a a' : Stage) (e κ : ℝ) (T T' : ℝ≥0) (e' κ' : ℝ) : Prop extends Two v v' a a' e κ T T' where
  pe' : 0 < e'
  pk' : 0 < κ'
  ee : img (dr a) T e = e'
  ch : ∀ z ∈ closure half, mv e κ (a'.zipChart T' z) = a.zipChart T (mv e' κ' z)

theorem Two.tre (h : Two v v' a a' e κ T T') : ∃ κ' : ℝ, Tre v v' a a' e κ T T' (img (dr a) T e) κ' := by
  obtain ⟨κ', h1, h2⟩ := h.chart
  exact ⟨κ', h, h.ep_pos, h1, rfl, h2⟩

theorem al_im {W W' : ℝ → ℝ} {t t' : ℝ} {A A' : Set ℂ} {Z Z' : SphereMap} (C : Cut W t A Z) (C' : Cut W' t' A' Z') {G : ℂ → ℂ}
    (hm : MapsTo G (dom W' t') (dom W t)) {x' x : ℝ} (ha' : Al W' t' x') (hG : ContinuousAt G x') (hx : G x' = x) (h0 : x ≠ 0) (hA : (x : ℂ) ∉ A) :
    Al W t x := by
  have := Cut.neBot_H x'
  refine C.live h0 hA (mem_closure_of_tendsto (f := G) (b := 𝓝[H] (x' : ℂ)) ?_ ((C'.ev_dom ha').mono fun z hz => hm hz))
  rw [← hx]; exact hG.tendsto.mono_left nhdsWithin_le_nhds

theorem One.ne0 (h : One v a T) {x : ℝ} (ha : Al (dr a) T x) : x ≠ 0 := by
  rintro rfl
  exact h.cut.hit 0 ⟨0, ⟨le_rfl, bot_le⟩, by rw [h.st, Complex.ofReal_zero]⟩ ha

theorem One.nvis (h : One v a T) {x : ℝ} (ha : Al (dr a) T x) : (x : ℂ) ∉ a.η '' Icc 0 T := fun h1 => h.cut.hit x h1 ha

theorem One.pole_of (h : One v a T) {p : Sph} (hp : p ∈ closure half) (he : a.zipChart T p = pole) : p = pole := by
  rcases closed_cases hp with h1 | h1 | ⟨x, h1⟩
  · exact absurd (he ▸ h.sem.up h1) pole_not_half
  · exact h1
  · rw [h1] at he; exact absurd he (h.np x)

theorem ne_ofReal {x : ℝ} (hx : e + κ * x ≠ 0) : (e : ℂ) + κ * (x : ℂ) ≠ 0 := by exact_mod_cast hx

theorem neg1 {c x : ℝ} (hc : 0 < c) : c * x < 0 ↔ x < 0 :=
  ⟨fun h => by by_contra hn; exact absurd h (not_lt.2 (mul_nonneg hc.le (not_lt.1 hn))), fun h => mul_neg_of_pos_of_neg hc h⟩

/-- The inverse of `mr`. -/
def mi (e κ y : ℝ) : ℝ := e * y / (κ * (e - y))

theorem mr_ne (he : 0 < e) (hκ : 0 < κ) {x : ℝ} (hx : e + κ * x ≠ 0) (h0 : x ≠ 0) : mr e κ x ≠ 0 := by
  unfold mr; exact div_ne_zero (mul_ne_zero he.ne' (mul_ne_zero hκ.ne' h0)) hx

namespace Tre

variable (h : Tre v v' a a' e κ T T' e' κ')
include h

theorem al_mr {x : ℝ} (ha : Al (dr a') T' x) (hx : e + κ * x ≠ 0) : Al (dr a) T (mr e κ x) := by
  refine al_im (G := Mc e κ) h.o.cut h.o'.cut (fun z hz => (h.dom_iff hz.1).2 hz) ha (Mc_deriv (ne_ofReal hx)).continuousAt (mr_coe x).symm
    (mr_ne h.he h.hκ hx (h.o'.ne0 ha)) fun h1 => h.o'.nvis ha ?_
  rw [mr_coe] at h1
  exact (h.vis (ne_ofReal hx)).1 h1

theorem al_mi {y : ℝ} (ha : Al (dr a) T y) (hy : y ≠ e) : Al (dr a') T' (mi e κ y) := by
  have hc : (e : ℂ) - y ≠ 0 := by exact_mod_cast sub_ne_zero.2 hy.symm
  obtain ⟨h1, h2⟩ := mr_inv h.he h.hκ hy
  have h3 : e + κ * mi e κ y ≠ 0 := by
    unfold mi; rw [h2]
    exact div_ne_zero (by have := h.he; positivity) (sub_ne_zero.2 hy.symm)
  refine al_im (G := Mi e κ) h.o'.cut h.o.cut (fun z hz => ?_) ha (cont_Mi h.hκ hc) (by unfold Mi mi; push_cast; rfl) ?_ fun h4 => h.o.nvis ha ?_
  · obtain ⟨h4, h5⟩ := Mc_inv h.he.ne' h.hκ hz.1
    exact (h.dom_iff h5).1 (by rw [h4]; exact hz)
  · unfold mi
    exact div_ne_zero (mul_ne_zero h.he.ne' (h.o.ne0 ha)) (mul_ne_zero h.hκ.ne' (sub_ne_zero.2 hy.symm))
  · have h5 := (h.vis (ne_ofReal h3)).2 h4
    rw [← mr_coe] at h5
    unfold mi at h5
    rwa [h1] at h5

theorem ch_al {x : ℝ} (ha : Al (dr a') T' x) : a.zipChart T (mv e' κ' (realPt (img (dr a') T' x))) = mv e κ (realPt x) := by
  rw [← h.ch _ (N7_3Fin.realPt_mem _), h.o'.cut.zip ha]

theorem img_bad {x : ℝ} (hx : e + κ * x = 0) : e' + κ' * img (dr a') T' x = 0 := by
  have h1 := h.ch_al (h.al' hx.le)
  rw [mv_real_bad hx] at h1
  have h2 := h.o.pole_of ((mv_sem h.pe'.ne' h.pk').maps (N7_3Fin.realPt_mem _)) h1
  by_contra hn
  rw [mv_real hn] at h2
  exact realPt_ne_pole _ h2

theorem img_mr {x : ℝ} (ha : Al (dr a') T' x) (hx : e + κ * x ≠ 0) :
    e' + κ' * img (dr a') T' x ≠ 0 ∧ img (dr a) T (mr e κ x) = mr e' κ' (img (dr a') T' x) := by
  have h1 := h.ch_al ha
  rw [mv_real hx] at h1
  have h2 : e' + κ' * img (dr a') T' x ≠ 0 := fun h2 => by
    rw [mv_real_bad h2, h.o.inf] at h1
    exact realPt_ne_pole _ h1.symm
  rw [mv_real h2] at h1
  exact ⟨h2, h.o.cut.img_of_zip (h.al_mr ha hx) h1⟩

theorem bad : e + κ * -(e / κ) = 0 := by have := h.hκ; field_simp; ring

theorem sgn {x : ℝ} (ha : Al (dr a') T' x) : (0 < e + κ * x ↔ 0 < e' + κ' * img (dr a') T' x) ∧ (e + κ * x < 0 ↔ e' + κ' * img (dr a') T' x < 0) := by
  have hκ := h.hκ
  have hκ' := h.pk'
  have he := h.he
  have he' := h.pe'
  have hb := h.bad
  have hb' := h.img_bad hb
  set p := -(e / κ) with hp
  have hap := h.al' hb.le
  have hp0 : p < 0 := by rw [hp]; exact neg_neg_of_pos (by positivity)
  have key : (p < x → img (dr a') T' p < img (dr a') T' x) ∧ (x < p → img (dr a') T' x < img (dr a') T' p) := by
    have hpi : img (dr a') T' p < 0 := by
      by_contra hn
      have := mul_nonneg hκ'.le (not_lt.1 hn)
      linarith
    constructor
    · intro h1
      rcases (h.o'.ne0 ha).lt_or_gt with h2 | h2
      · have h3 := h.o'.drv.mono (s := .left) (z := x) (z' := p) (by simpa [Side.sign] using h2) (by simpa [Side.sign] using h1) ha hap
        simpa [Side.sign] using h3
      · exact hpi.trans (h.o'.cut.img_pos h2 ha)
    · intro h1
      have h3 := h.o'.drv.mono (s := .left) (z := p) (z' := x) (by simpa [Side.sign] using hp0) (by simpa [Side.sign] using h1) hap ha
      simpa [Side.sign] using h3
  have e1 : e + κ * x = κ * (x - p) := by linear_combination hb
  have e2 : e' + κ' * img (dr a') T' x = κ' * (img (dr a') T' x - img (dr a') T' p) := by linear_combination hb'
  rw [e1, e2, mul_pos_iff_of_pos_left hκ, mul_pos_iff_of_pos_left hκ', neg1 hκ, neg1 hκ', sub_pos, sub_pos, sub_neg, sub_neg]
  refine ⟨⟨key.1, fun h1 => ?_⟩, ⟨key.2, fun h1 => ?_⟩⟩
  · rcases lt_trichotomy p x with h2 | h2 | h2
    · exact h2
    · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
    · exact absurd (key.2 h2) (not_lt.2 h1.le)
  · rcases lt_trichotomy p x with h2 | h2 | h2
    · exact absurd (key.1 h2) (not_lt.2 h1.le)
    · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
    · exact h2

end Tre

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl
