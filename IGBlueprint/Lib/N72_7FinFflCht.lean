import IGBlueprint.Lib.N72_7FinFflOne
import IGBlueprint.Lib.N77_3FinInner

/-!
# Node 72.7, `FlowStep`: the two charts at the matched times

`Two v v' a a' e κ T T'`: two regular stages, matched up to the times `T`, `T'`, the first without a visit to `[e, ∞)`.
`Two.chart`: `mv e κ ∘ zip' = zip ∘ mv e⁺ κ⁺` on the closed half-plane, with `e⁺` the image of `e` and some `κ⁺ > 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.N17_2Chart (mem_half)
open IGBlueprint.Lib.N13_1Fin (Sem)
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)

structure Two (v v' : Word) (a a' : Stage) (e κ : ℝ) (T T' : ℝ≥0) : Prop where
  o : One v a T
  o' : One v' a' T'
  he : 0 < e
  hκ : 0 < κ
  mat : Mat e κ a a' T T'
  off : ∀ t ≤ T, ∀ y : ℝ, e ≤ y → a.η t ≠ (y : ℂ)

theorem dom_im {W W' : ℝ → ℝ} {t t' : ℝ} {A A' : Set ℂ} {Z Z' : SphereMap} (C : Cut W t A Z) (C' : Cut W' t' A' Z') {G : ℂ → ℂ}
    (hc : ContinuousOn G H) (hm : MapsTo G H H) (hA : ∀ z ∈ H, z ∉ A' → G z ∉ A) {x' x : ℝ} (ha' : Al W' t' x') (ha : Al W t x)
    (hG : ContinuousAt G x') (hx : G x' = x) : MapsTo G (dom W' t') (dom W t) := by
  have hS : IsPreconnected (G '' dom W' t') := C'.conn.image G (hc.mono sdiff_subset)
  have hT : Tendsto G (𝓝[H] (x' : ℂ)) (𝓝[H] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hm hz⟩
    rw [← hx]; exact hG.tendsto.mono_left nhdsWithin_le_nhds
  have := Cut.neBot_H x'
  obtain ⟨z, h1, h2⟩ := ((C'.ev_dom ha').and (hT.eventually (C.ev_dom ha))).exists
  exact mapsTo_iff_image_subset.2 (C.absorb hS (by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hm hw.1, hA w hw.1 (C'.dom_sub hw).2⟩) ⟨G z, ⟨z, h1, rfl⟩, h2⟩)

/-- The inverse of `Mc`. -/
def Mi (e κ : ℝ) (z : ℂ) : ℂ := e * z / (κ * (e - z))

variable {v v' : Word} {a a' : Stage} {e κ : ℝ} {T T' : ℝ≥0}

theorem cont_Mi (hκ : 0 < κ) {z : ℂ} (hz : (e : ℂ) - z ≠ 0) : ContinuousAt (Mi e κ) z :=
  (continuousAt_const.mul continuousAt_id).div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
    (mul_ne_zero (by exact_mod_cast hκ.ne') hz)

/-- The remaining domain is the image of the half-plane. -/
theorem zip_half {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} (C : Cut W t A Z) : Z '' half = pt '' dom W t := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull C.cont C.zero C.pos.le hz, (C.inv z hz).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 := QuantumZipper.FwdHolo.mapsTo_fwdMap C.cont C.pos.le hz
    exact ⟨_, ⟨_, h1, rfl⟩, by rw [C.inv _ h1, QuantumZipper.RS.fwdMapInv_fwdMap C.cont C.zero C.pos.le hz]⟩

namespace Two

variable (h : Two v v' a a' e κ T T')
include h

theorem al {y : ℝ} (hy : e ≤ y) : Al (dr a) T y := by
  by_contra hn
  have h0 : y ∈ Side.right.ray := show 0 < Side.right.sign * y by simp only [Side.sign, one_mul]; exact h.he.trans_le hy
  obtain ⟨t, ht, y', h1, h2⟩ := h.o.hit .right y h0 hn
  simp only [Side.sign, one_mul] at h2
  exact h.off t ht y' (hy.trans h2) h1

theorem ne_bad {t : ℝ≥0} (ht : t ≤ T') {x : ℝ} (hx : a'.η t = x) : 0 < e + κ * x := by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := h.mat
  have h6 := h5 t ⟨bot_le, ht⟩
  have h7 : σ t ≤ T := h4 ▸ h2.monotoneOn ⟨bot_le, ht⟩ ⟨bot_le, le_rfl⟩ ht
  rw [hx] at h6
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h8 | h8
  · have h9 : mv e κ (pt (x : ℂ)) = pole := mv_real_bad h8
    rw [h9] at h6
    exact OnePoint.coe_ne_infty _ h6
  · have h9 : mv e κ (pt (x : ℂ)) = realPt (mr e κ x) := mv_real h8.ne
    rw [h9] at h6
    exact h.off _ h7 _ (mr_gt h.he h8).le (OnePoint.coe_injective h6)

theorem al' {x : ℝ} (hx : e + κ * x ≤ 0) : Al (dr a') T' x := by
  have hx0 : x < 0 := by have := h.he; have := h.hκ; by_contra hn; nlinarith [mul_nonneg h.hκ.le (not_lt.1 hn)]
  by_contra hn
  obtain ⟨t, ht, y, h1, h2⟩ := h.o'.hit .left x (show 0 < Side.left.sign * x by simpa [Side.sign] using hx0) hn
  have h3 := h.ne_bad ht h1
  have h4 : y ≤ x := by simpa [Side.sign] using h2
  have := mul_le_mul_of_nonneg_left h4 h.hκ.le
  linarith

/-- The visited sets correspond. -/
theorem vis {z : ℂ} (hz : (e : ℂ) + κ * z ≠ 0) : Mc e κ z ∈ a.η '' Icc 0 T ↔ z ∈ a'.η '' Icc 0 T' := by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := h.mat
  constructor
  · rintro ⟨s, hs, he⟩
    have h6 := intermediate_value_Icc (a := (0 : ℝ≥0)) (b := T') bot_le h1
    rw [h3, h4] at h6
    obtain ⟨t, ht, rfl⟩ := h6 hs
    have h7 := h5 t ht
    rw [he, ← mv_pt hz] at h7
    exact ⟨t, ht, (OnePoint.coe_injective (mv_inj h.he.ne' h.hκ h7)).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨σ t, ⟨bot_le, h4 ▸ h2.monotoneOn ht ⟨bot_le, le_rfl⟩ ht.2⟩, ?_⟩
    have h7 := h5 t ht
    rw [mv_pt hz] at h7
    exact OnePoint.coe_injective h7

theorem dom_iff {z : ℂ} (hz : z ∈ H) : Mc e κ z ∈ dom (dr a) T ↔ z ∈ dom (dr a') T' := by
  have he := h.he
  have hκ := h.hκ
  have hc : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have a1 : Al (dr a) T (2 * e) := h.al (by linarith)
  have a2 : Al (dr a') T' (-(2 * e / κ)) := h.al' (by
    have : κ * -(2 * e / κ) = -(2 * e) := by field_simp
    rw [this]; linarith)
  constructor
  · intro hd
    have h1 : MapsTo (Mi e κ) (dom (dr a) T) (dom (dr a') T') := by
      refine dom_im h.o'.cut h.o.cut (fun w hw => (cont_Mi hκ fun h0 => ?_).continuousWithinAt) (fun w hw => (Mc_inv he.ne' hκ hw).2) (fun w hw hn hw' => hn ?_) a1 a2 (cont_Mi hκ ?_) ?_
      · have h2 := congrArg Complex.im h0
        have h3 : 0 < w.im := hw
        simp at h2; linarith
      · have h2 := (h.vis (ne_H hκ (Mc_inv he.ne' hκ hw).2)).2 hw'
        rwa [(Mc_inv he.ne' hκ hw).1] at h2
      · push_cast; intro h0; apply hc; linear_combination -h0
      · unfold Mi; push_cast
        have : (e : ℂ) - 2 * e = -e := by ring
        rw [this]; field_simp
    have h2 := h1 hd
    have h3 := Mc_inv he.ne' hκ hd.1
    have h4 : Mi e κ (Mc e κ z) = z := Mc_inj he.ne' hκ (ne_H hκ h3.2) (ne_H hκ hz) h3.1
    rwa [h4] at h2
  · intro hd
    refine dom_im (G := Mc e κ) h.o.cut h.o'.cut (Mc_diff hκ).continuousOn (fun w hw => Mc_H he.ne' hκ hw) (fun w hw hn hw' => hn ((h.vis (ne_H hκ hw)).1 hw')) a2 a1
      (Mc_deriv ?_).continuousAt ?_ hd
    · push_cast
      rw [show (e : ℂ) + κ * -(2 * e / κ) = -e by field_simp; ring]
      exact neg_ne_zero.2 hc
    · unfold Mc; push_cast
      rw [show (κ : ℂ) * -(2 * e / κ) = -(2 * e) by field_simp, show (e : ℂ) + -(2 * e) = -e by ring]
      field_simp

theorem ep_pos : 0 < img (dr a) T e := h.o.cut.img_pos h.he (h.al le_rfl)

/-- **The two charts.** -/
theorem chart : ∃ κ' : ℝ, 0 < κ' ∧ ∀ z ∈ closure half, mv e κ (a'.zipChart T' z) = a.zipChart T (mv (img (dr a) T e) κ' z) := by
  set e' := img (dr a) T e with hed
  have he' : 0 < e' := h.ep_pos
  have hM := mv_sem h.he.ne' h.hκ
  have hN := mv_sem he'.ne' one_pos
  have comp : ∀ {f g : SphereMap}, Sem f → Sem g → Sem (f ∘ g) := fun {f g} hf hg =>
    ⟨hf.cont.comp hg.cont hg.maps, hf.injh.comp hg.injh hg.up, hf.up.comp hg.up, (hf.diff.comp hg.diff hg.mapsH).congr fun z hz => by
      show value (f (g (pt z))) = value (f (pt (localCoord g z)))
      rw [hg.pt_eq hz]⟩
  have hf := N77_3Fin.Sup.sem_cht (comp hM h.o'.sem)
  have hg := N77_3Fin.Sup.sem_cht (comp h.o.sem hN)
  have e1 : (mv e κ ∘ a'.zipChart T') '' half = (a.zipChart T ∘ mv e' 1) '' half := by
    rw [image_comp, image_comp, mv_half he'.ne' one_pos, zip_half h.o.cut, zip_half h.o'.cut]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, (h.dom_iff hz.1).2 hz, (mv_H h.hκ hz.1).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := Mc_inv h.he.ne' h.hκ hz.1
      exact ⟨_, ⟨_, (h.dom_iff h2).1 (by rw [h1]; exact hz), rfl⟩, by rw [mv_H h.hκ h2, h1]⟩
  have e2 : (mv e κ ∘ a'.zipChart T') (pt 0) = pt (a.η T) := by
    obtain ⟨σ, h1, h2, h3, h4, h5⟩ := h.mat
    show mv e κ (a'.zipChart T' (pt 0)) = _
    rw [h.o'.tip, ← h5 T' ⟨bot_le, le_rfl⟩, h4]
  have e3 : (a.zipChart T ∘ mv e' 1) (pt 0) = pt (a.η T) := by
    show a.zipChart T (mv e' 1 (pt 0)) = _
    rw [mv_zero he'.ne', h.o.tip]
  have e4 : (mv e κ ∘ a'.zipChart T') pole = realPt e := by
    show mv e κ (a'.zipChart T' pole) = _
    rw [h.o'.inf]; rfl
  have e5 : (a.zipChart T ∘ mv e' 1) pole = realPt e := h.o.cut.zip (h.al le_rfl)
  rw [e1, e2, e4] at hf
  rw [e3, e5] at hg
  have k1 : ∀ p ∈ closure half, (a.zipChart T ∘ mv e' 1) p = pt (a.η T) → p = pt 0 := fun p hp h1 => by
    have h2 := h.o.tipu _ (hN.maps hp) h1
    exact mv_inj he'.ne' one_pos (h2.trans (mv_zero he'.ne').symm)
  have k2 : ∀ p ∈ closure half, (a.zipChart T ∘ mv e' 1) p = realPt e → p = pole := fun p hp h1 => by
    have h2 : a.zipChart T (mv e' 1 p) = realPt e := h1
    have h3 : mv e' 1 p = realPt e' := by
      rcases closed_cases (hN.maps hp) with h4 | h4 | ⟨x, h4⟩
      · have h5 := h.o.sem.up h4
        rw [h2] at h5
        exact absurd h5 (realPt_not_half e)
      · rw [h4, h.o.inf] at h2
        exact absurd h2.symm (realPt_ne_pole e)
      · rw [h4] at h2 ⊢
        rw [hed, h.o.cut.img_of_zip (h.al le_rfl) h2]
    exact mv_inj he'.ne' one_pos (h3.trans mv_pole.symm)
  have k3 : pole ∉ (a.zipChart T ∘ mv e' 1) '' half := fun hp => by
    obtain ⟨p, hp, hp'⟩ := hp
    have := (comp h.o.sem hN).up hp
    rw [hp'] at this
    exact pole_not_half this
  obtain ⟨g, hg0, hE⟩ := N13_1Fin.chord_unique k3 hf hg k1 k2
  refine ⟨1 * g, by linarith, fun z hz => (hE hz).trans ?_⟩
  rw [← mv_mv]; rfl

end Two

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl
