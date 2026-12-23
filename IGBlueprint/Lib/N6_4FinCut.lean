import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N4_6ForwardValue
import IGBlueprint.Lib.N4_6ForwardBank
import IGBlueprint.Lib.N5_4FinPt
import IGBlueprint.Lib.StrongMarkovWord
import InteractingSLE.Spec.Supplement.SB2VrVis
import InteractingSLE.Spec.Supplement.Aux10FullTD

/-!
# Node 6.4: a stopped Loewner chain and its chart

`Cut W t A Z`: a continuous driver from zero, a compact set `A` whose filling is the hull at `t`, and the
continuous boundary extension `Z` of the inverse map. Real points of the closure of the remaining
domain off `A` are alive (`Cut.live`), the chart returns alive points (`Cut.zip`), and the image of a
force point on the left is the supremum of the images of the alive points beyond it (`Cut.posL_lub`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol)

/-- A stopped Loewner chain with its hull, its visited set and its chart. -/
structure Cut (W : ℝ → ℝ) (t : ℝ) (A : Set ℂ) (Z : SphereMap) : Prop where
  cont : Continuous W
  zero : W 0 = 0
  pos : 0 < t
  cpt : IsCompact A
  up : ∀ z ∈ A, 0 ≤ z.im
  fill : IsFilling (fwdHull W t) A
  chart : ContinuousOn Z (closure half)
  inv : ∀ z ∈ H, Z (pt z) = pt (fwdMapInv W t z)
  hit : ∀ x : ℝ, (x : ℂ) ∈ A → ¬ ∃ v, IsForwardSol W (x : ℂ) t v

/-- The real point `x` is alive at `t`. -/
def Al (W : ℝ → ℝ) (t x : ℝ) : Prop := ∃ v, IsForwardSol W (x : ℂ) t v

/-- The centered image of a real point. -/
def img (W : ℝ → ℝ) (t x : ℝ) : ℝ := (fwdMap W t (x : ℂ)).re

/-- The centered image of a force point on the left. -/
def posL (W : ℝ → ℝ) (t x : ℝ) : ℝ := -rightImg (fun s => -W s) (-x) t - W t

/-- The remaining domain. -/
def dom (W : ℝ → ℝ) (t : ℝ) : Set ℂ := H \ fwdHull W t

variable {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap}

namespace Cut

theorem comp (h : Cut W t A Z) : ∃ z ∈ dom W t, connectedComponentIn (H \ A) z = dom W t := h.fill.1

theorem dom_sub (h : Cut W t A Z) : dom W t ⊆ H \ A := by
  obtain ⟨z, -, e⟩ := h.comp
  rw [← e]
  exact connectedComponentIn_subset _ _

theorem conn (h : Cut W t A Z) : IsPreconnected (dom W t) := by
  obtain ⟨z, -, e⟩ := h.comp
  rw [← e]
  exact isPreconnected_connectedComponentIn

theorem open_dom (h : Cut W t A Z) : IsOpen (dom W t) := by
  obtain ⟨z, -, e⟩ := h.comp
  rw [← e]
  exact (QuantumZipper.isOpen_H.sdiff h.cpt.isClosed).connectedComponentIn

/-- A connected set off the visited set that meets the remaining domain lies in it. -/
theorem absorb (h : Cut W t A Z) {S : Set ℂ} (hS : IsPreconnected S) (hSA : S ⊆ H \ A)
    (hne : (S ∩ dom W t).Nonempty) : S ⊆ dom W t := by
  obtain ⟨z, hz, e⟩ := h.comp
  obtain ⟨y, hyS, hyD⟩ := hne
  have h1 := hS.subset_connectedComponentIn hyS hSA
  rw [← e] at hyD ⊢
  rwa [← connectedComponentIn_eq hyD] at h1

theorem mem_dom_of_closure (h : Cut W t A Z) {z : ℂ} (hz : z ∈ H) (hzA : z ∉ A)
    (hc : z ∈ closure (dom W t)) : z ∈ dom W t := by
  have hO : IsOpen (H \ A) := QuantumZipper.isOpen_H.sdiff h.cpt.isClosed
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO z ⟨hz, hzA⟩
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 hc r hr
  exact h.absorb (convex_ball z r).isPreconnected hb
    ⟨y, by rw [mem_ball, dist_comm]; exact hyd, hy⟩ (mem_ball_self hr)

theorem live (h : Cut W t A Z) {x : ℝ} (hx : x ≠ 0) (hxA : (x : ℂ) ∉ A)
    (hc : (x : ℂ) ∈ closure (dom W t)) : Al W t x := by
  refine N5_4Fin.Alive.of_real h.cont (by rwa [h.zero]) h.pos.le fun hK => ?_
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 h.cpt.isClosed.isOpen_compl _ hxA
  have hSc : Convex ℝ (ball (x : ℂ) r ∩ H) := (convex_ball _ _).inter
    (convex_halfSpace_im_gt 0)
  have hS : ball (x : ℂ) r ∩ H ⊆ H \ A := fun z hz => ⟨hz.2, hb hz.1⟩
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 hc r hr
  have h1 := h.absorb hSc.isPreconnected hS
    ⟨y, ⟨by rw [mem_ball, dist_comm]; exact hyd, hy.1⟩, hy⟩
  obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1 hK r hr
  exact (h1 ⟨by rw [mem_ball, dist_comm]; exact hzd, hz.1⟩).2 hz

theorem img_real (h : Cut W t A Z) {x : ℝ} (hx : Al W t x) :
    fwdMap W t (x : ℂ) = (img W t x : ℂ) :=
  RealContact.Term.fwdMap_ofReal_real h.cont h.pos.le hx

theorem ev_dom (h : Cut W t A Z) {x : ℝ} (hx : Al W t x) : ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ dom W t := by
  obtain ⟨v, hv⟩ := hx
  exact ZhanGT4.eventually_not_mem_fwdHull h.cont h.pos.le hv

theorem neBot_H (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by
    show (x : ℂ) ∈ closure QuantumZipper.H
    rw [InteractingSLE.closure_H]
    show (0 : ℝ) ≤ (x : ℂ).im
    simp)

theorem live_closure (h : Cut W t A Z) {x : ℝ} (hx : Al W t x) :
    (x : ℂ) ∈ closure (dom W t) := by
  have := neBot_H x
  exact mem_closure_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) (h.ev_dom hx)

/-- **The chart returns the alive points.** -/
theorem zip (h : Cut W t A Z) {x : ℝ} (hx : Al W t x) :
    Z (realPt (img W t x)) = realPt x := by
  have := neBot_H x
  obtain ⟨v, hv⟩ := id hx
  have hc := RealContact.Term.continuousAt_fwdMap_of_alive h.cont h.pos.le hv
  have hev := h.ev_dom hx
  have hm : ∀ᶠ z in 𝓝[H] (x : ℂ), pt (fwdMap W t z) ∈ closure half := by
    filter_upwards [hev] with z hz
    exact subset_closure ⟨_, QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont h.pos.le hz, rfl⟩
  have h1 : Tendsto (fun z => pt (fwdMap W t z)) (𝓝[H] (x : ℂ))
      (𝓝[closure half] (realPt (img W t x))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hm⟩
    have h2 := (OnePoint.continuous_coe.tendsto (fwdMap W t (x : ℂ))).comp
      (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := H)))
    rw [h.img_real hx] at h2
    exact h2
  have h3 := ((h.chart _ (realPt_mem _)).tendsto.comp h1)
  have h4 : Tendsto (fun z : ℂ => pt z) (𝓝[H] (x : ℂ)) (𝓝 (realPt x)) :=
    (OnePoint.continuous_coe.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h3 (h4.congr' ?_)
  filter_upwards [hev] with z hz
  show pt z = Z (pt (fwdMap W t z))
  rw [h.inv _ (QuantumZipper.FwdHolo.mapsTo_fwdMap h.cont h.pos.le hz),
    QuantumZipper.RS.fwdMapInv_fwdMap h.cont h.zero h.pos.le hz]

/-- **A real chart value over an alive point is its image.** -/
theorem img_of_zip (h : Cut W t A Z) {p y : ℝ} (hy : Al W t y) (he : Z (realPt p) = realPt y) :
    img W t y = p := by
  have := neBot_H p
  obtain ⟨v, hv⟩ := id hy
  have hc := RealContact.Term.continuousAt_fwdMap_of_alive h.cont h.pos.le hv
  have h1 : Tendsto pt (𝓝[H] (p : ℂ)) (𝓝[closure half] (realPt p)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (p : ℂ)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
  have h2 := (h.chart _ (realPt_mem p)).tendsto.comp h1
  rw [he] at h2
  have h3 := (N4_5.continuousAt_value (OnePoint.coe_ne_infty (y : ℂ))).tendsto.comp h2
  have h4 : Tendsto (fwdMapInv W t) (𝓝[H] (p : ℂ)) (𝓝 (y : ℂ)) := by
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    show value (Z (pt z)) = _
    rw [h.inv z hz]
    rfl
  have h5 : Tendsto id (𝓝[H] (p : ℂ)) (𝓝 (fwdMap W t (y : ℂ))) := by
    refine (hc.tendsto.comp h4).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact QuantumZipper.RS.fwdMap_fwdMapInv h.cont h.zero h.pos.le hz
  have h6 := tendsto_nhds_unique h5 (tendsto_id.mono_left nhdsWithin_le_nhds)
  unfold img
  rw [h6]
  exact Complex.ofReal_re p

theorem img_pos (h : Cut W t A Z) {x : ℝ} (hx : 0 < x) (ha : Al W t x) : 0 < img W t x := by
  obtain ⟨v, hv⟩ := ha
  exact re_fwdMap_pos h.cont h.zero hx hv ⟨h.pos.le, le_rfl⟩

theorem al_iff (h : Cut W t A Z) {x : ℝ} (hx : 0 < x) : Al W t x ↔ Alive W x t := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨_, WangWu.isPosSol_of_isForwardSol h.cont h.zero hx hv⟩
  · intro ha
    exact ⟨_, WangWu.isForwardSol_of_alive h.cont ha⟩

theorem al_neg_iff (h : Cut W t A Z) {x : ℝ} (hx : x < 0) :
    Al W t x ↔ Alive (fun s => -W s) (-x) t := by
  refine exists_isForwardSol_neg_iff.symm.trans ?_
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨_, WangWu.isPosSol_of_isForwardSol h.cont.neg (by simp [h.zero]) (neg_pos.2 hx) hv⟩
  · intro ha
    exact ⟨_, WangWu.isForwardSol_of_alive h.cont.neg ha⟩

/-- **The image of a left force point** is the supremum of the images beyond it. -/
theorem posL_lub (h : Cut W t A Z) {x : ℝ} (hx : x ≤ 0) :
    IsLUB (img W t '' {y | y < x ∧ Al W t y}) (posL W t x) := by
  have hc : Continuous fun s => -W s := h.cont.neg
  have hval : ∀ y < x, Al W t y → gImg (fun s => -W s) (-y) t = -img W t y - W t := by
    intro y hy ha
    have hy0 := hy.trans_le hx
    obtain ⟨v, hv⟩ := id ha
    have h1 := WangWu.neg_rightImg_neg_sub_eq_re_fwdMap h.cont h.zero h.pos.le hy0 hv
    rw [rightImg_eq_gImg hc h.pos.le ((h.al_neg_iff hy0).1 ha)] at h1
    have h2 : img W t y = (fwdMap W t (y : ℂ)).re := rfl
    rw [h2, ← h1]
    ring
  constructor
  · rintro _ ⟨y, ⟨hy, ha⟩, rfl⟩
    have h1 := rightImg_le_gImg hc h.pos.le (neg_lt_neg hy) ((h.al_neg_iff (hy.trans_le hx)).1 ha)
    rw [hval y hy ha] at h1
    unfold posL
    linarith
  · intro u hu
    unfold posL
    have h1 : -u - W t ≤ rightImg (fun s => -W s) (-x) t := by
      refine le_csInf (imgSet_nonempty hc _ h.pos.le) ?_
      rintro _ ⟨y, hy, ha, rfl⟩
      have hy' : -y < x := by linarith
      have ha' : Al W t (-y) := (h.al_neg_iff (hy'.trans_le hx)).2 (by rwa [neg_neg])
      have h2 := hu ⟨-y, ⟨hy', ha'⟩, rfl⟩
      have h3 := hval (-y) hy' ha'
      rw [neg_neg] at h3
      rw [h3]
      linarith
    linarith

end Cut

/-- The chain closes the interval from the start to the real point `x` at the time `t`. -/
def Lands (W : ℝ → ℝ) (t x : ℝ) : Prop := 0 < x ∧ ∀ z, rightImg W z t = W t ↔ z ≤ x

theorem Lands.dead (h : Cut W t A Z) {x z : ℝ} (hl : Lands W t x) (hz : 0 < z) (hzx : z ≤ x) :
    ¬ Al W t z := fun ha => by
  have ha' := (h.al_iff hz).1 ha
  have h1 := (hl.2 z).2 hzx
  rw [rightImg_eq_gImg h.cont h.pos.le ha'] at h1
  exact (ha'.lt_gImg h.cont ⟨h.pos.le, le_rfl⟩).ne' h1

theorem Lands.alive (h : Cut W t A Z) {x z : ℝ} (hl : Lands W t x) (hzx : x < z) : Al W t z :=
  (h.al_iff (hl.1.trans hzx)).2 (N4_6ForwardBank.alive_ahead h.cont h.pos.le hl.2 hzx)

theorem Lands.lim (h : Cut W t A Z) {x : ℝ} (hl : Lands W t x) :
    Tendsto (img W t) (𝓝[>] x) (𝓝 0) := by
  refine (N4_6ForwardBank.forward_right_limit h.cont h.pos.le hl.2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨v, hv⟩ := hl.alive h hz
  exact WangWu.rightImg_sub_eq_re_fwdMap h.cont h.zero h.pos.le (hl.1.trans hz) hv

end IGBlueprint.Lib.N6_4Fin
