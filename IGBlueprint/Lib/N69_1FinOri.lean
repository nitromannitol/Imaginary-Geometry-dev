import IGBlueprint.Lib.N48_2FinIvl
import IGBlueprint.Lib.N29_7FinWall
import IGBlueprint.Lib.N48_4FinFre
import IGBlueprint.Lib.N54_1FinMatch

/-!
# Node 69.1: orientation

`orient`: a conformal map of the half-plane into a lens cannot run along the left wall of the lens in the order of the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N43_5Fin (Bank)
open IGBlueprint.Lib.N48_2Fin (Along exists_ivl)

variable {l : Lens}

theorem ch_cpt : IsCompact (closure half) := isClosed_closure.isCompact

/-- The inverse of a lens. -/
def inl (l : Lens) (ζ : ℂ) : Sph := Function.invFunOn l.chart (closure half) (packed ζ)

theorem inl_lift (hv : l.valid) (hL : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) : inl l (l.liftMap z) = pt z := by
  have h1 : pt z ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩
  show Function.invFunOn l.chart (closure half) (pt (pk (l.liftMap z))) = _
  rw [← hL.chart z hz]
  exact hv.2.2.2.1.injOn.leftInvOn_invFunOn h1

theorem inl_tend (hv : l.valid) (hL : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) {ι : Type*} {F : Filter ι} {Φ : ι → ℂ}
    (hΦ : Tendsto Φ F (𝓝 (l.liftMap z))) (hm : ∀ᶠ i in F, Φ i ∈ points l.dom) : Tendsto (fun i => inl l (Φ i)) F (𝓝 (pt z)) := by
  have hc := N54_1Fin.inverse_cont ch_cpt hv.2.2.1 hv.2.2.2.1.injOn
  have h1 : pt z ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz.1, rfl⟩
  have h2 : packed (l.liftMap z) ∈ l.chart '' closure half := ⟨_, h1, hL.chart z hz⟩
  have h3 := (hc _ h2)
  have h4 : Tendsto (fun i => packed (Φ i)) F (𝓝[l.chart '' closure half] (packed (l.liftMap z))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((OnePoint.continuous_coe.comp continuous_pk).tendsto _).comp hΦ
    · filter_upwards [hm] with i hi
      obtain ⟨w, hw, e⟩ := hL.surj hi
      have hw0 : w ∈ closure H \ {0} := ⟨subset_closure hw, fun h => by rw [h] at hw; exact lt_irrefl (0:ℝ) hw⟩
      exact ⟨pt w, subset_closure ⟨w, hw, rfl⟩, by rw [← e]; exact hL.chart w hw0⟩
  have h5 := h3.tendsto.comp h4
  rwa [show Function.invFunOn l.chart (closure half) (packed (l.liftMap z)) = pt z from inl_lift hv hL hz] at h5

/-- The transition into the half-plane. -/
def tra (l : Lens) (Φ : ℂ → ℂ) (w : ℂ) : ℂ := value (inl l (Φ w))

theorem value_tend {ι : Type*} {F : Filter ι} {q : ι → Sph} {z : ℂ} (h : Tendsto q F (𝓝 (pt z))) : Tendsto (fun i => value (q i)) F (𝓝 z) := by
  exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).tendsto.comp h

theorem tra_spec (hv : l.valid) (hL : LiftOK l) {Φ : ℂ → ℂ} (hm : MapsTo Φ H (points l.dom)) {w : ℂ} (hw : w ∈ H) :
    tra l Φ w ∈ H ∧ l.liftMap (tra l Φ w) = Φ w := by
  obtain ⟨z, hz, e⟩ := hL.surj (hm hw)
  have hz0 : z ∈ closure H \ {0} := ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz⟩
  have : tra l Φ w = z := by unfold tra; rw [← e, inl_lift hv hL hz0]; rfl
  rw [this]; exact ⟨hz, e⟩

theorem tra_diff (hv : l.valid) (hL : LiftOK l) {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hm : MapsTo Φ H (points l.dom)) :
    DifferentiableOn ℂ (tra l Φ) H := by
  have h0 : ∀ z ∈ H, z ∈ closure H \ {0} := fun z hz => ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz⟩
  have hc : IsConformalBijection l.liftMap H (points l.dom) := ⟨hL.diff, hL.maps, hL.inj.mono h0, hL.surj⟩
  have h1 := (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hc).1.comp hd hm
  refine h1.congr fun w hw => ?_
  obtain ⟨h2, h3⟩ := tra_spec hv hL hm hw
  show _ = invFunOn l.liftMap H (Φ w)
  exact ((congrArg _ h3.symm).trans ((hL.inj.mono h0).leftInvOn_invFunOn h2)).symm

theorem along_tra (hv : l.valid) (hL : LiftOK l) {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) (hm : MapsTo Φ H (points l.dom))
    {L R : ℝ} {q : ℝ → ℝ} (hq : ∀ x ∈ Ioo L R, q x ≠ 0 ∧ Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (l.liftMap (q x)))) :
    Along (tra l Φ) (Ioo L R) ∧ ∀ x ∈ Ioo L R, Tendsto (tra l Φ) (𝓝[H] (x : ℂ)) (𝓝 (q x : ℂ)) := by
  have hlim : ∀ x ∈ Ioo L R, Tendsto (tra l Φ) (𝓝[H] (x : ℂ)) (𝓝 (q x : ℂ)) := fun x hx =>
    value_tend (inl_tend hv hL ⟨N29_7Fin.ofReal_clH _, by simpa using (hq x hx).1⟩ (hq x hx).2
      (by filter_upwards [self_mem_nhdsWithin] with w hw using hm hw))
  have hdif := tra_diff hv hL hd hm
  have hinj : InjOn (tra l Φ) H := fun x hx y hy e => hi hx hy (by
    rw [← (tra_spec hv hL hm hx).2, ← (tra_spec hv hL hm hy).2, e])
  have hmp : MapsTo (tra l Φ) H H := fun x hx => (tra_spec hv hL hm hx).1
  refine ⟨⟨hdif, hinj, hmp, fun x hx => ?_, fun x hx h => ?_⟩, hlim⟩
  · obtain ⟨r, hr, hr'⟩ : ∃ r > 0, Ioo (x - r) (x + r) ⊆ Ioo L R := by
      refine ⟨min (x - L) (R - x), lt_min (by linarith [hx.1]) (by linarith [hx.2]), fun y hy => ⟨?_, ?_⟩⟩
      · linarith [hy.1, min_le_left (x - L) (R - x)]
      · linarith [hy.2, min_le_right (x - L) (R - x)]
    have hs : MapsTo (fun w : ℂ => w + x) (halfDisk r) H := fun w hw => by
      show 0 < (w + x).im
      have : 0 < w.im := hw.1
      simpa using this
    refine ⟨r, hr, hr, hdif.comp (by fun_prop) hs, fun a ha b hb e => add_right_cancel (hinj (hs ha) (hs hb) e), hmp.comp hs, ?_⟩
    intro y hy K hK hKc
    have hy' : y + x ∈ Ioo L R := hr' ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 : Tendsto (fun w : ℂ => w + x) (𝓝[halfDisk r] (y : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using hs hw⟩
      have : Continuous fun w : ℂ => w + x := by fun_prop
      have h2 := this.tendsto (y : ℂ)
      push_cast
      exact h2.mono_left nhdsWithin_le_nhds
    have h2 := (hlim _ hy').comp h1
    refine h2.eventually (hKc.isClosed.isOpen_compl.mem_nhds fun h => ?_)
    have : 0 < ((q (y + x) : ℝ) : ℂ).im := hK h
    simp at this
  · have h1 := (hlim x hx).norm
    have : (𝓝[H] (x : ℂ)).NeBot := N43_5Fin.Two.neBot x
    exact not_tendsto_nhds_of_tendsto_atTop h _ h1

/-- **The order on the left wall.** -/
theorem orient {f g : ℝ → ℂ} {τ σ : ℝ → ℝ} (hv : l.valid) (hL : LiftOK l) (hW : N29_7Fin.Walls l.liftMap f g τ σ)
    {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) (hm : MapsTo Φ H (points l.dom)) {L R : ℝ} (hLR : L < R) {p : ℝ → ℝ}
    (hp : MonotoneOn p (Ioo L R)) (h : ∀ x ∈ Ioo L R, Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (g (p x))) ∧ ∃ y < 0, σ y = p x) : False := by
  choose! q hq using fun x hx => (h x hx).2
  obtain ⟨h1, h2⟩ := along_tra (q := q) hv hL hd hi hm fun x hx => ⟨(hq x hx).1.ne, by rw [hW.left _ (hq x hx).1, (hq x hx).2]; exact (h x hx).1⟩
  obtain ⟨P, _, -, -, h3, h4⟩ := exists_ivl h1
  have h5 : ∀ x ∈ Ioo L R, P x = q x := fun x hx => by
    have : (𝓝[H] (x : ℂ)).NeBot := N43_5Fin.Two.neBot x
    exact Complex.ofReal_injective (tendsto_nhds_unique ((h4 x hx).1.mono_right nhdsWithin_le_nhds) (h2 x hx))
  obtain ⟨x, hx⟩ := exists_between hLR
  obtain ⟨y, hy⟩ := exists_between hx.2
  have hy' : y ∈ Ioo L R := ⟨hx.1.trans hy.1, hy.2⟩
  have h6 := h3 hx hy' hy.1
  rw [h5 x hx, h5 y hy'] at h6
  have h7 := hW.la (hq x hx).1 (hq y hy').1 h6
  rw [(hq x hx).2, (hq y hy').2] at h7
  exact absurd (hp hx hy' hy.1.le) (not_le.2 h7)

end IGBlueprint.Lib.N69_1Fin
