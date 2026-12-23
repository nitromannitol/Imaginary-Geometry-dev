import IGBlueprint.Lib.N43_1FinTrk
import IGBlueprint.Lib.N28_4FinIso

/-!
# Node 40.3: a represented arc is followed

`fol_of_repF`: if a simple arc of a path `α` is represented by the curve of a path `β`, then `β` runs near some time along
`α`, and its past up to this time stays in the given open set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.CurveMeas

local notation "I" => unitInterval

theorem locArc_of_inj {α : ℝ → ℂ} {r v s : ℝ} (hc : ContinuousOn α (Icc r v)) (hi : InjOn α (Icc r v)) (hs : s ∈ Ioo r v) :
    LocArc α s := by
  have hsub : Icc (s - min (s - r) (v - s)) (s + min (s - r) (v - s)) ⊆ Icc r v :=
    Icc_subset_Icc (by linarith [min_le_left (s - r) (v - s)]) (by linarith [min_le_right (s - r) (v - s)])
  exact ⟨_, lt_min (by linarith [hs.1]) (by linarith [hs.2]), hc.mono hsub, hi.mono hsub⟩

/-- **A represented arc is followed.** -/
theorem fol_of_repF {α β : ℝ → ℂ} {z : ℂ} {T r v : ℝ} {O : Set ℂ} (h : Trk β z T) (hrv : r < v)
    (hα : ContinuousOn α (Icc r v)) (hi : InjOn α (Icc r v)) (hβ : ∀ t < T, LocArc β t) (hO : α '' Icc r v ⊆ O)
    (hr : RepF (pt '' O) (arc α r v) h.crv) :
    ∃ s ∈ Ioo r v, ∃ t < T, Germ α β s t ∧ ∀ q ≤ t, β q ∈ O := by
  have hv0 : 0 < v - r := sub_pos.2 hrv
  have ipt : Function.Injective pt := OnePoint.coe_injective
  rw [arc_eq hrv.le hα] at hr
  set p := N27_3Fin.arcRaw α r v hrv.le hα with hp
  obtain ⟨σ, τ, τ', W⟩ := hr.toW.to_raw
  have hpx : ∀ x ∈ I, ex p x = pt (α (r + (v - r) * x)) := fun x hx => by
    unfold ex; rw [projIcc_of_mem zero_le_one hx]; rfl
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hσ0 : 0 < σ := lt_of_le_of_ne W.hs.1 fun h2 => W.ne0 (by rw [← h2])
  have hσ1 : σ < 1 := lt_of_le_of_ne W.hs.2 fun h2 => W.ne1 (by rw [h2])
  have hτ0 : 0 < τ := lt_of_le_of_ne W.ht.1 fun h2 => W.ne0' (by rw [← h2])
  obtain ⟨t, ht, rfl⟩ := Trk.exists_ti (T := T) W.ht hτ0
  obtain ⟨w, hw, rfl⟩ := Trk.exists_ti (T := T) W.ht' (hτ0.trans W.lt)
  have htw : t < w := Trk.ti_lt_iff.1 W.lt
  set s := r + (v - r) * σ with hs
  have hrs : r < s := by rw [hs]; nlinarith
  have hsv : s < v := by rw [hs]; nlinarith
  have he : arc α s v = arc β t w := by
    rw [← Trk.ofRaw_arc h htw hw, ← W.eq]
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    have h2 : σ + (1 - σ) * (u : ℝ) ∈ I := ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    rw [← ex_coe, ex_partOf _ u.2, hpx _ h2]
    congr 2
    rw [hs]; ring
  have hcs : ContinuousOn α (Icc s v) := hα.mono (Icc_subset_Icc hrs.le le_rfl)
  have hct : ContinuousOn β (Icc t w) := h.cont.mono fun x hx => hx.2.trans hw
  have hst := arc_start hsv.le htw.le hcs hct he
  obtain ⟨u, hu, ς, h0, h1, hς⟩ := fol_of_arc (locArc_of_inj hα hi ⟨hrs, hsv⟩) (hβ t (htw.trans_le hw)) hst hsv htw hcs hct he
  set s₁ := (s + u) / 2 with hs₁
  have h2 : s₁ ∈ Ioo s u := ⟨by linarith [hu.1], by linarith [hu.1]⟩
  have h3 : ς s₁ < ς u := hς.mono ⟨h2.1.le, h2.2.le⟩ ⟨hu.1.le, le_rfl⟩ h2.2
  refine ⟨s₁, ⟨by linarith [h2.1], by linarith [h2.2, hu.2]⟩, ς s₁, by linarith, germ_of_fol hς h2, fun q hq => ?_⟩
  rcases le_total q t with h4 | h4
  · have h5 : ex h.raw (Trk.ti T q) ∈ pt '' O := W.inO' ⟨_, ⟨Trk.ti_pos.le, Trk.ti_le h4⟩, rfl⟩
    rw [h.at_ti (h4.trans (htw.le.trans hw))] at h5
    obtain ⟨x, hx, h6⟩ := h5
    rwa [← ipt h6]
  · have hsub : Icc s s₁ ⊆ Icc s u := Icc_subset_Icc le_rfl h2.2.le
    have h5 : q ∈ ς '' Icc s s₁ :=
      intermediate_value_Icc h2.1.le (hς.cont.mono hsub) ⟨by rw [h0]; exact h4, hq⟩
    obtain ⟨x, hx, rfl⟩ := h5
    rw [hς.pos x (hsub hx)]
    exact hO ⟨x, ⟨hrs.le.trans hx.1, hx.2.trans (h2.2.le.trans hu.2)⟩, rfl⟩

end IGBlueprint.Lib.N40_3Fin
