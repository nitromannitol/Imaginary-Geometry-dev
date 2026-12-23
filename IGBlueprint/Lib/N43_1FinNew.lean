import IGBlueprint.Lib.N43_1FinRay
import IGBlueprint.Lib.N43_1FinFam

/-!
# Node 43.1: codes are represented by codes from other seeds

`fresh_of_new`: a stretch of a code which is simple and new is a fresh arc of its ray. `ae_codes`:
almost surely in the field, every such stretch of a given code is represented (`RepF`) by a code from
any dense list of seeds and any basis of windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N28_2Fin (Fine IsPath arc arc_eq injOn_fresh low_alive RayStd decR fresh_of)
open IGBlueprint.Lib.N25_6Fin (Alive posAt Walks)

local notation "I" => unitInterval

/-- **A new stretch of a code is a fresh arc of the ray.** -/
theorem fresh_of_new {U : Window} {z : ℂ} {γ : Ray} {k θ : ℝ} {W : Window} {e : Curve}
    (hf : Fine (around U z) γ) (h : Reads U z γ W e) {t t' : ℝ} (ht : 0 < t) (htt : t < t')
    (ht' : t' ≤ 1) (hN : New e.rep t t') :
    ∃ r v, (Passage.ray U z γ k θ).freshInterval r v ∧ e.run t = pt (pos U z γ r) ∧
      e.part t t' = arc (pos U z γ) r v ∧ ContinuousOn (pos U z γ) (Icc r v) := by
  obtain ⟨T, hT, -, -, hK, rfl⟩ := h
  have ipt : Function.Injective pt := OnePoint.coe_injective
  set P := hK.raw with hP
  set e := Curve.ofRaw P with he
  change New e.rep t t' at hN
  have hne : ex e.rep t ≠ ex e.rep t' := fun h1 =>
    htt.ne (hN.1 ⟨le_rfl, htt.le⟩ ⟨htt.le, le_rfl⟩ h1)
  have hL : 0 < Curve.clock P 1 := clock_pos_of_rep hne
  -- the first raw time with clock `t`
  set A : Set ℝ := Icc 0 1 ∩ phr P ⁻¹' {t} with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage (continuous_phr P))
  have hAn : A.Nonempty := by
    obtain ⟨x, hx, h1⟩ := exists_phr hL (a := 0) (b := 1) (y := t) zero_le_one
      (by rw [phr_zero hL, phr_one hL]; exact ⟨ht.le, htt.le.trans ht'⟩)
    exact ⟨x, hx, h1⟩
  set x₀ := sInf A with hx₀
  have h0 : x₀ ∈ A := hAc.sInf_mem hAn
  have hφ0 : phr P x₀ = t := h0.2
  have hmin : ∀ y ∈ I, y < x₀ → phr P y < t := fun y hy hlt => by
    refine lt_of_le_of_ne (hφ0 ▸ monotone_phr P hlt.le) fun h1 => ?_
    exact absurd (csInf_le hAc.bddBelow ⟨hy, h1⟩) (not_le.2 hlt)
  have hx0 : 0 < x₀ := by
    refine lt_of_le_of_ne h0.1.1 fun h1 => ht.ne' ?_
    rw [← hφ0, ← h1, phr_zero hL]
  obtain ⟨x₁, hx₁, hφ1⟩ := exists_phr hL (a := x₀) (b := 1) (y := t') h0.1.2
    (by rw [hφ0, phr_one hL]; exact ⟨htt.le, ht'⟩)
  have h01 : x₀ < x₁ := lt_of_le_of_ne hx₁.1 fun h1 => htt.ne (by rw [← hφ0, h1, hφ1])
  have hx₁I : x₁ ∈ I := ⟨hx0.le.trans hx₁.1, hx₁.2⟩
  obtain ⟨r, hrT, hr⟩ := Trk.exists_ti (T := T) h0.1 hx0
  obtain ⟨v, hvT, hv⟩ := Trk.exists_ti (T := T) hx₁I (hx0.trans h01)
  have hrv : r < v := by rw [← Trk.ti_lt_iff (T := T), hr, hv]; exact h01
  have hlow : ∀ x ≤ T, x ∈ Alive (around U z) γ := fun x hx => low_alive hT hx
  have ea : ∀ x ≤ T, (Passage.ray U z γ k θ).pos x = pos U z γ x := fun x hx =>
    ray_pos_eq hf (hlow x hx)
  have hat : ∀ x ≤ T, ex P (Trk.ti T x) = pt (pos U z γ x) := fun x hx => hK.at_ti hx
  have hpath : IsPath (Passage.ray U z γ k θ) := hf.isPath
  -- positions of the stretch are new
  have hnew : ∀ s ∈ Icc r v, ∀ x < s, pos U z γ x ≠ pos U z γ s := by
    intro s hs x hxs heq
    have hsT := hs.2.trans hvT
    have hxT := hxs.le.trans hsT
    set ys := Trk.ti T s with hys
    set y := Trk.ti T x with hy
    have hyy : y < ys := Trk.ti_lt hxs
    have hys0 : x₀ ≤ ys := by rw [← hr]; exact Trk.ti_le hs.1
    have hys1 : ys ≤ x₁ := by rw [← hv]; exact Trk.ti_le hs.2
    have hsm : phr P ys ∈ Icc t t' := ⟨hφ0 ▸ monotone_phr P hys0, hφ1 ▸ monotone_phr P hys1⟩
    have hPe : ex e.rep (phr P y) = ex e.rep (phr P ys) := by
      rw [ex_rep hL, ex_rep hL, hat x hxT, hat s hsT, heq]
    rcases lt_or_ge y x₀ with h1 | h1
    · exact disjoint_left.1 hN.2 ⟨phr P y, ⟨(phr_mem _ _).1, hmin y (Trk.ti_mem hxT) h1⟩, rfl⟩
        ⟨phr P ys, hsm, hPe.symm⟩
    · have hym : phr P y ∈ Icc t t' := ⟨hφ0 ▸ monotone_phr P h1, (monotone_phr P hyy.le).trans hsm.2⟩
      have hφe := hN.1 hym hsm hPe
      have hconst : ∀ x' ∈ Icc x s, pos U z γ x' = pos U z γ s := fun x' hx' => by
        have hx'T := hx'.2.trans hsT
        have h2 : phr P (Trk.ti T x') = phr P ys := le_antisymm (monotone_phr P (Trk.ti_le hx'.2))
          (hφe ▸ monotone_phr P (Trk.ti_le hx'.1))
        have h3 : ex e.rep (phr P (Trk.ti T x')) = ex e.rep (phr P ys) := by rw [h2]
        rw [ex_rep hL, ex_rep hL, hat x' hx'T, hat s hsT] at h3
        exact ipt h3
      obtain ⟨d, hd, -, -, hi, -⟩ := hpath.arc s (hlow s hsT)
      set x' := max x (s - d) with hx'
      have h4 : x' < s := max_lt hxs (by linarith)
      have h5 := hconst x' ⟨le_max_left _ _, h4.le⟩
      rw [← ea x' (h4.le.trans hsT), ← ea s hsT] at h5
      exact h4.ne (hi ⟨le_max_right _ _, by linarith⟩ ⟨by linarith, by linarith⟩ h5)
  have hcont : ContinuousOn (pos U z γ) (Icc r v) := hK.cont.mono fun x hx => hx.2.trans hvT
  refine ⟨r, v, ⟨hrv, fun x hx => hlow x (hx.2.trans hvT), fun s hs => ?_⟩, ?_, ?_, hcont⟩
  · have hsT := hs.2.trans hvT
    obtain ⟨d, hd, hdI, -, hi, -⟩ := hpath.arc s (hlow s hsT)
    refine fresh_of hpath (r := s - d) (by linarith) (hdI ⟨le_rfl, by linarith⟩) (hlow s hsT)
      (hi.mono (Icc_subset_Icc le_rfl (by linarith))) fun h1 => ?_
    have h2 := hf.earlier_subset (p := .flow k 0 0) (θ := θ) (j := 0) (hlow (s - d) (by linarith)) h1
    change (Passage.ray U z γ k θ).pos s ∈ _ at h2
    rw [ea s hsT] at h2
    rcases h2 with h2 | ⟨x, hx, h2⟩
    · have h3 : posAt (around U z) γ s = 0 := by
        have h4 : posAt (around U z) γ s + z = z := h2
        simpa using h4
      exact hf.ne_zero (hlow s hsT) h3
    · have hxs : x < s := lt_of_le_of_lt hx (by linarith)
      have h3 : pos U z γ x = pos U z γ s := (ea x (hxs.le.trans hsT)).symm.trans h2
      exact hnew s hs x hxs h3
  · show e.run t = _
    rw [run_ex, ← hφ0, ex_rep hL, ← hr, hat r hrT]
  · show e.part t t' = _
    rw [part_eq_partOf, ← hφ0, ← hφ1, ofRaw_part hL h0.1 hx₁I h01.le, ← hr, ← hv]
    exact hK.ofRaw_arc hrv hvT

/-- A law with a sampled family has the field law as marginal. -/
theorem fst_law {V : Window} (hVt : V ≠ ⊤) {m : ℂ → ℝ} {k φ : ℝ} {z : ℕ → ℂ}
    {Λ : Measure (Fld V × (ℕ → RayStd))}
    (hF : OrdinaryFamily (.proper V m) k Λ z (fun _ => φ) Prod.fst (fun e i => decR (e.2 i))) :
    Λ.map Prod.fst = gffLaw V m := by
  have h := hF.2.2.2.1.2
  have e : (Background.proper V m).law = gffLaw V m := ite_eq_right hVt
  rw [e] at h
  exact h

/-- **A code is represented by codes from any dense list of seeds.** -/
theorem ae_codes {k : ℝ} (hk : flowing k) (hS : ShortHelpers k)
    (hF : ∃ F, PlaneVersion (.flow k 0 0) F) {V : Window} (hV : Greenian V) (hVt : V ≠ ⊤)
    (hVc : IsConnected (points V)) {m : ℂ → ℝ} (hm : Harmonic (points V) m) (θ : ℝ) {z : ℂ}
    {w₀ : Window × Window} (hw₀ : Pair (points V) w₀) (hz : z ∈ points w₀.1) {q : ℕ → ℂ}
    (hq : denseList V q) {ι : Type} [Countable ι] {w : ι → Window × Window} (hw : Basis (points V) w) :
    ∀ᵐ h ∂gffLaw V m, ∀ e, e = codeO (.flow k 0 0) z (θ * (Seed.flow k 0 0).σ) w₀.1 w₀.2
        (restrictField w₀.2 h) →
      ∀ t t', 0 < t → t < t' → t' ≤ 1 → New e.rep t t' → ∀ O D : Set ℂ, IsOpen O → IsOpen D →
        e.run t ∈ pt '' O → (e.part t t').trace ⊆ pt '' D → D ⊆ points V →
        Hits RepF (.flow k 0 0) (θ * (Seed.flow k 0 0).σ) q w h O D (e.part t t') := by
  set z' : ℕ → ℂ := fun i => Nat.casesOn i z q with hz'
  have hzV : z ∈ points V := hw₀.sub (subset_closure (hw₀.ins.2 (subset_closure hz)))
  have hz'V : ∀ i, z' i ∈ points V := fun i => by
    cases i with
    | zero => exact hzV
    | succ i => exact hq.1 ⟨i, rfl⟩
  obtain ⟨Λ, hO, -⟩ := exists_familyM N22_1Fin.n22_1_of hk hV hVt hVc z' hz'V θ hm
  have hprob : IsProbabilityMeasure Λ := hO.2.2.1
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  rw [← fst_law hVt hO]
  refine N27_3Fin.ae_map_of_ae measurable_fst ?_
  have h1 := ae_receiver hS hF hO (show denseList V fun i => z' (i + 1) from hq) hw
  have h2 := code_sample hp hF hO.2.1 (hO.2.2.2.2.1 0) (W := w₀.1) (O := w₀.2) hz hw₀.c1 hw₀.c2 hw₀.ins
    (hw₀.inside subset_rfl)
  filter_upwards [h1, h2] with x ⟨f1, _, f2⟩ f3 e he t t' ht htt ht' hN O D hOo hDo hrO hDv hDV
  have f4 : Reads V z (decR (x.2 0)) w₀.1 e := by rw [he]; exact f3
  obtain ⟨r, v, g1, g2, g3, g4⟩ := fresh_of_new (k := k) (θ := θ) f1 f4 ht htt ht' hN
  have ipt : Function.Injective pt := OnePoint.coe_injective
  rw [g3]
  refine f2 r v g1 O D hOo hDo ?_ ?_ hDV
  · rw [g2] at hrO
    exact (ipt.mem_set_image).1 hrO
  · rw [g3, trace_arc g1.1.le g4] at hDv
    exact (image_subset_image_iff ipt).1 hDv

end IGBlueprint.Lib.N43_1Fin
