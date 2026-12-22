import IGBlueprint.Lib.N27_5FinCon

/-!
# Node 27.5: new stretches of the curve of a ray and the helpers of the ray

`clock_of_new`: a new stretch of the curve of a ray is a fresh interval of the ray, with the change of clock
between the two. `HelpedI`: the predicate `HelpedC` for a list with any index type. `helpedI_of`: if the ray has
confined helpers in a list, then its curve is helped by the list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N28_2Fin (Fine IsPath arc arc_eq injOn_fresh low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive posAt Walks)
open IGBlueprint.Lib.N43_1Fin (New Reads pos ex Trk ray_pos_eq run_ex ex_rep exists_phr clock_pos_of_rep
  image_phr ofRaw_part arc_congr fresh_of_unseen)

/-- **A new stretch of the curve of a ray is a fresh interval, with its clock.** -/
theorem clock_of_new {U : Window} {z : ℂ} {γ : Ray} {k θ : ℝ} {W : Window} {e : Curve}
    (hf : Fine (around U z) γ) (h : Reads U z γ W e) {t t' : ℝ} (ht : 0 < t) (htt : t < t')
    (ht' : t' ≤ 1) (hN : New e.rep t t') :
    ∃ (r v : ℝ) (φ : ℝ → ℝ), (Passage.ray U z γ k θ).freshInterval r v ∧ φ r = t ∧ φ v = t' ∧
      StrictMonoOn φ (Icc r v) ∧ ContinuousOn φ (Icc r v) ∧ e.run t = pt (pos U z γ r) ∧
      (∀ s ∈ Ico r v, e.part (φ s) t' = arc (pos U z γ) s v) ∧
      e.run '' Icc 0 t' ⊆ pt '' insert z (pos U z γ '' Iic v) := by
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
  have hmin : ∀ y ∈ unitInterval, y < x₀ → phr P y < t := fun y hy hlt => by
    refine lt_of_le_of_ne (hφ0 ▸ monotone_phr P hlt.le) fun h1 => ?_
    exact absurd (csInf_le hAc.bddBelow ⟨hy, h1⟩) (not_le.2 hlt)
  have hx0 : 0 < x₀ := by
    refine lt_of_le_of_ne h0.1.1 fun h1 => ht.ne' ?_
    rw [← hφ0, ← h1, phr_zero hL]
  obtain ⟨x₁, hx₁, hφ1⟩ := exists_phr hL (a := x₀) (b := 1) (y := t') h0.1.2
    (by rw [hφ0, phr_one hL]; exact ⟨htt.le, ht'⟩)
  have h01 : x₀ < x₁ := lt_of_le_of_ne hx₁.1 fun h1 => htt.ne (by rw [← hφ0, h1, hφ1])
  have hx₁I : x₁ ∈ unitInterval := ⟨hx0.le.trans hx₁.1, hx₁.2⟩
  obtain ⟨r, hrT, hr⟩ := Trk.exists_ti (T := T) h0.1 hx0
  obtain ⟨v, hvT, hv⟩ := Trk.exists_ti (T := T) hx₁I (hx0.trans h01)
  have hrv : r < v := by rw [← Trk.ti_lt_iff (T := T), hr, hv]; exact h01
  have hat : ∀ x ≤ T, ex P (Trk.ti T x) = pt (pos U z γ x) := fun x hx => hK.at_ti hx
  have hrun : ∀ x ≤ T, ex e.rep (phr P (Trk.ti T x)) = pt (pos U z γ x) := fun x hx => by
    rw [ex_rep hL, hat x hx]
  have hm : ∀ {x y : ℝ}, x ≤ y → phr P (Trk.ti T x) ≤ phr P (Trk.ti T y) := fun hxy =>
    monotone_phr P (Trk.ti_le hxy)
  have hst : ∀ s ∈ Icc r v, phr P (Trk.ti T s) ∈ Icc t t' := fun s hs =>
    ⟨by rw [← hφ0, ← hr]; exact hm hs.1, by rw [← hφ1, ← hv]; exact hm hs.2⟩
  have hfr : (Passage.ray U z γ k θ).freshInterval r v := by
    refine fresh_of_unseen hf hrv (low_alive hT hvT) fun s hs x hxs heq y hy => ?_
    have hsT := hs.2.trans hvT
    have hxT := hxs.le.trans hsT
    have hPe : ex e.rep (phr P (Trk.ti T x)) = ex e.rep (phr P (Trk.ti T s)) := by
      rw [hrun x hxT, hrun s hsT, heq]
    rcases lt_or_ge (Trk.ti T x) x₀ with h1 | h1
    · exact (disjoint_left.1 hN.2 ⟨_, ⟨(phr_mem _ _).1, hmin _ (Trk.ti_mem hxT) h1⟩, rfl⟩
        ⟨_, hst s hs, hPe.symm⟩).elim
    · have hxm : phr P (Trk.ti T x) ∈ Icc t t' :=
        ⟨hφ0 ▸ monotone_phr P h1, (hm hxs.le).trans (hst s hs).2⟩
      have hφe := hN.1 hxm (hst s hs) hPe
      have h2 : phr P (Trk.ti T y) = phr P (Trk.ti T s) := le_antisymm (hm hy.2) (hφe ▸ hm hy.1)
      have h3 := hrun y (hy.2.trans hsT)
      rw [h2, hrun s hsT] at h3
      exact (ipt h3).symm
  have ea : ∀ x ∈ Icc r v, (Passage.ray U z γ k θ).pos x = pos U z γ x := fun x hx =>
    ray_pos_eq hf (hfr.2.1 hx)
  have hinj : InjOn (pos U z γ) (Icc r v) := (injOn_fresh hfr).congr ea
  refine ⟨r, v, fun x => phr P (Trk.ti T x), hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show phr P (Trk.ti T r) = t
    rw [hr, hφ0]
  · show phr P (Trk.ti T v) = t'
    rw [hv, hφ1]
  · intro x hx y hy hxy
    refine lt_of_le_of_ne (hm hxy.le) fun h1 => hxy.ne (hinj hx hy (ipt ?_))
    rw [← hrun x (hx.2.trans hvT), ← hrun y (hy.2.trans hvT)]
    exact congrArg _ h1
  · refine ((continuous_phr P).comp ?_).continuousOn
    unfold Trk.ti; fun_prop
  · show e.run t = _
    rw [run_ex, ← hφ0, ← hr, hrun r hrT]
  · intro s hs
    show e.part (phr P (Trk.ti T s)) t' = _
    rw [part_eq_partOf, ← hφ1, ← hv, ofRaw_part hL (Trk.ti_mem (hs.2.le.trans hvT)) (Trk.ti_mem hvT)
      (Trk.ti_le hs.2.le)]
    exact hK.ofRaw_arc hs.2 hvT
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : e.run y ∈ ex e.rep '' Icc (phr P 0) (phr P x₁) :=
      ⟨y, by rw [phr_zero hL, hφ1]; exact hy, (run_ex e y).symm⟩
    rw [image_phr hL hx₁I.1] at h1
    obtain ⟨x, hx, h2⟩ := h1
    show e.run y ∈ _
    rw [← h2]
    rcases hx.1.eq_or_lt with h3 | h3
    · rw [← h3, hK.at_zero]; exact ⟨z, mem_insert _ _, rfl⟩
    · obtain ⟨s, hsT, hs⟩ := Trk.exists_ti (T := T) ⟨hx.1, hx.2.trans hx₁I.2⟩ h3
      rw [← hs, hat s hsT]
      exact ⟨_, mem_insert_of_mem _ ⟨s, by
        show s ≤ v
        rw [← Trk.ti_le_iff (T := T), hs, hv]; exact hx.2, rfl⟩, rfl⟩

/-- `HelpedC` for a list with any index type. -/
def HelpedI {ι : Type} (f : ι → Passage) (e : Curve) : Prop :=
  ∀ t t', 0 < t → t < t' → t' ≤ 1 → New e.rep t t' → ∀ u, t < u → u < t' → ∀ O : Set ℂ, IsOpen O →
    e.run t ∈ pt '' O → ∃ i, ∃ s ∈ Ioo t u, ∃ α β, (f i).freshInterval α β ∧
      e.part s t' = arc (f i).pos α β ∧ (f i).earlier α ⊆ O ∧
      Disjoint (pt '' ((f i).pos '' ((f i).I ∩ Iio α))) (e.run '' Icc 0 t')

/-- A larger list helps as well. -/
theorem HelpedI.toC {ι : Type} {f : ℕ → Passage} {σ : ι → ℕ} {e : Curve} (h : HelpedI (fun i => f (σ i)) e) :
    HelpedC f e := by
  intro t t' ht htt ht' hN u hu1 hu2 O hO hr
  obtain ⟨i, h1⟩ := h t t' ht htt ht' hN u hu1 hu2 O hO hr
  exact ⟨σ i, h1⟩

/-- **The curve of a ray with confined helpers is helped.** -/
theorem helpedI_of {ι : Type} {f : ι → Passage} {U : Window} {z : ℂ} {γ : Ray} {k θ : ℝ} {W : Window}
    {e : Curve} (hf : Fine (around U z) γ) (h : Reads U z γ W e)
    (H : ∀ r u v, r < u → u < v → (Passage.ray U z γ k θ).freshInterval r v →
      ∀ O ∈ 𝓝 ((Passage.ray U z γ k θ).pos r), ∃ i, (Passage.ray U z γ k θ).confinedHelper (f i) k r u v O) :
    HelpedI f e := by
  intro t t' ht htt ht' hN u hu1 hu2 O hO hrO
  have ipt : Function.Injective pt := OnePoint.coe_injective
  obtain ⟨r, v, φ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := clock_of_new (k := k) (θ := θ) hf h ht htt ht' hN
  have ea : ∀ x ∈ Icc r v, (Passage.ray U z γ k θ).pos x = pos U z γ x := fun x hx =>
    ray_pos_eq hf (h1.2.1 hx)
  have hrm : r ∈ Icc r v := ⟨le_rfl, h1.1.le⟩
  have hvm : v ∈ Icc r v := ⟨h1.1.le, le_rfl⟩
  obtain ⟨u', hu', rfl⟩ := intermediate_value_Icc h1.1.le h5 (show u ∈ Icc (φ r) (φ v) by
    rw [h2, h3]; exact ⟨hu1.le, hu2.le⟩)
  rw [← h2] at hu1
  rw [← h3] at hu2
  have g1 := (h4.lt_iff_lt hrm hu').1 hu1
  have g2 := (h4.lt_iff_lt hu' hvm).1 hu2
  have g3 : O ∈ 𝓝 ((Passage.ray U z γ k θ).pos r) := by
    rw [ea r hrm]
    rw [h6] at hrO
    exact hO.mem_nhds ((ipt.mem_set_image).1 hrO)
  obtain ⟨i, s, hs, α, -, β, -, -, a1, a2, a3, a4⟩ := H r u' v g1 g2 h1 O g3
  have hsv : s < v := hs.2.trans g2
  have hsm : s ∈ Icc r v := ⟨hs.1.le, hsv.le⟩
  refine ⟨i, φ s, ⟨?_, h4 hsm hu' hs.2⟩, α, β, a3, ?_, a1, ?_⟩
  · have := h4 hrm hsm hs.1
    rwa [h2] at this
  · have b1 : arc (Passage.ray U z γ k θ).pos s v = arc (f i).pos α β := a2.1
    rw [h7 s ⟨hs.1.le, hsv⟩, ← b1]
    exact (arc_congr hsv.le fun x hx => ea x ⟨hs.1.le.trans hx.1, hx.2⟩).symm
  · refine Disjoint.mono_right (h8.trans (image_mono (insert_subset ?_ ?_)))
      ((disjoint_image_iff ipt).2 a4)
    · exact hf.seed_mem (p := .flow k 0 0) (θ := θ) (j := 0) (h1.2.1 hvm)
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Alive (around U z) γ := low_alive (h1.2.1 hvm) hx
      exact subset_closure ⟨x, ⟨hx', hx⟩, ray_pos_eq hf hx'⟩

end IGBlueprint.Lib.N27_5Fin
