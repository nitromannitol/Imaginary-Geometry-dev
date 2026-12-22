import IGBlueprint.Lib.N15_8FinFun
import IGBlueprint.Lib.N15_7Fin
import IGBlueprint.Lib.N6_5FinShare

/-!
# Node 15.8: parts of paths, and the pocket over `1` of a tail

`corr`: a simple path and a parametrized arc with one trace and one pair of ends cut at one point.
`out_tail`: two paths with a common tail from a real point of `(0,1)` have one chart of the pocket over `1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

theorem corr {X : Curve} (hX : X.Simple) {γ : ℝ → Sph} {a b u v w : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (hu : 0 ≤ u) (hv : v ≤ 1)
    (h : X.run '' Icc u v = γ '' Icc a b) (h0 : X.run u = γ a) (h1 : X.run v = γ b)
    (hw : w ∈ Icc a b) : ∃ z ∈ Icc u v, X.run z = γ w ∧ X.run '' Icc u z = γ '' Icc a w ∧
      X.run '' Icc z v = γ '' Icc w b := by
  obtain ⟨z, hz, he⟩ : γ w ∈ X.run '' Icc u v := h ▸ ⟨w, hw, rfl⟩
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu, (hz.1.trans hz.2).trans hv⟩
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans (hz.1.trans hz.2), hv⟩
  have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hu.trans hz.1, hz.2.trans hv⟩
  have hsub : X.run '' Icc u v ⊆ X.run '' Icc 0 1 := image_mono (Icc_subset_Icc hu hv)
  have s1 : X.run '' Icc u z ⊆ γ '' Icc a w := by
    refine N6_4Fin.arc_sub hX (isPreconnected_Icc.image _ (hγ.mono (Icc_subset_Icc le_rfl hw.2)))
      ((image_mono (Icc_subset_Icc le_rfl hw.2)).trans (h ▸ hsub)) huI hzI ?_ ?_
    · exact ⟨a, ⟨le_rfl, hw.1⟩, h0.symm⟩
    · exact ⟨w, ⟨hw.1, le_rfl⟩, he.symm⟩
  have s2 : X.run '' Icc z v ⊆ γ '' Icc w b := by
    refine N6_4Fin.arc_sub hX (isPreconnected_Icc.image _ (hγ.mono (Icc_subset_Icc hw.1 le_rfl)))
      ((image_mono (Icc_subset_Icc hw.1 le_rfl)).trans (h ▸ hsub)) hzI hvI ?_ ?_
    · exact ⟨w, ⟨le_rfl, hw.2⟩, he.symm⟩
    · exact ⟨b, ⟨hw.2, le_rfl⟩, h1.symm⟩
  refine ⟨z, hz, he, s1.antisymm ?_, s2.antisymm ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    have hrI : r ∈ Icc a b := ⟨hr.1, hr.2.trans hw.2⟩
    obtain ⟨q, hq, hqe⟩ : γ r ∈ X.run '' Icc u v := h ▸ ⟨r, hrI, rfl⟩
    rcases le_total q z with hh | hh
    · exact ⟨q, ⟨hq.1, hh⟩, hqe⟩
    · obtain ⟨r', hr', hre⟩ := s2 ⟨q, ⟨hh, hq.2⟩, hqe⟩
      have e1 := hi ⟨hw.1.trans hr'.1, hr'.2⟩ hrI hre
      have e2 : r = w := le_antisymm hr.2 (e1 ▸ hr'.1)
      rw [e2]
      exact ⟨z, ⟨hz.1, le_rfl⟩, he⟩
  · rintro _ ⟨r, hr, rfl⟩
    have hrI : r ∈ Icc a b := ⟨hw.1.trans hr.1, hr.2⟩
    obtain ⟨q, hq, hqe⟩ : γ r ∈ X.run '' Icc u v := h ▸ ⟨r, hrI, rfl⟩
    rcases le_total z q with hh | hh
    · exact ⟨q, ⟨hh, hq.2⟩, hqe⟩
    · obtain ⟨r', hr', hre⟩ := s1 ⟨q, ⟨hq.1, hh⟩, hqe⟩
      have e1 := hi ⟨hr'.1, hr'.2.trans hw.2⟩ hrI hre
      have e2 : r = w := le_antisymm (e1 ▸ hr'.2) hr.1
      rw [e2]
      exact ⟨z, ⟨le_rfl, hz.2⟩, he⟩

/-- Two paths with one trace on their parts have one part. -/
theorem part_eq_of {x y : Curve} (hx : x.Simple) (hy : y.Simple) {a b c d : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) (h0 : x.run a = y.run c)
    (h : x.run '' Icc a b = y.run '' Icc c d) : x.part a b = y.part c d := by
  refine ext_trace (N4_5B.simple_part hx ha hab hb) (N4_5B.simple_part hy hc hcd hd) ?_ ?_
  · rw [N31_6.start_part, N31_6.start_part, h0]
  · rw [N15_1.trace_part x ha hab.le hb, N15_1.trace_part y hc hcd.le hd, h]

/-- The pocket over `1` begins after every contact with `(0,1)`. -/
theorem over_first {x : Curve} (hx : Good x) (h1 : realPt 1 ∉ x.trace) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (e₁ : x.run t₁ ∈ realPt '' Ioo 0 1) (e₂ : x.run t₂ ∈ realPt '' Ioi 1) :
    t₁ ≤ (incident x 1).first ∧ (incident x 1).last ≤ t₂ := by
  obtain ⟨v₁, hv₁, e₁⟩ := e₁
  obtain ⟨v₂, hv₂, e₂⟩ := e₂
  have in1 : ∀ {t v : ℝ}, t ∈ I → 0 < v → x.run t = realPt v → t ∈ Ioo (0 : ℝ) 1 := by
    intro t v ht hv he
    refine ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
    · rw [← h, show x.run 0 = realPt 0 from hx.2.1] at he
      exact hv.ne (N9_8.realPt_injective he)
    · rw [h, show x.run 1 = pole from hx.2.2.1] at he
      exact OnePoint.coe_ne_infty _ he.symm
  have h := N15_7Fin.over_one hx h1 (in1 ht₁ hv₁.1 e₁.symm)
    (in1 ht₂ (zero_lt_one.trans hv₂) e₂.symm) e₁.symm e₂.symm hv₁ hv₂
  exact h.2

/-- **Two paths with a common tail from `(0,1)` have one chart of the pocket over `1`.** -/
theorem out_tail {x y : Curve} (hx : Good x) (hy : Good y) (h1 : realPt 1 ∉ x.trace)
    (k1 : realPt 1 ∉ y.trace) (ho : overOne x) (ko : overOne y) {θ θ' : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hθ' : θ' ∈ Ioo (0 : ℝ) 1) (ht : x.part θ 1 = y.part θ' 1) (hv : x.run θ ∈ realPt '' Ioo 0 1) :
    EqOn (out x) (out y) (closure half) := by
  have hO := exists_out hx h1
  have kO := exists_out hy k1
  set p := incident x 1
  set q := incident y 1
  have hp := hO.spec.1
  have hq := kO.spec.1
  have e0 : x.run θ = y.run θ' := by
    have := congrArg Curve.start ht
    rwa [N31_6.start_part, N31_6.start_part] at this
  have hpf : x.run p.first ∈ realPt '' Ioo 0 1 := by rw [← N5_3Fin.chart_zero hp]; exact ho.2.2.1
  have hpl : x.run p.last ∈ realPt '' Ioi 1 := by rw [← N5_3Fin.chart_pole hp]; exact ho.2.2.2
  have hqf : y.run q.first ∈ realPt '' Ioo 0 1 := by rw [← N5_3Fin.chart_zero hq]; exact ko.2.2.1
  have hql : y.run q.last ∈ realPt '' Ioi 1 := by rw [← N5_3Fin.chart_pole hq]; exact ko.2.2.2
  have hpI : p.first ∈ I ∧ p.last ∈ I := ⟨⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩, ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩⟩
  have hqI : q.first ∈ I ∧ q.last ∈ I := ⟨⟨hq.1, hq.2.1.le.trans hq.2.2.1⟩, ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩⟩
  have a1 := (over_first hx h1 ⟨hθ.1.le, hθ.2.le⟩ hpI.2 hv hpl).1
  have b1 := (over_first hy k1 ⟨hθ'.1.le, hθ'.2.le⟩ hqI.2 (e0 ▸ hv) hql).1
  obtain ⟨φ, hφ⟩ := N6_5Fin.share hx.1 hy.1 hθ.1.le hθ.2 le_rfl hθ'.1.le hθ'.2 le_rfl ht
  have mpf : p.first ∈ Icc θ 1 := ⟨a1, hpI.1.2⟩
  have mpl : p.last ∈ Icc θ 1 := ⟨a1.trans hp.2.1.le, hpI.2.2⟩
  have hs : ∀ {v}, v ∈ Icc θ' 1 → v ∈ I := fun hv => ⟨hθ'.1.le.trans hv.1, hv.2⟩
  obtain ⟨u1, hu1, hue1⟩ := hφ.surj q.first ⟨b1, hqI.1.2⟩
  obtain ⟨u2, hu2, hue2⟩ := hφ.surj q.last ⟨b1.trans hq.2.1.le, hqI.2.2⟩
  have c1 := over_first hy k1 (hs (hφ.mem _ mpf)) (hs (hφ.mem _ mpl)) (by rwa [hφ.run _ mpf])
    (by rwa [hφ.run _ mpl])
  have c2 := over_first hx h1 (⟨hθ.1.le.trans hu1.1, hu1.2⟩ : u1 ∈ I) (⟨hθ.1.le.trans hu2.1, hu2.2⟩ : u2 ∈ I)
    (by rwa [← hφ.run _ hu1, hue1]) (by rwa [← hφ.run _ hu2, hue2])
  have d1 : φ p.first = q.first := le_antisymm c1.1 (by
    rw [← hue1]; exact hφ.mono.monotoneOn hu1 mpf c2.1)
  have d2 : φ p.last = q.last := le_antisymm (by
    rw [← hue2]; exact hφ.mono.monotoneOn mpl hu2 c2.2) c1.2
  have harc : p.arc x = q.arc y := by
    have := hφ.part hx.1 hy.1 hθ.1.le le_rfl hθ'.1.le le_rfl mpf mpl hp.2.1
    rw [d1, d2] at this
    exact this
  have hdom := N6_5Fin.same_region hx hy hp hq hO.side kO.side harc
  have hP := hp.2.2.2.2.1
  have hQ := hq.2.2.2.2.1
  rw [← hdom, ← d1, ← d2, hφ.run _ mpf, hφ.run _ mpl] at hQ
  obtain ⟨a, ha, he⟩ := N17_2Chart.stripChart_unique
    (fun h => N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp h).1) hP hQ
  have ha1 : a = 1 := by
    have e1 := he (N9_8.realPt_mem_closure_half 1)
    have e2 := hO.spec.2.2.1
    have e3 := kO.spec.2.2.1
    rw [hO.sign] at e2
    rw [kO.sign] at e3
    have e4 : (q.chart ∘ dilation a) (realPt 1) = q.chart (realPt a) := by
      show q.chart (dilation a (pt ((1 : ℝ) : ℂ))) = _
      rw [N15_6P.dil_pt]
      norm_num
      rfl
    rw [e4, e2, ← e3] at e1
    exact (N9_8.realPt_injective (hQ.2 (N9_8.realPt_mem_closure_half _)
      (N9_8.realPt_mem_closure_half _) e1)).symm
  subst ha1
  intro z hz
  rw [hO.eq, kO.eq]
  show p.chart (up z) = q.chart (up z)
  rw [he (up_closure hz)]
  show q.chart (dilation 1 (up z)) = _
  congr 1
  rw [dilation_one, id]
where
  dilation_one : dilation 1 = id := by
    funext z
    rcases eq_or_ne z pole with rfl | hz
    · rfl
    · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz
      show dilation 1 (pt w) = pt w
      rw [N15_6P.dil_pt]; norm_num

end IGBlueprint.Lib.N15_8Fin
