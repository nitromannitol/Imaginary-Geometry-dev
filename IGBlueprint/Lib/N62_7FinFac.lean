import IGBlueprint.Lib.N62_7FinGeoA
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N62_7FinWrd
import IGBlueprint.Lib.N62_7FinAsm
import IGBlueprint.Lib.N47_2FinPla
import IGBlueprint.Lib.N33_1FinBase

/-!
# Node 62.7: the last clause for one chord

`facingStep : FacingStep`. For an intermediate chord the target is first moved to the far corner; then the slit chart glues
the two corners and is injective off them and off the near bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

variable {a : Arrival}

theorem turn_entry (a : Arrival) (s : Side) : N47_2Fin.Turn (a.entry s) := by
  have h1 : N47_2Fin.Turn s.toRight := by
    refine ⟨(N1_1.iso_toRight s).continuous, (Function.LeftInverse.injective (N1_1.toRight_invol s)), ?_⟩
    have h2 : MapsTo s.toRight half half := by
      rintro _ ⟨z, hz, rfl⟩
      cases s
      · exact ⟨-(star z), by show 0 < (-(star z)).im; simpa using (show 0 < z.im from hz), rfl⟩
      · exact ⟨z, hz, rfl⟩
    exact h2.image_subset.antisymm fun x hx => ⟨_, h2 hx, N1_1.toRight_invol s x⟩
  exact (N47_2Fin.turn_translate (a.port s)).comp h1

theorem entry_real (a : Arrival) (s : Side) (y : ℝ) : a.entry s (realPt y) = realPt (a.port s + s.sign * y) := by
  unfold Arrival.entry
  cases s
  · show translate _ (pt (-(star (y : ℂ)))) = _
    rw [translate_pt]
    show pt _ = pt _
    congr 1
    have : star (y : ℂ) = y := Complex.conj_ofReal y
    rw [this]; simp [Side.sign]; ring
  · show translate _ (pt (y : ℂ)) = _
    rw [translate_pt]
    show pt _ = pt _
    congr 1
    simp [Side.sign]; ring

/-- Moving the target to the far corner. -/
theorem target_inv {r : ℝ} (hr : 0 < r) {y : ℝ} (h1 : -r < y) : targetMap (-r) (realPt (r * y / (y + r))) = realPt y := by
  have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 : ((y : ℂ) + r) ≠ 0 := by exact_mod_cast (show y + r ≠ 0 by linarith)
  have h4 : ((r * y / (y + r) : ℝ) : ℂ) ≠ -((-r : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, neg_neg]
    intro h
    have h5 : r * y / (y + r) = r := by exact_mod_cast h
    rw [div_eq_iff (by linarith : y + r ≠ 0)] at h5
    nlinarith [mul_pos hr hr]
  show (if ((r * y / (y + r) : ℝ) : ℂ) = -((-r : ℝ) : ℂ) then pole else
    pt (((-r : ℝ) : ℂ) * ((r * y / (y + r) : ℝ) : ℂ) / (((-r : ℝ) : ℂ) + ((r * y / (y + r) : ℝ) : ℂ)))) = pt (y : ℂ)
  rw [ite_eq_right h4]
  have h6 : (((-r : ℝ) : ℂ) + ((r * y / (y + r) : ℝ) : ℂ)) ≠ 0 := by
    intro h; apply h4; linear_combination h
  congr 1
  rw [div_eq_iff h6]
  push_cast
  field_simp
  ring

theorem target_pole (r : ℝ) : targetMap (-r) pole = realPt (-r) := rfl

theorem target_zero {r : ℝ} (hr : 0 < r) : targetMap (-r) (pt 0) = pt 0 := by
  have := target_inv hr (y := 0) (by linarith)
  simpa [realPt] using this

/-- Runs of an image under a homeomorphism of the sphere. -/
theorem map_clock {c : Curve} (hc : c.Simple) {F : SphereMap} (hF : ContinuousOn F c.trace) :
    ∃ φ, Clk φ ∧ ∀ u ∈ Icc (0:ℝ) 1, (c.map F).run (φ u) = F (c.run u) := by
  have h1 : ContinuousOn c.run (Icc 0 1) := (continuous_run c).continuousOn
  have h2 : ContinuousOn (fun u => F (c.run u)) (Icc 0 1) := hF.comp h1 fun u hu => ⟨u, hu, rfl⟩
  have h3 : c.map F = Curve.ofFun fun u => F (c.run u) := by
    conv_lhs => rw [← ofFun_run c]
    exact map_ofFun h1 h2
  obtain ⟨φ, hφ⟩ := exists_clocked h2
  exact ⟨φ, hφ.toClk, fun u hu => by rw [h3]; exact hφ.run u hu⟩

theorem clk_lt {φ : ℝ → ℝ} (h : Clk φ) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : φ u < φ v) : u < v := by
  by_contra hn; exact absurd (h.mono hv hu (not_lt.1 hn)) (not_le.2 huv)

/-- The place of the chosen corner glues the two corners, and is injective off them and off the near bank. -/
theorem place_facts (S : Slit a.stem a.z a.x a.port a.seam) (s : Side) :
    ContinuousOn (a.place s) (closure half) ∧ a.place s (pt 0) = realPt a.x ∧ a.place s (realPt (-a.width)) = realPt a.x ∧
    ∀ K ⊆ closure half, (∀ y ∈ Ico (s.sign*(a.seam-a.port s)) 0, realPt y ∉ K) →
      (pt 0 ∉ K ∨ realPt (-a.width) ∉ K) → InjOn (a.place s) K := by
  have hT := turn_entry a s
  have e0 : a.entry s (pt 0) = realPt (a.port s) := by
    have := entry_real a s 0
    rw [mul_zero, add_zero] at this
    rw [← this]; unfold realPt; rw [Complex.ofReal_zero]
  have ew : a.entry s (realPt (-a.width)) = realPt (a.port s.opp) := by
    rw [entry_real]; congr 1
    cases s
    · show a.corners.1 + -1 * -(a.corners.2 - a.corners.1) = a.corners.2; ring
    · show a.corners.2 + 1 * -(a.corners.2 - a.corners.1) = a.corners.1; ring
  have hcor : ∀ s, a.stem.hydroChart (realPt (a.port s)) = realPt a.x := fun s =>
    (S.corner _).2 (by cases s; exacts [.inl rfl, .inr rfl])
  refine ⟨S.contF.comp hT.cont.continuousOn hT.maps', ?_, ?_, fun K hK hnear hcorner => ?_⟩
  · show a.stem.hydroChart (a.entry s (pt 0)) = _
    rw [e0, hcor]
  · show a.stem.hydroChart (a.entry s (realPt (-a.width))) = _
    rw [ew, hcor]
  -- the dropped points are not reached
  have hdrop : ∀ q ∈ K, ∀ v ∈ uIcc a.seam (a.port s) \ {a.port s}, a.entry s q ≠ realPt v := by
    rintro q hq v ⟨hv, hv'⟩ h
    have hv' : v ≠ a.port s := hv'
    have h1 : v = a.port s + s.sign * (s.sign * (v - a.port s)) := by rw [sign_cancel]; ring
    rw [h1, ← entry_real] at h
    refine hnear (s.sign * (v - a.port s)) ?_ (hT.inj h ▸ hq)
    have hm := S.mid
    cases s
    · rw [uIcc_of_ge hm.1.le] at hv
      have h2 : a.port .left < v := lt_of_le_of_ne hv.1 (Ne.symm hv')
      simp only [Side.sign]
      exact ⟨by linarith [hv.2], by linarith⟩
    · rw [uIcc_of_le hm.2.le] at hv
      have h2 : v < a.port .right := lt_of_le_of_ne hv.2 hv'
      simp only [Side.sign]
      exact ⟨by linarith [hv.1], by linarith⟩
  have key : ∀ s', (∀ q ∈ K, a.entry s q ≠ realPt (a.port s')) → InjOn (a.place s) K := by
    intro s' h q hq q' hq' he
    have hm : ∀ q ∈ K, a.entry s q ∈ closure half \ realPt '' dropped a.seam (a.port s) (a.port s') := by
      rintro q hq
      refine ⟨hT.maps' (hK hq), ?_⟩
      rintro ⟨v, hv | hv, hv'⟩
      · exact hdrop q hq v hv hv'.symm
      · rw [mem_singleton_iff.1 hv] at hv'; exact h q hq hv'.symm
    exact hT.inj ((geomStep _ _ _ _ _ S).2.2 s s' (hm q hq) (hm q' hq') he)
  rcases hcorner with h | h
  · exact key s fun q hq he => h (hT.inj (he.trans e0.symm) ▸ hq)
  · exact key s.opp fun q hq he => h (hT.inj (he.trans ew.symm) ▸ hq)

/-- **The last clause of 62.7 for one chord.** -/
theorem facingStep : FacingStep := by
  intro a j c S hc hcum
  obtain ⟨n1, n2⟩ := nearEnd_mem S
  have hw := width_pos S
  have run0 : c.run 0 = pt 0 := hc.start
  have run1 : c.run 1 = pole := hc.finish
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases ht : j < a.turns
  · have hN0 : 0 < nearEnd a + a.width := by linarith
    have hr : nearLen a j = a.width*(-nearEnd a)/(nearEnd a+a.width) := ite_eq_left ht
    set M := targetMap (-a.width)
    have hT : N47_2Fin.Turn M := N47_2Fin.turn_target (neg_ne_zero.2 hw.ne')
    obtain ⟨φ, hφ, hrun⟩ := map_clock hc.simple (F := M) hT.cont.continuousOn
    have hit : ∀ y : ℝ, -a.width < y → ∀ u ∈ Icc (0:ℝ) 1, (c.map M).run (φ u) = realPt y →
        c.run u = realPt (a.width*y/(y+a.width)) := fun y hy u hu h => by
      rw [hrun u hu] at h; exact hT.inj (h.trans (target_inv hw hy).symm)
    have hneg : ∀ y : ℝ, -a.width < y → y < 0 → a.width*y/(y+a.width) < 0 := fun y h1 h2 =>
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw h2) (by linarith)
    have hclear : ∀ y ∈ Ico (nearEnd a) 0, realPt y ∉ (c.map M).trace := by
      rintro y ⟨hy1, hy2⟩ ⟨s, hs, hy⟩
      obtain ⟨u, hu, rfl⟩ := hφ.surj hs
      have hy0 : -a.width < y := n1.trans_le hy1
      refine hc.clear _ ⟨?_, hneg y hy0 hy2⟩ ⟨u, hu, hit y hy0 u hu hy⟩
      rw [hr, ← neg_div, div_le_div_iff₀ hN0 (by linarith)]
      nlinarith [mul_pos hw hw]
    simp only [facing, ite_eq_left ht]
    simp only [ite_eq_left ht] at hcum
    refine ⟨?_, hclear _ ⟨le_rfl, n2⟩, hcum, ?_, fun _ => ?_⟩
    · rw [Set.disjoint_left]
      rintro y hy ⟨⟨hy1, hy2⟩, hy3⟩
      exact hclear y ⟨hy1.le, lt_of_le_of_ne hy2 hy3⟩ hy
    · intro s hs t ht' x hx y hy h1 h2
      obtain ⟨u, hu, rfl⟩ := hφ.surj (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1.le, hs.2.le⟩)
      obtain ⟨v, hv, rfl⟩ := hφ.surj (show t ∈ Icc (0:ℝ) 1 from ⟨hs.1.le.trans ht'.1.le, ht'.2.le⟩)
      have h3 := hc.order u hu v hv (clk_lt hφ hu hv ht'.1) _ (hneg x hx.1 (hx.2.trans n2)) _
        (hneg y hy.1 (hy.2.trans n2)) (hit x hx.1 u hu h1) (hit y hy.1 v hv h2)
      rw [div_lt_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])] at h3
      nlinarith [mul_pos hw hw]
    · obtain ⟨p1, p2, p3, p4⟩ := place_facts S a.chosen
      have hsub : MapsTo M c.trace (closure half) := fun q hq => hT.maps' (hc.sub hq)
      have hF : ContinuousOn (a.place a.chosen ∘ M) c.trace := p1.comp hT.cont.continuousOn hsub
      obtain ⟨ψ, hψ, hrun'⟩ := map_clock hc.simple hF
      have he : (c.map M).map (a.place a.chosen) = c.map (a.place a.chosen ∘ M) :=
        N17_2Chart.map_map (K := c.trace) (L := closure half) (isCompact_Icc.image (continuous_run c))
          isClosed_closure.isCompact Subset.rfl hT.cont.continuousOn hsub p1
      rw [he]
      have q0 : (c.map (a.place a.chosen ∘ M)).run 0 = realPt a.x := by
        have := hrun' 0 h01
        rw [hψ.zero, run0] at this
        rw [this]
        show a.place a.chosen (targetMap (-a.width) (pt 0)) = _
        rw [target_zero hw, p2]
      have q1 : (c.map (a.place a.chosen ∘ M)).run 1 = realPt a.x := by
        have := hrun' 1 h11
        rw [hψ.one, run1] at this
        rw [this]; exact p3
      -- the near bank is not on the image
      have hnear : ∀ y ∈ Ico (a.chosen.sign*(a.seam-a.port a.chosen)) 0, realPt y ∉ M '' c.trace := by
        rintro y hy ⟨_, ⟨u, hu, rfl⟩, h⟩
        exact hclear y hy ⟨φ u, hφ.maps hu, (hrun u hu).trans h⟩
      have inj : ∀ U ⊆ Icc (0:ℝ) 1, (pt 0 ∉ M '' (c.run '' U) ∨ realPt (-a.width) ∉ M '' (c.run '' U)) →
          ∀ u ∈ U, ∀ v ∈ U, (c.map (a.place a.chosen ∘ M)).run (ψ u) = (c.map (a.place a.chosen ∘ M)).run (ψ v) → u = v := by
        intro U hU h u hu v hv hq
        rw [hrun' u (hU hu), hrun' v (hU hv)] at hq
        have h1 : M '' (c.run '' U) ⊆ M '' c.trace := image_mono (image_mono hU)
        have h2 := p4 (M '' (c.run '' U)) (h1.trans hsub.image_subset) (fun y hy h => hnear y hy (h1 h)) h
          ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ hq
        exact hc.simple (hU hu) (hU hv) (hT.inj h2)
      refine ⟨q0, q1.trans q0.symm, ?_, ?_⟩
      · intro s hs s' hs' h
        obtain ⟨u, hu, rfl⟩ := hψ.surj (Ico_subset_Icc_self hs)
        obtain ⟨v, hv, rfl⟩ := hψ.surj (Ico_subset_Icc_self hs')
        have hlt : ∀ u ∈ Icc (0:ℝ) 1, ψ u < 1 → u < 1 := fun u hu h => lt_of_le_of_ne hu.2 fun h1 => by
          rw [h1, hψ.one] at h; exact lt_irrefl _ h
        rw [inj (Ico 0 1) Ico_subset_Icc_self (.inr ?_) u ⟨hu.1, hlt u hu hs.2⟩ v ⟨hv.1, hlt v hv hs'.2⟩ h]
        rintro ⟨_, ⟨t, ht', rfl⟩, h2⟩
        have h3 : c.run t = c.run 1 := (hT.inj (h2.trans (target_pole a.width).symm)).trans run1.symm
        exact ht'.2.ne (hc.simple (Ico_subset_Icc_self ht') h11 h3)
      · intro s hs s' hs' h
        obtain ⟨u, hu, rfl⟩ := hψ.surj (Ioc_subset_Icc_self hs)
        obtain ⟨v, hv, rfl⟩ := hψ.surj (Ioc_subset_Icc_self hs')
        have hlt : ∀ u ∈ Icc (0:ℝ) 1, 0 < ψ u → 0 < u := fun u hu h => lt_of_le_of_ne hu.1 fun h1 => by
          rw [← h1, hψ.zero] at h; exact lt_irrefl _ h
        rw [inj (Ioc 0 1) Ioc_subset_Icc_self (.inl ?_) u ⟨hlt u hu hs.1, hu.2⟩ v ⟨hlt v hv hs'.1, hv.2⟩ h]
        rintro ⟨_, ⟨t, ht', rfl⟩, h2⟩
        have h3 : c.run t = c.run 0 := (hT.inj (h2.trans (target_zero hw).symm)).trans run0.symm
        exact ht'.1.ne' (hc.simple (Ioc_subset_Icc_self ht') h01 h3)
  · have hr : nearLen a j = -nearEnd a := ite_eq_right ht
    simp only [facing, ite_eq_right ht]
    simp only [ite_eq_right ht] at hcum
    refine ⟨?_, hc.clear _ ⟨by rw [hr, neg_neg], n2⟩, hcum, ?_, fun h => absurd h ht⟩
    · rw [Set.disjoint_left]
      rintro y hy ⟨⟨hy1, hy2⟩, hy3⟩
      exact hc.clear y ⟨by rw [hr, neg_neg]; exact hy1.le, lt_of_le_of_ne hy2 hy3⟩ hy
    · intro s hs t ht' x hx y hy h1 h2
      exact hc.order s ⟨hs.1.le, hs.2.le⟩ t ⟨hs.1.le.trans ht'.1.le, ht'.2.le⟩ ht'.1 x (hx.2.trans n2) y (hy.2.trans n2) h1 h2

end IGBlueprint.Lib.N62_7Fin
