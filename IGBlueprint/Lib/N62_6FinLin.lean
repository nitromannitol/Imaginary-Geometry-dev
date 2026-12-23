import IGBlueprint.Lib.N62_6FinPkt
import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.N63_6FinSmp
import IGBlueprint.Lib.N4_1Final

/-!
# Node 62.6: almost sure facts for lines with legal words

`Pair u v A B`: the line `A` from `u` and the line `B` from `v` of one field, seen from the root `u`: `A` is a simple chord which does not visit `v`; a curve from
a point on the base of a pocket meets the holder (5.2), and after a contact the two run together. `ae_pair`: this holds almost surely when both words are legal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N5_3Fin (Good)

/-- The curve `A` is the path `Γ` read in the clock `τ`; the path runs to infinity. -/
structure Lin (A : Curve) (Γ : ℝ≥0 → ℂ) (τ : ℝ → ℝ≥0) : Prop where
  mono : StrictMonoOn τ (Ico 0 1)
  surj : ∀ t, ∃ u ∈ Ico (0:ℝ) 1, τ u = t
  run : ∀ u ∈ Ico (0:ℝ) 1, A.run u = pt (Γ (τ u))
  last : A.run 1 = pole
  simple : A.Simple

theorem exists_lin {Γ : ℝ≥0 → ℂ} (h : IsProperCurve Γ) (h0 : (Γ 0).im = 0) : ∃ τ, Lin (completedTrace Γ ⊤) Γ τ := by
  have hlim : Tendsto (pt ∘ Γ) atTop (𝓝 pole) := N1_1.tendsto_pole_of_norm h.2.2.2
  have hr : N5_2.Regular Γ ⊤ := ⟨h.1.continuousOn, fun _ => hlim⟩
  have hi : InjOn Γ {t | (t : ℝ≥0∞) < ⊤} := h.2.1.injOn
  obtain ⟨τ, H⟩ := N27_4Fin.rides_ct hr hi (by simp) h0 (fun t _ => h.2.2.1 t) 1 0
  obtain ⟨φ, hm, hs, -, hrun, hlt⟩ := N27_4Fin.ct_clock hr hi (by simp)
  have h1 : (completedTrace Γ ⊤).run 1 = pole := by
    obtain ⟨u, hu⟩ := hs 1
    have h2 : φ 1 = 1 := le_antisymm (φ 1).2.2 (hu.symm.le.trans (hm u.2.2))
    have h3 := hrun 1
    rw [h2] at h3
    exact h3.trans (by simp [N5_2.ctFun])
  have hpos : ∀ u ∈ Ico (0:ℝ) 1, (completedTrace Γ ⊤).run u ≠ pole := by
    intro u hu
    obtain ⟨w, hw⟩ := hs ⟨u, hu.1, hu.2.le⟩
    have hw' : (φ w : ℝ) = u := congrArg Subtype.val hw
    obtain ⟨h4, h5⟩ := (hlt w).1 (hw' ▸ hu.2)
    have h6 := hrun w
    rw [hw'] at h6
    rw [h6, N5_2.ctFun, ite_eq_left h4]
    exact OnePoint.coe_ne_infty _
  have hrun' : ∀ u ∈ Ico (0:ℝ) 1, (completedTrace Γ ⊤).run u = pt (Γ (τ u)) := fun u hu => by
    have h2 : value ((completedTrace Γ ⊤).run u) = Γ (τ u) := H.pos u hu
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hpos u hu)
    rw [← hz] at h2 ⊢
    exact congrArg pt h2
  refine ⟨τ, H.mono, fun t => H.surj t (by simp), hrun', h1, fun u hu v hv huv => ?_⟩
  rcases hu.2.lt_or_eq with h2 | rfl <;> rcases hv.2.lt_or_eq with h3 | rfl
  · rw [hrun' u ⟨hu.1, h2⟩, hrun' v ⟨hv.1, h3⟩] at huv
    exact H.mono.injOn ⟨hu.1, h2⟩ ⟨hv.1, h3⟩ (h.2.1 (OnePoint.coe_injective huv))
  · exact absurd (huv.trans h1) (hpos u ⟨hu.1, h2⟩)
  · exact absurd (huv.symm.trans h1) (hpos v ⟨hv.1, h3⟩)
  · rfl

namespace Lin

variable {A B : Curve} {Γ Δ : ℝ≥0 → ℂ} {τ σ : ℝ → ℝ≥0}

theorem image (h : Lin A Γ τ) {s s' : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ s') (h2 : s' < 1) : A.run '' Icc s s' = (fun t => pt (Γ t)) '' Icc (τ s) (τ s') := by
  have hs : s ∈ Ico (0:ℝ) 1 := ⟨h0, h1.trans_lt h2⟩
  have hs' : s' ∈ Ico (0:ℝ) 1 := ⟨h0.trans h1, h2⟩
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Ico (0:ℝ) 1 := ⟨h0.trans hu.1, hu.2.trans_lt h2⟩
    exact ⟨τ u, ⟨h.mono.monotoneOn hs hu' hu.1, h.mono.monotoneOn hu' hs' hu.2⟩, (h.run u hu').symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h.surj t
    exact ⟨u, ⟨(h.mono.le_iff_le hs hu).1 ht.1, (h.mono.le_iff_le hu hs').1 ht.2⟩, h.run u hu⟩

theorem agree_symm {ζ ξ : ℝ≥0∞} {s t : ℝ≥0} (h : AgreeAsCurvesAfter Γ ζ s Δ ξ t) : AgreeAsCurvesAfter Δ ξ t Γ ζ s := by
  obtain ⟨a, c, h1, h2, h3, h4, h5, e, he⟩ := h
  exact ⟨c, a, h3, h4, h1, h2, h5.symm, e.symm, fun t => by rw [← he (e.symm t), e.apply_symm_apply]⟩

/-- Paths which agree after a contact give curves which run together. -/
theorem tails (hA : Lin A Γ τ) (hB : Lin B Δ σ) {s r : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hr : r ∈ Ico (0:ℝ) 1)
    (h : AgreeAsCurvesAfter Γ ⊤ (τ s) Δ ⊤ (σ r)) : Tails A B s r := by
  have key : ∀ {A B : Curve} {Γ Δ : ℝ≥0 → ℂ} {τ σ : ℝ → ℝ≥0}, Lin A Γ τ → Lin B Δ σ → ∀ {s r : ℝ}, s ∈ Ico (0:ℝ) 1 → r ∈ Ico (0:ℝ) 1 →
      ∀ c : ℝ≥0∞, (e : {t : ℝ≥0 // τ s ≤ t ∧ (t : ℝ≥0∞) ≤ ⊤} ≃o {t : ℝ≥0 // σ r ≤ t ∧ (t : ℝ≥0∞) ≤ c}) → (∀ t, Δ (e t) = Γ t) →
      ∃ t' ∈ Icc r 1, Lk A.run B.run s r 1 t' := by
    intro A B Γ Δ τ σ hA hB s r hs hr c e he
    have iA : InjOn A.run (Icc 0 1) := hA.simple
    have iB : InjOn B.run (Icc 0 1) := hB.simple
    have e0 : (e ⟨τ s, le_rfl, le_top⟩ : ℝ≥0) = σ r := by
      refine le_antisymm ?_ (e ⟨τ s, le_rfl, le_top⟩).2.1
      have h1 : (σ r : ℝ≥0∞) ≤ c := by
        have := (e ⟨τ s, le_rfl, le_top⟩).2
        exact (ENNReal.coe_le_coe.2 this.1).trans this.2
      have h2 : (⟨τ s, le_rfl, le_top⟩ : {t : ℝ≥0 // τ s ≤ t ∧ (t : ℝ≥0∞) ≤ ⊤}) ≤ e.symm ⟨σ r, le_rfl, h1⟩ := (e.symm ⟨σ r, le_rfl, h1⟩).2.1
      have h3 := e.monotone h2
      rw [e.apply_symm_apply] at h3
      exact h3
    have h1 : ∀ s' ∈ Ioo s 1, ∃ t < 1, Lk A.run B.run s r s' t := fun s' hs' => by
      have hs'1 : s' ∈ Ico (0:ℝ) 1 := ⟨hs.1.trans hs'.1.le, hs'.2⟩
      have h2 : τ s ≤ τ s' := hA.mono.monotoneOn hs hs'1 hs'.1.le
      obtain ⟨t, ht, h3⟩ := hB.surj (e ⟨τ s', h2, le_top⟩)
      have h4 : r ≤ t := (hB.mono.le_iff_le hr ht).1 (by rw [h3]; exact (e ⟨τ s', h2, le_top⟩).2.1)
      refine ⟨t, ht.2, hs'.1.le, h4, ?_, ?_, ?_⟩
      · rw [hA.run s hs, hB.run r hr, ← he ⟨τ s, le_rfl, le_top⟩, e0]
      · rw [hA.run s' hs'1, hB.run t ht, ← he ⟨τ s', h2, le_top⟩, h3]
      · rw [hA.image hs.1 hs'.1.le hs'.2, hB.image hr.1 h4 ht.2, h3]
        ext p; constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨e ⟨w, hw.1, le_top⟩, ⟨(e ⟨w, hw.1, le_top⟩).2.1,
            e.monotone (show (⟨w, hw.1, le_top⟩ : {t : ℝ≥0 // τ s ≤ t ∧ (t : ℝ≥0∞) ≤ ⊤}) ≤ ⟨τ s', h2, le_top⟩ from hw.2)⟩, ?_⟩
          show pt (Δ _) = pt (Γ _)
          rw [he]
        · rintro ⟨w, hw, rfl⟩
          have h5 : σ r ≤ w := hw.1
          have h6 : (w : ℝ≥0∞) ≤ c := (ENNReal.coe_le_coe.2 hw.2).trans (e ⟨τ s', h2, le_top⟩).2.2
          have h7 : e.symm ⟨w, h5, h6⟩ ≤ ⟨τ s', h2, le_top⟩ := by
            rw [e.symm_apply_le]; exact hw.2
          refine ⟨e.symm ⟨w, h5, h6⟩, ⟨(e.symm ⟨w, h5, h6⟩).2.1, h7⟩, ?_⟩
          show pt (Γ _) = pt (Δ _)
          rw [← he, e.apply_symm_apply]
    obtain ⟨t, ht, h2⟩ := Lk.closed' (run_c A).continuousOn (iA.mono (Icc_subset_Icc hs.1 le_rfl)) (run_c B).continuousOn
      (iB.mono (Ico_subset_Icc_self.trans (Icc_subset_Icc hr.1 le_rfl))) hs.2 h1
    exact ⟨t, ⟨h2.let_, ht⟩, h2⟩
  obtain ⟨a, c, h1, h2, h3, h4, h5, e, he⟩ := h
  rcases h5 with rfl | rfl
  · exact Or.inl (key hA hB hs hr c e he)
  · obtain ⟨t, ht, k⟩ := key hB hA hr hs a e.symm (fun t => by rw [← he (e.symm t), e.apply_symm_apply])
    exact Or.inr ⟨t, ht, k.symm⟩

end Lin

/-! ### Lines -/

/-- The line `A` from `u` and the line `B` from `v`, both seen from `u`. -/
structure Pair (u v : ℝ) (A B : Curve) : Prop where
  good : Good A
  off : v ≠ u → realPt (v-u) ∉ A.trace
  start : B.run 0 = realPt (v-u)
  upper : B.trace ⊆ closure half
  simple : B.Simple
  last : B.run 1 = pole
  meets : Meets A B (v-u)
  agrees : Agrees A B

variable {k : ℝ} {b : Steps}

/-- **The facts for two lines of one field.** -/
theorem ae_pair (hk : flowing k) (hb : b.valid) {u v θ : ℝ} (hu : (b.word k u θ).legal) (hv : (b.word k v θ).legal) :
    ∀ᵐ h ∂b.law, Pair u v ((b.line k u θ h).map (translate (-u))) ((b.line k v θ h).map (translate (-u))) := by
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have hgff := N27_4Fin.gff_law hb
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := u) (θ := θ) hgff
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := v) (θ := θ) hgff
  have hru := N5_2.ready_of_legal hu
  have hrv := N5_2.ready_of_legal hv
  have eA := N27_4Fin.line_eq hk.1 hF
  have eB := N27_4Fin.line_eq hk.1 hG
  have hA : BoundaryLine k b u θ b.law id (fun h => b.line k u θ h) :=
    ⟨(N27_3Fin.measurable_line hk b u θ).aemeasurable, Γ, ζ, hF, eA⟩
  have hB : BoundaryLine k b v θ b.law id (fun h => b.line k v θ h) :=
    ⟨(N27_3Fin.measurable_line hk b v θ).aemeasurable, Δ, ξ, hG, eB⟩
  have h52 := N5_2Fin.clause2 hk (IGBlueprint.Lib.N4_1Final.n4_1 k hk.1).1 hb hgff hA hB
  have hoff : v ≠ u → ∀ᵐ h ∂b.law, realPt (v-u) ∉ (completedTrace (fun t => Γ h t - u) (ζ h)).trace := fun hvu => by
    have h1 := N63_6Fin.ae_avoid hk hu (sub_ne_zero.2 hvu)
    have hP' := (N27_4Fin.path_line hk hru hF).1
    have h2 : ∀ᵐ c ∂chordal k (b.word k u θ), realPt (v-u) ∉ c.trace :=
      (ae_map_iff (PathMeasurable.aemeasurable_path hk.1 hu.1) (N15_3.measurableSet_mem_trace' _).compl).2 h1
    have h3 : HasLawOn b.law (fun h => completedTrace (fun t => Γ h t - u) (ζ h)) (chordal k (b.word k u θ)) := by
      refine ⟨measurable_fst.comp_aemeasurable hP'.1, ?_⟩
      rw [← N15_6.paired_fst hk.1 hu.1, ← hP'.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hP'.1]
      rfl
    rw [← h3.2] at h2
    exact ae_of_ae_map h3.1 h2
  have hoff' : ∀ᵐ h ∂b.law, v ≠ u → realPt (v-u) ∉ (completedTrace (fun t => Γ h t - u) (ζ h)).trace := by
    by_cases h : v = u
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · filter_upwards [hoff h] with g hg _ using hg
  filter_upwards [eA, eB, h52, hoff', N27_4Fin.ae_full hk hb hgff hu hF, N27_4Fin.ae_full hk hb hgff hv hG, N27_4Fin.ae_nice hk hb hgff hru hF,
    N27_4Fin.ae_nice hk hb hgff hrv hG, N5_2.ae_agree hk hb hgff hF hG] with h a1 a2 a3 a4 a5 a6 a7 a8 a9
  obtain ⟨b1, b2, b3⟩ := a5
  obtain ⟨c1, c2, -⟩ := a6
  have mv : ∀ {Γ : ℝ≥0 → ℂ}, IsProperCurve Γ → ∀ x : ℝ, IsProperCurve fun t => Γ t - x := fun {Γ} hΓ x => by
    refine ⟨hΓ.1.sub continuous_const, fun s t hst => hΓ.2.1 (sub_left_injective hst), fun t => by simpa using hΓ.2.2.1 t, ?_⟩
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖(x:ℂ)‖) hΓ.2.2.2)
    simpa [sub_eq_add_neg] using norm_sub_norm_le (Γ t) (x:ℂ)
  obtain ⟨τ, hL⟩ := exists_lin (mv b2 u) (by simp [a7.zero])
  obtain ⟨σ, hM⟩ := exists_lin (mv c2 u) (by simp [a8.zero])
  have eA' : (b.line k u θ h).map (translate (-u)) = completedTrace (fun t => Γ h t - u) ⊤ := by
    rw [a1, N5_2.map_translate_ct a7.reg u, b1]
  have eB' : (b.line k v θ h).map (translate (-u)) = completedTrace (fun t => Δ h t - u) ⊤ := by
    rw [a2, N5_2.map_translate_ct a8.reg u, c1]
  have h0 : ∀ {A : Curve} {Γ : ℝ≥0 → ℂ} {τ : ℝ → ℝ≥0}, Lin A Γ τ → A.run 0 = pt (Γ 0) := fun {A Γ τ} H => by
    obtain ⟨w, hw, hw0⟩ := H.surj 0
    have h1 : w = 0 := le_antisymm ((H.mono.le_iff_le hw ⟨le_rfl, one_pos⟩).1 (hw0 ▸ zero_le)) hw.1
    rw [H.run 0 ⟨le_rfl, one_pos⟩, ← hw0, h1]
  rw [b1] at a4 b3
  rw [← eA'] at a4 b3 hL
  rw [← eB'] at hM
  have hup : ((b.line k v θ h).map (translate (-u))).trace ⊆ closure half := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hw.2.lt_or_eq with h1 | rfl
    · rw [hM.run w ⟨hw.1, h1⟩]
      exact N4_5.pt_mem_closure_half (by simpa using c2.2.2.1 (σ w))
    · rw [hM.last]; exact N5_2Fin.ray_closure_half .right (N5_2Fin.pole_closure .right)
  refine ⟨b3, a4, ?_, hup, hM.simple, hM.last, fun p hp hl hx => ?_, fun s hs r hr e => ?_⟩
  · rw [h0 hM, a8.zero]; simp [realPt]
  · obtain ⟨s, t, hs1, hs2, ht, -, hc⟩ := a3 p ⟨hp, hl, hx, fun s x _ _ => hv.2 s |x| (abs_nonneg x)⟩
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨hp.1.trans hs1.le, (hs2.trans hl).le⟩
    have h1 : ((b.line k u θ h).map (translate (-u))).run s = ((b.line k v θ h).map (translate (-u))).run t := by
      rcases lk_of_comparable hs ⟨ht.1.le, ht.2.le⟩ hc with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> exact h1.bot
    exact ⟨t, ⟨ht.1.le, ht.2⟩, h1 ▸ ⟨s, hs, rfl⟩⟩
  · refine hL.tails hM hs hr ?_
    have e1 : Γ h (τ s) = Δ h (σ r) := by
      have := e; rw [hL.run s hs, hM.run r hr] at this
      exact sub_left_injective (OnePoint.coe_injective this)
    have h1 := a9 (τ s) (σ r) (by simp [b1]) (by simp [c1]) e1
    rw [b1, c1] at h1
    obtain ⟨a, c, g1, g2, g3, g4, g5, e, he⟩ := h1
    exact ⟨a, c, g1, g2, g3, g4, g5, e, fun t => congrArg (· - (u:ℂ)) (he t)⟩

end IGBlueprint.Lib.N62_6Fin
