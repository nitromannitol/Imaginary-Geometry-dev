import IGBlueprint.Lib.N27_5FinCon
import IGBlueprint.Lib.N43_1FinNew

/-!
# Node 27.5: from represented stretches to short helpers

`follow_of_arc`: equal simple arcs follow each other on the whole interval. `rep_arc`: a represented arc is, after a
first piece in the open set, a new stretch of its code. `helpGeo`: a fresh arc whose stretches are represented by
curves which are helped by the list `f` has short helpers in `f`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.N43_1Fin (RepF New ex ex_coe ex_partOf run_ex ofRaw_part exists_phr clock_pos_of_rep
  trace_arc image_phr)

local notation "I" => unitInterval

/-- Equal simple arcs follow each other on the whole interval. -/
theorem follow_of_arc {α β : ℝ → ℂ} {s u t v : ℝ} (hs : s < u) (ht : t < v) (ca : ContinuousOn α (Icc s u))
    (cb : ContinuousOn β (Icc t v)) (ia : InjOn α (Icc s u)) (ib : InjOn β (Icc t v))
    (h : arc α s u = arc β t v) : N27_3Fin.Follow α β s u t v :=
  N27_3Fin.follow_of_piece (a := ⟨univ, α, fun _ _ => 0, 0⟩) (b := ⟨univ, β, fun _ _ => 0, 0⟩) hs ht ca cb ia ib h

/-- **A represented arc is, after a first piece in the open set, a new stretch of its code.** -/
theorem rep_arc {α : ℝ → ℂ} {r v : ℝ} (hrv : r < v) (ca : ContinuousOn α (Icc r v)) {O : Set ℂ} {e : Curve}
    (h : RepF (pt '' O) (arc α r v) e) : ∃ r₁ ∈ Ioo r v, α r₁ ∈ O ∧ ∃ t t', 0 < t ∧ t < t' ∧ t' ≤ 1 ∧
      New e.rep t t' ∧ e.part t t' = arc α r₁ v := by
  rw [arc_eq hrv.le ca] at h
  set p := N27_3Fin.arcRaw α r v hrv.le ca with hp
  obtain ⟨-, s, t, t', hW, hN⟩ := h
  have hL : 0 < Curve.clock p 1 := clock_pos_of_rep hW.ne0
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨s₀, hs₀, rfl⟩ := exists_phr hL zero_le_one
    (show s ∈ Icc (phr p 0) (phr p 1) by rw [phr_zero hL, phr_one hL]; exact hW.hs)
  have h0 : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h => hW.ne0 (by rw [← h, phr_zero hL])
  have h1 : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h => hW.ne1 (by rw [h, phr_one hL])
  have hex : ∀ x ∈ I, ex p x = pt (α (r + (v - r) * x)) := fun x hx => by
    rw [show ex p x = ex p ((⟨x, hx⟩ : I) : ℝ) from rfl, ex_coe]; rfl
  refine ⟨r + (v - r) * s₀, ⟨by nlinarith, by nlinarith⟩, ?_, t, t', ?_, hW.lt, hW.ht'.2, hN, ?_⟩
  · have h2 := hW.inO
    rw [← phr_zero hL, image_phr hL hs₀.1] at h2
    have h3 := h2 ⟨s₀, ⟨hs₀.1, le_rfl⟩, rfl⟩
    rw [hex s₀ hs₀] at h3
    exact OnePoint.coe_injective.mem_set_image.1 h3
  · exact lt_of_le_of_ne hW.ht.1 fun h => hW.ne0' (by rw [← h])
  · have h2 := hW.eq
    nth_rewrite 1 [← phr_one hL] at h2
    rw [ofRaw_part hL hs₀ h1I hs₀.2] at h2
    rw [part_eq_partOf, ← h2]
    refine (N17_2Chart.ofFun_eq fun x => ?_).symm
    rw [← ex_coe, ex_partOf p x.2, hex _ ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩]
    congr 2; ring

/-- **From represented stretches to short helpers.** -/
theorem helpGeo : HelpGeo := by
  intro a f α β pa pf H r u v hr hv hru huv hf O hO
  have hrv := hru.trans huv
  have ia : InjOn a.pos (Icc r v) := injOn_fresh hf
  have hrI : r ∈ a.I := hf.2.1 ⟨le_rfl, hrv.le⟩
  have hvI : v ∈ a.I := hf.2.1 ⟨hrv.le, le_rfl⟩
  have ca : ContinuousOn a.pos (Icc r v) := pa.contIcc hrI hvI
  obtain ⟨O₁, hO₁O, hO₁, hrO₁⟩ := _root_.mem_nhds_iff.1 hO
  -- the first piece ends before `u`
  have hK : IsClosed (a.pos '' Icc u v) :=
    (isCompact_Icc.image_of_continuousOn (ca.mono (Icc_subset_Icc hru.le le_rfl))).isClosed
  have hrO₂ : a.pos r ∈ O₁ \ a.pos '' Icc u v := ⟨hrO₁, by
    rintro ⟨y, hy, h⟩
    exact absurd (ia ⟨hru.le.trans hy.1, hy.2⟩ ⟨le_rfl, hrv.le⟩ h) (hru.trans_le hy.1).ne'⟩
  obtain ⟨e, hRe, hH⟩ := H r v hr hv hf _ (hO₁.sdiff hK) hrO₂
  obtain ⟨r₁, hr₁, hr₁O, t, t', ht, htt, ht1, hN, hpart⟩ := rep_arc hrv ca hRe
  have hr₁u : r₁ < u := by
    by_contra h
    exact hr₁O.2 ⟨r₁, ⟨not_lt.1 h, hr₁.2.le⟩, rfl⟩
  have hr₁I : r₁ ∈ a.I := hf.2.1 ⟨hr₁.1.le, hr₁.2.le⟩
  obtain ⟨r₃, ⟨hr₃O, hr₃u⟩, hr₃⟩ : ∃ r₃, (a.pos r₃ ∈ O₁ ∧ r₃ < u) ∧ r₁ < r₃ := by
    have h1 : ∀ᶠ y in 𝓝[>] r₁, a.pos y ∈ O₁ ∧ y < u := nhdsWithin_le_nhds
      (((Path.contAt pa hr₁I).eventually (hO₁.mem_nhds hr₁O.1)).and (eventually_lt_nhds hr₁u))
    exact (h1.and self_mem_nhdsWithin).exists
  have hsub₁ : Icc r₁ v ⊆ Icc r v := Icc_subset_Icc hr₁.1.le le_rfl
  -- the curve `e` on `[t, t']` in the plane
  set b : ℝ → ℂ := fun y => value (e.run y) with hb
  have hval : ∀ y ∈ Icc t t', e.run y = pt (b y) := fun y hy => by
    have h1 : e.run y ∈ (e.part t t').trace := by
      rw [part_eq_partOf, N15_3G1Cut.trace_ofRaw]
      have h2 : (y - t) / (t' - t) ∈ I := ⟨div_nonneg (by linarith [hy.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hy.2])⟩
      refine ⟨⟨_, h2⟩, ?_⟩
      rw [← ex_coe, ex_partOf _ h2, run_ex, mul_div_cancel₀ _ (by linarith : t' - t ≠ 0)]
      congr 1; ring
    rw [hpart, trace_arc hr₁.2.le (ca.mono hsub₁)] at h1
    obtain ⟨z, -, hz⟩ := h1
    show e.run y = pt (value (e.run y))
    rw [← hz]; rfl
  have cb : ContinuousOn b (Icc t t') := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run e).continuousOn (s := Icc t t')).congr fun y hy => (hval y hy).symm
  have ib : InjOn b (Icc t t') := fun x hx y hy h => hN.1 hx hy (by
    rw [← run_ex, ← run_ex, hval x hx, hval y hy, h])
  have harc : ∀ s ∈ Ico t t', e.part s t' = arc b s t' := fun s hs => N17_2Chart.ofFun_congr fun x =>
    hval _ ⟨by nlinarith [x.2.1, hs.1, hs.2], by nlinarith [x.2.2, hs.2]⟩
  obtain ⟨τ, τc, τm, τ0, τ1, τp⟩ := follow_of_arc hr₁.2 htt (ca.mono hsub₁) cb (ia.mono hsub₁) ib
    (hpart.symm.trans (harc t ⟨le_rfl, htt⟩))
  have m₁ : r₁ ∈ Icc r₁ v := ⟨le_rfl, hr₁.2.le⟩
  have m₃ : r₃ ∈ Icc r₁ v := ⟨hr₃.le, (hr₃u.trans huv).le⟩
  have mu : u ∈ Icc r₁ v := ⟨hr₁u.le, huv.le⟩
  have mv : v ∈ Icc r₁ v := ⟨hr₁.2.le, le_rfl⟩
  have hτ : ∀ y ∈ Icc r₁ v, τ y ∈ Icc t t' := fun y hy =>
    ⟨τ0 ▸ τm.monotoneOn m₁ hy hy.1, τ1 ▸ τm.monotoneOn hy mv hy.2⟩
  have ht₃ : t < τ r₃ := τ0 ▸ τm m₁ m₃ hr₃
  have ht₃' : τ r₃ < t' := τ1 ▸ τm m₃ mv (hr₃u.trans huv)
  have hN₃ : New e.rep (τ r₃) t' := by
    refine ⟨hN.1.mono (Icc_subset_Icc ht₃.le le_rfl), disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hy' : y ∈ Icc t t' := ⟨ht₃.le.trans hy.1, hy.2⟩
    rcases lt_or_ge x t with h1 | h1
    · exact disjoint_left.1 hN.2 ⟨x, ⟨hx.1, h1⟩, rfl⟩ ⟨y, hy', hxy⟩
    · exact absurd (hN.1 hy' ⟨h1, (hx.2.trans ht₃').le⟩ hxy) (hx.2.trans_le hy.1).ne'
  have h0 : a.I ∩ Iic r₁ ⊆ (a.I ∩ Iic r₃) \ Ioi r₁ := fun y hy =>
    ⟨⟨hy.1, le_trans hy.2 hr₃.le⟩, fun h => lt_irrefl r₁ (lt_of_lt_of_le h hy.2)⟩
  have hr₃e : a.pos r₃ ∉ a.earlier r₁ := fun h =>
    (hf.2.2 r₃ (hsub₁ m₃)).2.2 (Ioi r₁) (Ioi_mem_nhds hr₃) (closure_mono (image_mono h0) h)
  have hm₃ : e.run (τ r₃) ∈ pt '' (O₁ \ a.earlier r₁) := by
    rw [hval _ (hτ _ m₃), τp _ m₃]
    exact ⟨_, ⟨hr₃O, hr₃e⟩, rfl⟩
  obtain ⟨i, s, hs, α₁, β₁, hfi, hp, hE, hD⟩ := hH (τ r₃) t' (ht.trans ht₃) ht₃' ht1 hN₃ (τ u)
    (τm m₃ mu hr₃u) (τ1 ▸ τm mu mv huv) (O₁ \ a.earlier r₁) (hO₁.sdiff isClosed_earlier) hm₃
  -- the time of the receiver
  obtain ⟨s', hs', rfl⟩ := intermediate_value_Icc hr₃u.le (τc.mono (Icc_subset_Icc hr₃.le huv.le))
    (Ioo_subset_Icc_self hs)
  have ms : s' ∈ Icc r₁ v := ⟨hr₃.le.trans hs'.1, hs'.2.trans huv.le⟩
  have hsu : s' < u := (τm.lt_iff_lt ms mu).1 hs.2
  have hsv := hsu.trans huv
  have hsub' : Icc s' v ⊆ Icc r₁ v := Icc_subset_Icc ms.1 le_rfl
  have e1 : arc a.pos s' v = e.part (τ s') t' := by
    rw [harc _ ⟨(hτ _ ms).1, τ1 ▸ τm ms mv hsv⟩, ← τ1]
    exact arc_of_fol hsv (ca.mono (hsub'.trans hsub₁)) (cb.mono (Icc_subset_Icc (hτ _ ms).1 τ1.le))
      ⟨τc.mono hsub', τm.mono hsub', fun y hy => τp y (hsub' hy)⟩
  obtain ⟨σ, σc, σm, rfl, rfl, σp⟩ := follow_of_arc hsv hfi.1 (ca.mono (hsub'.trans hsub₁))
    ((pf i).contIcc (hfi.2.1 ⟨le_rfl, hfi.1.le⟩) (hfi.2.1 ⟨hfi.1.le, le_rfl⟩)) (ia.mono (hsub'.trans hsub₁))
    (injOn_fresh hfi) (e1.trans hp)
  refine ⟨i, s', ⟨hr₁.1.trans_le ms.1, hsu⟩, σ, ⟨σc, σm, σp⟩, fun z hz => hO₁O (hE hz).1, hfi, ?_⟩
  rw [earlier_union pa hr₁I hvI hr₁.2.le]
  refine disjoint_union_right.2 ⟨disjoint_left.2 ?_, disjoint_left.2 ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ h
    exact (hE (subset_closure ⟨y, ⟨hy.1, mem_Iic.2 (le_of_lt (mem_Iio.1 hy.2))⟩, rfl⟩)).2 h
  · rintro _ hz ⟨y, hy, rfl⟩
    refine disjoint_left.1 hD ⟨_, hz, rfl⟩ ⟨τ y, ⟨ht.le.trans (hτ y hy).1, (hτ y hy).2⟩, ?_⟩
    rw [hval _ (hτ y hy), τp y hy]

end IGBlueprint.Lib.N27_5Fin
