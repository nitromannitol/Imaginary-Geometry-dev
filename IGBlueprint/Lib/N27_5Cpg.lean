import IGBlueprint.Lib.N27_5FinConE
import IGBlueprint.Lib.N27_5Hlp
import IGBlueprint.Lib.N27_5Fam

/-!
# Node 27.5: helpers of a conical arc from its hits

`help_at`: the statement `HelpGeo` for one fresh interval. `conicPathG_of`: short helpers of a ray of an arbitrary
seed in a disc, from the representations of its arcs between rational times (`ConicHitsQ`) and the helpers of the
sampled curves (`famHelped`), which are moved to the fibres of the kernel of the family given the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.N43_1Fin (RepF New ex ex_coe ex_partOf run_ex trace_arc RatIx ratW ratW_basis)

local notation "I" => unitInterval

/-- **Short helpers on one fresh interval** (the proof of `helpGeo`, for one interval). -/
theorem help_at {a : Passage} {f : ℕ → Passage} (pa : IsPath a) (pf : ∀ i, IsPath (f i)) {r u v : ℝ}
    (hru : r < u) (huv : u < v) (hf : a.freshInterval r v)
    (H : ∀ O : Set ℂ, IsOpen O → a.pos r ∈ O → ∃ e, RepF (pt '' O) (arc a.pos r v) e ∧ HelpedC f e)
    {O : Set ℂ} (hO : O ∈ 𝓝 (a.pos r)) : ∃ i, ∃ s ∈ Ioo r u, ∃ σ,
      Foll a (f i) s v σ ∧ (f i).earlier (σ s) ⊆ O ∧ (f i).freshInterval (σ s) (σ v) ∧
        Disjoint ((f i).pos '' ((f i).I ∩ Iio (σ s))) (a.earlier v) := by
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
  obtain ⟨e, hRe, hH⟩ := H _ (hO₁.sdiff hK) hrO₂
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

/-- **Short helpers of a conical arc in a disc, from its hits.** -/
theorem conicPathG_of {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hC : ConicHitsQ k) : ConicPathG k := by
  intro Ω _ P b p θ h γ O l V Λ z φ κ hP hO hΛ hd hOV hac hκm hκ m hm
  have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := id hO
  have hk4 : p.q < 4 := a2 ▸ hk.2
  have fa := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 a1 hk4 a3 a5
  have hRm : Measurable fun e : Std V => restrictField O e.1 :=
    (N25_2.measurable_restrictField hOV).comp measurable_fst
  have hFA : AEMeasurable (fun x => l.field O p (h x)) P :=
    ((N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField a6)).comp_aemeasurable a4.1
  -- the sampled curves are helped, in almost every fibre
  have hH : ∀ᵐ s ∂Λ, ∀ (i : RatIx (points V)) (j : ℕ), z j ∈ points (ratW (points V) i).1 →
      ∀ᵐ e ∂cl (.flow k 0 0) (z j) (φ * (Seed.flow k 0 0).σ) (ratW (points V) i).1 (ratW (points V) i).2
        (restrictField (ratW (points V) i).2 s.1),
        HelpedC (fun i => Passage.ray V (z i) (raysOf s i) k φ) e := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hj : z j ∈ points (ratW (points V) i).1
    · exact (famHelped hk hS hΛ hd _ ((ratW_basis (points V)).pair i) j hj).mono fun _ h1 _ => h1
    · exact ae_of_all _ fun _ h1 => absurd h1 hj
  have h1 := ae_fiber_eq hFA hRm hac hκ
  have h2 := ae_fiber hFA hRm hac hκ (hH.and (ae_fine_all hΛ))
  have h3 := hC P b p θ h γ O l hP hO V z (ratW (points V)) hOV hd (ratW_basis _) m φ hm
  filter_upwards [h1, h2, h3, fa] with x x1 x2 x3 x4
  filter_upwards [x1, x2] with e y1 y2
  intro c ρ hcρ α β a hαβ hI hsub hmk r u v hr hv hru huv hf N hN
  have pa : IsPath a := x4.isPath
  have hrv := hru.trans huv
  -- rational times
  obtain ⟨p', q', -, hpv, hvq, hqβ, hfq⟩ := exists_freshInterval pa (hf.2.2 v ⟨hrv.le, le_rfl⟩) hrv hv
  obtain ⟨v', hv1, hv2⟩ := exists_rat_btwn hvq
  have hrI : r ∈ a.I := hf.2.1 ⟨le_rfl, hrv.le⟩
  have hev : ∀ᶠ y in 𝓝[>] r, a.pos y ∈ interior N := nhdsWithin_le_nhds
    ((Path.contAt pa hrI).eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hN)))
  obtain ⟨u₁, hu₁, hu₁N⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨r', hr1, hr2⟩ := exists_rat_btwn (lt_min hru hu₁)
  have hr'u : (r' : ℝ) < u := hr2.trans_le (min_le_left _ _)
  have hr'N : a.pos r' ∈ interior N := hu₁N ⟨hr1, hr2.trans_le (min_le_right _ _)⟩
  have hsub' : Icc (r' : ℝ) v' ⊆ Icc α β := Icc_subset_Icc (hr.trans hr1).le (hv2.trans hqβ).le
  have hf' : a.freshInterval r' v' := ⟨(hr'u.trans huv).trans hv1, hsub'.trans hI, fun y hy => by
    rcases le_total y v with h4 | h4
    · exact hf.2.2 y ⟨hr1.le.trans hy.1, h4⟩
    · exact hfq.2.2 y ⟨hpv.le.trans h4, hy.2.trans hv2.le⟩⟩
  have H : ∀ O' : Set ℂ, IsOpen O' → a.pos r' ∈ O' → ∃ e', RepF (pt '' O') (arc a.pos r' v') e' ∧
      HelpedC (fun i => Passage.ray V (z i) (raysOf e i) k φ) e' := by
    intro O' hO' hrO'
    obtain ⟨j, i, b1, b2, b3⟩ := x3 c ρ hcρ α β hαβ hI hsub hmk r' v' (hr.trans hr1) (hv2.trans hqβ) hf' O'
      (Metric.ball c ρ) hO' Metric.isOpen_ball hrO' ((image_mono hsub').trans hsub) subset_rfl
    have hle : (ratW (points V) i).2 ≤ O := fun w hw => hcρ (b2 (subset_closure hw))
    have e1 : restrictField (ratW (points V) i).2 (l.field O p (h x)) =
        restrictField (ratW (points V) i).2 e.1 := by
      rw [← y1]; exact restrict_restrict hle hOV _
    rw [e1] at b3
    by_contra! hcon
    exact b3 ((y2.1 i j b1).mono fun e' h4 h5 => hcon e' h5 h4)
  obtain ⟨i, s, hs, σ, g1, g2, g3, g4⟩ := help_at pa (fun i => (y2.2 i).isPath) hr'u (huv.trans hv1) hf' H
    (isOpen_interior.mem_nhds hr'N)
  have hsv : s < v := hs.2.trans huv
  have hvm : v ∈ Icc s v' := ⟨hsv.le, hv1.le⟩
  exact ⟨i, s, ⟨hr1.trans hs.1, hs.2⟩, σ, g1.sub le_rfl hv1.le, g2.trans interior_subset,
    fresh_sub g3 le_rfl (g1.mono ⟨le_rfl, hsv.le.trans hv1.le⟩ hvm hsv)
      (g1.mono.monotoneOn hvm ⟨hsv.le.trans hv1.le, le_rfl⟩ hv1.le), g4.mono_right (earlier_mono hv1.le)⟩

end IGBlueprint.Lib.N27_5Fin
