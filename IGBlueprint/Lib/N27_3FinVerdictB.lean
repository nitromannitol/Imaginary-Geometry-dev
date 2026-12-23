import IGBlueprint.Lib.N27_3FinVerdict

/-!
# Node 27.3: the verdict at a contact from the reference pair in the chart, conclusion

`verdict_of_ref`: the outcome `Ref` for the two readings in one chart gives the verdict for the two
passages.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

variable {φ : ℂ → ℂ} {ℓ : ℂ → ℂ → ℝ} {a b : Passage} {α β : ℝ → ℂ} {A B : ℝ → ℝ → ℝ}
  {na nb : ℤ} {s₀ s s₁ t₀ t t₁ k : ℝ} {e : Side}

theorem period_eq_chi (k : ℝ) : period k = fullTurn * chi k := rfl

/-- A common continuation with equal heights is a matched outgoing piece. -/
theorem matchedOut_of_follow (hφ : IsChart φ ℓ) (ha : View φ ℓ a α A na s₀ s₁)
    (hb : View φ ℓ b β B nb t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (h : Arrive α β s₀ s t₀ t e) {f : Flattening} (hf : f.straight a s) (hfs : f.fromSide e b t)
    (hD : b.offset - a.offset + ((nb - na : ℤ) : ℝ) * period k = 0) {u v : ℝ}
    (hu : u ∈ Ioc s s₁) (hv : v ∈ Ioc t t₁) (hF : Follow α β s u t v) :
    a.matchedOut b k s t := by
  have hsu : Icc s u ⊆ Ioc s₀ s₁ := fun r hr => ⟨hs.1.trans_le hr.1, hr.2.trans hu.2⟩
  have htv : Icc t v ⊆ Ioc t₀ t₁ := fun r hr => ⟨ht.1.trans_le hr.1, hr.2.trans hv.2⟩
  have hF' := follow_passage ha hb hsu htv hF
  refine ⟨u, ha.sub (hsu ⟨hu.1.le, le_rfl⟩), v, hb.sub (htv ⟨hv.1.le, le_rfl⟩), hu.1, hv.1,
    piece_of_follow hu.1 ((ha.posCont hφ).mono hsu) ((hb.posCont hφ).mono htv) hF', ?_⟩
  obtain ⟨σ, hσc, hσm, hσs, hσu, hσ⟩ := hF
  have hag := secants_agree hφ ha hb hs ht h hf hfs hu hv hσc hσm hσs hσu hσ
  have hσt : ∀ y ∈ Icc s u, σ y ∈ Icc t v := fun y hy => by
    have := Follow.maps hσm hy
    rwa [hσs, hσu] at this
  have hinv : ∀ x ∈ Icc s u, ∀ y ∈ Icc t v, a.pos x = b.pos y → y = σ x := by
    intro x hx y hy hxy
    rw [ha.pos x (hsu hx), hb.pos y (htv hy)] at hxy
    have h1 := hφ.inj (ha.up x (hsu hx)) (hb.up y (htv hy)) hxy
    rw [← hσ x hx] at h1
    exact (hb.inj (Ioc_subset_Icc_self (htv (hσt x hx))) (Ioc_subset_Icc_self (htv hy)) h1).symm
  intro x hx y hy _
  refine Eventually.of_forall fun z h1 h2 h3 h4 h5 h6 h7 h8 => ?_
  have e1 := hinv _ h1 _ h2 h7
  have e2 := hinv _ h3 _ h4 h8
  rw [ha.arg _ (hsu h1) _ (hsu h3) h5, hb.arg _ (htv h2) _ (htv h4) h6, hag _ h1 _ h3 h5, e1, e2,
    hσ _ h1, hσ _ h3]
  rw [period_eq_chi] at hD
  push_cast at hD
  linear_combination (-1 : ℝ) * hD

/-- **The verdict from the reference pair in one chart.** -/
theorem verdict_of_ref (hφ : IsChart φ ℓ) (ha : View φ ℓ a α A na s₀ s₁)
    (hb : View φ ℓ b β B nb t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (hta : Tidy a)
    (htb : Tidy b) (h : Arrive α β s₀ s t₀ t e) {f : Flattening} (hf : f.straight a s)
    (hfs : ∀ᶠ v in 𝓝[<] t, 0 < f.height e b v)
    (hR : Ref k α β s s₁ t t₁ e
      (e.sign * (b.offset - a.offset + ((nb - na : ℤ) : ℝ) * period k))) :
    Verdict a b k s t e (b.offset - a.offset + ((nb - na : ℤ) : ℝ) * period k) := by
  have hfs' : f.fromSide e b t := ⟨hfs.mono fun v hv => hv.le, hfs.frequently⟩
  have hs' : s ∈ Ioc s₀ s₁ := Ioo_subset_Ioc_self hs
  have ht' : t ∈ Ioc t₀ t₁ := Ioo_subset_Ioc_self ht
  have hβ : Tendsto β (𝓝 t) (𝓝 (α s)) := by
    rw [h.meet]
    exact hb.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hpos : ∀ᶠ v in 𝓝 t, b.pos v = φ (β v) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv using hb.pos v (Ioo_subset_Ioc_self hv)
  have hsides : ∀ F : Flattening, PairLift univ F.F F.L → (∃ d, Straight F.F α s d) →
      ∀ᶠ v in 𝓝 t, (0 < (F.F (β v)).im ↔ 0 < (f.F (b.pos v)).im) ∧
        ((F.F (β v)).im < 0 ↔ (f.F (b.pos v)).im < 0) := by
    rintro F hF ⟨d, hd⟩
    filter_upwards [hβ (View.side_iff hφ ha hs hf hF hd), hpos] with v h1 h2
    rw [h2]; exact h1
  refine ⟨fun f' hf' hfs' d => View.gap_iff hφ ha hb hs ht h hf' hfs' d, hR.low, hR.high,
    ⟨nb - na, rfl⟩, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hno, F, hF, hd, hfr⟩ := hR.neg hx
    refine ⟨noCommon_of_noShare hφ ha hb hs ht hta htb hno, f, hf, ?_⟩
    refine (hfr.and_eventually ((hsides F hF hd).filter_mono nhdsWithin_le_nhds)).mono ?_
    rintro v ⟨h1, h2, h3⟩
    rw [height_opp]
    unfold Flattening.height
    cases e with
    | left => rw [sign_left] at h1 ⊢; have := h3.1 (by linarith); linarith
    | right => rw [sign_right] at h1 ⊢; have := h2.1 (by linarith); linarith
  · obtain ⟨u, hu, v, hv, hF⟩ := hR.zero hx
    have hD := (mul_eq_zero.1 hx).resolve_left (sign_ne e)
    refine ⟨matchedOut_of_follow hφ ha hb hs ht h hf hfs' hD hu hv hF, fun ε hε => ?_⟩
    obtain ⟨u', hu', v', hv', hu'u, hv'v, σ, hσc, hσm, hσs, hσu, hσ⟩ := hF.initial hu.1 hε
    filter_upwards [Ioo_mem_nhdsGT hv'.1] with w hw
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hu'.1.le hσc
      (show w ∈ Icc (σ s) (σ u') by rw [hσs, hσu]; exact ⟨hw.1.le, hw.2.le⟩)
    refine ⟨y, ⟨by linarith [hy.1], by linarith [hy.2, hu'.2]⟩, ?_⟩
    rw [ha.pos y ⟨hs.1.trans_le hy.1, hy.2.trans (hu'u.trans hu.2)⟩,
      hb.pos _ ⟨ht.1.trans hw.1, hw.2.le.trans (hv'v.trans hv.2)⟩, hσ y hy]
  · obtain ⟨hno, F, hF, hd, hon⟩ := hR.pos hx
    refine ⟨⟨⟨ha.localArc hφ hs, hb.localArc hφ ht, ?_⟩, f, hf, ?_⟩,
      noCommon_of_noShare hφ ha hb hs ht hta htb hno⟩
    · rw [ha.pos s hs', hb.pos t ht', h.meet]
    · filter_upwards [hon, hsides F hF hd] with v h1 h2
      unfold Flattening.height
      cases e with
      | left =>
        rw [sign_left] at h1 ⊢
        by_contra! h3
        have := h2.2.2 (by linarith)
        linarith
      | right =>
        rw [sign_right] at h1 ⊢
        by_contra! h3
        have := h2.1.2 (by linarith)
        linarith

end IGBlueprint.Lib.N27_3Fin
