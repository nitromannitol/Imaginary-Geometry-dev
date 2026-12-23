import IGBlueprint.Lib.N50_2FinEfo
import IGBlueprint.Lib.N50_2FinEob

/-!
# Node 50.2, `TailStep`: a common cut of the lifted paths

`X` is the lift of the path to `u`, `X' n` the lift for the label `v n`. If the late lifts do not come back from the small size `2 κ n` to the size `δ n`
(`NoRet`), and infinitely many of them have a cut in one window, then `X` has a cut near its end, and it is a cut of all late lifts (`common_cut`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_5Fin
open IGBlueprint.Lib.N59_2Fin (ex)

variable {u v : ℂ} {η κ δ : ℝ} {X X' : Curve}

/-- The time `t` cuts the curve. -/
def IsCut (X : Curve) (t : ℝ) : Prop := Disjoint (X.run '' Ico 0 t) (X.run '' Ioc t 1)

theorem isCut_iff {t : ℝ} : IsCut X t ↔ ∀ a ∈ Ico 0 t, ∀ b ∈ Ioc t 1, X.run a ≠ X.run b := by
  unfold IsCut; rw [disjoint_left]
  constructor
  · intro h a ha b hb e; exact h ⟨a, ha, rfl⟩ ⟨b, hb, e.symm⟩
  · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩; exact h a ha b hb e.symm

/-- After the size `κ` the curve stays below the size `δ`. -/
def NoRet (κ δ : ℝ) (X : Curve) : Prop := ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc a 1, siz (X.run a) ≤ κ → siz (X.run b) < δ

/-- The first time of the size `κ`. -/
theorem first_small (h : Up u X) (hκ : 0 < κ) (h1 : κ < 1) : ∃ t ∈ Ioo (0 : ℝ) 1, (∀ s ∈ Icc 0 t, X.run s ∈ Reg κ) ∧ siz (X.run t) = κ := by
  obtain ⟨t₁, ht₁, h2⟩ := h.small hκ
  have hs : ∀ s ∈ Icc 0 t₁, s ∈ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt ht₁.2⟩
  have hc : ContinuousOn (fun s => ‖ex (X.run s)‖) (Icc 0 t₁) := fun s hs' => (h.siz_cont (hs s hs')).continuousWithinAt
  set S := {s ∈ Icc 0 t₁ | ‖ex (X.run s)‖ ≤ κ} with hS
  have hcl : IsClosed S := by
    have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := κ)); exact this
  have hne : S.Nonempty := ⟨t₁, ⟨ht₁.1.le, le_rfl⟩, by rw [← siz_eq (h.ne (hs t₁ ⟨ht₁.1.le, le_rfl⟩))]; exact h2 t₁ ⟨le_rfl, ht₁.2.le⟩⟩
  obtain ⟨t, ht, hle⟩ := (isCompact_Icc.of_isClosed_subset hcl fun _ hx => hx.1).exists_isLeast hne
  have h0 : ‖ex (X.run 0)‖ = 1 := by rw [show X.run 0 = pole from h.start, N59_2Fin.ex_pole, norm_one]
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 fun e => by
    have := ht.2; rw [← e, h0] at this; linarith
  have hge : ∀ s ∈ Ico 0 t, κ < ‖ex (X.run s)‖ := fun s hs' => by
    by_contra hn; exact absurd (hle ⟨⟨hs'.1, hs'.2.le.trans ht.1.2⟩, not_lt.1 hn⟩) (not_le.2 hs'.2)
  have hgt : κ ≤ ‖ex (X.run t)‖ := by
    have h3 : t ∈ closure (Ico 0 t) := by rw [closure_Ico ht0.ne]; exact ⟨ht0.le, le_rfl⟩
    have h4 : ContinuousWithinAt (fun s => ‖ex (X.run s)‖) (Ico 0 t) t := (h.siz_cont (hs t ht.1)).continuousWithinAt
    have : (𝓝[Ico 0 t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h3
    exact ge_of_tendsto h4 (eventually_mem_nhdsWithin.mono fun s hs' => (hge s hs').le)
  have htI := hs t ht.1
  refine ⟨t, ⟨ht0, htI.2⟩, fun s hs' => ?_, ?_⟩
  · have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs'.1, hs'.2.trans_lt htI.2⟩
    refine ⟨h.mem ⟨hsI.1, hsI.2.le⟩, h.ne hsI, ?_⟩
    rcases hs'.2.eq_or_lt with rfl | hlt
    · exact hgt
    · exact (hge s ⟨hs'.1, hlt⟩).le
  · rw [siz_eq (h.ne htI)]; exact le_antisymm ht.2 hgt

variable {r : ℝ → ℝ} {t t₀ : ℝ}

/-- **A cut goes over to the other path.** -/
theorem cut_push (hu : u ∈ H) (hv : v ∈ H) (hN : Near u v η) (hf : Fol (mv u v) X X' r 0 t) (hr0 : r 0 = 0) (hreg : ∀ s ∈ Icc 0 t, X.run s ∈ Reg η)
    (ht₀ : t₀ ∈ Icc 0 t) (hc : IsCut X t₀) (hs : ∀ s ∈ Icc 0 t₀, 2 * δ ≤ siz (X.run s)) (hl : ∀ s ∈ Icc (r t) 1, siz (X'.run s) < δ) :
    IsCut X' (r t₀) := by
  have h0t : 0 ≤ t := ht₀.1.trans ht₀.2
  have hinv : ∀ y ∈ Icc 0 (r t), ∃ s ∈ Icc 0 t, r s = y := fun y hy => by
    have := hf.image h0t; rw [hr0] at this; rw [← this] at hy; exact hy
  rw [isCut_iff] at hc ⊢
  intro x hx y hy e
  obtain ⟨a, ha, rfl⟩ := hinv x ⟨hx.1, hx.2.le.trans (hf.mono.monotoneOn ht₀ ⟨h0t, le_rfl⟩ ht₀.2)⟩
  have ha' := (hf.mono.lt_iff_lt ha ht₀).1 hx.2
  have h1 := (siz_mv hu hN (hreg a ha)).1
  rw [← hf.run a ha] at h1
  have h2 := hs a ⟨ha.1, ha'.le⟩
  rcases le_total (r t) y with h3 | h3
  · have := hl y ⟨h3, hy.2⟩
    rw [← e] at this; linarith
  · obtain ⟨b, hb, rfl⟩ := hinv y ⟨hx.1.trans (hx.2.trans hy.1).le, h3⟩
    rw [hf.run a ha, hf.run b hb] at e
    exact hc a ⟨ha.1, ha'⟩ b ⟨(hf.mono.lt_iff_lt ht₀ hb).1 hy.1, (hf.sub hb).2⟩ (mv_inj hu hv hN (hreg a ha) (hreg b hb) e)

theorem cut_pull (hf : Fol (mv u v) X X' r 0 t) (hr0 : r 0 = 0) (ht₀ : t₀ ∈ Icc 0 t) (hc : IsCut X' (r t₀)) (hs : ∀ s ∈ Icc 0 t₀, δ ≤ siz (X.run s))
    (hl : ∀ s ∈ Icc t 1, siz (X.run s) < δ) : IsCut X t₀ := by
  have h0t : 0 ≤ t := ht₀.1.trans ht₀.2
  rw [isCut_iff] at hc ⊢
  intro a ha b hb e
  rcases le_total t b with h3 | h3
  · have := hl b ⟨h3, hb.2⟩
    rw [← e] at this; exact absurd (hs a ⟨ha.1, ha.2.le⟩) (not_le.2 this)
  · have ha1 : a ∈ Icc 0 t := ⟨ha.1, ha.2.le.trans ht₀.2⟩
    have hb1 : b ∈ Icc 0 t := ⟨ht₀.1.trans hb.1.le, h3⟩
    refine hc (r a) ⟨by rw [← hr0]; exact hf.mono.monotoneOn ⟨le_rfl, h0t⟩ ha1 ha.1, hf.mono ha1 ht₀ ha.2⟩ (r b) ⟨hf.mono ht₀ hb1 hb.1, (hf.maps b hb1).2⟩ ?_
    rw [hf.run a ha1, hf.run b hb1, e]

/-- **A common cut of the late lifts.** -/
theorem common_cut {v : ℕ → ℂ} {X' : ℕ → Curve} {κ δ : ℕ → ℝ} (h : Up u X) (h' : ∀ n, Up (v n) (X' n))
    (hs : ∀ n, agreeToSplit half (pt u) (pt (v n)) (X.map (coverIn u)) ((X' n).map (coverIn (v n))))
    (hκ : ∀ n, 0 < κ n ∧ κ n < 1) (hκ0 : Tendsto κ atTop (𝓝 0)) (hδ0 : Tendsto δ atTop (𝓝 0)) (hN : ∀ᶠ n in atTop, Near u (v n) (κ n))
    (hR : ∀ᶠ n in atTop, NoRet (2 * κ n) (δ n) (X' n)) (hW : ∃ d > 0, ∃ᶠ n in atTop, Win d (1 / 16) (X' n)) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, IsCut X t₀ ∧ ∀ᶠ n in atTop, ∃ r : ℝ → ℝ, Fol (mv u (v n)) X (X' n) r 0 t₀ ∧ r 0 = 0 ∧ r t₀ < 1 ∧ 0 < r t₀ ∧
      IsCut (X' n) (r t₀) ∧ ∀ s ∈ Icc (r t₀) 1, siz ((X' n).run s) < 1 := by
  -- the comparison up to the size `κ n`
  have hF : ∀ᶠ n in atTop, ∃ t ∈ Ioo (0 : ℝ) 1, (∀ s ∈ Icc 0 t, X.run s ∈ Reg (κ n)) ∧ siz (X.run t) = κ n ∧
      ∃ r : ℝ → ℝ, Fol (mv u (v n)) X (X' n) r 0 t ∧ r 0 = 0 ∧ r t < 1 ∧ ∀ s ∈ Icc (r t) 1, siz ((X' n).run s) < δ n := by
    filter_upwards [hN, hR] with n n1 n2
    obtain ⟨t, ht, hreg, hsz⟩ := first_small h (hκ n).1 (hκ n).2
    obtain ⟨r, hf, hr0, hr1⟩ := follow_at h (h' n) (hs n) ht hreg n1
    have hm : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
    refine ⟨t, ht, hreg, hsz, r, hf, hr0, hr1, fun s hs => n2 (r t) (hf.maps t hm) s hs ?_⟩
    rw [hf.run t hm, ← hsz]; exact (siz_mv h.hu n1 (hreg t hm)).2
  -- a cut of `X`
  obtain ⟨d, hd, hW⟩ := hW
  obtain ⟨t₀, ht₀, hc, hsm⟩ : ∃ t₀ ∈ Ioo (0 : ℝ) 1, IsCut X t₀ ∧ ∀ s ∈ Icc t₀ 1, siz (X.run s) ≤ 1 / 8 := by
    -- a late time after which `X` is small
    obtain ⟨t₁, ht₁, hs₁⟩ := h.small (κ := d / 4) (by positivity)
    obtain ⟨η₁, hη₁, -, hr₁⟩ := h.reg (t := t₁) ⟨ht₁.1.le, ht₁.2⟩
    obtain ⟨t₂, ht₂, hs₂⟩ := h.small (κ := min (η₁ / 2) (1 / 8)) (by positivity)
    obtain ⟨η₂, hη₂, -, hr₂⟩ := h.reg (t := t₂) ⟨ht₂.1.le, ht₂.2⟩
    obtain ⟨n, ⟨τ, hτ, w1, w2, w3⟩, ⟨t, ht, hreg, hsz, r, hf, hr0, hr1, hl⟩, n1, n2, n3⟩ := (hW.and_eventually (hF.and (hN.and
      ((hκ0.eventually (gt_mem_nhds hη₂)).and (hδ0.eventually (gt_mem_nhds hd)))))).exists
    have hlt : t₂ < t := by
      by_contra hn
      have := ((reg_iff hη₂).1 (hr₂ t ⟨ht.1.le, not_lt.1 hn⟩)).2
      rw [hsz] at this; linarith
    have hτt : τ < r t := by
      by_contra hn
      have := hl τ ⟨not_lt.1 hn, hτ.2.le⟩; linarith
    obtain ⟨t₀, ht₀, rfl⟩ : τ ∈ r '' Icc 0 t := by rw [hf.image ht.1.le, hr0]; exact ⟨hτ.1.le, hτt.le⟩
    have h00 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun e => by
      have := hτ.1; rw [← e, hr0] at this; exact lt_irrefl _ this
    have back : ∀ s ∈ Icc 0 t, siz (X.run s) / 2 ≤ siz ((X' n).run (r s)) ∧ siz ((X' n).run (r s)) ≤ 2 * siz (X.run s) := fun s hs => by
      rw [hf.run s hs]; exact siz_mv h.hu n1 (hreg s hs)
    have h01 : t₀ ≤ t₁ := by
      by_contra hn
      have h1 := hs₁ t₀ ⟨(not_le.1 hn).le, ht₀.2.trans ht.2.le⟩
      have h2 := (back t₀ ht₀).2
      linarith
    refine ⟨t₀, ⟨h00, ht₀.2.trans_lt ht.2⟩, cut_pull (δ := η₁) hf hr0 ht₀ w1 (fun s hs => ((reg_iff hη₁).1 (hr₁ s ⟨hs.1, hs.2.trans h01⟩)).2)
      (fun s hs => ?_), fun s hs => ?_⟩
    · have := (hs₂ s ⟨hlt.le.trans hs.1, hs.2⟩).trans (min_le_left _ _); linarith
    · rcases le_total s t with h3 | h3
      · have hs' : s ∈ Icc 0 t := ⟨h00.le.trans hs.1, h3⟩
        have h4 := w2 (r s) ⟨hf.mono.monotoneOn ht₀ hs' hs.1, (hf.maps s hs').2⟩
        have := (back s hs').1; linarith
      · exact (hs₂ s ⟨hlt.le.trans h3, hs.2⟩).trans (min_le_right _ _)
  refine ⟨t₀, ht₀, hc, ?_⟩
  obtain ⟨η₀, hη₀, h01, hr₀⟩ := h.reg (t := t₀) ⟨ht₀.1.le, ht₀.2⟩
  filter_upwards [hF, hN, hκ0.eventually (gt_mem_nhds hη₀), hδ0.eventually (gt_mem_nhds (half_pos hη₀))] with n ⟨t, ht, hreg, hsz, r, hf, hr0, hr1, hl⟩ n1 n2 n3
  have hlt : t₀ < t := by
    by_contra hn
    have := ((reg_iff hη₀).1 (hr₀ t ⟨ht.1.le, not_lt.1 hn⟩)).2
    rw [hsz] at this; linarith
  have hm0 : t₀ ∈ Icc 0 t := ⟨ht₀.1.le, hlt.le⟩
  have hmt : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
  refine ⟨r, hf.mono' le_rfl hlt.le, hr0, (hf.mono hm0 hmt hlt).trans hr1, ?_, ?_, fun s hs => ?_⟩
  · have := hf.mono ⟨le_rfl, ht.1.le⟩ hm0 ht₀.1; rwa [hr0] at this
  · exact cut_push (δ := δ n) h.hu (h' n).hu n1 hf hr0 hreg hm0 hc (fun s hs => by
      have := ((reg_iff hη₀).1 (hr₀ s hs)).2; linarith) hl
  · rcases le_total (r t) s with h3 | h3
    · have := hl s ⟨h3, hs.2⟩; linarith
    · obtain ⟨b, hb, rfl⟩ : s ∈ r '' Icc 0 t := by rw [hf.image ht.1.le, hr0]; exact ⟨(by
        have := hf.mono.monotoneOn ⟨le_rfl, ht.1.le⟩ hm0 ht₀.1.le; rw [hr0] at this; exact this.trans hs.1), h3⟩
      have h4 := (hf.mono.le_iff_le hm0 hb).1 hs.1
      have h5 := hsm b ⟨h4, hb.2.trans ht.2.le⟩
      have h6 := (siz_mv h.hu n1 (hreg b hb)).2
      rw [hf.run b hb]; linarith

end IGBlueprint.Lib.N50_2Fin.TailE
