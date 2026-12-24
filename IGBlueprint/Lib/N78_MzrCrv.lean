import IGBlueprint.Lib.N78_MzrTxt
import IGBlueprint.Lib.N78_MyuJoi
import IGBlueprint.Lib.N62_7Fin

/-!
# Node 78.1, `JoinBackStep`, 1: curves

`X₁` joins `L` at the first point of `L` on `X₁`, at the time `s₁`; `X₂` comes to `L` at the time `s₂` and goes on along it. Between `s₁` and `s₂` the line `L` has no double point.
`first_is`: `s₁` is read from the arrival of `X₁`. **`joined_back`**: if both have the same continuation `C`, then `s₂` is the first time of `L` on `X₂`, so `X₂` is joined too.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Myu

attribute [-instance] IGBlueprint.curveTopology

variable {X X₁ X₂ L C : Curve} {t t' s s₁ s₂ t₁ t₂ : ℝ}

/-- `L` from `s` on is a simple piece: it does not come back. -/
theorem const_between (hX : X.Simple) (h0 : 0 ≤ t) (h1 : t < t') (h2 : t' ≤ 1) (h : L.part s 1 = X.part t t') {v m w : ℝ} (hs0 : 0 ≤ s) (hv : s ≤ v) (hvm : v ≤ m)
    (hmw : m ≤ w) (hw : w ≤ 1) (e : L.run v = L.run w) : L.run m = L.run v := by
  rcases (hv.trans (hvm.trans (hmw.trans hw))).eq_or_lt with h3 | h3
  · have : m = v := le_antisymm (by linarith) hvm
    rw [this]
  have hd : 0 < 1 - s := by linarith
  have hcF : ContinuousOn (fun v => L.run (s + (1 - s) * v)) (Icc 0 1) :=
    (N1_2.continuousOn_run L).comp (by fun_prop) fun v hv => ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  obtain ⟨φ, c⟩ := N62_7Fin.exists_clocked hcF
  have hsimple : (L.part s 1).Simple := by rw [h]; exact N4_5B.simple_part hX h0 h1 h2
  have key : ∀ x ∈ Icc s 1, (x - s) / (1 - s) ∈ Icc (0:ℝ) 1 ∧ (L.part s 1).run (φ ((x - s) / (1 - s))) = L.run x := fun x hx => by
    have m1 : (x - s) / (1 - s) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith [hx.1]) hd.le, (div_le_one hd).2 (by linarith [hx.2])⟩
    refine ⟨m1, (c.run _ m1).trans ?_⟩
    show L.run (s + (1 - s) * ((x - s) / (1 - s))) = L.run x
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  obtain ⟨a1, a2⟩ := key v ⟨hv, by linarith⟩
  obtain ⟨b1, b2⟩ := key m ⟨by linarith, by linarith⟩
  obtain ⟨d1, d2⟩ := key w ⟨by linarith, hw⟩
  have e1 := hsimple (c.maps a1) (c.maps d1) (a2.trans (e.trans d2.symm))
  have m1 := c.mono a1 b1 (div_le_div_of_nonneg_right (by linarith) hd.le)
  have m2 := c.mono b1 d1 (div_le_div_of_nonneg_right (by linarith) hd.le)
  rw [← a2, ← b2, le_antisymm (m2.trans e1.ge) m1]

/-- **The junction of `X₁` is its first point on `L`.** -/
theorem first_is (hX : X₁.Simple) (hJ : N78_Myu.Joined X₁ L) (hs : s₁ ∈ unitInterval) (ht : t₁ ∈ unitInterval) (e : X₁.run t₁ = L.run s₁) (hb : ∀ r ∈ Ico (0:ℝ) t₁, X₁.run r ∉ L.trace)
    (h1 : L.times (L.run s₁) = {s₁}) : L.firstTime X₁.trace = s₁ := by
  obtain ⟨t, t', h0, h2, h3, h4⟩ := hJ
  have hT := first_mem L X₁.trace
  obtain ⟨a1, -⟩ := ends_joined h4
  have h5 : t₁ ≤ t := le_of_not_gt fun h => hb t ⟨h0.le, h⟩ (a1 ▸ ⟨_, hT, rfl⟩)
  have h6 : L.firstTime X₁.trace ≤ s₁ := le_of_not_gt fun h => before_off hs.1 h (e ▸ ⟨t₁, ht, rfl⟩)
  have h7 : L.run s₁ ∈ X₁.run '' Icc t t' := by rw [← after_on h0 h2 h3 h4]; exact ⟨s₁, ⟨h6, hs.2⟩, rfl⟩
  obtain ⟨w, hw, ew⟩ := h7
  have h8 : w = t₁ := hX ⟨h0.le.trans hw.1, hw.2.trans h3⟩ ht (ew.trans e.symm)
  have h9 : t = t₁ := le_antisymm (h8 ▸ hw.1) h5
  have : L.firstTime X₁.trace ∈ L.times (L.run s₁) := ⟨hT, by rw [a1, h9, e]⟩
  rwa [h1] at this

/-- The rest of `X` after the junction does not meet `L` again. -/
theorem rest_free (hX : X.Simple) (hX1 : X.run 1 = pole) (h0 : 0 < t) (h1 : t < t') (h2 : t' ≤ 1) (h : L.part (L.firstTime X.trace) 1 = X.part t t') :
    ∀ s ∈ Ioc (0:ℝ) 1, (X.part t' 1).run s ∈ half → (X.part t' 1).run s ∉ L.trace := by
  have m' : t' ∈ unitInterval := ⟨(h0.trans h1).le, h2⟩
  refine fun s hs hh hL => ?_
  rcases h2.eq_or_lt with h3 | h3
  · have h4 : (X.part t' 1).run s ∈ (X.part t' 1).trace := ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
    rw [N47_3Fin.trace_part X m'.1 h2 le_rfl, h3, Icc_self, image_singleton, mem_singleton_iff, hX1] at h4
    rw [h3, h4] at hh
    obtain ⟨z, -, hz⟩ := hh
    exact OnePoint.coe_ne_infty z hz
  have hs' : s ∈ unitInterval := ⟨hs.1.le, hs.2⟩
  have h4 : (X.part t' 1).run s ∈ (X.part t' 1).trace := ⟨s, hs', rfl⟩
  rw [N47_3Fin.trace_part X m'.1 h2 le_rfl] at h4
  obtain ⟨u, hu, eu⟩ := h4
  have huI : u ∈ unitInterval := ⟨m'.1.trans hu.1, hu.2⟩
  have hut : t' < u := lt_of_le_of_ne hu.1 fun h5 => by
    have h6 : (X.part t' 1).run s = (X.part t' 1).run 0 := by
      rw [← eu, ← h5]; exact (N47_3Fin.run_part_zero X t' 1).symm
    exact hs.1.ne' (N4_5B.simple_part hX m'.1 h3 le_rfl hs' ⟨le_rfl, zero_le_one⟩ h6)
  obtain ⟨v, hv, ev⟩ := hL
  rw [← eu] at ev
  rcases lt_or_ge v (L.firstTime X.trace) with h5 | h5
  · exact before_off hv.1 h5 (by rw [ev]; exact ⟨u, huI, rfl⟩)
  · have h6 : L.run v ∈ X.run '' Icc t t' := by
      rw [← after_on h0 h1 h2 h]; exact ⟨v, ⟨h5, hv.2⟩, rfl⟩
    rw [ev] at h6
    obtain ⟨w, hw, ew⟩ := h6
    have := hX ⟨h0.le.trans hw.1, hw.2.trans h2⟩ huI ew
    linarith [hw.2]

theorem runs_trace (hs : s ∈ unitInterval) (h0 : 0 ≤ t) (h1 : t ≤ t') (h2 : t' ≤ 1) (h : L.part s 1 = X.part t t') : L.run '' Icc s 1 = X.run '' Icc t t' := by
  rw [← N47_3Fin.trace_part L hs.1 hs.2 le_rfl, h, N47_3Fin.trace_part X h0 h1 h2]

theorem runs_ends (h : L.part s 1 = X.part t t') : L.run s = X.run t ∧ L.run 1 = X.run t' := by
  have h1 := congrArg Curve.start h
  have h2 := congrArg Curve.finish h
  rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero] at h1
  rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at h2
  exact ⟨h1, h2⟩

theorem runs_merged (hX : X.Simple) (hs : s ∈ Ico (0:ℝ) 1) (h : RunsOn X L s) : Merged X L := by
  obtain ⟨t, t', h0, h1, h2, h3⟩ := h
  obtain ⟨a1, a2⟩ := runs_ends h3
  refine ⟨s, hs, fun e => ?_, ?_⟩
  · have e : L.run s = L.run 1 := e
    rw [a1, a2] at e
    exact h1.ne (hX ⟨h0.le, h1.le.trans h2⟩ ⟨(h0.trans h1).le, h2⟩ e)
  · rw [runs_trace (Ico_subset_Icc_self hs) h0.le h1.le h2 h3]
    exact image_mono (Icc_subset_Icc h0.le h2)

/-- **The junction comes back.** -/
theorem joined_back (hX₁ : X₁.Simple) (e₁ : X₁.run 1 = pole) (hX₂ : X₂.Simple) (hJ : N78_Myu.Joined X₁ L) (hs₁ : L.firstTime X₁.trace = s₁)
    (hC₁ : AgreeToBank (afterEnd X₁ L) C L) (hC₂ : Merged X₂ L → AgreeToBank (afterEnd X₂ L) C L) (hc : Comes X₂ L t₂ s₂)
    (h1 : ∀ s ∈ uIcc s₁ s₂, L.times (L.run s) = {s}) (hR : RunsOn X₂ L s₂) : N78_Myu.Joined X₂ L := by
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩ := hc
  have hC₂ := hC₂ (runs_merged hX₂ ⟨c3.le, c4⟩ hR)
  have hR' := hR
  obtain ⟨t, t', h0, h2, h3, h4⟩ := hR
  obtain ⟨a, a', g0, g1, g2, g3⟩ := hJ
  have eC := joined_rest hX₁ e₁ g0 g1 g2 g3 hC₁
  have fr := rest_free hX₁ e₁ g0 g1 g2 g3
  obtain ⟨b1, b2⟩ := runs_ends h4
  have et : t = t₂ := hX₂ ⟨h0.le, h2.le.trans h3⟩ ⟨c1.le, c2.le⟩ (b1.symm.trans c5.symm)
  have m' : t' ∈ unitInterval := ⟨(h0.trans h2).le, h3⟩
  have eA : afterEnd X₂ L = X₂.part t' 1 := by
    unfold afterEnd Curve.finish
    rw [b2, N29_5Fin.firstTime_run hX₂ m']
  rw [← eC] at fr
  have eC2 : C = X₂.part t' 1 := (hC₂.eq_of_free' fr).trans eA
  have on2 : L.run s₂ ∈ X₂.trace := by rw [← c5]; exact ⟨t₂, ⟨c1.le, c2.le⟩, rfl⟩
  have hT := first_mem L X₂.trace
  have hle : L.firstTime X₂.trace ≤ s₂ := le_of_not_gt fun h => before_off c3.le h on2
  have hg0 : L.run (L.firstTime X₂.trace) ∈ X₂.trace :=
    N4_6ClosedHit.first_hits (N9_8.isClosed_trace _) (not_disjoint_iff.2 ⟨_, ⟨s₂, ⟨c3.le, c4.le⟩, rfl⟩, on2⟩)
  suffices h : L.firstTime X₂.trace = s₂ by unfold N78_Myu.Joined; rw [h]; exact hR'
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  set s₀ := L.firstTime X₂.trace with hs0
  have sg2 := h1 s₂ right_mem_uIcc
  have no : ∀ v ∈ unitInterval, v ≠ s₂ → L.run v ≠ L.run s₂ := fun v hv hv' e => by
    have : v ∈ L.times (L.run s₂) := ⟨hv, e⟩
    rw [sg2] at this; exact hv' this
  have hT1 := first_mem L X₁.trace
  rw [hs₁] at hT1 g3
  -- `L s₀` is not a later point of `L`
  have off1 : ∀ v ∈ Icc s₂ 1, L.run s₀ ≠ L.run v := fun v hv e => by
    rcases lt_or_ge s₀ s₁ with h5 | h5
    · have h6 : v < s₁ := lt_of_not_ge fun h6 => by
        refine before_off (X := X₁) hT.1 (by rw [hs₁]; exact h5) ?_
        have h7 : L.run v ∈ X₁.run '' Icc a a' := by rw [← runs_trace hT1 g0.le g1.le g2 g3]; exact ⟨v, ⟨h6, hv.2⟩, rfl⟩
        rw [e]; exact image_mono (Icc_subset_Icc g0.le g2) h7
      have h7 := h1 v (mem_uIcc.2 (Or.inr ⟨hv.1, h6.le⟩))
      have h8 : s₀ ∈ L.times (L.run v) := ⟨hT, e⟩
      rw [h7] at h8
      have : s₀ = v := h8
      linarith [hv.1]
    · exact no s₀ hT hne (const_between hX₁ g0.le g1 g2 g3 hT1.1 h5 hlt.le hv.1 hv.2 e).symm
  obtain ⟨r, hr, er⟩ := hg0
  have h5 : t₂ ≤ r := le_of_not_gt fun h => c6 r ⟨hr.1, h⟩ (er ▸ ⟨s₀, hT, rfl⟩)
  rcases le_or_gt r t' with h6 | h6
  · have h7 : X₂.run r ∈ L.run '' Icc s₂ 1 := by
      rw [runs_trace ⟨c3.le, c4.le⟩ h0.le h2.le h3 h4]; exact ⟨r, ⟨et ▸ h5, h6⟩, rfl⟩
    obtain ⟨v, hv, ev⟩ := h7
    exact off1 v hv (er.symm.trans ev.symm)
  · have h7 : L.run s₀ ∈ (X₁.part a' 1).trace := by
      rw [← eC, eC2, N47_3Fin.trace_part X₂ m'.1 m'.2 le_rfl, ← er]; exact ⟨r, ⟨h6.le, hr.2⟩, rfl⟩
    rw [N47_3Fin.trace_part X₁ (g0.trans g1).le g2 le_rfl] at h7
    obtain ⟨r', hr', er'⟩ := h7
    have hr0 : r' ∈ unitInterval := ⟨(g0.trans g1).le.trans hr'.1, hr'.2⟩
    rcases lt_or_ge s₀ s₁ with h8 | h8
    · exact before_off (X := X₁) hT.1 (by rw [hs₁]; exact h8) (show L.run s₀ ∈ X₁.trace from ⟨r', hr0, er'⟩)
    · have h9 : L.run s₀ ∈ X₁.run '' Icc a a' := by rw [← runs_trace hT1 g0.le g1.le g2 g3]; exact ⟨s₀, ⟨h8, hT.2⟩, rfl⟩
      obtain ⟨w, hw, ew⟩ := h9
      have h10 : w = r' := hX₁ ⟨g0.le.trans hw.1, hw.2.trans g2⟩ hr0 (ew.trans er'.symm)
      have h11 : w = a' := le_antisymm hw.2 (h10 ▸ hr'.1)
      refine off1 1 ⟨c4.le, le_rfl⟩ ?_
      rw [← ew, h11, (runs_ends g3).2]

end IGBlueprint.Lib.N78_Mzr
