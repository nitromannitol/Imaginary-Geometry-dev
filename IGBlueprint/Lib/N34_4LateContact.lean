import IGBlueprint.GateLines

/-! Node 34.4, the late contact used for accumulating hits (`landing_accum44`).

Arbitrarily late before a gate contact `(s, t)` there is a contact `(s₀, t₁)` which the second
line reaches from outside the first line up to `u`. The second line leaves the first strictly
before every contact, so it has gaps arbitrarily late, and the end of a gap is such a contact. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N34_4
open IGBlueprint

/-- Times at which the second line is strictly off the straightened first line are times off the
first line up to `u`. -/
theorem off_line44 {a b : Passage} {e : Side} {s t u : ℝ}
    (conta : ContinuousOn a.pos (Ico 0 1)) (inja : InjOn a.pos (Ico 0 1))
    (contb : ContinuousAt b.pos t) (hs : s ∈ Ioo 0 1) (hsu : s < u) (hu : u < 1)
    (hst : a.pos s = b.pos t) (f : Flattening) (hf : f.straight a s)
    (hfrom : f.fromSide e b t) :
    ∃ᶠ x in 𝓝[<] t, b.pos x ∉ a.pos '' Icc 0 u := by
  obtain ⟨-, -, N, hN, -, him⟩ := hf
  have hsub : Icc (0 : ℝ) u \ interior N ⊆ Ico 0 1 :=
    fun y hy => ⟨hy.1.1, hy.1.2.trans_lt hu⟩
  have hcl : IsClosed (a.pos '' (Icc 0 u \ interior N)) :=
    ((isCompact_Icc.diff isOpen_interior).image_of_continuousOn (conta.mono hsub)).isClosed
  have hmem : a.pos s ∉ a.pos '' (Icc 0 u \ interior N) := by
    rintro ⟨y, hy, hys⟩
    have : y = s := inja (hsub hy) ⟨hs.1.le, hs.2⟩ hys
    exact hy.2 (this ▸ mem_interior_iff_mem_nhds.2 hN)
  have hfar : ∀ᶠ x in 𝓝[<] t, b.pos x ∉ a.pos '' (Icc 0 u \ interior N) := by
    refine nhdsWithin_le_nhds (contb.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds ?_))
    rw [← hst]
    exact hmem
  refine (hfrom.2.and_eventually hfar).mono fun x hx => ?_
  rintro ⟨y, hy, hyx⟩
  by_cases hyN : y ∈ interior N
  · have h0 : f.height e b x = 0 := by
      unfold Flattening.height
      rw [← hyx, him y (interior_subset hyN), mul_zero]
    exact hx.1.ne' h0
  · exact hx.2 ⟨y, ⟨hy, hyN⟩, hyx⟩

/-- **The late contact.** Arbitrarily late before a gate contact `(s, t)` there is a gate contact
approached from outside the first line up to `u`. -/
theorem late_contact44 {a b : Passage} {k d : ℝ} {e : Side} {K : ℕ → Set ℂ}
    (conta : ContinuousOn a.pos (Ico 0 1)) (contb : ContinuousOn b.pos (Ico 0 1))
    (inja : InjOn a.pos (Ico 0 1)) (order : a.gateOrder b k e d K) {s t : ℝ}
    (hq : (s, t) ∈ a.gateContacts b) {u v : ℝ} (hsu : s < u) (htv : t < v)
    (hau : a.gateArc u) (hbv : b.gateArc v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ t₁ : ℝ, (s₀, t₁) ∈ a.gateContacts b ∧ s₀ ∈ Ioc 0 s ∧ t₁ ∈ Ioc (t - δ) t ∧
      ∀ᶠ x in 𝓝[<] t₁, b.pos x ∉ a.pos '' Icc 0 u := by
  have hs0 : 0 < s := hq.1.1
  have hs1 : s < 1 := hq.1.2.1
  have ht0 : 0 < t := hq.2.1.1
  have ht1 : t < 1 := hq.2.1.2.1
  have hst : a.pos s = b.pos t := hq.2.2
  by_cases hiso : ∀ᶠ x in 𝓝[<] t, b.pos x ∉ a.pos '' Icc 0 u
  · exact ⟨s, t, hq, ⟨hs0, le_rfl⟩, ⟨by linarith, le_rfl⟩, hiso⟩
  have hcontb : ContinuousAt b.pos t := contb.continuousAt (Ico_mem_nhds ht0 ht1)
  obtain ⟨-, hsigned, -, -, -⟩ := order (s, t) hq
  obtain ⟨-, f, hf, hfrom, -⟩ := hsigned
  have hoff := off_line44 conta inja hcontb ⟨hs0, hs1⟩ hsu hau.2.1 hst f hf hfrom
  have h0 : ∀ᶠ x in 𝓝[<] t, b.pos x ≠ a.pos 0 := by
    refine nhdsWithin_le_nhds (hcontb.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds ?_))
    rw [← hst]
    intro h
    exact hs0.ne' (inja ⟨hs0.le, hs1⟩ ⟨le_rfl, one_pos⟩ h)
  obtain ⟨l, hl, hl0⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h0
  set m := max (max l (t - δ)) 0 with hm
  have hmt : m < t := max_lt (max_lt hl (by linarith)) ht0
  have hmem : Ioo m t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hmt
  obtain ⟨x₀, hx₀, hx₀I⟩ := ((not_eventually.1 hiso).and_eventually hmem).exists
  have hmem' : Ioo x₀ t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hx₀I.2
  obtain ⟨x₁, hx₁, hx₁I⟩ := (hoff.and_eventually hmem').exists
  have hx₁0 : 0 < x₁ := ((le_max_right _ _).trans_lt hx₀I.1).trans hx₁I.1
  set S := Icc x₁ t ∩ b.pos ⁻¹' (a.pos '' Icc 0 u) with hS
  have hcpt : IsCompact (a.pos '' Icc 0 u) :=
    isCompact_Icc.image_of_continuousOn
      (conta.mono fun y hy => ⟨hy.1, hy.2.trans_lt hau.2.1⟩)
  have hSc : IsClosed S :=
    (contb.mono fun y hy => ⟨hx₁0.le.trans hy.1, hy.2.trans_lt ht1⟩).preimage_isClosed_of_isClosed
      isClosed_Icc hcpt.isClosed
  have htS : t ∈ S := ⟨⟨hx₁I.2.le, le_rfl⟩, s, ⟨hs0.le, hsu.le⟩, hst⟩
  have hbdd : BddBelow S := ⟨x₁, fun y hy => hy.1.1⟩
  obtain ⟨⟨h1, h2⟩, y, hy, hyb⟩ := hSc.csInf_mem ⟨t, htS⟩ hbdd
  set t₁ := sInf S with ht₁
  have hx₁t₁ : x₁ < t₁ :=
    h1.lt_of_ne fun h => hx₁ (h ▸ ⟨y, hy, hyb⟩)
  have hmt₁ : m < t₁ := (hx₀I.1.trans hx₁I.1).trans hx₁t₁
  have ht₁0 : 0 < t₁ := hx₁0.trans hx₁t₁
  have hy0 : 0 < y := by
    refine hy.1.lt_of_ne fun h => ?_
    rcases h2.lt_or_eq with h2' | h2'
    · exact hl0 ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hmt₁, h2'⟩
        (by rw [← hyb, ← h])
    · rw [h2', ← hst, ← h] at hyb
      exact hs0.ne' (inja ⟨hs0.le, hs1⟩ ⟨le_rfl, one_pos⟩ hyb.symm)
  have hya : a.gateArc y :=
    ⟨hy0, hy.2.trans_lt hau.2.1, hau.2.2.1.mono (Icc_subset_Icc_right hy.2),
      hau.2.2.2.mono_left (Ioc_subset_Ioc_right hy.2)⟩
  have htb : b.gateArc t₁ :=
    ⟨ht₁0, h2.trans_lt ht1, hbv.2.2.1.mono (Icc_subset_Icc_right (h2.trans htv.le)),
      hbv.2.2.2.mono_left (Ioc_subset_Ioc_right (h2.trans htv.le))⟩
  have hcontact : (y, t₁) ∈ a.gateContacts b := ⟨hya, htb, hyb⟩
  have hys : y ≤ s := ((order (y, t₁) hcontact).2.2.2.1 (s, t) hq).2 h2
  refine ⟨y, t₁, hcontact, ⟨hy0, hys⟩,
    ⟨((le_max_right _ _).trans (le_max_left _ _)).trans_lt hmt₁, h2⟩, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hx₁t₁] with x hx hxa
  exact not_le.2 hx.2 (csInf_le hbdd ⟨⟨hx.1.le, hx.2.le.trans h2⟩, hxa⟩)

end IGBlueprint.Lib.N34_4
