import IGBlueprint.Lib.N62_6FinMrg
import IGBlueprint.Lib.N5_3FinGlue
import IGBlueprint.Lib.N5_2FinN

/-!
# Node 62.6: a line right after a contact with the real line

`pocket_between`: a chord which visits the real line on both sides of a point `x` off its trace has the point on the base of a pocket between these visits.
`Meets c D x`: a curve `D` from `x` meets `c` when `x` is on the base of a pocket of `c`. `caught`: when the contacts of `c` with the real line accumulate at the time
`s` from the right, all curves from the points right behind `c.run s` meet `c` right after the time `s`, close to this point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts contact_order shore gap_left height_base left_contacts small_disk)
open IGBlueprint.Lib.N3_2 (heightOf)

/-! ### Curves which run together -/

/-- Two curves which run together may be read a bit later. -/
theorem Tails.later {A B : Curve} {s r : ℝ} (h : Tails A B s r) (hA : A.Simple) (hB : B.Simple) (hs : s ∈ Ico (0:ℝ) 1) (hr : r ∈ Ico (0:ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ s' ∈ Ioo s (min 1 (s+δ)), ∃ r' ∈ Ioo r (min 1 (r+δ)), Tails A B s' r' := by
  have iA : InjOn A.run (Icc 0 1) := hA
  have iB : InjOn B.run (Icc 0 1) := hB
  -- the common arc
  have key : ∀ {s₁ r₁ : ℝ}, s₁ ∈ Icc s 1 → r₁ ∈ Icc r 1 → s < s₁ → r < r₁ → Lk A.run B.run s r s₁ r₁ →
      ∃ s' ∈ Ioo s (min 1 (s+δ)), ∃ r' ∈ Ioo r (min 1 (r+δ)), Lk A.run B.run s' r' s₁ r₁ := by
    intro s₁ r₁ hs₁ hr₁ h1 h2 hL
    have I1 : Icc s s₁ ⊆ Icc 0 1 := Icc_subset_Icc hs.1 hs₁.2
    have I2 : Icc r r₁ ⊆ Icc 0 1 := Icc_subset_Icc hr.1 hr₁.2
    obtain ⟨σ, hσ, hm, e0, e1, h3⟩ := hL.sigma (run_c A).continuousOn (iA.mono I1) (run_c B).continuousOn (iB.mono I2)
    have h4 : Tendsto σ (𝓝[Icc s s₁] s) (𝓝 r) := by
      have := hσ s ⟨le_rfl, h1.le⟩; rwa [ContinuousWithinAt, e0] at this
    have h5 : ∀ᶠ x in 𝓝[>] s, σ x < min 1 (r+δ) ∧ x < min s₁ (min 1 (s+δ)) := by
      have h6 : 𝓝[>] s ≤ 𝓝[Icc s s₁] s := by
        rw [nhdsWithin_le_iff]; exact mem_of_superset (Ioo_mem_nhdsGT h1) Ioo_subset_Icc_self
      have h7 : ∀ᶠ x in 𝓝[>] s, σ x < min 1 (r+δ) := h6 (h4.eventually_lt_const (lt_min hr.2 (by linarith)))
      exact h7.and
        (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min h1 (lt_min hs.2 (by linarith)))))
    obtain ⟨x, ⟨h7, h8⟩, hx⟩ := (h5.and (self_mem_nhdsWithin (s := Ioi s))).exists
    have hx' : s < x := hx
    have hxI : x ∈ Icc s s₁ := ⟨hx'.le, (h8.trans_le (min_le_left _ _)).le⟩
    obtain ⟨t, ht, k1, k2⟩ := hL.cut (run_c A).continuousOn (iA.mono I1) (run_c B).continuousOn (iB.mono I2) hxI
    have e : t = σ x := (iB.mono I2) ht (h3 x hxI).1 (k1.top.symm.trans (h3 x hxI).2.symm)
    have hr' : r < σ x := e0 ▸ hm ⟨le_rfl, h1.le⟩ hxI hx'
    exact ⟨x, ⟨hx', h8.trans_le (min_le_right _ _)⟩, t, ⟨e ▸ hr', e ▸ h7⟩, k2⟩
  rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · have h1 : r < t := by
      refine lt_of_le_of_ne ht.1 fun e => ?_
      have := h.top; rw [← e, ← h.bot] at this
      exact hs.2.ne (iA ⟨hs.1, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ this.symm)
    obtain ⟨s', hs', r', hr', k⟩ := key ⟨hs.2.le, le_rfl⟩ ht hs.2 h1 h
    exact ⟨s', hs', r', hr', Or.inl ⟨t, ⟨k.let_, ht.2⟩, k⟩⟩
  · have h1 : s < t := by
      refine lt_of_le_of_ne ht.1 fun e => ?_
      have := h.top; rw [← e, h.bot] at this
      exact hr.2.ne (iB ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ this)
    obtain ⟨s', hs', r', hr', k⟩ := key ht ⟨hr.2.le, le_rfl⟩ h1 hr.2 h
    exact ⟨s', hs', r', hr', Or.inr ⟨t, ⟨k.les, ht.2⟩, k⟩⟩

/-! ### Pockets between two visits -/

variable {σ : Side} {c D : Curve} {s s₂ x : ℝ}

/-- **A pocket between two visits.** -/
theorem pocket_between (hc : Good c) (hs : s ∈ contacts σ c) (hs₂ : s₂ ∈ contacts σ c) (hσ : 0 < σ.sign * x) (hx : realPt x ∉ c.trace)
    (h1 : heightOf (c.run s) < heightOf (realPt x)) (h2 : heightOf (realPt x) < heightOf (c.run s₂)) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = σ ∧ s ≤ p.first ∧ p.last ≤ s₂ ∧ realPt x ∈ p.base := by
  obtain ⟨p, hp⟩ := N6_5Fin.exists_pocket hc hx
  have hps : p.side = σ := by
    have h3 := N6_6.ispec_sign hp
    cases h : p.side <;> cases σ <;> simp [Side.sign, h] at h3 hσ ⊢ <;> linarith
  have hb := height_base hc hp.1 hps
  have h3 : heightOf (realPt x) ∈ Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) := hb ▸ mem_image_of_mem _ hp.2.1
  obtain ⟨hf, hl⟩ := left_contacts hp.1 hps
  have hm := contact_order (σ := σ) hc
  have hd := disjoint_left.1 (gap_left hc hp.1 hps)
  refine ⟨p, hp.1, hps, ?_, ?_, hp.2.1⟩
  · by_contra h
    push Not at h
    have h4 : p.last ≤ s := by
      by_contra h5
      push Not at h5
      exact hd ⟨h, h5⟩ hs
    exact absurd (h3.2.trans_le (hm.monotoneOn hl hs h4)) (not_lt.2 h1.le)
  · by_contra h
    push Not at h
    have h4 : s₂ ≤ p.first := by
      by_contra h5
      push Not at h5
      exact hd ⟨h5, h⟩ hs₂
    exact absurd (h3.1.trans_le' (hm.monotoneOn hs₂ hf h4)) (not_lt.2 h2.le)

/-- A curve `D` from the point `x` meets `c`, when `x` is on the base of a pocket of `c`. -/
def Meets (c D : Curve) (x : ℝ) : Prop :=
  ∀ p : Pocket, p.ofChord c → p.last < 1 → realPt x ∈ p.base → ∃ t ∈ Ico (0:ℝ) 1, D.run t ∈ c.trace

/-- After any contact the two curves run together. -/
def Agrees (c D : Curve) : Prop := ∀ s ∈ Ico (0:ℝ) 1, ∀ r ∈ Ico (0:ℝ) 1, c.run s = D.run r → Tails c D s r

theorem Agrees.symm (h : Agrees c D) : Agrees D c := fun s hs r hr e => (h r hr s hs e.symm).symm

/-- The first meeting in a pocket is on the arc of the pocket, and before it `D` stays in the closed pocket. -/
theorem meets_in {p : Pocket} (hp : p.ofChord c) (h0 : D.run 0 = realPt x) (hD : D.trace ⊆ closure half) (hxp : realPt x ∈ p.base)
    (h : ∃ t ∈ Ico (0:ℝ) 1, D.run t ∈ c.trace) :
    ∃ t ∈ Ico (0:ℝ) 1, D.run '' Icc 0 t ⊆ closure (onSphere p.dom) ∧ ∃ u ∈ Icc p.first p.last, c.run u = D.run t := by
  obtain ⟨t', ht', h1⟩ := h
  have hcl : IsClosed (Icc 0 t' ∩ D.run ⁻¹' c.trace) := isClosed_Icc.inter ((trace_compact c).isClosed.preimage (run_c D))
  have hK : IsCompact (Icc 0 t' ∩ D.run ⁻¹' c.trace) := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨t, ht, hmin⟩ := hK.exists_isLeast ⟨t', ⟨ht'.1, le_rfl⟩, h1⟩
  have hoff : ∀ r ∈ Ico 0 t, D.run r ∉ c.trace := fun r hr h2 => absurd (hmin ⟨⟨hr.1, hr.2.le.trans ht.1.2⟩, h2⟩) (not_le.2 hr.2)
  have ht1 : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.1, ht.1.2.trans_lt ht'.2⟩
  have hin : ∀ r ∈ unitInterval, D.run r ∈ closure half := fun r hr => hD ⟨r, hr, rfl⟩
  have hstay : ∀ r ∈ Icc 0 t, D.run r ∈ closure (onSphere p.dom) := fun r hr =>
    N5_2Fin.stay hp (run_c D).continuousOn (h0 ▸ hxp) hin ⟨hr.1, hr.2.trans ht1.2.le⟩ fun q hq => hoff q ⟨hq.1, hq.2.trans_le hr.2⟩
  refine ⟨t, ht1, by rintro _ ⟨r, hr, rfl⟩; exact hstay r hr, ?_⟩
  rcases N6_6Region.closed_cases hp (hstay t ⟨ht1.1, le_rfl⟩) with h2 | h2 | ⟨u, hu, h2⟩
  · exact absurd ht.2 (N6_6Region.dom_in hp h2).2
  · exact absurd ht.2 (disjoint_left.1 hp.2.2.2.2.2.2.1 h2)
  · exact ⟨u, hu, h2⟩

/-- **The lines from the points right behind a contact.** The contacts of `c` accumulate at `s` from the right. -/
theorem caught (hc : Good c) (hs1 : s < 1) (hs : s ∈ contacts σ c) (acc : ∀ ε > 0, ∃ r ∈ Ioo s (s+ε), r ∈ contacts σ c) {U : Set Sph}
    (hU : U ∈ 𝓝[closure half] (c.run s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₂ ∈ Ioo s 1, s₂ ∈ contacts σ c ∧ ∀ (x : ℝ) (D : Curve), 0 < σ.sign * x → realPt x ∉ c.trace → heightOf (c.run s) < heightOf (realPt x) →
      heightOf (realPt x) < heightOf (c.run s₂) → D.run 0 = realPt x → D.trace ⊆ closure half → D.Simple → Meets c D x → Agrees c D →
        Caught c D s ε U := by
  obtain ⟨O₀, hO₀, hOU₀⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  obtain ⟨O, hO', hOo, hOm⟩ := mem_nhds_iff.1 hO₀
  have hO : O ∈ 𝓝 (c.run s) := hOo.mem_nhds hOm
  have hOU : O ∩ closure half ⊆ U := (inter_subset_inter_left _ hO').trans hOU₀
  obtain ⟨δ, hδ, hsmall⟩ := small_disk hc hs hO
  obtain ⟨s₂, hs₂, hs₂c⟩ := acc (min (min δ ε) (1-s)) (lt_min (lt_min hδ hε) (by linarith))
  have b1 : s₂ < s + δ := by linarith [hs₂.2, min_le_left (min δ ε) (1-s), min_le_left δ ε]
  have b2 : s₂ < s + ε := by linarith [hs₂.2, min_le_left (min δ ε) (1-s), min_le_right δ ε]
  have b3 : s₂ < 1 := by linarith [hs₂.2, min_le_right (min δ ε) (1-s)]
  refine ⟨s₂, ⟨hs₂.1, b3⟩, hs₂c, fun x D hσ hx h1 h2 h0 hD hDs hm ha => ?_⟩
  obtain ⟨p, hp, hps, h3, h4, h5⟩ := pocket_between hc hs hs₂c hσ hx h1 h2
  have hcl : closure (onSphere p.dom) ⊆ O := hsmall p hp hps (by linarith) (by linarith)
  obtain ⟨t, ht, h6, u, hu, h7⟩ := meets_in hp h0 hD h5 (hm p hp (h4.trans_lt b3) h5)
  have hu1 : u ∈ Ico (0:ℝ) 1 := ⟨hs.1.1.trans (h3.trans hu.1), hu.2.trans_lt (h4.trans_lt b3)⟩
  have hT := ha u hu1 t ht h7
  -- a bit later, still in `O`
  obtain ⟨l, r, hlr, h8⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((run_c D).continuousAt.preimage_mem_nhds (hOo.mem_nhds (hcl (h6 ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩))))
  have hδ' : 0 < min (r-t) (s+ε-u) := lt_min (by linarith [hlr.2]) (by linarith [hu.2])
  obtain ⟨u', hu', t', ht', hT'⟩ := hT.later hc.1 hDs hu1 ht hδ'
  have g1 := hu'.2.trans_le (min_le_right _ _)
  have g2 := ht'.2.trans_le (min_le_right _ _)
  have g3 := min_le_left (r-t) (s+ε-u)
  have g4 := min_le_right (r-t) (s+ε-u)
  refine ⟨u', ⟨(h3.trans hu.1).trans_lt hu'.1, by linarith⟩, hu'.2.trans_le (min_le_left _ _), t',
    ⟨ht.1.trans ht'.1.le, ht'.2.trans_le (min_le_left _ _)⟩, ?_, hT'⟩
  rintro _ ⟨q, hq, rfl⟩
  have h9 : D.run q ∈ O := by
    rcases le_or_gt q t with h | h
    · exact hcl (h6 ⟨q, ⟨hq.1, h⟩, rfl⟩)
    · exact h8 ⟨hlr.1.trans h, by linarith [hq.2]⟩
  exact hOU ⟨h9, hD ⟨q, ⟨hq.1, hq.2.trans (ht'.2.trans_le (min_le_left _ _)).le⟩, rfl⟩⟩

end IGBlueprint.Lib.N62_6Fin
