import IGBlueprint.Lib.N65_4FinFlk
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N65_4FinDefs

/-!
# Node 65.4: the stem is taken up to the last contact

A walk `A` which may touch its stem `S` is off the stem on `(T, t]`. `Flow0.spot`: the later part `A.part T 1` with the longer stem `S ∪ A[0, T]` has at `t` all that
is asked in `Spot`, and `LandBoth`, and a landing is not at a change of the data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads later)

/-! ### The later part of a curve -/

/-- `τ` is the time change of the later part `A.part T 1`. -/
abbrev Tau (A : Curve) (T : ℝ) (τ : ℝ → ℝ) : Prop := Param A (A.part T 1).run τ T 1

theorem exists_tau {A : Curve} (hA : A.Simple) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) : ∃ τ, Tau A T τ := by
  have hB := arc_simple hA hT.1 hT.2 le_rfl
  obtain ⟨φ, hφ⟩ := map_param hA hT.1 hT.2 le_rfl (X := A.part T 1) (F := id) continuousOn_id (injOn_id _) hB (N1_1.map_id _)
  exact ⟨φ, hφ⟩

section Tau

variable {A : Curve} {T s s' a b : ℝ} {τ : ℝ → ℝ} (hA : A.Simple) (hT : T ∈ Ico (0 : ℝ) 1) (P : Tau A T τ)
include P

theorem tau_lt (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) : τ s < τ s' ↔ s < s' := P.mono.lt_iff_lt hs hs'

theorem tau_le (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) : τ s ≤ τ s' ↔ s ≤ s' := P.mono.le_iff_le hs hs'

theorem tau_ge (hs : s ∈ Icc (0 : ℝ) 1) : τ s ∈ Icc T 1 :=
  ⟨by rw [← P.zero]; exact (tau_le P ⟨le_rfl, zero_le_one⟩ hs).2 hs.1, by rw [← P.one]; exact (tau_le P hs ⟨zero_le_one, le_rfl⟩).2 hs.2⟩

theorem tau_surj {t : ℝ} (ht : t ∈ Icc T 1) : ∃ s ∈ Icc (0 : ℝ) 1, τ s = t := by
  have h1 := P.maps le_rfl zero_le_one le_rfl
  rw [P.zero, P.one] at h1
  obtain ⟨s, hs, h2⟩ := h1.symm ▸ ht
  exact ⟨s, hs, h2⟩

include hA hT

theorem part_tau (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : (A.part T 1).part a b = A.part (τ a) (τ b) := by
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  rcases hab.eq_or_lt with rfl | hab
  · exact arc_point (P.run a haI).symm
  refine arc_eq (arc_simple hA hT.1 hT.2 le_rfl) hA ha hab hb (hT.1.trans (tau_ge P haI).1) ((tau_lt P haI hbI).2 hab) (tau_ge P hbI).2
    (P.run a haI).symm ?_
  rw [← P.maps ha hab.le hb, image_image]
  exact image_congr fun s hs => (P.run s ⟨ha.trans hs.1, hs.2.trans hb⟩).symm

theorem lands_tau (hs : s ∈ Ioc (0 : ℝ) 1) : LandsAt (A.part T 1) s ↔ LandsAt A (τ s) := by
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hB := arc_simple hA hT.1 hT.2 le_rfl
  rw [landsAt_iff hB hs.2, landsAt_iff hA (tau_ge P hsI).2]
  constructor
  · rintro ⟨a, ha, h⟩
    have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans hs.2⟩
    refine ⟨τ a, ⟨hT.1.trans (tau_ge P haI).1, (tau_lt P haI hsI).2 ha.2⟩, fun u hu => ?_⟩
    obtain ⟨u, huI, rfl⟩ := tau_surj P ⟨(tau_ge P haI).1.trans hu.1.le, hu.2.le.trans (tau_ge P hsI).2⟩
    rw [P.run u huI]; exact h u ⟨(tau_lt P haI huI).1 hu.1, (tau_lt P huI hsI).1 hu.2⟩
  · rintro ⟨a, ha, h⟩
    have h0 : T < τ s := by have := (tau_lt P ⟨le_rfl, zero_le_one⟩ hsI).2 hs.1; rwa [P.zero] at this
    obtain ⟨c, hcI, hc⟩ := tau_surj P (t := max a T) ⟨le_max_right _ _, (max_lt ha.2 h0).le.trans (tau_ge P hsI).2⟩
    refine ⟨c, ⟨hcI.1, (tau_lt P hcI hsI).1 (by rw [hc]; exact max_lt ha.2 h0)⟩, fun u hu => ?_⟩
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hcI.1.trans hu.1.le, hu.2.le.trans hs.2⟩
    rw [← P.run u huI]
    exact h _ ⟨(le_max_left a T).trans_lt (hc ▸ (tau_lt P hcI huI).2 hu.1), (tau_lt P huI hsI).2 hu.2⟩

theorem acc_tau (hs : s ∈ Ioc (0 : ℝ) 1) : AccAt (A.part T 1) s ↔ AccAt A (τ s) := by
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have h0 : T < τ s := by have := (tau_lt P ⟨le_rfl, zero_le_one⟩ hsI).2 hs.1; rwa [P.zero] at this
  constructor
  · intro h a ha
    obtain ⟨c, hcI, hc⟩ := tau_surj P (t := max a T) ⟨le_max_right _ _, (max_lt ha h0).le.trans (tau_ge P hsI).2⟩
    obtain ⟨u, hu, h1, x, hx⟩ := h c ((tau_lt P hcI hsI).1 (by rw [hc]; exact max_lt ha h0))
    have h2 : u ∈ Ioc (0 : ℝ) 1 := ⟨hcI.1.trans_lt hu.1, hu.2.le.trans hs.2⟩
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨h2.1.le, h2.2⟩
    exact ⟨τ u, ⟨(le_max_left a T).trans_lt (hc ▸ (tau_lt P hcI huI).2 hu.1), (tau_lt P huI hsI).2 hu.2⟩, (lands_tau hA hT P h2).1 h1, x,
      (P.run u huI).trans hx⟩
  · intro h a ha
    have hmI : max a 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, (max_lt ha hs.1).le.trans hs.2⟩
    obtain ⟨u, hu, h1, x, hx⟩ := h (τ (max a 0)) ((tau_lt P hmI hsI).2 (max_lt ha hs.1))
    obtain ⟨u, huI, rfl⟩ := tau_surj P ⟨(tau_ge P hmI).1.trans hu.1.le, hu.2.le.trans (tau_ge P hsI).2⟩
    have h3 := (tau_lt P hmI huI).1 hu.1
    exact ⟨u, ⟨(le_max_left _ _).trans_lt h3, (tau_lt P huI hsI).1 hu.2⟩, (lands_tau hA hT P ⟨(le_max_right _ _).trans_lt h3, huI.2⟩).2 h1, x,
      (P.run u huI).symm.trans hx⟩

/-- The hull of the later part with the longer stem. -/
theorem seen_tau {S S' : Curve} (hS : S'.trace = S.trace ∪ (A.part 0 T).trace) (hs : s ∈ Icc (0 : ℝ) 1) :
    seen S' (A.part T 1) s = seen S A (τ s) := by
  obtain ⟨h1, h2⟩ := tau_ge P hs
  ext z
  show pt z ∈ S'.trace ∪ _ ↔ pt z ∈ S.trace ∪ _
  rw [hS, part_tau hA hT P le_rfl hs.1 hs.2, P.zero, N15_1.trace_part A le_rfl hT.1 hT.2.le, N15_1.trace_part A hT.1 h1 h2,
    N15_1.trace_part A le_rfl (hT.1.trans h1) h2, union_assoc, ← image_union, Icc_union_Icc_eq_Icc hT.1 h1]

theorem cut_tau {k : ℝ} {g : HField} {r : ℝ} {σ : Side} {S S' : Curve} {t u : ℝ} {f h Φ : ℂ → ℂ} {θ η ϕ : ℂ → ℝ} {Z : Set ℂ} {Y : ℝ}
    (hS : S'.trace = S.trace ∪ (A.part 0 T).trace) (ha : 0 ≤ a) (hau : a < u) (hut : u < t) (ht : t ≤ 1)
    (hc : CutBoth k g r σ S A (τ a) (τ t) (τ u) f θ h η Φ ϕ Z Y) : CutBoth k g r σ S' (A.part T 1) a t u f θ h η Φ ϕ Z Y := by
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hau.le, hut.le.trans ht⟩
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hau.le.trans hu.2⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hut.le, ht⟩
  have hm : ∀ s ∈ Ioo a u, τ s ∈ Ioo (τ a) (τ u) ∧ s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1.le, hs.2.le.trans hu.2⟩
    exact ⟨⟨(tau_lt P haI hsI).2 hs.1, (tau_lt P hsI hu).2 hs.2⟩, hsI⟩
  refine ⟨⟨?_, fun s hs x hx he => hc.bank _ (hm s hs).1 x hx (by rw [he, P.run s (hm s hs).2]), hc.tip, hc.cpt, hc.real, fun z hz => ?_, hc.comp, hc.arg⟩,
    fun s hs x hx he => hc.left _ (hm s hs).1 x hx (by rw [he, P.run s (hm s hs).2])⟩
  · rw [seen_tau hA hT P hS hu, ← P.run u hu]; exact hc.slit
  · obtain ⟨s, hs, he⟩ := hc.image z hz
    obtain ⟨s, hsI, rfl⟩ := tau_surj P ⟨(tau_ge P hu).1.trans hs.1, hs.2.trans (tau_ge P htI).2⟩
    exact ⟨s, ⟨(tau_le P hu hsI).1 hs.1, (tau_le P hsI htI).1 hs.2⟩, by rw [he, P.run s hsI]⟩

theorem restart_tau {C : Set Sample} {k : ℝ} {b : Steps} {g : HField} {r : ℝ} {S S' : Curve} {σ : Side} {t y q : ℝ}
    (hS : S'.trace = S.trace ∪ (A.part 0 T).trace) (h0 : 0 ≤ t) (htq : t ≤ q) (hq : q ≤ 1)
    (h : Restart C k b g r S A σ (τ t) y (τ q)) : Restart C k b g r S' (A.part T 1) σ t y q := by
  unfold Restart
  rw [seen_tau hA hT P hS ⟨h0, htq.trans hq⟩, part_tau hA hT P h0 htq hq]; exact h

end Tau

/-! ### The walk at a real point off the stem -/

variable {k : ℝ} {C : Set Sample} {b : Steps} {α : ℝ} {r : ℝ} {g : HField} {S S' A : Curve} {t₀ t₁ t : ℝ} {F : SphereMap}
  {T : Set Sph} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0} {σ : Side} {y : ℝ}

/-- `LandBoth` of node 67.1, which imports the definitions of this node. -/
def LandB (k : ℝ) (g : HField) (r : ℝ) (σ : Side) (S A : Curve) (t y : ℝ) : Prop :=
  ∀ a ∈ Ico (0 : ℝ) t, (A.part a t).openTrace ⊆ half → ∃ f θ', Tip r σ (seen S A t) y f θ' ∧
    ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧ ∃ h η Φ ϕ Z Y, CutBoth k g r σ S A a t u f θ' h η Φ ϕ Z Y

theorem LandB.landed (h : LandB k g r σ S A t y) : Landed k g r σ S A t y := fun a ha hup => by
  obtain ⟨f, θ, h1, h2⟩ := h a ha hup
  refine ⟨f, θ, h1, fun t₀ ht₀ => ?_⟩
  obtain ⟨u, hu, h3, a1, a2, a3, a4, a5, a6, h4⟩ := h2 t₀ ht₀
  exact ⟨u, hu, h3, a1, a2, a3, a4, a5, a6, h4.toCut⟩

/-- The landings of the later part. -/
theorem Flow0.landB (h : Flow0 k C b α r g S A t₀ t₁ F T w l f θ X κ) {T₀ : ℝ} (hT : T₀ ∈ Ico (0 : ℝ) 1) (h0 : t₀ ≤ T₀) {τ : ℝ → ℝ} (P : Tau A T₀ τ)
    (hS : S'.trace = S.trace ∪ (A.part 0 T₀).trace) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs1 : τ s ≤ t₁)
    (hfr : ∀ v ∈ Ioc T₀ (τ s), ¬ Hid S A t₀ v) (hy : A.run (τ s) = realPt y) (hσ : 0 < σ.sign * (y - r)) :
    LandB k g r σ S' (A.part T₀ 1) s y := by
  have hA := h.simple
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have h1 : τ s < 1 := by have := (tau_lt P hsI ⟨zero_le_one, le_rfl⟩).2 hs.2; rwa [P.one] at this
  have h2 : T₀ < τ s := by have := (tau_lt P ⟨le_rfl, zero_le_one⟩ hsI).2 hs.1; rwa [P.zero] at this
  intro a ha hup
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans hs.2.le⟩
  rw [arc_open (arc_simple hA hT.1 hT.2 le_rfl) ha.1 ha.2 hs.2.le] at hup
  obtain ⟨f', θ', h3, h4⟩ := h.land_both ⟨h0.trans_lt h2, hs1⟩ h1 hy hσ (h0.trans (tau_ge P haI).1) ((tau_lt P haI hsI).2 ha.2) (fun v hv => by
    obtain ⟨v, hvI, rfl⟩ := tau_surj P ⟨(tau_ge P haI).1.trans hv.1.le, hv.2.le.trans h1.le⟩
    rw [P.run v hvI]; exact hup ⟨v, ⟨(tau_lt P haI hvI).1 hv.1, (tau_lt P hvI hsI).1 hv.2⟩, rfl⟩)
    fun v hv => hfr v ⟨(tau_ge P haI).1.trans_lt hv.1, hv.2⟩
  refine ⟨f', θ', by rw [seen_tau hA hT P hS hsI]; exact h3, fun s₀ hs₀ => ?_⟩
  have hmI : max s₀ 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, (max_lt hs₀ hs.1).le.trans hs.2.le⟩
  obtain ⟨u, hu, h5, a1, a2, a3, a4, a5, a6, h6⟩ := h4 _ ((tau_lt P hmI hsI).2 (max_lt hs₀ hs.1))
  obtain ⟨u, huI, rfl⟩ := tau_surj P ⟨(tau_ge P haI).1.trans hu.1.le, hu.2.le.trans h1.le⟩
  have e1 := (tau_lt P haI huI).1 hu.1
  have e2 := (tau_lt P huI hsI).1 hu.2
  exact ⟨u, ⟨e1, e2⟩, (le_max_left _ _).trans_lt ((tau_lt P hmI huI).1 h5), a1, a2, a3, a4, a5, a6, cut_tau hA hT P hS ha.1 e1 e2 hs.2.le h6⟩

/-- **The walk at a real point off the stem.** The stem is taken up to the last contact `T₀`. -/
theorem Flow0.spot (h : Flow0 k C b α r g S A t₀ t₁ F T w l f θ X κ) (hsub : A.trace ⊆ closure half) (hfin : S.finish = A.start)
    (hyc : y ∉ b.changes) (hbv : b.valid) (ht : t ∈ Ioo t₀ t₁)
    (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hn : ¬ Hid S A t₀ t) (hoff : realPt y ∉ S.trace) :
    ∃ (S' A' : Curve) (t' : ℝ), Meet A A' t t' ∧ Ahead A A' t t' ∧ Spot C k α b g r S' A' σ t' y ∧ ¬ LineAt A' r t' y ∧
      LandB k g r σ S' A' t' y := by
  have hA := h.simple
  have ht1 : t < 1 := ht.2.trans_le h.clk.le_one
  have htI : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  obtain ⟨a, ha, hfree⟩ := near_free hn
  set T₀ := max a t₀ with hT₀
  have h0 : t₀ ≤ T₀ := le_max_right _ _
  have hTt : T₀ < t := max_lt ha ht.1
  have hT : T₀ ∈ Ico (0 : ℝ) 1 := ⟨h.clk.zero_le.trans h0, hTt.trans ht1⟩
  have hfr : ∀ v ∈ Ioc T₀ t, ¬ Hid S A t₀ v := fun v hv => hfree v ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩
  obtain ⟨τ, P⟩ := exists_tau hA hT
  obtain ⟨s, hsI, rfl⟩ := tau_surj P ⟨hTt.le, ht1.le⟩
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← P.zero] at hTt; exact (tau_lt P ⟨le_rfl, zero_le_one⟩ hsI).1 hTt,
    by rw [← P.one] at ht1; exact (tau_lt P hsI ⟨zero_le_one, le_rfl⟩).1 ht1⟩
  have hsm := arc_simple hA hT.1 hT.2 le_rfl
  have hp0 : S.finish = (A.part 0 T₀).start := by rw [N47_3Fin.run_part_zero]; exact hfin
  have hS : (S.join (A.part 0 T₀)).trace = S.trace ∪ (A.part 0 T₀).trace := N7_3Fin.trace_join hp0
  have hrun : (A.part T₀ 1).run s = realPt y := (P.run s hsI).symm.trans hy
  have hLB : ∀ u ∈ Ioc (0 : ℝ) s, ∀ x : ℝ, A.run (τ u) = realPt x → 0 < σ.sign * (x - r) → LandB k g r σ (S.join (A.part 0 T₀)) (A.part T₀ 1) u x :=
    fun u hu x hx hxσ => by
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans hs.2.le⟩
      have h3 : τ u ≤ τ s := (tau_le P huI hsI).2 hu.2
      exact h.landB hT h0 P hS ⟨hu.1, hu.2.trans_lt hs.2⟩ (h3.trans ht.2.le) (fun v hv => hfr v ⟨hv.1, hv.2.trans h3⟩) hx hxσ
  -- the walk does not run along the line
  have hline : ¬ LineAt (A.part T₀ 1) r s y := fun hl => by
    rcases h.arr htI ht1 hn with h3 | h3
    · exact line_not_lands hsm hs.2.le hl ((lands_tau hA hT P ⟨hs.1, hs.2.le⟩).2 h3)
    · exact line_not_acc hsm hs.2.le hl ((acc_tau hA hT P ⟨hs.1, hs.2.le⟩).2 h3)
  have hside : ∀ᶠ u in 𝓝 s, 0 < σ.sign * ((value ((A.part T₀ 1).run u)).re - r) :=
    (re_cont _ hrun).eventually ((isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))).mem_nhds hσ)
  obtain ⟨e, he, hside'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds (s := Iio s) hside)
  have hre : ∀ x : ℝ, (value (realPt x)).re = x := fun x => Complex.ofReal_re x
  have hgo := h.go hyc hbv ht hy hσ hn
  refine ⟨S.join (A.part 0 T₀), A.part T₀ 1, s, ?_, ?_, ?_, hline, hLB s ⟨hs.1, le_rfl⟩ y hy hσ⟩
  · exact ⟨T₀, ⟨hT.1, hTt⟩, 0, ⟨le_rfl, hs.1⟩, by rw [part_tau hA hT P le_rfl hs.1.le hs.2.le, P.zero]⟩
  · exact ⟨1, ⟨ht1, le_rfl⟩, 1, ⟨hs.2, le_rfl⟩, by rw [part_tau hA hT P hs.1.le hs.2.le le_rfl, P.one]⟩
  · refine ⟨hsm, ?_, hs, hrun, ?_, hσ, ?_, fun _ => (hLB s ⟨hs.1, le_rfl⟩ y hy hσ).landed, fun _ => ?_, Or.inr ⟨hgo.1, ?_⟩⟩
    · rw [N15_1.trace_part A hT.1 hT.2.le le_rfl]
      exact (image_mono (Icc_subset_Icc hT.1 le_rfl)).trans hsub
    · rw [hS]
      rintro (h3 | h3)
      · exact hoff h3
      · rw [N15_1.trace_part A le_rfl hT.1 hT.2.le] at h3
        obtain ⟨v, hv, h4⟩ := h3
        exact (hv.2.trans_lt hTt).ne (hA ⟨hv.1, hv.2.trans hT.2.le⟩ ⟨hT.1.trans hTt.le, ht1.le⟩ (h4.trans hy.symm))
    · rcases h.arr htI ht1 hn with h3 | h3
      · exact Or.inl ((lands_tau hA hT P ⟨hs.1, hs.2.le⟩).2 h3)
      · exact Or.inr (Or.inr ((acc_tau hA hT P ⟨hs.1, hs.2.le⟩).2 h3))
    · refine ⟨max e 0, max_lt he hs.1, fun u hu hl x hx => ?_⟩
      have h3 := hside' ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
      have h4 : 0 < σ.sign * ((value ((A.part T₀ 1).run u)).re - r) := h3
      rw [hx, hre] at h4
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨(le_max_right _ _).trans hu.1.le, hu.2.le.trans hs.2.le⟩
      exact ⟨h4, (hLB u ⟨(le_max_right _ _).trans_lt hu.1, hu.2.le⟩ x ((P.run u huI).trans hx) h4).landed⟩
    · obtain ⟨q, hq, g1, g2⟩ := hgo.2
      obtain ⟨q, hqI, rfl⟩ := tau_surj P ⟨hTt.le.trans hq.1.le, hq.2⟩
      have hsq := (tau_lt P hsI hqI).1 hq.1
      refine ⟨q, ⟨hsq, hqI.2⟩, fun h3 => ?_, fun h3 => ?_⟩
      · refine restart_tau hA hT P hS hs.1.le hsq.le hqI.2 (g1 (Or.inl ?_))
        exact (lands_tau hA hT P ⟨hs.1, hs.2.le⟩).1 (h3.resolve_right hline)
      · obtain ⟨g3, a', ha', g4⟩ := g2 ((acc_tau hA hT P ⟨hs.1, hs.2.le⟩).1 h3)
        refine ⟨g3, ?_⟩
        have hm : max a' T₀ < τ s := max_lt ha' hTt
        obtain ⟨a'', haI, ha''⟩ := tau_surj P (t := max a' T₀) ⟨le_max_right _ _, hm.le.trans ht1.le⟩
        refine ⟨a'', (tau_lt P haI hsI).1 (ha'' ▸ hm), fun u hu hl x hx => ?_⟩
        have huI : u ∈ Icc (0 : ℝ) 1 := ⟨haI.1.trans hu.1.le, hu.2.le.trans hs.2.le⟩
        have hu0 : u ∈ Ioc (0 : ℝ) 1 := ⟨haI.1.trans_lt hu.1, huI.2⟩
        refine restart_tau hA hT P hS huI.1 (hu.2.trans hsq).le hqI.2 (g4 (τ u) ⟨?_, (tau_lt P huI hsI).2 hu.2⟩ ((lands_tau hA hT P hu0).1 hl) x
          ((P.run u huI).trans hx))
        exact (le_max_left a' T₀).trans_lt (ha'' ▸ (tau_lt P haI huI).2 hu.1)

end IGBlueprint.Lib.N65_4Fin
