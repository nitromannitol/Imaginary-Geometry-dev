import LQGMetric.Papers.GM.S2.Bilip
import Mathlib.Analysis.Complex.AbsMax

/-! Members of the records of block Q: a conformal automorphism of a round annulus which keeps
the outer circle outer is a rotation. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open LQGMetric

namespace IGBlueprint.Lib.N78_Member

def A (s t : ℝ) : Set ℂ := {z | s < ‖z‖ ∧ ‖z‖ < t}

lemma isOpen_A (s t : ℝ) : IsOpen (A s t) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma isPreconnected_A {s t : ℝ} (hs : 0 ≤ s) : IsPreconnected (A s t) := by
  have he : A s t = (LQGMetric.Blueprint.annulus (0:ℂ) s t : Set ℂ) := by
    ext z
    change (s < ‖z‖ ∧ ‖z‖ < t) ↔ _
    simp [LQGMetric.Blueprint.annulus, sub_zero]
  exact he.symm ▸ GM.Bilip.isPreconnected_annulus_zero hs

lemma isCompact_cA (s t : ℝ) : IsCompact {z : ℂ | s ≤ ‖z‖ ∧ ‖z‖ ≤ t} := by
  refine (isCompact_closedBall (0:ℂ) t).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
  simpa using hz.2

/-- A holomorphic function which is at most `1 + η` near both circles is at most `1`. -/
lemma norm_le_one {ρ : ℝ} (h0 : 0 < ρ) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (A ρ 1))
    (hb : ∀ η > (0:ℝ), ∃ s t : ℝ, ρ < s ∧ t < 1 ∧
      (∀ z ∈ A ρ 1, ‖z‖ ≤ s → ‖h z‖ ≤ 1 + η) ∧ (∀ z ∈ A ρ 1, t ≤ ‖z‖ → ‖h z‖ ≤ 1 + η)) :
    ∀ z ∈ A ρ 1, ‖h z‖ ≤ 1 := by
  intro z0 hz0
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨s, t, hs, ht, hin, hout⟩ := hb η hη
  set s' := (ρ + min s ‖z0‖) / 2 with hs'
  set t' := (1 + max t ‖z0‖) / 2 with ht'
  have h1 : ρ < min s ‖z0‖ := lt_min hs hz0.1
  have h2 : max t ‖z0‖ < 1 := max_lt ht hz0.2
  have hs1 : ρ < s' := by rw [hs']; linarith
  have hs2 : s' < min s ‖z0‖ := by rw [hs']; linarith
  have ht1 : max t ‖z0‖ < t' := by rw [ht']; linarith
  have ht2 : t' < 1 := by rw [ht']; linarith
  have hsub : {z : ℂ | s' ≤ ‖z‖ ∧ ‖z‖ ≤ t'} ⊆ A ρ 1 := fun z hz =>
    ⟨hs1.trans_le hz.1, hz.2.trans_lt ht2⟩
  have hcl : closure (A s' t') ⊆ {z : ℂ | s' ≤ ‖z‖ ∧ ‖z‖ ≤ t'} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩) (isCompact_cA _ _).isClosed
  have hd' : DiffContOnCl ℂ h (A s' t') :=
    ⟨hd.mono fun z hz => hsub ⟨hz.1.le, hz.2.le⟩, (hd.continuousOn).mono (hcl.trans hsub)⟩
  have hbd : Bornology.IsBounded (A s' t') :=
    (isCompact_cA s' t').isBounded.subset fun z hz => ⟨hz.1.le, hz.2.le⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd' (fun z hz => ?_)
    (subset_closure ⟨hs2.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt ht1⟩)
  rw [(isOpen_A s' t').frontier_eq] at hz
  have hz' := hcl hz.1
  rcases hz'.1.lt_or_eq with hlt | heq
  · have : ‖z‖ = t' := le_antisymm hz'.2 (not_lt.1 fun hc => hz.2 ⟨hlt, hc⟩)
    exact hout z (hsub hz') (this ▸ ((le_max_left _ _).trans ht1.le))
  · exact hin z (hsub hz') (heq ▸ (hs2.le.trans (min_le_left _ _)))

/-- The annulus lemma. -/
theorem annulus_rotation {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {ψ φ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (A ρ 1)) (hm : MapsTo ψ (A ρ 1) (A ρ 1))
    (hφm : MapsTo φ (A ρ 1) (A ρ 1)) (hφc : ContinuousOn φ (A ρ 1))
    (hr : ∀ w ∈ A ρ 1, ψ (φ w) = w) (hl : ∀ z ∈ A ρ 1, φ (ψ z) = z)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ A ρ 1) (hz1 : Tendsto (fun n => ‖z n‖) atTop (𝓝 1))
    (hψ1 : Tendsto (fun n => ‖ψ (z n)‖) atTop (𝓝 1)) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ w ∈ A ρ 1, ψ w = κ * w := by
  have proper : ∀ a b : ℝ, ρ < a → b < 1 → ∃ a' b' : ℝ, ρ < a' ∧ b' < 1 ∧
      ∀ u ∈ A ρ 1, a ≤ ‖ψ u‖ → ‖ψ u‖ ≤ b → a' ≤ ‖u‖ ∧ ‖u‖ ≤ b' := by
    intro a b ha hb
    have hsub : {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} ⊆ A ρ 1 := fun w hw =>
      ⟨ha.trans_le hw.1, hw.2.trans_lt hb⟩
    have hK : IsCompact (φ '' {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}) :=
      (isCompact_cA a b).image_of_continuousOn (hφc.mono hsub)
    rcases (φ '' {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}).eq_empty_or_nonempty with he | hne
    · refine ⟨(ρ + 1) / 2, (ρ + 1) / 2, by linarith, by linarith, fun u hu h2 h3 => ?_⟩
      have : u ∈ φ '' {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := ⟨ψ u, ⟨h2, h3⟩, hl u hu⟩
      rw [he] at this
      exact this.elim
    · obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
      obtain ⟨q, hq, hqmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      have mem : ∀ x ∈ φ '' {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}, x ∈ A ρ 1 := by
        rintro x ⟨w, hw, rfl⟩
        exact hφm (hsub hw)
      refine ⟨‖p‖, ‖q‖, (mem p hp).1, (mem q hq).2, fun u hu h2 h3 => ?_⟩
      have : u ∈ φ '' {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := ⟨ψ u, ⟨h2, h3⟩, hl u hu⟩
      exact ⟨hpmin this, hqmax this⟩
  have side : ∀ (S : Set ℂ) (a b : ℝ), a ≤ b → IsPreconnected S → S ⊆ A ρ 1 →
      (∀ u ∈ S, ¬(a ≤ ‖ψ u‖ ∧ ‖ψ u‖ ≤ b)) → (∀ u ∈ S, ‖ψ u‖ < a) ∨ (∀ u ∈ S, b < ‖ψ u‖) := by
    intro S a b hab hS hSA hno
    have hc : ContinuousOn (fun u => ‖ψ u‖) S := (hψ.continuousOn.mono hSA).norm
    by_contra hcon
    rw [not_or] at hcon
    push Not at hcon
    obtain ⟨⟨u, hu, hau⟩, v, hv, hvb⟩ := hcon
    have hbu : b < ‖ψ u‖ := not_le.1 fun hc => hno u hu ⟨hau, hc⟩
    have hva : ‖ψ v‖ < a := not_le.1 fun hc => hno v hv ⟨hc, hvb⟩
    have hIVT := (hS.image _ hc).Icc_subset (mem_image_of_mem _ hv) (mem_image_of_mem _ hu)
    obtain ⟨x, hx, hxa⟩ := hIVT ⟨hva.le, hab.trans hbu.le⟩
    exact hno x hx ⟨hxa.symm.le, hxa.le.trans hab⟩
  have outer : ∀ b : ℝ, ρ < b → b < 1 → ∃ t : ℝ, ρ < t ∧ t < 1 ∧
      ∀ u ∈ A ρ 1, t < ‖u‖ → b < ‖ψ u‖ := by
    intro b hb hb1
    obtain ⟨a', b', ha', hb', hp⟩ := proper ((ρ + b) / 2) b (by linarith) hb1
    set t := max b' ((ρ + 1) / 2) with ht
    have ht1 : ρ < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ht2 : t < 1 := max_lt hb' (by linarith)
    have hsub : A t 1 ⊆ A ρ 1 := fun u hu => ⟨ht1.trans hu.1, hu.2⟩
    refine ⟨t, ht1, ht2, fun u hu htu => ?_⟩
    have hno : ∀ v ∈ A t 1, ¬((ρ + b) / 2 ≤ ‖ψ v‖ ∧ ‖ψ v‖ ≤ b) := fun v hv h => by
      have := (hp v (hsub hv) h.1 h.2).2
      exact absurd (this.trans (le_max_left _ _)) (not_le.2 hv.1)
    rcases side (A t 1) _ b (by linarith) (isPreconnected_A (h0.trans ht1).le) hsub hno with h | h
    · exfalso
      obtain ⟨n, hn1, hn2⟩ := ((hz1.eventually_const_lt ht2).and
        (hψ1.eventually_const_lt hb1)).exists
      have := h (z n) ⟨hn1, (hz n).2⟩
      linarith
    · exact h u ⟨htu, hu.2⟩
  have inner : ∀ a : ℝ, ρ < a → a < 1 → ∃ s : ℝ, ρ < s ∧
      ∀ u ∈ A ρ 1, ‖u‖ < s → ‖ψ u‖ < a := by
    intro a ha ha1
    set b := (a + 1) / 2 with hb
    have hab : a ≤ b := by rw [hb]; linarith
    have hb1 : b < 1 := by rw [hb]; linarith
    obtain ⟨a', b', ha', hb', hp⟩ := proper a b ha hb1
    obtain ⟨t, ht1, ht2, hout⟩ := outer b (ha.trans_le hab) hb1
    set s := min a' ((ρ + 1) / 2) with hs
    have hs1 : ρ < s := lt_min ha' (by linarith)
    have hs2 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hsub : A ρ s ⊆ A ρ 1 := fun u hu => ⟨hu.1, hu.2.trans hs2⟩
    have hno : ∀ v ∈ A ρ s, ¬(a ≤ ‖ψ v‖ ∧ ‖ψ v‖ ≤ b) := fun v hv h => by
      have := (hp v (hsub hv) h.1 h.2).1
      exact absurd ((min_le_left _ _).trans this) (not_le.2 hv.2)
    rcases side (A ρ s) a b hab (isPreconnected_A h0.le) hsub hno with h | h
    · exact ⟨s, hs1, fun u hu hus => h u ⟨hu.1, hus⟩⟩
    exfalso
    have hmid : {u : ℂ | s ≤ ‖u‖ ∧ ‖u‖ ≤ t} ⊆ A ρ 1 := fun u hu =>
      ⟨hs1.trans_le hu.1, hu.2.trans_lt ht2⟩
    have hmin : ∃ m, ρ < m ∧ ∀ u : ℂ, s ≤ ‖u‖ → ‖u‖ ≤ t → m ≤ ‖ψ u‖ := by
      rcases {u : ℂ | s ≤ ‖u‖ ∧ ‖u‖ ≤ t}.eq_empty_or_nonempty with he | hne
      · refine ⟨1, h1, fun u h2 h3 => ?_⟩
        have : u ∈ {u : ℂ | s ≤ ‖u‖ ∧ ‖u‖ ≤ t} := ⟨h2, h3⟩
        rw [he] at this
        exact this.elim
      · obtain ⟨p, hp, hpmin⟩ := (isCompact_cA s t).exists_isMinOn hne
          (hψ.continuousOn.mono hmid).norm
        exact ⟨‖ψ p‖, (hm (hmid hp)).1, fun u h2 h3 => hpmin ⟨h2, h3⟩⟩
    obtain ⟨m, hm1, hmin⟩ := hmin
    set r := (ρ + min m b) / 2 with hr'
    have hmb : ρ < min m b := lt_min hm1 (ha.trans_le hab)
    have hr1 : ρ < r := by rw [hr']; linarith
    have hr2 : r < min m b := by rw [hr']; linarith
    have hnr : ‖(r:ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (h0.trans hr1).le]
    have hw : (r:ℂ) ∈ A ρ 1 := by
      refine ⟨by rwa [hnr], ?_⟩
      rw [hnr]
      exact hr2.trans_le ((min_le_right _ _).trans hb1.le)
    have hu := hφm hw
    have hψu : ‖ψ (φ r)‖ = r := by rw [hr _ hw, hnr]
    have hrb : r < b := hr2.trans_le (min_le_right _ _)
    rcases lt_or_ge ‖φ r‖ s with hlt | hge
    · have := h (φ r) ⟨hu.1, hlt⟩
      linarith
    rcases lt_or_ge t ‖φ r‖ with hlt | hle
    · have := hout (φ r) hu hlt
      linarith
    have := hmin (φ r) hge hle
    have := hr2.trans_le (min_le_left _ _)
    linarith
  have hz0 : ∀ u ∈ A ρ 1, u ≠ 0 := fun u hu => norm_pos_iff.1 (h0.trans hu.1)
  set q : ℂ → ℂ := fun u => ψ u / u with hq
  have hqd : DifferentiableOn ℂ q (A ρ 1) := hψ.div differentiableOn_id hz0
  have hqi : DifferentiableOn ℂ (fun u => u / ψ u) (A ρ 1) :=
    differentiableOn_id.div hψ fun u hu => hz0 _ (hm hu)
  have bounds : ∀ η > (0:ℝ), ∃ s t : ℝ, ρ < s ∧ t < 1 ∧ s ≤ ρ * (1 + η) ∧
      (1 + η)⁻¹ ≤ t ∧
      (∀ u ∈ A ρ 1, ‖u‖ ≤ s → ‖ψ u‖ ≤ ρ * (1 + η)) ∧
      (∀ u ∈ A ρ 1, t ≤ ‖u‖ → (1 + η)⁻¹ ≤ ‖ψ u‖) := by
    intro η hη
    have hρη : ρ < ρ * (1 + η) := by nlinarith
    have hinv : (1 + η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    set a := min (ρ * (1 + η)) ((ρ + 1) / 2) with ha
    set b := max (1 + η)⁻¹ ((ρ + 1) / 2) with hb
    have ha1 : ρ < a := lt_min hρη (by linarith)
    have ha2 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hb1 : ρ < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hb2 : b < 1 := max_lt hinv (by linarith)
    obtain ⟨s, hs, hin⟩ := inner a ha1 ha2
    obtain ⟨t, ht1, ht2, hout⟩ := outer b hb1 hb2
    set s' := (ρ + min s (ρ * (1 + η))) / 2 with hs'
    set t' := (1 + max t (1 + η)⁻¹) / 2 with ht'
    have h2 : ρ < min s (ρ * (1 + η)) := lt_min hs hρη
    have h3 : max t (1 + η)⁻¹ < 1 := max_lt ht2 hinv
    have hs'2 : s' < min s (ρ * (1 + η)) := by rw [hs']; linarith
    have ht'2 : max t (1 + η)⁻¹ < t' := by rw [ht']; linarith
    refine ⟨s', t', by rw [hs']; linarith, by rw [ht']; linarith,
      hs'2.le.trans (min_le_right _ _), (le_max_right _ _).trans ht'2.le,
      fun u hu hus => ?_, fun u hu hut => ?_⟩
    · exact (hin u hu (hus.trans_lt (hs'2.trans_le (min_le_left _ _)))).le.trans (min_le_left _ _)
    · exact (le_max_left _ _).trans
        (hout u hu (lt_of_lt_of_le ((le_max_left _ _).trans_lt ht'2) hut)).le
  have hq1 : ∀ u ∈ A ρ 1, ‖q u‖ ≤ 1 := by
    refine norm_le_one h0 hqd fun η hη => ?_
    obtain ⟨s, t, hs, ht, -, hti, hin, -⟩ := bounds η hη
    refine ⟨s, t, hs, ht, fun u hu hus => ?_, fun u hu hut => ?_⟩
    · rw [hq]; dsimp only; rw [norm_div, div_le_iff₀ (h0.trans hu.1)]
      calc ‖ψ u‖ ≤ ρ * (1 + η) := hin u hu hus
        _ ≤ (1 + η) * ‖u‖ := by rw [mul_comm]; gcongr; exact hu.1.le
    · rw [hq]; dsimp only; rw [norm_div, div_le_iff₀ (h0.trans hu.1)]
      have h3 : (1:ℝ) ≤ (1 + η) * ‖u‖ := by
        have := mul_le_mul_of_nonneg_left (hti.trans hut) (show (0:ℝ) ≤ 1 + η by linarith)
        rwa [mul_inv_cancel₀ (by linarith : (1:ℝ) + η ≠ 0)] at this
      exact (hm hu).2.le.trans h3
  have hq2 : ∀ u ∈ A ρ 1, ‖u / ψ u‖ ≤ 1 := by
    refine norm_le_one h0 hqi fun η hη => ?_
    obtain ⟨s, t, hs, ht, hsi, -, -, hout⟩ := bounds η hη
    refine ⟨s, t, hs, ht, fun u hu hus => ?_, fun u hu hut => ?_⟩
    · rw [norm_div, div_le_iff₀ (h0.trans (hm hu).1)]
      calc ‖u‖ ≤ ρ * (1 + η) := hus.trans hsi
        _ ≤ (1 + η) * ‖ψ u‖ := by rw [mul_comm]; gcongr; exact (hm hu).1.le
    · rw [norm_div, div_le_iff₀ (h0.trans (hm hu).1)]
      have h3 : (1:ℝ) ≤ (1 + η) * ‖ψ u‖ := by
        have := mul_le_mul_of_nonneg_left (hout u hu hut) (show (0:ℝ) ≤ 1 + η by linarith)
        rwa [mul_inv_cancel₀ (by linarith : (1:ℝ) + η ≠ 0)] at this
      exact hu.2.le.trans h3
  have hq3 : ∀ u ∈ A ρ 1, ‖q u‖ = 1 := by
    intro u hu
    refine le_antisymm (hq1 u hu) ?_
    have h2 := hq2 u hu
    rw [norm_div, div_le_one (h0.trans (hm hu).1)] at h2
    rw [hq]; dsimp only; rw [norm_div, one_le_div (h0.trans hu.1)]
    exact h2
  have hu0 := hz 0
  refine ⟨q (z 0), hq3 _ hu0, fun w hw => ?_⟩
  have hmax : IsMaxOn (norm ∘ q) (A ρ 1) (z 0) := fun u hu => by
    show ‖q u‖ ≤ ‖q (z 0)‖
    rw [hq3 u hu, hq3 _ hu0]
  have := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_A h0.le)
    (isOpen_A _ _) hqd hu0 hmax hw
  have hw0 := hz0 w hw
  have h' : q w = q (z 0) := this
  rw [← h']
  show ψ w = ψ w / w * w
  rw [div_mul_cancel₀ _ hw0]

end IGBlueprint.Lib.N78_Member
