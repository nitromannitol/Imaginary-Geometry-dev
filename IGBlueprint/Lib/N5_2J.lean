import IGBlueprint.Lib.N5_2G
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Pockets

/-!
# Node 5.2, clause 2: the join inside a pocket (deterministic part)

IG.tex 2037-2054: inside a strict excursion `p` of the first curve, the second curve first meets
the first one on the bank of `p` opposite to the real base, and then follows it. Deterministic
part: a first contact of two regular paths with infinite lifetimes at a point of `H` lying on the
opposite bank of a pocket of the first completed curve, with agreement as curves afterwards, gives
`JoinsInside` (`joinsInside_of`).

* `ct_run_lt`, `ct_run_one`, `ct_run_inj`: the completed curve of an injective path is injective
  on `[0,1)` and ends at the pole.
* `exists_of_mem_openTrace_part`: a point of the open trace of `c.part a b` is `c.run s` with
  `a < s < b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-! ### The completed curve on `[0,1)` -/

/-- A time `s < 1` of the completed curve is the clock time of a parameter `u < 1`, and the curve
there is the path at `u / (1 - u)`. -/
theorem ct_run_lt {η : ℝ≥0 → ℂ} (hr : Regular η ⊤) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ u : I, (u : ℝ) < 1 ∧ ((Phi (rawOf (ctFun η ⊤)) u : I) : ℝ) = s ∧
      (completedTrace η ⊤).run s = pt (η ((u : ℝ) / (1 - u)).toNNReal) := by
  have hF := continuousOn_ctFun hr
  have hL := clock_pos hr
  obtain ⟨u, hu⟩ := Phi_surj (rawOf (ctFun η ⊤)) hL ⟨s, hs0, hs1.le⟩
  have hu1 : (u : ℝ) < 1 := by
    refine lt_of_le_of_ne u.2.2 fun h => ?_
    have h1 : u = 1 := Subtype.ext h
    rw [h1, Phi_one _ hL] at hu
    have h2 : ((1 : I) : ℝ) = s := congrArg Subtype.val hu
    rw [Set.Icc.coe_one] at h2
    linarith
  have hs : s = ((Phi (rawOf (ctFun η ⊤)) u : I) : ℝ) := by rw [hu]
  refine ⟨u, hu1, hs.symm, ?_⟩
  rw [hs, completedTrace_eq, run_Phi hF hL, ctFun_lt hu1]

/-- The completed curve ends at the pole. -/
theorem ct_run_one {η : ℝ≥0 → ℂ} (hr : Regular η ⊤) : (completedTrace η ⊤).run 1 = pole := by
  have h := run_Phi (continuousOn_ctFun hr) (clock_pos hr) 1
  rw [Phi_one _ (clock_pos hr), Set.Icc.coe_one, ctFun_one] at h
  rw [completedTrace_eq]
  exact h

/-- **The completed curve of an injective path is injective on `[0,1)`.** -/
theorem ct_run_inj {η : ℝ≥0 → ℂ} (hr : Regular η ⊤) (hinj : Function.Injective η) {s s' : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hs0' : 0 ≤ s') (hs1' : s' < 1)
    (he : (completedTrace η ⊤).run s = (completedTrace η ⊤).run s') : s = s' := by
  obtain ⟨u, hu1, hus, hrun⟩ := ct_run_lt hr hs0 hs1
  obtain ⟨u', hu1', hus', hrun'⟩ := ct_run_lt hr hs0' hs1'
  rw [hrun, hrun'] at he
  have h1 := hinj (OnePoint.coe_injective he)
  have hA : (0 : ℝ) ≤ (u : ℝ) / (1 - u) := div_nonneg u.2.1 (by linarith)
  have hB : (0 : ℝ) ≤ (u' : ℝ) / (1 - u') := div_nonneg u'.2.1 (by linarith)
  have h2 := congrArg NNReal.toReal h1
  rw [Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hB,
    div_eq_div_iff (sub_pos.2 hu1).ne' (sub_pos.2 hu1').ne'] at h2
  have h3 : (u : ℝ) = u' := by linear_combination h2
  have h4 : u = u' := Subtype.ext h3
  rw [← hus, ← hus', h4]

/-! ### Points of the open trace of a part -/

/-- **A point of the open trace of `c.part a b`** is `c.run s` with `a < s < b`. -/
theorem exists_of_mem_openTrace_part (c : Curve) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hne : c.run a ≠ c.run b) {x : Sph} (hx : x ∈ (c.part a b).openTrace) :
    ∃ s ∈ Ioo a b, c.run s = x := by
  have hx' : x ∈ (c.part a b).run '' Ioo 0 1 := hx
  obtain ⟨r, hr, rfl⟩ := hx'
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → Sph, F = fun s => c.run (a + (b - a) * s) := ⟨_, rfl⟩
  have hpart : c.part a b = Curve.ofFun F := by
    rw [hFdef]
    rfl
  have hba : 0 < b - a := sub_pos.2 hab
  have hmap : MapsTo (fun s : ℝ => a + (b - a) * s) I I := fun s hs => by
    have h1 := mul_le_mul_of_nonneg_left hs.2 hba.le
    have h2 := mul_nonneg hba.le hs.1
    show 0 ≤ a + (b - a) * s ∧ a + (b - a) * s ≤ 1
    constructor <;> linarith
  have hF : ContinuousOn F I := by
    rw [hFdef]
    exact (N1_2.continuousOn_run c).comp
      (by fun_prop : Continuous fun s : ℝ => a + (b - a) * s).continuousOn hmap
  have hF0 : F 0 = c.run a := by
    rw [hFdef]
    simp
  have hF1 : F 1 = c.run b := by
    rw [hFdef]
    simp
  have hL : 0 < Curve.clock (rawOf F) 1 := by
    rcases (clock_nonneg (rawOf F) 1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h01 := eq_of_clock_eq (rawOf F) (I_le.2 (by simp)) ((clock_zero _).trans h)
      rw [show rawOf F 0 = F ((0 : I) : ℝ) from N1_2.ofFun_spec hF 0,
        show rawOf F 1 = F ((1 : I) : ℝ) from N1_2.ofFun_spec hF 1, Set.Icc.coe_one,
        Set.Icc.coe_zero, hF0, hF1] at h01
      exact hne h01
  have hrI : r ∈ I := ⟨hr.1.le, hr.2.le⟩
  obtain ⟨u, hu⟩ := Phi_surj (rawOf F) hL ⟨r, hrI⟩
  have hu0 : (0 : ℝ) < u := by
    refine lt_of_le_of_ne u.2.1 fun h => ?_
    have h1 : u = 0 := Subtype.ext h.symm
    rw [h1, Phi_zero _ hL] at hu
    have h2 : ((0 : I) : ℝ) = r := congrArg Subtype.val hu
    rw [Set.Icc.coe_zero] at h2
    linarith [hr.1]
  have hu1 : (u : ℝ) < 1 := by
    refine lt_of_le_of_ne u.2.2 fun h => ?_
    have h1 : u = 1 := Subtype.ext h
    rw [h1, Phi_one _ hL] at hu
    have h2 : ((1 : I) : ℝ) = r := congrArg Subtype.val hu
    rw [Set.Icc.coe_one] at h2
    linarith [hr.2]
  have hm1 := mul_pos hba hu0
  have hm2 := mul_lt_mul_of_pos_left hu1 hba
  refine ⟨a + (b - a) * u, ⟨by linarith, by linarith⟩, ?_⟩
  have hr' : r = ((Phi (rawOf F) u : I) : ℝ) := by rw [hu]
  rw [hr', hpart, run_Phi hF hL u, hFdef]

/-! ### The join inside a pocket -/

/-- **Clause 2 of `n5_2`, deterministic part.** A first meeting at a point of `H` on the bank of a
pocket of the first completed curve opposite to its base, with agreement as curves afterwards and
infinite lifetimes, is a join inside the pocket. -/
theorem joinsInside_of {η₁ η₂ : ℝ≥0 → ℂ} (h₁ : Regular η₁ ⊤) (h₂ : Regular η₂ ⊤)
    (h0₁ : η₁ 0 ∉ H) (h0₂ : η₂ 0 ∉ H) (hinj : Function.Injective η₁) {s₀ t₀ : ℝ≥0}
    (hst : η₁ s₀ = η₂ t₀) (hH : η₁ s₀ ∈ H)
    (hA : InteractingSLE.AgreeAsCurvesAfter η₁ ⊤ s₀ η₂ ⊤ t₀) {p : Pocket}
    (hp : p.ofChord (completedTrace η₁ ⊤)) (hb : pt (η₁ s₀) ∈ bank p.chart p.side.opp) :
    JoinsInside (completedTrace η₁ ⊤) (completedTrace η₂ ⊤) p := by
  have hH₂ : η₂ t₀ ∈ H := hst ▸ hH
  obtain ⟨s, hs, hrun₁, -, hpart₁⟩ := side h₁ h0₁ hH
  obtain ⟨t, ht, -, -, hpart₂⟩ := side h₂ h0₂ hH₂
  have htail : (completedTrace η₁ ⊤).part s 1 = (completedTrace η₂ ⊤).part t 1 := by
    rw [hpart₁, hpart₂]
    obtain ⟨a, c, ha₀, -, hc₀, -, hac, e, he⟩ := hA
    have hboth : a = ⊤ ∧ c = ⊤ := by
      rcases hac with ha | hc
      · exact ⟨ha, top_of_iso e ha hc₀⟩
      · exact ⟨top_of_iso e.symm hc ha₀, hc⟩
    obtain ⟨rfl, rfl⟩ := hboth
    exact tails_eq h₁ e he
  obtain ⟨h0f, hfl, hl1, -, -, -, -, hbank, -, -⟩ := hp
  have hne : (completedTrace η₁ ⊤).run p.first ≠ (completedTrace η₁ ⊤).run p.last := by
    rcases hl1.lt_or_eq with hl | hl
    · exact fun h => hfl.ne (ct_run_inj h₁ hinj h0f (hfl.trans hl) (h0f.trans hfl.le) hl h)
    · rw [hl, ct_run_one h₁]
      obtain ⟨u, -, -, hu⟩ := ct_run_lt h₁ h0f (hfl.trans_eq hl)
      rw [hu]
      exact OnePoint.coe_ne_infty _
  rw [hbank] at hb
  obtain ⟨s', hs', hrun'⟩ := exists_of_mem_openTrace_part _ h0f hfl hl1 hne hb
  have hss : s' = s := ct_run_inj h₁ hinj (h0f.trans hs'.1.le) (hs'.2.trans_le hl1) hs.1.le hs.2
    (hrun'.trans hrun₁.symm)
  subst hss
  refine ⟨s', t, hs'.1, hs'.2, ht, ?_, Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
  · rw [hrun']
    exact ⟨_, hH, rfl⟩
  · rw [N1_1.part_zero_one, htail]

end IGBlueprint.Lib.N5_2

