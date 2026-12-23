import IGBlueprint.Lib.N66_1FinRRay
import IGBlueprint.Lib.N66_1FinRRid
import IGBlueprint.Lib.N37_4FinLawPul

/-!
# Node 79.1, `CalStep`: the heights of a field fix the offset of a passage

`off_eq`: two fields agree near a point of a passage, and each has the flow line heights on both sides of the passage with its own offset.
Then the two offsets are equal. `banked_down`: the heights in a smaller window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N79_1RulCal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N66_1Fin (reoff reoff_chart Sided)

variable {k : ℝ}

/-- A side chart in a smaller half disc. -/
theorem chart_small {c : Passage} {σ : Side} {t r r₀ : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ} (S : SideChart c σ t r Φ L α ρ)
    (h0 : 0 < r₀) (h : r₀ ≤ r) : SideChart c σ t r₀ Φ L α ρ := by
  have hJ : Ioo (-r₀) r₀ ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) h
  exact ⟨h0, S.cont.mono (base_mono' h), S.inj.mono (base_mono' h), S.diff.mono (half_mono h), pairLift_mono S.pair (base_mono' h),
    fun z hz => S.diag z (half_mono h hz), S.at_, S.time.mono hJ, S.mono.mono hJ, fun x hx => S.mem x (hJ hx)⟩

/-- The field in a side chart, read in a smaller half disc from a smaller window. -/
theorem coord_small {U W : Window} (hW : W ≤ U) {h : Fld U} {r q : ℝ} (hq : q ≤ r) {Φ : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ Φ (halfDisk r))
    (hi : InjOn Φ (halfDisk r)) (hα : ContinuousOn α (halfDisk r)) (hm : MapsTo Φ (halfDisk r) (points W)) {v : ℝ}
    (hv : boundaryValue (coordField (hCap r) Φ α (chi k) h) (Ioo (-r) r) v) :
    boundaryValue (coordField (hCap q) Φ α (chi k) (restrictField W h)) (Ioo (-q) q) v := by
  have hH : halfDisk q ⊆ halfDisk r := half_mono hq
  have hle : hCap q ≤ hCap r := fun z hz => by
    have hz' : z ∈ points (hCap q) := hz
    rw [cap_pts] at hz'
    show z ∈ points (hCap r)
    rw [cap_pts]; exact hH hz'
  have e : coordField (hCap q) Φ α (chi k) (restrictField W h) = restrictField (hCap q) (coordField (hCap r) Φ α (chi k) h) := by
    unfold coordField
    rw [N21_2.restrictField_pullAdd hle (by rwa [cap_pts]) (by rwa [cap_pts]) (by rw [cap_pts]; exact fun z hz => hW (hm hz))
      (by rw [cap_pts]; exact continuousOn_const.mul hα)]
    exact (N37_4Fin.pull_restrict (by rw [cap_pts]; exact hd.mono hH) (by rw [cap_pts]; exact hi.mono hH)
      (by rw [cap_pts]; exact continuousOn_const.mul (hα.mono hH)) hW (by rw [cap_pts]; exact fun z hz => hm (hH hz)) h).symm
  rw [e]
  refine bv_restrict hle (q := 0) (ε := q) (by rw [cap_pts, Complex.ofReal_zero]; exact inter_comm _ _) hv (Ioo_subset_Ioo (by linarith) hq) fun x hx => ?_
  rwa [zero_sub, zero_add]

/-- A side chart goes into each neighborhood of the point. -/
theorem chart_in {c : Passage} {t : ℝ} (hs : Sided univ c t) {W : Window} (hW : c.pos t ∈ points W) :
    ∃ σ r Φ L α ρ, SideChart c σ t r Φ L α ρ ∧ MapsTo Φ (halfDisk r) (points W) := by
  obtain ⟨σ, r, Φ, L, α, ρ, S, -⟩ := hs
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [S.pos], S.pos⟩
  have h1 : Φ 0 = c.pos t := by have := (S.mem 0 h0).2; rwa [Complex.ofReal_zero, S.at_] at this
  have hb0 : (0 : ℂ) ∈ base r := by have := mem_base h0; rwa [Complex.ofReal_zero] at this
  obtain ⟨r₁, hr₁, h2⟩ := Metric.mem_nhdsWithin_iff.1 (S.cont 0 hb0 (W.isOpen.mem_nhds (h1.symm ▸ hW)))
  refine ⟨σ, min r r₁, Φ, L, α, ρ, chart_small S (lt_min S.pos hr₁) (min_le_left _ _), fun z hz => ?_⟩
  have hz' := half_base hz
  exact h2 ⟨mem_ball_zero_iff.2 (hz'.2.trans_le (min_le_right _ _)), base_mono' (min_le_left _ _) hz'⟩

/-- **The heights fix the offset.** -/
theorem off_eq {U₁ U₂ W : Window} {h₁ : Fld U₁} {h₂ : Fld U₂} (w₁ : W ≤ U₁) (w₂ : W ≤ U₂) (e : restrictField W h₁ = restrictField W h₂)
    {c : Passage} {t o o' : ℝ} (hc : c.pos t ∈ points W) (b₁ : Banked k h₁ (reoff c o) t) (b₂ : Banked k h₂ (reoff c o') t)
    (hs : Sided univ c t) : o = o' := by
  obtain ⟨σ, r, Φ, L, α, ρ, S, hm⟩ := chart_in hs hc
  obtain ⟨r₁, hr₁, a₁⟩ := b₁ σ r Φ L α ρ (reoff_chart S o) fun z hz => w₁ (hm hz)
  obtain ⟨r₂, hr₂, a₂⟩ := b₂ σ r Φ L α ρ (reoff_chart S o') fun z hz => w₂ (hm hz)
  have hq : 0 < min r₁ r₂ := lt_min hr₁.1 hr₂.1
  have hx : (0 : ℝ) ∈ Ioo (-min r₁ r₂) (min r₁ r₂) := ⟨by linarith, hq⟩
  have hy : min r₁ r₂ / 2 ∈ Ioo (-min r₁ r₂) (min r₁ r₂) := ⟨by linarith, by linarith⟩
  have j₁ : Ioo (-min r₁ r₂) (min r₁ r₂) ⊆ Ioo (-r₁) r₁ := Ioo_subset_Ioo (by linarith [min_le_left r₁ r₂]) (min_le_left _ _)
  have j₂ : Ioo (-min r₁ r₂) (min r₁ r₂) ⊆ Ioo (-r₂) r₂ := Ioo_subset_Ioo (by linarith [min_le_right r₁ r₂]) (min_le_right _ _)
  have hα : ContinuousOn α (halfDisk r) := diag_cont (half_convex r) (half_open r) (half_nonempty S.pos) S.diff (S.inj.mono half_base)
    (pairLift_mono S.pair half_base) S.diag
  have key : ∀ {U : Window} (_ : W ≤ U) (h : Fld U) {q v : ℝ}, q ≤ r → min r₁ r₂ ≤ q →
      boundaryValue (coordField (hCap q) Φ α (chi k) h) (Ioo (-q) q) v →
      boundaryValue (coordField (hCap (min r₁ r₂)) Φ α (chi k) (restrictField W h)) (Ioo (-min r₁ r₂) (min r₁ r₂)) v := fun hW h q v h1 h2 h3 =>
    coord_small hW h2 (S.diff.mono (half_mono h1)) ((S.inj.mono half_base).mono (half_mono h1)) (hα.mono (half_mono h1)) (hm.mono_left (half_mono h1)) h3
  have v₁ := key w₁ h₁ hr₁.2 (min_le_left _ _) (a₁ 0 (j₁ hx) _ (j₁ hy) (by linarith))
  have v₂ := key w₂ h₂ hr₂.2 (min_le_right _ _) (a₂ 0 (j₂ hx) _ (j₂ hy) (by linarith))
  rw [e] at v₁
  have := N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨0, hx⟩ v₁ v₂
  unfold bankHeight reoff at this
  dsimp only at this
  linarith

/-- The pair lift of the identity is zero. -/
theorem id_lift (V : Set ℂ) : PairLift V id fun _ _ => (0 : ℝ) := ⟨continuousOn_const, fun z _ w _ hzw => ⟨by
  show ArgOf 0 ((w - z) / (w - z))
  rw [div_self (sub_ne_zero.2 (Ne.symm hzw))]
  exact ⟨one_ne_zero, by simp [cis]⟩, rfl⟩⟩

/-- **The heights pass along a clock**, when the readings of the two passages agree up to a constant of the field. -/
theorem banked_ride {U W O : Window} {g : Fld W} {h : Fld U} {o : ℝ} (hW : O ≤ W) (hU : O ≤ U) (e : restrictField O g = shift (restrictField O h) o)
    {a v : Passage} {I : Set ℝ} {t : ℝ → ℝ} {s : ℝ} (C : Carries k o (points O) id (fun _ _ => 0) a v I t) (hI : I ∈ 𝓝 s)
    (hb : Banked k g v (t s)) : Banked k h a s := by
  refine banked_carry (V := O) (W := W) (f := id) (β := fun _ => 0) (T := fun _ _ => 0) (c := o) hW differentiableOn_id (injOn_id _) (fun z hz => hU hz)
    continuousOn_const (id_lift _) (fun _ _ => tendsto_const_nhds) ?_ C hI rfl hb
  rw [e, coord_id hU]

theorem sided_ride {O : Window} {o : ℝ} {a v : Passage} {I : Set ℝ} {t : ℝ → ℝ} {s : ℝ} (C : Carries k o (points O) id (fun _ _ => 0) a v I t)
    (hI : I ∈ 𝓝 s) (hs : Sided univ v (t s)) : Sided univ a s :=
  N66_1Fin.sided_carry (k := k) (V := points O) (f := id) (β := fun _ => 0) (T := fun _ _ => 0) (c := o) O.isOpen differentiableOn_id
    (injOn_id _) (fun _ _ => trivial) (id_lift _) (fun _ _ => tendsto_const_nhds) C hI rfl hs

end IGBlueprint.Lib.N79_1RulCal
