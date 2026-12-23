import IGBlueprint.Lib.N64_8FinDrv
import IGBlueprint.Lib.N64_8FinClk
import IGBlueprint.Lib.N37_4FinPsC

/-!
# Node 64.8: the accessible point and the later path

`front_pt`: the lift of the later path starts at the driver. `acc`: the clauses of `Tra.accessible` for a region in the frame `Box`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N57_2Fin (Kap)

local notation "I" => unitInterval

namespace Box

variable {u : ℂ} {r : Radial} {κ : ℝ≥0 → ℝ} {X : ℝ → Sph} {U : Region} {F : SphereMap} {a b : ℝ} (h : Box u r X U F a b) (k : Kap r κ)
include h k

/-- **The lift starts at the driver.** -/
theorem front_pt {ρ s : ℝ≥0} (hs : κ s = tm a b ρ) {β : ℝ → Sph} (hc : ContinuousOn β (Icc (κ s) b))
    (hβ : ∀ τ ∈ Icc (κ s) b, β τ ∈ closure half ∧ F ((raw F X a b).f ρ (β τ)) = X τ) : β (κ s) = realPt (Wt F X a b ρ) := by
  have hv := h.raw_valid
  have hsI := h.hsI hs
  have hL : ∀ τ ∈ Ico (κ s) b, β τ ≠ pole ∧ 0 ≤ (value (β τ)).im ∧ fx (raw F X a b) ρ (value (β τ)) = et F X τ := fun τ hτ =>
    h.lift_val (hβ τ ⟨hτ.1, hτ.2.le⟩).1 ⟨hsI.1.trans hτ.1, hτ.2⟩ (hβ τ ⟨hτ.1, hτ.2.le⟩).2
  have h0 := hL (κ s) ⟨le_rfl, hsI.2⟩
  suffices h1 : value (β (κ s)) = (Wt F X a b ρ : ℂ) by
    rw [← fin_pt h0.1, h1]; rfl
  by_contra hne
  set p := value (β (κ s))
  have hε : 0 < ‖p - (Wt F X a b ρ : ℂ)‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hcv : ContinuousWithinAt (fun τ => value (β τ)) (Icc (κ s) b) (κ s) :=
    ContinuousAt.comp_continuousWithinAt (N59_2Fin.continuousAt_value' h0.1) (hc _ ⟨le_rfl, hsI.2.le⟩)
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousWithinAt_iff.1 hcv _ hε
  obtain ⟨T, hT, h3⟩ := h.near k ρ hε
  -- a visit
  have h4 : ∃ T', ρ < T' ∧ T' ≤ T ∧ tm a b T' < κ s + δ := by
    have h5 : ∀ᶠ v in 𝓝 ρ, tm a b v < κ s + δ := (tm_cont (a := a) (b := b)).continuousAt.eventually (gt_mem_nhds (by rw [← hs]; linarith))
    obtain ⟨T1, h6, h7⟩ := exists_Ico_subset_of_mem_nhds h5 ⟨T, hT⟩
    obtain ⟨T', h8, h9⟩ := exists_between (lt_min h6 hT)
    exact ⟨T', h8, (h9.trans_le (min_le_right _ _)).le, h7 ⟨h8.le, h9.trans_le (min_le_left _ _)⟩⟩
  obtain ⟨T', hT', hTT, h5⟩ := h4
  obtain ⟨v, hv1, he⟩ := h.raw_visit k hT'
  have hτ : tm a b v ∈ Ico (κ s) b := ⟨by rw [hs]; exact (tm_strict h.hab hv1.1).le, (tm_mem h.hab v).2⟩
  have h6 := h2 ⟨hτ.1, hτ.2.le⟩ (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
    linarith [tm_strict h.hab hv1.2])
  have h7 := h3 v ⟨hv1.1, hv1.2.le.trans hTT⟩ he
  -- the lift of a visit is the image of the visit
  have h8 : ConformalImage.mapOut (fillH ((raw F X a b).track ρ)) ((raw F X a b).η v) = value (β (tm a b v)) := by
    obtain ⟨-, q2, q3⟩ := hL _ hτ
    rw [ext_eq hv, ← fx_image hv] at he
    have hη : (raw F X a b).η v = fx (raw F X a b) ρ (value (β (tm a b v))) := q3.symm
    rw [hη] at he ⊢
    have hH : value (β (tm a b v)) ∈ H := by
      rcases q2.eq_or_lt with h9 | h9
      · have e : value (β (tm a b v)) = (((value (β (tm a b v))).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h9])
        rw [e] at he; exact absurd he (fx_real hv ρ _)
      · exact h9
    exact ((f_spec hv ρ).mem _ hH).2
  rw [h8] at h7
  rw [dist_eq_norm] at h6
  have h9 := norm_sub_le_norm_sub_add_norm_sub p (value (β (tm a b v))) (Wt F X a b ρ : ℂ)
  rw [norm_sub_rev p (value (β (tm a b v)))] at h9
  change ‖value (β (tm a b v)) - p‖ < _ at h6
  linarith

/-- **The accessible point and the later path.** -/
theorem acc {Y : Curve} (hY : X = Y.run) {ρ s : ℝ≥0} (hs : κ s = tm a b ρ) {G : SphereMap} (hG : Incl u r F (raw F X a b) ρ s G) :
    InjOn (fun x => ((F ∘ (raw F X a b).f ρ) x, G x)) (closure half) ∧
    ChordChart (F ∘ (raw F X a b).f ρ) (activeRegion U (X b) (Y.part a (tm a b ρ)).trace) ((F ∘ (raw F X a b).f ρ) (pt 0)) (X b) ∧
    {x ∈ closure half | (F ∘ (raw F X a b).f ρ) x = X b} = {pole} ∧
    (F ∘ (raw F X a b).f ρ) (realPt (Wt F X a b ρ)) = X (tm a b ρ) ∧
    G (realPt (Wt F X a b ρ)) = cpt (r.W s) ∧
    ∃ A : Curve, A.start = realPt (Wt F X a b ρ) ∧ A.finish = pole ∧ A.trace ⊆ closure half ∧
      A.map (F ∘ (raw F X a b).f ρ) = Y.part (tm a b ρ) b := by
  have hsI := h.hsI hs
  have hGs := h.incl_eq k hs hG
  obtain ⟨β, hc, hβ⟩ := h.lift_ex k hs
  have h0 := h.front_pt k hs hc fun τ hτ => ⟨(hβ τ hτ).1, (hβ τ hτ).2.1⟩
  have hsm : κ s ∈ Icc (κ s) b := ⟨le_rfl, hsI.2.le⟩
  have hW : realPt (Wt F X a b ρ) ∈ closure half := h0 ▸ (hβ _ hsm).1
  have htr : (Y.part a (tm a b ρ)).trace = X '' Icc a (κ s) := by
    rw [N15_1.trace_part Y h.ha (tm_mem h.hab ρ).1 ((tm_mem h.hab ρ).2.le.trans h.hb), ← hs, hY]
  refine ⟨fun x hx y hy e => ?_, by rw [htr]; exact h.chord hs, h.pole_only, ?_, ?_, ?_⟩
  · refine h.pair_inj k hs hx hy ?_
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext e1 (by dsimp only; rw [← hGs hx, ← hGs hy]; exact e2)
  · rw [← h0, ← hs]; exact (hβ _ hsm).2.1
  · rw [hGs hW, ← h0, (hβ _ hsm).2.2, tl_start h.gen k s]; rfl
  · have hm : ∀ q ∈ I, κ s + (b - κ s) * q ∈ Icc (κ s) b := fun q hq => by
      have : 0 < b - κ s := sub_pos.2 hsI.2
      constructor <;> nlinarith [hq.1, hq.2]
    have h1 : ContinuousOn (fun q => β (κ s + (b - κ s) * q)) I := hc.comp (by fun_prop) hm
    have h2 : ContinuousOn (fun q => (F ∘ (raw F X a b).f ρ) (β (κ s + (b - κ s) * q))) I :=
      (h.chord (ρ := ρ) hs).1.2.comp h1 fun q hq => (hβ _ (hm q hq)).1
    refine ⟨Curve.ofFun fun q => β (κ s + (b - κ s) * q), ?_, ?_, ?_, ?_⟩
    · rw [N4_3Rep.start_ofFun h1, ← h0]; simp
    · rw [N37_4Fin.finish_ofFun h1]
      have hb : κ s + (b - κ s) * 1 = b := by ring
      rw [hb]; exact h.lift_end (hβ b ⟨hsI.2.le, le_rfl⟩).1 (hβ b ⟨hsI.2.le, le_rfl⟩).2.1
    · rw [N5_2.trace_ofFun h1]; rintro _ ⟨q, hq, rfl⟩; exact (hβ _ (hm q hq)).1
    · rw [N62_7Fin.map_ofFun h1 h2, ← hs]
      refine N32_3Fin.ofFun_congr fun q hq => ?_
      rw [← hY]; exact (hβ _ (hm q hq)).2.1

end Box

end IGBlueprint.Lib.N64_8Fin
