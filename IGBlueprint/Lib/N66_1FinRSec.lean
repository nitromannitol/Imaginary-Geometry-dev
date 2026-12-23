import IGBlueprint.Lib.N66_1FinRExc
import IGBlueprint.Lib.N65_3FinCnr

/-!
# Node 66.1, `ReadStep`: heights in a window of the cover, and the last secants before a real point

`Cbk.banked`: heights in the cover are the heights of a passage in a window on which the cover is injective. `Bnk.last_sec`: the secants of a bank which end at a
real point `v₀` are the principal arguments seen from `v₀`, up to `±π`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin

variable {k : ℝ} {u : ℂ} {h : HField} {p : Passage} {t : ℝ} {J : Curve} {a : ℝ → ℝ → ℝ} {σ : Side}

theorem win_pts {V : Set ℂ} (hV : IsOpen V) : points (win V) = V := hV.interior_eq

/-- **Heights in a window of the cover.** -/
theorem Cbk.banked {V : Set ℂ} (hu : u ∈ H) (hV : IsOpen V) (hVH : V ⊆ H) (hd : DifferentiableOn ℂ (cov u) V) (hi : InjOn (cov u) V)
    (hm : MapsTo (cov u) V H) (c : Cbk k u h p t) : Banked k (coordField (win V) (cov u) coverArgument (chi k) h) p t := by
  intro σ r Φ L α ρ S hΦ
  rw [win_pts hV] at hΦ
  obtain ⟨r', hr', h1⟩ := c σ r Φ L α ρ S fun z hz => hVH (hΦ hz)
  refine ⟨r', hr', fun x hx y hy hxy => ?_⟩
  have h2 := h1 r' ⟨hr'.1, le_rfl⟩ x hx y hy hxy
  have hs : halfDisk r' ⊆ halfDisk r := half_mono hr'.2
  have hα : ContinuousOn α (halfDisk r) := diag_cont (half_convex r) (half_open r) (half_nonempty S.pos) S.diff (S.inj.mono half_base)
    (N27_3Fin.pairLift_mono S.pair half_base) S.diag
  have hL := N59_2Fin.lift_cover hu
  have e : coordField (hCap r') Φ α (chi k) (coordField (win V) (cov u) coverArgument (chi k) h) =
      coordField (hCap r') (cov u ∘ Φ) (fun z => α z + coverArgument (Φ z)) (chi k) h := by
    refine N14_1.coordField_comp_on (chi k) (by rw [win_pts hV]; exact hd) (by rw [win_pts hV]; exact hi) (by rw [win_pts hV]; exact hm)
      (by rw [win_pts hV]; exact hL.1.mono hVH) ?_ ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => add_comm _ _) h <;> rw [cap_pts]
    · exact S.diff.mono hs
    · exact (S.inj.mono half_base).mono hs
    · rw [win_pts hV]; exact hΦ.mono_left hs
    · exact hα.mono hs
  rw [e]; exact h2

/-- **The secants which end at a real point.** -/
theorem Bnk.last_sec (B : Bnk u J a) {b v₀ : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hv : J.run b = IGBlueprint.pt v₀) (hσ : 0 < σ.sign * v₀) {r : ℝ} (hr : r ∈ Ico 0 b) :
    a r b = ((cp J a).pos r - v₀).arg - σ.sign * π := by
  have hbv : (cp J a).pos b = v₀ := by show value (J.run b) = v₀; rw [hv]; rfl
  have hI : ∀ r ∈ Ico 0 b, r ∈ Ico (0 : ℝ) 1 := fun r hr => ⟨hr.1, hr.2.trans hb.2⟩
  have hbI : b ∈ Ico (0 : ℝ) 1 := ⟨hb.1.le, hb.2⟩
  have him : ∀ r ∈ Ico 0 b, 0 ≤ ((cp J a).pos r - v₀).im := fun r hr => by
    have h1 : J.run r ∈ closure half := B.sub ⟨r, ⟨hr.1, (hr.2.trans hb.2).le⟩, rfl⟩
    rw [← B.pt (hI r hr)] at h1
    have h2 := N1_1.mem_closure_half h1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h2
  have hA : ∀ r ∈ Ico 0 b, ArgOf (a r b + π) ((cp J a).pos r - v₀) := fun r hr => by
    have h1 := B.sec.1.2 (r, b) ⟨hI r hr, hbI, hr.2⟩
    have h2 := N27_3Fin.argOf_neg h1
    have e : -((value ∘ J.run) b - (value ∘ J.run) r) = (cp J a).pos r - v₀ := by
      rw [← hbv, neg_sub]; rfl
    rw [← e]; exact h2
  have hc : ContinuousOn (fun r => a r b + π) (Ico 0 b) := by
    refine ContinuousOn.add ?_ continuousOn_const
    exact B.sec.1.1.comp (f := fun r : ℝ => (r, b)) (by fun_prop) fun r hr => ⟨hI r hr, hbI, hr.2⟩
  have key := N27_4Fin.upper_arg isPreconnected_Ico hc hA him hr (show (0 : ℝ) ∈ Ico 0 b from ⟨le_rfl, hb.1⟩)
  have h0 : (cp J a).pos 0 = 0 := by show value (J.run 0) = 0; rw [B.zero]; rfl
  have h1 : a 0 b = ((v₀ : ℝ) : ℂ).arg := by
    have := B.sec.2 b hb
    rw [this, hv]; rfl
  rw [h0, h1, zero_sub, ← Complex.ofReal_neg] at key
  cases σ <;> simp only [Side.sign] at hσ ⊢
  · rw [Complex.arg_ofReal_of_neg (show v₀ < 0 by linarith), Complex.arg_ofReal_of_nonneg (show 0 ≤ -v₀ by linarith)] at key; linarith
  · rw [Complex.arg_ofReal_of_nonneg (show 0 ≤ v₀ by linarith), Complex.arg_ofReal_of_neg (show -v₀ < 0 by linarith)] at key; linarith

end IGBlueprint.Lib.N66_1Fin
