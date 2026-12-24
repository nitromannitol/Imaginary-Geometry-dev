import IGBlueprint.Lib.N50_2FinYBlk
import IGBlueprint.Lib.N50_2FinYScl

/-!
# Node 50.2, step `LowStep`: the field and the block of a lower disk, from a disk of a typical mark

`low_det`: the lens `l₂` of the image contour and the lens `l₁` of a typical mark have similar windows, and the factor `s` between them is good for the
field of `l₁`. Then, with one index shift, the field of `l₂` has the property `Ψ`, and its block is the paired filling.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

variable {K : ℝ} {Ψ : HField → Prop} {c₁ c₂ : Contour} {l₁ l₂ : Lens} {a β z₁ z₂ : ℂ} {κ τ s k k' : ℝ} {d₁ d₂ : Walls}

/-- What the lower disk must satisfy: the field `h`, with the shift by `m` periods. -/
def Lows (K : ℝ) (Ψ : HField → Prop) (l : Lens) (z : ℂ) (c : Contour) (h : PlaneField) (m : ℤ) : Prop :=
  Ψ (l.lowerField (dual K) z (shift h (m * period (dual K)))) ∧ l.lowerBlock z c = pairedFill K (l.lowerField (dual K) z (shift h (m * period (dual K))))

theorem uns_shift (hk : 0 < k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (h : PlaneField) (c : ℝ) :
    l.unsigned k z (shift h c) = shift (l.unsigned k z h) c := by
  have hF : DifferentiableOn ℂ (N36_2Fin.prj l z) H := (N36_2Fin.prj_diff hv).add_const z
  have hj : InjOn (N36_2Fin.prj l z) H := fun x hx y hy h => hi hx hy (add_right_cancel h)
  have hc : ContinuousOn (fun x => -chi k * N36_2Fin.arl l x) H := continuousOn_const.mul (N36_2Fin.arl_spec hv z).1
  rw [N36_2Fin.uns_eq hk hv hi, N36_2Fin.uns_eq hk hv hi]
  refine (pull_sh (U := ⊤) (V := hWin) hF hj (fun _ _ => mem_univ _) hc c h).trans ((sh_pull (U := ⊤) (V := hWin) hF hj (fun _ _ => mem_univ _) hc c h).trans ?_).symm
  congr 1; funext x; ring

theorem low_shift (hk : 0 < k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (h : PlaneField) (c : ℝ) :
    l.lowerField k z (shift h c) = shift (l.lowerField k z h) (-c) := by
  show signedIn k (shift (l.unsigned k z (shift h c)) _) = shift (signedIn k (shift (l.unsigned k z h) _)) _
  rw [uns_shift hk hv hi, N25_2Pin.shift_shift, add_comm, ← N25_2Pin.shift_shift, in_shift]

/-- **The lower field of the image.** -/
theorem low_sim (hk : 0 < k) (v₁ : l₁.valid) (v₂ : l₂.valid) (i₁ : InjOn l₁.project H) (i₂ : InjOn l₂.project H) (ha : a ≠ 0) (hs : 0 < s)
    (e : ∀ x ∈ H, a * (l₂.project x + z₂) + β = l₁.project (s * x) + z₁) :
    ∃ n : ℤ, ∀ h : PlaneField, l₂.lowerField k z₂ (pullAdd ⊤ (fun z => a * z) (fun _ => -chi k * a.arg) (moveField ⊤ β 0 h)) =
      shift (scaleField s⁻¹ (l₁.lowerField k z₁ h)) (n * period k) := by
  obtain ⟨n, hn⟩ := uns_sim hk v₁ v₂ i₁ i₂ ha hs e
  refine ⟨-n, fun h => ?_⟩
  show signedIn k (shift (l₂.unsigned k z₂ _) _) = shift (scaleField s⁻¹ (signedIn k (shift (l₁.unsigned k z₁ h) _))) _
  rw [hn, N25_2Pin.shift_shift, add_comm, ← N25_2Pin.shift_shift, in_shift, ← scale_shift hs, in_scale k hs]
  congr 1; push_cast; ring

theorem inj_lens {c : Contour} {z : ℂ} {d : Walls} {e : Side} {l : Lens} (h : Len c z k d e l) : InjOn l.project H :=
  fun _ hx _ hy he => h.cel.bij.injOn hx hy (congrArg (· + z) he)

theorem scale_back {t : ℝ} (ht : 0 < t) {A B : Curve} (h : A.map (dilation t) = B.map (dilation t)) : A = B := by
  have hd := N36_2Fin.Scl.cont_dil ht
  have hd' := N36_2Fin.Scl.cont_dil (inv_pos.2 ht)
  have key : ∀ C : Curve, (C.map (dilation t)).map (dilation t⁻¹) = C := fun C => by
    rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hd.continuousOn (mapsTo_univ _ _) hd'.continuousOn,
      show dilation t⁻¹ ∘ dilation t = id from funext fun x => by
        have := PocketExist.dilation_inv (inv_pos.2 ht) x
        rwa [inv_inv] at this]
    exact N1_1.map_id C
  rw [← key A, h, key]

/-- **The lower disk of the image.** -/
theorem low_det (hk : 0 < dual K) (h₁ : Len c₁ z₁ (dual K) d₁ .left l₁) (h₂ : Len c₂ z₂ k' d₂ .left l₂) (ha : a ≠ 0) (hκ : 0 < κ)
    (hc : ∀ t, a * c₂.η t + β = c₁.η (κ * t + τ)) (hV : points (l₁.window z₁) = (fun z => a * z + β) '' points (l₂.window z₂))
    {h : PlaneField} {m₁ : ℤ} (hb : l₁.lowerBlock z₁ c₁ = pairedFill K (l₁.lowerField (dual K) z₁ (shift h (m₁ * period (dual K)))))
    (hs : 0 < s) (e : ∀ x ∈ H, a * (l₂.project x + z₂) + β = l₁.project (s * x) + z₁)
    (hG : Good K Ψ s⁻¹ (l₁.lowerField (dual K) z₁ (shift h (m₁ * period (dual K))))) (m₂ : ℤ) :
    ∃ m : ℤ, Lows K Ψ l₂ z₂ c₂ (shift (pullAdd ⊤ (fun z => a * z) (fun _ => -chi (dual K) * a.arg) (moveField ⊤ β 0 h)) (m₂ * period (dual K))) m := by
  have v₁ := h₁.at_.1.1
  have v₂ := h₂.at_.1.1
  have i₁ := inj_lens h₁
  have i₂ := inj_lens h₂
  obtain ⟨n, hn⟩ := low_sim hk v₁ v₂ i₁ i₂ ha hs e
  set r := period (dual K) with hr
  refine ⟨n + m₁ - m₂, ?_⟩
  have key : l₂.lowerField (dual K) z₂ (shift (shift (pullAdd ⊤ (fun z => a * z) (fun _ => -chi (dual K) * a.arg) (moveField ⊤ β 0 h)) (m₂ * r)) (((n + m₁ - m₂ : ℤ) : ℝ) * r)) =
      scaleField s⁻¹ (l₁.lowerField (dual K) z₁ (shift h (m₁ * r))) := by
    rw [N25_2Pin.shift_shift, low_shift hk v₂ i₂, hn, low_shift hk v₁ i₁, scale_shift (inv_pos.2 hs), N25_2Pin.shift_shift]
    congr 1; push_cast; ring
  unfold Lows
  rw [key]
  refine ⟨hG.1, scale_back (inv_pos.2 hs) ?_⟩
  rw [h₁.lower h₂ ha hκ hc hV hs e, hb, hG.2]

end IGBlueprint.Lib.N50_2Fin.LowY
