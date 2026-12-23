import IGBlueprint.Lib.N62_6FinQESam
import IGBlueprint.Lib.N62_6FinQEGeo
import IGBlueprint.Lib.N62_6FinQEUnb

/-!
# Node 62.6, east: the sampled field at the eastern corner, almost surely

`ea_fixed`: for a fixed record almost every field of the frame belongs to the event. `ea_kernel`: so the sampled field does, for almost every sample; `EaG` collects
what is known about the line from the corner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N5_3Fin (Good)

variable {k θ φ l c₀ : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {T : HField} {i : Idx} {U : Set (Word × (Curve × HField))} {d₀ : ℕ → ℂ}

/-- The heights of the frame. -/
structure EaNum (k φ l c₀ : ℝ) : Prop where
  abs : |c₀ + φ * chi k| < lam k
  low : c₀ + φ * chi k < lam k * (1 + avoid k)
  wall : l + φ * chi k ≤ -lam k * (1 + avoid k)

theorem EaNum.legal (hk : flowing k) (hn : EaNum k φ l c₀) {ξ : ℝ} (hξ : 0 ≤ ξ) : ((two l c₀).word k ξ φ).legal := by
  have hla := N9_5Fin.lam_pos hk.1
  obtain ⟨h1, h2⟩ := abs_lt.1 hn.abs
  have h3 : -2 < avoid k := by unfold avoid; linarith [hk.1]
  exact two_legal hk.1 (by nlinarith [hn.wall]) (fun _ => h2) (fun h => absurd h (not_lt.2 hξ)) h1

/-- The points used in the frame. -/
def eaSet (p : Side → Rec → ℝ) (t : ℚ → Rec → ℝ) (r : Rec) : Set ℝ := {ξ | ξ = 0 ∨ 0 < ξ ∧ ∃ v' : ℚ, ξ = eaXi p t v' r}

theorem eaSet_countable (r : Rec) : (eaSet p t r).Countable := by
  refine ((countable_singleton (0:ℝ)).union (countable_range fun v' : ℚ => eaXi p t v' r)).mono ?_
  rintro ξ (h | ⟨-, v', h⟩)
  · exact .inl h
  · exact .inr ⟨v', h.symm⟩

theorem eaSet_nonneg {r : Rec} {ξ : ℝ} (h : ξ ∈ eaSet p t r) : 0 ≤ ξ := by
  rcases h with h | h
  · exact h.ge
  · exact h.1.le

/-- The version which is measurable in the point is the line. -/
theorem ae_version (hk : flowing k) (hn : EaNum k φ l c₀) {ξ : ℝ} (hξ : 0 ≤ ξ) : ∀ᵐ g ∂(two l c₀).law, eaX k φ l c₀ ξ g = chd (two l c₀) k ξ φ g :=
  line_ae hk (two_valid l c₀) (x := ξ) (φ := φ) (Q := fun q => jointGraph ((k, (two l c₀).word k ξ φ), q.2) = graphPath k ((two l c₀).word k ξ φ) q.2)
    (by
      have h1 := N47_2Fin.Wal.jointGraph_spec.2 k _ hk.1 (hn.legal hk hξ).1
      have h2 : FieldGraph k _ (graphPath k _) := Classical.epsilon_spec ⟨_, h1⟩
      filter_upwards [h1.2, h2.2] with q a b
      rw [a, b])

/-- **One record.** -/
theorem ea_fixed (hk : flowing k) (hR : Read k θ d z G ρ p x t Z) (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    (hU : Marked k U) (hd₀ : denseList hWin d₀) (hn : EaNum k φ l c₀) {m q q' : ℝ} (hqq : q < q') {J : Set ℝ} (hBJ : ∀ w ∈ ball (m:ℂ) q', w.im = 0 → w.re ∈ J)
    (i : Idx) (r : Rec) :
    ∀ᵐ g ∂(two l c₀).law, ∀ h ∈ Gam d Φ G ρ p x .right i, ρ h = r →
      (Host k φ c₀ d (ball (m:ℂ) q') T U d₀ J h ∧ restrictField (capW (i.2.2.2/2)) g = cFld k θ p .right (i.2.2.2/2) (ρ h, Z h)) →
        (h, g) ∈ EaEvt k φ l c₀ (i.2.2.2/2) m q T Φ ρ p x t := by
  by_cases hex : ∃ h₀ ∈ Gam d Φ G ρ p x .right i, ρ h₀ = r
  swap
  · exact Eventually.of_forall fun g h hh hr => absurd ⟨h, hh, hr⟩ hex
  obtain ⟨h₀, hh₀, hr₀⟩ := hex
  have Fr₀ : Frame k _ (eastF p (ρ h₀)) (eastA p (ρ h₀)) (pun (i.2.2.2/2)) .right (crnF k θ (p .right (ρ h₀)) (Z h₀)) h₀ :=
    frame_east hR hh₀.1 (Φ := Φ) (i := i) hh₀.2 rfl le_rfl
  rw [hr₀] at Fr₀
  have hc := eaSet_countable (p := p) (t := t) r
  have hw : ∀ ξ ∈ eaSet p t r, ((two l c₀).word k ξ φ).legal := fun ξ hξ => hn.legal hk (eaSet_nonneg hξ)
  filter_upwards [ae_guest (φ := φ) hk (two_valid l c₀) hU hd₀ hc hw (fun ξ hξ h0 => ⟨fun h1 => h0 (Finset.mem_singleton.1 h1), by
      show |(if ξ < 0 then l else c₀) + _| < _
      rw [ite_eq_right (not_lt.2 (eaSet_nonneg hξ))]; exact hn.abs⟩) Fr₀.op Fr₀.hol Fr₀.inj' Fr₀.lift Fr₀.maps, ae_dry (φ := φ) hk hn.wall hc hw,
    (ae_ball_iff hc).2 fun ξ hξ => ae_version hk hn (eaSet_nonneg hξ)] with g Gu dry ver h hh hr ⟨Ho, hg⟩ hM v' hv h1 h2
  have hG := hh.1
  have Fr := frame_east hR hG (Φ := Φ) (i := i) hh.2 hg le_rfl
  subst hr
  have hs := eaXi_spec hR hG hv
  have hmem : eaXi p t v' (ρ h) ∈ eaSet p t (ρ h) := .inr ⟨h1, v', rfl⟩
  show EaOk _ (eaX k φ l c₀ (eaPos (eaXi p t v' (ρ h))) g) _ _ _ (eaPos (eaXi p t v' (ρ h)))
  rw [eaPos_eq h1, ver _ hmem]
  refine ea_ok hU Fr Ho Gu isOpen_ball hBJ (fun w hw => closedBall_subset_ball hqq (eaM_maps hR hG hΦ hM ⟨hw.1, hw.2.1⟩)) ((eastF_mono hR hG).mono fun y hy => hy.2.le)
    (fun y hy ⟨w, hw⟩ => .inr ⟨hy.2, w, eaXi_mem hR hG hy.2 hw⟩) (.inl rfl) dry ?_ h1 h2 hs.2.symm
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨e, -, -, S⟩ := rec_slit hR hG
  rw [place_pt hR hG hw.1]
  exact congrArg pt (hΦ _ _ _ _ _ S _ (by show 0 ≤ (w + (p .right (ρ h) : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw.1))

/-- What is known about the line from the corner. -/
structure EaG (k φ l c₀ : ℝ) (U : Set (Word × (Curve × HField))) (g : HField) : Prop where
  good : Good (chd (two l c₀) k 0 φ g)
  ret : chd (two l c₀) k 0 φ g ∈ Ret .right
  mark : ((two l c₀).word k 0 φ, (chd (two l c₀) k 0 φ g, mvf k 0 φ g)) ∈ U

theorem ae_eaG (hk : flowing k) (hU : Marked k U) (hn : EaNum k φ l c₀) : ∀ᵐ g ∂(two l c₀).law, EaG k φ l c₀ U g := by
  have hla := N9_5Fin.lam_pos hk.1
  have hw := hn.legal hk le_rfl
  have hr := N5_2.ready_of_legal hw
  have hc : ((two l c₀).word k 0 φ).cum .right 0 < avoid k := by
    have h := N5_2Fin.cum_right_lim hk.1 (two_valid l c₀) 0 φ le_rfl
    rw [two_limR, add_zero, ite_eq_right (lt_irrefl _)] at h
    have := hn.low
    rw [← h] at this
    linarith [lt_of_mul_lt_mul_left this hla.le]
  filter_upwards [ae_facts hk (two_valid l c₀) hw, line_ae hk (two_valid l c₀) (ae_retSet hk hr), sample_ae hk (two_valid l c₀) hr hU.1] with g h1 h2 h3
  exact ⟨h1.1, h2 .right hc, h3⟩

end IGBlueprint.Lib.N62_6Fin
