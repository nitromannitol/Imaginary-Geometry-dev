import IGBlueprint.Lib.N62_6FinWho
import IGBlueprint.Lib.N62_6FinWgm

/-!
# Node 62.6: the probe follows the image of the path, for almost every extension

`fib_runs`: for every record `r` and almost every extension `g` of the field at the corner, all samples with this record lie in `Runs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ φ l : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {T : Rec × ℝ → ℝ} {h g : HField} {i : Idx} {U : Set (Word × (Curve × HField))} {E : Set (Word × (Stage × HField))} {d₀ : ℕ → ℂ}

/-- The samples which are considered. -/
def Wok (k θ φ : ℝ) (d : Steps) (z : ℂ) (E : Set (Word × (Stage × HField))) (U : Set (Word × (Curve × HField))) (d₀ : ℕ → ℂ) (Φ : Curve × ℂ → ℂ) (G : Set HField)
    (ρ : HField → Rec) (p : Side → Rec → ℝ) (x : Rec → ℝ) (Z : HField → HField) (i : Idx) : Set (HField × HField) :=
  {q | Env k θ φ d z E U d₀ i q.1 ∧ (q.1 ∈ Gam d Φ G ρ p x .left i → restrictField (capW (i.2.2.2/2)) q.2 = cFld k θ p .left (i.2.2.2/2) (ρ q.1, Z q.1))}

/-- What the maps `T` and `Φ` are. -/
def Inv (G : Set HField) (ρ : HField → Rec) (p : Side → Rec → ℝ) (x : Rec → ℝ) (T : Rec × ℝ → ℝ) : Prop :=
  ∀ h ∈ G, (∀ y < x (ρ h), T (ρ h, y) < p .left (ρ h) ∧ hf (ρ h).1 (T (ρ h, y)) = y) ∧ ∀ u < p .left (ρ h), (hf (ρ h).1 u).re < x (ρ h) ∧ T (ρ h, (hf (ρ h).1 u).re) = u

theorem xi_val (hT : Inv G ρ p x T) (hh : h ∈ G) {v : ℝ} (hv : v < x (ρ h)) : westF p (ρ h) (xi p T v (ρ h) : ℝ) = (v:ℂ) ∧ (xi p T v (ρ h))⁻¹ = p .left (ρ h) - T (ρ h, v) := by
  obtain ⟨h1, h2⟩ := (hT h hh).1 v hv
  have h3 : (xi p T v (ρ h))⁻¹ = p .left (ρ h) - T (ρ h, v) := by
    unfold xi; rw [ite_eq_left (by linarith), inv_inv]
  refine ⟨?_, h3⟩
  rw [westF_real, h3, sub_sub_cancel, h2]

theorem xi_mem (hT : Inv G ρ p x T) (hh : h ∈ G) {y : ℝ} (hy : 0 < y) {v : ℝ} (hv : v = (westF p (ρ h) y).re) : xi p T v (ρ h) = y := by
  have h0 := inv_pos.2 hy
  have h1 := ((hT h hh).2 (p .left (ρ h) - y⁻¹) (by linarith)).2
  rw [← westF_real, ← hv] at h1
  unfold xi
  rw [h1, sub_sub_cancel, ite_eq_left h0, inv_inv]

/-- The guest for all rational radii. -/
theorem fib_guest (hk : flowing k) (hR : Read k θ d z G ρ p x t Z) (hU : Marked k U) (hd₀ : denseList hWin d₀) (hl : l = wallH k θ i.1 .left + period k)
    (h1 : l + φ * chi k < lam k) (h2 : |d.value i.2.1 + φ * chi k| < lam k) {h₀ : HField} (hh₀ : h₀ ∈ Gam d Φ G ρ p x .left i) {R' : ℝ} (hR' : 2 / (i.2.2.2 : ℝ) ≤ R') :
    ∀ᵐ g ∂cLaw k θ d .left i, Guest k φ (two l (d.value i.2.1)) U d₀ (range fun v : ℚ => xi p T v (ρ h₀)) (westF p (ρ h₀)) (westA p (ρ h₀)) (outer R') (invM k g) := by
  have Fr := frame_rec (g := crnF k θ (p .left (ρ h₀)) (Z h₀)) hR hh₀.1 hh₀.2 rfl hR'
  obtain ⟨m1, m2⟩ := inv_two k (d.value i.2.1) (wallH k θ i.1 .left)
  rw [← hl] at m2
  have h3 := ae_guest (k := k) (φ := φ) (b := two l (d.value i.2.1)) (U := U) (d₀ := d₀) (Ξ := range fun v : ℚ => xi p T v (ρ h₀)) hk (two_valid _ _) hU hd₀ (countable_range _)
    (by
      rintro _ ⟨v, rfl⟩
      have h0 : 0 < xi p T v (ρ h₀) := xi_pos _ _
      exact two_legal hk.1 h1 (fun _ => (abs_lt.1 h2).2) (fun h => absurd h (not_lt.2 h0.le)) (abs_lt.1 h2).1)
    (by
      rintro _ ⟨v, rfl⟩ -
      have h0 : 0 < xi p T v (ρ h₀) := xi_pos _ _
      refine ⟨fun h => h0.ne' ?_, ?_⟩
      · simpa [two] using h
      · rw [show (two l (d.value i.2.1)).value (xi p T v (ρ h₀)) = d.value i.2.1 from ite_eq_right (not_lt.2 h0.le)]; exact h2)
    Fr.op Fr.hol Fr.inj' Fr.lift Fr.maps
  rw [← m2] at h3
  exact ae_of_ae_map m1.aemeasurable h3

/-- **The probe follows the image of the path.** -/
theorem fib_runs (hk : flowing k) (hR : Read k θ d z G ρ p x t Z) (hU : Marked k U) (hd₀ : denseList hWin d₀) (hEc : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E)
    (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    (hT : Inv G ρ p x T) (hl : l = wallH k θ i.1 .left + period k) (h1 : l + φ * chi k < lam k) (h2 : |d.value i.2.1 + φ * chi k| < lam k) (r : Rec) :
    ∀ᵐ g ∂cLaw k θ d .left i, ∀ h ∈ Gam d Φ G ρ p x .left i, ρ h = r → (h, g) ∈ Wok k θ φ d z E U d₀ Φ G ρ p x Z i →
      (h, g) ∈ Runs Φ k φ l (d.value i.2.1) ρ p x T (fun v => d.line k v φ) i := by
  by_cases hex : ∃ h₀ ∈ Gam d Φ G ρ p x .left i, ρ h₀ = r
  swap
  · exact Eventually.of_forall fun g h hh he => absurd ⟨h, hh, he⟩ hex
  obtain ⟨h₀, hh₀, rfl⟩ := hex
  have a1 : ∀ᵐ g ∂cLaw k θ d .left i, ∀ R' : ℚ, 2 / (i.2.2.2 : ℝ) ≤ R' →
      Guest k φ (two l (d.value i.2.1)) U d₀ (range fun v : ℚ => xi p T v (ρ h₀)) (westF p (ρ h₀)) (westA p (ρ h₀)) (outer R') (invM k g) := by
    refine ae_all_iff.2 fun R' => ?_
    by_cases hR' : 2 / (i.2.2.2 : ℝ) ≤ R'
    · exact (fib_guest hk hR hU hd₀ hl h1 h2 hh₀ hR').mono fun g hg _ => hg
    · exact Eventually.of_forall fun g hg => absurd hg hR'
  have a2 := ae_all_iff.2 fun v : ℚ => fiber_ae (p := p) (T := T) (E := E) hk hl h1 h2 hEc v (ρ h₀)
  filter_upwards [a1, a2] with g Gu St h hh he hW v R' ε hR' hε hvx hq hA hfar s hs
  obtain ⟨⟨host, held⟩, hg⟩ := hW
  have hg := hg hh
  have hhG : h ∈ G := hh.1
  have Fr := frame_rec hR hhG hh.2 hg hR'
  have hpos : (0:ℝ) < i.2.2.2 := hh.2.pos
  have hR0 : (0:ℝ) < R' := lt_of_lt_of_le (by positivity) hR'
  have hA : Adm Φ p x R' ε (ρ h) := hA
  have hvx : (v:ℝ) < x (ρ h) := hvx
  have hq : |x (ρ h) - i.2.1| + 2 * ε ≤ i.2.2.1 := hq
  rw [← he] at Gu St
  obtain ⟨s1, s2, s3, -⟩ := St v
  have hfar : crv k φ l (d.value i.2.1) p T v (ρ h, g) ∈ Far (xi p T v (ρ h)) (R' + 1) := hfar
  rw [s1, ← s2] at hfar
  set X := sampleStage (k, wrd k φ l (d.value i.2.1) p T v (ρ h), fldU k φ p T v (ρ h, g)) with hX
  set ξ := xi p T v (ρ h) with hξ
  have hξ0 : 0 < ξ := xi_pos _ _
  have hGood : N5_3Fin.Good X.path := by rw [s2]; exact ((Gu R' hR').facts ξ ⟨v, rfl⟩).1
  have hξR : R' + 1 ≤ ξ := by
    have h3 := hfar ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [show X.path.run 0 = pt 0 from hGood.2.1] at h3
    have h4 : R' + 1 ≤ ‖(0:ℂ) + (ξ:ℂ)‖ := h3.resolve_left (OnePoint.coe_ne_infty _)
    rwa [zero_add, Complex.norm_real, Real.norm_of_nonneg hξ0.le] at h4
  -- a rational ball
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show x (ρ h) < x (ρ h) + ε/4 by linarith)
  obtain ⟨ε₁, e1, e2⟩ := exists_rat_btwn (show 5/4 * (ε:ℝ) < 3/2 * ε by linarith)
  have hball : closedBall (q:ℝ) ε₁ ⊆ ball (i.2.1 : ℝ) i.2.2.1 := fun y hy => by
    rw [mem_closedBall, Real.dist_eq] at hy
    rw [mem_ball, Real.dist_eq]
    calc |y - i.2.1| ≤ |y - q| + |(q:ℝ) - i.2.1| := abs_sub_le _ _ _
      _ ≤ |y - q| + (|(q:ℝ) - x (ρ h)| + |x (ρ h) - i.2.1|) := by gcongr; exact abs_sub_le _ _ _
      _ < i.2.2.1 := by rw [abs_of_pos (show 0 < (q:ℝ) - x (ρ h) by linarith)]; linarith
  obtain ⟨S, Ho⟩ := host q ε₁ (by linarith) hball
  have maps : MapsTo (westF p (ρ h)) ({z | 0 ≤ z.im} ∩ outer R') (ball ((q:ℝ):ℂ) ε₁) := fun w hw => by
    rw [mem_ball_iff_norm]
    have h3 := adm_all Fr hR hhG hΦ hA hw.1 hw.2
    calc ‖westF p (ρ h) w - ((q:ℝ):ℂ)‖ ≤ ‖westF p (ρ h) w - x (ρ h)‖ + ‖(x (ρ h) : ℂ) - ((q:ℝ):ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε₁ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (show 0 < (q:ℝ) - x (ρ h) by linarith)]; linarith
  have hpt : ∀ s ∈ Ico (0:ℝ) 1, ∃ w : ℂ, 0 ≤ w.im ∧ X.path.run s = pt w ∧ R' < ‖(ξ:ℂ) + w‖ := fun s hs => by
    have h1 := run_upper hGood ⟨hs.1, hs.2.le⟩
    have h2 := run_ne_pole hGood hs
    have h3 := hfar ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
    generalize X.path.run s = q at h1 h2 h3
    induction q using OnePoint.rec with
    | infty => exact absurd rfl h2
    | coe w =>
      refine ⟨w, N10_8Fin.mem_closed.1 h1, rfl, ?_⟩
      have h4 : R' + 1 ≤ ‖w + (ξ:ℂ)‖ := h3.resolve_left h2
      rw [add_comm]; linarith
  have hval := xi_val hT hhG hvx
  have fol := west_follow hk hR hhG hh.2 hg hR' hU Ho (Gu R' hR') isOpen_ball (fun w hw hw0 => hball (by
      rw [mem_ball_iff_norm] at hw
      rw [mem_closedBall, Real.dist_eq]
      have h3 : w - ((q:ℝ):ℂ) = ((w.re - q : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hw0])
      rw [h3, Complex.norm_real, Real.norm_eq_abs] at hw; exact hw.le)) maps
    (fun y hy ⟨v', hv'⟩ => ⟨v', xi_mem hT hhG hy hv'⟩) h1 held (fun j => hd₀.1 ⟨j, rfl⟩) hξ0 (by linarith) (v := v) (by rw [hval.1]; rfl) s2 s3
    (fun s hs => by
      obtain ⟨w, w1, w2, w3⟩ := hpt s hs
      refine ⟨(ξ:ℂ) + w, ⟨by simpa using w1, w3⟩, ?_⟩
      rw [w2]; show pt _ = pt (w + (ξ:ℂ)); rw [add_comm])
  -- the conclusion
  obtain ⟨w, w1, w2, w3⟩ := hpt s hs
  have w1' : 0 ≤ ((ξ:ℂ) + w).im := by simpa using w1
  have key : img (westΨ ⟨k,θ,d,z,h⟩) ξ X.path s = place Φ k φ l (d.value i.2.1) p T v s (ρ h, g) := by
    show westΨ _ (translate (ξ:ℂ) (X.path.run s)) = pt (Φ ((ρ h).1, (p .left (ρ h) : ℂ) - ((ξ : ℂ) + value ((crv k φ l (d.value i.2.1) p T v (ρ h, g)).run s))⁻¹))
    have S : Slit (⟨k,θ,d,z,h⟩ : Arrival).stem z (⟨k,θ,d,z,h⟩ : Arrival).x (⟨k,θ,d,z,h⟩ : Arrival).port (⟨k,θ,d,z,h⟩ : Arrival).seam := (hR.known h hhG).slit
    have hst : (⟨k,θ,d,z,h⟩ : Arrival).stem = (ρ h).1 := congrArg Prod.fst (hR.record h hhG)
    rw [hst] at S
    rw [s1, ← s2, w2, show value (pt w) = w from rfl, hΦ _ _ _ _ _ S _ (by
      rw [Complex.sub_im, Complex.ofReal_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
      exact div_nonneg w1' (Complex.normSq_nonneg _)), show translate (ξ:ℂ) (pt w) = pt ((ξ:ℂ) + w) from by show pt (w + (ξ:ℂ)) = _; rw [add_comm]]
    exact Fr.val _ w3 w1'
  rw [← key]
  rcases hs.1.eq_or_lt with h3 | h3
  · obtain ⟨u, hu, hL⟩ := fol (1/2) ⟨by norm_num, by norm_num⟩
    rw [← h3, hL.bot]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · obtain ⟨u, hu, hL⟩ := fol s ⟨h3, hs.2⟩
    rw [hL.top]
    exact ⟨u, ⟨hL.let_, hu.le⟩, rfl⟩

end IGBlueprint.Lib.N62_6Fin
