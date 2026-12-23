import IGBlueprint.Lib.N62_6FinQEAex
import IGBlueprint.Lib.N62_6FinQEMrg
import IGBlueprint.Lib.N62_6FinDefsC

/-!
# Node 62.6, east: the sampled field for almost every sample

`EaH`: the facts about the field of the half-plane and its change `T`; `EaJ`: the facts about the sampled field. `ea_kernel`: both hold almost surely, for one index.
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

variable {k θ φ : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {i : Idx} {U : Set (Word × (Curve × HField))} {d₀ : ℕ → ℂ}

/-- The line with constant data after a change of the field. -/
def eaV (k c₀ φ : ℝ) (T : HField) (v : ℝ) (h : HField) : Curve := chd (two c₀ c₀) k v φ (h + T)

/-- The other line, seen from `v`. -/
def eaD (k c₀ φ : ℝ) (T : HField) (v : ℝ) (h : HField) (v' : ℚ) : Curve := ((two c₀ c₀).line k v' φ (h + T)).map (translate (-((v:ℝ):ℂ)))

/-- What is known about the field of the half-plane. -/
structure EaH (k φ c₀ : ℝ) (d : Steps) (B : Set ℂ) (T : HField) (U : Set (Word × (Curve × HField))) (d₀ : ℕ → ℂ) (J : Set ℝ) (h : HField) : Prop where
  host : Host k φ c₀ d B T U d₀ J h
  far : ∀ v : ℚ, ∀ R : ℝ, ∃ y > R, realPt y ∈ (eaV k c₀ φ T v h).trace
  cor : ∀ v : ℚ, CornerAt (eaV k c₀ φ T v h) v (eaD k c₀ φ T v h)

theorem ae_eaH (hk : flowing k) (hC : CornerStep k) (hd : d.valid) (hU : Marked k U) (hd₀ : denseList hWin d₀) {c₀ l : ℝ} (hn : EaNum k φ l c₀) {m q s : ℝ}
    (hq : q < s) (hs : 0 < s) (hJ : ∀ y ∈ ball m s, d.value y = c₀ ∧ y ∉ d.changes) :
    ∃ T : HField, Measurable (fun h : HField => h + T) ∧ ∀ᵐ h ∂d.law, EaH k φ c₀ d (ball (m:ℂ) q) T U d₀ (ball m s) h := by
  obtain ⟨T, t1, t2, -, t4⟩ := ae_host (φ := φ) hk hd hU hd₀ (J := ball m s) isOpen_ball (mem_ball_self hs) hJ hn.abs (B := ball (m:ℂ) q) isOpen_ball isBounded_ball
    (fun w hw h0 => by
      have h1 := mem_closedBall_iff_norm.1 (closure_ball_subset_closedBall hw)
      rw [mem_ball, Real.dist_eq]
      have h2 := (w - (m:ℂ)).abs_re_le_norm
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      linarith)
  have back : ∀ {Q : HField → Prop}, (∀ᵐ h ∂(two c₀ c₀).law, Q h) → ∀ᵐ h ∂d.law, Q (h + T) := fun hQ => ae_of_ae_map t1.aemeasurable (t2.ae_le hQ)
  refine ⟨T, t1, ?_⟩
  filter_upwards [t4, back (ae_all_iff.2 fun v : ℚ => ae_far_line hk hn.abs hn.low v), back (ae_all_iff.2 fun v : ℚ => hC c₀ φ hn.abs v)] with h h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- What is known about the sampled field. -/
structure EaJ (k θ φ l c₀ R' m q : ℝ) (T : HField) (Φ : Curve × ℂ → ℂ) (ρ : HField → Rec) (p : Side → Rec → ℝ) (x : Rec → ℝ) (t : ℚ → Rec → ℝ) (Z : HField → HField)
    (U : Set (Word × (Curve × HField))) (h g : HField) : Prop where
  eq : restrictField (capW R') g = cFld k θ p .right R' (ρ h, Z h)
  evt : (h, g) ∈ EaEvt k φ l c₀ R' m q T Φ ρ p x t
  cor : EaG k φ l c₀ U g

/-- **The sampled field.** -/
theorem ea_kernel (hk : flowing k) (hR : Read k θ d z G ρ p x t Z) (hd : d.valid) (hΦm : Measurable Φ)
    (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w) (hU : Marked k U) (hd₀ : denseList hWin d₀) (i : Idx)
    (hn : EaNum k φ (wallH k θ i.1 .right) (d.value i.2.1)) {T : HField} (hT : Measurable fun h : HField => h + T) {m q q' : ℝ} (hqq : q < q') {J : Set ℝ}
    (hBJ : ∀ w ∈ ball (m:ℂ) q', w.im = 0 → w.re ∈ J) (hH : ∀ᵐ h ∂d.law, Host k φ (d.value i.2.1) d (ball (m:ℂ) q') T U d₀ J h) :
    ∀ᵐ h ∂d.law, h ∈ Gam d Φ G ρ p x .right i → ∃ g, EaJ k θ φ (wallH k θ i.1 .right) (d.value i.2.1) (i.2.2.2/2) m q T Φ ρ p x t Z U h g := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hsb' : StandardBorelSpace (Fld (capW (i.2.2.2/2))) := LQGMetric.standardBorelSpace_distOn _
  have hne : Nonempty HField := ⟨0⟩
  have hP := N42_1Fin.prob_law hk hd
  obtain ⟨K, k1, k2, k3, k4⟩ := corner_ext hk hR hd hΦm hΦ .right i
  have hν : cLaw k θ d .right i = (two (wallH k θ i.1 .right) (d.value i.2.1)).law := rfl
  have hPν : IsProbabilityMeasure (two (wallH k θ i.1 .right) (d.value i.2.1)).law := N42_1Fin.prob_law hk (two_valid _ _)
  rw [hν] at k2 k4
  generalize wallH k θ i.1 .right = l at *
  generalize d.value i.2.1 = c₀ at *
  -- facts about the sampled field alone
  have a1 : ∀ᵐ w ∂d.law ⊗ₘ K, EaG k φ l c₀ U w.2 := by
    have h1 : (d.law ⊗ₘ K).map Prod.snd ≪ (two l c₀).law := by
      have h2 := k2.map measurable_snd
      have hm : Measurable fun q : HField × HField => (ρ q.1, q.2) := (hR.mr.comp measurable_fst).prodMk measurable_snd
      rw [Measure.map_map measurable_snd hm] at h2
      refine Measure.AbsolutelyContinuous.trans h2 ?_
      rw [Measure.map_snd_prod]
      exact Measure.smul_absolutelyContinuous
    exact ae_of_ae_map measurable_snd.aemeasurable (h1.ae_le (ae_eaG hk hU hn))
  -- the event
  have hmE : MeasurableSet (EaEvt k φ l c₀ (i.2.2.2/2) m q T Φ ρ p x t) := meas_eaEvt hk hΦm hR.mr hR.mp hR.mx hR.mt hT _ _ _
  have hGm : MeasurableSet (Gam d Φ G ρ p x .right i) := hR.ev.inter (hR.mr (meas_loc hΦm hR.mp hR.mx .right i))
  have hW1 : ∀ᵐ w ∂d.law ⊗ₘ K, w.1 ∈ Gam d Φ G ρ p x .right i → restrictField (capW (i.2.2.2/2)) w.2 = cFld k θ p .right (i.2.2.2/2) (ρ w.1, Z w.1) := by
    refine Measure.ae_compProd_of_ae_ae ?_ ?_
    · refine (measurable_fst hGm).imp ?_
      exact measurableSet_eq_fun ((meas_near _).comp measurable_snd) ((meas_cFld hR.mp .right _).comp ((hR.mr.prodMk hR.mZ).comp measurable_fst))
    · filter_upwards [k3] with h hh
      by_cases h1 : h ∈ Gam d Φ G ρ p x .right i
      · exact (hh h1).mono fun g hg _ => hg
      · exact Eventually.of_forall fun g h2 => absurd h2 h1
  have hW2 : ∀ᵐ w ∂d.law ⊗ₘ K, Host k φ c₀ d (ball (m:ℂ) q') T U d₀ J w.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [show (d.law ⊗ₘ K).map Prod.fst = d.law from Measure.fst_compProd _ _]; exact hH)
  have a2 := k4 {w | Host k φ c₀ d (ball (m:ℂ) q') T U d₀ J w.1 ∧ (w.1 ∈ Gam d Φ G ρ p x .right i → restrictField (capW (i.2.2.2/2)) w.2 = cFld k θ p .right (i.2.2.2/2) (ρ w.1, Z w.1))}
    _ hmE.nullMeasurableSet (hW2.and hW1) fun r => (ea_fixed hk hR hΦ hU hd₀ hn hqq hBJ i r).mono fun g hg h h1 h2 h3 => hg h h1 h2 ⟨h3.1, h3.2 h1⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd (a1.and (hW1.and a2))] with h hh h1
  have : IsProbabilityMeasure (K h) := k1.isProbabilityMeasure h
  obtain ⟨g, g1, g2, g3⟩ := hh.exists
  exact ⟨g, g2 h1, g3 h1, g1⟩

end IGBlueprint.Lib.N62_6Fin
