import IGBlueprint.Lib.N37_4FinBnkOrbE
import IGBlueprint.Lib.N37_4FinBnkOrbG

/-!
# Node 37.4, `OrbitStep`: the orbit given the stopped ray

`orb_win`: if the shifted disc field gives a path which misses the window in the exterior chart, the ray of the shifted plane field misses the
window after the time `s`. `orb_fib`: this happens for some member of the group, almost surely for the conditional law given the stopped ray.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N40_2Rep (Choice fieldLaw redD record_word gen_addIndex lft)
open IGBlueprint.Lib.N22_1Fin (SamePast slide dirFld lift)
open IGBlueprint.Lib.N28_1Fin (GoodPlane)

variable {p : Seed} {G : CircleWord → DiskField → Radial} {F : WPField p.r → PlaneRay} {V : Window}

/-- The word of the record. -/
theorem wd_eq (e : PlaneRay) (ρ s : ℝ) :
    (e.record ρ s).2.2 = CircleWord.reciprocal (-fracTurn (e.U s)) (-(fracTurn (e.U s) + e.X s)) ρ := by
  rw [neg_add]; rfl

theorem wd_lift (e : PlaneRay) (ρ s : ℝ) : (lift 0 s e).lifted ρ s = (e.record ρ s).2.2 := by
  have h := N22_1Fin.turn_spec (e.U s)
  have h1 : (lift 0 s e).U s = fracTurn (e.U s) := by
    show e.U s + ((0 - N22_1Fin.turn (e.U s) : ℤ) : ℝ) * fullTurn = _
    push_cast; linarith
  rw [wd_eq]
  unfold PlaneRay.lifted PlaneRay.V
  rw [h1]; rfl

/-- The uniqueness of the disc field, as given by `exists_bnk_set`. -/
def UniqD (p : Seed) (E : Set DiskField) : Prop := ∀ U X : ℝ, X ∈ Icc 0 fullTurn → (CircleWord.reciprocal (-U) (-(U + X)) p.ρ).legal →
  ∀ b b' : DiskField, b - mnD p U X ∈ E → b' - mnD p U X ∈ E → redD p b = redD p b' → b = b'

/-- **The ray of the shifted field misses the window.** -/
theorem orb_win (hp : p.good) {E : Set DiskField} (hE : UniqD p E) (hV : Bornology.IsBounded (points V)) {e e' : PlaneRay} {s : ℝ}
    (he : e.generated) (he' : e'.generated) {n : ℤ} (hs : SamePast (e.addIndex n) e' s) {y : WPField p.r} {b b' : DiskField} {c : Ix →₀ ℤ}
    (hb : redD p b = e.rechart p s y) (hb' : redD p b' = e'.rechart p s (slide (dirFld ⊤ (sm c) 1) y))
    (hi : e'.inward s = G (e'.record p.ρ s).2.2 b') (h1 : b' - mnW p (e'.record p.ρ s).2.2 ∈ E)
    (h2 : b + thD e s c - mnW p (e.record p.ρ s).2.2 ∈ E) (h3 : (G (e.record p.ρ s).2.2 (b + thD e s c)).W ∈ avW (orbK e s V)) :
    ∀ t ≥ s, e'.η t ∉ closure (points V) := by
  rw [rec_same hs] at hi h1
  rw [rechart_same hs, rechart_slide he hp hb] at hb'
  have hl := (record_word hp he s).2
  rw [wd_eq] at h1 h2 hl
  have h4 := hE _ _ (N73_1Fin.mem_Icc_of_generated he s) hl _ _ h1 h2 hb'
  rw [h4] at hi
  rw [← hi] at h3
  have hK : orbK e' s V = orbK e s V := by
    unfold orbK
    rw [← hs.inv le_rfl]; rfl
  refine orb_miss he' fun t => ?_
  rw [hK]
  refine (avW_iff (orbK_compact he hV) (N21_2Fin.cont_inward he' s) (fun t => ((he' (s + t)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.2 t le_rfl |>.1) ?_).1 h3 t
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h5 := ((he' (s + t + 1)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.1
  refine h5.continuousAt ?_
  have h6 : IsOpen {u : ℝ≥0 | s + (u : ℝ) < s + t + 1} := isOpen_lt (continuous_const.add NNReal.continuous_coe) continuous_const
  exact mem_of_superset (h6.mem_nhds (show s + (t : ℝ) < s + t + 1 by linarith)) fun u hu =>
    (show s + (u : ℝ) < s + t + 1 from hu).le

/-- The facts about the field `y` which hold almost surely. -/
structure GdF (p : Seed) (G : CircleWord → DiskField → Radial) (F : WPField p.r → PlaneRay) (E : Set DiskField) (s : ℝ) (y : WPField p.r) : Prop where
  plane : GoodPlane (F y)
  nice : N28_4Fin.Nice (F y)
  inn : (F y).X s ∈ Ioo 0 (2 * π)
  sh : ∀ c : Ix →₀ ℤ, N28_4Fin.Nice (F (slide (dirFld ⊤ (sm c) 1) y)) ∧ (F (slide (dirFld ⊤ (sm c) 1) y)).generated ∧
    (∀ T, tsupport (sm c).1 ⊆ (F y).outside T → ∀ t ≤ T, (F (slide (dirFld ⊤ (sm c) 1) y)).η t = (F y).η t) ∧
    ∃ b : DiskField, redD p b = (F (slide (dirFld ⊤ (sm c) 1) y)).rechart p s (slide (dirFld ⊤ (sm c) 1) y) ∧
      (F (slide (dirFld ⊤ (sm c) 1) y)).inward s = G ((F (slide (dirFld ⊤ (sm c) 1) y)).record p.ρ s).2.2 b ∧
      b - mnW p ((F (slide (dirFld ⊤ (sm c) 1) y)).record p.ρ s).2.2 ∈ E

/-- Some member of the group brings the ray out of the window. -/
def Reach (F : WPField p.r → PlaneRay) (s : ℝ) (V : Window) (y : WPField p.r) : Prop :=
  ∃ c ∈ ixIn ((F y).exterior s), ∀ t ≥ s, (F (slide (dirFld ⊤ (sm c) 1) y)).η t ∉ closure (points V)

/-- **The step in the conditional law.** -/
theorem orb_fib (hR : RadialMiss) (hp : p.good) (hq : flowing p.q) (hG : Choice p G) {E : Set DiskField} (mE : MeasurableSet E)
    (hEa : ∀ᵐ g ∂gffLaw dWin fun _ => (0 : ℝ), g ∈ E) (hE : UniqD p E) (hV : Bornology.IsBounded (points V)) {s : ℝ}
    {μ : Measure PlaneField} {y₀ : WPField p.r} (h₀ : GdF p G F E s y₀) (hη : (F y₀).η s ∉ closure (points V)) (hf : Free (F y₀) s V)
    (hfib : ∀ Q : Set DiskField, MeasurableSet Q → (∀ᵐ b ∂fieldLaw p ((F y₀).record p.ρ s).2.2, b ∈ Q) → ∀ᵐ h ∂μ, ∃ b ∈ Q,
      redD p b = (F (reduceField p.r h)).rechart p s (reduceField p.r h) ∧
        (F (reduceField p.r h)).inward s = G ((F y₀).record p.ρ s).2.2 b)
    (hμ : ∀ᵐ h ∂μ, GdF p G F E s (reduceField p.r h) ∧ orbA F s h = (lift 0 s (F y₀)).absolute s) :
    ∀ᵐ h ∂μ, Reach F s V (reduceField p.r h) := by
  set e := F y₀
  set wd := (e.record p.ρ s).2.2 with hwd
  have he : e.generated := h₀.plane.gen
  have hl : wd.legal := (record_word hp he s).2
  let N : Set DiskField := {b | (G wd b).W ∈ avW (orbK e s V)}
  have hN : MeasurableSet N := (N20_1R.measurable_W.comp (hG.ver wd hl).1) (measurableSet_avW _)
  have hpos : fieldLaw p wd N ≠ 0 := by
    have hl' := hl
    show fieldLaw p wd {b | (G wd b).W ∈ avW (orbK e s V)} ≠ 0
    rw [hwd, wd_eq] at hl' ⊢
    exact orb_pos hR hp hq h₀.inn (orbK_compact he hV) orbK_sub (orb_opn h₀.plane hη hf) hG hl'
  let e₁ := lift 0 s e
  have he₁ : e₁.generated := gen_addIndex he _
  have hlaw : lawD p e₁ s = fieldLaw p wd := by
    show gffLaw dWin ((e₁.lifted p.ρ s).harmonic p.q p.C) = _
    rw [wd_lift]; rfl
  let N' : Set DiskField := {b | b - mnW p wd ∈ E}
  have hN' : MeasurableSet N' := (N25_2.measurable_sub_fld _) mE
  have a1 := orb_full (p := p) (s := s) he₁ hN (by rw [hlaw]; exact hpos)
  have a2 := orb_quasi (p := p) (s := s) he₁ hN' (by rw [hlaw]; exact ae_mean mE hEa wd)
  rw [hlaw] at a1 a2
  let Q : Set DiskField := {b | ∃ c ∈ ixIn (e₁.exterior s), b + thD e₁ s c ∈ N ∩ N'}
  have hQ : MeasurableSet Q := by
    have : Q = ⋃ c : ixIn (e₁.exterior s), (fun b : DiskField => b + thD e₁ s c.1) ⁻¹' (N ∩ N') := by
      ext b; simp only [Q, mem_ofPred_eq, mem_iUnion, mem_preimage, Subtype.exists, exists_prop]
    rw [this]
    exact MeasurableSet.iUnion fun c => (N25_2.measurable_add_fld _) (hN.inter hN')
  have a3 : ∀ᵐ b ∂fieldLaw p wd, b ∈ Q := by
    filter_upwards [a1, a2] with b ⟨c, hc, h1⟩ h2 using ⟨c, hc, h1, h2 c hc⟩
  filter_upwards [hfib Q hQ a3, hμ] with h ⟨b, ⟨c, hc, h1, h2⟩, h3, h4⟩ ⟨h5, h6⟩
  set y := reduceField p.r h
  have hs1 : SamePast (lift 0 s (F y)) e₁ s := N26_1Fin.samePast_of_absolute h6
  have hrec : (F y).record p.ρ s = e.record p.ρ s := by
    rw [← lift_record (F y), ← lift_record e]
    exact congrArg (fun x : PlaneRay => x.record p.ρ s) h6
  have hinv : (F y).inv s = e.inv s := hs1.inv le_rfl
  have hext : (F y).exterior s = e₁.exterior s := hs1.exterior le_rfl
  have hth : thD (F y) s c = thD e₁ s c := by
    have h7 : lft (F y) s (sm c).1 = lft e₁ s (sm c).1 := by
      funext w
      show lft (F y) s (sm c).1 w = lft e s (sm c).1 w
      unfold lft; rw [hinv]
    show regular dWin _ = regular dWin _
    rw [h7]
  have hK : orbK (F y) s V = orbK e s V := by unfold orbK; rw [hinv]
  have hc' : c ∈ ixIn ((F y).exterior s) := by rw [hext]; exact hc
  obtain ⟨k1, k2, k3, b', k4, k5, k6⟩ := h5.sh c
  obtain ⟨n, hn⟩ := past_same h5.nice k1 (k3 s ((ixIn_supp hc').trans (N21_3.exterior_subset_outside (N21_2Fin.rd h5.plane.gen s))))
  refine ⟨c, hc', orb_win hp hE hV h5.plane.gen k2 hn h3 k4 k5 k6 ?_ ?_⟩
  · rw [hrec, hth]; exact h2
  · rw [hrec, hth, hK]; exact h1

end IGBlueprint.Lib.N37_4Fin
