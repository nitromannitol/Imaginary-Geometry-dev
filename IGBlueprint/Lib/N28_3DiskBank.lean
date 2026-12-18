import IGBlueprint.Lib.N29_1CutBankCovariance
import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- The canonical representative on any nonempty window is measurable. -/
theorem measurable_mod_rep_window {V : Window} (hV : (points V).Nonempty) {r : ℝ} (hr : 0 < r) :
    Measurable (fun h : ModField V r => h.rep) := by
  intro B hB
  change MeasurableSet (reduceField r ⁻¹' ((fun h : ModField V r => h.rep) ⁻¹' B))
  have he : reduceField r ⁻¹' ((fun h : ModField V r => h.rep) ⁻¹' B) = N25_2Pin.canon r ⁻¹' B := by
    ext g
    simp only [mem_preimage,N25_2Pin.rep_reduce hV hr]
  rw [he]
  exact N25_2Pin.measurable_canon r hB

/-- The selected bank reading is Borel directly in the reciprocal disk
field and the two observed real force coordinates. -/
theorem measurable_capBankRead (p : Seed) (n : ℕ) :
    Measurable (fun y : Fld punctured × (ℝ × ℝ) => capBankRead p y.2.1 y.2.2 y.1 n) := by
  let i := fun y : Fld punctured × (ℝ × ℝ) => openingCodeIndex p.ρ y.2.1 y.2.2
  have hi : Measurable i := (measurable_openingCodeIndex p.ρ).comp measurable_snd
  let B := fun m (y : Fld punctured × (ℝ × ℝ)) =>
    let a := code m
    let o := PlaneTurn.before y.2.1 y.2.2 p.ρ (target a) (radius a) (anchor a)
    let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
    pullAdd (hCap (2*radius a)) o.f (o.correction p.q p.b) y.1 φ -
      (if anchor a < 0 then -lam p.q else lam p.q)
  have hB (m : ℕ) : Measurable (B m) := by
    let a := code m
    let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
    exact ((N25_2.measurable_eval φ).comp (measurable_inner_pullback_fixed p (target a) (radius a) (anchor a)
      (opening_parameters a).1 (opening_parameters a).2.1)).sub_const _
  change Measurable (fun y => B (i y) y)
  exact measurable_countable_read i hi B hB

/-- A true anchored law of the selected normalized opening forces the
unanchored real representative's bank limit to be an integer period. -/
theorem capBankRead_integer_of_anchor {p : Seed} {w v : ℝ}
    (hw : (CircleWord.reciprocal w v p.ρ).legal) (K : Fld punctured)
    (hanchor : let a := code (openingCodeIndex p.ρ w v)
      let o := PlaneTurn.before w v p.ρ (target a) (radius a) (anchor a)
      ∃ h : Fld (hCap (2*o.R)), reduceField p.r h = reduceField p.r
        (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) K) ∧ o.reads p.q h) :
    ∃ j : ℤ, Tendsto (fun n => capBankRead p w v K n) atTop (𝓝 ((j : ℝ)*p.r)) := by
  let a := code (openingCodeIndex p.ρ w v)
  let o := PlaneTurn.before w v p.ρ (target a) (radius a) (anchor a)
  obtain ⟨hv,hu,hI⟩ := openingCodeIndex_spec hw
  obtain ⟨h,he,hlim⟩ := hanchor
  obtain ⟨j,hj⟩ := N25_2Pin.reduce_eq_iff.1 he
  have hmass := BankTest.eventually_mass_bankTest (show o.valid from hv)
  have hheight := heights_at_unforced (show o.unforced from hu) p.q
  change o.interval = _ at hI
  rw [hI] at hmass
  change Tendsto (fun n => h (bankTest _ (bumpIn o.interval) n)) atTop (𝓝 (o.word.heights p.q o.x)) at hlim
  rw [hI] at hlim
  refine ⟨j,?_⟩
  have hlim' := (hlim.add_const ((j : ℝ)*p.r)).sub_const (o.word.heights p.q o.x)
  have hlim'' : Tendsto (fun n => (h (bankTest _ (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n) +
      (j : ℝ)*p.r) - o.word.heights p.q o.x) atTop (𝓝 ((j : ℝ)*p.r)) := by
    convert hlim' using 1 <;> ring
  refine hlim''.congr' ?_
  filter_upwards [hmass] with n hn
  let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
  have hmass' : mass φ = 1 := hn
  change h φ+(j : ℝ)*p.r-o.word.heights p.q o.x = capBankRead p w v K n
  change pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) K = shift h ((j : ℝ)*p.r) at hj
  change h φ+(j : ℝ)*p.r-o.word.heights p.q o.x =
    pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) K φ - (if anchor a < 0 then -lam p.q else lam p.q)
  rw [hj,N25_2Pin.shift_apply,hmass',mul_one,hheight]

/-- Changing any regular disk representative by a real shift changes its
selected bank read by exactly that shift for all sufficiently fine tests. -/
theorem capBankRead_shift {p : Seed} {w v : ℝ} (hw : (CircleWord.reciprocal w v p.ρ).legal)
    (K : Fld punctured) (d : ℝ) :
    ∀ᶠ n in atTop, capBankRead p w v (shift K d) n = capBankRead p w v K n+d := by
  let a := code (openingCodeIndex p.ρ w v)
  let o := PlaneTurn.before w v p.ρ (target a) (radius a) (anchor a)
  obtain ⟨hv,hu,hI⟩ := openingCodeIndex_spec hw
  have hR : 0 < o.R := hv.2.1
  have hz : 8*o.R < o.z.im := hv.2.2.1
  obtain ⟨hd,hi,hm⟩ := PlaneTurn.opening_chart w v p.ρ (target a) (radius a) (anchor a) hR hz
  have hsub : points (hCap (2*o.R)) ⊆ ball (0 : ℂ) (3*o.R) := by
    intro z hz
    have h := (PlaneTurn.mem_of_points_hCap hz).2
    rw [mem_ball,dist_zero_right]
    linarith
  have hg := (PlaneTurn.continuousOn_correction w v p.ρ (target a) (radius a) (anchor a) hR hz p.q p.b).mono hsub
  have hshift := PlaneTurn.pullAdd_shift hd hi hm hg d 0 (fun _ _ => (sub_zero _).symm) K
  have hmass := BankTest.eventually_mass_bankTest (show o.valid from hv)
  change o.interval = _ at hI
  rw [hI] at hmass
  filter_upwards [hmass] with n hn
  let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
  have hmass' : mass φ = 1 := hn
  change pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (shift K d) φ-
    (if anchor a < 0 then -lam p.q else lam p.q) =
    pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) K φ-
    (if anchor a < 0 then -lam p.q else lam p.q)+d
  simp only [sub_zero] at hshift
  rw [hshift,N25_2Pin.shift_apply,hmass',mul_one]
  ring

end IGBlueprint.Lib.N28_3
