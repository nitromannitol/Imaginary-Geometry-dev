import IGBlueprint.Lib.N29_2Calibration
import IGBlueprint.Lib.N29_2OpeningChoice
import IGBlueprint.Lib.N29_2OpeningField

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

private abbrev OpeningCode := Bool × Bool × Bool
private def target (a : OpeningCode) : ℂ := if a.1 then Complex.I else -1 + Complex.I
private def radius (a : OpeningCode) : ℝ := if a.2.1 then 1 / 16 else 1 / 32
private def anchor (a : OpeningCode) : ℝ := if a.2.2 then 7 * radius a / 4 else -(7 * radius a / 4)
private def code (n : ℕ) : OpeningCode := (Encodable.decode n).getD (false, false, false)

private theorem opening_parameters (a : OpeningCode) :
    0 < radius a ∧ 8 * radius a < (target a).im ∧
      |anchor a| ∈ Ioo (3 * radius a / 2) (2 * radius a) := by
  obtain ⟨a, b, c⟩ := a
  cases a <;> cases b <;> cases c <;> norm_num [target, radius, anchor, mem_Ioo]

private theorem represented_parameters {z : ℂ} {R x : ℝ}
    (hz : z ∈ ({Complex.I, -1 + Complex.I} : Set ℂ))
    (hR : R ∈ ({(1 : ℝ) / 16, 1 / 32} : Set ℝ))
    (hx : x ∈ ({-(7 * R / 4), 7 * R / 4} : Set ℝ)) :
    ∃ n : ℕ, target (code n) = z ∧ radius (code n) = R ∧ anchor (code n) = x := by
  let a : OpeningCode := (decide (z = Complex.I), decide (R = 1 / 16), decide (x = 7 * R / 4))
  have hz' : target a = z := by
    by_cases h : z = Complex.I
    · simp [a, target, h]
    · simp [a, target, h, (mem_singleton_iff.1 ((mem_insert_iff.1 hz).resolve_left h)).symm]
  have hR' : radius a = R := by
    by_cases h : R = 1 / 16
    · simp [a, radius, h]
    · simp only [radius, a, decide_eq_true_eq, if_neg h]
      exact (mem_singleton_iff.1 ((mem_insert_iff.1 hR).resolve_left h)).symm
  have hx' : anchor a = x := by
    unfold anchor
    rw [hR']
    by_cases h : x = 7 * R / 4
    · simp [a, h]
    · have hh : x = -(7 * R / 4) := ((mem_insert_iff.1 hx).resolve_right
          (fun hi => h (mem_singleton_iff.1 hi)))
      simp [a, h, hh.symm]
  exact ⟨Encodable.encode a, by simpa [code, Encodable.encodek] using And.intro hz' (And.intro hR' hx')⟩

private abbrev GeneratedField := {e : PlaneRay // e.generated} × PlaneField

private def openingDriver (y : GeneratedField) : ℝ := -y.1.1.U 0
private def openingForce (y : GeneratedField) : ℝ := -y.1.1.V 0

private theorem measurable_openingDriver : Measurable openingDriver :=
  ((N24_5.measurable_rayU 0).comp (measurable_subtype_coe.comp measurable_fst)).neg

private theorem measurable_openingForce : Measurable openingForce :=
  (((N24_5.measurable_rayU 0).add (N24_5.measurable_rayX 0)).comp
    (measurable_subtype_coe.comp measurable_fst)).neg

private def fixedOpening (p : Seed) (z : ℂ) (R x : ℝ) (y : GeneratedField) : Opening :=
  PlaneTurn.before (openingDriver y) (openingForce y) p.ρ z R x

private def exteriorArgs : GeneratedField → PlaneField × {e : PlaneRay // e.generated} :=
  fun y => (y.2, y.1)

private def exteriorField (p : Seed) : PlaneField × {e : PlaneRay // e.generated} → Fld punctured :=
  fun y => pullAdd punctured (localCoord (y.2.1.inv 0))
    (fun u => -y.2.1.chartTerm p 0 (localCoord (y.2.1.inv 0) u)) y.1

private def openingArgs (p : Seed) : GeneratedField → Fld punctured × (ℝ × ℝ) :=
  fun y => (exteriorField p (exteriorArgs y), openingDriver y, openingForce y)

private def openingField (p : Seed) (z : ℂ) (R x : ℝ) : Fld punctured × (ℝ × ℝ) → Fld (hCap (2 * R)) :=
  fun y => let o := PlaneTurn.before y.2.1 y.2.2 p.ρ z R x
           pullAdd (hCap (2 * R)) o.f (o.correction p.q p.b) y.1

private def fixedOpeningPullback (p : Seed) (z : ℂ) (R x : ℝ) : GeneratedField → Fld (hCap (2 * R)) :=
  openingField p z R x ∘ openingArgs p

private theorem measurable_openingArgs (p : Seed) : Measurable (openingArgs p) := by
  have hm : Measurable (exteriorField p) := measurable_exterior_pullback p
  have ha : Measurable exteriorArgs := measurable_snd.prodMk measurable_fst
  have hA : Measurable (exteriorField p ∘ exteriorArgs) := hm.comp ha
  exact hA.prodMk (measurable_openingDriver.prodMk measurable_openingForce)

private theorem measurable_fixedOpeningPullback (p : Seed) (z : ℂ) (R x : ℝ)
    (hR : 0 < R) (hz : 8 * R < z.im) :
    Measurable (fixedOpeningPullback p z R x) := by
  have hm : Measurable (openingField p z R x) := measurable_inner_pullback_fixed p z R x hR hz
  exact hm.comp (measurable_openingArgs p)

/-- The index read from a single word-independent bank test family. -/
private theorem exists_fixedBankIndex {p : Seed} (hp : p.good) (z : ℂ) (R x : ℝ)
    (hR : 0 < R) (hz : 8 * R < z.im) :
    ∃ J : GeneratedField → ℤ, Measurable J ∧ ∀ y j,
      let o := fixedOpening p z R x y
      o.valid → o.unforced → o.interval = unmarkedAnchorInterval R x →
      (y.1.1.addIndex j).aligned p y.2 → J y = j := by
  let P := fixedOpeningPullback p z R x
  let test := fun k : ℕ => bankTest (hCap (2 * R)) (bumpIn (unmarkedAnchorInterval R x)) k
  let M := fun y : GeneratedField => limUnder atTop fun k : ℕ => P y (test k)
  have hP : Measurable P := measurable_fixedOpeningPullback p z R x hR hz
  have hM : Measurable M :=
    (StronglyMeasurable.limUnder fun k => ((LQGMetric.measurable_distOn_apply (test k)).comp
      hP).stronglyMeasurable).measurable
  let b := if x < 0 then -lam p.q else lam p.q
  refine ⟨fun y => ⌊(M y - b) / p.r⌋, ((hM.sub_const _).div_const _).floor, ?_⟩
  intro y j o hv hu hI hj
  have ho : o.a = y.1.1.lifted p.ρ 0 := rfl
  have hf := (N24_5Ray.atTip_of_generated y.1.2 0).1
  have hlim := (N29_1.bankLimit_of_aligned_index hf ho hv hu hj).limUnder_eq
  have hheight : o.word.heights p.q o.x = b := heights_at_unforced hu p.q
  change o.interval = _ at hI
  rw [hI, hheight] at hlim
  change M y = b + (j : ℝ) * p.r at hlim
  change ⌊(M y - b) / p.r⌋ = j
  rw [hlim, add_sub_cancel_left, mul_div_cancel_right₀ _ (N21_2.seed_r_pos hp).ne', Int.floor_intCast]

/-- The aligned integer is a Borel function of the generated base ray and the actual field.
Only the existing pointwise alignment property is needed for correctness. -/
theorem exists_measurable_alignedIndex_on_generated {p : Seed} (hp : p.good) :
    ∃ J : {e : PlaneRay // e.generated} × PlaneField → ℤ, Measurable J ∧
      ∀ y j, (y.1.1.addIndex j).aligned p y.2 → J y = j := by
  classical
  let ready := fun n (y : GeneratedField) => openingReady (openingDriver y) (openingForce y)
    p.ρ (target (code n)) (radius (code n)) (anchor (code n))
  have hready (n : ℕ) : MeasurableSet {y | ready n y} :=
    measurableSet_openingReady measurable_openingDriver measurable_openingForce p.ρ _ _ _
  have hcover (y : GeneratedField) : ∃ n, ready n y := by
    have hw : (CircleWord.reciprocal (openingDriver y) (openingForce y) p.ρ).legal :=
      legal_lifted_of_generated y.1.2 hp.2 0
    obtain ⟨z, hz, R, hR, x, hx, hvalid, hu, -, hm⟩ := exists_opening_avoiding_annulus_mark hw
    obtain ⟨n, hz', hR', hx'⟩ := represented_parameters hz hR hx
    refine ⟨n, ?_⟩
    change openingReady (openingDriver y) (openingForce y) p.ρ (target (code n)) (radius (code n)) (anchor (code n))
    rw [hz', hR', hx']
    exact ⟨hvalid.2.2.2.1 (0 : Fin 1), hm, hu (0 : Fin 1)⟩
  have hc (n : ℕ) := opening_parameters (code n)
  choose read hread hspec using fun n : ℕ => exists_fixedBankIndex hp (target (code n))
    (radius (code n)) (anchor (code n)) (hc n).1 (hc n).2.1
  refine ⟨fun y => read (Nat.find (hcover y)) y, Measurable.find hread hready hcover, ?_⟩
  intro y j hj
  let n := Nat.find (hcover y)
  have hn : ready n y := Nat.find_spec (hcover y)
  have hw : (CircleWord.reciprocal (openingDriver y) (openingForce y) p.ρ).legal :=
    legal_lifted_of_generated y.1.2 hp.2 0
  obtain ⟨hv, hu, hI⟩ := openingReady_spec hw (hc n).1 (hc n).2.1 (hc n).2.2 hn
  exact hspec n y j hv hu hI hj

end IGBlueprint.Lib.N29_2
