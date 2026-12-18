import IGBlueprint.Lib.N29_2Calibration
import IGBlueprint.Lib.N29_2OpeningChoice
import IGBlueprint.Lib.N29_2OpeningField

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

abbrev OpeningCode := Bool × Bool × Bool
def target (a : OpeningCode) : ℂ := if a.1 then Complex.I else -1 + Complex.I
def radius (a : OpeningCode) : ℝ := if a.2.1 then 1 / 16 else 1 / 32
def anchor (a : OpeningCode) : ℝ := if a.2.2 then 7 * radius a / 4 else -(7 * radius a / 4)
def code (n : ℕ) : OpeningCode := (Encodable.decode n).getD (false, false, false)

theorem opening_parameters (a : OpeningCode) :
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

/-- The first admissible opening in the finite rational family, with a default
when the circle word is not legal. The choice depends only on its two marks. -/
def openingCodeIndex (ρ w v : ℝ) : ℕ := by
  classical
  let ready := fun n => openingReady w v ρ (target (code n)) (radius (code n)) (anchor (code n))
  exact Nat.find (show ∃ n, ready n ∨ (¬ (∃ j, ready j) ∧ n = 0) from by
    classical
    by_cases h : ∃ n, ready n
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr ⟨h,rfl⟩⟩)

theorem measurable_openingCodeIndex (ρ : ℝ) :
    Measurable fun z : ℝ × ℝ => openingCodeIndex ρ z.1 z.2 := by
  classical
  let ready := fun n (z : ℝ × ℝ) => openingReady z.1 z.2 ρ
    (target (code n)) (radius (code n)) (anchor (code n))
  have hm (n : ℕ) : MeasurableSet {z | ready n z} :=
    measurableSet_openingReady measurable_fst measurable_snd ρ _ _ _
  let pred := fun n z => ready n z ∨ (¬ (∃ j, ready j z) ∧ n = 0)
  have hp (n : ℕ) : MeasurableSet {z | pred n z} := by
    by_cases hn : n = 0
    · have he : {z | pred n z} = {z | ready n z} ∪ (⋃ j, {z | ready j z})ᶜ := by
        ext z; simp [pred,hn]
      rw [he]
      exact (hm n).union (MeasurableSet.iUnion hm).compl
    · simpa [pred,hn] using hm n
  have hcov (z : ℝ × ℝ) : ∃ n, pred n z := by
    by_cases h : ∃ n, ready n z
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr ⟨h,rfl⟩⟩
  exact Measurable.find (fun n => measurable_const (a := n)) hp hcov

theorem openingCodeIndex_ready {w v ρ : ℝ} (hw : (CircleWord.reciprocal w v ρ).legal) :
    let a := code (openingCodeIndex ρ w v)
    openingReady w v ρ (target a) (radius a) (anchor a) := by
  classical
  obtain ⟨z,hz,R,hR,x,hx,hvalid,hu,-,hm⟩ := exists_opening_avoiding_annulus_mark hw
  obtain ⟨n,hz',hR',hx'⟩ := represented_parameters hz hR hx
  have hready : ∃ j, openingReady w v ρ (target (code j)) (radius (code j)) (anchor (code j)) := by
    refine ⟨n,?_⟩
    rw [hz',hR',hx']
    exact ⟨hvalid.2.2.2.1 (0 : Fin 1),hm,hu (0 : Fin 1)⟩
  have h := Nat.find_spec (show ∃ n, openingReady w v ρ (target (code n)) (radius (code n))
      (anchor (code n)) ∨ (¬ (∃ j, openingReady w v ρ (target (code j)) (radius (code j))
      (anchor (code j))) ∧ n = 0) from by
    obtain ⟨j,hj⟩ := hready
    exact ⟨j,Or.inl hj⟩)
  change openingReady w v ρ (target (code (openingCodeIndex ρ w v))) (radius (code (openingCodeIndex ρ w v)))
    (anchor (code (openingCodeIndex ρ w v))) ∨ _ at h
  exact h.resolve_right fun h => h.1 hready

theorem openingCodeIndex_spec {w v ρ : ℝ} (hw : (CircleWord.reciprocal w v ρ).legal) :
    let a := code (openingCodeIndex ρ w v)
    let o := PlaneTurn.before w v ρ (target a) (radius a) (anchor a)
    o.valid ∧ o.unforced ∧ o.interval = unmarkedAnchorInterval (radius a) (anchor a) := by
  have hc := opening_parameters (code (openingCodeIndex ρ w v))
  exact openingReady_spec hw hc.1 hc.2.1 hc.2.2 (openingCodeIndex_ready hw)

abbrev GeneratedField := {e : PlaneRay // e.generated} × PlaneField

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

/-- A real bank reading with the unforced chordal height subtracted. -/
def fixedBankRead (p : Seed) (z : ℂ) (R x : ℝ) (n : ℕ) (y : GeneratedField) : ℝ :=
  fixedOpeningPullback p z R x y (bankTest (hCap (2*R)) (bumpIn (unmarkedAnchorInterval R x)) n)
    - (if x < 0 then -lam p.q else lam p.q)

theorem measurable_fixedBankRead (p : Seed) (z : ℂ) (R x : ℝ)
    (hR : 0 < R) (hz : 8*R < z.im) (n : ℕ) : Measurable (fixedBankRead p z R x n) :=
  ((LQGMetric.measurable_distOn_apply _).comp (measurable_fixedOpeningPullback p z R x hR hz)).sub_const _

/-- The selected real bank reading depends on the same finite opening family used
in the aligned integer selector. -/
def selectedBankRead (p : Seed) (n : ℕ) (y : GeneratedField) : ℝ :=
  let a := code (openingCodeIndex p.ρ (openingDriver y) (openingForce y))
  fixedBankRead p (target a) (radius a) (anchor a) n y

/-- A countable family of measurable real readings can be evaluated at a
measurably selected index. -/
theorem measurable_countable_read {A : Type} [MeasurableSpace A]
    (i : A → ℕ) (hi : Measurable i) (B : ℕ → A → ℝ) (hB : ∀ n, Measurable (B n)) :
    Measurable fun a => B (i a) a := by
  have hm : Measurable fun y : ℕ × A => B y.1 y.2 :=
    measurable_from_prod_countable_right (f := fun y => B y.1 y.2) hB
  exact hm.comp (hi.prodMk measurable_id)

theorem measurable_selectedBankRead (p : Seed) (n : ℕ) : Measurable (selectedBankRead p n) := by
  let i := fun y : GeneratedField => openingCodeIndex p.ρ (openingDriver y) (openingForce y)
  let B := fun j : ℕ => fixedBankRead p (target (code j)) (radius (code j)) (anchor (code j)) n
  have hi : Measurable i :=
    (measurable_openingCodeIndex p.ρ).comp (measurable_openingDriver.prodMk measurable_openingForce)
  have hm (j : ℕ) : Measurable (B j) :=
    measurable_fixedBankRead p _ _ _ (opening_parameters _).1 (opening_parameters _).2.1 n
  change Measurable (fun y => B (i y) y)
  exact measurable_countable_read i hi B hm

/-- Existing real alignment fixes the limit of the actually selected bank sequence. -/
theorem selectedBankRead_limit_of_aligned {p : Seed} (hp : p.good) (y : GeneratedField) (j : ℤ)
    (hj : (y.1.1.addIndex j).aligned p y.2) :
    Tendsto (fun n => selectedBankRead p n y) atTop (𝓝 ((j : ℝ)*p.r)) := by
  let a := code (openingCodeIndex p.ρ (openingDriver y) (openingForce y))
  let o := fixedOpening p (target a) (radius a) (anchor a) y
  have hw : (CircleWord.reciprocal (openingDriver y) (openingForce y) p.ρ).legal :=
    legal_lifted_of_generated y.1.2 hp.2 0
  obtain ⟨hv,hu,hI⟩ := openingCodeIndex_spec hw
  have ho : o.a = y.1.1.lifted p.ρ 0 := rfl
  have hf := (N24_5Ray.atTip_of_generated y.1.2 0).1
  have hlim := N29_1.bankLimit_of_aligned_index hf ho hv hu hj
  have hheight := heights_at_unforced (show o.unforced from hu) p.q
  change o.interval = _ at hI
  rw [hI] at hlim
  have h := hlim.sub_const (if o.x < 0 then -lam p.q else lam p.q)
  rw [hheight,add_sub_cancel_left] at h
  exact h

/-- The aligned integer is a Borel function of the generated base ray and actual
field, read using the limit of a word-independent choice of bank tests. -/
theorem exists_measurable_alignedIndex_on_generated {p : Seed} (hp : p.good) :
    ∃ J : {e : PlaneRay // e.generated} × PlaneField → ℤ, Measurable J ∧
      ∀ y j, (y.1.1.addIndex j).aligned p y.2 → J y = j := by
  let M := fun y : GeneratedField => limUnder atTop (fun n => selectedBankRead p n y)
  have hM : Measurable M :=
    (StronglyMeasurable.limUnder fun n => (measurable_selectedBankRead p n).stronglyMeasurable).measurable
  refine ⟨fun y => ⌊M y/p.r⌋, (hM.div_const _).floor, ?_⟩
  intro y j hj
  change ⌊limUnder atTop (fun n => selectedBankRead p n y)/p.r⌋ = j
  rw [(selectedBankRead_limit_of_aligned hp y j hj).limUnder_eq, mul_div_cancel_right₀ _
    (N21_2.seed_r_pos hp).ne',Int.floor_intCast]

end IGBlueprint.Lib.N29_2
