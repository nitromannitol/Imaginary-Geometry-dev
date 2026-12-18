import IGBlueprint.Lib.N29_1CutBank
import IGBlueprint.Lib.N29_2IndexExtension
import IGBlueprint.Lib.N29_1CanonicalBank
import IGBlueprint.Lib.N29_1CutBankCovariance

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The field and marks determine the centered finite bank reading measurably. -/
theorem measurable_capBankRead (p : Seed) (n : ℕ) :
    Measurable fun y : Fld punctured × (ℝ × ℝ) => capBankRead p y.2.1 y.2.2 y.1 n := by
  let A := Fld punctured × (ℝ × ℝ)
  let i := fun y : A => openingCodeIndex p.ρ y.2.1 y.2.2
  let B := fun j (y : A) =>
    let a := code j
    let o := PlaneTurn.before y.2.1 y.2.2 p.ρ (target a) (radius a) (anchor a)
    let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
    pullAdd (hCap (2*radius a)) o.f (o.correction p.q p.b) y.1 φ-(if anchor a < 0 then -lam p.q else lam p.q)
  have hi : Measurable i := (measurable_openingCodeIndex p.ρ).comp measurable_snd
  have hB (j : ℕ) : Measurable (B j) :=
    ((LQGMetric.measurable_distOn_apply _).comp (measurable_inner_pullback_fixed p _ _ _
      (opening_parameters (code j)).1 (opening_parameters (code j)).2.1)).sub_const _
  exact measurable_countable_read i hi B hB

theorem measurable_capBankMass (p : Seed) (n : ℕ) :
    Measurable fun y : ℝ × ℝ => capBankMass p y.1 y.2 n :=
  (measurable_of_countable (fun j : ℕ => let a := code j;
    mass (bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n))).comp
      (measurable_openingCodeIndex p.ρ)

/-- The exact real normalized reading at the viewed origin, with its original
bank mass, is valid for every test index. -/
theorem cutBankRead_viewedAt_exact {p : Seed} {e : PlaneRay} (he : e.generated) (s : ℝ) (H : PlaneField) (n : ℕ) :
    let e' := e.viewedAt s
    let G := pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ)*z) (fun _ => -p.b*s) H
    cutBankRead p e s H n = selectedBankRead p n (⟨e',N24_5Scale.viewedAt_generated s he⟩,G)+
      (fracTurn (e.U s)-e.U s)*(p.r/fullTurn)*capBankMass p (e.w s) (e.v s) n := by
  intro e' G
  have he' := N24_5Scale.viewedAt_generated s he
  have hU : e'.U 0 = fracTurn (e.U s) := by simp [e',PlaneRay.viewedAt]
  have hN : e'.normalized := by
    unfold PlaneRay.normalized
    rw [hU]
    exact (N24_5Scale.fracTurn_congr (N24_5Scale.cis_fracTurn (e.U s))).symm
  have hw' : e'.w 0 = e.w s := by simpa only [zero_add] using N24_5Scale.w_viewedAt e s 0
  have hv' : e'.v 0 = e.v s := by
    unfold PlaneRay.v
    rw [hw']
    change e.w s-e.X (0+s) = e.w s-e.X s
    rw [zero_add]
  have hE : cutExteriorField p e' 0 G = cutExteriorField p e s H := by
    simpa only [zero_add] using cutExteriorField_viewedAt (p := p) he 0 s H
  rw [← cutBankRead_zero he' hN G n]
  unfold cutBankRead
  rw [hw',hv',hE,← hN,sub_self,zero_mul,zero_mul,add_zero]

/-- Composition and scalar correction preserve a measurable extension of a
reading on generated rays. -/
theorem measurable_corrected_read {A : Type} [MeasurableSpace A]
    (B : A → ℝ) (hB : Measurable B) (G : A → A) (hG : Measurable G)
    (C : A → ℝ) (hC : Measurable C) :
    Measurable fun q => B (G q)+C q := (hB.comp hG).add hC

theorem cutBankRead_extension_eq (p : Seed) (s : ℝ) (n : ℕ)
    (B : PlaneRay × PlaneField → ℝ)
    (hB : ∀ e (he : e.generated) H, B (e,H) = selectedBankRead p n (⟨e,he⟩,H))
    (e : PlaneRay) (he : e.generated) (H : PlaneField) :
    B (e.viewedAt s,pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ)*z) (fun _ => -p.b*s) H)+
      (fracTurn (e.U s)-e.U s)*(p.r/fullTurn)*capBankMass p (e.w s) (e.v s) n =
      cutBankRead p e s H n := by
  let e' := e.viewedAt s
  let G := pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ)*z) (fun _ => -p.b*s) H
  let D := (fracTurn (e.U s)-e.U s)*(p.r/fullTurn)*capBankMass p (e.w s) (e.v s) n
  have h := congrArg (fun r : ℝ => r+D) (hB e' (N24_5Scale.viewedAt_generated s he) G)
  exact h.trans (cutBankRead_viewedAt_exact (p := p) he s H n).symm

theorem measurable_viewed_field (p : Seed) (s : ℝ) :
    Measurable (fun q : PlaneRay × PlaneField =>
      (q.1.viewedAt s,pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ)*z) (fun _ => -p.b*s) q.2)) := by
  have h₁ : Measurable (fun q : PlaneRay × PlaneField => q.1.viewedAt s) :=
    (N24_5.measurable_viewedAt s).comp measurable_fst
  have h₂ : Measurable (fun H : PlaneField => pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ)*z) (fun _ => -p.b*s) H) :=
    N24_5.measurable_pullAdd_scale (Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne') (-p.b*s)
  exact h₁.prodMk (h₂.comp measurable_snd)

/-- A measurable bank mass read from the folded driver and force gap gives
a measurable real turn correction. -/
theorem measurable_turn_mass (C : ℝ × ℝ → ℝ) (hC : Measurable C) (r : ℝ) :
    Measurable (fun q : ℝ × ℝ =>
      (fracTurn q.1-q.1)*r*C (-fracTurn q.1,-fracTurn q.1-q.2)) := by
  let f := fun q : ℝ × ℝ => fracTurn q.1
  let u := fun q : ℝ × ℝ => (-(f q),-(f q)-q.2)
  let v := fun q : ℝ × ℝ => (f q-q.1)*r
  have hf : Measurable f :=
    (Complex.measurable_arg.comp N21_2.continuous_cis.measurable).comp measurable_fst
  have hu : Measurable u := hf.neg.prodMk (hf.neg.sub measurable_snd)
  have hv : Measurable v := (hf.sub measurable_fst).mul_const r
  exact hv.mul (hC.comp hu)

theorem measurable_cut_correction (p : Seed) (s : ℝ) (n : ℕ) :
    Measurable (fun q : PlaneRay × PlaneField =>
      (fracTurn (q.1.U s)-q.1.U s)*(p.r/fullTurn)*capBankMass p (q.1.w s) (q.1.v s) n) := by
  let C := fun q : ℝ × ℝ => capBankMass p q.1 q.2 n
  have hC : Measurable C := measurable_capBankMass p n
  let D := fun q : ℝ × ℝ => (fracTurn q.1-q.1)*(p.r/fullTurn)*C (-fracTurn q.1,-fracTurn q.1-q.2)
  have hD : Measurable D := measurable_turn_mass C hC (p.r/fullTurn)
  let Q := fun q : PlaneRay × PlaneField => (q.1.U s,q.1.X s)
  have hQ : Measurable Q :=
    ((N24_5.measurable_rayU s).prodMk (N24_5.measurable_rayX s)).comp measurable_fst
  change Measurable (D ∘ Q)
  exact hD.comp hQ

set_option maxHeartbeats 200000 in
/-- Extend each cut reading to a Borel observation of the ambient ray-field
product. The extension uses the known normalized time-zero reader and the
exact capacity-dilation formula. -/
theorem exists_measurable_cutBankRead (p : Seed) (s : ℝ) (n : ℕ) :
    ∃ B : PlaneRay × PlaneField → ℝ, Measurable B ∧
      ∀ e (he : e.generated) H, B (e,H) = cutBankRead p e s H n := by
  obtain ⟨B,hB,hBe⟩ := exists_measurable_bankRead p
  let A := PlaneRay × PlaneField
  let G := fun q : A => (q.1.viewedAt s,pullAdd ⊤ (fun z : ℂ => (Real.exp s : ℂ)*z) (fun _ => -p.b*s) q.2)
  let C := fun q : A => (fracTurn (q.1.U s)-q.1.U s)*(p.r/fullTurn)*capBankMass p (q.1.w s) (q.1.v s) n
  have hG : Measurable G := measurable_viewed_field p s
  have hC : Measurable C := measurable_cut_correction p s n
  exact ⟨fun q => B n (G q)+C q,measurable_corrected_read (B n) (hB n) G hG C hC,
    cutBankRead_extension_eq p s n (B n) (hBe n)⟩

end IGBlueprint.Lib.N29_1
