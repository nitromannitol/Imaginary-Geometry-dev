import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N29_1ExteriorScale
import IGBlueprint.Lib.N29_1PullScale
import IGBlueprint.Lib.N29_1DyadicTip

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The actual regular field in the reciprocal exterior at a capacity cut. -/
def cutExteriorField (p : Seed) (e : PlaneRay) (s : ℝ) (H : PlaneField) : Fld punctured :=
  pullAdd punctured (localCoord (e.inv s)) (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) H

/-- Choose the finite opening using the observable normalized circle word. -/
def cutOpeningCode (p : Seed) (e : PlaneRay) (s : ℝ) : OpeningCode := code (openingCodeIndex p.ρ (e.w s) (e.v s))

def cutOpening (p : Seed) (e : PlaneRay) (s : ℝ) : Opening :=
  let a := cutOpeningCode p e s
  PlaneTurn.before (e.w s) (e.v s) p.ρ (target a) (radius a) (anchor a)

/-- Real bank pairing for the finite opening chosen by two circle marks. -/
def capBankRead (p : Seed) (w v : ℝ) (K : Fld punctured) (n : ℕ) : ℝ :=
  let a := code (openingCodeIndex p.ρ w v)
  let o := PlaneTurn.before w v p.ρ (target a) (radius a) (anchor a)
  let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
  pullAdd (hCap (2*radius a)) o.f (o.correction p.q p.b) K φ -
    (if anchor a < 0 then -lam p.q else lam p.q)

def capBankMass (p : Seed) (w v : ℝ) (n : ℕ) : ℝ :=
  let a := code (openingCodeIndex p.ρ w v)
  mass (bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n)

/-- The bank calibration is in the original real exterior lift. The opening
geometry is chosen in the normalized word and its correction includes the
exact real turn removed when normalizing the current driver. -/
def cutBankRead (p : Seed) (e : PlaneRay) (s : ℝ) (H : PlaneField) (n : ℕ) : ℝ :=
  capBankRead p (e.w s) (e.v s) (cutExteriorField p e s H) n +
      (fracTurn (e.U s)-e.U s)*(p.r/fullTurn)*capBankMass p (e.w s) (e.v s) n

/-- A normalized time-zero cut is precisely the bank reading used by the
measurable integer selector. -/
theorem cutBankRead_zero {p : Seed} {e : PlaneRay} (he : e.generated) (hN : e.normalized)
    (H : PlaneField) (n : ℕ) : cutBankRead p e 0 H n = selectedBankRead p n (⟨e,he⟩,H) := by
  have hN' : fracTurn (e.U 0) = e.U 0 := hN.symm
  have hw : e.w 0 = -e.U 0 := by unfold PlaneRay.w; rw [hN']
  have hv : e.v 0 = -e.V 0 := by unfold PlaneRay.v PlaneRay.V; rw [hw]; ring
  unfold cutBankRead
  rw [hw,hv,hN',sub_self,zero_mul,zero_mul,add_zero]
  rfl

/-- The regular field in a shifted-capacity exterior is exactly the old chart
of the correspondingly dilated plane field, with its real log insertion. -/
theorem cutExteriorField_viewedAt {p : Seed} {e : PlaneRay} (he : e.generated) (s c : ℝ) (H : PlaneField) :
    cutExteriorField p (e.viewedAt c) s
      (pullAdd ⊤ (fun z : ℂ => (Real.exp c : ℂ)*z) (fun _ => -p.b*c) H) =
        cutExteriorField p e (s+c) H := by
  let f := localCoord (e.inv (s+c))
  let f' := localCoord ((e.viewedAt c).inv s)
  let g := fun z => -e.chartTerm p (s+c) (f z)
  let g' := fun z => -(e.viewedAt c).chartTerm p s (f' z)
  have hf := (N24_5Ray.atTip_of_generated he (s+c)).1
  have hF := N21_3.isConformalBijection_chart hf
  have hd : DifferentiableOn ℂ f (points punctured) := by rw [PlaneTurn.points_punctured]; exact hF.1
  have hi : InjOn f (points punctured) := by rw [PlaneTurn.points_punctured]; exact hF.2.injOn
  have hm : MapsTo f (points punctured) (e.exterior (s+c)) := by
    rw [PlaneTurn.points_punctured,← N21_3.exterior_eq hf]
    exact fun w hw => ⟨w,hw,rfl⟩
  have hg : ContinuousOn g (points punctured) := ((PlaneTurn.continuousOn_chartTerm hf p).comp hd.continuousOn hm).neg
  have ha : (Real.exp c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos c).ne'
  have hff : EqOn f' (fun z => (Real.exp c : ℂ)⁻¹*f z) (points punctured) := by
    intro w hw
    dsimp [f,f',localCoord]
    rw [N24_5Scale.inv_viewedAt c he,Function.comp_apply,N24_5Scale.value_dilation,
      ← Complex.ofReal_inv,Real.exp_neg]
  have hgg : EqOn g' (fun z => g z-(-p.b*c)) (points punctured) := by
    intro w hw
    rw [PlaneTurn.points_punctured] at hw
    dsimp [g,g',f,f']
    rw [chartTerm_viewedAt he p s c hw]
    ring
  exact pullAdd_scale_comp ha hd hi hff hg (-p.b*c) hgg H

end IGBlueprint.Lib.N29_1
