import IGBlueprint.Lib.N29_1CutBank
import IGBlueprint.Lib.N29_1CanonicalBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- On generated rays the selected bank test has unit mass eventually, and
its pairing therefore transports a constant shift exactly. -/
theorem selectedBankRead_shift {p : Seed} (hp : p.good) (e : PlaneRay) (he : e.generated)
    (H : PlaneField) (d : ℝ) :
    ∀ᶠ n in atTop, selectedBankRead p n (⟨e,he⟩,shift H d) = selectedBankRead p n (⟨e,he⟩,H)+d := by
  let a := code (openingCodeIndex p.ρ (-e.U 0) (-e.V 0))
  let o := PlaneTurn.before (-e.U 0) (-e.V 0) p.ρ (target a) (radius a) (anchor a)
  have hw : (CircleWord.reciprocal (-e.U 0) (-e.V 0) p.ρ).legal := legal_lifted_of_generated he hp.2 0
  obtain ⟨hv,hu,hI⟩ := openingCodeIndex_spec hw
  have ho : o.a = e.lifted p.ρ 0 := rfl
  have hf := (N24_5Ray.atTip_of_generated he 0).1
  have hm := BankTest.eventually_mass_bankTest (show o.valid from hv)
  change o.interval = unmarkedAnchorInterval (radius a) (anchor a) at hI
  rw [hI] at hm
  filter_upwards [hm] with n hn
  let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
  have hmass : mass φ = 1 := hn
  let b := if anchor a < 0 then -lam p.q else lam p.q
  change openingPullback e p o (shift H d) φ-b = openingPullback e p o H φ-b+d
  rw [openingPullback_shift H d hf ho hv,N25_2Pin.shift_apply,hmass,mul_one]
  ring

/-- The selected code and normalized opening at a cut are exactly those of
the corresponding viewed-at-zero geometry. -/
theorem cutOpening_viewedAt (p : Seed) (e : PlaneRay) (c : ℝ) :
    cutOpeningCode p (e.viewedAt c) 0 = cutOpeningCode p e c ∧
      cutOpening p (e.viewedAt c) 0 = cutOpening p e c := by
  have hw : (e.viewedAt c).w 0 = e.w c := by simpa only [zero_add] using N24_5Scale.w_viewedAt e c 0
  have hv : (e.viewedAt c).v 0 = e.v c := by
    unfold PlaneRay.v
    rw [hw]
    change e.w c-e.X (0+c) = e.w c-e.X c
    rw [zero_add]
  have ha : cutOpeningCode p (e.viewedAt c) 0 = cutOpeningCode p e c := by
    unfold cutOpeningCode
    rw [hw,hv]
  exact ⟨ha,by simp only [cutOpening,ha,hw,hv]⟩

/-- At a later cut the actual bank sequence equals the normalized scaled
sequence plus the precise deck correction, on the eventual unit-mass tests. -/
theorem cutBankRead_viewedAt {p : Seed} (hp : p.good) {e : PlaneRay} (he : e.generated)
    (c : ℝ) (H : PlaneField) :
    let e' := e.viewedAt c
    let he' := N24_5Scale.viewedAt_generated c he
    let G := pullAdd ⊤ (fun z : ℂ => (Real.exp c : ℂ)*z) (fun _ => -p.b*c) H
    ∀ᶠ n in atTop, cutBankRead p e c H n = selectedBankRead p n (⟨e',he'⟩,G)+
      (fracTurn (e.U c)-e.U c)*(p.r/fullTurn) := by
  intro e' he' G
  have hU' : e'.U 0 = fracTurn (e.U c) := by simp [e',PlaneRay.viewedAt]
  have hN' : e'.normalized := by
    unfold PlaneRay.normalized
    rw [hU']
    exact (N24_5Scale.fracTurn_congr (N24_5Scale.cis_fracTurn (e.U c))).symm
  obtain ⟨ha,ho⟩ := cutOpening_viewedAt p e c
  have hE : cutExteriorField p e' 0 G = cutExteriorField p e c H := by
    simpa only [zero_add] using cutExteriorField_viewedAt (p := p) he 0 c H
  let a := cutOpeningCode p e' 0
  let o := cutOpening p e' 0
  have hw : (CircleWord.reciprocal (e'.w 0) (e'.v 0) p.ρ).legal := by
    change (CircleWord.reciprocal (-fracTurn (e'.U 0)) (-fracTurn (e'.U 0)-e'.X 0) p.ρ).legal
    rw [← hN']
    simpa only [PlaneRay.lifted,PlaneRay.V,neg_add,sub_eq_add_neg] using legal_lifted_of_generated he' hp.2 0
  obtain ⟨hv,hu,hI⟩ := openingCodeIndex_spec hw
  have hmass := BankTest.eventually_mass_bankTest (show o.valid from hv)
  change o.interval = unmarkedAnchorInterval (radius a) (anchor a) at hI
  rw [hI] at hmass
  filter_upwards [hmass] with n hn
  rw [← cutBankRead_zero he' hN' G n]
  have hw' : e'.w 0 = e.w c := by simpa only [zero_add] using N24_5Scale.w_viewedAt e c 0
  have hv' : e'.v 0 = e.v c := by
    unfold PlaneRay.v
    rw [hw']
    change e.w c-e.X (0+c) = e.w c-e.X c
    rw [zero_add]
  have hm : capBankMass p (e'.w 0) (e'.v 0) n = 1 := hn
  unfold cutBankRead
  rw [← hw',← hv',← hE,← hN',sub_self,zero_mul,zero_mul,add_zero,hm,mul_one]

end IGBlueprint.Lib.N29_1
