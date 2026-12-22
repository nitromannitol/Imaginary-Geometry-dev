import IGBlueprint.Lib.N10_9FinRay
import IGBlueprint.Lib.N10_9TsFinA

/-!
# Node 10.9: the shields of a strip chain

`side_row`: from the runs to the chain. `ty_clear`, `ty_ret`, `ty_bad`, `ty_flat`: the rare patterns of the shields.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The shield on the side `s` of the row `j`. -/
def sv (p : Profile) (k : ℝ) (s : Side) (j : ℤ) (X : Chain) : Curve :=
  s.select (X.visible p k j).2.1.1 (X.visible p k j).2.1.2

/-- The level of a site. -/
def hl (e : End) (L D : ℝ) (i : ℕ) : ℝ := e.sign * (D + i * L)

theorem hl_sign (e : End) (L D : ℝ) (i : ℕ) : e.sign * hl e L D i = D + i * L := sign_sq e _

variable {p : Profile} {k : ℝ} {e : End} {s : Side}

/-- **From one run to the rows of the chain.** -/
theorem side_row (hp : p.valid) (hw : p.one = none) (hk : ordinary k) {P : Measure Chain} (hP : StripChain p k P)
    (s : Side) {θ : ℝ} (hθ : 0 ≤ θ) {E : ℕ → Set (Curve × Curve)} (hE : ∀ i, MeasurableSet (E i))
    (h : ∀ M, Middle M → Sp (p.run k s M).law θ (fun i f => (M, shield ((p.run k s M).all f)) ∈ E i)) :
    Sp P θ (fun (u : Site) (X : Chain) => (X.old u.1, sv p k s u.1 X) ∈ E u.2) := by
  have hsel : Measurable fun x : Curve × Shields => (x.1, s.select x.2.1 x.2.2) := by
    cases s
    · exact measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    · exact measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine rows_shields p k hp hw hk hP hθ (E := fun i => {x | (x.1, s.select x.2.1 x.2.2) ∈ E i})
    (fun i => hsel (hE i)) fun M hM S => ?_
  have i1 : ∀ s, IsProbabilityMeasure (p.run k s M).law := fun s => N7_1F.isProb_word k _
  have h1 := h M hM S
  set A : Set HField := {f | ∀ i ∈ S, (M, shield ((p.run k s M).all f)) ∈ E i} with hA
  refine le_trans (le_of_eq ?_) h1
  cases s
  · show ((p.run k .left M).law.prod (p.run k .right M).law) _ = _
    have e1 : {f : HField × HField | ∀ i ∈ S, (M, shields (StripRow.walks (M, f) p k)) ∈
        {x : Curve × Shields | (x.1, Side.left.select x.2.1 x.2.2) ∈ E i}} = A ×ˢ univ := by
      ext f; exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
    rw [e1, Measure.prod_prod, measure_univ, mul_one]
  · show ((p.run k .left M).law.prod (p.run k .right M).law) _ = _
    have e1 : {f : HField × HField | ∀ i ∈ S, (M, shields (StripRow.walks (M, f) p k)) ∈
        {x : Curve × Shields | (x.1, Side.right.select x.2.1 x.2.2) ∈ E i}} = univ ×ˢ A := by
      ext f; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
    rw [e1, Measure.prod_prod, measure_univ, one_mul]

theorem occ_onP {f : I → Sph} {K : Set Sph} : Occ f (OnP K) ↔ ∃ t, f t ∈ K :=
  ⟨fun ⟨s, _, _, _, _, h⟩ => ⟨s, h.1⟩, fun ⟨t, h⟩ => ⟨t, t, t, le_rfl, le_rfl, h, h, h⟩⟩

theorem pc_mt {A d δ h : ℝ} {s : Side} {M S : Curve} : Occ S.rep (PC A d δ h s M) ↔
    Mt S.rep M.rep {x | dl h x.1 ∈ Wd A ∧ dist (dl h x.1) (dl h x.2) < δ ∧ d < infDist (dl h x.1) (closure s.physicalRay)} := by
  rw [show Occ S.rep (PC A d δ h s M) ↔ _ from occ_onP (f := fun t => dl h (S.rep t))]
  constructor
  · rintro ⟨t, h1, ⟨_, ⟨q, hq, rfl⟩, h2⟩, h3⟩
    obtain ⟨x, hx, rfl⟩ := hq
    exact ⟨t, ⟨x, hx⟩, h1, by rwa [N17_2Chart.run_coe M ⟨x, hx⟩] at h2, h3⟩
  · rintro ⟨t, x, h1, h2, h3⟩
    exact ⟨t, h1, ⟨_, ⟨M.rep x, ⟨x, x.2, N17_2Chart.run_coe M x⟩, rfl⟩, h2⟩, h3⟩

theorem meas_pc (A d δ h : ℝ) (s : Side) : MeasurableSet {x : Curve × Curve | Occ x.2.rep (PC A d δ h s x.1)} := by
  have hc : Continuous (dl h) := dil_cont h
  simp only [pc_mt]
  refine (Ts.isOpen_mt (O := {x | dl h x.1 ∈ Wd A ∧ dist (dl h x.1) (dl h x.2) < δ ∧
    d < infDist (dl h x.1) (closure s.physicalRay)}) ?_).measurableSet.preimage measurable_swap
  exact ((isOpen_Wd A).preimage (hc.comp continuous_fst)).inter ((isOpen_lt ((hc.comp continuous_fst).dist
    (hc.comp continuous_snd)) continuous_const).inter (isOpen_lt continuous_const
      ((continuous_infDist_pt _).comp (hc.comp continuous_fst))))

theorem isOpen_PC (A d δ h : ℝ) (s : Side) (M : Curve) : IsOpen (PC A d δ h s M) :=
  isOpen_sh _ (isOpen_OnP (isOpen_ClP _ _ _ _ _))

/-- **The shield is near the middle path only near its wall.** -/
theorem ty_clear (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) (s : Side) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {Mc : ℕ} (hMc : 0 < Mc) : ∃ G L₁ : ℝ, 0 < G ∧ 0 < L₁ ∧ ∀ L : ℝ, L₁ ≤ L → ∀ {A d : ℝ}, 0 < A → 0 < d →
    2 * A + 5 * G + 7 < Mc * L → ∃ δ D₀ : ℝ, 0 < δ ∧ 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ P, StripChain p k P →
      Sp P θ (fun (u : Site) X => Occ (sv p k s u.1 X).rep (PC A d δ (hl e L D u.2) s (X.old u.1))) := by
  obtain ⟨ε, hε, H⟩ := shield_row hk (hp.1 s) s e
  obtain ⟨θ₁, h1, h2, L₁, hL₁, H⟩ := H hθ hθ1 hMc
  obtain ⟨G, hG, HC⟩ := clear_refl hk s (p.wall s) e ε h1
  refine ⟨G, L₁, hG, hL₁, fun L hL {A d} hA hd hAL => ?_⟩
  obtain ⟨δ, hδ, HC⟩ := HC hA hd
  obtain ⟨D₀, hD₀, H⟩ := H L hL (W := A) (W' := A + 3 * G + 7) hA.le (by positivity)
  refine ⟨δ, D₀, hδ, hD₀, fun D hD P hP => ?_⟩
  refine side_row hp hw hk hP s hθ.le (E := fun i => {x | Occ x.2.rep (PC A d δ (hl e L D i) s x.1)})
    (fun i => meas_pc _ _ _ _ _) fun M hM => ?_
  have hn : ∀ j : ℕ, D + j * L - A + A ≤ e.sign * hl e L D j := fun j => by rw [hl_sign]; linarith
  refine H D hD M hM (O := fun i => PC A d δ (hl e L D i) s M) (fun i => isOpen_PC _ _ _ _ _ _)
    (fun j x hx => ⟨near_wd (hn j) hx.1.1, near_wd (hn j) hx.2.1.1, near_wd (hn j) hx.2.2.1⟩)
    (fun hz b Φ x y hxy d₀ hB T hT hTd => ?_) (fun hz j d₀ S' a1 a2 a3 a4 => ?_)
  · simp only [Op_clear]
    refine HC hz b hxy (cb_middle b hM) hB le_rfl T (h := fun i => lb b (hl e L D i)) (fun i hi => ?_) fun i hi j hj hij => ?_
    · have := hTd i hi
      rw [show (eB b e).sign * lb b (hl e L D i) = e.sign * hl e L D i from eB_sign b e _, hl_sign]
      linarith
    · have := hT i hi j hj hij
      rw [hl, hl, abs_lb, add_sub_add_left_eq_sub]
      linarith
  · refine flat_wall (A := A) a3 (by rw [hl_sign]; linarith) fun q hq => ⟨hq.1, fun h => ?_⟩
    have := hq.2.2
    rw [infDist_zero_of_mem h] at this
    linarith

end IGBlueprint.Lib.N10_9Fin
