import IGBlueprint.Lib.N11_4RchWal
import IGBlueprint.Lib.N11_4RchKey

/-!
# Node 11.4, `RedrawDesign`, part R3: the chart of the domain of a key

`ChartStepR'` is `ChartStepR` with the two facts on the closed set `P` which holds the flanks: it is off the box, and it meets `K₁` only
outside the window. Without the second a flank could touch `K₁` in the window and come back out of it, and `rest` could fail.
`chartStepR : ChartStepR'`. The marks `b` are read off the arc over the wall `re = r₀`; `ℓ` is the first point which goes to `K₁`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Rch

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4FrC (wl on_line line_off line_cl pole_off turn_ne exch_real line_cases beyond_iff wd wd_ready mem_ray_right
  mem_ray_left)

/-- R3, the corrected text: `ChartStepR` with the two hypotheses on `P`. -/
def ChartStepR' : Prop := ∀ J : Junction, J.OK → ∀ (P : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph),
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(5 * J.L)) →
  Disjoint P (J.box .free).F.box.area → P ∩ K₁ ⊆ (Win J)ᶜ → ∀ r : Side → ℝ, (∀ s, -2 < r s) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), x.OK J .redraw r N₀ B₀ → FlankFacts J P x → KeyFits J K₁ x →
        ∀ U, RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
          ∃ (a : ChordData) (b ℓ : Side → ℝ), RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ

variable {J : Junction} {r₀ : ℝ} {K₁ U₀ S : Set Sph} {k : Key} {U : Set Sph} {f : SphereMap}

/-- A chart from the end to `F (r₀, 0)` may be scaled. -/
theorem Ctx.scale (X : Ctx J r₀ K₁ U₀ S k U f) {c : ℝ} (hc : 0 < c) : Ctx J r₀ K₁ U₀ S k U (f ∘ dilation c) :=
  ⟨X.ok, X.dom, X.red, X.bars, (N16_1Fin.mob_dilation hc).pre X.chart.1, by
    show f (dilation c (pt 0)) = _
    rw [show dilation c (pt 0) = pt 0 from dilationHomeo_zero hc.ne', X.chart.2.1], X.chart.2.2⟩

/-- **The chart with its marks and ends**, from the shores next to the end and the orientation at the wall. -/
theorem Ctx.redrawChart (X : Ctx J r₀ K₁ U₀ S k U f)
    (hor : ∀ s : Side, ∀ δ > 0, ∃ η, 0 < η ∧ η < δ ∧ f (realPt (s.sign * η)) ∈ shoreOf J k (departSide J.e s))
    {κ : ℝ → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k0 : κ 0 = 0) (km : StrictMonoOn κ (Ioo (-(8 / 5)) (8 / 5)))
    (kc : ContinuousOn κ (Ioo (-(8 / 5)) (8 / 5)))
    (ke : ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), f (exchange (realPt (κ y))) = wl J r₀ (ε * y))
    (h1 : κ (-(5 / 4)) = -1) {r : Side → ℝ} (hr : ∀ s, -2 < r s) :
    ∃ (a : ChordData) (b ℓ : Side → ℝ), RedrawChart J r r₀ K₁ (-ε) k U a b ℓ := by
  have m0 : (0 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have mp : (5 / 4 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have mn : (-(5 / 4) : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have hq : 0 < κ (5 / 4) := by have := km m0 mp (by norm_num); rwa [k0] at this
  have hp : κ (-(5 / 4)) < 0 := by rw [h1]; norm_num
  have hεa : ∀ y : ℝ, |ε * y| = |y| := fun y => by rcases hε with rfl | rfl <;> simp
  have hεε : ∀ y : ℝ, ε * (ε * y) = y := fun y => by rcases hε with rfl | rfl <;> simp
  have hab : ∀ {y : ℝ}, y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) ↔ |y| < 8 / 5 := abs_lt.symm
  set b : Side → ℝ := fun s => s.select (κ (5 / 4))⁻¹ (-κ (-(5 / 4)))⁻¹ with hbd
  have hb : ∀ s, 0 < b s := fun s => by
    cases s
    · exact inv_pos.2 hq
    · exact inv_pos.2 (by linarith)
  -- the marks
  have hbm : ∀ s : Side, f (realPt (s.sign * b s)) = wl J r₀ (-ε * (s.sign * (5 / 4))) := by
    intro s
    cases s
    · rw [show -ε * (Side.left.sign * (5 / 4)) = ε * (5 / 4) by simp [Side.sign], ← ke _ mp, exch_real hq.ne']
      simp [hbd, Side.select, Side.sign]
    · rw [show -ε * (Side.right.sign * (5 / 4)) = ε * (-(5 / 4)) by simp [Side.sign], ← ke _ mn, exch_real hp.ne]
      simp [hbd, Side.select, Side.sign, inv_neg]
  have ha : ∀ s : Side, |(-ε * (s.sign * (5 / 4)) : ℝ)| = 5 / 4 := fun s => by
    rcases hε with rfl | rfl <;> cases s <;> norm_num [Side.sign]
  -- a point of `K₁` just before each mark
  have hbK : ∀ s : Side, ∃ b', 0 < b' ∧ b' < b s ∧ f (realPt (s.sign * b')) ∈ K₁ := by
    have m2 : (3 / 2 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
    have m2' : (-(3 / 2) : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
    intro s
    cases s
    · have h2 : κ (5 / 4) < κ (3 / 2) := km mp m2 (by norm_num)
      refine ⟨(κ (3 / 2))⁻¹, inv_pos.2 (hq.trans h2), (inv_lt_inv₀ (hq.trans h2) hq).2 h2, ?_⟩
      have h3 := ke _ m2
      rw [exch_real (hq.trans h2).ne'] at h3
      rw [show Side.left.sign * (κ (3 / 2))⁻¹ = -(κ (3 / 2))⁻¹ from neg_one_mul _, h3]
      exact wall_K X.dom (by rw [hεa]; norm_num)
    · have h2 : κ (-(3 / 2)) < κ (-(5 / 4)) := km m2' mn (by norm_num)
      have h2' : 0 < -κ (-(3 / 2)) := by linarith
      refine ⟨(-κ (-(3 / 2)))⁻¹, inv_pos.2 h2', (inv_lt_inv₀ h2' (by linarith)).2 (by linarith), ?_⟩
      have h3 := ke _ m2'
      rw [exch_real (h2.trans hp).ne] at h3
      rw [show Side.right.sign * (-κ (-(3 / 2)))⁻¹ = -(κ (-(3 / 2)))⁻¹ by simp [Side.sign, inv_neg], h3]
      exact wall_K X.dom (by rw [hεa]; norm_num)
  -- the ends
  have hℓ : ∀ s : Side, ∃ ℓ, (0 < ℓ ∧ ℓ < b s) ∧ f (realPt (s.sign * ℓ)) ∈ K₁ ∧
      ∀ η, 0 ≤ η → η < ℓ → f (realPt (s.sign * η)) ∉ K₁ := fun s => by
    obtain ⟨b', h2, h3, h4⟩ := hbK s
    obtain ⟨ℓ, h5, h6, h7, h8⟩ := X.exists_end s h2 h4
    exact ⟨ℓ, ⟨h5, h6.trans_lt h3⟩, h7, h8⟩
  choose ℓ hℓ1 hℓ2 hℓ3 using hℓ
  have hsegK : ∀ u ∈ seg ℓ, f u ∉ K₁ := by
    rintro _ ⟨y, hy, rfl⟩
    rcases le_total 0 y with h | h
    · have := hℓ3 .right y h hy.2
      rwa [show Side.right.sign * y = y from one_mul _] at this
    · have := hℓ3 .left (-y) (by linarith) (by linarith [hy.1])
      rwa [show Side.left.sign * -y = y by simp [Side.sign]] at this
  have hreg : f '' half = U := X.chart.1.1.2.2.1.image_eq
  refine ⟨⟨wd r b, f⟩, b, ℓ, ?_⟩
  refine
    { good := ⟨wd_ready hr hb, by show Extended f half (f '' half); rw [hreg]; exact X.chart.1, by
        show f '' half ⊆ half
        rw [hreg]; exact R_half X.dom X.red⟩
      region := hreg
      launch := by
        show f (pt 0) = (J.box .free).F.endAt.turn (pt 0)
        rw [X.chart.2.1]
        exact congrArg (fun e => End.turn e (pt 0)) (X.ok.models.midBox J.i).side.symm
      goal := X.chart.2.2.trans X.dom.launch.symm
      word := fun s => by cases s <;> rfl
      pos := hb
      mark := fun s => ?_
      wall := fun u hu hn => ?_
      wall_inj := fun u hu v hv h e => ?_
      unit := by show (-κ (-(5 / 4)))⁻¹ = 1; rw [h1]; norm_num
      side_mark := hbm
      short := hℓ1
      shore := fun s y hy hyl => ?_
      rest := fun u hu hn hs => ?_
      inj := fun u hu v hv e => ?_ }
  · show f (realPt (s.sign * b s)) ∈ _
    rw [hbm]
    rcases (abs_eq (by norm_num)).1 (ha s) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have hu0 : f u ∈ half → u ≠ pt 0 := fun h h' => turn_ne J.e (by rw [← X.chart.2.1, ← h']; exact h)
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, e⟩
      have e' : f u = wl J r₀ z.im := by
        refine e.symm.trans ?_
        exact congrArg _ (Complex.ext hz1 rfl)
      have hz3 : |ε * z.im| < 8 / 5 := by rw [hεa]; linarith
      have h1 : u = exchange (realPt (κ (ε * z.im))) :=
        X.uniq_wall (by linarith : |z.im| < 8 / 5) (N3_2.mapsTo_exchange (line_cl _)) hu
          (by rw [ke _ (hab.2 hz3), hεε]) e'
      rw [h1]
      have h2 := abs_lt.1 (by rwa [hεa] : |ε * z.im| < 5 / 4)
      exact (beyond_iff hp hq).2 ⟨km mn (hab.2 hz3) h2.1, km (hab.2 hz3) mp h2.2⟩
    · intro h
      have h0 : u ≠ pt 0 := by
        rintro rfl
        rcases h with h | ⟨s, x, hx, h, -⟩
        · exact OnePoint.coe_ne_infty _ h
        · have h1 : (0 : ℝ) = x := by
            have : (0 : ℂ) = (x : ℂ) := OnePoint.coe_injective h
            exact_mod_cast this
          have h2 : 0 < s.sign * x := hx
          rw [← h1, mul_zero] at h2
          exact lt_irrefl _ h2
      obtain ⟨t, rfl⟩ := line_cases hu hn h0
      have h1 := (beyond_iff hp hq).1 h
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo (by norm_num : (-(5 / 4) : ℝ) ≤ 5 / 4)
        (kc.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) h1
      have hy' : y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ⟨⟨r₀, ε * y⟩, ⟨rfl, by show |ε * y| < 5 / 4; rw [hεa]; exact abs_lt.2 hy⟩, (ke y hy').symm⟩
  · obtain ⟨z, ⟨hz1, hz2⟩, e'⟩ := h
    have e1 : f u = wl J r₀ z.im := by
      refine e'.symm.trans ?_
      exact congrArg _ (Complex.ext hz1 rfl)
    exact X.uniq_wall hz2 hu hv e1 (e.trans e1)
  · obtain ⟨η, hη, rfl⟩ := (ray_mem s).1 hy
    rw [abs_sign s hη.le] at hyl
    have h2 := hℓ3 s η hη.le hyl
    have h3 : s.sign * η ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hη.ne'
    exact ⟨X.shore s _ (hor s) (hℓ3 s) hη hyl, off_cut_win X.dom h2, h2, X.ne_end h3⟩
  · rcases on_line hu hn with rfl | ⟨y, rfl⟩
    · exact Or.inl X.pole_K
    · by_cases h2 : ℓ .right ≤ y
      · have := X.rest .right (hℓ1 _).1 (hℓ2 _) h2
        rwa [show Side.right.sign * y = y from one_mul _] at this
      · by_cases h3 : y ≤ -ℓ .left
        · have := X.rest .left (hℓ1 _).1 (hℓ2 _) (show ℓ .left ≤ -y by linarith)
          rwa [show Side.left.sign * -y = y by simp [Side.sign]] at this
        · exact absurd ⟨y, ⟨not_le.1 h3, not_le.1 h2⟩, rfl⟩ hs
  · rcases hu with hu | hu
    · exact X.uniq_off (subset_closure hu) hv (fun h => R_sub X.red (X.im_in hu) (mem_rcut.2 (Or.inl (Or.inr h)))) e
    · obtain ⟨y, -, rfl⟩ := id hu
      exact X.uniq_off (line_cl y) hv (hsegK _ hu) e

/-- **R3: the chart of the domain of a key, with one orientation for all keys.** -/
theorem chartStepR : ChartStepR' := by
  intro J hJ P r₀ K₁ U₀ S D hS hP hPK r hr
  obtain ⟨f₀, hf₀⟩ := N11_4FrC.exists_chart hJ D
  obtain ⟨κ₀, ε₀, hε₀, k0₀, km₀, -, ke₀⟩ := N11_4FrC.wall_up hJ D hf₀
  refine ⟨-ε₀, by rcases hε₀ with rfl | rfl <;> simp, fun N₀ B₀ x ok hf hk U R => ?_⟩
  obtain ⟨g, hg⟩ := exists_chart hJ D R
  have Y : Ctx J r₀ K₁ U₀ S (x.key J) U g := ⟨hJ, D, R, bars_of hJ D hP hPK hf hk, hg⟩
  obtain ⟨κ, ε, hε, k0, km, kc, ke⟩ := Y.wall_up
  have m0 : (0 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have mn : (-(5 / 4) : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have hp : κ (-(5 / 4)) < 0 := by have := km mn m0 (by norm_num); rwa [k0] at this
  -- scale the right mark to `1`
  set c : ℝ := (-κ (-(5 / 4)))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (by linarith)
  have hcκ : c * κ (-(5 / 4)) = -1 := by rw [hc, inv_neg, neg_mul, inv_mul_cancel₀ hp.ne]
  have X := Y.scale hc0
  have ke' : ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), (g ∘ dilation c) (exchange (realPt (c * κ y))) = wl J r₀ (ε * y) := by
    intro y hy
    rw [← ke y hy]
    show g (dilation c (exchange (realPt (c * κ y)))) = _
    congr 1
    rcases eq_or_ne (κ y) 0 with h | h
    · rw [h, mul_zero, show realPt 0 = pt 0 by simp [realPt], N33_1Fin.exchange_zero]; rfl
    · rw [exch_real h, exch_real (mul_ne_zero hc0.ne' h)]
      show pt ((c : ℂ) * ((-(c * κ y)⁻¹ : ℝ) : ℂ)) = pt ((-(κ y)⁻¹ : ℝ) : ℂ)
      rw [← ofReal_mul]
      congr 2
      field_simp
  have k0' : c * κ 0 = 0 := by rw [k0, mul_zero]
  have km' : StrictMonoOn (fun y => c * κ y) (Ioo (-(8 / 5)) (8 / 5)) := fun a ha b hb h => mul_lt_mul_of_pos_left (km ha hb h) hc0
  have kc' : ContinuousOn (fun y => c * κ y) (Ioo (-(8 / 5)) (8 / 5)) := continuousOn_const.mul kc
  have he := X.eps hf₀ hε₀ hε k0₀ km₀ ke₀ k0' km' kc' ke'
  rw [← he]
  exact X.redrawChart (orient X hS hP hf hk ok) hε k0' km' kc' ke' hcκ hr

end Lib.N11_4Rch
end IGBlueprint
