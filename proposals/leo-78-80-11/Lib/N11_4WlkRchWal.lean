import IGBlueprint.Lib.N11_4WlkRchBas
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, `ChartStepR`: the wall `re = r₀` on the line, and one orientation for all keys

`Ctx.wall_up`: the arc over the wall in the coordinate `-1/x`. `Ctx.eps`: its orientation is that of the chart of the free domain, since both
domains contain the inner box.

Copy of `N11_4RchWal` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rch

open IGBlueprint.Lib.N11_4Rch

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4FrC (wl on_line line_off line_cl pole_off U_half turn_ne turn_cl line_turn turn_win box_valid wall_frame
  in_block box_sub_open pull exch_half)

variable {J : Junction} {r₀ : ℝ} {K₁ U₀ S : Set Sph} {k : Key} {U : Set Sph} {f f₀ : SphereMap}

theorem wall_cont (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) : ContinuousOn (wl J r₀) (Ioo (-(8 / 5)) (8 / 5)) := by
  refine (box_valid hJ).1.comp (f := fun y : ℝ => (⟨r₀, y⟩ : ℂ)) (Continuous.continuousOn ?_) fun y hy =>
    wall_frame D ((abs_lt.2 hy).le.trans (by norm_num))
  have e : (fun y : ℝ => (⟨r₀, y⟩ : ℂ)) = fun y : ℝ => (r₀ : ℂ) + y * I := by
    ext y; apply Complex.ext <;> simp
  rw [e]
  fun_prop

theorem wall_inj (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) : InjOn (wl J r₀) (Ioo (-(8 / 5)) (8 / 5)) := fun _ hy _ hz e =>
  congrArg Complex.im ((box_valid hJ).2.1 (wall_frame D ((abs_lt.2 hy).le.trans (by norm_num)))
    (wall_frame D ((abs_lt.2 hz).le.trans (by norm_num))) e)

/-- **The wall on the line**, in the coordinate `-1/x`. -/
theorem Ctx.wall_arc (X : Ctx J r₀ K₁ U₀ S k U f) :
    ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ (StrictMonoOn κ (Ioo (-(8 / 5)) (8 / 5)) ∨ StrictAntiOn κ (Ioo (-(8 / 5)) (8 / 5))) ∧
      ContinuousOn κ (Ioo (-(8 / 5)) (8 / 5)) ∧ ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), f (exchange (realPt (κ y))) = wl J r₀ y := by
  have hab : ∀ {y : ℝ}, y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) → |y| < 8 / 5 := fun h => abs_lt.2 h
  obtain ⟨κ, k1, k2, k3⟩ := pull (f := f ∘ exchange) (I := Ioo (-(8 / 5)) (8 / 5)) (γ := wl J r₀)
    (X.chart.1.2.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange) (wall_cont X.ok X.dom) (wall_inj X.ok X.dom)
    (fun y hy => by
      have h1 := wall_cl X.ok X.dom X.red (hab hy)
      rw [N77_3Fin.closure_eq X.chart.1] at h1
      obtain ⟨u, hu, e⟩ := h1
      refine ⟨exchange u, N3_2.mapsTo_exchange hu, fun h => X.wall_off (hab hy) e (exch_half.1 h), fun h => ?_, ?_⟩
      · have h1 : u = pt 0 := by rw [← N3_2.exchange_exchange u, h, N33_1Fin.exchange_pole]
        rw [h1, X.chart.2.1] at e
        exact turn_ne J.e (e ▸ wall_half X.ok X.dom (hab hy))
      · show f (exchange (exchange u)) = _
        rw [N3_2.exchange_exchange, e])
    fun y hy u hu v hv e1 e2 => by
      have := X.uniq_wall (hab hy) (N3_2.mapsTo_exchange hu) (N3_2.mapsTo_exchange hv) e1 e2
      rw [← N3_2.exchange_exchange v, this, N3_2.exchange_exchange]
  have h0 : (0 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  refine ⟨κ, ?_, k1.strictMonoOn_of_injOn_Ioo (by norm_num) k2, k1, k3⟩
  have h1 := X.uniq_wall (hab h0) (N3_2.mapsTo_exchange (line_cl (κ 0))) N4_5.pole_mem_closure_half (k3 0 h0) X.chart.2.2
  have h2 : realPt (κ 0) = pt 0 := by rw [← N3_2.exchange_exchange (realPt (κ 0)), ← h1, N33_1Fin.exchange_pole]
  exact_mod_cast OnePoint.coe_injective h2

/-- The arc over the wall with an increasing coordinate; `ε` tells which side comes first. -/
theorem Ctx.wall_up (X : Ctx J r₀ K₁ U₀ S k U f) :
    ∃ (κ : ℝ → ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ κ 0 = 0 ∧ StrictMonoOn κ (Ioo (-(8 / 5)) (8 / 5)) ∧
      ContinuousOn κ (Ioo (-(8 / 5)) (8 / 5)) ∧ ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), f (exchange (realPt (κ y))) = wl J r₀ (ε * y) := by
  obtain ⟨κ, k0, h | h, kc, ke⟩ := X.wall_arc
  · exact ⟨κ, 1, Or.inl rfl, k0, h, kc, fun y hy => by rw [one_mul]; exact ke y hy⟩
  · have hn : ∀ {y : ℝ}, y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) → -y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := fun hy =>
      ⟨neg_lt_neg hy.2, by linarith [hy.1]⟩
    refine ⟨fun y => κ (-y), -1, Or.inr rfl, by simpa using k0, fun x hx y hy hxy => h (hn hy) (hn hx) (neg_lt_neg hxy),
      kc.comp continuous_neg.continuousOn fun y hy => hn hy, fun y hy => ?_⟩
    rw [neg_one_mul]
    exact ke _ (hn hy)

/-- Near the launch point of the fixed chord the free chart is one to one. -/
theorem near_wall (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (hf : ChordChart f₀ U₀ (J.e.turn (pt 0)) (wl J r₀ 0)) :
    ∀ᶠ q in 𝓝 (wl J r₀ 0), ∀ u ∈ closure half, ∀ v ∈ closure half, f₀ u = q → f₀ v = q → v = u := by
  have hE := box_valid hJ
  set E := (J.box .free).F.box with hEd
  have hins : ∀ {O : Set ℂ}, O ⊆ {z : ℂ | z.re ∈ Ioo (-1 : ℝ) (9 / 2) ∧ |z.im| < 8 / 5} → O ⊆ N14_1FinTrcInn.ins := by
    intro O hO z hz
    have h3 := abs_lt.1 (hO hz).2
    exact ⟨⟨by linarith [(hO hz).1.1], by linarith [(hO hz).1.2]⟩, by linarith, by linarith⟩
  have ho : ∀ a b : ℝ, IsOpen {z : ℂ | z.re ∈ Ioo a b ∧ |z.im| < 8 / 5} := fun a b =>
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hV := box_sub_open hE (ho (-1) (9 / 2)) (hins Subset.rfl)
  have h0 : wl J r₀ 0 ∈ E.F '' {z : ℂ | z.re ∈ Ioo (-1 : ℝ) (9 / 2) ∧ |z.im| < 8 / 5} :=
    ⟨⟨r₀, 0⟩, ⟨⟨by show (-1 : ℝ) < r₀; linarith [D.range.1], by show r₀ < 9 / 2; linarith [D.range.2]⟩, zero_lt⟩, rfl⟩
  filter_upwards [hV.mem_nhds h0] with q hq u hu v hv e1 e2
  obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hq
  rcases lt_trichotomy z.re r₀ with h | h | h
  · have hU : E.F z ∈ U₀ := D.inner ⟨z, ⟨⟨hz1.1, h⟩, hz2⟩, rfl⟩
    exact N11_4Wlk.FrC.uniq_off hJ D hf hu hv (by rw [e1]; exact fun h' => region_sub D hU (Or.inr h')) (e2.trans e1.symm)
  · have e : E.F z = wl J r₀ z.im := congrArg E.F (Complex.ext h rfl)
    exact N11_4Wlk.FrC.uniq_wall hJ D hf hz2 hu hv (e1.trans e) (e2.trans e)
  · exfalso
    have hO := box_sub_open hE (ho r₀ (9 / 2)) (hins fun w hw => ⟨⟨by linarith [hw.1.1, D.range.1], hw.1.2⟩, hw.2⟩)
    have h1 : E.F z ∈ closure U₀ := e1 ▸ N11_4FrC.im_cl hf hu
    obtain ⟨p, ⟨w, hw, rfl⟩, hp⟩ := mem_closure_iff.1 h1 _ hO ⟨z, ⟨⟨h, hz1.2⟩, hz2⟩, rfl⟩
    exact region_sub D hp (Or.inr (D.block ⟨w, ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.le⟩, rfl⟩))

/-- **One orientation for all keys.** -/
theorem Ctx.eps (X : Ctx J r₀ K₁ U₀ S k U f) (hf : ChordChart f₀ U₀ (J.e.turn (pt 0)) (wl J r₀ 0)) {κ₀ κ : ℝ → ℝ} {ε₀ ε : ℝ}
    (hε₀ : ε₀ = 1 ∨ ε₀ = -1) (hε : ε = 1 ∨ ε = -1) (k0 : κ₀ 0 = 0) (km₀ : StrictMonoOn κ₀ (Ioo (-(8 / 5)) (8 / 5)))
    (ke₀ : ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), f₀ (exchange (realPt (κ₀ y))) = wl J r₀ (ε₀ * y)) (k0' : κ 0 = 0)
    (km : StrictMonoOn κ (Ioo (-(8 / 5)) (8 / 5))) (kc : ContinuousOn κ (Ioo (-(8 / 5)) (8 / 5)))
    (ke : ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), f (exchange (realPt (κ y))) = wl J r₀ (ε * y)) : ε = ε₀ := by
  have hU₀ : pole ∉ U₀ := N11_4FrC.pole_U X.dom
  have ee : ∀ g : SphereMap, (g ∘ exchange) (pt 0) = g pole := fun g => by
    show g (exchange (pt 0)) = _
    rw [N33_1Fin.exchange_zero]
  have m0 : (0 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have mp : (1 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have mn : (-1 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  have hεa : ∀ {δ y : ℝ}, (δ = 1 ∨ δ = -1) → y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) → δ * y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by
    rintro δ y (rfl | rfl) hy
    · rwa [one_mul]
    · exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨δ, hδ, h, -, -, hh, hs⟩ := side_keep (N16_1Fin.mob_exchange.pre hf.1) (N16_1Fin.mob_exchange.pre X.chart.1) hU₀
    (by rw [ee, ee, hf.2.2, X.chart.2.2]) (by
      rw [ee, hf.2.2]
      filter_upwards [near_wall X.ok X.dom hf] with q hq u hu v hv e1 e2
      have := hq _ (N3_2.mapsTo_exchange hu) _ (N3_2.mapsTo_exchange hv) e1 e2
      rw [← N3_2.exchange_exchange v, this, N3_2.exchange_exchange]) (by
      filter_upwards [self_mem_nhdsWithin] with u hu using X.red.sub (X.im_in (exch_half.2 hu))) (by
      have h1 : κ (-1) < 0 := by have := km mn m0 (by norm_num); rwa [k0'] at this
      have h2 : 0 < κ 1 := by have := km m0 mp (by norm_num); rwa [k0'] at this
      filter_upwards [Ioo_mem_nhds h1 h2] with x hx
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
        (kc.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) hx
      have hy' : y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      show f (exchange (realPt (κ y))) ∉ U₀
      rw [ke y hy']
      exact fun h => region_sub X.dom h (Or.inr (wall_K X.dom (abs_lt.2 (hεa hε hy')))))
  -- a small point
  have hy : ∃ y ∈ Ioo (0 : ℝ) (8 / 5), κ y ∈ Ioo (-δ) δ := by
    have h1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), κ y ∈ Ioo (-δ) δ := nhdsWithin_le_nhds
      ((kc.continuousAt (Ioo_mem_nhds m0.1 m0.2)).eventually (by rw [k0']; exact Ioo_mem_nhds (by linarith) hδ))
    obtain ⟨y, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 8 / 5 by norm_num))).exists
    exact ⟨y, h3, h2⟩
  obtain ⟨y, hy, hyδ⟩ := hy
  have hyI : y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := ⟨by linarith [hy.1], hy.2⟩
  have hpos : 0 < κ y := by have := km m0 hyI hy.1; rwa [k0'] at this
  have h1 : 0 < h (κ y) := (hs _ hyδ).1 hpos
  have h2 : f₀ (exchange (realPt (h (κ y)))) = wl J r₀ (ε * y) := (hh _ hyδ).trans (ke y hyI)
  have hεε : ε₀ * (ε₀ * (ε * y)) = ε * y := by rcases hε₀ with rfl | rfl <;> ring
  have h3 := ke₀ _ (hεa hε₀ (hεa hε hyI))
  rw [hεε] at h3
  have h4 := N11_4Wlk.FrC.uniq_wall X.ok X.dom hf (abs_lt.2 (hεa hε hyI)) (N3_2.mapsTo_exchange (line_cl _)) (N3_2.mapsTo_exchange (line_cl _)) h3 h2
  have h5 : realPt (h (κ y)) = realPt (κ₀ (ε₀ * (ε * y))) := by
    rw [← N3_2.exchange_exchange (realPt (h (κ y))), h4, N3_2.exchange_exchange]
  have h6 : h (κ y) = κ₀ (ε₀ * (ε * y)) := by exact_mod_cast OnePoint.coe_injective h5
  have h7 : 0 < ε₀ * (ε * y) := by
    rw [h6, ← k0] at h1
    exact (km₀.lt_iff_lt m0 (hεa hε₀ (hεa hε hyI))).1 h1
  rcases hε₀ with rfl | rfl <;> rcases hε with rfl | rfl <;> first | rfl | (exfalso; linarith [hy.1])

end Lib.N11_4Wlk.Rch
end IGBlueprint
