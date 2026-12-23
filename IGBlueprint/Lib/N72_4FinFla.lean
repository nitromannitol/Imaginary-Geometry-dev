import IGBlueprint.Lib.N72_4FinFlaFub
import IGBlueprint.Lib.N72_4FinFlaFld

/-!
# Node 72.4, part 1 of `Merge`: `FlatStep`

`along_of`: a path `C` which agrees with the line of the field from `y` runs, moved by `z`, along each curve `E` which is a line of the field from `y + z` in
some chart. `flatStep`: **part 1 of `Merge`**, from `ae_all_pt` (Fubini) and `ae_flatL`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open IGBlueprint.Lib.N62_6Fin (Lk run_c)

namespace Fla

variable {k h : ℝ}

/-- Two agreements with the same third curve. -/
theorem lk_comp {γ δ ε : ℝ → Sph} {s₀ t₀ r₀ s₁ t₁ r₁ : ℝ} (h : Lk γ δ s₀ t₀ s₁ t₁) (h' : Lk δ ε t₀ r₀ t₁ r₁) : Lk γ ε s₀ r₀ s₁ r₁ :=
  ⟨h.les, h'.let_, h.bot.trans h'.bot, h.top.trans h'.top, h.image.trans h'.image⟩

theorem lk_map {γ δ : ℝ → Sph} {s₀ t₀ s₁ t₁ : ℝ} (F : Sph → Sph) (h : Lk γ δ s₀ t₀ s₁ t₁) : Lk (fun s => F (γ s)) (fun s => F (δ s)) s₀ t₀ s₁ t₁ :=
  ⟨h.les, h.let_, congrArg F h.bot, congrArg F h.top, by
    show (F ∘ γ) '' _ = (F ∘ δ) '' _; rw [image_comp, image_comp, h.image]⟩

/-- The change of the clock of a moved curve. -/
theorem lk_clock {C : Curve} {F : SphereMap} (hF : Continuous F) {φ : ℝ → ℝ} (h1 : StrictMonoOn φ (Icc 0 1)) (h2 : N62_7Fin.Clk φ)
    (h3 : ∀ s ∈ Icc (0:ℝ) 1, (C.map F).run (φ s) = F (C.run s)) (h4 : ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ 1 → (C.map F).part (φ s) (φ s') = (C.part s s').map F)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : Lk (C.map F).run (fun s => F (C.run s)) (φ a) a (φ b) b := by
  have ia : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.trans hb⟩
  have ib : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hm := h1.monotoneOn ia ib hab
  refine ⟨hm, hab, h3 a ia, h3 b ib, ?_⟩
  rw [← N60_4Fin.part_tr (C.map F) (h2.maps ia).1 hm (h2.maps ib).2, h4 a b ha hab hb, N30_2Trace.trace_map _ hF, N60_4Fin.part_tr C ha hab hb, image_image]

/-- **Along a line in a chart.** -/
theorem along_of {U : TestFamily} (hk : 0 < k) (hU : MarkSet k U) {C : Curve} {G : HField} {y z R : ℝ} (hP : Pt k h U y (C, G)) (hC : C.Simple) (hC1 : C.run 1 = pole)
    {f : Fld (hb z R)}
    (hf : restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f)
    {V : Window} {J : Set ℝ} {E : Curve} {s₁ : ℝ} (hV : points V ⊆ points (hb z R)) (hs : s₁ ∈ Icc (0:ℝ) 1) (hE : E.Simple)
    (hL : Ln k h U J (restrictField V f) (y + z) E s₁) : Along (C.map (translate (z : ℂ))) E s₁ := by
  obtain ⟨W, D, G', Θ, θ, ω, -, hD, -, hcr, hyJ, h0, -, hE0, hω, hωm, hω0, hq⟩ := hL
  obtain ⟨hβ, hA⟩ := hP
  change (fw h, (Jg k h y G, moveField hWin (y:ℂ) 0 G)) ∈ U at hβ
  change Ag C ((Jg k h y G).map (translate (y:ℂ))) at hA
  set β := Jg k h y G with hβe
  obtain ⟨t', ht', L⟩ := ln_lk hU hD hβ hcr hV hf hyJ h0 hs.1 hE0 hω hωm hω0 hq
  have hβs : β.Simple := (hU.good _ hβ).1.simple
  have hβ1 : β.run 1 = pole := goes_end hk (hU.good _ hβ).1
  have cz : Continuous (translate (z:ℂ)) := N5_2.continuous_translate _
  have cy : Continuous (translate (y:ℂ)) := N5_2.continuous_translate _
  have iz : Function.Injective (translate (z:ℂ)) := N5_2L.translate_injective _
  have iy : Function.Injective (translate (y:ℂ)) := N5_2L.translate_injective _
  have hT : ∀ p, translate ((y + z : ℝ) : ℂ) p = translate (z:ℂ) (translate (y:ℂ) p) := fun p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe w => show pt (w + ((y + z : ℝ) : ℂ)) = pt (w + y + z); push_cast; rw [add_assoc]
  simp only [hT] at L
  have cβ : Continuous fun s => translate (y:ℂ) (β.run s) := cy.comp (run_c β)
  have jβ : InjOn (fun s => translate (y:ℂ) (β.run s)) (Icc 0 1) := fun a ha b hb e => hβs ha hb (iy e)
  have finE : ∀ q ∈ Icc 0 s₁, E.run q ≠ pole := fun q hq' e => by
    obtain ⟨-, w, -, a, -⟩ := hq q hq'; exact OnePoint.coe_ne_infty _ (a.symm.trans e)
  obtain ⟨φ, f1, f2, f3, f4⟩ := Prb.clk_map hC cz iz
  obtain ⟨ψ, g1, g2, g3, g4⟩ := Prb.clk_map hβs cy iy
  have I1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  intro r hr q hq' e
  obtain ⟨s, hsI, rfl⟩ := f2.surj ⟨hr.1, hr.2.le⟩
  have hs1 : s < 1 := lt_of_le_of_ne hsI.2 fun h => by rw [h, f2.one] at hr; exact lt_irrefl _ hr.2
  -- the time of the contact on the line of the flat field
  obtain ⟨t, ht, -, L2⟩ := L.cut (run_c E).continuousOn (hE.mono (Icc_subset_Icc le_rfl hs.2)) (cz.comp cβ).continuousOn
    (fun a ha b hb e => jβ ⟨ha.1, ha.2.trans ht'.2⟩ ⟨hb.1, hb.2.trans ht'.2⟩ (iz e)) hq'
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans ht'.2⟩
  have e1 : C.run s = translate (y:ℂ) (β.run t) := iz (by rw [← f3 s hsI, e]; exact L2.bot)
  have hψ : ψ t < 1 := by
    refine lt_of_le_of_ne (g2.maps htI).2 fun h => finE q hq' ?_
    have h1 : t = 1 := g1.injOn htI I1 (h.trans g2.one.symm)
    have h2 : E.run q = translate (z:ℂ) (translate (y:ℂ) (β.run t)) := L2.bot
    rw [h2, h1, hβ1]; rfl
  have L3 := hA.lk ⟨hsI.1, hs1⟩ ⟨(g2.maps htI).1, hψ⟩ (by rw [g3 t htI]; exact e1)
  have L4 : Lk C.run (fun s => translate (y:ℂ) (β.run s)) s t 1 1 := lk_comp L3 (by
    have := lk_clock cy g1 g2 g3 g4 htI.1 htI.2 le_rfl
    rwa [g2.one] at this)
  obtain ⟨s', hs', L5, -⟩ := L4.symm.cut cβ.continuousOn (jβ.mono (Icc_subset_Icc htI.1 le_rfl)) (run_c C).continuousOn (hC.mono (Icc_subset_Icc hsI.1 le_rfl))
    (s := t') ⟨ht.2, ht'.2⟩
  have hs'1 : s' < 1 := lt_of_le_of_ne hs'.2 fun h => finE s₁ ⟨hs.1, le_rfl⟩ (by
    have h1 : translate (y:ℂ) (β.run t') = C.run s' := L5.top
    have h2 : E.run s₁ = translate (z:ℂ) (translate (y:ℂ) (β.run t')) := L2.top
    rw [h2, h1, h, hC1]; rfl)
  have hs'I : s' ∈ Icc (0:ℝ) 1 := ⟨hsI.1.trans hs'.1, hs'.2⟩
  refine ⟨φ s', ⟨f1.monotoneOn hsI hs'I hs'.1, by rw [← f2.one]; exact f1 hs'I I1 hs'1⟩, ?_⟩
  exact lk_comp (lk_clock cz f1 f2 f3 f4 hsI.1 hs'.1 hs'.2) (lk_comp (lk_map (translate (z:ℂ)) L5.symm) L2.symm)

end Fla

open Fla

/-- **Part 1 of `Merge`.** -/
theorem flatStep : FlatStep := by
  intro k h hk hh
  obtain ⟨U, hU⟩ := N65_1Fin.exists_markSet hk
  refine ⟨U, ⟨hU.car.1, hU.car.2.2⟩, ?_⟩
  filter_upwards [ae_all_pt hk hh.1 hh.2 hU, ae_flatL hk hh.1 hh.2, hU.car.2.2 _ (N5_2.ready_of_legal (fw_legal hh.1 hh.2))] with u h1 h2 h3
  refine ⟨h2.2, ?_⟩
  filter_upwards [h1] with y hy z R _ f hf V J E s₁ hV hs hE hL
  exact along_of hk.1 hU hy (hU.good _ h3).1.simple h2.1 hf hV hs hE hL

end IGBlueprint.Lib.N72_4Fin.Mg
