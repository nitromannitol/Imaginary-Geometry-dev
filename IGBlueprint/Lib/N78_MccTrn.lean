import IGBlueprint.Lib.N78_MccWin
import IGBlueprint.Lib.N78_MccTop
import IGBlueprint.Lib.N72_4FinFlaFld
import IGBlueprint.Lib.N72_4FinPrbClk
import IGBlueprint.Lib.N72_4FinCayMap

/-!
# Node 78.1, `CatchContStep`: from the slit to the field

`transfer`: the line `D` of the pulled field runs into the path `c`; then the line of the field itself from the image of its start runs into the image of `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mcc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_4Fin IGBlueprint.Lib.N72_4Fin.Mg IGBlueprint.Lib.N72_4Fin.Mg.Fla
open IGBlueprint.Lib.N62_6Fin (Lk run_c)
open IGBlueprint.Lib.N65_1Fin (MarkSet)

variable {σ : Side}

theorem lk_F {γ δ : ℝ → Sph} {s t s' t' : ℝ} (F : Sph → Sph) (h : Lk γ δ s t s' t') : Lk (F ∘ γ) (F ∘ δ) s t s' t' :=
  ⟨h.les, h.let_, congrArg F h.bot, congrArg F h.top, by rw [image_comp, image_comp, h.image]⟩

theorem lk_co {γ δ ε : ℝ → Sph} {s t u s' t' u' : ℝ} (h : Lk γ δ s t s' t') (h' : Lk δ ε t u t' u') : Lk γ ε s u s' u' :=
  ⟨h.les, h'.let_, h.bot.trans h'.bot, h.top.trans h'.top, h.image.trans h'.image⟩

/-- A proper piece for an injective curve is a proper piece for the other one. -/
theorem lk_lt {γ δ : ℝ → Sph} {s t s' t' : ℝ} (h : Lk γ δ s t s' t') (hs : s < s') (hi : InjOn γ (Icc s s')) : t < t' := by
  refine lt_of_le_of_ne h.let_ fun e => hs.ne (hi ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ ?_)
  rw [h.bot, h.top, e]

/-- **The clock of the image of a curve.** -/
theorem clk_lk {A : Curve} {F : Sph → Sph} (hc : ContinuousOn F A.trace) : ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ κ 1 = 1 ∧ MonotoneOn κ (Icc 0 1) ∧
    MapsTo κ (Icc 0 1) (Icc 0 1) ∧ ContinuousOn κ (Icc 0 1) ∧ (∀ s ∈ Icc (0:ℝ) 1, (A.map F).run (κ s) = F (A.run s)) ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → Lk (A.map F).run (F ∘ A.run) (κ a) a (κ b) b := by
  have hF : ContinuousOn (fun s => F (A.run s)) (Icc 0 1) := hc.comp (run_c A).continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked hF
  refine ⟨κ, hκ.zero, hκ.one, hκ.mono, hκ.maps, hκ.cont, hκ.run, fun a b ha hab hb => ?_⟩
  have ia : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.trans hb⟩
  have ib : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  refine ⟨hκ.mono ia ib hab, hab, hκ.run a ia, hκ.run b ib, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab (hκ.cont.mono hsub) hq
    exact ⟨t, ht, (hκ.run t (hsub ht)).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨κ t, ⟨hκ.mono ia (hsub ht) ht.1, hκ.mono (hsub ht) ib ht.2⟩, hκ.run t (hsub ht)⟩

/-- The image is simple where the composition is injective. -/
theorem clk_inj {γ δ : ℝ → Sph} {κ : ℝ → ℝ} {b : ℝ} (h0 : κ 0 = 0) (hb : 0 ≤ b) (hk : ContinuousOn κ (Icc 0 b)) (hr : ∀ s ∈ Icc 0 b, γ (κ s) = δ s)
    (hi : InjOn δ (Icc 0 b)) : InjOn γ (Icc 0 (κ b)) := by
  intro p hp q hq e
  rw [← h0] at hp hq
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hb hk hp
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hb hk hq
  rw [hr s hs, hr t ht] at e
  rw [hi hs ht e]

theorem tr_inj (x : ℂ) : Function.Injective (translate x) := N5_2L.translate_injective x

/-- **The transfer.** -/
theorem transfer {k : ℝ} {U : TestFamily} (hU : MarkSet k U) {g : ℂ → ℂ} {a : ℂ → ℝ} (hT : Slt σ g a) {F : SphereMap} (hF : ContinuousOn F (closure half))
    (hFg : ∀ w : ℂ, 0 ≤ w.im → F (pt w) = pt (g w)) {c β' β : Curve} {W W' : Word} {x y ρ : ℝ} {h : HField} (hc : c.trace ⊆ closure half)
    (hDu : (β'.map (translate x)).trace ⊆ closure half) (hDs : (β'.map (translate x)).Simple) (hD0 : (β'.map (translate x)).run 0 = realPt x)
    (hx : 0 < σ.sign * x) (hy : g x = y) (m' : (W', (β', moveField hWin (x:ℂ) 0 (coordField hWin g a (chi k) h))) ∈ U) (m : (W, (β, moveField hWin (y:ℂ) 0 h)) ∈ U)
    {r s₁ u u₁ : ℝ} (r0 : 0 ≤ r) (r1 : r < s₁) (s1 : s₁ < 1) (u0 : 0 ≤ u) (u1 : u₁ ≤ 1) (hL : Lk (β'.map (translate x)).run c.run r u s₁ u₁)
    (hcl : ∀ t ∈ Icc 0 s₁, (β'.map (translate x)).run t ∈ pt '' Clear σ ρ) :
    ∃ p q p' q' : ℝ, 0 ≤ p ∧ p < q ∧ q ≤ 1 ∧ 0 ≤ p' ∧ p' < q' ∧ q' ≤ 1 ∧ (β.map (translate y)).run p = (c.map F).run p' ∧
      (β.map (translate y)).run '' Icc p q = (c.map F).run '' Icc p' q' ∧ (β.map (translate y)).run '' Icc 0 q ⊆ F '' (pt '' Clear σ ρ) := by
  set D := β'.map (translate x) with hD
  have hs0 : 0 < s₁ := r0.trans_lt r1
  have hI : Icc 0 s₁ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl s1.le
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have sβ' : β'.Simple := (hU.good _ m').1.simple
  have sβ : β.Simple := (hU.good _ m).1.simple
  -- the window
  have hKc : IsCompact {w : ℂ | pt w ∈ D.run '' Icc 0 s₁} := by
    refine Metric.isCompact_of_isClosed_isBounded ((isCompact_Icc.image (run_c D)).isClosed.preimage OnePoint.continuous_coe) ?_
    refine (isBounded_ball (x := (0:ℂ)) (r := ρ)).subset ?_
    rintro w ⟨t, ht, e⟩
    obtain ⟨w', hw', e'⟩ := hcl t ht
    rw [← OnePoint.coe_injective (e'.trans e)]
    exact mem_ball_zero_iff.2 hw'.2.1
  obtain ⟨R, V, J, Θ, θ, hV, hC, hK⟩ := exists_crd hT hKc (by
    rintro w ⟨t, ht, e⟩
    obtain ⟨w', hw', e'⟩ := hcl t ht
    rw [← OnePoint.coe_injective (e'.trans e)]
    exact ⟨hw'.1, hw'.2.2⟩)
  have hpt : ∀ t ∈ Icc 0 s₁, ∃ w : ℂ, D.run t = pt w ∧ 0 ≤ w.im ∧ g w ∈ dJ V J ∧ Θ (g w) = w := fun t ht => by
    obtain ⟨w, hw, e⟩ := hcl t ht
    obtain ⟨b1, b2⟩ := hK w ⟨t, ht, e.symm⟩
    exact ⟨w, e.symm, hw.1, b1, b2⟩
  -- the image is injective
  have iFD : InjOn (F ∘ D.run) (Icc 0 s₁) := by
    intro s hs t ht e
    obtain ⟨w, a1, a2, -, a4⟩ := hpt s hs
    obtain ⟨v, b1, b2, -, b4⟩ := hpt t ht
    have e : F (D.run s) = F (D.run t) := e
    rw [a1, b1, hFg w a2, hFg v b2] at e
    have e1 := congrArg Θ (OnePoint.coe_injective e)
    rw [a4, b4] at e1
    exact hDs (hI hs) (hI ht) (by rw [a1, b1, e1])
  -- the clocks
  obtain ⟨φ, f1, f2, f3, f4, f5, f6, f7⟩ := clk_lk (A := β') (F := translate x) (N5_2.continuous_translate _).continuousOn
  obtain ⟨κ, k1, k2, k3, k4, k5, k6, k7⟩ := clk_lk (A := D) (F := F) (hF.mono hDu)
  obtain ⟨ν, n1, n2, n3, n4, n5, n6, n7⟩ := clk_lk (A := c) (F := F) (hF.mono hc)
  obtain ⟨μ, l1, l2, l3, l4, l5, l6, l7⟩ := clk_lk (A := β) (F := translate y) (N5_2.continuous_translate _).continuousOn
  rw [← hD] at f6 f7
  obtain ⟨s₂, hs₂, e₂⟩ := intermediate_value_Icc zero_le_one f5 (show s₁ ∈ Icc (φ 0) (φ 1) by rw [f1, f2]; exact hI ⟨hs0.le, le_rfl⟩)
  have g1 : Lk (D.map F).run (F ∘ (translate x ∘ β'.run)) 0 0 (κ s₁) s₂ := by
    have b1 := k7 0 s₁ le_rfl hs0.le s1.le
    have b2 := f7 0 s₂ le_rfl hs₂.1 hs₂.2
    rw [k1] at b1
    rw [f1, e₂] at b2
    exact lk_co b1 (lk_F F b2)
  have iE : InjOn (D.map F).run (Icc 0 (κ s₁)) := clk_inj (δ := F ∘ D.run) k1 hs0.le (k5.mono hI) (fun s hs => k6 s (hI hs)) iFD
  have hφ : ∀ t ∈ Icc 0 s₂, φ t ∈ Icc 0 s₁ := fun t ht => by
    have it : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hs₂.2⟩
    exact ⟨(f4 it).1, e₂ ▸ f3 it hs₂ ht.2⟩
  have iB : InjOn (F ∘ (translate x ∘ β'.run)) (Icc 0 s₂) := by
    intro s hs t ht e
    have is : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans hs₂.2⟩
    have it : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hs₂.2⟩
    have e : F (translate x (β'.run s)) = F (translate x (β'.run t)) := e
    rw [← f6 s is, ← f6 t it] at e
    have e1 := iFD (hφ s hs) (hφ t ht) e
    refine sβ' is it (tr_inj x ?_)
    rw [← f6 s is, ← f6 t it, e1]
  have cB : ContinuousOn (F ∘ (translate x ∘ β'.run)) (Icc 0 s₂) := by
    refine hF.comp ((N5_2.continuous_translate _).comp (run_c β')).continuousOn fun t ht => ?_
    have it : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hs₂.2⟩
    show translate x (β'.run t) ∈ closure half
    rw [← f6 t it]; exact hDu ⟨φ t, f4 it, rfl⟩
  obtain ⟨ω, w1, w2, w3, w4, w5⟩ := g1.sigma (run_c _).continuousOn iE cB iB
  -- the line of the field
  have hκ0 : 0 ≤ κ s₁ := (k4 (hI ⟨hs0.le, le_rfl⟩)).1
  have hx0 : D.run 0 = pt (x : ℂ) := hD0
  obtain ⟨wx, a1, a2, a3, a4⟩ := hpt 0 ⟨le_rfl, hs0.le⟩
  obtain rfl : (x : ℂ) = wx := OnePoint.coe_injective (hx0.symm.trans a1)
  have hyJ : y ∈ J := by
    rw [hy] at a3
    rcases a3 with h1 | ⟨t, ht, e⟩
    · have h2 : 0 < ((y : ℝ) : ℂ).im := (hV h1 |> fun h => (mem_hb.1 h).1)
      simp at h2
    · have e : (t : ℂ) = (y : ℂ) := e
      rwa [Complex.ofReal_injective e] at ht
  have hcrd := (hC k h).turn x
  have hsh : N5_2Fin.shiftField x (coordField hWin g a (chi k) h) = moveField hWin (x:ℂ) 0 (coordField hWin g a (chi k) h) := (mv_eq 1 x _).symm
  rw [hsh] at hcrd
  obtain ⟨t', ht', h1⟩ := ln_lk (z := 0) (y := y) (R := R) (G := h) (E := D.map F) (s₁ := κ s₁) (ω := ω) hU m' m hcrd hV (by
      rw [show (fun y : ℂ => y + ((0 : ℝ) : ℂ)) = fun y => y by funext y; simp]
      have e1 : points (N6_3Nest.semiCap R).inside ⊆ points (hb 0 R) := by
        intro w hw
        have hw' : w ∈ points (hCap R) := hw
        rw [pts_cap] at hw'
        exact mem_hb.2 ⟨hw'.1, by simpa using hw'.2⟩
      have e2 := N79_1FedRwl.restrict_twice (A := (N6_3Nest.semiCap R).inside) (B := hb 0 R) (U := hWin) e1 (fun w hw => (mem_hb.1 hw).1) h
      rw [← e2, ← N79_1PosSta.pull_restrict e1]
      unfold coordField
      exact N21_2Fin.pullAdd_congr_window _ (fun _ _ => rfl) fun _ _ => by simp)
    (by rw [add_zero]; exact hyJ) (by rw [add_zero]; show Θ y - x = 0; rw [← hy, a4, sub_self]) hκ0
    (by rw [add_zero, ← k1, k6 0 ⟨le_rfl, zero_le_one⟩, hx0, hFg _ a2, hy]; rfl) w1 w2 w3 fun q hq => by
      obtain ⟨b1, b2⟩ := w5 q hq
      have it : ω q ∈ Icc (0:ℝ) 1 := ⟨b1.1, b1.2.trans hs₂.2⟩
      obtain ⟨w, d1, d2, d3, d4⟩ := hpt _ (hφ _ b1)
      refine ⟨it, g w, d3, ?_, ?_⟩
      · rw [← b2]
        show F (translate x (β'.run (ω q))) = _
        rw [← f6 _ it, d1, hFg w d2]
      · refine tr_inj x ?_
        rw [← f6 _ it, d1, d4]
        show pt w = pt (w - (x:ℂ) + (x:ℂ))
        rw [sub_add_cancel]
  rw [add_zero] at h1
  have h2 : Lk (β.map (translate y)).run (translate y ∘ β.run) 0 0 (μ t') t' := by
    have b1 := l7 0 t' le_rfl ht'.1 ht'.2
    rwa [l1] at b1
  have h3 : Lk (D.map F).run (β.map (translate y)).run 0 0 (κ s₁) (μ t') := lk_co h1 h2.symm
  have iβ : InjOn (β.map (translate y)).run (Icc 0 (μ t')) := by
    have hI' : Icc 0 t' ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl ht'.2
    exact clk_inj (δ := translate y ∘ β.run) l1 ht'.1 (l5.mono hI') (fun s hs => l6 s (hI' hs)) fun s hs t ht e => sβ (hI' hs) (hI' ht) (tr_inj y e)
  have ir : r ∈ Icc 0 s₁ := ⟨r0, r1.le⟩
  have hκr : κ r ∈ Icc 0 (κ s₁) := ⟨(k4 (hI ir)).1, k3 (hI ir) (hI ⟨hs0.le, le_rfl⟩) r1.le⟩
  obtain ⟨p, hp, -, h4⟩ := h3.cut (run_c _).continuousOn iE (run_c _).continuousOn iβ hκr
  have h5 : Lk (D.map F).run (c.map F).run (κ r) (ν u) (κ s₁) (ν u₁) :=
    lk_co (lk_co (k7 r s₁ r0 r1.le s1.le) (lk_F F hL)) (n7 u u₁ u0 hL.let_ u1).symm
  have hκlt : κ r < κ s₁ := by
    refine lk_lt (k7 r s₁ r0 r1.le s1.le).symm r1 (iFD.mono (Icc_subset_Icc r0 le_rfl))
  have iE' := iE.mono (Icc_subset_Icc hκr.1 (le_refl (κ s₁)))
  have h6 := lk_co h4.symm h5
  refine ⟨p, μ t', ν u, ν u₁, hp.1, lk_lt h4 hκlt iE', (l4 ht').2, (n4 ⟨u0, hL.let_.trans u1⟩).1, lk_lt h5 hκlt iE', (n4 ⟨u0.trans hL.let_, u1⟩).2, h6.bot, h6.image, ?_⟩
  rw [← h3.image]
  have h7 := k7 0 s₁ le_rfl hs0.le s1.le
  rw [k1] at h7
  rw [h7.image, image_comp]
  refine image_mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hcl t ht

end IGBlueprint.Lib.N78_Mcc
