import IGBlueprint.Lib.N72_7FinAboOrd
import IGBlueprint.Lib.N72_7FinCcb
import IGBlueprint.Lib.N72_7FinAbkJoi

/-!
# Node 72.7, `AbkOld`: the arc `C`

`oldP`: the lift `c` of the start of the left wall, read as a curve `C` in the half-plane, has all the clauses of `Abk.OldP`; not random.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good lg old)
open IGBlueprint.Lib.N72_3Fin.Lap (gm gm_loop Loop wal wal_zero dn dn_cu dn_cont dn_inj cl_ne wal_mem)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N28_1Fin (allGen_shift)
open IGBlueprint.Lib.N62_7Fin (Clk)
open IGBlueprint.Lib.N47_2Fin (clk clk_mem clk_mono continuous_clk run_mem)
open Abk (ex hb)

local notation "I" => unitInterval

/-- The inverse of a continuous injection of a compact set of times is continuous. -/
theorem inv_cont {f : ℝ → Sph} {K : Set ℝ} (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K) : ContinuousOn (Function.invFunOn f K) (f '' K) := by
  refine continuousOn_iff_isClosed.2 fun s hs => ⟨f '' (K ∩ s), ((hK.inter_right hs).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, t, ht, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn ht] at h1
    exact ⟨⟨t, ⟨ht, h1⟩, rfl⟩, t, ht, rfl⟩
  · rintro ⟨⟨t, ht, rfl⟩, h2⟩
    exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn ht.1]; exact ht.2, h2⟩

/-- The clock of an arc of a path. -/
theorem arc_clk {r : Radial} (hw : N47_2Fin.Whole r) {τ : ℝ≥0} (hτ : 0 < τ) : ∃ φ, Clk φ ∧ ∀ t ∈ Icc (0 : ℝ) 1, (r.arc τ).run (φ t) = pt (r.tip ((τ : ℝ) * t).toNNReal) := by
  have h1 : (0 : ℝ) < τ := hτ
  have h0 : clk r τ 0 = 0 := by
    unfold clk
    rw [projIcc_of_mem _ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ I)]
    exact congrArg Subtype.val (N4_3Rep.Phi_zero _ (hw.arc_ne hτ))
  refine ⟨clk r τ, ⟨(clk_mono τ).monotoneOn _, fun _ _ => clk_mem τ _, fun y hy => ?_⟩, fun t ht => ?_⟩
  · exact intermediate_value_Icc zero_le_one (continuous_clk (r := r) τ).continuousOn (by rwa [h0, hw.clk_one hτ])
  · have h2 : ((τ : ℝ) * t).toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right h1.le ht.2)
    have h3 := hw.arc_run hτ h2
    rwa [Real.coe_toNNReal _ (mul_nonneg h1.le ht.1), mul_div_cancel_left₀ _ h1.ne'] at h3

variable {p : ConeProfile} {v : ℝ≥0} {α : ℝ} {W : BankPair}

theorem pe_inj {ζ ξ : ℂ} (h1 : ‖ζ - α‖ < 1) (h2 : ‖ξ - α‖ < 1) (e : pe ζ = pe ξ) : ζ = ξ := by
  refine exp_near (OnePoint.coe_injective e) ?_
  calc ‖ζ - ξ‖ = ‖(ζ - α) - (ξ - α)‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ < 2 * π := by linarith [Real.pi_gt_three]

/-- **The clauses of the arc `C`.** -/
theorem oldP {x : DiskPair} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : Lt p x.1 v α) (hw : N47_2Fin.Whole (x.1.rest v)) (hW : W.encloses (old p x.1))
    (hb1 : (banks p x .left).part t 1 = W .left) (hup : 0 < (radialCoverInv x.1.W v α).im) (hΓ : radialCoverTip (shiftW x.1.W v) (T p x.1 - v) = α)
    (hfr : ∃ ε₀ > 0, ∀ u < T p x.1 - v, ∀ y : ℝ, |y - α| < ε₀ → radialTip (shiftW x.1.W v) u ≠ cis y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (C : Curve), Abk.OldP p x t v α ε r C := by
  have hA := h.gen
  have hg := h.good
  have hT : (0 : ℝ) < T p x.1 := hg.sound.pos
  obtain ⟨q, L⟩ := gm_loop hg
  have hA' : AllGen (shiftW x.1.W v) := allGen_shift hA v
  set τ := T p x.1 - v with hτ
  have hvτ : v + τ = T p x.1 := add_tsub_cancel_of_le h.lt.le
  have hτ0 : 0 < τ := tsub_pos_of_lt h.lt
  have hτ' : (0 : ℝ) < τ := hτ0
  have hα : radialCoverInv x.1.W v α = gm p x.1 1 := by
    have h1 := h.gm_step τ
    rw [hvτ, div_self hT.ne', hΓ] at h1; exact h1.symm
  obtain ⟨σ, hσ, c, c1, c2, c3, c4, c5, c6⟩ := lift h hW hΓ hfr (lt_min hε one_pos)
  obtain ⟨-, -, -, -, -, s6, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  have s1 := (radialCoverInv_spec hA.cont (hA.gen0 v)).1
  obtain ⟨r, hr, hr1⟩ := Ccb.tail_part (banks p x .left) ht hσ
  rw [hb1] at hr1
  have hS : (W .left).Simple := (hW.1.1 .left).1
  have hσI : Icc 0 σ ⊆ I := Icc_subset_Icc le_rfl hσ.2.le
  have cL : ContinuousOn (W .left).run (Icc 0 σ) := (N17_2Window.continuous_run _).continuousOn
  have iL : InjOn (W .left).run (Icc 0 σ) := fun a ha b hb e => hS (hσI ha) (hσI hb) e
  set β := (W .left).part 0 σ with hβ
  have hβt : β.trace = (W .left).run '' Icc 0 σ := N15_1.trace_part _ le_rfl hσ.1.le hσ.2.le
  have hβS : β.Simple := N4_5B.simple_part hS le_rfl hσ.1 hσ.2.le
  have hβr : ∀ u ∈ I, β.run u = (W .left).run (σ * u) := fun u hu => N17_1Fin.part_run _ (hσI ⟨hσ.1.le, le_rfl⟩) hu
  have mσ : ∀ u ∈ I, σ * u ∈ Icc 0 σ := fun u hu => ⟨mul_nonneg hσ.1.le hu.1, mul_le_of_le_one_right hσ.1.le hu.2⟩
  have c0 : ∀ s ∈ Icc 0 σ, 0 ≤ (c s).im := fun s hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, c2, Complex.ofReal_im]
    · exact (c3 s ⟨h1, hs.2⟩).le
  have cn : ∀ s ∈ Icc 0 σ, ‖c s - α‖ < 1 := fun s hs => (c4 s hs).2.trans_le (min_le_right _ _)
  have cε : ∀ s ∈ Icc 0 σ, ‖c s - α‖ < ε := fun s hs => (c4 s hs).2.trans_le (min_le_left _ _)
  have ci : InjOn c (Icc 0 σ) := fun a ha b hb e => (wal_cont hg hW).2 (hσI ha) (hσI hb) (by rw [← (c4 a ha).1, ← (c4 b hb).1, e])
  -- the map of the bank to the arc
  set g : Sph → ℝ := Function.invFunOn (W .left).run (Icc 0 σ) with hgd
  have g1 : ∀ s ∈ Icc 0 σ, g ((W .left).run s) = s := fun s hs => iL.leftInvOn_invFunOn hs
  have g2 : ContinuousOn g β.trace := by rw [hβt]; exact inv_cont isCompact_Icc cL iL
  have g3 : MapsTo g β.trace (Icc 0 σ) := by rw [hβt]; rintro _ ⟨s, hs, rfl⟩; rw [g1 s hs]; exact hs
  set Ψ : SphereMap := fun z => pt (c (g z)) with hΨ
  have Ψ1 : ContinuousOn Ψ β.trace := OnePoint.continuous_coe.comp_continuousOn (c1.comp g2 g3)
  have Ψ2 : InjOn Ψ β.trace := by
    rw [hβt]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    have e1 := OnePoint.coe_injective e
    rw [g1 a ha, g1 b hb] at e1
    rw [ci ha hb e1]
  obtain ⟨κ, hκ⟩ := N47_2Fin.exists_seen Ψ1 Ψ2
  set C := β.map Ψ with hC
  have hCt : C.trace = (fun s => pt (c s)) '' Icc 0 σ := by
    rw [hκ.trace, hβt, image_image]
    exact image_congr fun s hs => by simp only [hΨ]; rw [g1 s hs]
  have hex : Continuous fun z : ℂ => pe z := pe_cont
  have vc : ContinuousOn value C.trace := by
    rw [hCt]; rintro _ ⟨s, hs, rfl⟩
    exact (show ContinuousAt value (pt (c s)) from N59_2Fin.continuousAt_value).continuousWithinAt
  have ex1 : ContinuousOn ex C.trace := pe_cont.comp_continuousOn vc
  have hE : C.map ex = β.map (ex ∘ Ψ) := N60_4Fin.map_comp Ψ1 (by rw [← hκ.trace]; exact ex1)
  have Ψ3 : ContinuousOn (ex ∘ Ψ) β.trace := ex1.comp Ψ1 (by rw [hκ.trace]; exact mapsTo_image _ _)
  have Ψv : ∀ s ∈ Icc 0 σ, (ex ∘ Ψ) ((W .left).run s) = pe (c s) := fun s hs => by
    show pe (c (g _)) = _; rw [g1 s hs]
  have Ψ4 : InjOn (ex ∘ Ψ) β.trace := by
    rw [hβt]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [Ψv a ha, Ψv b hb] at e
    rw [ci ha hb (pe_inj (cn a ha) (cn b hb) e)]
  obtain ⟨μ, hμ⟩ := N47_2Fin.exists_seen Ψ3 Ψ4
  rw [← hE] at hμ
  set E := C.map ex with hEd
  have hEt : E.trace = (fun s => pe (c s)) '' Icc 0 σ := by
    rw [hμ.trace, hβt, image_image]
    exact image_congr fun s hs => Ψv s hs
  have hβs : β.start = (W .left).run 0 := (N60_4Fin.part_start _ _ _)
  have hβf : β.finish = (W .left).run σ := (N60_4Fin.part_finish _ _ _)
  have mσ0 : (0 : ℝ) ∈ Icc 0 σ := ⟨le_rfl, hσ.1.le⟩
  have mσ1 : σ ∈ Icc 0 σ := ⟨hσ.1.le, le_rfl⟩
  have hEf : E.finish = pe (c σ) := by rw [hμ.finish, hβf, Ψv σ mσ1]
  -- the arc of the path
  set A := (x.1.rest v).arc τ with hAd
  obtain ⟨φ, hφ, hφ1⟩ := arc_clk hw hτ0
  have tA : ∀ u ≤ τ, (u : ℝ) / τ ∈ Icc (0 : ℝ) 1 ∧ ((τ : ℝ) * (u / τ)).toNNReal = u := fun u hu =>
    ⟨⟨div_nonneg u.2 hτ'.le, (div_le_one hτ').2 hu⟩, by rw [mul_div_cancel₀ _ hτ'.ne', Real.toNNReal_coe]⟩
  have hAt : ∀ s ∈ Icc 0 σ, ∀ u ≤ τ, radialTip (shiftW x.1.W v) u = Complex.exp (Complex.I * c s) → A.run (φ (u / τ)) = pe (c s) := fun s hs u hu e => by
    rw [hφ1 _ (tA u hu).1, (tA u hu).2]; exact congrArg pt e
  -- the old path
  obtain ⟨χ, hχ⟩ := hg.exists_clock
  have hχ1 : ∀ s ∈ Icc (0 : ℝ) 1, (old p x.1).run (χ s) = dn (gm p x.1 s) := fun s hs => hg.run_old hχ hs
  have hdw : ∀ s ∈ Icc (0 : ℝ) 1, dn (wal W .left s) = (W .left).run s := fun s hs => dn_cu (cl_ne hg hW L (wal_mem s hs))
  have hbk : BackwardsOn (old p x.1) (W .left) := hW.1.2.2.2.2.2.2.1 .left
  have seen : ∀ s ∈ Icc 0 σ, ∃ u ≤ τ, radialTip (shiftW x.1.W v) u = Complex.exp (Complex.I * c s) := fun s hs => by
    obtain ⟨a, ha, e⟩ := hbk.1 (run_mem _ (hσI hs))
    obtain ⟨b, hb, rfl⟩ := hχ.surj ha
    rw [hχ1 b hb, ← hdw s (hσI hs)] at e
    obtain ⟨u, hu, -, e2⟩ := c6 s hs b hb (dn_inj e)
    exact ⟨u, hu, e2⟩
  have memA : ∀ s ∈ Icc 0 σ, pe (c s) ∈ A.trace := fun s hs => by
    obtain ⟨u, hu, e⟩ := seen s hs
    rw [← hAt s hs u hu e]; exact run_mem _ (hφ.maps (tA u hu).1)
  refine ⟨r, C, hr, hκ.simple.2 hβS, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hCt]; rintro _ ⟨s, hs, rfl⟩; exact ⟨c s, ⟨c0 s hs, cε s hs⟩, rfl⟩
  · rw [hκ.start, hβs]; show pt (c (g _)) = _; rw [g1 0 mσ0, c2]; rfl
  · -- the bank
    have b1 : ContinuousOn (fun z => dn (radialCoverInv x.1.W v (value z))) (Ψ '' β.trace) := by
      rw [← hκ.trace]
      refine dn_cont.comp_continuousOn (s1.comp vc ?_)
      rw [hCt]; rintro _ ⟨s, hs, rfl⟩; exact c0 s hs
    rw [hC, N60_4Fin.map_comp Ψ1 b1, ← hr1]
    refine N1_2.map_eq_self (N4_3Rep.hasRep β) fun u hu => ?_
    rw [hβr u hu]
    show dn (radialCoverInv x.1.W v (c (g _))) = _
    rw [g1 _ (mσ u hu), (c4 _ (mσ u hu)).1, hdw _ (hσI (mσ u hu))]
  · rw [hEt]; rintro _ ⟨s, hs, rfl⟩; exact memA s hs
  · -- the order
    rw [hEt]; rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    have mβ : ∀ s ∈ Icc 0 σ, (W .left).run s ∈ β.trace := fun s hs => by rw [hβt]; exact ⟨s, hs, rfl⟩
    have o1 : E.precedes (pe (c s)) (pe (c s')) ↔ s ≤ s' := by
      rw [← Ψv s hs, ← Ψv s' hs', hμ.precedes (mβ s hs) (mβ s' hs')]
      have f1 : ∀ s ∈ Icc 0 σ, β.firstTime {(W .left).run s} = s / σ := fun s hs => by
        have m1 : s / σ ∈ I := ⟨div_nonneg hs.1 hσ.1.le, (div_le_one hσ.1).2 hs.2⟩
        have e := N6_5Fin.first_run hβS m1
        rwa [hβr _ m1, mul_div_cancel₀ _ hσ.1.ne'] at e
      unfold Curve.precedes
      rw [f1 s hs, f1 s' hs', div_le_div_iff_of_pos_right hσ.1]
      exact ⟨fun h => h.2.2, fun h => ⟨mβ s hs, mβ s' hs', h⟩⟩
    have o2 : (W .left).precedes ((W .left).run s) ((W .left).run s') ↔ s ≤ s' := by
      unfold Curve.precedes
      rw [N6_5Fin.first_run hS (hσI hs), N6_5Fin.first_run hS (hσI hs')]
      exact ⟨fun h => h.2.2, fun h => ⟨run_mem _ (hσI hs), run_mem _ (hσI hs'), h⟩⟩
    have mW : ∀ s ∈ Icc 0 σ, (W .left).run s ∈ (W .left).trace := fun s hs => run_mem _ (hσI hs)
    rw [o1, ← o2, hbk.2 _ (mW s hs) _ (mW s' hs')]
    have o3 : (old p x.1).precedes ((W .left).run s') ((W .left).run s) ↔ (old p x.1).firstTime {(W .left).run s'} ≤ (old p x.1).firstTime {(W .left).run s} :=
      ⟨fun h => h.2.2, fun h => ⟨hbk.1 (mW s' hs'), hbk.1 (mW s hs), h⟩⟩
    have o4 : A.precedes (pe (c s')) (pe (c s)) ↔ A.firstTime {pe (c s')} ≤ A.firstTime {pe (c s)} := ⟨fun h => h.2.2, fun h => ⟨memA s' hs', memA s hs, h⟩⟩
    rw [o3, o4, ord hχ.toClk hχ1 (hbk.1 (mW s' hs')) (hbk.1 (mW s hs)), ord hφ hφ1 (memA s' hs') (memA s hs)]
    have cv : ∀ u : ℝ≥0, ((v + u : ℝ≥0) : ℝ) / T p x.1 ≤ 1 ↔ u ≤ τ := fun u => by
      rw [div_le_one hT, NNReal.coe_le_coe]
      nth_rewrite 1 [← hvτ]
      exact add_le_add_iff_left v
    have mv : ∀ u ≤ τ, ((v + u : ℝ≥0) : ℝ) / T p x.1 ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨div_nonneg (v + u).2 hT.le, (cv u).2 hu⟩
    have lv : ∀ u u' : ℝ≥0, ((v + u : ℝ≥0) : ℝ) / T p x.1 ≤ ((v + u' : ℝ≥0) : ℝ) / T p x.1 ↔ u ≤ u' := fun u u' => by
      rw [div_le_div_iff_of_pos_right hT, NNReal.coe_le_coe, add_le_add_iff_left]
    constructor
    · intro H t' ht' e'
      set u' : ℝ≥0 := ((τ : ℝ) * t').toNNReal with hu'
      have k1 : u' ≤ τ := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right hτ'.le ht'.2)
      have k2 := (c5 s hs u' k1 (OnePoint.coe_injective e')).1
      obtain ⟨a, ha, ha', e⟩ := H _ (mv u' k1) (by rw [k2, hdw s (hσI hs)])
      rw [← hdw s' (hσI hs')] at e
      obtain ⟨u, hu, rfl, e2⟩ := c6 s' hs' a ha (dn_inj e)
      refine ⟨_, (tA u hu).1, ?_, by rw [(tA u hu).2]; exact congrArg pt e2⟩
      rw [div_le_iff₀ hτ', mul_comm, ← Real.coe_toNNReal _ (mul_nonneg hτ'.le ht'.1)]
      exact NNReal.coe_le_coe.2 ((lv u u').1 ha')
    · intro H t' ht' e'
      rw [← hdw s (hσI hs)] at e'
      obtain ⟨u', hu', rfl, e2⟩ := c6 s hs t' ht' (dn_inj e')
      obtain ⟨a, ha, ha', e⟩ := H _ (tA u' hu').1 (by rw [(tA u' hu').2]; exact congrArg pt e2)
      set u : ℝ≥0 := ((τ : ℝ) * a).toNNReal with hu
      have k1 : u ≤ τ := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right hτ'.le ha.2)
      refine ⟨_, mv u k1, (lv u u').2 ?_, by rw [(c5 s' hs' u k1 (OnePoint.coe_injective e)).1, hdw s' (hσI hs')]⟩
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      rw [mul_comm]; exact (le_div_iff₀ hτ').1 ha'
  · -- the pocket on the left
    obtain ⟨U, u1, u2, u3, u4, u5⟩ := left_of h hw hW hα (hα ▸ hup)
    rw [hEt]
    rintro _ ⟨⟨s, hs, rfl⟩, w, hw', e⟩
    have h1 : 0 < (c s).im := exp_D.1 (OnePoint.coe_injective e ▸ hw')
    exact ⟨U, u1, u2, u3, u4 s (hσI hs) _ h1 (c4 s hs).1, u5⟩
  · -- the points in the disc
    rw [hEt]; rintro _ ⟨s, hs, rfl⟩
    have h1 : ContinuousWithinAt (fun s => pe (c s)) (Ioc 0 σ) s := (pe_cont.comp_continuousOn c1 s hs).mono Ioc_subset_Icc_self
    refine h1.mem_closure (by rw [closure_Ioc hσ.1.ne]; exact hs) fun a ha => ⟨⟨a, Ioc_subset_Icc_self ha, rfl⟩, _, exp_D.2 (c3 a ha), rfl⟩
  · -- the end of the path
    rw [hEf]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, eb⟩ := hφ.surj (N4_1.firstTime_mem A {pe (c σ)})
    obtain ⟨d, hd, hbd, ed⟩ : ∃ d ∈ Icc (0 : ℝ) 1, b ≤ d ∧ φ d = a := by
      obtain ⟨d, hd, ed⟩ := hφ.surj (⟨(N4_1.firstTime_mem A {pe (c σ)}).1.trans ha.1, ha.2⟩ : a ∈ Icc (0 : ℝ) 1)
      rcases le_total b d with h1 | h1
      · exact ⟨d, hd, h1, ed⟩
      · exact ⟨b, hb, le_rfl, le_antisymm (by rw [eb]; exact ha.1) (ed ▸ hφ.mono hd hb h1)⟩
    have e1 : A.run (φ b) = pe (c σ) := by rw [eb]; exact N47_2Fin.first_run (memA σ mσ1)
    rw [hφ1 b hb] at e1
    have k1 : ((τ : ℝ) * b).toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right hτ'.le hb.2)
    have k2 : ((τ : ℝ) * d).toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right hτ'.le hd.2)
    have k3 := (c5 σ mσ1 _ k1 (OnePoint.coe_injective e1)).2 _ ⟨Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hbd hτ'.le), k2⟩
    rw [← ed, hφ1 d hd]
    set u := ((τ : ℝ) * d).toNNReal
    have eΓ : Complex.exp (Complex.I * radialCoverTip (shiftW x.1.W v) u) = radialTip (shiftW x.1.W v) u := N64_1Fin.exp_path hA' u
    refine ⟨_, ⟨radialCoverTip (shiftW x.1.W v) u, ⟨?_, k3.trans_le (min_le_left _ _)⟩, rfl⟩, congrArg pt eΓ⟩
    have h1 := N49_3Fin.norm_tip hA' u
    rw [← eΓ, Complex.norm_exp, Real.exp_le_one_iff] at h1
    simpa using h1

end IGBlueprint.Lib.N72_7Fin.Abo
