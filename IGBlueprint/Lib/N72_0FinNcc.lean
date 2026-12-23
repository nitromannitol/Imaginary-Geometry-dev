import IGBlueprint.Lib.N72_0FinNcb
import IGBlueprint.Lib.N72_0FinJri
import IGBlueprint.Lib.N72_0FinJrn

/-!
# Node 72.0: no cut time for `8 ≤ K`, after the marks are swallowed

`null_rat`: at each rational time the next piece of the driver is off a fixed null set. `late_meet`: if all gaps are open after `T`, then the past and the
future of the tip meet near each time after `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Ncu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N72_0Fin.Loj
open IGBlueprint.Lib.N40_2Rep (tw)

variable {b C K : ℝ} {a : CircleWord}

theorem null_rat (hq : 0 < K) (b : ℝ) (N : ℕ → ℚ → ℚ → Set (ℚ≥0 → ℝ)) (hNm : ∀ n R x, MeasurableSet (N n R x))
    (hN : ∀ (n : ℕ) (R x : ℚ), (x : ℝ) ∈ Icc (0 : ℝ) 1 → ((st n : ℝ≥0) : ℝ) < (R : ℝ) ^ 2 / 256 → ∀ (U : CircleWord) (C : ℝ), Fit (tw (-U.w) U) x R →
      ∀ᵐ y ∂diskK K b C U, Pc (st n) (R / 8) y.1 ∉ N n R x) (ha : a.legal) (C : ℝ) :
    ∀ᵐ y ∂diskK K b C a, ∀ (s : ℚ≥0) (n : ℕ) (R x : ℚ), (x : ℝ) ∈ Icc (0 : ℝ) 1 → ((st n : ℝ≥0) : ℝ) < (R : ℝ) ^ 2 / 256 →
      Fit (tw (-(y.1.W s)) (y.1.atCut a s)) x R → Pc (st n) (R / 8) (y.1.rest s) ∉ N n R x := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  have hL := N35_2Fin.diskK_spec K b C hq
  obtain ⟨K₀, hK₀, hK⟩ := exists_fibre hL.1
  have hpr : IsProbabilityMeasure (diskK K b C a) := hL.1.2 a ha.1
  have hR : ∀ᵐ x ∂diskK K b C a, Rg K (b / √K) a ε a x.1 := ae_pair (hL.2 a ha.1).1.1 (ae_rg (μ := b / √K) hq hε hcl)
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun R => ae_all_iff.2 fun x => ?_
  by_cases hx : (x : ℝ) ∈ Icc (0 : ℝ) 1
  swap
  · exact ae_of_all _ fun _ h => absurd h hx
  by_cases hδ : ((st n : ℝ≥0) : ℝ) < (R : ℝ) ^ 2 / 256
  swap
  · exact ae_of_all _ fun _ _ h => absurd h hδ
  have hG := givenL_disk hL ha.1 hK (hR.mono fun _ h => h.gp) (s : ℝ≥0)
  let S : Set (RadialCode × DiskPair) := {p | Pc (st n) (R / 8) p.2.1 ∉ N n R x}
  have hS : MeasurableSet S := (((meas_Pc _ _).comp measurable_snd.fst) (hNm n R x)).compl
  let κ' : Kernel RadialCode DiskPair := K₀.comap (wd a s) (measurable_wd a s)
  have hE : MeasurableSet {z | κ' z (Prod.mk z ⁻¹' Sᶜ) = 0} := (Kernel.measurable_kernel_prodMk_left hS.compl) (measurableSet_singleton 0)
  set E : Set RadialCode := {z | κ' z (Prod.mk z ⁻¹' Sᶜ) = 0} with hEd
  have hS' : MeasurableSet {p : RadialCode × DiskPair | p.1 ∈ E → p ∈ S} := by
    have : {p : RadialCode × DiskPair | p.1 ∈ E → p ∈ S} = (Prod.fst ⁻¹' E)ᶜ ∪ S := by ext p; simp [imp_iff_not_or]
    rw [this]; exact (measurable_fst hE).compl.union hS
  have h2 : ∀ᵐ p ∂((diskK K b C a).map fun x => cod s x.1) ⊗ₘ κ', p.1 ∈ E → p ∈ S := by
    refine (Measure.ae_compProd_iff hS').2 (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ E
    · have : ∀ᵐ y ∂κ' z, (z, y) ∈ S := hz
      filter_upwards [this] with y hy _ using hy
    · exact ae_of_all _ fun _ h => absurd h hz
  rw [← hG.map_eq] at h2
  filter_upwards [ae_of_ae_map (hG.mF.prodMk hG.mG) h2, hR] with y h3 h4 _ _ hF
  have e1 : wd a s (cod s y.1) = y.1.atCut a s := wd_cod h4.gp.cset h4.gp.life _ _
  have h5 : cod s y.1 ∈ E := by
    have h6 : ∀ᵐ v ∂κ' (cod s y.1), (cod s y.1, v) ∈ S := by
      show ∀ᵐ v ∂K₀ (wd a s (cod s y.1)), _
      rw [e1, hK _ (h4.gp.atCut_ordered s)]
      exact hN n R x hx hδ (y.1.atCut a s) C hF
    exact h6
  have h6 : Pc (st n) (R / 8) (Rm (a.strength K) (chi K) b s y).1 ∉ N n R x := h3 h5
  rw [Rm_eq _ _ _ _ h4.gp.cset] at h6
  exact h6

/-- **No cut time after the marks are swallowed.** -/
theorem late_meet (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) (ha : a.legal) (b C : ℝ) : ∀ᵐ y ∂diskK K b C a, ∀ T : ℝ≥0,
    (∀ t ≥ T, ∀ i, y.1.gap a i t ∈ Ioo 0 (2 * π)) → ∀ s v, T < s → s < v → ∃ u < s, ∃ w ∈ Ioc s v, y.1.tip u = y.1.tip w := by
  have hq : 0 < K := by linarith
  have h0 : ∀ (n : ℕ) (R x : ℚ), ∃ N : Set (ℚ≥0 → ℝ), MeasurableSet N ∧ ((x : ℝ) ∈ Icc (0 : ℝ) 1 → ((st n : ℝ≥0) : ℝ) < (R : ℝ) ^ 2 / 256 →
      ((∃ V, Fit V x R) → ∀ p ∉ N, Gd (st n) (R / 8) p) ∧ ∀ (U : CircleWord) (C : ℝ), Fit (tw (-U.w) U) x R → ∀ᵐ y ∂diskK K b C U, Pc (st n) (R / 8) y.1 ∉ N) := by
    intro n R x
    by_cases h : (x : ℝ) ∈ Icc (0 : ℝ) 1 ∧ ((st n : ℝ≥0) : ℝ) < (R : ℝ) ^ 2 / 256
    · obtain ⟨N, h1, h2, h3⟩ := one_null h44 hK h.1 h.2 b
      exact ⟨N, h1, fun _ _ => ⟨h2, h3⟩⟩
    · exact ⟨∅, .empty, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose N hNm hN using h0
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  have h1 : (diskK K b C a).map Prod.fst = radial K (b / √K) a := ((N35_2Fin.diskK_spec K b C hq).2 a ha.1).1.1
  have h2 := Vis.all_gen (μ := b / √K) hq ha
  rw [← h1] at h2
  have hR : ∀ᵐ x ∂diskK K b C a, Rg K (b / √K) a ε a x.1 := ae_pair h1 (ae_rg (μ := b / √K) hq hε hcl)
  filter_upwards [null_rat hq b N hNm (fun n R x hx hδ => (hN n R x hx hδ).2) ha C, ae_of_ae_map measurable_fst.aemeasurable h2, hR] with y y1 hA y3 T hT s v hTs hsv
  -- a room for the gaps at the time `s`
  have hgc := Ltc.gap_cont (a := a) y3.gp.cset
  obtain ⟨R, hR0, hR8, hRg⟩ : ∃ R : ℚ, (0:ℝ) < R ∧ 8 * (R:ℝ) < 1 ∧ ∀ i, y.1.gap a i s ∈ Ioo (10 * (R:ℝ)) (2 * π - 10 * R) := by
    have h3 : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 8 * ρ < 1 ∧ ∀ i, y.1.gap a i s ∈ Ioo (10 * ρ) (2 * π - 10 * ρ) := by
      refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ (eventually_all.2 fun i => ?_))
      · exact ((continuous_const.mul continuous_id).tendsto' (0:ℝ) 0 (by simp)).eventually_lt_const one_pos
      · have h4 := hT s hTs.le i
        refine Filter.Eventually.and ?_ ?_
        · exact ((continuous_const.mul continuous_id).tendsto' (0:ℝ) 0 (by simp)).eventually_lt_const h4.1
        · exact ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto' (0:ℝ) (2 * π) (by simp)).eventually_const_lt h4.2
    obtain ⟨u, hu, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h3
    obtain ⟨R, h5, h6⟩ := exists_rat_btwn (show (0:ℝ) < u from hu)
    exact ⟨R, h5, h4 ⟨h5, h6⟩⟩
  have hev : ∀ᶠ u in 𝓝 s, ∀ i, y.1.gap a i u ∈ Ioo (10 * (R:ℝ)) (2 * π - 10 * R) :=
    eventually_all.2 fun i => (hgc i).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hRg i))
  obtain ⟨n, hn1, hn2⟩ := ((small_osc' hA.cont s (c := R / 8) (by positivity)).and
    (tendsto_st.eventually (gt_mem_nhds (show (0:ℝ) < (R:ℝ) ^ 2 / 256 by positivity)))).exists
  have hst : (0 : ℝ≥0) < st n := by
    have : (0:ℝ) < ((st n : ℝ≥0) : ℝ) := by rw [st_cast]; positivity
    exact_mod_cast this
  -- a rational time just before `s`
  have hs0 : 0 < s := (zero_le (a := T)).trans_lt hTs
  obtain ⟨l, hl, hls⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hs0).1 (nhdsWithin_le_nhds (s := Iic s) hev)
  obtain ⟨u₀, hu1, hu2⟩ : ∃ u₀ : ℚ≥0, max l (s - st n) < (u₀ : ℝ≥0) ∧ (u₀ : ℝ≥0) < s := by
    have h5 : max l (s - st n) < s := max_lt hl (tsub_lt_self hs0 hst)
    obtain ⟨_, ⟨q, rfl⟩, h6⟩ := dense_nnrat.exists_between h5
    exact ⟨q, h6.1, h6.2⟩
  have hu3 : s - u₀ < st n := by
    have := (le_max_right _ _).trans_lt hu1
    rw [tsub_lt_iff_left hu2.le]
    exact lt_add_of_tsub_lt_right this
  have hgu := hls ⟨(le_max_left _ _).trans_lt hu1, hu2.le⟩
  have hfin : (range fun i : (tw (-(y.1.W u₀)) (y.1.atCut a u₀)).Idx => cis ((tw (-(y.1.W u₀)) (y.1.atCut a u₀)).v i)).Finite := finite_range _
  obtain ⟨x, hx, hxS⟩ := exists_pole hfin
  have hF := fit_at hε y3 (s := u₀) hR0 hR8 (fun i => Ioo_subset_Icc_self (hgu i)) hxS
  have h7 := y1 u₀ n R x hx hn2 hF
  have hA' : AllGen (y.1.rest u₀).W := N28_1Fin.allGen_shift hA u₀
  have hosc : y.1.rest u₀ ∈ OscS (st n) (R / 8) := (osc_iff hA'.cont _ _).2 fun u hu => by
    show |y.1.W (u₀ + u) - y.1.W (u₀ + 0)| ≤ _
    rw [add_zero]; exact hn1 _ hu2.le u hu
  have h8 := (hN n R x hx hn2).1 ⟨_, hF⟩ _ h7 _ hA' hosc rfl
  obtain ⟨c, hc, d, hd, e⟩ := h8 (s - u₀) (min (v - u₀) (st n)) (tsub_pos_of_lt hu2) (lt_min (tsub_lt_tsub_right_of_le hu2.le hsv) hu3) (min_le_right _ _)
  have ht : ∀ t, y.1.tip (u₀ + t) = radialInv y.1.W u₀ (radialTip (y.1.rest u₀).W t) := fun t =>
    RadSew.radialTip_add hA.cont (hA.gen0 u₀).1 (hA'.gen0 t).1
  have k1 : u₀ + (s - u₀) = s := add_tsub_cancel_of_le hu2.le
  have k2 : u₀ + (v - u₀) = v := add_tsub_cancel_of_le (hu2.trans hsv).le
  refine ⟨u₀ + c, ?_, u₀ + d, ⟨?_, ?_⟩, by rw [ht, ht, e]⟩
  · rw [← k1]; exact (add_lt_add_iff_left _).2 hc
  · rw [← k1]; exact (add_lt_add_iff_left _).2 hd.1
  · rw [← k2]; exact add_le_add_right (hd.2.trans (min_le_left _ _)) _

end IGBlueprint.Lib.N72_0Fin.Ncu
