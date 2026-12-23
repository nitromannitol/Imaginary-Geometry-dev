import IGBlueprint.Lib.N37_4FinBnkOrbH
import IGBlueprint.Lib.N37_4FinGrpSh
import IGBlueprint.Lib.N21_2FinMeas
import IGBlueprint.Lib.N28_1FinPolar

/-!
# Node 37.4: `OrbitStep`

`orbitStep`: if the radial path misses each compact set which does not separate, then for almost every plane field with a free position at a
rational time some shift of the field with support off the past makes the later ray miss the window.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N40_2Rep (Choice choice_jointDisk redD)
open IGBlueprint.Lib.N22_1Fin (SamePast slide dirFld lift map_slide measurable_slide hits)
open IGBlueprint.Lib.N28_4Fin (cw compact_cw dcenter drad)

variable {p : Seed} {G : CircleWord → DiskField → Radial} {F : WPField p.r → PlaneRay} {V : Window} {s : ℝ}

/-! ### Measurability -/

theorem disc_iff (j : ℕ × ℕ) (O : Set ℂ) : (disc j : Set ℂ) ⊆ O ↔ ∀ n : ℕ, Metric.closedBall (dcenter j) (drad j * (1 - 1 / ((n : ℝ) + 2))) ⊆ O := by
  have hr : 0 < drad j := by unfold drad; positivity
  have h1 (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) := by positivity
  constructor
  · intro h n
    refine (Metric.closedBall_subset_ball ?_).trans h
    nlinarith [h1 n]
  · intro h z hz
    have hz' : dist z (dcenter j) < drad j := hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 1 - dist z (dcenter j) / drad j by rw [sub_pos, div_lt_one hr]; exact hz')
    refine h n (Metric.mem_closedBall.2 ?_)
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h3 : dist z (dcenter j) / drad j ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
    rw [div_le_iff₀ hr] at h3
    linarith

theorem measurableSet_ixIn {Ω : Type} [MeasurableSpace Ω] {R : Ω → PlaneRay} (hR : Measurable R) (hg : ∀ ω, (R ω).generated) (s : ℝ)
    (c : Ix →₀ ℤ) : MeasurableSet {ω | c ∈ ixIn ((R ω).exterior s)} := by
  have : {ω | c ∈ ixIn ((R ω).exterior s)} = ⋂ j ∈ c.support, ⋂ n : ℕ,
      {ω | Metric.closedBall (dcenter j.1) (drad j.1 * (1 - 1 / ((n : ℝ) + 2))) ⊆ (R ω).exterior s} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    exact forall₂_congr fun j _ => disc_iff j.1 _
  rw [this]
  refine Finset.measurableSet_biInter _ fun j _ => MeasurableSet.iInter fun n => N21_2Fin.measurableSet_ball_exterior hR hg s _ ?_
  have hr : 0 < drad j.1 := by unfold drad; positivity
  have h2 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  exact mul_pos hr (by linarith)

/-- The good rays which miss the closed window after the time `s`. -/
def MissR (s : ℝ) (V : Window) : Set PlaneRay := {e | e ∈ N22_1Fin.Good ∧ ∀ t ≥ s, e.η t ∉ closure (points V)}

theorem measurableSet_missR (s : ℝ) (V : Window) : MeasurableSet (MissR s V) := by
  have : MissR s V = N22_1Fin.Good ∩ ⋂ n : ℕ, (N22_1Fin.Good ∩ hits (closure (points V)) s (s + n))ᶜ := by
    ext e
    simp only [MissR, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, not_and]
    refine and_congr_right fun hg => ⟨fun h n _ ⟨t, ht, hm⟩ => h t ht.1 hm, fun h t ht hm => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (t - s)
    exact h n hg ⟨t, ⟨ht, by linarith⟩, hm⟩
  rw [this]
  exact N22_1Fin.measurableSet_good.inter (MeasurableSet.iInter fun n => (N22_1Fin.measurableSet_good_hits isClosed_closure _ _).compl)

/-- **The orbit is a Borel set** up to a null set. -/
theorem exists_reach_set (hr : 0 < p.r) (hF : Measurable F) {W : Set (WPField p.r)} (hW : MeasurableSet W) (hne : W.Nonempty)
    (h1 : ∀ y ∈ W, (F y).generated) (h2 : ∀ y ∈ W, ∀ c : Ix →₀ ℤ, F (slide (dirFld ⊤ (sm c) 1) y) ∈ N22_1Fin.Good) (s : ℝ) (V : Window) :
    ∃ B : Set (WPField p.r), MeasurableSet B ∧ ∀ y ∈ W, y ∈ B ↔ Reach F s V y := by
  classical
  obtain ⟨y₀, hy₀⟩ := hne
  let R : WPField p.r → PlaneRay := fun y => if y ∈ W then F y else F y₀
  have hR : Measurable R := Measurable.ite hW hF measurable_const
  have hRg : ∀ y, (R y).generated := fun y => by
    by_cases h : y ∈ W
    · rw [show R y = F y from ite_eq_left h]; exact h1 y h
    · rw [show R y = F y₀ from ite_eq_right h]; exact h1 y₀ hy₀
  refine ⟨⋃ c : Ix →₀ ℤ, {y | c ∈ ixIn ((R y).exterior s)} ∩ (fun y => F (slide (dirFld ⊤ (sm c) 1) y)) ⁻¹' MissR s V,
    MeasurableSet.iUnion fun c => (measurableSet_ixIn hR hRg s c).inter ((hF.comp (measurable_slide hr _)) (measurableSet_missR s V)), fun y hy => ?_⟩
  have h3 : R y = F y := ite_eq_left hy
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage, h3]
  exact exists_congr fun c => and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨h2 y hy c, h⟩⟩

/-! ### The facts which hold almost surely -/

theorem gdF_ae (hp : p.good) (hk : flowing p.q) (hF : PlaneVersion p F) (hG : Choice p G) {E : Set DiskField} (mE : MeasurableSet E)
    (hE : ∀ᵐ g ∂gffLaw dWin fun _ => (0 : ℝ), g ∈ E) (s : ℝ) : ∀ᵐ y ∂wpField p.r, GdF p G F E s y := by
  have hr := N21_2.seed_r_pos hp
  have hm : Measurable fun y : WPField p.r => (F y, y) := hF.1.prodMk measurable_id
  have h1 : ∀ᵐ x ∂entrance p, N28_1Fin.GoodPlane x.1 ∧ x.1.X s ∈ Ioo 0 (2 * π) := by
    have h2 := (N28_1Fin.ae_goodPlane hp hk.2).and (N28_1Fin.ae_interior hp.1 hp.2 (N24_5.planeLaw_rayLaw hp) s)
    rw [← N24_5.Closed.map_fst_entrance hp] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  have h3 := (h1.and (N29_7Fin.ae_ray_entrance hp hk.2)).and (exists_ent_lift hp hk.2 hG mE hE s)
  rw [← N28_4Fin.graph_entrance hp hF] at h3
  have h4 := ae_of_ae_map hm.aemeasurable h3
  have h5 : ∀ᵐ y ∂wpField p.r, ∀ c : Ix →₀ ℤ, _ := ae_all_iff.2 fun c => by
    have hac : (wpField p.r).map (slide (dirFld ⊤ (sm c) 1)) ≪ wpField p.r := by
      rw [map_slide hr (sm c) 1]; exact withDensity_absolutelyContinuous _ _
    exact (ae_of_ae_map (measurable_slide hr _).aemeasurable (hac.ae_le h4)).and (plane_shift hp hk.2 hF (sm c))
  filter_upwards [h4, h5] with y k1 k2
  exact ⟨k1.1.1.1, k1.1.2.1, k1.1.1.2, fun c => ⟨(k2 c).1.1.2.1, (k2 c).1.1.1.1.gen, fun T hT => (k2 c).2.2.2 T (Or.inl hT), (k2 c).1.2⟩⟩

/-! ### The assembly -/

/-- A free position outside the closed window. -/
def CondF (e : PlaneRay) (s : ℝ) (V : Window) : Prop := e.η s ∉ closure (points V) ∧ Free e s V

theorem CondF.same {e e' : PlaneRay} (h : CondF e s V) (hs : SamePast e e' s) : CondF e' s V := by
  obtain ⟨h1, γ, g1, g2, g3, g4⟩ := h
  have h2 := hs.η (mem_Iic.2 le_rfl)
  exact ⟨by rw [← h2]; exact h1, γ, g1, by rw [g2, h2], g3, by rw [← hs.trace le_rfl]; exact g4⟩

theorem orbA_same (F : WPField p.r → PlaneRay) (s : ℝ) (h : PlaneField) :
    SamePast (lift 0 s (F (reduceField p.r h))) (orbA F s h) s := SamePast.absolute _ _

/-- **The orbit reaches the free side** for almost every field. -/
theorem reach_ae (hR : RadialMiss) (hp : p.good) (hk : flowing p.q) (hF : PlaneVersion p F) (hV : Bornology.IsBounded (points V)) (s : ℝ) :
    ∀ᵐ y ∂wpField p.r, CondF (F y) s V → Reach F s V y := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨G, hG⟩ : ∃ G, Choice p G := ⟨_, choice_jointDisk hk.1⟩
  obtain ⟨E, mE, hEa, hE⟩ := exists_bnk_set hp
  have hgd := gdF_ae hp hk hF hG mE hEa s
  obtain ⟨W, hW, hWa, hWg⟩ := OnGood.exists_good hgd
  have hpw := (N22_1Fin.isWPField_wpField hr).1
  obtain ⟨B, hB, hBr⟩ := exists_reach_set hr hF.1 hW hWa.exists (fun y hy => (hWg y hy).plane.gen)
    (fun y hy c => ((hWg y hy).sh c).1.full.st.1) s V
  have hred := N21_2.measurable_reduce p.r
  have hprob : IsProbabilityMeasure (orbP p) := (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hr).aemeasurable).2 inferInstance
  obtain ⟨ν, hν, ha, hνl, hx⟩ := exists_fib hp hk.2 hF hG s
  have hWP : ∀ᵐ h ∂orbP p, reduceField p.r h ∈ W := by
    rw [← orbP_reduce hp] at hWa
    exact ae_of_ae_map hred.aemeasurable hWa
  let B' : Set PlaneField := reduceField p.r ⁻¹' B
  have hB' : MeasurableSet B' := hred hB
  let N₀ : Set PlaneRay := {x | ν x B'ᶜ = 0}
  have hN₀ : MeasurableSet N₀ := (ν.measurable_coe hB'.compl) (measurableSet_singleton 0)
  -- the stopped rays with a free position
  have a1 : ∀ᵐ x ∂(orbP p).map (orbA F s), CondF x s V → x ∈ N₀ := by
    filter_upwards [hx, N31_1Fin.ae_ker ha hνl hWP] with x ⟨b1, b2⟩ b3 hc
    obtain ⟨h₀, c1, c2⟩ := (b1.and b3).exists
    have c3 : CondF (F (reduceField p.r h₀)) s V := by
      have h1 : CondF (lift 0 s (F (reduceField p.r h₀))) s V := (c1 ▸ hc : CondF (orbA F s h₀) s V).same (orbA_same F s h₀).symm
      exact h1
    have c4 : (x.record p.ρ s).2.2 = ((F (reduceField p.r h₀)).record p.ρ s).2.2 := by
      rw [← c1]; exact congrArg (·.2.2) (lift_record _)
    rw [c4] at b2
    have c5 := orb_fib hR hp hk hG mE hEa hE hV (hWg _ c2) c3.1 c3.2 b2 (by
      filter_upwards [b1, b3] with h d1 d2 using ⟨hWg _ d2, d1.trans c1.symm⟩)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [c5, b3] with h d1 d2 d3
    exact d3 ((hBr _ d2).2 d1)
  have a2 : ∀ᵐ h ∂orbP p, orbA F s h ∈ N₀ → h ∈ B' := by
    have h1 : ∀ᵐ x ∂(orbP p).map (orbA F s) ⊗ₘ ν, x.1 ∈ N₀ → x.2 ∈ B' := by
      have hm : MeasurableSet {x : PlaneRay × PlaneField | x.1 ∈ N₀ → x.2 ∈ B'} := by
        have : {x : PlaneRay × PlaneField | x.1 ∈ N₀ → x.2 ∈ B'} = (Prod.fst ⁻¹' N₀)ᶜ ∪ Prod.snd ⁻¹' B' := by
          ext x; exact imp_iff_not_or
        rw [this]; exact (measurable_fst hN₀).compl.union (measurable_snd hB')
      refine Measure.ae_compProd_of_ae_ae hm (ae_of_all _ fun x => ?_)
      by_cases h : x ∈ N₀
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (show ν x B'ᶜ = 0 from h)] with z hz _ using not_not.1 hz
      · exact ae_of_all _ fun z hz => absurd hz h
    rw [← hνl] at h1
    exact ae_of_ae_map (ha.prodMk aemeasurable_id) h1
  have a3 : ∀ᵐ h ∂orbP p, CondF (F (reduceField p.r h)) s V → Reach F s V (reduceField p.r h) := by
    filter_upwards [ae_of_ae_map ha a1, a2, hWP] with h b1 b2 b3 hc
    have h1 : CondF (lift 0 s (F (reduceField p.r h))) s V := hc
    exact (hBr _ b3).1 (b2 (b1 (h1.same (orbA_same F s h))))
  filter_upwards [ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable a3] with y hy
  rwa [N21_2.reduce_rep hr] at hy

/-- **Node 37.4, `OrbitStep`.** -/
theorem orbitStep : OrbitStep := by
  intro hR p F hp hk hF s i
  have hr := N21_2.seed_r_pos hp
  have h1 : ∀ᵐ y ∂wpField p.r, ∀ c : Ix →₀ ℤ, _ := ae_all_iff.2 fun c => plane_shift hp hk.2 hF (sm c)
  filter_upwards [reach_ae hR hp hk hF ((compact_cw i).isBounded.subset subset_closure) s, h1] with y h2 h3 h4 h5
  obtain ⟨c, hc, h6⟩ := h2 ⟨h4, h5⟩
  refine ⟨c, hc, (h3 c).2.2 s (Or.inl ((ixIn_supp hc).trans
    (N21_3.exterior_subset_outside (N21_2Fin.rd (fun T => ((h3 c).1.full.can.2 T).1) s)))), fun t ht => h6 t ht.le⟩

end IGBlueprint.Lib.N37_4Fin
