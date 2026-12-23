import IGBlueprint.SectorGaps
import IGBlueprint.Laws
import IGBlueprint.Lib.N34_3_WallsOfCode
import IGBlueprint.Lib.N27_4ClearTransfer
import IGBlueprint.Lib.N28_4FinFld
import IGBlueprint.Lib.N22_1FinCore
import IGBlueprint.Lib.N40_3FinWall
/-!
Node 46.1, the law of the walls of the grounded field.  Walls are compared through their values at
the rationals, which determine them on the measurable set of continuous walls.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

variable {K : ℝ} {p : Seed}

/-- The rational values of a pair of walls. -/
def wallCode (d : Walls) : (ℕ → N34_3.Vals) × (ℕ → N34_3.Vals) :=
  (N34_3.rayVals d.1, N34_3.rayVals d.2)

/-- The walls all of whose stopped lifts are continuous. -/
def goodWalls : Set Walls := {d | ∀ n, d.1 n ∈ N24_5.Good ∧ d.2 n ∈ N24_5.Good}

theorem measurable_wallCode : Measurable wallCode :=
  (N34_3.measurable_rayVals.comp measurable_fst).prodMk
    (N34_3.measurable_rayVals.comp measurable_snd)

theorem measurableSet_goodWalls : MeasurableSet goodWalls := by
  have h : goodWalls = ⋂ n, (fun d : Walls => d.1 n) ⁻¹' N24_5.Good ∩
      (fun d : Walls => d.2 n) ⁻¹' N24_5.Good := by
    ext d; simp [goodWalls]
  rw [h]
  exact MeasurableSet.iInter fun n =>
    (((measurable_pi_apply n).comp measurable_fst) N24_5.measurableSet_good).inter
      (((measurable_pi_apply n).comp measurable_snd) N24_5.measurableSet_good)

theorem wallCode_injOn : InjOn wallCode goodWalls := by
  intro d hd e he h
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
  · have h1 : N34_3.valsOf (d.1 n) = N34_3.valsOf (e.1 n) := congrFun (congrArg Prod.fst h) n
    rw [← N34_3.rayOfVals_valsOf (hd n).1, h1, N34_3.rayOfVals_valsOf (he n).1]
  · have h1 : N34_3.valsOf (d.2 n) = N34_3.valsOf (e.2 n) := congrFun (congrArg Prod.snd h) n
    rw [← N34_3.rayOfVals_valsOf (hd n).2, h1, N34_3.rayOfVals_valsOf (he n).2]

theorem good_seq {e : PlaneRay} (he : e ∈ N24_5.Good) (j : ℤ) (n : ℕ) :
    (e.addIndex j).sequence n ∈ N24_5.Good :=
  ⟨(he.1.add continuous_const).comp (continuous_const.min continuous_id),
    he.2.1.comp (continuous_const.min continuous_id),
    he.2.2.comp (continuous_const.min continuous_id)⟩

/-- A multiple of the period is not seen by the reduced field. -/
theorem reduce_ground (x : WPField p.r) (m : ℤ) (c : ℝ) :
    reduceField p.r (shift (shift x.rep (m * p.r)) c) = reduceField p.r (shift x.rep c) := by
  rw [N25_2Pin.shift_shift, add_comm, ← N25_2Pin.shift_shift, reduce_shift_int]

theorem reduce_sectorField (hp : p.sector K) (x : WPField p.r) :
    reduceField p.r (sectorField p x) = x := by
  have h : sectorField p x
      = shift x.rep ((lowerWall p x.rep).sequence.groundIndex * p.r) := rfl
  rw [h, reduce_shift_int]
  exact N21_2.reduce_rep (N21_2.seed_r_pos hp.2.2.1) x

/-- The walls of the grounded field are a.s. continuous. -/
theorem ae_good_walls (hp : p.sector K) :
    ∀ᵐ x ∂wpField p.r, sectorWalls p (sectorField p x) ∈ goodWalls := by
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  have hΦ := N40_2Rep.planeVersion_spec hg hk
  have hm : ∀ᵐ y ∂entrance p, y.1 ∈ N24_5.Good := by
    filter_upwards [N22_1Fin.ae_entrance_starts hg (N24_5.Closed.map_fst_entrance hg)] with y hy
    have h := N20_0.continuous_of_generated hy.2.1
    exact ⟨h.1, h.2, hy.2.2.1⟩
  have key : ∀ α : ℝ, ∀ᵐ x ∂wpField p.r,
      planeVersion p (reduceField p.r (shift x.rep (α * p.σ))) ∈ N24_5.Good := by
    intro α
    have h : ∀ᵐ h ∂plaw p, con (planeVersion p) α h ∈ N24_5.Good :=
      ae_read hg hΦ 0 _ (Q := fun y => y.1 ∈ N24_5.Good) hm
    filter_upwards [N40_3Fin.of_plaw hg h] with x hx
    rwa [show con (planeVersion p) α x.rep
        = planeVersion p (reduceField p.r (shift x.rep (α * p.σ))) from
      congrArg (planeVersion p) (show nf p.r 0 (α * p.σ) x.rep
          = reduceField p.r (shift x.rep (α * p.σ)) from
        congrArg (reduceField p.r) (N29_1.moveField_plane_zero _ _))] at hx
  have ray : ∀ (x : WPField p.r) (α : ℝ),
      planeVersion p (reduceField p.r (shift x.rep (α * p.σ))) ∈ N24_5.Good →
      ∀ n, (originRay p α (sectorField p x)).sequence n ∈ N24_5.Good := by
    intro x α h n
    have hred : reduceField p.r (shift (sectorField p x) (α * p.σ))
        = reduceField p.r (shift x.rep (α * p.σ)) :=
      reduce_ground x (lowerWall p x.rep).sequence.groundIndex (α * p.σ)
    unfold originRay
    dsimp only
    rw [hred]
    exact good_seq h _ n
  filter_upwards [key (π/2), key (3*π/2)] with x h1 h2
  exact fun n => ⟨ray x _ h1 n, ray x _ h2 n⟩

/-- The image law of an almost sure property, over reduced fields. -/
theorem ae_map_wp (hp : p.good) {C : Type} [MeasurableSpace C] [StandardBorelSpace C]
    {f : WPField p.r → C} (hf : AEMeasurable f (wpField p.r)) {q : C → Prop}
    (h : ∀ᵐ x ∂wpField p.r, q (f x)) : ∀ᵐ y ∂(wpField p.r).map f, q y := by
  haveI : IsProbabilityMeasure (wpField p.r) := (N21_2.wpField_isWP p hp).1
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hr := N21_2.seed_r_pos hp
  have hrep : Measurable (fun x : WPField p.r => x.rep) := N21_2.measurable_rep hr
  have hred : Measurable (reduceField (U := ⊤) p.r) := N22_1Fin.measurable_reduceField p.r
  set μ := (wpField p.r).map (fun x => x.rep) with hμ
  have hback : μ.map (reduceField p.r) = wpField p.r := by
    have hid : (reduceField (U := ⊤) p.r) ∘ (fun x : WPField p.r => x.rep) = id :=
      funext fun x => N21_2.reduce_rep hr x
    rw [hμ, Measure.map_map hred hrep, hid, Measure.map_id]
  have hf0 : AEMeasurable f (μ.map (reduceField p.r)) := by rwa [hback]
  have hf' : AEMeasurable (f ∘ reduceField p.r) μ := hf0.comp_measurable hred
  have h' : ∀ᵐ g ∂μ, q (f (reduceField p.r g)) := by
    obtain ⟨N, hN0, hNm, hNz⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    have hz : μ (reduceField p.r ⁻¹' N) = 0 := by
      rw [← Measure.map_apply hred hNm, hback]; exact hNz
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with g hg
    exact by_contra fun hn => hg (hN0 hn)
  have h1 := AeFactor.ae_map_of_aemeasurable hf' h'
  rwa [← AEMeasurable.map_map_of_aemeasurable hf0 hred.aemeasurable, hback] at h1

/-- The shape of the sector passes to the law of its walls. -/
theorem shape_walls (K : ℝ) (p : Seed) (_hK : 8 ≤ K) (hp : p.sector K)
    (hm : AEMeasurable (sectorWalls p ∘ sectorField p) (wpField p.r))
    (h : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p (sectorField p x))) :
    ∀ᵐ d ∂(wpField p.r).map (sectorWalls p ∘ sectorField p), sectorShape K p d := by
  haveI : IsProbabilityMeasure (wpField p.r) := (N21_2.wpField_isWP p hp.2.2.1).1
  have hmem := ae_good_walls hp
  have hc := measurable_wallCode
  have : StandardBorelSpace N34_3.Vals := inferInstanceAs (StandardBorelSpace (ℚ → ℝ × ℝ × ℂ))
  have h1 : ∀ᵐ y ∂(wpField p.r).map (wallCode ∘ (sectorWalls p ∘ sectorField p)),
      ∃ x, wallCode (sectorWalls p (sectorField p x)) = y ∧
        sectorWalls p (sectorField p x) ∈ goodWalls ∧
        sectorShape K p (sectorWalls p (sectorField p x)) :=
    ae_map_wp hp.2.2.1 (hc.comp_aemeasurable hm)
      ((hmem.and h).mono fun x hx => ⟨x, rfl, hx.1, hx.2⟩)
  rw [← AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hm] at h1
  filter_upwards [ae_of_ae_map hc.aemeasurable h1,
    (ae_map_iff hm measurableSet_goodWalls).2 hmem] with d h2 hd
  obtain ⟨x, he, hxm, hxs⟩ := h2
  rw [← wallCode_injOn hxm hd he]
  exact hxs

/-- The kernel of the field given the walls lives on the fibre. -/
theorem fibre_walls (K : ℝ) (p : Seed) (_hK : 8 ≤ K) (hp : p.sector K)
    (κ : Walls → Measure PlaneField)
    (hκ : Given (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p) κ) :
    ∀ᵐ d ∂(wpField p.r).map (sectorWalls p ∘ sectorField p), ∀ᵐ h ∂κ d, sectorWalls p h = d := by
  haveI : IsProbabilityMeasure (wpField p.r) := (N21_2.wpField_isWP p hp.2.2.1).1
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : StandardBorelSpace N34_3.Vals := inferInstanceAs (StandardBorelSpace (ℚ → ℝ × ℝ × ℂ))
  obtain ⟨hF, hG, hK', -, hdis⟩ := hκ
  set F := sectorWalls p ∘ sectorField p with hFdef
  set G := sectorField p with hGdef
  have hmem : ∀ᵐ x ∂wpField p.r, F x ∈ goodWalls := ae_good_walls hp
  have hc := measurable_wallCode
  have hcF := hc.comp_aemeasurable hF
  set φ := hcF.mk with hφdef
  have hφm : Measurable φ := hcF.measurable_mk
  have h2 : ∀ᵐ x ∂wpField p.r, φ x = wallCode (F x) := hcF.ae_eq_mk.symm
  set R : PlaneField → WPField p.r := reduceField p.r with hRdef
  have hRm : Measurable R := N22_1Fin.measurable_reduceField p.r
  have hR : ∀ x, R (G x) = x := fun x => reduce_sectorField hp x
  set P : PlaneField → Prop := fun g =>
    sectorWalls p g ∈ goodWalls ∧ wallCode (sectorWalls p g) = φ (R g) with hPdef
  have h3 : ∀ᵐ x ∂wpField p.r, P (G x) := by
    filter_upwards [hmem, h2] with x hx hx2
    refine ⟨hx, ?_⟩
    rw [hR x]
    exact hx2.symm
  have h4 : ∀ᵐ g ∂(wpField p.r).map G, P g := ae_map_wp hp.2.2.1 hG h3
  obtain ⟨S, hS0, hSm, hSz⟩ := exists_measurable_superset_of_null (ae_iff.1 h4)
  -- a null rectangle is null for the kernel
  have zero : ∀ (A : Set Walls) (B : Set PlaneField), MeasurableSet A → MeasurableSet B →
      (∀ᵐ x ∂wpField p.r, ¬(F x ∈ A ∧ G x ∈ B)) →
      ∀ᵐ d ∂(wpField p.r).map F, d ∈ A → κ d B = 0 := by
    intro A B hA hB hn
    have h0 := hdis A B hA hB
    rw [show (wpField p.r) {ω | F ω ∈ A ∧ G ω ∈ B} = 0 from
      measure_eq_zero_iff_ae_notMem.2 hn] at h0
    have hFm := hF.measurable_mk
    have hres : F ⁻¹' A =ᵐ[wpField p.r] (hF.mk F) ⁻¹' A := by
      filter_upwards [hF.ae_eq_mk] with x hx
      exact congrArg (· ∈ A) hx
    have hkF : AEMeasurable (fun x => κ (F x) B) (wpField p.r) :=
      (Measure.measurable_coe hB).comp_aemeasurable (hK'.comp_aemeasurable hF)
    rw [Measure.restrict_congr_set hres] at h0
    have h5 := (lintegral_eq_zero_iff' hkF.restrict).1 h0.symm
    have h6 := (ae_restrict_iff' (hFm hA)).1 h5
    have hk : AEMeasurable (fun d => κ d B) ((wpField p.r).map F) :=
      (Measure.measurable_coe hB).comp_aemeasurable hK'
    have h7 : ∀ᵐ x ∂wpField p.r, F x ∈ A → hk.mk _ (F x) = 0 := by
      filter_upwards [h6, hF.ae_eq_mk, ae_of_ae_map hF hk.ae_eq_mk] with x hx hx1 hx2 hxA
      rw [← hx2]
      exact hx (show hF.mk F x ∈ A from hx1 ▸ hxA)
    have hset : MeasurableSet {d | d ∈ A → hk.mk (fun d => κ d B) d = 0} := by
      have e : {d | d ∈ A → hk.mk (fun d => κ d B) d = 0}
          = Aᶜ ∪ (hk.mk (fun d => κ d B)) ⁻¹' {0} := by
        ext d; simp [imp_iff_not_or]
      rw [e]
      exact hA.compl.union (hk.measurable_mk (measurableSet_singleton 0))
    have h8 := (ae_map_iff hF hset).2 h7
    filter_upwards [h8, hk.ae_eq_mk] with d hd hd2 hdA
    rw [hd2]
    exact hd hdA
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real ((ℕ → N34_3.Vals) × (ℕ → N34_3.Vals))
  have hem : Measurable fun g => e (φ (R g)) := he.measurable.comp (hφm.comp hRm)
  have hS : ∀ᵐ d ∂(wpField p.r).map F, κ d S = 0 := by
    have hn : ∀ᵐ x ∂wpField p.r, ¬(F x ∈ (univ : Set Walls) ∧ G x ∈ S) := by
      have h := ae_of_ae_map hG (measure_eq_zero_iff_ae_notMem.1 hSz)
      exact h.mono fun x hx hc => hx hc.2
    exact (zero univ S MeasurableSet.univ hSm hn).mono fun d hd => hd (mem_univ d)
  have hA : ∀ q : ℚ, MeasurableSet ((fun d => e (wallCode d)) ⁻¹' Iic (q : ℝ)) := fun q =>
    (he.measurable.comp hc) measurableSet_Iic
  have hB : ∀ q : ℚ, MeasurableSet ((fun g => e (φ (R g))) ⁻¹' Iic (q : ℝ)) := fun q =>
    hem measurableSet_Iic
  have hsame : ∀ᵐ x ∂wpField p.r, e (φ (R (G x))) = e (wallCode (F x)) := by
    filter_upwards [h2] with x hx
    rw [hR x, hx]
  have h5 : ∀ q : ℚ, ∀ᵐ d ∂(wpField p.r).map F, d ∈ (fun d => e (wallCode d)) ⁻¹' Iic (q : ℝ) →
      κ d ((fun g => e (φ (R g))) ⁻¹' Iic (q : ℝ))ᶜ = 0 := fun q =>
    zero _ _ (hA q) (hB q).compl (hsame.mono fun x hx hc => hc.2 (by
      show e (φ (R (G x))) ≤ (q : ℝ)
      rw [hx]; exact hc.1))
  have h6 : ∀ q : ℚ, ∀ᵐ d ∂(wpField p.r).map F,
      d ∈ ((fun d => e (wallCode d)) ⁻¹' Iic (q : ℝ))ᶜ →
      κ d ((fun g => e (φ (R g))) ⁻¹' Iic (q : ℝ)) = 0 := fun q =>
    zero _ _ (hA q).compl (hB q) (hsame.mono fun x hx hc => hc.1 (by
      show e (wallCode (F x)) ≤ (q : ℝ)
      rw [← hx]; exact hc.2))
  filter_upwards [hS, ae_all_iff.2 h5, ae_all_iff.2 h6,
    (ae_map_iff hF measurableSet_goodWalls).2 hmem] with d h0 h5 h6 hd
  have hnS : ∀ᵐ g ∂κ d, g ∉ S := measure_eq_zero_iff_ae_notMem.1 h0
  have hq : ∀ᵐ g ∂κ d, ∀ q : ℚ, (e (φ (R g)) ≤ q ↔ e (wallCode d) ≤ q) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hdq : e (wallCode d) ≤ q
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h5 q hdq)] with g hg
      exact iff_of_true (not_not.1 hg) hdq
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h6 q hdq)] with g hg
      exact iff_of_false hg hdq
  filter_upwards [hnS, hq] with g hg hgq
  have hP : P g := by_contra fun h => hg (hS0 h)
  have heq : e (φ (R g)) = e (wallCode d) := by
    rcases lt_trichotomy (e (φ (R g))) (e (wallCode d)) with h | h | h
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact absurd ((hgq q).1 hq1.le) (not_le.2 hq2)
    · exact h
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact absurd ((hgq q).2 hq1.le) (not_le.2 hq2)
  exact wallCode_injOn hP.1 hd (hP.2.trans (he.injective heq))

end IGBlueprint.Lib.N46_1
