import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.N31_1FinDefs
import IGBlueprint.Lib.N31_1FinN6Cpl
import IGBlueprint.Lib.N31_1FinN6Ker

/-!
# Node 31.1, piece N6: the exact law of the lifted field

`liftLaw : LiftLaw`: given the ray from `0` up to the capacity time `0`, the lift of the plane field which is aligned with the
ray has, outside the ray, the law of the disc field with the exact boundary values, read back in the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N21_2Fin (planeField)
open IGBlueprint.Lib.N29_1 (ExteriorRecord)

theorem min_past (s : ℝ) : min 0 (min s 0) = min s 0 := min_eq_right (min_le_right _ _)

/-- The record at the time `0` is read from the stopped ray. -/
theorem record_absolute (e : PlaneRay) (ρ : ℝ) : (e.absolute 0).record ρ 0 = e.record ρ 0 := by
  have h : (e.absolute 0).past 0 = e.past 0 := by
    funext s
    show (cis (e.U (min 0 (min s 0))), e.X (min 0 (min s 0)), e.η (min 0 (min s 0))) = _
    rw [min_past]; rfl
  have h0 : min (0 : ℝ) 0 = 0 := min_self _
  have h' : (e.absolute 0).initial ρ 0 = e.initial ρ 0 := by
    unfold PlaneRay.initial PlaneRay.v PlaneRay.w
    show CircleWord.reciprocal (-fracTurn (e.U (min 0 0))) (-fracTurn (e.U (min 0 0)) - e.X (min 0 0)) ρ = _
    rw [h0]
  unfold PlaneRay.record
  rw [h, h']

/-- The stopped ray is read from its record. -/
theorem exists_unrecord {Q : Measure PlaneRay} [IsFiniteMeasure Q] (hg : ∀ᵐ e ∂Q, e ∈ N22_1Fin.Good)
    (hN : ∀ᵐ e ∂Q, e.normalized) (ρ : ℝ) :
    ∃ φ : ExteriorRecord → PlaneRay, Measurable φ ∧ ∀ᵐ e ∂Q, e.absolute 0 = φ (e.record ρ 0) := by
  obtain ⟨g, hg', h⟩ := N22_1Fin.read_lift hg (σ := fun _ => 0) aemeasurable_const 0 0
  refine ⟨fun z => g (z.1, z.2.1), hg'.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)), ?_⟩
  filter_upwards [h, hN] with e h hN
  have h1 : N22_1Fin.lift 0 (min 0 0) e = e := by
    have ht : N22_1Fin.turn (e.U (min 0 0)) = 0 := by
      rw [min_self, N22_1Fin.turn_eq_iff]
      rw [Int.cast_zero, zero_mul, add_zero]
      exact hN
    unfold N22_1Fin.lift
    rw [ht]
    cases e
    simp [PlaneRay.addIndex]
  rw [h1] at h
  exact h

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem lft_reduce (θ : ℝ) (n : ℤ) (h : PlaneField) :
    reduceField (sd k).r (lft k θ n h) = nf (sd k).r 0 (θ * (sd k).σ) h := by
  have := reduce_shift (sd k).r (-n) (moveField ⊤ 0 (θ * (sd k).σ) h)
  rw [Int.cast_neg] at this
  exact this

theorem lft_aligned (θ : ℝ) {n : ℤ} {h : PlaneField} {e : PlaneRay} (he : e.generated)
    (ha : (e.addIndex n).aligned (sd k) (moveField ⊤ 0 (θ * (sd k).σ) h)) : e.aligned (sd k) (lft k θ n h) := by
  have h1 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated he 0).1 ha (-n)
  rw [add_neg_cancel, Int.cast_neg] at h1
  have h0 : e.addIndex 0 = e := by cases e; simp [PlaneRay.addIndex]
  rwa [h0] at h1

/-- Every representative has an aligned lift. -/
theorem ae_exists_aligned (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) :
    ∀ᵐ h ∂plaw (sd k), ∃ n : ℤ, ((ray F θ 0 h).addIndex n).aligned (sd k) (moveField ⊤ 0 (θ * (sd k).σ) h) := by
  have hr := N21_2.seed_r_pos (good hk)
  filter_upwards [ae_read (good hk) hF 0 (θ * (sd k).σ)
    (Q := fun y => ∃ i : ℤ, (y.1.addIndex i).aligned (sd k) y.2.rep) (ae_entrance_aligned (good hk)),
    ae_ray hk hF θ 0] with h ⟨i, hi⟩ hn
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1
    (N21_2.reduce_rep hr (nf (sd k).r 0 (θ * (sd k).σ) h))
  have hg : (ray F θ 0 h).generated := fun T => (hn.full.can.2 T).1
  have h1 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated hg 0).1 hi j
  rw [← hj] at h1
  exact ⟨i + j, h1⟩

/-- A measurable choice of the aligned lift, and a measurable reading of its disc field. -/
theorem exists_index {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} (hp : p.good) {e : Ω → PlaneRay}
    {H : Ω → PlaneField} (he : Measurable e) (hH : Measurable H) (hg : ∀ᵐ ω ∂P, (e ω).generated)
    (ha : ∀ᵐ ω ∂P, ∃ n : ℤ, ((e ω).addIndex n).aligned p (H ω)) :
    ∃ J : Ω → ℤ, Measurable J ∧ (∀ᵐ ω ∂P, ((e ω).addIndex (J ω)).aligned p (H ω)) ∧
      Measurable (fun ω => shift (H ω) (-(J ω : ℝ) * p.r)) ∧
      AEMeasurable (fun ω => dsk p (e ω) (shift (H ω) (-(J ω : ℝ) * p.r))) P := by
  classical
  obtain ⟨G, hG, hGae, hGood⟩ := OnGood.exists_good (hg.and ha)
  obtain ⟨J₀, hJ₀, hj⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
  let b := fun ω : G => (⟨e ω.1, (hGood ω.1 ω.2).1⟩ : {e : PlaneRay // e.generated})
  have hb : Measurable b := (he.comp measurable_subtype_coe).subtype_mk
  have hJG : Measurable fun ω : G => J₀ (b ω, H ω.1) := hJ₀.comp (hb.prodMk (hH.comp measurable_subtype_coe))
  obtain ⟨J, hJ, hJe⟩ : ∃ J : Ω → ℤ, Measurable J ∧ ∀ ω ∈ G, ((e ω).addIndex (J ω)).aligned p (H ω) := by
    refine ⟨fun ω => if hh : ω ∈ G then J₀ (b ⟨ω, hh⟩, H ω) else 0, hJG.dite measurable_const hG, fun ω hh => ?_⟩
    obtain ⟨n, hn⟩ := (hGood ω hh).2
    beta_reduce
    rw [dite_eq_left hh, hj (b ⟨ω, hh⟩, H ω) n hn]
    exact hn
  have hL : Measurable fun ω => shift (H ω) (-(J ω : ℝ) * p.r) :=
    N25_1Fin.measurable_shift.comp (hH.prodMk (((measurable_of_countable (fun j : ℤ => (j : ℝ))).comp hJ).neg.mul_const _))
  refine ⟨J, hJ, hGae.mono hJe, hL, ?_⟩
  have hΦ : Measurable fun y : PlaneField × {e : PlaneRay // e.generated} => dsk p y.2.1 y.1 :=
    N29_2.measurable_exterior_pullback p
  have hm := hΦ.comp ((hL.comp measurable_subtype_coe).prodMk hb)
  refine ⟨_, Measurable.dite (g := fun _ => 0) hm measurable_const hG, ?_⟩
  filter_upwards [hGae] with ω hh
  beta_reduce
  rw [dite_eq_left hh]
  rfl

/-- **Piece N6 of node 31.1.** -/
theorem liftLaw : LiftLaw := by
  intro k hk F hF θ
  have hp := good hk
  have hprob := isProb_plaw hp
  have he : Measurable (ray F θ 0) := hF.1.comp (measurable_nf _ _ _)
  have hn := ae_ray hk hF θ 0
  have hgen : ∀ᵐ h ∂plaw (sd k), (ray F θ 0 h).generated := hn.mono fun h h1 T => (h1.full.can.2 T).1
  have hH : Measurable fun h : PlaneField => moveField (⊤ : Window) 0 (θ * (sd k).σ) h :=
    N28_2Fin.measurable_moveField (maps_top 0)
  obtain ⟨J, hJ, hJa, -, hD⟩ := exists_index hp he hH hgen (ae_exists_aligned hk hF θ)
  change AEMeasurable (fun h => dsk (sd k) (ray F θ 0 h) (lft k θ (J h) h)) _ at hD
  refine ⟨J, hJ, hJa, fun ν hνm hν => ?_⟩
  -- the stopped ray and the record
  have hgood : ∀ᵐ h ∂plaw (sd k), ray F θ 0 h ∈ N22_1Fin.Good := hn.mono fun h h1 => h1.full.st.1
  have hgood' : ∀ᵐ e ∂(plaw (sd k)).map (ray F θ 0), e ∈ N22_1Fin.Good :=
    (ae_map_iff he.aemeasurable N22_1Fin.measurableSet_good).2 hgood
  have hrec : Measurable fun e : PlaneRay => e.record (sd k).ρ 0 := N21_3Fin.measurable_record_const _ _
  have ha : AEMeasurable (fun h => (ray F θ 0 h).absolute 0) (plaw (sd k)) :=
    (N22_1Fin.aemeasurable_absolute hgood' (τ := fun _ => 0) aemeasurable_const).comp_aemeasurable he.aemeasurable
  -- the pair
  have hnf := measurable_nf (sd k).r 0 (θ * (sd k).σ)
  have hx : Measurable fun h => (ray F θ 0 h, nf (sd k).r 0 (θ * (sd k).σ) h) := he.prodMk hnf
  have hxl : (plaw (sd k)).map (fun h => (ray F θ 0 h, nf (sd k).r 0 (θ * (sd k).σ) h)) = entrance (sd k) := by
    have hg : Measurable fun y : WPField (sd k).r => (F y, y) := hF.1.prodMk measurable_id
    have h1 : (plaw (sd k)).map (fun h => (ray F θ 0 h, nf (sd k).r 0 (θ * (sd k).σ) h)) =
        ((plaw (sd k)).map (nf (sd k).r 0 (θ * (sd k).σ))).map (fun y => (F y, y)) := by
      rw [Measure.map_map hg hnf]; rfl
    rw [h1, law_nf hp, graph_entrance hp hF]
  have hnorm : ∀ᵐ e ∂(plaw (sd k)).map (ray F θ 0), e.normalized := by
    have h1 : (plaw (sd k)).map (ray F θ 0) = (sd k).rayLaw := by
      rw [← N24_5.Closed.map_fst_entrance hp, ← hxl, Measure.map_map measurable_fst hx]; rfl
    rw [h1]
    exact (N24_5.planeLaw_rayLaw hp).2.1.mono fun e h => h.2.2
  obtain ⟨κ, κA, hκ, hκA, hκe, hFG, hmar, hread⟩ := exists_disc_coupling hp
  rw [← hxl] at hκe hFG hmar hread
  have e1 := Measure.map_map (μ := plaw (sd k)) (hrec.comp measurable_fst) hx
  have e2 := AEMeasurable.map_map_of_aemeasurable hFG hx.aemeasurable
  have hFG' := hFG.comp_measurable hx
  have hf : Measurable fun h => (ray F θ 0 h).record (sd k).ρ 0 := hrec.comp he
  change ((plaw (sd k)).map _).map (fun x : PlanePair (sd k) => x.1.record (sd k).ρ 0) =
    (plaw (sd k)).map (fun h => (ray F θ 0 h).record (sd k).ρ 0) at e1
  rw [e1] at hκe hmar
  rw [e2] at hmar
  have hDR : ∀ᵐ h ∂plaw (sd k), ∀ᵐ g ∂κA ((ray F θ 0 h).record (sd k).ρ 0,
      (ray F θ 0 h).rechart (sd k) 0 (nf (sd k).r 0 (θ * (sd k).σ) h)),
        restrictField punctured g = dsk (sd k) (ray F θ 0 h) (lft k θ (J h) h) := by
    filter_upwards [ae_of_ae_map hx.aemeasurable hread, hJa, hgen] with h h1 h2 h3
    filter_upwards [h1] with g hg
    exact hg _ (lft_reduce θ (J h) h) (lft_aligned θ h3 h2)
  have : IsFiniteMeasure ((plaw (sd k)).map (ray F θ 0)) := inferInstance
  obtain ⟨φ, hφ, hφe⟩ := exists_unrecord hgood' hnorm (sd k).ρ
  have hR : Measurable (restrictField (U := dWin) punctured) := N25_2.measurable_restrictField (interior_mono sdiff_subset)
  have : IsMarkovKernel (κ.map (restrictField (U := dWin) punctured)) := Kernel.IsMarkovKernel.map κ hR
  have : StandardBorelSpace (Fld punctured) := standardBorelSpace_distOn punctured
  have hlaw := law_of_coupling (f := fun h => (ray F θ 0 h).record (sd k).ρ 0)
    (G := fun h => (ray F θ 0 h).rechart (sd k) 0 (nf (sd k).r 0 (θ * (sd k).σ) h)) hFG' hmar hR hD hDR ha hφ hrec
    (ae_of_ae_map he.aemeasurable hφe) (.of_forall fun h => (record_absolute _ _).symm)
  have k1 := ae_of_ae_map ha (ker_map ha hν hD hlaw)
  have k2 := ae_of_ae_map ha (ker_diag ha hν (hgood.mono fun h h1 => N22_1Fin.good_absolute h1 0))
  have k3 := ae_of_ae_map ha (ae_ker ha hν hgen)
  filter_upwards [k1, k2, k3, hgen, ae_of_ae_map hf.aemeasurable hκe, ae_of_ae_map he.aemeasurable hnorm]
    with h₀ ⟨m1, m2⟩ m3 m4 m5 m6 m7
  intro e W
  have hW : points W ⊆ e.exterior 0 := (points_ext m5).subset
  have hb : Measurable (bck W (sd k) e) := measurable_bck m5 hW
  have s1 : (ν (e.absolute 0)).map (fun h => restrictField W (lft k θ (J h) h)) =
      (ν (e.absolute 0)).map (fun h => bck W (sd k) e (dsk (sd k) (ray F θ 0 h) (lft k θ (J h) h))) := by
    refine Measure.map_congr ?_
    filter_upwards [m3, m4] with h h1 h2
    have hs := same_past h1
    rw [← bck_congr hs]
    exact (bck_dsk h2 (hW.trans (hs.exterior le_rfl).symm.subset) _).symm
  have s2 := AEMeasurable.map_map_of_aemeasurable hb.aemeasurable m1
  have s3 : ((κ.map (restrictField (U := dWin) punctured)).comap (fun e : PlaneRay => e.record (sd k).ρ 0) hrec)
      (e.absolute 0) = (gffLaw dWin ((e.lifted (sd k).ρ 0).harmonic (sd k).q (sd k).C)).map (restrictField punctured) := by
    rw [Kernel.comap_apply, record_absolute, Kernel.map_apply _ hR, m6, initial_eq_lifted m7]
    rfl
  rw [s1]
  refine s2.symm.trans ?_
  rw [m2, s3, Measure.map_map hb hR]
  congr 1
  funext g
  exact bck_restr m5 hW g

end IGBlueprint.Lib.N31_1Fin
