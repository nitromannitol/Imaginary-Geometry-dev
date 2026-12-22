import IGBlueprint.Updates
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Lib.N7_4FreeLeft

/-!
# Node 7.4, Module 1 (board draft): `Profile.balanced → Profile.stationary` and `n7_2` consequences

Pure measure-theoretic module (strict standard axioms only, zero open upstream dependencies):
1. `measurable_shield`, `measurable_shields`: measurability of `shield` and `shields`.
2. `given_shields_of_given_walks`: upgrading `Given J Prod.snd Prod.fst (p.redraw k ∘ shields)`
   to `Given J (shields ∘ Prod.snd) Prod.fst (p.redraw k)` once `p.redraw k` is `AEMeasurable`.
3. `stationary_of_balanced`: any balanced measure supported on `p.isMiddle` is `Profile.stationary`,
   constructed by adjoining a conditionally independent redraw `new ~ p.redraw k (shields draws)`
   via `Measure.compProd`.
4. `ordinaryLaw_of_n7_2`: extracts `0 < p.mass k`, `IsProbabilityMeasure (p.ordinaryLaw k)`,
   `p.ordinaryLaw k = p.Q k`, and `∀ᵐ c ∂p.ordinaryLaw k, p.isMiddle c` from the exact frozen
   conclusion of `IGBlueprint.n7_2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib

theorem setLIntegral_map_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {f : X → Y} {g : Y → ℝ≥0∞} {A : Set Y}
    (hA : MeasurableSet A) (hg : AEMeasurable g (μ.map f)) (hf : Measurable f) :
    ∫⁻ y in A, g y ∂(μ.map f) = ∫⁻ x in f ⁻¹' A, g (f x) ∂μ := by
  have hg₀ := hg.measurable_mk
  have hae : g =ᵐ[μ.map f] hg.mk g := hg.ae_eq_mk
  have h1 : ∫⁻ y in A, g y ∂(μ.map f) = ∫⁻ y in A, hg.mk g y ∂(μ.map f) :=
    setLIntegral_congr_fun_ae hA (hae.mono fun _ h _ => h)
  have h2 : ∫⁻ y in A, hg.mk g y ∂(μ.map f) = ∫⁻ x in f ⁻¹' A, hg.mk g (f x) ∂μ :=
    setLIntegral_map hA hg₀ hf
  have h3 : ∫⁻ x in f ⁻¹' A, hg.mk g (f x) ∂μ = ∫⁻ x in f ⁻¹' A, g (f x) ∂μ :=
    setLIntegral_congr_fun_ae (hf hA) ((ae_of_ae_map hf.aemeasurable hae).mono fun _ h _ => h.symm)
  rw [h1, h2, h3]

/-! ### Measurability of `shield` and `shields` -/

theorem measurable_shield : Measurable shield :=
  N17_2Rev.continuous_rev.measurable.comp measurable_snd

theorem measurable_shields : Measurable shields :=
  (measurable_shield.comp measurable_fst).prodMk (measurable_shield.comp measurable_snd)

/-! ### Reducing the shield conditional to the full-walk conditional -/

theorem given_shields_of_given_walks {p : Profile} {k : ℝ} {J : Measure (Curve × Walks)}
    (hG : Given J Prod.snd Prod.fst (p.redraw k ∘ shields))
    (hm : AEMeasurable (p.redraw k) (J.map (shields ∘ Prod.snd))) :
    Given J (shields ∘ Prod.snd) Prod.fst (p.redraw k) := by
  have hsh : Measurable (shields ∘ Prod.snd : Curve × Walks → Shields) :=
    measurable_shields.comp measurable_snd
  have hmap : J.map (shields ∘ Prod.snd) = (J.map Prod.snd).map shields :=
    (Measure.map_map measurable_shields measurable_snd).symm
  have hprob : ∀ᵐ S ∂J.map (shields ∘ Prod.snd), IsProbabilityMeasure (p.redraw k S) := by
    let κ₀ := hm.mk (p.redraw k)
    have hκ₀m : Measurable κ₀ := hm.measurable_mk
    have hκ₀ae : p.redraw k =ᵐ[J.map (shields ∘ Prod.snd)] κ₀ := hm.ae_eq_mk
    have hκ₀_univ : ∀ᵐ S ∂J.map (shields ∘ Prod.snd), κ₀ S univ = 1 := by
      rw [hmap]
      refine (ae_map_iff measurable_shields.aemeasurable
        (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hκ₀m)
          measurable_const)).2 ?_
      filter_upwards [hG.2.2.2.1, ae_of_ae_map measurable_shields.aemeasurable (hmap ▸ hκ₀ae)] with w hpw hwe
      dsimp only [Function.comp_apply]
      rw [← hwe]
      exact hpw.measure_univ
    filter_upwards [hκ₀_univ, hκ₀ae] with S hSu hSe
    exact ⟨hSe.symm ▸ hSu⟩
  refine ⟨hsh.aemeasurable, measurable_fst.aemeasurable, hm, hprob, fun A B hA hB => ?_⟩
  have h1 := hG.2.2.2.2 (shields ⁻¹' A) B (measurable_shields hA) hB
  exact h1

/-! ### Markov-kernel construction: `Profile.balanced → Profile.stationary` -/

/-- Build a genuine `ProbabilityTheory.Kernel` agreeing `ν`-a.e. with an `AEMeasurable`
a.e.-probability measure-valued map `κ`. -/
theorem exists_markov_kernel_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {ν : Measure X} {κ : X → Measure Y}
    (hκm : AEMeasurable κ ν) (hκp : ∀ᵐ x ∂ν, IsProbabilityMeasure (κ x)) :
    ∃ K : ProbabilityTheory.Kernel X Y, IsMarkovKernel K ∧ ∀ᵐ x ∂ν, K x = κ x := by
  let y0 : Y := Classical.arbitrary Y
  let κ₀ : X → Measure Y := hκm.mk κ
  have hκ₀m : Measurable κ₀ := hκm.measurable_mk
  have hκ₀ae : κ =ᵐ[ν] κ₀ := hκm.ae_eq_mk
  let goodSet : Set X := {x | κ₀ x univ = 1}
  have hgood_meas : MeasurableSet goodSet :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hκ₀m) measurable_const
  have hgood_ae : ∀ᵐ x ∂ν, x ∈ goodSet := by
    filter_upwards [hκp, hκ₀ae] with x hpx hx
    change κ₀ x univ = 1
    rw [← hx]
    exact hpx.measure_univ
  let κ₁ : X → Measure Y := fun x => if x ∈ goodSet then κ₀ x else Measure.dirac y0
  have hκ₁m : Measurable κ₁ := Measurable.ite hgood_meas hκ₀m measurable_const
  have hκ₁p : ∀ x, IsProbabilityMeasure (κ₁ x) := fun x => by
    dsimp [κ₁]
    split_ifs with hx
    · exact ⟨hx⟩
    · infer_instance
  let K : ProbabilityTheory.Kernel X Y := ⟨κ₁, hκ₁m⟩
  haveI : IsMarkovKernel K := ⟨hκ₁p⟩
  refine ⟨K, inferInstance, ?_⟩
  filter_upwards [hgood_ae, hκ₀ae] with x hgx hxe
  show κ₁ x = κ x
  simp only [κ₁, if_pos hgx, ← hxe]

/-- Any `Profile.balanced` probability law supported on `p.isMiddle` is `Profile.stationary`. -/
theorem stationary_of_balanced {p : Profile} {k : ℝ} {μ : Measure Curve}
    (hbal : p.balanced k μ) (hmid : ∀ᵐ x ∂μ, p.isMiddle x) :
    p.stationary k μ := by
  obtain ⟨J, hJP, hJfst, hGK, hGred, -⟩ := hbal
  haveI : IsProbabilityMeasure J := hJP
  -- Build a Markov kernel `κ : Kernel Walks Curve` agreeing `J.map Prod.snd`-a.e. with `p.redraw k ∘ shields`
  obtain ⟨κ, hκM, hκae⟩ := exists_markov_kernel_ae hGred.2.2.1 hGred.2.2.2.1
  haveI : IsMarkovKernel κ := hκM
  -- Pull `κ` back along `Prod.snd : Curve × Walks → Walks`
  let κ' : ProbabilityTheory.Kernel (Curve × Walks) Curve := κ.comap Prod.snd measurable_snd
  haveI : IsMarkovKernel κ' := inferInstance
  -- Define `J' : Measure Update` by pushing `J ⊗ₘ κ'` forward along `((x, w), y) ↦ (x, w, y)`
  let toUpd : (Curve × Walks) × Curve → Update := fun z => (z.1.1, z.1.2, z.2)
  have htoUpd : Measurable toUpd :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let J' : Measure Update := (J ⊗ₘ κ').map toUpd
  haveI : IsProbabilityMeasure (J ⊗ₘ κ') := inferInstance
  have hJ'P : IsProbabilityMeasure J' :=
    (Measure.isProbabilityMeasure_map_iff (μ := J ⊗ₘ κ') htoUpd.aemeasurable).2 inferInstance
  -- Marginal `(Update.old, Update.draws)` of `J'` is `J`
  have hpair : J'.map (fun u : Update => (u.old, u.draws)) = J := by
    have hm : Measurable (fun u : Update => (u.old, u.draws)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [Measure.map_map hm htoUpd]
    change (J ⊗ₘ κ').map Prod.fst = J
    exact Measure.fst_compProd _ _
  have hold : J'.map Update.old = μ := by
    have hcomp : Update.old = Prod.fst ∘ (fun u : Update => (u.old, u.draws)) := rfl
    have hm : Measurable (fun u : Update => (u.old, u.draws)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [hcomp, ← Measure.map_map measurable_fst hm, hpair, hJfst]
  -- Conditional law of `Update.draws` given `Update.old` under `J'` is `p.K k`
  have hG1 : Given J' Update.old Update.draws (p.K k) := by
    have hm : Measurable (fun u : Update => (u.old, u.draws)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hmap_old : J'.map Update.old = J.map Prod.fst := by rw [hold, hJfst]
    refine ⟨measurable_fst.aemeasurable, (measurable_fst.comp measurable_snd).aemeasurable,
      hmap_old ▸ hGK.2.2.1, hmap_old ▸ hGK.2.2.2.1, fun A B hA hB => ?_⟩
    have hset : {u : Update | u.old ∈ A ∧ u.draws ∈ B} =
        (fun u : Update => (u.old, u.draws)) ⁻¹' {z : Curve × Walks | z.1 ∈ A ∧ z.2 ∈ B} := rfl
    have hsetM : MeasurableSet {z : Curve × Walks | z.1 ∈ A ∧ z.2 ∈ B} :=
      (measurable_fst hA).inter (measurable_snd hB)
    rw [hset, ← Measure.map_apply hm hsetM, hpair, hGK.2.2.2.2 A B hA hB]
    have hKm : AEMeasurable (fun x => p.K k x B) (J.map Prod.fst) :=
      (Measure.measurable_coe hB).comp_aemeasurable hGK.2.2.1
    rw [← setLIntegral_map_ae hA hKm measurable_fst, ← hmap_old]
    exact setLIntegral_map_ae hA (hmap_old ▸ hKm) measurable_fst
  -- Conditional law of `Update.new` given `(Update.old, Update.draws)` under `J'` is `p.redraw k ∘ shields ∘ Prod.snd`
  have hG2 : Given J' (fun u => (u.old, u.draws)) Update.new (fun xs => p.redraw k (shields xs.2)) := by
    have hm : Measurable (fun u : Update => (u.old, u.draws)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hnew : Measurable Update.new := measurable_snd.comp measurable_snd
    have hκ'ae : (fun xs : Curve × Walks => κ' xs) =ᵐ[J] (fun xs => p.redraw k (shields xs.2)) :=
      ae_of_ae_map measurable_snd.aemeasurable hκae
    have hκ'm : AEMeasurable (fun xs : Curve × Walks => p.redraw k (shields xs.2))
        (J'.map (fun u => (u.old, u.draws))) := by
      rw [hpair]
      exact κ'.measurable.aemeasurable.congr hκ'ae
    have hκ'p : ∀ᵐ xs ∂J'.map (fun u => (u.old, u.draws)),
        IsProbabilityMeasure (p.redraw k (shields xs.2)) := by
      rw [hpair]
      filter_upwards [hκ'ae] with xs hxs
      rw [← hxs]; exact inferInstance
    refine ⟨hm.aemeasurable, hnew.aemeasurable, hκ'm, hκ'p, fun A B hA hB => ?_⟩
    have hset : toUpd ⁻¹' {u : Update | (u.old, u.draws) ∈ A ∧ u.new ∈ B} = A ×ˢ B := by
      ext ⟨⟨x, w⟩, y⟩; rfl
    have h1 : J' {u : Update | (u.old, u.draws) ∈ A ∧ u.new ∈ B} = ∫⁻ xs in A, κ' xs B ∂J := by
      have hAB : MeasurableSet {u : Update | (u.old, u.draws) ∈ A ∧ u.new ∈ B} :=
        (hm hA).inter (hnew hB)
      rw [show J' = (J ⊗ₘ κ').map toUpd from rfl,
        Measure.map_apply htoUpd hAB, hset,
        Measure.compProd_apply_prod hA hB]
    have h2 : ∫⁻ xs in A, κ' xs B ∂J = ∫⁻ xs in A, p.redraw k (shields xs.2) B ∂J := by
      refine setLIntegral_congr_fun_ae hA ?_
      filter_upwards [hκ'ae] with xs hxs _
      rw [hxs]
    have h3 : ∫⁻ xs in A, p.redraw k (shields xs.2) B ∂J =
        ∫⁻ u in (fun u : Update => (u.old, u.draws)) ⁻¹' A, p.redraw k (shields u.draws) B ∂J' := by
      rw [← hpair]
      have hfm : AEMeasurable (fun xs : Curve × Walks => p.redraw k (shields xs.2) B)
          (J'.map (fun u => (u.old, u.draws))) :=
        (Measure.measurable_coe hB).comp_aemeasurable hκ'm
      exact setLIntegral_map_ae hA hfm hm
    rw [h1, h2, h3]
  -- Marginal `J'.map Update.new = μ`
  have hnew_eq : J'.map Update.new = μ := by
    have hnew : Measurable Update.new := measurable_snd.comp measurable_snd
    have hm : Measurable (fun u : Update => (u.old, u.draws)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    ext B hB
    rw [Measure.map_apply hnew hB]
    have h1 : J' (Update.new ⁻¹' B) =
        J' {u : Update | (u.old, u.draws) ∈ (univ : Set (Curve × Walks)) ∧ u.new ∈ B} := by
      congr 1; ext u; simp
    rw [h1, hG2.2.2.2.2 univ B MeasurableSet.univ hB]
    have hfm : AEMeasurable (fun xs : Curve × Walks => p.redraw k (shields xs.2) B)
        (J'.map (fun u => (u.old, u.draws))) :=
      (Measure.measurable_coe hB).comp_aemeasurable hG2.2.2.1
    rw [← setLIntegral_map_ae MeasurableSet.univ hfm hm, hpair]
    have hfm2 : AEMeasurable (fun w : Walks => p.redraw k (shields w) B) (J.map Prod.snd) :=
      (Measure.measurable_coe hB).comp_aemeasurable hGred.2.2.1
    change ∫⁻ xs in (Prod.snd ⁻¹' (univ : Set Walks)), p.redraw k (shields xs.2) B ∂J = μ B
    have hred_eq := hGred.2.2.2.2 univ B MeasurableSet.univ hB
    dsimp only [Function.comp_apply] at hred_eq
    rw [← hred_eq]
    have h2 : J {z : Curve × Walks | z.2 ∈ (univ : Set Walks) ∧ z.1 ∈ B} = J (Prod.fst ⁻¹' B) := by
      congr 1; ext z; simp
    rw [h2, ← Measure.map_apply measurable_fst hB, hJfst]
  exact ⟨J', ⟨hJ'P, hold, hmid, hG1, hG2⟩, hnew_eq⟩

/-! ### Exact consequences of `IGBlueprint.n7_2` for `p.ordinaryLaw k` -/

theorem ordinaryLaw_of_n7_2 {k : ℝ} {p : Profile} (he : p.endsOK)
    (h72 : IsProbabilityMeasure (p.reference k) ∧
      (∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c) ∧
      0 < p.weighted k univ ∧ proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) ∧
      (p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
        proportional (p.weighted k) (p.restricted k))) :
    0 < p.mass k ∧ p.mass k < ⊤ ∧
    p.ordinaryLaw k = p.Q k ∧
    IsProbabilityMeasure (p.ordinaryLaw k) ∧
    (∀ᵐ c ∂p.ordinaryLaw k, p.isMiddle c) := by
  obtain ⟨_, hmid_ref, hpos_w, -, hend⟩ := h72
  obtain ⟨hfin_w, hpos_m, ⟨a, ha0, hprop⟩⟩ := hend he
  have ha0' : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha0.ne'
  have ha_top : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hmass_eq : p.weighted k univ = (a : ℝ≥0∞) * p.mass k := by
    change p.weighted k univ = (a : ℝ≥0∞) * p.restricted k univ
    rw [hprop]; simp [Measure.smul_apply, smul_eq_mul]
  have hfin_m : p.mass k < ⊤ := by
    by_contra htop
    have hmtop : p.mass k = ⊤ := top_le_iff.1 (not_lt.1 htop)
    rw [hmtop, ENNReal.mul_top ha0'] at hmass_eq
    exact hfin_w.ne hmass_eq
  have hord_eq_Q : p.ordinaryLaw k = p.Q k := by
    unfold Profile.ordinaryLaw Profile.Q normalize
    rw [hprop]
    ext s hs
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [ENNReal.mul_inv (Or.inl ha0') (Or.inl ha_top), mul_comm ((a : ℝ≥0∞)⁻¹),
      mul_assoc, ← mul_assoc (a : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel ha0' ha_top, one_mul]
  have hP_ord : IsProbabilityMeasure (p.ordinaryLaw k) := by
    refine ⟨?_⟩
    unfold Profile.ordinaryLaw normalize
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos_m.ne' hfin_m.ne
  have hac : p.ordinaryLaw k ≪ p.reference k := by
    rw [hord_eq_Q]
    unfold Profile.Q normalize Profile.weighted weight
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  exact ⟨hpos_m, hfin_m, hord_eq_Q, hP_ord, hac.ae_le (hmid_ref.mono fun _ h => h.1)⟩

end IGBlueprint.Lib.N7_4
