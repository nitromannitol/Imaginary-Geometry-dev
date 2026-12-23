import IGBlueprint.Lib.N72_9FinSrb
import IGBlueprint.Lib.N43_1FinBrc
import IGBlueprint.Lib.N43_1FinCopy

/-!
# Node 72.9 (adapted copy of a file of node 72.0, ig24), the source ray: the field determines the lift of the stopped ray

`Cps U`: compact connected sets in `U` with two points have positive capacity. `fb_singular`: the laws of the field given two lifts
of one ray are mutually singular. `exit_known`: if the plane ray is a function of the field modulo its period, then the stopped ray
of a proper domain, with its lift, is a function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_9Fin.Src

open IGBlueprint IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N26_1Fin (bare)
open IGBlueprint.Lib.N43_1Fin (brc brc_spec brc_exit good_bare aemeasurable_bare)
open IGBlueprint.Lib.N27_1Q4 (turnCode measurable_turnCode turnCode_eq)

variable {p : Seed} {U V O : Window} {m : ℂ → ℝ}

local instance : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U

/-- Compact connected sets with two points have positive capacity. -/
def Cps (U : Window) : Prop :=
  ∀ K : Set ℂ, IsCompact K → IsPreconnected K → K ⊆ points U → K.Nontrivial → 0 < capacity U K

theorem decode_turn (i : ℤ) (s : RayPath) : rayDecode (turnCode (i, s)) = (rayDecode s).addIndex i :=
  rayDecode_rayCode (N26_1Fin.good_addIndex (rayDecode_good s) i)

/-- **The laws of the field given two lifts of one ray are mutually singular.** -/
theorem fb_singular (hp : p.good) (hU : properData U m) (hcap : Cps U) (hV : exitWindow V U) {κ : Kernel RayPath (Fld U)}
    [IsMarkovKernel κ] {s s' : RayPath} {n : ℤ} (hn : n ≠ 0) (hs : rayDecode s' = (rayDecode s).addIndex n)
    (h : Fb p m V κ s) (h' : Fb p m V κ s') : κ s ⟂ₘ κ s' := by
  obtain ⟨hA, M, hM, hc⟩ := h
  obtain ⟨-, M', hM', hc'⟩ := h'
  rw [hs] at hM' hc'
  set e := rayDecode s with he
  set T := e.exitTime V with hT
  have hK : IsClosed (e.trace T) := N25_1Fin.isClosed_trace hA _
  have hKV : e.trace T ⊆ closure (points V) := hA.trace_subset hV.1 le_rfl
  have hKU : e.trace T ⊆ points U := hKV.trans hV.2.2.2
  have hKc : IsCompact (e.trace T) := hV.2.2.1.of_isClosed_subset hK hKV
  have hne : (e.trace T).Nontrivial :=
    ⟨0, mem_insert _ _, e.η T, mem_insert_of_mem _ ⟨T, mem_Iic.2 le_rfl, rfl⟩, fun h => hA.leaves.1 (h ▸ hV.1)⟩
  obtain ⟨g, hg⟩ := N26_1Fin.exists_plateau hKc hKU
  have h1 := N26_1Fin.grounded_addIndex hK hU.2.2.2.2 hM.1.1 hp.1 hU.1.2 hU.1.1 hg hM n
  refine singular_of_shift (M := M) (M' := M') (c := n * p.r) hU.1.2 hU.1.1 hK hg
    (hcap _ hKc (trace_isConnected hA.tendsto hA.continuous_η.continuousOn).isPreconnected hKU hne)
    (mul_ne_zero (Int.cast_ne_zero.2 hn) (N21_3Fin.r_pos hp).ne') hc hc' fun φ hφ => ?_
  have h2 := h1.2 g hg φ hφ
  have h3 := hM'.2 g hg φ hφ
  exact h3.trans h2.symm

/-- The stopped ray is its bare version with some number of turns. -/
theorem exists_lift {e : PlaneRay} (h : Adm p V e) : ∃ i : ℤ, (bare V e).addIndex i = e := by
  obtain ⟨i, hi⟩ := exists_turn (e.U (e.exitTime V))
  refine ⟨i, ?_⟩
  have e1 := h.fixed
  conv_rhs => rw [← e1]
  unfold bare PlaneRay.noLift PlaneRay.addIndex PlaneRay.absolute
  simp only [PlaneRay.mk.injEq, and_true]
  funext t
  show _ = e.U (min _ t)
  rw [min_comm t]
  linarith

theorem slice_null {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] (κ η : Kernel X Y)
    [IsFiniteKernel κ] [IsFiniteKernel η] {a : X} (h : κ a ⟂ₘ η a) : κ a (Kernel.mutuallySingularSetSlice κ η a)ᶜ = 0 := by
  have h1 : (Kernel.withDensity η (Kernel.rnDeriv κ η) + Kernel.singularPart κ η) a = κ a := by
    rw [Kernel.rnDeriv_add_singularPart]
  have h2 := (Kernel.withDensity_rnDeriv_eq_zero_iff_mutuallySingular κ η a).2 h
  rw [← h1, FunLike.coe_add, Pi.add_apply, h2, zero_add]
  exact Kernel.singularPart_compl_mutuallySingularSetSlice κ η a

/-- **A countable family of kernels which are mutually singular at each point has a common reader.** -/
theorem exists_reader {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] (κ : ℤ → Kernel X Y)
    [∀ i, IsFiniteKernel (κ i)] (h : ∀ a i j, i ≠ j → κ i a ⟂ₘ κ j a) :
    ∃ F : X × Y → ℤ, Measurable F ∧ ∀ i a, ∀ᵐ y ∂κ i a, F (a, y) = i := by
  let S : ℤ → ℤ → Set (X × Y) := fun i j => Kernel.mutuallySingularSet (κ i) (κ j)
  have hS : ∀ i j, MeasurableSet (S i j) := fun i j => Kernel.measurableSet_mutuallySingularSet _ _
  let W : ℤ → Set (X × Y) := fun i => ⋂ j : ℤ, ⋂ (_ : j ≠ i), S i j \ S j i
  have hW : ∀ i, MeasurableSet (W i) := fun i => .iInter fun j => .iInter fun _ => (hS i j).diff (hS j i)
  obtain ⟨F, hF, hFW⟩ := exists_measurable_piecewise W hW (fun i _ => i) (fun _ => measurable_const) (by
    intro i j hij p hp
    exact absurd (mem_iInter₂.1 hp.1 j hij.symm).1 (mem_iInter₂.1 hp.2 i hij).2)
  refine ⟨F, hF, fun i a => ?_⟩
  have h1 : ∀ᵐ y ∂κ i a, ∀ j : ℤ, j ≠ i → (a, y) ∈ S i j \ S j i := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun hji => ?_
    have a1 : ∀ᵐ y ∂κ i a, y ∈ Kernel.mutuallySingularSetSlice (κ i) (κ j) a :=
      ae_iff.2 (slice_null _ _ (h a i j hji.symm))
    have a2 : ∀ᵐ y ∂κ i a, y ∉ Kernel.mutuallySingularSetSlice (κ j) (κ i) a :=
      measure_eq_zero_iff_ae_notMem.1 (Kernel.measure_mutuallySingularSetSlice (κ j) (κ i) a)
    filter_upwards [a1, a2] with y b1 b2
    exact ⟨b1, b2⟩
  filter_upwards [h1] with y hy
  exact hFW i (mem_iInter₂.2 hy)

/-- **The field determines the stopped ray of a proper domain with its lift.** -/
theorem exit_known (hp : p.good) (hF : ∃ F, PlaneVersion p F) (hU : properData U m) (hcap : Cps U) (hV : exitWindow V U) :
    ∃ g : Fld U → RayPath, Measurable g ∧ ∀ᵐ x ∂exitJoint p m V U, g x.2 = rayCode x.1 := by
  have hJ : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec ((N22_1Fin.n22_1_of p U m hp hU).1 V hV).1.exists
  set J := exitJoint p m V U with hJd
  have hJp : IsProbabilityMeasure J := hJ.1.1
  set Q : Measure RayPath := J.map cod with hQ
  have : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [hQ, Measure.map_apply measurable_cod MeasurableSet.univ]; exact measure_univ
  have hadm := ae_adm hJ
  -- almost every code is a good one
  have hAE : ∀ᵐ s ∂Q, Fb p m V (fibK J) s := by
    have e1 : (Q ⊗ₘ fibK J).map (fun q => ((rayDecode q.1, q.2) : ExitPair U)) = J := by
      rw [← joint_fibK, Measure.map_map measurable_dec (measurable_cod.prodMk measurable_snd)]
      conv_rhs => rw [← Measure.map_id (μ := J)]
      refine Measure.map_congr (hadm.mono fun x hx => ?_)
      exact Prod.ext (rayDecode_rayCode hx.good) rfl
    have e2 : ∀ᵐ x ∂(Q ⊗ₘ fibK J).map (fun q => ((rayDecode q.1, q.2) : ExitPair U)), Fb p m V (fibK J) (cod x) :=
      e1.symm ▸ ae_fb hU hV hJ
    have e3 := Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_dec.aemeasurable e2)
    have e4 : ∀ᵐ s ∂Q, rayCode (rayDecode s) = s := by
      refine (ae_map_iff measurable_cod.aemeasurable (p := fun s : RayPath => rayCode (rayDecode s) = s)
        (measurableSet_eq_fun (measurable_rayCode.comp measurable_rayDecode) measurable_id)).2 ?_
      exact hadm.mono fun x hx => congrArg rayCode (rayDecode_rayCode hx.good)
    filter_upwards [e3, e4] with s h1 h2
    obtain ⟨_, h3⟩ := h1.exists
    change Fb p m V (fibK J) (rayCode (rayDecode s)) at h3
    rwa [h2] at h3
  obtain ⟨A, hA, hAm, hAF⟩ := hAE.exists_measurable_mem
  -- the laws at the lifts of one bare ray
  have ht : ∀ i : ℤ, Measurable fun b : RayPath => turnCode (i, b) := fun i =>
    measurable_turnCode.comp measurable_prodMk_left
  classical
  let κ : ℤ → Kernel RayPath (Fld U) := fun i =>
    Kernel.piecewise ((ht i) hAm) ((fibK J).comap (fun b => turnCode (i, b)) (ht i)) 0
  have hκ1 : ∀ i b, turnCode (i, b) ∈ A → κ i b = fibK J (turnCode (i, b)) := fun i b h => by
    show Kernel.piecewise _ _ _ b = _
    rw [Kernel.piecewise_apply, ite_eq_left (show b ∈ (fun b => turnCode (i, b)) ⁻¹' A from h)]; rfl
  have hκ0 : ∀ i b, turnCode (i, b) ∉ A → κ i b = 0 := fun i b h => by
    show Kernel.piecewise _ _ _ b = _
    rw [Kernel.piecewise_apply, ite_eq_right (show b ∉ (fun b => turnCode (i, b)) ⁻¹' A from h)]; rfl
  obtain ⟨F, hFm, hFr⟩ := exists_reader κ fun b i j hij => by
    by_cases hi : turnCode (i, b) ∈ A
    · by_cases hj : turnCode (j, b) ∈ A
      · rw [hκ1 i b hi, hκ1 j b hj]
        refine fb_singular hp hU hcap hV (n := j - i) (sub_ne_zero.2 hij.symm) ?_ (hAF _ hi) (hAF _ hj)
        rw [decode_turn, decode_turn, N25_1Fin.addIndex_addIndex]
        congr 1; ring
      · rw [hκ0 j b hj]; exact Measure.MutuallySingular.zero_right
    · rw [hκ0 i b hi]; exact Measure.MutuallySingular.zero_left
  -- the bare ray is a function of the field
  obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
  obtain ⟨hbm, -⟩ := brc_spec hp hV.1 hVO hF
  have hbe := brc_exit hp hF hU hV hO hVO
  -- a measurable version of the bare code
  have hgd : ∀ᵐ e ∂Q.map rayDecode, e ∈ Good :=
    (ae_map_iff measurable_rayDecode.aemeasurable (p := fun e => e ∈ Good) measurableSet_good).2 (ae_of_all _ rayDecode_good)
  have hβ : AEMeasurable (fun s => rayCode (bare V (rayDecode s))) Q :=
    measurable_rayCode.comp_aemeasurable ((aemeasurable_bare hgd V).comp_measurable measurable_rayDecode)
  set β := hβ.mk with hβd
  have hβm : Measurable β := hβ.measurable_mk
  have hβe : ∀ᵐ x ∂J, rayCode (bare V x.1) = β (cod x) := by
    filter_upwards [ae_of_ae_map measurable_cod.aemeasurable hβ.ae_eq_mk, hadm] with x h1 h2
    refine Eq.trans ?_ h1
    show _ = rayCode (bare V (rayDecode (rayCode x.1)))
    rw [rayDecode_rayCode h2.good]
  -- the reader finds the lift
  have hrd : ∀ i : ℤ, ∀ᵐ q ∂Q ⊗ₘ fibK J, turnCode (i, β q.1) = q.1 → F (β q.1, q.2) = i := fun i => by
    have m1 : MeasurableSet {q : RayPath × Fld U | turnCode (i, β q.1) = q.1} :=
      measurableSet_eq_fun ((ht i).comp (hβm.comp measurable_fst)) measurable_fst
    have m2 : MeasurableSet {q : RayPath × Fld U | F (β q.1, q.2) = i} :=
      hFm.comp ((hβm.comp measurable_fst).prodMk measurable_snd) (measurableSet_singleton i)
    refine (Measure.ae_compProd_iff (m1.himp m2)).2 ?_
    filter_upwards [hA] with s hs
    by_cases h : turnCode (i, β s) = s
    · have h1 := hFr i (β s)
      rw [hκ1 i _ (h.symm ▸ hs), h] at h1
      exact h1.mono fun y hy _ => hy
    · exact ae_of_all _ fun y hy => absurd hy h
  have hrd' : ∀ᵐ x ∂J, ∀ i : ℤ, turnCode (i, β (cod x)) = cod x → F (β (cod x), x.2) = i := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := hrd i
    rw [← joint_fibK] at h1
    exact ae_of_ae_map (measurable_cod.prodMk measurable_snd).aemeasurable h1
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  have hB : Measurable fun y : Fld U => brc p V O (reduceField p.r (restrictField O y)) :=
    hbm.comp ((measurable_reduceField p.r).comp (N25_2.measurable_restrictField hOU))
  refine ⟨fun y => turnCode (F (brc p V O (reduceField p.r (restrictField O y)), y),
      brc p V O (reduceField p.r (restrictField O y))),
    measurable_turnCode.comp ((hFm.comp (hB.prodMk measurable_id)).prodMk hB), ?_⟩
  filter_upwards [hbe, hβe, hrd', hadm] with x h1 h2 h3 h4
  obtain ⟨i, hi⟩ := exists_lift h4
  have h5 : turnCode (i, β (cod x)) = cod x := by
    rw [← h2, turnCode_eq (good_bare h4.good), hi]; rfl
  show turnCode (F (brc p V O (reduceField p.r (restrictField O x.2)), x.2), _) = cod x
  rw [h1, h2, h3 i h5, h5]

end IGBlueprint.Lib.N72_9Fin.Src
