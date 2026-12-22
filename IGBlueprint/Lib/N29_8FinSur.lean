import IGBlueprint.Lib.N29_8FinTwo
import IGBlueprint.Lib.N25_1Fin

/-!
# Node 29.8: the field given the first ray and the past of the second ray

`Smp.dec_two`: the record of the survey tells the codes of the first ray and of the past of the second ray.
`Smp.out_two`: the complement of the survey is `off`. `Smp.survey`: the residual of node 25.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath rayDecode_good measurable_rayDecode measurable_rayCode
  rayDecode_rayCode good_absolute)
open IGBlueprint.Lib.N30_2Rec (Entry entry measurable_entry)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

theorem ray_good (hp : p.good) (hk : p.q < 4) : ∀ᵐ a ∂p.rayLaw, a ∈ N22_1Fin.Good :=
  (ae_ray_nice hp hk).mono fun _ h => nice_good h.1

theorem aem_fst0 (hp : p.good) (hk : p.q < 4) : AEMeasurable fst0 p.rayLaw := by
  have hg := ray_good hp hk
  exact aem_seqs (aem_add aemeasurable_id (aem_i0 hg).neg) (hg.mono fun _ h => N26_1Fin.good_addIndex h _)

/-- The first ray read from its record. -/
theorem exists_dec0 (hp : p.good) (hk : p.q < 4) :
    ∃ g : Ray → PlaneRay, Measurable g ∧ ∀ᵐ a ∂p.rayLaw, g (fst0 a) = a := by
  have hN := ae_ray_nice hp hk
  have := isProb_ray hp
  have hc : Measurable fun (a : Ray) (n : ℕ) => rayCode (a n) :=
    measurable_pi_iff.2 fun n => measurable_rayCode.comp (measurable_pi_apply n)
  obtain ⟨g, hg, h⟩ := N26_1Fin.inj_factor (P := p.rayLaw) (F := fun (e : PlaneRay) (n : ℕ) => rayCode (fst0 e n))
    (G := fun e : PlaneRay => e) (c := rayCode) (d := rayDecode) (E := {e | Nice e})
    (N22_1Fin.stdAe_ray (ray_good hp hk)) (hc.comp_aemeasurable (aem_fst0 hp hk))
    aemeasurable_id measurable_rayCode measurable_rayDecode
    ((ray_good hp hk).mono fun e h => rayDecode_rayCode h) (hN.mono fun e h => h.1) (by
      intro e he e' he' hh
      refine eq_of_exitPath he he' fun n => ?_
      have h1 : ∀ {a : PlaneRay}, Nice a → rayDecode (rayCode (fst0 a n)) = fst0 a n := fun ha =>
        rayDecode_rayCode (good_absolute (N26_1Fin.good_addIndex (nice_good ha) _) _)
      have h2 : fst0 e n = fst0 e' n := by rw [← h1 he, ← h1 he']; exact congrArg rayDecode (congrFun hh n)
      rw [← geometry_sequence he (-(i0 e)) n, ← geometry_sequence he' (-(i0 e')) n]
      show ((fst0 e n).exitPath _).map _ = ((fst0 e' n).exitPath _).map _
      rw [h2])
  exact ⟨fun a => g fun n => rayCode (a n), hg.comp hc, h.mono fun e he => he.symm⟩

theorem Smp.map_e (S : Smp P p θ h γ e j) (k : Fin 2) : P.map (fun x => e x k) = p.rayLaw := by
  rw [← N24_5.Closed.map_fst_entrance S.good, ← (S.law k).2,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (S.law k).1]
  rfl

/-- **The codes read from the record.** -/
theorem Smp.dec_two (S : Smp P p θ h γ e j) (t : ℝ) : ∃ G : Reports 2 → RayPath × RayPath, Measurable G ∧
    ∀ᵐ x ∂P, G [(0, .full, true, fst0 (e x 0)), (1, .cut t, true, snd0 (e x 0) (nu e j x) t)] =
      (rayCode (e x 0), rayCode ((nu e j x).absolute t)) := by
  obtain ⟨g, hgm, hg⟩ := exists_dec0 S.good S.lt
  have hi := N29_8Fin.aem_i0 (ray_good S.good S.lt)
  rw [← S.map_e 0] at hg hi
  set I := hi.mk _
  have hm0 : Measurable fun L : Reports 2 => g (entry (α := Entry 2) L 0).2.2.2 := hgm.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry (α := Entry 2) 0))))
  have hm1 : ∀ n : ℕ, Measurable fun L : Reports 2 =>
      rayCode (((entry (α := Entry 2) L 1).2.2.2 n).addIndex (I (g (entry (α := Entry 2) L 0).2.2.2))) := fun n =>
    measurable_rayCode.comp (N22_1Fin.measurable_addIndexP.comp ((hi.measurable_mk.comp hm0).prodMk
      ((measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_entry (α := Entry 2) 1)))))))
  refine ⟨fun L => (rayCode (g (entry (α := Entry 2) L 0).2.2.2), limUnder atTop fun n =>
      rayCode (((entry (α := Entry 2) L 1).2.2.2 n).addIndex (I (g (entry (α := Entry 2) L 0).2.2.2)))),
    (measurable_rayCode.comp hm0).prodMk
      (StronglyMeasurable.limUnder fun n => (hm1 n).stronglyMeasurable).measurable, ?_⟩
  filter_upwards [ae_of_ae_map (S.meas_e 0) hg, ae_of_ae_map (S.meas_e 0) hi.ae_eq_mk, S.nice] with x h1 h2 h3
  refine Prod.ext (congrArg rayCode h1) ?_
  refine Tendsto.limUnder_eq ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(h3 1).1.exit_tendsto.eventually_ge_atTop t] with n hn
  show rayCode _ = rayCode ((snd0 (e x 0) (nu e j x) t n).addIndex (I (g (fst0 (e x 0)))))
  rw [h1, show I (e x 0) = i0 (e x 0) from h2.symm]
  congr 1
  have e1 : (((nu e j x).sequence n).absolute t) = (nu e j x).absolute t := by
    show ((nu e j x).absolute ((e x 1).exitTime _)).absolute t = _
    unfold PlaneRay.absolute
    have : ∀ s, min ((e x 1).exitTime (exhauster ⊤ n)) (min t s) = min t s := fun s =>
      min_eq_right ((min_le_left _ _).trans hn)
    simp only [PlaneRay.mk.injEq]
    exact ⟨funext fun s => congrArg _ (this s), funext fun s => congrArg _ (this s), funext fun s => congrArg _ (this s)⟩
  show _ = ((((nu e j x).sequence n).absolute t).addIndex (-i0 (e x 0))).addIndex (i0 (e x 0))
  rw [e1, PlaneTurn.addIndex_addIndex, neg_add_cancel, N26_1Fin.addIndex_zero]

/-! ### The complement -/

theorem range_seq {a : PlaneRay} (ha : Nice a) (i : ℤ) :
    Ray.rangeAt ⊤ 0 (a.addIndex i).sequence = insert 0 (range a.η) := by
  have hr := N25_1Fin.rg_plane (p := default) ha.full i
  have hT : ∀ n, (Ray.geometry ⊤ 0 (a.addIndex i).sequence n).finiteTrace =
      insert 0 (a.η '' Iic (a.exitTime (exhauster ⊤ n))) := fun n => by
    have h1 := N25_1Fin.Rg.geometry_trace (U := ⊤) (z := 0) (p := default)
      (by rw [N25_1Fin.around_top rfl]; exact hr) n
    rw [h1, N25_1Fin.around_top rfl, ha.endTime]
    have h2 : ((a.addIndex i).sequence n).η '' Iic (a.exitTime (exhauster ⊤ n)) =
        a.η '' Iic (a.exitTime (exhauster ⊤ n)) := image_congr fun s hs => congrArg a.η (min_eq_right hs)
    show (fun z : ℂ => z + 0) '' insert 0 _ = _
    rw [h2]; simp
  unfold Ray.rangeAt
  simp only [hT]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, h1⟩
    exact insert_subset_insert (image_subset_range _ _) h1
  · rintro (rfl | ⟨s, rfl⟩)
    · exact ⟨0, mem_insert _ _⟩
    · obtain ⟨n, hn⟩ := ha.exit_unbounded s
      exact ⟨n, Or.inr ⟨s, (hn n le_rfl).le, rfl⟩⟩

theorem front_seq {a : PlaneRay} (ha : Nice a) (i : ℤ) (t : ℝ) :
    (Ray.front ⊤ 0 (a.addIndex i).sequence t).finiteTrace = a.trace t := by
  set g := (a.addIndex i).sequence with hg
  have hA : around ⊤ (0 : ℂ) = ⊤ := N25_1Fin.around_top rfl 0
  have hgd : ∀ k, g k ∈ N22_1Fin.Good := fun k => good_absolute (N26_1Fin.good_addIndex (nice_good ha) _) _
  have hr := N25_1Fin.rg_plane (p := default) ha.full i
  rw [N30_2Cpl.front_finiteTrace (hgd _).2.1 (hr.adm _).tendsto, hA]
  have hne : {n | t ≤ Ray.endTime ⊤ g n}.Nonempty := by
    obtain ⟨n, hn⟩ := ha.exit_unbounded t
    exact ⟨n, (hn n le_rfl).le.trans_eq (ha.endTime i n).symm⟩
  have h1 : t ≤ a.exitTime (exhauster ⊤ (N30_2Cpl.clockLevel ⊤ g t)) := by
    rw [← ha.endTime i]; exact Nat.sInf_mem hne
  have h2 : (g (N30_2Cpl.clockLevel ⊤ g t)).η '' Iic t = a.η '' Iic t :=
    image_congr fun s hs => congrArg a.η (min_eq_right (le_trans hs h1))
  rw [h2]
  simp [PlaneRay.trace]

/-- **The complement of the survey.** -/
theorem Smp.out_two (S : Smp P p θ h γ e j) (t : ℝ) : ∀ᵐ x ∂P,
    points (Schedule.outside ⊤ (fun _ => 0) (γ x) (two t)) = off (e x 0) (nu e j x) t := by
  filter_upwards [S.nice, S.seq] with x h1 h2
  have hA : around ⊤ (0 : ℂ) = ⊤ := N25_1Fin.around_top rfl 0
  rw [N25_1Fin.points_outside]
  have e0 : (two t 0).seen ⊤ (fun _ => 0) (γ x) = insert 0 (range (e x 0).η) := by
    show Ray.rangeAt ⊤ 0 (γ x 0) = _
    rw [h2 0, range_seq (h1 0).1]
  have e1 : (two t 1).seen ⊤ (fun _ => 0) (γ x) = (nu e j x).trace t := by
    show (Ray.front ⊤ 0 (γ x 1) t).finiteTrace = _
    rw [h2 1, front_seq (h1 1).1]; rfl
  have e2 : (⋃ i, (two t i).seen ⊤ (fun _ => 0) (γ x)) = insert 0 (range (e x 0).η) ∪ (nu e j x).trace t := by
    ext w
    simp only [mem_iUnion, Fin.exists_fin_two, e0, e1, mem_union]
  have hc2 : IsClosed ((nu e j x).trace t) :=
    (N24_3Fin.hull_trace (((h1 1).2.addIndex _).gen t) (le_refl t)).comp.isClosed
  rw [e2, ((slit_compl_closed (h1 0).1 (h1 0).2).union hc2).closure_eq, N29_1.points_top]
  unfold off slit
  ext w; simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, not_or, mem_compl_iff]

end IGBlueprint.Lib.N29_8Fin
