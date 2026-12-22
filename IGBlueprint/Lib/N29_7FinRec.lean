import IGBlueprint.Lib.N29_7FinBanks
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N26_1FinRead

/-! The grounded ray, and its recovery from the paths alone. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N25_1Fin

variable {e e' : PlaneRay} {p : Seed}

theorem index_zero (h : e.normalized) : e.index 0 = 0 := by
  have h1 : e.U 0 = fracTurn (e.U 0) + ((e.index 0 : ℤ) : ℝ) * fullTurn :=
    Classical.epsilon_spec (p := fun n : ℤ => e.U 0 = fracTurn (e.U 0) + n * fullTurn) ⟨0, by
    rw [Int.cast_zero, zero_mul, add_zero]; exact h⟩
  have h2 : ((e.index 0 : ℤ) : ℝ) * fullTurn = 0 := by
    have h3 : e.U 0 = fracTurn (e.U 0) := h
    linarith
  have h4 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  exact_mod_cast (mul_eq_zero.1 h2).resolve_right h4

/-- The ground index of a sequence with a shifted index. -/
theorem groundIndex_sequence (h : Nice e) (i : ℤ) :
    Ray.groundIndex (e.addIndex i).sequence = -i := by
  unfold Ray.groundIndex
  congr 1
  have hne : {n | (0 : ℝ) ≤ Ray.endTime ⊤ (e.addIndex i).sequence n}.Nonempty := by
    obtain ⟨n, hn⟩ := h.exit_unbounded 0
    exact ⟨n, (hn n le_rfl).le.trans_eq (h.endTime i n).symm⟩
  have h1 := Nat.sInf_mem hne
  set n := sInf {n | (0 : ℝ) ≤ Ray.endTime ⊤ (e.addIndex i).sequence n} with hn
  have h2 : (0 : ℝ) ≤ e.exitTime (exhauster ⊤ n) := (h.endTime i n) ▸ h1
  have h3 : (Ray.atClock ⊤ (e.addIndex i).sequence 0).U 0 = (e.addIndex i).U 0 := by
    show (e.addIndex i).U (min (e.exitTime (exhauster ⊤ n)) (min 0 0)) = _
    rw [min_self, min_eq_right h2]
  rw [N26_1Fin.index_congr (e' := e.addIndex i) h3, N26_1Fin.index_addIndex, index_zero h.full.can.1, zero_add]

theorem ground_sequence (h : Nice e) (i : ℤ) : (e.addIndex i).sequence.ground = e.sequence := by
  show Ray.addIndex _ _ = _
  rw [groundIndex_sequence h, PlaneTurn.sequence_addIndex (e.addIndex i), PlaneTurn.addIndex_addIndex,
    add_neg_cancel, N26_1Fin.addIndex_zero]

theorem geometry_sequence (h : Nice e) (j : ℤ) (n : ℕ) :
    Ray.geometry ⊤ 0 (e.addIndex j).sequence n = e.exitPath (exhauster ⊤ n) := by
  have h1 : Ray.geometry ⊤ 0 (e.addIndex j).sequence n = (e.exitPath (exhauster ⊤ n)).map (translate 0) := by
    show ((((e.addIndex j).exitRay (exhauster ⊤ n))).exitPath (exhauster (around ⊤ 0) n)).map _ = _
    rw [around_top rfl, N26_3Fin.exitPath_sequence (h.leaves n) j]
  rw [h1]
  simpa using N7_1L.map_translate_zero (e.exitPath (exhauster ⊤ n))

/-- **The paths of a canonical ray determine the ray.** -/
theorem eq_of_exitPath (h : Nice e) (h' : Nice e')
    (hp : ∀ n, e.exitPath (exhauster ⊤ n) = e'.exitPath (exhauster ⊤ n)) : e = e' := by
  have key : ∀ t : ℝ, 0 ≤ t → SamePast e e' t := by
    intro t ht
    obtain ⟨n, hn⟩ := h.exit_unbounded t
    have hn := (hn n le_rfl).le
    obtain ⟨-, m, hm⟩ := N26_1Fin.past_unique h.full.st.1 h'.full.st.1 (h.full.can.2 _).1 (h'.full.can.2 _).1
      (h.full.can.2 (e.exitTime (exhauster ⊤ n))).2 (h'.full.can.2 (e'.exitTime (exhauster ⊤ n))).2 (hp n)
    have h0 : (e.addIndex m).U 0 = e'.U 0 := hm.U (ht.trans hn)
    have h1 := N26_1Fin.index_congr h0
    rw [N26_1Fin.index_addIndex, index_zero h.full.can.1, index_zero h'.full.can.1, zero_add] at h1
    rw [h1, N26_1Fin.addIndex_zero] at hm
    exact ⟨fun s hs => hm.U (le_trans hs hn), fun s hs => hm.X (le_trans hs hn), fun s hs => hm.η (le_trans hs hn)⟩
  cases e with | mk U X η => ?_
  cases e' with | mk U' X' η' => ?_
  congr 1 <;> funext t
  · exact (key (max t 0) (le_max_right _ _)).U (le_max_left t 0)
  · exact (key (max t 0) (le_max_right _ _)).X (le_max_left t 0)
  · exact (key (max t 0) (le_max_right _ _)).η (le_max_left t 0)

theorem ae_ray_nice (hp : p.good) (hk : p.q < 4) : ∀ᵐ e ∂p.rayLaw, Nice e ∧ Fine e := by
  have h3 := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  change ∀ᵐ e ∂p.rayLaw, _ at h3
  have : Fact p.good := ⟨hp⟩
  filter_upwards [ae_fine hp hk, N21_2Fin.ae_canonical (p := p), ae_rayLaw_starts hp,
    (N23_1Fin.n23_1_without_exits p hp hk).1, h3] with e h1 h2 h3 h4 h5
  exact ⟨⟨full_of h2.1 h3.1 h3.2.2.2, h4, N24_5.tendsto_cobounded_of_pt h5⟩, h1⟩

theorem isProb_ray (hp : p.good) : IsProbabilityMeasure p.rayLaw := by
  have := N24_5.Closed.isProb_entrance hp
  rw [← N24_5.Closed.map_fst_entrance hp]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance

theorem exists_ray_of_paths (hp : p.good) (hk : p.q < 4) :
    ∃ g : OpenPath → PlaneRay, Measurable g ∧ ∀ᵐ e ∂p.rayLaw, e = g fun n => e.exitPath (exhauster ⊤ n) := by
  have hN := ae_ray_nice hp hk
  have := isProb_ray hp
  obtain ⟨g, hg, h⟩ := N26_1Fin.inj_factor (P := p.rayLaw) (F := fun e n => exitCurve (exhauster ⊤ n) e)
    (G := fun e : PlaneRay => e) (c := rayCode) (d := rayDecode) (E := {e | Nice e})
    (stdAe_ray (hN.mono fun e h => h.1.full.st.1)) (measurable_pi_iff.2 fun n => measurable_exitCurve _).aemeasurable
    aemeasurable_id measurable_rayCode measurable_rayDecode
    (hN.mono fun e h => rayDecode_rayCode h.1.full.st.1) (hN.mono fun e h => h.1) (by
      intro e he e' he' hh
      refine eq_of_exitPath he he' fun n => ?_
      rw [← exitCurve_eq _ he.full.st, ← exitCurve_eq _ he'.full.st]
      exact congrFun hh n)
  refine ⟨g, hg, ?_⟩
  filter_upwards [h, hN] with e h1 h2
  rw [h1]
  congr 1
  rw [← h1]
  exact funext fun n => (exitCurve_eq _ h2.1.full.st)

theorem aem_sequence (hp : p.good) : AEMeasurable (fun e : PlaneRay => e.sequence) p.rayLaw :=
  N29_2Seq.aemeasurable_sequence ((ae_rayLaw_starts hp).mono fun _ h => h.1.1)

/-- The canonical ray read from the stopped sequence. -/
theorem exists_dec (hp : p.good) (hk : p.q < 4) :
    ∃ dec : Ray → PlaneRay, Measurable dec ∧ ∀ᵐ e ∂p.rayLaw, dec e.sequence = e := by
  have hN := ae_ray_nice hp hk
  have := isProb_ray hp
  have hc : Measurable fun (a : Ray) (n : ℕ) => rayCode (a n) :=
    measurable_pi_iff.2 fun n => measurable_rayCode.comp (measurable_pi_apply n)
  obtain ⟨g, hg, h⟩ := N26_1Fin.inj_factor (P := p.rayLaw) (F := fun (e : PlaneRay) (n : ℕ) => rayCode (e.sequence n))
    (G := fun e : PlaneRay => e) (c := rayCode) (d := rayDecode) (E := {e | Nice e})
    (stdAe_ray (hN.mono fun e h => h.1.full.st.1)) (hc.comp_aemeasurable (aem_sequence hp))
    aemeasurable_id measurable_rayCode measurable_rayDecode
    (hN.mono fun e h => rayDecode_rayCode h.1.full.st.1) (hN.mono fun e h => h.1) (by
      intro e he e' he' hh
      refine eq_of_exitPath he he' fun n => ?_
      have h1 : ∀ {a : PlaneRay}, Nice a → rayDecode (rayCode (a.sequence n)) = a.sequence n := fun ha =>
        rayDecode_rayCode (good_absolute ha.full.st.1 _)
      have h2 : e.sequence n = e'.sequence n := by rw [← h1 he, ← h1 he']; exact congrArg rayDecode (congrFun hh n)
      rw [← geometry_sequence he 0 n, ← geometry_sequence he' 0 n, N26_1Fin.addIndex_zero, N26_1Fin.addIndex_zero]
      show ((e.sequence n).exitPath _).map _ = ((e'.sequence n).exitPath _).map _
      rw [h2])
  exact ⟨fun a => g fun n => rayCode (a n), hg.comp hc, h.mono fun e he => he.symm⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray}

/-- The canonical ray of a sample and its law. -/
theorem sample_ray (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (k : Fin 2) :
    ∃ e : Ω → PlaneRay, HasLawOn P (fun x => (e x, reduceField p.r (moveField ⊤ 0 (θ k * p.σ) (h x)))) (entrance p) ∧
      ∀ᵐ x ∂P, Nice (e x) ∧ Fine (e x) ∧ ∃ i : ℤ, ((e x).addIndex i).aligned p (moveField ⊤ 0 (θ k * p.σ) (h x)) ∧
        γ x k = ((e x).addIndex i).sequence := by
  obtain ⟨-, hP, -, hs, -⟩ := hg
  obtain ⟨-, -, hray⟩ := hs k
  rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)] at hray
  obtain ⟨e, ⟨hem, hel⟩, he⟩ := hray
  refine ⟨e, ⟨hem, hel⟩, ?_⟩
  have h1 := N28_4Fin.Rk.ae_entrance_fst hp (ae_ray_nice hp hk)
  rw [← hel] at h1
  filter_upwards [he, ae_of_ae_map hem h1] with x h2 h3 using ⟨h3.1, h3.2, h2⟩

/-- **Node 29.7, first part.** -/
theorem recovers_ground (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (k : Fin 2) :
    Recovers P (Ray.geometry ⊤ 0 ∘ fun x => γ x k) (fun x => (γ x k).ground) := by
  obtain ⟨e, ⟨hem, hel⟩, he⟩ := sample_ray hp hk hg k
  have hfst : AEMeasurable e P := measurable_fst.comp_aemeasurable hem
  have hmap : P.map e = p.rayLaw := by
    rw [← N24_5.Closed.map_fst_entrance hp, ← hel, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hem]
    rfl
  obtain ⟨g, hgm, hge⟩ := exists_ray_of_paths hp hk
  rw [← hmap] at hge
  have hge' := ae_of_ae_map hfst hge
  have hgeo : ∀ᵐ x ∂P, Ray.geometry ⊤ 0 (γ x k) = fun n => (e x).exitPath (exhauster ⊤ n) := by
    filter_upwards [he] with x hx
    obtain ⟨i, -, hi⟩ := hx.2.2
    rw [hi]
    exact funext fun n => geometry_sequence hx.1 i n
  have hgr : ∀ᵐ x ∂P, (γ x k).ground = (e x).sequence := by
    filter_upwards [he] with x hx
    obtain ⟨i, -, hi⟩ := hx.2.2
    rw [hi, ground_sequence hx.1]
  have hF : AEMeasurable (fun x => fun n => exitCurve (exhauster ⊤ n) (e x)) P :=
    (measurable_pi_iff.2 fun n => measurable_exitCurve _).comp_aemeasurable hfst
  have hGm : AEMeasurable (Ray.geometry ⊤ 0 ∘ fun x => γ x k) P := by
    refine hF.congr ?_
    filter_upwards [hgeo, he] with x h1 h2
    show _ = Ray.geometry ⊤ 0 (γ x k)
    rw [h1]
    exact funext fun n => exitCurve_eq _ h2.1.full.st
  refine ⟨hGm, ?_⟩
  classical
  refine ⟨fun Z => if hZ : g Z ∈ Good then (g Z).sequence else default, ?_, ?_⟩
  · exact Measurable.dite (s := {Z | g Z ∈ Good}) (f := fun Z : {Z | g Z ∈ Good} => (g Z.1).sequence)
      (g := fun _ => default) (N29_2Seq.measurable_sequence.comp ((hgm.comp measurable_subtype_coe).subtype_mk
        (h := fun Z : {Z | g Z ∈ Good} => Z.2))) measurable_const (hgm measurableSet_good)
  · filter_upwards [hgeo, hgr, hge', he] with x h1 h2 h3 h4
    show (if hZ : g (Ray.geometry ⊤ 0 (γ x k)) ∈ Good then (g (Ray.geometry ⊤ 0 (γ x k))).sequence else default) = _
    rw [h1, h2, ← h3, dite_eq_left h4.1.full.st.1]

end IGBlueprint.Lib.N29_7Fin
