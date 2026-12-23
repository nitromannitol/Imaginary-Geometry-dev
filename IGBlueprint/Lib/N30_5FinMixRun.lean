import IGBlueprint.Lib.N30_5FinMixDefs
import IGBlueprint.Lib.N30_5FinMkFix

/-!
# Node 30.5, `Dec`: the two runs of the complete rays

`rC`: the rays with the labels in `L`, complete. `rA`: the same rays up to their exits number `K`. Both schedules are fixed. The
geometric records of the two runs are read from the codes `cc` and `ac K cc` and conversely, and the two runs have the same
integers and the same field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_5Fin IGBlueprint.Lib.N30_5FinFam
  IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_4FinJoi

variable {n : ℕ} {Ω : Type} {d : Survey n}

/-! ### Stages of one ray -/

/-- Every stage stopped at the exit number `K` is a stage. -/
theorem abs_et {p : Seed} {V : Window} {g : Ray} (h : Rg p V g) (a K : ℕ) :
    (g a).absolute (Ray.endTime V g K) = g (min a K) := by
  have key : ∀ {b c : ℕ}, b ≤ c → (g c).absolute (Ray.endTime V g b) = g b := fun {b c} hbc => by
    have h1 := consistent_read h.ex h.cons h.adm hbc
    have h2 : (g b).exitTime (exhauster V b) = (g c).exitTime (exhauster V b) := by
      conv_lhs => rw [← h1]
      exact (h.adm c).exitTime_restrict (h.ex.1 b).1.1 (exhausts_mono h.ex hbc)
    show (g c).absolute ((g b).exitTime (exhauster V b)) = _
    rw [h2]; exact h1
  rcases le_total a K with haK | hKa
  · rw [min_eq_left haK]
    have h1 := key (le_refl a)
    have h2 : Ray.endTime V g a ≤ Ray.endTime V g K := by
      have h1 := (h.adm K).exitTime_restrict (h.ex.1 a).1.1 (exhausts_mono h.ex haK)
      rw [consistent_read h.ex h.cons h.adm haK] at h1
      show (g a).exitTime _ ≤ (g K).exitTime _
      rw [h1]
      exact (h.adm K).le_exit (h.ex.1 a).1.1 (exhausts_mono h.ex haK)
    conv_lhs => rw [← h1]
    conv_rhs => rw [← h1]
    have h3 : ∀ s, min (Ray.endTime V g a) (min (Ray.endTime V g K) s) = min (Ray.endTime V g a) s := fun s => by
      rw [← min_assoc, min_eq_left h2]
    simp only [PlaneRay.absolute, PlaneRay.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext s <;> simp only [Function.comp_apply, h3]
  · rw [min_eq_right hKa]; exact key hKa

/-! ### The runs -/

variable (L : Finset (Fin n)) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray)

/-- The label number `i` of `L`. -/
def en (L : Finset (Fin n)) (i : Fin L.card) : Fin n := (L.equivFin.symm i : Fin n)

theorem en_mem (L : Finset (Fin n)) (i : Fin L.card) : en L i ∈ L := (L.equivFin.symm i).2

/-- The number of a label of `L`. -/
def nu (L : Finset (Fin n)) {l : Fin n} (hl : l ∈ L) : Fin L.card := L.equivFin ⟨l, hl⟩

theorem en_nu (L : Finset (Fin n)) {l : Fin n} (hl : l ∈ L) : en L (nu L hl) = l := by
  unfold en nu; rw [Equiv.symm_apply_apply]

/-- The complete rays with labels in `L`. -/
def rC : SurveyRun d L.card Ω := ⟨h, γ, fun _ i => ⟨en L i, .full, false⟩⟩

/-- The same rays up to the exits number `K`. -/
def rA (K : ℕ) : SurveyRun d L.card Ω := ⟨h, γ, fun x i => ⟨en L i, .cut (et d (γ x) (en L i) K), false⟩⟩

variable {L h γ} {K : ℕ}

theorem same_J {x : Ω} (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) :
    (rA (d := d) L h γ K).origin x = (rC (d := d) L h γ).origin x ∧
      (rA (d := d) L h γ K).J x = (rC (d := d) L h γ).J x := by
  have h0 : ∀ i : Fin L.card, Request.index ⟨en L i, .cut (et d (γ x) (en L i) K), false⟩ d.b.U d.z (γ x) =
      Request.index ⟨en L i, .full, false⟩ d.b.U d.z (γ x) := fun i => ix_cut hg _ _ _
  have h1 : (rA (d := d) L h γ K).origin x = (rC (d := d) L h γ).origin x := by
    unfold SurveyRun.origin Request.origin
    by_cases hU : d.b.U = ⊤
    · rw [ite_eq_left hU, ite_eq_left hU]
      show (match (List.ofFn fun i => (⟨en L i, .cut (et d (γ x) (en L i) K), false⟩ : Request n)).find? _ with
        | none => 0
        | some r => r.index d.b.U d.z (γ x)) = match (List.ofFn fun i => (⟨en L i, .full, false⟩ : Request n)).find? _ with
        | none => 0
        | some r => r.index d.b.U d.z (γ x)
      rcases Nat.eq_zero_or_pos L.card with hL | hL
      · have : IsEmpty (Fin L.card) := by rw [hL]; infer_instance
        have e : ∀ f : Fin L.card → Request n, List.ofFn f = [] := fun f => List.eq_nil_of_length_eq_zero (by simp [hL])
        rw [e, e]
      · have e : ∀ f : Fin L.card → Request n, (∀ i, (f i).atCut ≠ .seed) →
            (List.ofFn f).find? (fun r => r.atCut != .seed) = some (f ⟨0, hL⟩) := fun f hf => by
          obtain ⟨k, hk⟩ : ∃ k, L.card = k + 1 := ⟨L.card - 1, by omega⟩
          have h2 : (List.ofFn f)[0]? = some (f ⟨0, hL⟩) := by simp [hL]
          rcases hl : List.ofFn f with _ | ⟨r, l⟩
          · rw [hl] at h2; simp at h2
          · rw [hl] at h2
            have h3 : r = f ⟨0, hL⟩ := by simpa using h2
            rw [List.find?_cons_of_pos (by rw [h3]; simp [hf]), h3]
        rw [e _ fun i => by simp, e _ fun i => by simp]
        exact h0 _
    · rw [ite_eq_right hU, ite_eq_right hU]
  refine ⟨h1, funext fun i => ?_⟩
  unfold SurveyRun.J
  rw [h1]
  have a1 : (rA (d := d) L h γ K).active x i := by show RayCut.cut _ ≠ .seed; simp
  have a2 : (rC (d := d) L h γ).active x i := by show RayCut.full ≠ .seed; simp
  rw [ite_eq_left a1, ite_eq_left a2]
  exact congrArg (· - _) (h0 i)

theorem same_field {x : Ω} (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) :
    (rA (d := d) L h γ K).field x = (rC (d := d) L h γ).field x := by
  unfold SurveyRun.field
  rw [(same_J hg).1]; rfl

/-! ### Records and codes -/

/-- The codes of the rays in a record of `L.card` entries. -/
def unz (L : Finset (Fin n)) [NeZero n] (R : Reports n) : Cod n :=
  fun l a => if hl : l ∈ L then rayCode ((entry R (nu L hl)).2.2.2 a) else default

/-- The record of complete rays. -/
def zC (L : Finset (Fin n)) (c : Cod n) : Reports n :=
  List.ofFn fun i : Fin L.card => (en L i, .full, false, fun a => rayDecode (c (en L i) a))

/-- The exit of a coded ray. -/
def exC (d : Survey n) (l : Fin n) (K : ℕ) (v : RayPath) : ℝ :=
  onGood (fun e => e.exitTime (exhauster (around d.b.U (d.z l)) K)) (rayDecode v)

/-- The record of rays up to the exits number `K`. -/
def zA (d : Survey n) (L : Finset (Fin n)) (K : ℕ) (a : Cod n) : Reports n :=
  List.ofFn fun i : Fin L.card => (en L i, .cut (exC d (en L i) K (a (en L i) K)), false, fun b => rayDecode (a (en L i) b))

theorem measurable_exC (l : Fin n) (K : ℕ) : Measurable (exC d l K) :=
  (measurable_onGood (N22_1Fin.measurable_exitTime _)).comp measurable_rayDecode

theorem measurable_cod (l : Fin n) (a : ℕ) : Measurable fun c : Cod n => c l a :=
  (measurable_pi_apply a).comp (measurable_pi_apply l)

variable [NeZero n]

theorem measurable_unz : Measurable (unz (n := n) L) := by
  refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun a => ?_
  unfold unz
  by_cases hl : l ∈ L
  · simp only [hl, dite_true]
    exact measurable_rayCode.comp ((measurable_pi_apply a).comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
      (measurable_entry _)))
  · simp only [hl, dite_false]; exact measurable_const

theorem measurable_zC : Measurable (zC (n := n) L) :=
  measurable_ofFn fun _ => measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (measurable_pi_iff.2 fun a => measurable_rayDecode.comp (measurable_cod _ a))))

theorem measurable_zA : Measurable (zA d L K) :=
  measurable_ofFn fun _ => measurable_const.prodMk ((measurable_cutOf.comp ((measurable_exC _ _).comp (measurable_cod _ _))).prodMk
    (measurable_const.prodMk (measurable_pi_iff.2 fun a => measurable_rayDecode.comp (measurable_cod _ a))))

section Point

variable {x : Ω} (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i))
include hg

omit [NeZero n] in
theorem dec_cc {l : Fin n} (hl : l ∈ L) (a : ℕ) :
    rayDecode (cc d L (γ x) l a) = (γ x l a).addIndex (-ixf d (γ x) l) := by
  unfold cc
  rw [ite_eq_left hl]
  exact rayDecode_rayCode (good_addIndex ((hg l).adm a).good _)

omit [NeZero n] in
theorem zC_eq : zC L (cc d L (γ x)) = (rC (d := d) L h γ).Z x := by
  show _ = Schedule.record _ _ (γ x) _ _
  rw [record_eq]
  refine congrArg List.ofFn (funext fun i => ?_)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun a => ?_)))
  exact dec_cc hg (en_mem L i) a

omit [NeZero n] in
theorem zA_eq : zA d L K (ac K (cc d L (γ x))) = (rA (d := d) L h γ K).Z x := by
  show _ = Schedule.record _ _ (γ x) _ _
  rw [record_eq]
  refine congrArg List.ofFn (funext fun i => ?_)
  have hi := en_mem L i
  have h1 : exC d (en L i) K (ac K (cc d L (γ x)) (en L i) K) = et d (γ x) (en L i) K := by
    unfold exC ac
    rw [min_self, dec_cc hg hi]
    exact onGood_eq (f := fun e => e.exitTime (exhauster (around d.b.U (d.z (en L i))) K))
      (good_addIndex ((hg _).adm K).good _)
  refine Prod.ext rfl (Prod.ext (congrArg RayCut.cut h1) (Prod.ext rfl (funext fun a => ?_)))
  show rayDecode (cc d L (γ x) (en L i) (min a K)) = ((γ x (en L i) a).absolute (et d (γ x) (en L i) K)).addIndex
    (-(Request.index ⟨en L i, .cut (et d (γ x) (en L i) K), false⟩ d.b.U d.z (γ x)))
  rw [dec_cc hg hi, ix_cut hg]
  exact congrArg (fun e : PlaneRay => e.addIndex _) (abs_et (hg _) a K).symm

theorem unz_C : unz L ((rC (d := d) L h γ).Z x) = cc d L (γ x) := by
  rw [← zC_eq (h := h) hg]
  funext l a
  unfold unz
  by_cases hl : l ∈ L
  · rw [dite_eq_left hl, zC, entry_ofFn, en_nu]
    show rayCode (rayDecode (cc d L (γ x) l a)) = _
    rw [dec_cc hg hl]; unfold cc; rw [ite_eq_left hl]
  · rw [dite_eq_right hl]; unfold cc; rw [ite_eq_right hl]

theorem unz_A : unz L ((rA (d := d) L h γ K).Z x) = ac K (cc d L (γ x)) := by
  rw [← zA_eq (h := h) hg]
  funext l a
  unfold unz
  by_cases hl : l ∈ L
  · rw [dite_eq_left hl, zA, entry_ofFn, en_nu]
    show rayCode (rayDecode (cc d L (γ x) l (min a K))) = _
    rw [dec_cc hg hl]; unfold ac cc; rw [ite_eq_left hl]
  · rw [dite_eq_right hl]; unfold ac cc; rw [ite_eq_right hl]

end Point

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- The rays up to their exits form a compact geometric run. -/
theorem geo_cuts (hs : d.samples P h γ) : ∀ (m : ℕ) (e : Fin m → Fin n),
    Geo P (⟨h, γ, fun x i => ⟨e i, .cut (et d (γ x) (e i) K), false⟩⟩ : SurveyRun d m Ω)
  | 0, _ => ⟨hs, ⟨aemeasurable_pi_iff.2 fun j => j.elim0, fun j => j.elim0⟩, ae_of_all _ fun _ j => j.elim0⟩
  | m + 1, e => by
    have ih := geo_cuts hs m fun i => e i.castSucc
    have h1 := (kn_exit (r := (⟨h, γ, fun x i => ⟨e i.castSucc, .cut (et d (γ x) (e i.castSucc) K), false⟩⟩ :
      SurveyRun d m Ω)) hs ih.meas (e (Fin.last m)) K).geo ih
    convert h1 using 1
    unfold snocRun
    refine congrArg (SurveyRun.mk h γ) (funext fun x => funext fun l => ?_)
    refine Fin.lastCases ?_ (fun l => ?_) l
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]

theorem geo_A (hs : d.samples P h γ) : Geo P (rA (d := d) L h γ K) := geo_cuts hs _ _

/-- The fixed schedule of complete rays is adapted. -/
theorem adapted_C (hs : d.samples P h γ) : Schedule.adapted d.b.U d.z P γ (rC (d := d) L h γ).s .all := by
  obtain ⟨hγ, hrg⟩ := ae_rays hs
  let s : Schedule n L.card := fun i => ⟨en L i, .full, false⟩
  refine ⟨aemeasurable_const, fun k => ?_⟩
  obtain ⟨F, hF, hFe⟩ := exists_old d.b.U d.z (m := L.card) k
  obtain ⟨N, hN, hNe⟩ := exists_now d.b.U d.z (m := L.card) k
  have hold : AEMeasurable (fun x => Request.report d.b.U d.z (γ x) ((List.ofFn s).take k) .all) P :=
    (hF.comp_aemeasurable (hγ.prodMk aemeasurable_const)).congr (hrg.mono fun x hx => hFe _ (gfam_of_rg hx) s)
  have hnow : AEMeasurable (fun x => Request.report d.b.U d.z (γ x) (nowL s k .full) .all) P :=
    (hN.comp_aemeasurable ((hγ.prodMk aemeasurable_const).prodMk aemeasurable_const)).congr
      (hrg.mono fun x hx => hNe _ (gfam_of_rg hx) s _)
  refine ⟨ae_of_all _ fun x => trivial, ⟨hold, fun _ => (en L k, false), measurable_const, ae_of_all _ fun x => ?_⟩,
    ⟨hnow, fun _ => false, measurable_const, ae_of_all _ fun x => rfl⟩, fun t => ?_⟩
  · show _ = (en L k, decide (RayCut.full = .seed)); simp
  · refine known_iff.2 ⟨⋂ l, N30_5FinMk.seesExit d.b.U d.z k l, MeasurableSet.iInter fun l =>
      N30_5FinMk.measurableSet_seesExit _ _, hrg.mono fun x hx => ?_⟩
    rw [mem_iInter]
    have h1 : ∀ l, Request.report d.b.U d.z (γ x) ((List.ofFn s).take k ++ [⟨en L k, .cut t, true⟩]) .all ∈
        N30_5FinMk.seesExit d.b.U d.z k l ↔ N30_5FinMk.et d.b.U d.z (γ x) (en L k) l ≤ t := fun l =>
      N30_5FinMk.mem_seesExit hx _ _ t true k l (by simp [k.2.le])
    refine Iff.trans ?_ (forall_congr' h1).symm
    show ¬ Ray.live (around d.b.U (d.z (en L k))) (γ x (en L k)) t ↔ _
    rw [N30_5FinHel.live_iff (hx _), not_lt]
    show (⨆ l, (Ray.endTime (around d.b.U (d.z (en L k))) (γ x (en L k)) l : EReal)) ≤ t ↔ _
    rw [iSup_le_iff]
    exact forall_congr' fun l => EReal.coe_le_coe_iff

end IGBlueprint.Lib.N30_5FinMix
