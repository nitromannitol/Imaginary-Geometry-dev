import IGBlueprint.Lib.N40_2RepOpen

/-!
# Node 40.2, repaired form: the run is a measurable function of the field

`exists_read`: the coordinates of the ray, the instructions and the words of the held ray at the end of a run are read by
Borel functions from the pair at the start and from the words before it. The cut-off of each change is a measurable integer.
`run_read`: so they are Borel functions of the plane field, up to a null set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode rayDecode_rayCode rayDecode_good measurable_rayCode measurable_rayDecode)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}
  {c : HeldRay} {x : St × DiskField} {Ω : Type} [MeasurableSpace Ω]

/-- Evaluation at a measurable integer. -/
theorem meas_index {α ι : Type} [MeasurableSpace α] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {n : Ω → ι}
    (hn : Measurable n) {y : ι → Ω → α} (hy : ∀ k, Measurable (y k)) : Measurable fun ω => y (n ω) ω :=
  (measurable_from_prod_countable_right (f := fun z : ι × Ω => y z.1 z.2) hy).comp (hn.prodMk measurable_id)

/-- The coordinates of the ray of a pair. -/
def extP (F : CircleWord → DiskField → Radial) (j : ℕ) (x : St × DiskField) : Crd := extC j x.1 (pth F x)

theorem measurable_extP (hF : Choice p F) : Measurable (extP F j) :=
  measurable_extC (y := Prod.fst) (d := fun x : St × DiskField => F x.1.2.2.2.2 x.2) j measurable_fst (measurable_rawF hF)

theorem measurable_nxP (hF : Choice p F) (i : Chg) (n : ℕ) : Measurable (nxP F p S j θ i n) :=
  (measurable_nxS hF (reads _ i.2.1) n _ _).prodMk (measurable_nxB hF (reads _ i.2.1) n _ _)

/-- The words of the held ray after a pair, as a function of the time. -/
def mkP (F : CircleWord → DiskField → Radial) (S : List (ℝ × ℤ)) (z : (St × DiskField) × ℝ) : CircleWord :=
  wd S ((pth F z.1).W (z.2 - z.1.1.2.2.1).toNNReal) fun i => (pth F z.1).V i (z.2 - z.1.1.2.2.1).toNNReal

theorem measurable_mkP (hF : Choice p F) : Measurable (mkP F S) := by
  have h1 : Measurable fun z : (St × DiskField) × ℝ => (z.2 - z.1.1.2.2.1).toNNReal :=
    (measurable_snd.sub measurable_fst.fst.snd.snd.fst).real_toNNReal
  have h2 : Measurable fun z : (St × DiskField) × ℝ => F z.1.1.2.2.2.2 z.1.2 := (measurable_rawF hF).comp measurable_fst
  exact measurable_wdS S (measurable_atRW h2 h1) fun i => measurable_atRV h2 h1 i

theorem Inv.crd_eq (h : Inv F p g S j θ c x) : crd c.e = extP F j x := by
  have hp : pth F x = rd F x := radC_of_mem h.ok.frm.reg.cont
  unfold extP
  rw [hp, h.held.extC_eq h.ok.frm, h.ext]

theorem Inv.good (h : Inv F p g S j θ c x) (hs : Stage p S j θ) : c.e ∈ N22_1Fin.Good := by
  have := h.held.glued_cont hs.shp.lt h.ok.frm
  rwa [h.ext] at this

theorem Inv.marks_eq (h : Inv F p g S j θ c x) {t : ℝ} (ht : x.1.2.2.1 ≤ t) : c.marks t = mkP F S (x, t) := by
  have hp : pth F x = rd F x := radC_of_mem h.ok.frm.reg.cont
  have h1 := h.marks (t - x.1.2.2.1).toNNReal
  rw [Real.coe_toNNReal _ (sub_nonneg.2 ht), add_sub_cancel, atCut_eq_wd h.held.shp] at h1
  rw [h1]; unfold mkP; rw [hp]

/-- **The end of a run is read from the pair at the start and from the words before it.** -/
theorem exists_read (hF : Choice p F) {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)}
    (hB : ∀ S j, badF F S j ∪ fillN p ⊆ B S j) (L : List Chg) :
    ∀ (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (X : Ω → St × DiskField) (R : Ω × ℝ → CircleWord), Stage p S j θ →
      Measurable X → Measurable R →
      ∃ (E : Ω → Crd) (A : Ω → Instructions) (M : Ω × ℝ → CircleWord), Measurable E ∧ Measurable A ∧ Measurable M ∧
        ∀ ω g c, Inv F p g S j θ c (X ω) → (∀ t, c.marks t = R (ω, t)) → c.done = false → Trk F p B L S j θ (X ω) →
          (∀ i ∈ L.head?, ∀ t, i.1.1 c.stages c.e = some t → (X ω).1.2.2.1 < t) →
          crd (runL F p g L c).e = E ω ∧ (runL F p g L c).stages = A ω ∧ ∀ t, (runL F p g L c).marks t = M (ω, t) := by
  classical
  induction L with
  | nil =>
    intro S j θ X R _ hX hR
    exact ⟨fun ω => extP F j (X ω), fun ω => (X ω).1.2.2.2.1, R, (measurable_extP hF).comp hX,
      hX.fst.snd.snd.snd.fst, hR, fun ω g c h hm _ _ _ => ⟨h.crd_eq, h.stages, hm⟩⟩
  | cons i L ih =>
    intro S j θ X R hs hX hR
    have hr := reads _ i.2.1
    set u : Ω → Instructions × Crd := fun ω => ((X ω).1.2.2.2.1, extP F j (X ω)) with hu
    have hum : Measurable u := hX.fst.snd.snd.snd.fst.prodMk ((measurable_extP hF).comp hX)
    have hT : Measurable fun ω => rdH i.1.1 i.2.1 (u ω) := hr.mh.comp hum
    set n : Ω → ℕ := fun ω => ⌈rdH i.1.1 i.2.1 (u ω) - (X ω).1.2.2.1⌉₊
    have hn : Measurable n := Nat.measurable_ceil.comp (hT.sub hX.fst.snd.snd.fst)
    let X' : Ω → St × DiskField := fun ω => nxP F p S j θ i (n ω) (X ω)
    have hX' : Measurable X' := meas_index
      (y := fun k ω => nxP F p S j θ i k (X ω)) hn fun k => (measurable_nxP hF i k).comp hX
    let R' : Ω × ℝ → CircleWord := fun z => if z.2 < (X' z.1).1.2.2.1 then R z else
      mkP F (turnS S (dlt p θ i.1.2)) (X' z.1, z.2)
    have hR' : Measurable R' := Measurable.ite (measurableSet_lt measurable_snd (hX'.comp measurable_fst).fst.snd.snd.fst) hR
      ((measurable_mkP hF).comp ((hX'.comp measurable_fst).prodMk measurable_snd))
    obtain ⟨E, A, M, hE, hA, hM, h0⟩ := ih _ _ _ X' R' (hs.next i.2.2) hX' hR'
    have hD : MeasurableSet (u ⁻¹' rdE i.1.1 i.2.1) := hum hr.mE
    refine ⟨fun ω => if ω ∈ u ⁻¹' rdE i.1.1 i.2.1 then E ω else extP F j (X ω),
      fun ω => if ω ∈ u ⁻¹' rdE i.1.1 i.2.1 then A ω else (X ω).1.2.2.2.1,
      fun z => if z.1 ∈ u ⁻¹' rdE i.1.1 i.2.1 then M z else R z, Measurable.ite hD hE ((measurable_extP hF).comp hX),
      Measurable.ite hD hA hX.fst.snd.snd.snd.fst, Measurable.ite (measurable_fst hD) hM hR, ?_⟩
    intro ω g c h hm hd ht hlt
    have hc : ((c.stages, crd c.e) : Instructions × Crd) = u ω := Prod.ext h.stages h.crd_eq
    rw [runL_cons]
    by_cases hω : ω ∈ u ⁻¹' rdE i.1.1 i.2.1
    · simp only [hω, ite_true]
      set t := rdH i.1.1 i.2.1 (u ω) with htd
      have e : i.1.1 c.stages c.e = some t := (hr.read _ _ (h.good hs) _).2 ⟨by rw [hc]; exact hω, by rw [hc]⟩
      rw [step_some i hd e]
      have h1 := hlt i rfl t e
      have hn' : t ≤ (X ω).1.2.2.1 + n ω := by
        have : t - (X ω).1.2.2.1 ≤ n ω := Nat.le_ceil _
        linarith
      obtain ⟨v, hv, e1, -, h2⟩ := h.change hs i e h1 hn' hB (ht.2 (n ω)).here
      have hsv : (X' ω).1.2.2.1 = t := by
        show (nxP F p S j θ i (n ω) (X ω)).1.2.2.1 = t
        rw [e1]; exact hv
      refine h0 ω g _ h2 (fun r => ?_) rfl (ht.2 (n ω)) fun k _ s hks => ?_
      · show _ = if r < (X' ω).1.2.2.1 then R (ω, r) else _
        by_cases hrt : r < (X' ω).1.2.2.1
        · rw [ite_eq_left hrt, ← hm]
          exact ite_eq_left (hrt.trans_eq hsv)
        · rw [ite_eq_right hrt]
          exact h2.marks_eq (not_lt.1 hrt)
      · refine k.2.1.2.1 _ _ _ hks (θ, (X' ω).1.2.2.1) ?_
        rw [h2.stages, hsv, e1, ← hv]
        exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · simp only [hω, ite_false]
      have e : i.1.1 c.stages c.e = none := by
        refine Option.eq_none_iff_forall_ne_some.2 fun s hs' => hω ?_
        have := ((hr.read _ _ (h.good hs) _).1 hs').1
        rwa [hc] at this
      rw [step_none i hd e, runL_done L rfl]
      exact ⟨h.crd_eq, h.stages, hm⟩

theorem measurable_crd : Measurable crd :=
  Measurable.prodMk (Measurable.of_eval fun t => N22_1Fin.measurable_rayU t)
    (Measurable.prodMk (Measurable.of_eval fun t => N22_1Fin.measurable_rayX t)
      (Measurable.of_eval fun t => N22_1Fin.measurable_rayη t))

/-- The words of a continuous ray are jointly measurable. -/
theorem measurable_lifted2 (ρ : ℝ) : Measurable fun z : PlaneRay × ℝ => (rayDecode (rayCode z.1)).lifted ρ z.2 := by
  have hm : Measurable fun e : PlaneRay => rayDecode (rayCode e) := measurable_rayDecode.comp measurable_rayCode
  have hU : Measurable fun z : ℝ × PlaneRay => (rayDecode (rayCode z.2)).U z.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t e => (rayDecode (rayCode e)).U t)
      (fun e => (rayDecode_good _).1) fun t => (N22_1Fin.measurable_rayU t).comp hm
  have hX : Measurable fun z : ℝ × PlaneRay => (rayDecode (rayCode z.2)).X z.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t e => (rayDecode (rayCode e)).X t)
      (fun e => (rayDecode_good _).2.2) fun t => (N22_1Fin.measurable_rayX t).comp hm
  exact ((N21_3.measurable_reciprocal ρ).comp (hU.neg.prodMk (hU.add hX).neg)).comp measurable_swap

/-- **The run is a measurable function of the field**, up to a null set. -/
theorem run_read (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∃ (E : WPField p.r → Crd) (A : WPField p.r → Instructions) (M : WPField p.r × ℝ → CircleWord),
      Measurable E ∧ Measurable A ∧ Measurable M ∧ ∀ᵐ x ∂wpField p.r,
        crd (runF F u p x.rep).e = E x ∧ (runF F u p x.rep).stages = A x ∧ ∀ t, (runF F u p x.rep).marks t = M (x, t) := by
  obtain ⟨L, hL⟩ := exists_changes hu
  have ho := originPart K p u.first hp hu.1
  have hX (n : ℕ) : AEMeasurable (startP p u.first n) (wpField p.r) :=
    (startMeasPart K p u.first n hp hu.1).1.prodMk (startMeasPart K p u.first n hp hu.1).2
  set e₀ : WPField p.r → PlaneRay := ho.1.mk _ with he₀
  have hm₀ : Measurable e₀ := ho.1.measurable_mk
  -- an integer before the first change
  obtain ⟨N, hN, hNe⟩ : ∃ N : WPField p.r → ℕ, Measurable N ∧ ∀ x, e₀ x ∈ N22_1Fin.Good → ∀ i ∈ L.head?, ∀ t,
      i.1.1 [] (e₀ x) = some t → -(N x : ℝ) < t := by
    rcases L with _ | ⟨i, L⟩
    · exact ⟨fun _ => 0, measurable_const, fun x _ i hi => by simp at hi⟩
    · have hr := reads _ i.2.1
      have h1 : Measurable fun x => rdH i.1.1 i.2.1 (([] : Instructions), crd (e₀ x)) :=
        hr.mh.comp (measurable_const.prodMk (measurable_crd.comp hm₀))
      refine ⟨fun x => ⌈-rdH i.1.1 i.2.1 (([] : Instructions), crd (e₀ x))⌉₊ + 1,
        (Nat.measurable_ceil.comp h1.neg).add_const 1, fun x hx k hk t ht => ?_⟩
      obtain rfl : i = k := by simpa using hk
      have h2 := ((hr.read _ _ hx t).1 ht).2
      have h3 := Nat.le_ceil (-rdH i.1.1 i.2.1 (([] : Instructions), crd (e₀ x)))
      show -((⌈-rdH i.1.1 i.2.1 (([] : Instructions), crd (e₀ x))⌉₊ + 1 : ℕ) : ℝ) < t
      rw [h2] at h3 ⊢
      push_cast; linarith
  let X : WPField p.r → St × DiskField := fun x => (hX (N x)).mk _ x
  have hXm : Measurable X := meas_index (y := fun n x => (hX n).mk _ x) hN fun n => (hX n).measurable_mk
  let R : WPField p.r × ℝ → CircleWord := fun z => (rayDecode (rayCode (e₀ z.1))).lifted p.ρ z.2
  have hR : Measurable R := (measurable_lifted2 p.ρ).comp ((hm₀.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨E, A, M, hE, hA, hM, h0⟩ := exists_read hF (B := fun S j => badF F S j ∪ fillN p) (fun _ _ => subset_rfl) L
    _ _ _ X R (stage_one hu.1) hXm hR
  refine ⟨E, A, M, hE, hA, hM, ?_⟩
  filter_upwards [start_inv hp hu.1 hF, start_trk hp hu.1 hF (nul_ok hp hF) L, ho.1.ae_eq_mk,
    ae_all_iff.2 fun n => (hX n).ae_eq_mk] with x h1 h2 h3 h4
  have e1 : X x = startP p u.first (N x) x := (h4 (N x)).symm
  have e2 : e₀ x = originRay p u.first x.rep := h3.symm
  have hg : e₀ x ∈ N22_1Fin.Good := by rw [e2]; exact (h1 0).good (stage_one hu.1)
  rw [runF_eq hL]
  refine h0 x x.rep _ (e1 ▸ h1 (N x)) (fun t => ?_) rfl (e1 ▸ h2 (N x)) fun i hi t ht => ?_
  · show (originRay p u.first x.rep).lifted p.ρ t = (rayDecode (rayCode (e₀ x))).lifted p.ρ t
    rw [rayDecode_rayCode hg, e2]
  · rw [e1]
    refine hNe x hg i hi t ?_
    rw [e2]; exact ht

end IGBlueprint.Lib.N40_2Rep
