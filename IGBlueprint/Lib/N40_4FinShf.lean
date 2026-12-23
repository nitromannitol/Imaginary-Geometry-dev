import IGBlueprint.Lib.N40_4FinDefs
import IGBlueprint.Lib.N40_2RepOpen

/-!
# Node 40.4: the run of a field shifted by periods

`twin`: a pair which describes a held ray of `g` gives a pair which describes the turned held ray of the shifted field.
`turned_change`: so a change commutes with the turn. `shiftStep`: the run of the shifted field is the turned run.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N22_1Fin (SamePast)
open IGBlueprint.Lib.N29_1 (cutExteriorField)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}
  {c c' : HeldRay} {x : St × DiskField}

/-- The function which does not tilt. -/
abbrev Θ₀ : St → DiskField := fun _ => 0

/-- The shifted field. -/
abbrev sh (p : Seed) (m : ℤ) (g : PlaneField) : PlaneField := sld p m (fun _ => 0) g

theorem sh_eq (m : ℤ) : sh p (-m) g = shift g (m * p.r) := by
  show shift (g + regular ⊤ fun _ => 0) _ = _
  rw [N25_2.regular_zero, add_zero]; congr 1; push_cast; ring

theorem zero_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : ℂ => (0:ℝ)) := contDiff_const
theorem zero_cpt : HasCompactSupport (fun _ : ℂ => (0:ℝ)) := HasCompactSupport.zero
theorem tsup0 : tsupport (fun _ : ℂ => (0:ℝ)) = ∅ := tsupport_eq_empty_iff.2 rfl

theorem lifts0 : Lifts (fun _ => 0) Θ₀ := fun S j y e _ => by
  have h : lft e y.2.2.1 (fun _ => 0) = fun _ => 0 := by funext w; unfold lft; split_ifs <;> rfl
  rw [h, N25_2.regular_zero]

/-- The states whose twin does not follow. -/
abbrev loose0 (F : CircleWord → DiskField → Radial) (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (m : ℤ) :=
  loose F p S j (tsupport fun _ : ℂ => (0:ℝ)) m Θ₀

theorem cis_turn (a : ℝ) (m : ℤ) : cis (a + 2 * π * m) = cis a := by
  unfold cis
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  push_cast; ring

theorem addU (e : PlaneRay) (m : ℤ) (t : ℝ) : (e.addIndex (-m)).U t = e.U t - 2 * π * m := by
  show e.U t + ((-m : ℤ) : ℝ) * fullTurn = _
  unfold fullTurn; push_cast; ring

/-- **The twin describes the turned held ray.** -/
theorem twin (h : Inv F p g S j θ c x) (hs : N40_2Rep.Stage p S j θ) {m : ℤ} (hx : x ∉ loose0 F p S j m)
    (hn : RayNice (c.e.addIndex (-m))) :
    Inv F p (sh p m g) S j θ (turned (-m) c) (tau p m Θ₀ x) := by
  have hd (A : Set ℂ) : Disjoint (tsupport fun _ : ℂ => (0:ℝ)) A := by rw [tsup0]; exact Set.empty_disjoint _
  have hfo := N40_2Rep.follow (b := x.2) h.held h.ok.frm zero_cpt hx (hd _)
  have hW (u : ℝ≥0) := (hfo.2 u (hd _) u le_rfl).1
  have hV (u : ℝ≥0) := (hfo.2 u (hd _) u le_rfl).2
  have hlift := lifts0 _ _ _ _ h.held
  have hj := hs.shp.lt
  refine ⟨⟨gen_addIndex h.held.gen _, hn, fun t => ?_, fun t => h.held.X t, ?_, fun y hy => ?_, ordered_tw.2 h.held.ord,
      (shape_tw _ _).trans h.held.shp⟩, ⟨hfo.1, fills_twin h.held hlift h.ok.fil zero_smooth zero_cpt (hd _)⟩, ?_, ?_,
      h.stages, h.len, h.angle, fun u => ?_⟩
  · show x.1.1 t - 2 * π * m = (c.e.addIndex (-m)).U (min t x.1.2.2.1)
    rw [addU, h.held.U t]
  · show x.1.2.2.2.2.w + 2 * π * m = -(c.e.addIndex (-m)).U x.1.2.2.1
    rw [addU, h.held.w]; ring
  · show y.1 = -(c.e.addIndex (-m)).U x.1.2.2.1 - c.e.X x.1.2.2.1
    have hy' : (x.1.2.2.2.2.data.map fun z => (z.1 + 2 * π * m, z.2))[j]? = some y := hy
    rw [List.getElem?_map, Option.map_eq_some_iff] at hy'
    obtain ⟨z, hz, rfl⟩ := hy'
    rw [addU]
    show z.1 + _ = _
    rw [h.held.v z hz]; ring
  · have e1 := h.ext
    have h1 := congrArg PlaneRay.U e1
    have h2 := congrArg PlaneRay.X e1
    have h3 := congrArg PlaneRay.η e1
    refine N40_2Rep.ray_eq (Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (funext fun t => ?_)))
    · have k := congrFun h1 t
      show (if t < x.1.2.2.1 then (c.e.addIndex (-m)).U t else
        -(rd F (tau p m Θ₀ x)).W (t - x.1.2.2.1).toNNReal) = (c.e.addIndex (-m)).U t
      rw [addU]
      change (if t < x.1.2.2.1 then c.e.U t else -(rd F x).W (t - x.1.2.2.1).toNNReal) = c.e.U t at k
      split_ifs at k ⊢ with ht
      · rfl
      · rw [← k, show (rd F (tau p m Θ₀ x)).W _ = _ from hW _]; show -((rd F x).W _ + _) = _; ring
    · have k := congrFun h2 t
      show (if t < x.1.2.2.1 then c.e.X t else
        (rd F (tau p m Θ₀ x)).W (t - x.1.2.2.1).toNNReal - (rd F (tau p m Θ₀ x)).V j (t - x.1.2.2.1).toNNReal) = c.e.X t
      change (if t < x.1.2.2.1 then c.e.X t else
        (rd F x).W (t - x.1.2.2.1).toNNReal - (rd F x).V j (t - x.1.2.2.1).toNNReal) = c.e.X t at k
      split_ifs at k ⊢ with ht
      · rfl
      · rw [← k, show (rd F (tau p m Θ₀ x)).W _ = _ from hW _, show (rd F (tau p m Θ₀ x)).V j _ = _ from hV _ j hj]
        show (rd F x).W _ + _ - ((rd F x).V j _ + _) = _; ring
    · have k := congrFun h3 t
      have ht' : (rd F (tau p m Θ₀ x)).tip = (rd F x).tip :=
        (N20_0.radial_geometry_of_cis fun u => by rw [show (rd F (tau p m Θ₀ x)).W u = _ from hW u]; exact cis_turn _ m).2.2.2
      have hi : (c.e.addIndex (-m)).inv x.1.2.2.1 = c.e.inv x.1.2.2.1 := rfl
      show (if t < x.1.2.2.1 then c.e.η t else
        value ((c.e.addIndex (-m)).inv x.1.2.2.1 (pt ((rd F (tau p m Θ₀ x)).tip (t - x.1.2.2.1).toNNReal)))) = c.e.η t
      rw [ht', hi]; exact k
  · have h1 := twin_cut (m := m) h.held hlift h.fld zero_smooth.continuous zero_cpt
      (e' := c.e.addIndex (-m)) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [← sld_shift] at h1
    exact h1
  · have h2 := h.marks u
    show tw (-(2 * π * ((-m : ℤ) : ℝ))) (c.marks (x.1.2.2.1 + u)) = (rd F (tau p m Θ₀ x)).atCut (tw (2 * π * m) x.1.2.2.2.2) u
    rw [h2, atCut_eq_wd ((shape_tw _ _).trans h.held.shp), atCut_eq_wd h.held.shp,
      show -(2 * π * ((-m : ℤ) : ℝ)) = 2 * π * m by push_cast; ring, tw_wd]
    exact (wd_congr (hW u) fun i hi => hV u i hi).symm

/-- **The held ray of the twin is the turned held ray.** -/
theorem eq_turned (h : Inv F p g S j θ c x) (hs : N40_2Rep.Stage p S j θ) {m : ℤ} (hx : x ∉ loose0 F p S j m)
    (h' : Inv F p (sh p m g) S j θ c' (tau p m Θ₀ x)) (hm : ∀ r < x.1.2.2.1, c'.marks r = tw (2 * π * m) (c.marks r))
    (hd : c'.done = c.done) : c' = turned (-m) c := by
  have hdj (A : Set ℂ) : Disjoint (tsupport fun _ : ℂ => (0:ℝ)) A := by rw [tsup0]; exact Set.empty_disjoint _
  have hfo := N40_2Rep.follow (b := x.2) h.held h.ok.frm zero_cpt hx (hdj _)
  have hW (u : ℝ≥0) : (rd F (tau p m Θ₀ x)).W u = (rd F x).W u + 2 * π * m := (hfo.2 u (hdj _) u le_rfl).1
  have hV (u : ℝ≥0) : ∀ i < S.length, (rd F (tau p m Θ₀ x)).V i u = (rd F x).V i u + 2 * π * m :=
    (hfo.2 u (hdj _) u le_rfl).2
  have sp {r : ℝ} (hr : x.1.2.2.1 ≤ r) : ∃ u : ℝ≥0, r = x.1.2.2.1 + u :=
    ⟨(r - x.1.2.2.1).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hr)]; ring⟩
  have hU : c'.e.U = (c.e.addIndex (-m)).U := funext fun r => by
    rw [addU]
    by_cases hr : r ≤ x.1.2.2.1
    · have h1 := h.held.U r
      have h2 : x.1.1 r - 2 * π * m = c'.e.U (min r x.1.2.2.1) := h'.held.U r
      rw [min_eq_left hr] at h1 h2; rw [← h2, h1]
    · obtain ⟨u, rfl⟩ := sp (not_le.1 hr).le
      have h2 : c'.e.U (x.1.2.2.1 + u) = -(rd F (tau p m Θ₀ x)).W u := h'.driver u
      rw [h2, h.driver, hW]; ring
  have hX : c'.e.X = c.e.X := funext fun r => by
    by_cases hr : r ≤ x.1.2.2.1
    · have h1 := h.held.X r
      have h2 : x.1.2.1 r = c'.e.X (min r x.1.2.2.1) := h'.held.X r
      rw [min_eq_left hr] at h1 h2; rw [← h2, h1]
    · obtain ⟨u, rfl⟩ := sp (not_le.1 hr).le
      have h2 : c'.e.X (x.1.2.2.1 + u) = (rd F (tau p m Θ₀ x)).W u - (rd F (tau p m Θ₀ x)).V j u := h'.gap u
      rw [h2, h.gap, hW, hV u j hs.shp.lt]; ring
  have hη : c'.e.η = c.e.η := by
    rw [← N20_0.exteriorTipM_eq_generated h'.held.gen, hU]
    exact N20_0.exteriorTipM_eq_generated (gen_addIndex h.held.gen (-m))
  have hM : c'.marks = fun r => tw (-(2 * π * ((-m : ℤ) : ℝ))) (c.marks r) := funext fun r => by
    rw [show -(2 * π * ((-m : ℤ) : ℝ)) = 2 * π * m by push_cast; ring]
    rcases lt_or_ge r x.1.2.2.1 with hr | hr
    · exact hm r hr
    · obtain ⟨u, rfl⟩ := sp hr
      have h2 : c'.marks (x.1.2.2.1 + u) = (rd F (tau p m Θ₀ x)).atCut (tau p m Θ₀ x).1.2.2.2.2 u := h'.marks u
      rw [h2, h.marks u, atCut_eq_wd h'.held.shp, atCut_eq_wd h.held.shp, tw_wd]
      exact wd_congr (hW u) fun i hi => hV u i hi
  have he : c'.e = c.e.addIndex (-m) := ray_eq (Prod.ext hU (Prod.ext hX hη))
  have hst : c'.stages = c.stages := h'.stages.trans h.stages.symm
  have ha := h'.angle.trans h.angle.symm
  obtain ⟨_, _, _, _, _⟩ := c'
  simp only at he hst hM ha hd
  subst he hst hM ha hd; rfl

/-- **A change commutes with the turn.** -/
theorem turned_change {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)} {m : ℤ} (hB : Covers F p (fun _ => 0) Θ₀ m B)
    (h : Inv F p g S j θ c x) (h' : Inv F p (sh p m g) S j θ (turned (-m) c) (tau p m Θ₀ x)) (hs : N40_2Rep.Stage p S j θ)
    (hx : x ∉ B S j) (i : Chg) {t : ℝ} (ht : i.1.1 c.stages c.e = some t) (hlt : x.1.2.2.1 < t) {n : ℕ}
    (hn : t ≤ x.1.2.2.1 + n) (hx' : nxP F p S j θ i n x ∉ B (turnS S (dlt p θ i.1.2)) (j + 1)) :
    Inv F p g (turnS S (dlt p θ i.1.2)) (j + 1) i.1.2 (changeF F c p g t i.1.2) (nxP F p S j θ i n x) ∧
    Inv F p (sh p m g) (turnS S (dlt p θ i.1.2)) (j + 1) i.1.2 (turned (-m) (changeF F c p g t i.1.2))
      (tau p m Θ₀ (nxP F p S j θ i n x)) ∧
    changeF F (turned (-m) c) p (sh p m g) t i.1.2 = turned (-m) (changeF F c p g t i.1.2) := by
  obtain ⟨v, hv, e1, e2, h2⟩ := h.change hs i ht hlt hn hB.ok hx'
  set x' := nxP F p S j θ i n x
  have hdj (A : Set ℂ) : Disjoint (tsupport fun _ : ℂ => (0:ℝ)) A := by rw [tsup0]; exact Set.empty_disjoint _
  have hxl : x ∉ loose0 F p S j m := fun h3 => hx (hB.loose _ _ h3)
  have hxl' : x' ∉ loose0 F p (turnS S (dlt p θ i.1.2)) (j + 1) m := fun h3 => hx' (hB.loose _ _ h3)
  have hfo := (N40_2Rep.follow (b := x.2) h.held h.ok.frm zero_cpt hxl (hdj _)).2 v (hdj _)
  have hy := h.held_next hs e1
  have hsv : x'.1.2.2.1 = t := by rw [e1]; exact hv
  have hlift := lifts0 _ _ _ _ hy
  have g1 : (tau p m Θ₀ x').1 = nxt S j (dlt p θ i.1.2) θ (tau p m Θ₀ x).1 (rd F (tau p m Θ₀ x)) v := by
    show twS m x'.1 = _
    rw [e1]; exact twS_nxt hs.shp.lt _ _ hfo
  have g2 : cutExteriorField p (turned (-m) c).e (tau p m Θ₀ x').1.2.2.1 (shift (sh p m g) (i.1.2 * p.σ)) =
      restrictField punctured (tau p m Θ₀ x').2 := by
    rw [sld_shift]
    exact twin_cut hy hlift (h.cut_next e1 e2) zero_smooth.continuous zero_cpt
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have g3 : Ok F (turnS S (dlt p θ i.1.2)) (j + 1) (tau p m Θ₀ x') :=
    ⟨(N40_2Rep.follow (b := x'.2) hy h2.ok.frm zero_cpt hxl' (hdj _)).1,
      fills_twin hy hlift h2.ok.fil zero_smooth zero_cpt (hdj _)⟩
  have h3 := h'.step' hs g1 g2 g3
  rw [show (tau p m Θ₀ x).1.2.2.1 + (v : ℝ) = t from hv] at h3
  have h4 := eq_turned h2 (hs.next i.2.2) hxl' h3 (fun r hr => by
    rw [hsv] at hr
    rw [changeF_marks_lt hr, changeF_marks_lt hr]
    show tw (-(2 * π * ((-m : ℤ) : ℝ))) _ = _
    congr 1; push_cast; ring) rfl
  exact ⟨h2, h4 ▸ h3, h4⟩

/-- **The changes of a plan commute with the turn.** -/
theorem turned_run {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)} {m : ℤ} (hB : Covers F p (fun _ => 0) Θ₀ m B)
    (L : List Chg) : ∀ (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (c : HeldRay) (x : St × DiskField), N40_2Rep.Stage p S j θ →
      Inv F p g S j θ c x → Inv F p (sh p m g) S j θ (turned (-m) c) (tau p m Θ₀ x) → c.done = false →
      Trk F p B L S j θ x → (∀ i ∈ L.head?, ∀ t, i.1.1 c.stages c.e = some t → x.1.2.2.1 < t) →
      runL F p (sh p m g) L (turned (-m) c) = turned (-m) (runL F p g L c) := by
  induction L with
  | nil => exact fun _ _ _ _ _ _ _ _ _ _ _ => rfl
  | cons i L ih =>
    intro S j θ c x hs h h' hd ht hlt
    have hsp (t : ℝ) : SamePast (turned (-m) c).e (c.e.addIndex (-m)) t := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have hsy (t : ℝ) := stop_sync i.2.1 (l := c.stages) (hsp t) (t := t) le_rfl
    rw [runL_cons, runL_cons]
    rcases e : i.1.1 c.stages c.e with _ | t
    · have e' : i.1.1 (turned (-m) c).stages (turned (-m) c).e = none := by
        rcases e2 : i.1.1 (turned (-m) c).stages (turned (-m) c).e with _ | t
        · rfl
        · have := (hsy t).2 e2; rw [e] at this; exact absurd this (by simp)
      rw [step_none i hd e, step_none i (c := turned (-m) c) hd e', runL_done L rfl, runL_done L rfl]; rfl
    · have e' : i.1.1 (turned (-m) c).stages (turned (-m) c).e = some t := (hsy t).1 e
      rw [step_some i hd e, step_some i (c := turned (-m) c) hd e']
      have h1 := hlt i rfl t e
      obtain ⟨n, hn⟩ := exists_nat_ge (t - x.1.2.2.1)
      obtain ⟨k1, k2, k3⟩ := turned_change hB h h' hs ht.1 i e h1 (n := n) (by linarith) (ht.2 n).here
      rw [k3]
      refine ih _ _ _ _ _ (hs.next i.2.2) k1 k2 rfl (ht.2 n) fun k _ s hks => ?_
      refine k.2.1.2.1 _ _ _ hks (θ, (nxP F p S j θ i n x).1.2.2.1) ?_
      rw [k1.stages]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- **The start of the shifted field.** -/
theorem start_turned (hp : p.sector K) (θ : ℝ) :
    ∀ᵐ h ∂wpField p.r, (∀ i : ℤ, RayNice ((originRay p θ h.rep).addIndex i)) ∧
      ∀ m : ℤ, HeldRay.start p (shift h.rep (m * p.r)) θ = turned m (HeldRay.start p h.rep θ) := by
  have hpg := hp.2.2.1
  have hq := sector_q_lt hp
  have hr := N21_2.seed_r_pos hpg
  have hF := planeVersion_spec hpg hq
  set cc := θ * p.σ
  have h1 : ∀ᵐ h ∂wpField p.r, (planeVersion p (h.raise cc)).generated ∧
      ∀ i : ℤ, RayNice ((planeVersion p (h.raise cc)).addIndex i) := by
    have h0 : ∀ᵐ y ∂wpField p.r, (planeVersion p y).generated ∧ ∀ i : ℤ, RayNice ((planeVersion p y).addIndex i) := by
      have h : ∀ᵐ x ∂entrance p, x.1.generated ∧ ∀ i : ℤ, RayNice (x.1.addIndex i) := by
        filter_upwards [(N24_5.Closed.isEntrance hpg).2.2.1, ae_rayNice hp] with x h1 h2 using ⟨fun t => (h1.2 t).1, h2⟩
      rw [N29_2Closed.entrance_eq_map hpg hF] at h
      exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h
    rw [← N29_1.wpField_map_raise hpg cc] at h0
    exact ae_of_ae_map (N29_1.measurable_modField_raise hr cc).aemeasurable h0
  obtain ⟨I, hI, hIe⟩ := N29_2.exists_measurable_alignedIndex hpg
  filter_upwards [h1, (originRay_spec hpg hq θ).2] with h ⟨hg, hn⟩ ha
  set e := planeVersion p (h.raise cc) with he
  set j₀ := Classical.epsilon fun j => (e.addIndex j).aligned p (shift h.rep cc) with hj₀
  have ha' : (e.addIndex j₀).aligned p (shift h.rep cc) := ha
  have ho : originRay p θ h.rep = e.addIndex j₀ := rfl
  refine ⟨fun i => ?_, fun m => ?_⟩
  · have e1 : (e.addIndex j₀).addIndex i = e.addIndex (j₀ + i) := by
      unfold PlaneRay.addIndex
      simp only [PlaneRay.mk.injEq, and_true]
      funext s; push_cast; ring
    rw [ho, e1]; exact hn _
  · have e2 : shift (shift h.rep (m * p.r)) cc = shift (shift h.rep cc) (m * p.r) := by unfold shift; abel
    have e3 : reduceField p.r (shift (shift h.rep (m * p.r)) cc) = h.raise cc :=
      (N21_2.reduce_eq_iff.2 ⟨m, e2⟩).symm
    have h2 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated hg 0).1 ha' m
    rw [← e2] at h2
    have h3 : (e.addIndex (Classical.epsilon fun j => (e.addIndex j).aligned p (shift (shift h.rep (m * p.r)) cc))).aligned p
        (shift (shift h.rep (m * p.r)) cc) :=
      Classical.epsilon_spec (p := fun j => (e.addIndex j).aligned p (shift (shift h.rep (m * p.r)) cc)) ⟨_, h2⟩
    have h4 := (hIe _ _ hg _ h3).symm.trans (hIe _ _ hg _ h2)
    have h5 : originRay p θ (shift h.rep (m * p.r)) = (originRay p θ h.rep).addIndex m := by
      rw [ho]
      show (planeVersion p (reduceField p.r (shift (shift h.rep (m * p.r)) cc))).addIndex (Classical.epsilon fun j =>
        ((planeVersion p (reduceField p.r (shift (shift h.rep (m * p.r)) cc))).addIndex j).aligned p _) = _
      rw [e3, ← he, h4]
      unfold PlaneRay.addIndex
      simp only [PlaneRay.mk.injEq, and_true]
      funext s; push_cast; ring
    unfold HeldRay.start turned
    simp only [h5, HeldRay.mk.injEq, and_true, true_and]
    funext t
    show CircleWord.reciprocal (-((originRay p θ h.rep).U t + m * fullTurn))
        (-((originRay p θ h.rep).U t + m * fullTurn + (originRay p θ h.rep).X t)) p.ρ = tw _ (CircleWord.reciprocal
        (-(originRay p θ h.rep).U t) (-((originRay p θ h.rep).U t + (originRay p θ h.rep).X t)) p.ρ)
    rw [tw_reciprocal]
    unfold fullTurn
    congr 1 <;> ring

/-- **`ShiftStep` holds.** -/
theorem shiftStep : ShiftStep := by
  intro K p u hp hu
  have hF : Choice p fun a h => jointDisk p.q p.b ((p.C,a),h) := choice_jointDisk hp.2.2.1.1
  set F : CircleWord → DiskField → Radial := fun a h => jointDisk p.q p.b ((p.C,a),h)
  obtain ⟨L, hL⟩ := exists_changes hu
  let B : List (ℝ × ℤ) → ℕ → Set (St × DiskField) := fun S j => (badF F S j ∪ fillN p) ∪ ⋃ m : ℤ, loose0 F p S j m
  have hB : ∀ S j θ, N40_2Rep.Stage p S j θ → Nul p S j (B S j) := fun S j θ hs =>
    (nul_ok hp hF S j θ hs).union (Nul.iUnion fun m => nul_loose hF hp hs zero_smooth zero_cpt measurable_const
      (fun y e => lifts0 S j y e) m)
  have hc (m : ℤ) : Covers F p (fun _ => 0) Θ₀ m B := ⟨fun _ _ => subset_union_left,
    fun S j => (subset_iUnion (fun m => loose0 F p S j m) m).trans subset_union_right⟩
  filter_upwards [start_inv hp hu.1 hF, start_trk hp hu.1 hF hB L, start_turned hp u.first] with x h1 h3 ⟨h4, h5⟩ m
  rw [run_eq, run_eq]
  obtain ⟨n, -, hn⟩ := exists_early L (HeldRay.start p x.rep u.first) 0
  have h6 := twin (m := -m) (h1 n) (stage_one hu.1) (fun h => (h3 n).here ((hc (-m)).loose _ _ h)) (h4 _)
  rw [runF_eq hL, runF_eq hL, h5 m, ← sh_eq]
  rw [neg_neg] at h6
  have h7 := turned_run (hc (-m)) L _ _ _ _ _ (stage_one hu.1) (h1 n) (by rw [neg_neg]; exact h6) rfl (h3 n) hn
  rw [neg_neg] at h7
  exact h7

end IGBlueprint.Lib.N40_4Fin
