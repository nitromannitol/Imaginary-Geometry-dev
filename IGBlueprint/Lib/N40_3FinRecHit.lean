import IGBlueprint.Lib.N40_3FinRecSet
import IGBlueprint.Lib.N40_3FinPerGeo
import IGBlueprint.Lib.N40_2RepFinal
import IGBlueprint.Lib.N29_2TipLogRead

/-!
# Node 40.3: arcs of a run after a fixed time

`run_arcs`: let `q` be a time after the last change of a run such that no mark is at the tip at this time. Then almost surely
the arcs of the ray which are new after `q` are represented for the field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)
open IGBlueprint.Lib.N22_1Fin (SamePast Adm Leaves onGood measurable_onGood measurable_exitRay onGood_eq)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N29_12Fin (Lab rs)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}

/-- The words with the weights `S` and no mark at the tip. -/
def OffE (S : List (ℝ × ℤ)) : Set CircleWord :=
  {a | ∀ i : Fin S.length, pl a i + 2 * π * ((S.get i).2 : ℝ) - a.w ∈ Ioo 0 (2 * π)}

theorem measurableSet_offE (S : List (ℝ × ℤ)) : MeasurableSet (OffE S) :=
  measurableSet_setOfPred.2 (Measurable.forall fun i => measurableSet_setOfPred.1
    ((((measurable_pl i).add_const _).sub RMk.measurable_cw) measurableSet_Ioo))

theorem offE_iff {a : CircleWord} (h : shape a = S) : a ∈ OffE S ↔ Off a := by
  subst h
  have hl : (shape a).length = a.data.length := by simp [shape]
  have key : ∀ i : Fin (shape a).length, pl a i + 2 * π * (((shape a).get i).2 : ℝ) - a.w = a.gap (finCongr hl i) := by
    intro i
    have hi : (i : ℕ) < a.data.length := hl ▸ i.2
    simp [pl, shape, CircleWord.gap, CircleWord.offset, CircleWord.v, CircleWord.turns, List.getElem?_eq_getElem hi]
    have h1 : (List.map Prod.snd a.data).get i = (a.data[(i : ℕ)]).2 := List.getElem_map ..
    rw [h1]; rfl
  constructor
  · intro H i
    have h1 := H (finCongr hl.symm i)
    rw [key] at h1; exact h1
  · intro H i
    rw [key]; exact H _

/-- Without marks at the tip the gap of the ray is inside the circle. -/
theorem gap_of_off (hs : N40_2Rep.Stage p S j θ) {y : St} {e : PlaneRay} (h : Held S j y e) (ho : Off y.2.2.2.2) :
    e.X y.2.2.1 ∈ Ioo 0 (2 * π) := by
  have hj := h.lt hs.shp.lt
  have h1 := h.v _ (List.getElem?_eq_getElem hj)
  have h2 := ho ⟨j, hj⟩
  have h3 : (y.2.2.2.2.data[j]).2 = (p.ρ, 1) := by
    have h4 := hs.shp.src
    rw [← h.shp] at h4
    simp only [shape, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at h4
    exact h4
  have h5 : y.2.2.2.2.gap ⟨j, hj⟩ = 2 * π - e.X y.2.2.1 := by
    show (y.2.2.2.2.data[j]).1 + 2 * π * (((y.2.2.2.2.data[j]).2.2 : ℤ) : ℝ) - y.2.2.2.2.w = _
    rw [h3, h1, h.w]; push_cast; ring
  rw [h5] at h2
  exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

theorem Held.of_st0 {y : St} {e : PlaneRay} (h : Held S j (N40_3Fin.st0 y) e) : Held S j y e :=
  ⟨h.gen, h.nice, h.U, h.X, h.w, h.v, h.ord, h.shp⟩

theorem ae_fl (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ x ∂wpField p.r, N40_2RepGrm.Fl (runF F u p x.rep).e :=
  (run_proper hp hF hu).mono fun _ h => N40_2RepGrm.fl_of_proper h.1 h.2

/-- The run is almost surely a measurable function with values in the continuous rays. -/
theorem exists_runM (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∃ f : WPField p.r → PlaneRay, Measurable f ∧ (∀ x, f x ∈ N22_1Fin.Good) ∧
      ∀ᵐ x ∂wpField p.r, (runF F u p x.rep).e = f x := by
  obtain ⟨E, A, M, hE, -, -, h1⟩ := run_read hp hF hu
  refine exists_goodray hE ?_
  filter_upwards [h1, run_good hp hF hu] with x h2 h5
  obtain ⟨-, S, j, θ, y, h3, h4⟩ := h5
  exact ⟨h2.1, h4.good h3⟩

theorem tde_trip (hs : N40_2Rep.Stage p S j θ) {g : PlaneField} {c : HeldRay} {x : St × DiskField}
    (h : Inv F p g S j θ c x) (v : St → ℝ≥0) :
    tde S (tco (trip F p S j v x)) = (st0 (trip F p S j v x).1, (trip F p S j v x).2) := by
  have hr : radC (rd F x) = rd F x := radC_of_mem h.ok.frm.reg.cont
  have h1 : Held S j (trip F p S j v x).1 c.e := by
    show Held S j (ctS S j (v x.1) x.1 (radC (rd F x))) c.e
    rw [hr]; exact Inv.later h hs _
  refine tde_tco (Held.cont_U h1) (Held.cont_X h1 (h.good hs).2.2) h1.shp ?_
  exact N21_2Fin.rest_mem_Cset (N21_2Fin.radC_mem _) _

/-- **The arcs of a run after a fixed time** without marks at the tip are represented. -/
theorem run_arcs (hp : p.sector K) (hk : flowing p.q) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) {L : Lab}
    (hL : L.ok ⊤) {ι : Type} [Countable ι] {w : ι → Window × Window} (hw : Basis (points ⊤) w) {V : Window}
    (hV : closure (bl L) ⊆ points V) (h0V : (0 : ℂ) ∈ points V) (hVc : IsCompact (closure (points V))) {q r v : ℝ}
    (hqr : q < r) (hrv : r < v) :
    ∀ᵐ x ∂wpField p.r, (runF F u p x.rep).stages ≠ [] → (∀ i ∈ (runF F u p x.rep).stages, i.2 ≤ q) →
      Off ((runF F u p x.rep).marks q) → (runF F u p x.rep).e.η q ∈ bl L →
      L.sh.log ((runF F u p x.rep).e.η q) = (runF F u p x.rep).e.tipLog q →
        Arcs p L V w q r v (runF F u p x.rep).e (shift x.rep ((runF F u p x.rep).angle * p.σ)) := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  obtain ⟨κ, hκ, W, hW, hE⟩ := run_ends hp hF hu
  obtain ⟨f, hf, hfg, hfe⟩ := exists_runM hp hF hu
  obtain ⟨M, hM, hMe⟩ := N29_2.exists_measurable_tipLog_at q
  have hz : L.sh.z = 0 := rfl
  have hcU : ∀ y ∈ bl L, y - L.sh.z ∈ points (⊤ : Window) := fun _ _ => trivial
  obtain ⟨S', hSm, hSe⟩ := N27_5Fin.exists_hitM (U := ⊤) (V := V) (N := ⊤) (p := p) (l := L.sh) (m := 0) hk hw rs hcU q hrv
    (O' := bl L) (D := bl L) isOpen_ball isOpen_ball subset_rfl
  have hv : Measurable fun y : St => (q - y.2.2.1).toNNReal := (measurable_const.sub measurable_snd.snd.fst).real_toNNReal
  set v₀ : St → ℝ≥0 := fun y => (q - y.2.2.1).toNNReal with hv₀
  let R : κ → WPField p.r → ExitPair ⊤ := fun k x => (onGood (fun e => e.exitRay V) (f x), shift x.rep ((W k).θ * p.σ))
  have hR : ∀ k, Measurable (R k) := fun k =>
    ((measurable_onGood (measurable_exitRay V)).comp hf).prodMk ((N25_2.measurable_add_fld _).comp (N21_2.measurable_rep hr))
  let A : κ → Set (WPField p.r) := fun k => (W k).E ∩ {x | ((W k).X x).1.2.2.1 ≤ q} ∩
    {x | (trip F p (W k).S (W k).j v₀ ((W k).X x)).1.2.2.2.2 ∈ OffE (W k).S} ∩ {x | (f x).η q ∈ bl L} ∩
    {x | L.sh.log ((f x).η q) = M (f x)} ∩ R k ⁻¹' S'ᶜ
  have hη : Measurable fun x => (f x).η q := (N22_1Fin.measurable_rayη q).comp hf
  have hlog : Measurable L.sh.log := by
    show Measurable fun w => Complex.log (N28_2Fin.ratC L.q - 0) + Complex.log ((w - 0) / (N28_2Fin.ratC L.q - 0)) +
      fullTurn * L.N * Complex.I
    exact (((Complex.measurable_log.comp ((measurable_id.sub_const _).div_const _)).const_add _).add_const _)
  have hA : ∀ k, MeasurableSet (A k) := fun k =>
    (((((W k).mE.inter (measurableSet_le (W k).mX.fst.snd.snd.fst measurable_const)).inter
      ((((measurable_trip hF hv).comp (W k).mX).fst.snd.snd.snd.snd) (measurableSet_offE _))).inter
      (hη isOpen_ball.measurableSet)).inter (measurableSet_eq_fun (hlog.comp hη) (hM.comp hf))).inter ((hR k) hSm.compl)
  have key : ∀ᵐ x ∂wpField p.r, ∀ k, x ∉ A k := by
    refine ae_all_iff.2 fun k => ?_
    refine transfer hp hF (W k) (hW k) hv (fun y hy => null_bad hp hk (W k).stage (W k).sum hL hw hV hqr hrv hy) (hA k) ?_
    filter_upwards [hE, hfe, ae_fl hp hF hu] with x h0 h2 h3
    have h1 := h0.2
    rintro ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩
    obtain ⟨h4, -⟩ := h1 k a1
    refine ⟨?_, tde_trip (W k).stage h4 v₀⟩
    set c := runF F u p x.rep with hc
    have hrr : radC (rd F ((W k).X x)) = rd F ((W k).X x) := radC_of_mem h4.ok.frm.reg.cont
    have ht : ((W k).X x).1.2.2.1 + ((v₀ ((W k).X x).1 : ℝ≥0) : ℝ) = q := by
      rw [hv₀]; simp only [Real.coe_toNNReal _ (sub_nonneg.2 (show _ ≤ q from a2))]; ring
    have htr : (trip F p (W k).S (W k).j v₀ ((W k).X x)).1 =
        ctS (W k).S (W k).j (v₀ ((W k).X x).1) ((W k).X x).1 (rd F ((W k).X x)) := by
      show ctS _ _ _ _ (radC _) = _; rw [hrr]
    have h5 : Held (W k).S (W k).j (trip F p (W k).S (W k).j v₀ ((W k).X x)).1 c.e := by
      rw [htr]; exact Inv.later h4 (W k).stage _
    have hoff := (offE_iff h5.shp).1 a3
    have hX : c.e.X q ∈ Ioo 0 (2 * π) := by
      have := gap_of_off (W k).stage h5 hoff
      rwa [show (trip F p (W k).S (W k).j v₀ ((W k).X x)).1.2.2.1 = q from ht] at this
    have hadm := h3.adm (p := p) h0V hVc
    have hlv := h3.lv h0V hVc
    refine ⟨c.e, shift x.rep ((W k).θ * p.σ), fun e he => ?_, Held.st0 h5, ht, hoff,
      ⟨new_of_good (goodPlane_of_nice h3.gen h3.ne h3.nice) hX, ?_, ?_⟩, hlv, hadm, fun H => a6 ?_⟩
    · have h6 := Inv.cnt h4 (W k).stage (v₀ ((W k).X x).1) (e := e) (htr ▸ Held.of_st0 he)
      rwa [ht] at h6
    · rw [h2]; exact a4
    · rw [← hMe _ h3.gen (h3.ne q), h2]; exact a5
    · have h7 : (R k x) = (c.e.exitRay V, shift x.rep ((W k).θ * p.σ)) := by
        refine Prod.ext ?_ rfl
        show onGood (fun e => e.exitRay V) (f x) = _
        rw [onGood_eq (f := fun e => e.exitRay V) (hfg x), h2]
      show R k x ∈ S'
      rw [h7]
      exact (hSe (c.e.exitRay V, shift x.rep ((W k).θ * p.σ)) hadm).2 ((arcs_exit hlv hqr hrv).2 H)
  filter_upwards [key, hE, hfe, ae_fl hp hF hu] with x k1 k0 h2 h3 b1 b2 b3 b4 b5
  obtain ⟨⟨k, hk1⟩, k2⟩ := k0
  obtain ⟨h4, hl⟩ := k2 k hk1
  set c := runF F u p x.rep with hc
  have a2 : ((W k).X x).1.2.2.1 ≤ q := by
    obtain ⟨i, hi, h5⟩ := hl (h4.stages ▸ b1)
    rw [← h5]; exact b2 i (h4.stages ▸ hi)
  have hrr : radC (rd F ((W k).X x)) = rd F ((W k).X x) := radC_of_mem h4.ok.frm.reg.cont
  have ht : ((W k).X x).1.2.2.1 + ((v₀ ((W k).X x).1 : ℝ≥0) : ℝ) = q := by
    rw [hv₀]; simp only [Real.coe_toNNReal _ (sub_nonneg.2 a2)]; ring
  have htr : (trip F p (W k).S (W k).j v₀ ((W k).X x)).1 =
      ctS (W k).S (W k).j (v₀ ((W k).X x).1) ((W k).X x).1 (rd F ((W k).X x)) := by
    show ctS _ _ _ _ (radC _) = _; rw [hrr]
  have a3 : (trip F p (W k).S (W k).j v₀ ((W k).X x)).1.2.2.2.2 ∈ OffE (W k).S := by
    have h5 := h4.marks (v₀ ((W k).X x).1)
    rw [ht, atCut_eq_wd h4.held.shp] at h5
    rw [htr]
    have h6 := (offE_iff (shape_wd _ _)).2 (h5 ▸ b3)
    exact h6
  have h7 : (R k x) = (c.e.exitRay V, shift x.rep ((W k).θ * p.σ)) := by
    refine Prod.ext ?_ rfl
    show onGood (fun e => e.exitRay V) (f x) = _
    rw [onGood_eq (f := fun e => e.exitRay V) (hfg x), h2]
  have h8 : R k x ∈ S' := by
    by_contra hn
    refine k1 k ⟨⟨⟨⟨⟨hk1, a2⟩, a3⟩, ?_⟩, ?_⟩, hn⟩
    · rw [mem_ofPred_eq, ← h2]; exact b4
    · rw [mem_ofPred_eq]
      rw [← h2, hMe _ h3.gen (h3.ne q)]; exact b5
  rw [h7] at h8
  rw [h4.angle]
  exact (arcs_exit (h3.lv h0V hVc) hqr hrv).1
    ((hSe (c.e.exitRay V, shift x.rep ((W k).θ * p.σ)) (h3.adm (p := p) h0V hVc)).1 h8)

end IGBlueprint.Lib.N40_3Fin
