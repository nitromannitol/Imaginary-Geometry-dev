import IGBlueprint.Lib.N40_3FinRecHit

/-!
# Node 40.3: arcs of a run after a fixed time, with a given open set at the start

`run_arcsO`: as `run_arcs`, but the represented curve joins the arc inside a given open set `O` which contains the start of
the arc. So the ordinary flow line follows the arc from a time close to its start up to its end.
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
open IGBlueprint.Lib.N28_2Fin (arc)
open IGBlueprint.Lib.N27_5Fin (HitsK sheetF)
open IGBlueprint.Lib.N29_12Fin (Lab rs)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ} {L : Lab} {V : Window}
  {ι : Type} {w : ι → Window × Window} {O : Set ℂ} {q r v : ℝ} {b : PlaneRay} {h : PlaneField}

/-- The arc on `[r, v]` is represented, if it is new after `q` and in the disc. -/
def ArcsO (p : Seed) (L : Lab) (V : Window) (w : ι → Window × Window) (O : Set ℂ) (q r v : ℝ) (b : PlaneRay) (h : PlaneField) : Prop :=
  v ≤ b.exitTime V → (∀ y ∈ Ioc q v, b.η y ∈ ball (N28_2Fin.ratC L.q - L.sh.z) L.ρ ∧ b.η y ∉ b.trace q) →
    b.η r + L.sh.z ∈ O → (∀ y ∈ Icc r v, b.η y + L.sh.z ∈ bl L) →
      HitsK (.flow p.q 0 0) 0 rs w (sheetF p L.sh 0 (ballWin (N28_2Fin.ratC L.q) L.ρ) h) O (bl L)
        (arc (fun y => b.η y + L.sh.z) r v)

theorem arcsO_congr {b' : PlaneRay} (hs : SamePast b' b (b.exitTime V)) (he : b'.exitTime V = b.exitTime V) (hqr : q < r)
    (hrv : r < v) : ArcsO p L V w O q r v b h → ArcsO p L V w O q r v b' h := fun H h1 h2 h3 h4 => by
  rw [he] at h1
  have hη : ∀ y ≤ v, b'.η y = b.η y := fun y hy => hs.η (hy.trans h1)
  have ht : b'.trace q = b.trace q := hs.trace (by linarith)
  rw [N43_1Fin.arc_congr hrv.le (β := fun y => b.η y + L.sh.z) fun y hy => by simp only [hη y hy.2]]
  refine H h1 (fun y hy => ?_) (by rw [← hη r hrv.le]; exact h3) fun y hy => by rw [← hη y hy.2]; exact h4 y hy
  have := h2 y hy
  rwa [hη y hy.2, ht] at this

theorem arcsO_exit (hl : Leaves V b) (hqr : q < r) (hrv : r < v) :
    ArcsO p L V w O q r v (b.exitRay V) h ↔ ArcsO p L V w O q r v b h := by
  have hsp : SamePast b (b.exitRay V) (b.exitTime V) := SamePast.absolute b _
  have hT : (b.exitRay V).exitTime V = b.exitTime V := N22_1Fin.exitTime_congr hsp hl le_rfl
  exact ⟨arcsO_congr (hT.symm ▸ hsp) hT.symm hqr hrv, arcsO_congr hsp.symm hT hqr hrv⟩

/-- A state at the time `q` and a disk pair, with a continuation whose arc is not represented. -/
def badO (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (L : Lab) (V : Window) (w : ι → Window × Window) (O : Set ℂ) (q r v : ℝ) :
    Set (St × DiskPair) :=
  {x | ∃ b h, (∀ e, Held S j x.1 e → Cnt p e q x.2 b h) ∧ Held S j x.1 b ∧ x.1.2.2.1 = q ∧ Off x.1.2.2.2.2 ∧ Tip L q b ∧
    Leaves V b ∧ Adm p V (b.exitRay V) ∧ ¬ ArcsO p L V w O q r v b h}

/-- **At a fixed state** almost every disk pair has represented arcs. -/
theorem null_badO [Countable ι] (hp : p.sector K) (hk : flowing p.q) (hs : N40_2Rep.Stage p S j θ) (hsum : turnSum S = p.ρ)
    (hL : L.ok ⊤) (hw : Basis (points ⊤) w) (hV : closure (bl L) ⊆ points V) (hqr : q < r) (hrv : r < v) (hO : IsOpen O) {y : St}
    (_hy : GoodSt S j y) : ∀ᵐ x ∂dlaw p y.2.2.2.2, (y, x) ∉ badO p S j L V w O q r v := by
  by_cases H : ∃ e, Held S j y e ∧ y.2.2.1 = q ∧ Off y.2.2.2.2 ∧ Tip L q e
  swap
  · refine ae_of_all _ fun x hx => ?_
    obtain ⟨b, h, -, h1, h2, h3, h4, -⟩ := hx
    exact H ⟨b, h1, h2, h3, h4⟩
  obtain ⟨e, he, rfl, hoff, ht⟩ := H
  have hz : L.sh.z = 0 := rfl
  have h1 := core (p := p) (e := e) (s := y.2.2.1) (V := V) (N := ⊤) (l := L.sh) (c := N28_2Fin.ratC L.q) (ρ := L.ρ)
    (q := rs) (w := w) hp.2.2.1 hk (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hp.2.2.1.1)
    (sums_of hs hp hsum he.shp he.ord) hoff he.gen ht.new he.w N29_12Fin.rs_denseList hw 0 (fun _ _ => trivial)
    (by rw [hz, sub_zero]; exact hV) (by rw [hz, sub_zero]; exact hL.notMem) hL.over (by rw [hz, sub_zero]; exact ht.mem)
    (by rw [hz, add_zero, ht.log]; simp [deck])
  filter_upwards [h1] with x hx
  rintro ⟨b, h, g1, -, -, -, -, g2, g3, g4⟩
  exact g4 fun a1 a2 a3 a4 => hx b h (g1 e he) g2 g3 r v hqr hrv a1 a2 _ _ hO isOpen_ball a3 a4

/-- **The arcs of a run after a fixed time** without marks at the tip are represented. -/
theorem run_arcsO (hp : p.sector K) (hk : flowing p.q) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) {L : Lab}
    (hL : L.ok ⊤) {ι : Type} [Countable ι] {w : ι → Window × Window} (hw : Basis (points ⊤) w) {V : Window}
    (hV : closure (bl L) ⊆ points V) (h0V : (0 : ℂ) ∈ points V) (hVc : IsCompact (closure (points V))) {q r v : ℝ}
    (hqr : q < r) (hrv : r < v) {O : Set ℂ} (hO : IsOpen O) :
    ∀ᵐ x ∂wpField p.r, (runF F u p x.rep).stages ≠ [] → (∀ i ∈ (runF F u p x.rep).stages, i.2 ≤ q) →
      Off ((runF F u p x.rep).marks q) → (runF F u p x.rep).e.η q ∈ bl L →
      L.sh.log ((runF F u p x.rep).e.η q) = (runF F u p x.rep).e.tipLog q →
        ArcsO p L V w O q r v (runF F u p x.rep).e (shift x.rep ((runF F u p x.rep).angle * p.σ)) := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  obtain ⟨κ, hκ, W, hW, hE⟩ := run_ends hp hF hu
  obtain ⟨f, hf, hfg, hfe⟩ := exists_runM hp hF hu
  obtain ⟨M, hM, hMe⟩ := N29_2.exists_measurable_tipLog_at q
  have hz : L.sh.z = 0 := rfl
  have hcU : ∀ y ∈ bl L, y - L.sh.z ∈ points (⊤ : Window) := fun _ _ => trivial
  obtain ⟨S', hSm, hSe⟩ := N27_5Fin.exists_hitM (U := ⊤) (V := V) (N := ⊤) (p := p) (l := L.sh) (m := 0) hk hw rs hcU q hrv
    (O' := O) (D := bl L) hO isOpen_ball subset_rfl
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
    refine transfer hp hF (W k) (hW k) hv (fun y hy => null_badO hp hk (W k).stage (W k).sum hL hw hV hqr hrv hO hy) (hA k) ?_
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
      exact (hSe (c.e.exitRay V, shift x.rep ((W k).θ * p.σ)) hadm).2 ((arcsO_exit hlv hqr hrv).2 H)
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
  exact (arcsO_exit (h3.lv h0V hVc) hqr hrv).1
    ((hSe (c.e.exitRay V, shift x.rep ((W k).θ * p.σ)) (h3.adm (p := p) h0V hVc)).1 h8)

end IGBlueprint.Lib.N40_3Fin
