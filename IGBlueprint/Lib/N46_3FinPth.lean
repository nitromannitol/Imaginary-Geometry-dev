import IGBlueprint.Lib.N46_3FinLns
import IGBlueprint.Lib.N36_2FinPhy

/-!
# Node 46.3: the projected chord of almost every field

`gap_ae`: a property of a gap field and its lens, almost sure at almost all values of the walls, holds in the stored section. `run_ae`: the
lifted chord of the strip is the run of a curve with cuts. `path_ae`: its ends, `valid`, and the visits of the labels.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Str Shf occ_shf shape_shf)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl run_iso rep_nc NC)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N42_4Fin (gchord ChordOK lens_back aem_walls ae_gd Gd)

local notation "I" => unitInterval

variable {K : ℝ} {p : Seed}

/-- The only visit of the points over `ζ`. -/
def Onc (K : ℝ) (ζ : ℂ) (l : Lens) (f : HField) : Prop :=
  ∀ v ∈ H, Complex.exp (l.liftMap v) = ζ → ∃ t, (chd K f).times (exchange (pt v)) = {t}

theorem chd_meas (hK : 4 < K) : Measurable (chd K) :=
  (N15_6.fieldGraph_graphPath (by linarith) (N42_4Fin.crit_legal hK).1).1.comp (N48_4Fin.meas_sgn K)

theorem once_iff {c : Curve} {x : Sph} : (∃ t, c.times x = {t}) ↔ (∃ t : I, (t : ℝ) ∈ Icc (0:ℝ) 1 ∧ c.rep t = x) ∧ x ∉ c.multiple := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hI, hx⟩ : t ∈ c.times x := ht ▸ mem_singleton t
    refine ⟨⟨⟨t, hI⟩, hI, (N17_2Chart.run_coe c ⟨t, hI⟩).symm.trans hx⟩, fun h => ?_⟩
    obtain ⟨r, hr, s, hs, hrs, e1, e2⟩ := N33_1FinDet.mem_multiple.1 h
    have h2 : r ∈ c.times x := ⟨hr, e1⟩
    have h3 : s ∈ c.times x := ⟨hs, e2⟩
    rw [ht] at h2 h3
    exact hrs (h2.trans h3.symm)
  · rintro ⟨⟨t, ht, e⟩, h⟩
    have e1 : c.run t = x := by rw [← e]; exact N17_2Chart.run_coe c t
    refine ⟨t, Subset.antisymm (fun s hs => ?_) (singleton_subset_iff.2 ⟨ht, e1⟩)⟩
    by_contra hne
    exact h (N33_1FinDet.mem_multiple.2 ⟨s, hs.1, t, ht, hne, hs.2, e1⟩)

theorem meas_once : MeasurableSet {x : Curve × Sph | ∃ t, x.1.times x.2 = {t}} := by
  have e : {x : Curve × Sph | ∃ t, x.1.times x.2 = {t}} =
      {x : Curve × Sph | ∃ t : I, (t : ℝ) ∈ Icc (0:ℝ) 1 ∧ x.1.rep t = x.2} ∩ {x : Curve × Sph | x.2 ∈ x.1.multiple}ᶜ := by
    ext x; exact once_iff
  rw [e]
  exact (N36_2Fin.Phy.meas_seen 0 1).inter N36_2Fin.Phy.meas_multiple.compl

/-- **The visits over one point**, in the sections of the walls. -/
theorem onc_ae (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) (hp : p.sector K) (ζ : ℂ) :
    ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled → Onc K ζ l (l.field p 0 (sectorField p x)) := by
  have hK4 : 4 < K := by linarith
  obtain ⟨J, hJ, hR⟩ := N40_4Fin.fieldStep K p hp
  let B : Set ((ℂ × ℂ) × HField × Unit) := {q | Complex.exp q.1.2 = ζ ∧ ¬ ∃ t, (chd K q.2.1).times (exchange (pt q.1.1)) = {t}}
  have hB : MeasurableSet B := by
    have h1 : Measurable fun q : (ℂ × ℂ) × HField × Unit => (chd K q.2.1, exchange (pt q.1.1)) :=
      ((chd_meas hK4).comp (measurable_fst.comp measurable_snd)).prodMk
        ((N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe).measurable.comp (measurable_fst.comp measurable_fst))
    have h2 : Measurable fun q : (ℂ × ℂ) × HField × Unit => Complex.exp q.1.2 :=
      Complex.continuous_exp.measurable.comp (measurable_snd.comp measurable_fst)
    exact (h2 (measurableSet_singleton ζ)).inter (h1 meas_once).compl
  have h := lens_back hp hJ (T := Unit) (z := fun _ => ()) aemeasurable_const hB (by
    filter_upwards [hR, ae_gd hp] with d hd hg l hl _
    by_cases hv : ∃ v ∈ H, Complex.exp (l.liftMap v) = ζ
    · obtain ⟨v, hv, e⟩ := hv
      have hL := hg.lift hl
      have h1 : exchange (pt v) ∈ half := N17_2Raw.mapsTo_exchange_half ⟨v, hv, rfl⟩
      obtain ⟨u, hu, e'⟩ := h1
      have h2 := hd.2 l hl
      rw [show p.q = dual K from hp.2.1] at h2
      filter_upwards [back_ae h2 (once_ae h44 hK hu)] with y hy w hw hwB
      have hz : ∀ v ∈ H, v ∈ closure H \ {0} := fun v hv => ⟨subset_closure hv, fun h => by
        have h3 : (0:ℝ) < v.im := hv
        rw [mem_singleton_iff.1 h] at h3; simp at h3⟩
      have hi : ∀ w ∈ H, l.liftMap w ∈ (wallLines p d).1.gapRegion (wallLines p d).2 := fun w hw => by
        obtain ⟨z, hz, h⟩ := hl.1.2.1
        exact connectedComponentIn_subset _ _ (h ▸ hL.maps hw)
      have h3 : w = v := hL.inj (hz w hw) (hz v hv) (hg.inj (hi w hw) (hi v hv) (hwB.1.trans e.symm))
      refine hwB.2 ?_
      show ∃ t, (chd K (l.field p 0 y)).times (exchange (pt w)) = {t}
      rw [h3, ← e']; exact hy
    · exact ae_of_all _ fun y w hw hwB => hv ⟨w, hw, hwB.1⟩)
  filter_upwards [h] with x hx l hl hs v hv e
  by_contra hn
  exact hx l hl hs v hv ⟨e, hn⟩

/-- **The gap field in the stored section.** -/
theorem gap_ae (hp : p.sector K) {Φ : Lens → HField → Prop} (hΦ : ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled →
    Φ l (l.field p 0 (sectorField p x))) (hd : ∀ (l : Lens) (m : ℤ) f, N29_7Fin.LiftOK l → Φ (dl l m) f → Φ l f) :
    ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (sectorWalls p x.rep) → l.scaled → Φ l (l.field p 0 x.rep) := by
  filter_upwards [N48_6Fin.shf_ae hp, one_ae hp, hΦ] with x a2 a3 a4 l h1 h2
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := a2 m
  have hw : walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  rw [hw, hm] at a4
  have h3 := a4 _ (occ_shf a3.shape b1 b2 h1) ((scaled_dl (j := m)).2 h2)
  have la := a3.str.la
  have lc := a3.str.lc
  have hok := (N36_2Fin.incident_dl la (b1.line la) lc (b2.line lc) b1.pos b2.pos h1.1).1
  rw [N48_6Fin.field_dl h1.1.1 hok (N40_4Fin.project_conf h1.1 a3.shape.2.2.2.1).2.1 p m x.rep] at h3
  exact hd l m _ (N29_7Fin.exists_walls la lc h1.1.1 h1.1.2.2).1 h3

/-- The strip of a field, with its lens, and the chord. -/
structure Stp (K : ℝ) (p : Seed) (z : ℕ → ℂ) (g : PlaneField) (l : Lens) : Prop where
  ful : Ful (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2 l
  cut : Cut (chd K (l.field p 0 g))
  onc : ∀ i, Onc K (z i) l (l.field p 0 g)
  eq : highStrip K p g = (chd K (l.field p 0 g)).map (l.chart ∘ exchange)

theorem stp_ae (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) (hp : p.sector K) (z : ℕ → ℂ) : ∀ᵐ x ∂wpField p.r, ∃ l, Stp K p z x.rep l := by
  have h1 := gap_ae (Φ := fun _ f => Cut (chd K f)) hp
    (N42_4Fin.lawStep K p (fun f => Cut (chd K f)) hp (by rw [show p.q = dual K from hp.2.1]; exact cut_ae h44 hK)) fun _ _ _ _ h => h
  have h2 : ∀ᵐ x ∂wpField p.r, ∀ i, ∀ l : Lens, l.occupied p (sectorWalls p x.rep) → l.scaled → Onc K (z i) l (l.field p 0 x.rep) :=
    ae_all_iff.2 fun i => gap_ae hp (onc_ae h44 hK hp (z i)) fun l m f hL h v hv e => h v hv (by
      rw [N36_2Fin.liftMap_dl hL ⟨subset_closure hv, fun h => by
        have h3 : (0:ℝ) < v.im := hv
        rw [mem_singleton_iff.1 h] at h3; simp at h3⟩, N36_2Fin.exp_deck']; exact e)
  filter_upwards [one_ae hp, h1, h2] with x a1 a2 a3
  obtain ⟨h1, h2⟩ := a1.lens
  obtain ⟨hZ, hG⟩ := a1.shape.2.2.2.2.2.1 hK
  exact ⟨_, ⟨a1.str, hZ, hG, h1.1⟩, a2 _ h1 h2, fun i => a3 i _ h1 h2, rfl⟩

/-! ### The path -/

/-- The clock of the real line. -/
def ck (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

theorem ck_clk : Clk ck := by
  have h0 : ∀ t, 0 < 1 + Real.exp t := fun t => by linarith [Real.exp_pos t]
  refine ⟨fun s t hst => ?_, by unfold ck; exact Real.continuous_exp.div (by fun_prop) fun t => (h0 t).ne', fun t => ⟨div_pos (Real.exp_pos t) (h0 t), ?_⟩, fun s hs => ?_⟩
  · unfold ck
    rw [div_lt_div_iff₀ (h0 s) (h0 t)]
    nlinarith [Real.exp_lt_exp.2 hst]
  · unfold ck; rw [div_lt_one (h0 t)]; linarith
  · have h1 : 0 < s / (1 - s) := div_pos hs.1 (by linarith [hs.2])
    refine ⟨Real.log (s / (1 - s)), ?_⟩
    unfold ck
    rw [Real.exp_log h1]
    have h2 : (1:ℝ) - s ≠ 0 := by linarith [hs.2]
    field_simp; ring

/-- A clock after a change of the interval. -/
theorem Clk.trans {θ : ℝ → ℝ} (h : Clk θ) (e : I ≃o I) : Clk fun t => (e ⟨θ t, Ioo_subset_Icc_self (h.mem t)⟩ : ℝ) := by
  have he0 : e 0 = 0 := map_bot e
  have he1 : e 1 = 1 := map_top e
  refine ⟨fun s t hst => e.strictMono (h.mono hst), ?_, fun t => ⟨?_, ?_⟩, fun s hs => ?_⟩
  · exact continuous_subtype_val.comp (e.continuous.comp (h.cont.subtype_mk _))
  · have h1 : e 0 < e ⟨θ t, Ioo_subset_Icc_self (h.mem t)⟩ := e.strictMono (h.mem t).1
    rw [he0] at h1; exact h1
  · have h1 : e ⟨θ t, Ioo_subset_Icc_self (h.mem t)⟩ < e 1 := e.strictMono (h.mem t).2
    rw [he1] at h1; exact h1
  · obtain ⟨r, hr⟩ := e.surjective ⟨s, Ioo_subset_Icc_self hs⟩
    have h1 : (r : ℝ) ∈ Ioo (0:ℝ) 1 := by
      constructor
      · refine lt_of_le_of_ne r.2.1 fun h => ?_
        have : r = 0 := Subtype.ext h.symm
        rw [this, he0] at hr
        exact hs.1.ne (congrArg Subtype.val hr)
      · refine lt_of_le_of_ne r.2.2 fun h => ?_
        have : r = 1 := Subtype.ext h
        rw [this, he1] at hr
        exact hs.2.ne' (congrArg Subtype.val hr)
    obtain ⟨t, ht⟩ := h.surj r h1
    refine ⟨t, ?_⟩
    have h2 : (⟨θ t, Ioo_subset_Icc_self (h.mem t)⟩ : I) = r := Subtype.ext ht
    show (e ⟨θ t, _⟩ : ℝ) = s
    rw [h2, hr]

/-- The data of the path. -/
theorem Stp.run {z : ℕ → ℂ} {g : PlaneField} {l : Lens} (S : Stp K p z g l) : ∃ θ,
    Run (chd K (l.field p 0 g)) (epr l) (lin (highStrip K p g)) θ ∧ (∀ t, (lin (highStrip K p g)).L t = lpr l ((chd K (l.field p 0 g)).run (θ t))) ∧
      Ends (highStrip K p g) := by
  set c := chd K (l.field p 0 g) with hc
  have F := S.ful
  have hv := F.inc.1
  let G : ℝ → Sph := fun t => l.chart (exchange (c.run t))
  have hcl : ∀ t ∈ I, exchange (c.run t) ∈ closure half := fun t ht => N17_2Raw.mapsTo_exchange (S.cut.full ▸ mem_image_of_mem _ ht)
  have hGc : ContinuousOn G I := hv.2.2.1.comp (N17_2Rev.continuous_exchange.comp (N36_2Fin.cont c)).continuousOn hcl
  have hN : NC G := fun a ha b hb hab => by
    obtain ⟨t, h1, h2⟩ := rep_nc (A := c) (by rw [S.cut.start, S.cut.finish]; exact ne_pole_zero) a ha b hb hab
    exact ⟨t, h1, fun e => h2 (exch_inj (hv.2.2.2.1.injOn (hcl t ⟨ha.1.trans h1.1, h1.2.trans hb.2⟩) (hcl a ha) e))⟩
  obtain ⟨e, he⟩ := run_iso hGc hN
  have he : ∀ t : I, (highStrip K p g).run (e t) = G t := fun t => by rw [S.eq]; exact he t
  have he' : ∀ t : I, (highStrip K p g).run t = G (e.symm t) := fun t => by rw [← he, e.apply_symm_apply]
  have hθ := ck_clk.trans e.symm
  have hL : ∀ t, (lin (highStrip K p g)).L t = lpr l (c.run (e.symm ⟨ck t, Ioo_subset_Icc_self (ck_clk.mem t)⟩)) := fun t => by
    show unpack ((highStrip K p g).run (ck t)) = _
    rw [show (highStrip K p g).run (ck t) = _ from he' ⟨ck t, Ioo_subset_Icc_self (ck_clk.mem t)⟩]; rfl
  refine ⟨_, ⟨S.cut, F.prj, hθ, fun t => ?_, ?_, fun t => rfl⟩, hL, ⟨?_, ?_, fun t ht => ?_⟩⟩
  · show Complex.exp ((lin (highStrip K p g)).L t) = _
    rw [hL]; rfl
  · rw [show (lin (highStrip K p g)).L = _ from funext hL]
    exact F.lpr_cont.comp_continuous ((N36_2Fin.cont c).comp hθ.cont) fun t => S.cut.mem (hθ.mem t)
  · have h1 := he' 0
    rw [show e.symm 0 = 0 from map_bot e.symm] at h1
    refine h1.trans ?_
    show l.chart (exchange (c.start)) = _
    rw [S.cut.start, N17_2Ends.exchange_pt_zero]; exact (ends_full F.str F.apart F.inc).2
  · have h1 := he' 1
    rw [show e.symm 1 = 1 from map_top e.symm] at h1
    refine h1.trans ?_
    show l.chart (exchange (c.finish)) = _
    rw [S.cut.finish, ← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]; exact (ends_full F.str F.apart F.inc).1
  · obtain ⟨s, rfl⟩ := ck_clk.surj t ht
    refine ⟨_, (he' ⟨ck s, Ioo_subset_Icc_self ht⟩).trans (F.lpr_eq (S.cut.mem (hθ.mem s))).1⟩

/-- **Each interval of time contains the only visit of a label.** -/
theorem Stp.dense {z : ℕ → ℂ} {g : PlaneField} {l : Lens} (S : Stp K p z g l) (hz : DenseRange z) {s t : ℝ} (hst : s < t) :
    ∃ i, ∃ r ∈ Ioo s t, {a | (lin (highStrip K p g)).X a = z i} = {r} := by
  obtain ⟨θ, R, hL, -⟩ := S.run
  set c := chd K (l.field p 0 g) with hc
  obtain ⟨r, hr, y, P, Q, V⟩ := R.visit hst
  obtain ⟨O, hO, hyO, hOH, hn⟩ := N36_2Fin.near (A := c) V.inH V.time (lt_min (sub_pos.2 (R.clk.mono hr.1)) (sub_pos.2 (R.clk.mono hr.2)))
  have hOh : pt '' O ⊆ half := image_mono hOH
  have ho : IsOpen (epr l '' (pt '' O)) := R.prj.opn _ hOh (OnePoint.isOpenEmbedding_coe.isOpenMap O hO)
  obtain ⟨i, _, ⟨w, hw, rfl⟩, e⟩ := hz.exists_mem_open ho ⟨_, _, ⟨y, hyO, rfl⟩, rfl⟩
  obtain ⟨v, hv, ev⟩ := exch_half (hOh ⟨w, hw, rfl⟩)
  have h1 : Complex.exp (l.liftMap v) = z i := by
    rw [← e]; show Complex.exp (unpack (l.chart (pt v))) = _
    rw [← ev]; rfl
  obtain ⟨u, hu⟩ := S.onc i v hv h1
  rw [← ev, N3_2.exchange_exchange] at hu
  have hu1 : u ∈ c.times (pt w) := hu ▸ mem_singleton u
  obtain ⟨h3, h4⟩ := abs_lt.1 (hn w hw u hu1)
  have h5 := min_le_right (θ r - θ s) (θ t - θ r)
  have h6 := min_le_left (θ r - θ s) (θ t - θ r)
  obtain ⟨q, hq⟩ := R.clk.surj u ⟨(R.clk.mem s).1.trans (by linarith), lt_trans (by linarith) (R.clk.mem t).2⟩
  refine ⟨i, q, ⟨R.clk.mono.lt_iff_lt.1 (by rw [hq]; linarith), R.clk.mono.lt_iff_lt.1 (by rw [hq]; linarith)⟩, ?_⟩
  ext a
  constructor
  · intro ha
    have ha : (lin (highStrip K p g)).X a = z i := ha
    rw [R.X, ← e] at ha
    have h7 := R.prj.one _ (hOh ⟨w, hw, rfl⟩) _ (S.cut.mem (R.clk.mem a)) ha.symm
    have h8 : θ a ∈ c.times (pt w) := ⟨Ioo_subset_Icc_self (R.clk.mem a), h7.symm⟩
    rw [hu, ← hq] at h8
    exact R.clk.mono.injective h8
  · rintro rfl
    show (lin (highStrip K p g)).X a = z i
    rw [R.X, ← e, hq, hu1.2]

/-- **The first three clauses of `Geo`.** -/
theorem path_ae (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) (hp : p.sector K) {z : ℕ → ℂ} (hz : Labels z) : ∀ᵐ g ∂wpField p.r,
    Ends (highStrip K p g.rep) ∧ (strp K p g).valid ∧ ∀ s t : ℝ, s < t → ∃ i, ∃ r ∈ Ioo s t, {a | (strp K p g).X a = z i} = {r} := by
  filter_upwards [stp_ae h44 hK hp z] with g ⟨l, S⟩
  obtain ⟨θ, R, -, h⟩ := S.run
  exact ⟨h, R.valid, fun s t hst => S.dense hz.1 hst⟩

end IGBlueprint.Lib.N46_3Fin
