import IGBlueprint.Lib.N46_3FinRng
import IGBlueprint.Lib.N48_6FinMsr

/-!
# Node 46.3: the chord of the strip is a measurable function of the field

`curve_aem`: the value of the chord at a time is read from Borel codes of the walls, of the lens and of its field, as in node 48.6.
There is one lens, and it is the whole gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib.N48_4Fin IGBlueprint.Lib.N48_6Fin
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N29_8Plane (Cd fld0 fld0_eq Conf)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift secIdx measurable_secIdx secIdx_shift)
open IGBlueprint.Lib.N42_4Fin (Eq2 Gd Vl Lq ae_gd exists_vals aem_walls aem_sector prob_wp rl_unique rl_exists exists_key2 gchord ChordOK)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

variable {K : ℝ} {p : Seed} {l : Lens} {d : Walls} {ℓ : Walls → Lq} {n j : ℕ} {k : ℤ} {t : ℝ} {μ : Measure PlaneField} {h : PlaneField}
  {G : ℕ → Set Cd} {c : Cd} {e : Eq2} {v : Sph}

/-- The walls with one gap, and its lens. -/
structure Lon (K : ℝ) (p : Seed) (d : Walls) (l : Lens) : Prop where
  gd : Gd p d
  str : Str (wallLines p d).1 (wallLines p d).2
  apart : range (wallLines p d).1.pos ∩ range (wallLines p d).2.pos = ∅
  conn : IsConnected ((wallLines p d).1.gapRegion (wallLines p d).2)
  occ : l.occupied p d
  scl : l.scaled

/-- The path of the chord. -/
def pat (K : ℝ) (p : Seed) (h : PlaneField) (l : Lens) (t : ℝ) : Sph := l.chart (exchange ((crd K p h l).run t))

theorem run_cl (hq : ChordOK K (gchord K (l.field p 0 h))) (ht : t ∈ Icc (0:ℝ) 1) : exchange ((crd K p h l).run t) ∈ closure half := by
  have hc : ContinuousOn (exchange ∘ (crd K p h l).run) (Icc 0 1) := N17_2Rev.continuous_exchange.comp_continuousOn (N1_2.continuousOn_run _)
  refine hq.half ?_
  show _ ∈ (Curve.ofFun (exchange ∘ (crd K p h l).run)).trace
  rw [N5_2.trace_ofFun hc]
  exact mem_image_of_mem _ ht

theorem pat_cont (hv : l.valid) (hq : ChordOK K (gchord K (l.field p 0 h))) : ContinuousOn (pat K p h l) (Icc 0 1) :=
  hv.2.2.1.comp (N17_2Rev.continuous_exchange.comp_continuousOn (N1_2.continuousOn_run _)) fun _ ht => run_cl hq ht

/-- The ends of the code of the lens. -/
theorem Lon.ends (L : Lon K p d l) (hv : Vl p ℓ d) (h1 : ∀ z ∈ H, N29_8Plane.ext0 c.1.1 z = l.liftMap z)
    (hR : N42_4Fin.Rl n j k (ℓ d) c e) : e.1.1 = 0 ∧ e.1.2 = 1 := by
  obtain ⟨e1, e2⟩ := lines_eq L.gd hv hR
  have hE := hR.ends
  rw [e1, e2] at hE
  obtain ⟨a, b⟩ := ends_full L.str L.apart L.occ.1
  exact ends_eq L.str L.occ.1.1 (L.gd.lift L.occ) h1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by rw [a, N29_5Fin.lineArc_zero])
    (by rw [b, N29_5Fin.lineArc_one]) hE

/-- **The relation fixes the value.** -/
theorem Lon.val (L : Lon K p d l) (hG : Seen G) (hv : Vl p ℓ d) [IsProbabilityMeasure μ] (hlaw : HasLawOn μ (l.field p 0) (gapHeights p.q).law)
    (hq : ChordOK K (gchord K (l.field p 0 h))) (ht : t ∈ Ioo (0:ℝ) 1) (hR : Rv K p G (1 - t) n j k (ℓ d) μ h c e v) : v = pat K p h l t := by
  obtain ⟨e1, e2⟩ := lines_eq L.gd hv hR.rl
  have hg := (hG n c (e1 ▸ L.gd.two.lo) (e2 ▸ L.gd.two.up)).1 hR.gap
  rw [e1, e2] at hg
  have hn : denseSeq ℂ n ∈ points l.dom := by rw [dom_full L.conn L.occ.1]; exact hg
  obtain ⟨h1, h2⟩ := rl_lens L.gd hv L.occ L.scl hlaw hn hR.rl hR.law
  obtain ⟨h3, h4⟩ := L.ends hv h1 hR.rl
  have hlm := hR.lim
  rw [h3, h4, h2 h, sub_zero, div_one, sub_sub_cancel] at hlm
  exact (lm_iff L.occ.1.1 (L.gd.lift L.occ) h1 (run_cl hq (Ioo_subset_Icc_self ht))).1 hlm

/-- **There is a code.** -/
theorem Lon.ex (L : Lon K p d l) (hG : Seen G) (hv : Vl p ℓ d) [IsProbabilityMeasure μ] (hlaw : HasLawOn μ (l.field p 0) (gapHeights p.q).law)
    (hq : ChordOK K (gchord K (l.field p 0 h))) (ht : t ∈ Ioo (0:ℝ) 1) : ∃ n j k c e v, Rv K p G (1 - t) n j k (ℓ d) μ h c e v := by
  have hL := L.gd.lift L.occ
  obtain ⟨n, j, k, hk⟩ := exists_key2 hL L.scl
  obtain ⟨c, e, hR⟩ := rl_exists L.gd hv L.occ L.scl hk
  obtain ⟨h1, h2⟩ := rl_unique L.gd hv L.occ L.scl hk hR
  obtain ⟨e1, e2⟩ := lines_eq L.gd hv hR
  obtain ⟨h3, h4⟩ := L.ends hv h1 hR
  have h5 : ∀ g, fld0 p 0 (g, c) = l.field p 0 g := fun g => (fld0_eq p 0 (show c ∈ Conf from ⟨hR.chart.diff, hR.chart.inj⟩) g).trans (h2 g)
  refine ⟨n, j, k, c, e, pat K p h l t, hR, (hG n c (e1 ▸ L.gd.two.lo) (e2 ▸ L.gd.two.up)).2 ?_, ?_, ?_, (lm_iff L.occ.1.1 hL h1 ?_).2 ?_⟩
  · rw [e1, e2]; exact N42_4Fin.dom_gap L.occ.1 hk.pt
  · rw [← hlaw.2]
    congr 1
    funext g; exact h5 g
  · rw [h3, h4]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [h3, h4, h5, sub_zero, div_one, sub_sub_cancel]
    exact run_cl hq (Ioo_subset_Icc_self ht)
  · rw [h3, h4, h5, sub_zero, div_one, sub_sub_cancel]; rfl

/-- **The chord in the section.** -/
theorem sec_chord (hK : 8 ≤ K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∃ l, Lon K p (walls p x) l ∧
    ChordOK K (gchord K (l.field p 0 (sectorField p x))) ∧
    highStrip K p x.rep = Curve.ofFun fun t => dk (-(secIdx p (sectorField p x))) (pat K p (sectorField p x) l t) := by
  filter_upwards [one_ae hp, N48_6Fin.shf_ae hp, ae_of_ae_map (aem_walls hp) (ae_gd hp)] with x a1 a2 a3
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := a2 m
  have hw : walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  obtain ⟨h1, h2⟩ := a1.lens
  set L := occupiedStrip p (sectorWalls p x.rep) with hLd
  have hS := shape_shf a1.shape b1 b2
  have h3 := occ_shf a1.shape b1 b2 h1
  have h4 := (scaled_dl (j := m)).2 h2
  obtain ⟨hZ, hc⟩ := hS.2.2.2.2.2.1 hK
  have hcr := crd_shf (K := K) (p := p) a1.shape h1 m x.rep
  have la := a1.str.la
  have lc := a1.str.lc
  have hok := (N36_2Fin.incident_dl la (b1.line la) lc (b2.line lc) b1.pos b2.pos h1.1).1
  have hq := a1.chord _ h1 h2
  have hq' : ChordOK K (gchord K ((dl L m).field p 0 (shift x.rep (m * p.r)))) := by
    rwa [N48_6Fin.field_dl h1.1.1 hok (N40_4Fin.project_conf h1.1 a1.shape.2.2.2.1).2.1 p m x.rep]
  rw [hw, hm, secIdx_shift (N42_4Fin.r_pos hp)]
  rw [hw] at a3
  refine ⟨dl L m, ⟨a3, a1.str.deck b1 b2, hZ, hc, h3, h4⟩, hq', ?_⟩
  · show (crd K p x.rep L).map (L.chart ∘ exchange) = _
    refine N1_2.ofFun_congr fun t ht => ?_
    show L.chart (exchange ((crd K p x.rep L).run t)) = dk (-m) (dk m (L.chart (exchange ((crd K p (shift x.rep (m * p.r)) (dl L m)).run t))))
    rw [hcr, N48_4Fin.dk_neg]

/-- **The chord is measurable.** -/
theorem curve_aem (hK : 8 ≤ K) (hp : p.sector K) : AEMeasurable (fun x : WPField p.r => highStrip K p x.rep) (wpField p.r) := by
  have := prob_wp hp
  have hK0 : 0 < K := by linarith
  have hW := aem_walls hp
  have hF := aem_sector hp
  obtain ⟨J, hJ, hgap⟩ := N40_4Fin.fieldStep K p hp
  obtain ⟨κ, hκ, he, -⟩ := N40_4Fin.exists_cl hJ
  obtain ⟨ℓ, hℓ, hv⟩ := exists_vals hp
  obtain ⟨G, hG, hGm⟩ := exists_seen
  let Q : WPField p.r → (ℝ → Sph) → Prop := fun x f => ContinuousOn f (Icc 0 1) ∧
    highStrip K p x.rep = Curve.ofFun (fun t => dk (-(secIdx p (sectorField p x))) (f t)) ∧ ∀ t ∈ Ioo (0:ℝ) 1,
      (∀ n j k c e v, Rv K p G (1 - t) n j k (ℓ (walls p x)) (κ (walls p x)) (sectorField p x) c e v → v = f t) ∧
      ∃ n j k c e v, Rv K p G (1 - t) n j k (ℓ (walls p x)) (κ (walls p x)) (sectorField p x) c e v
  have hQ : ∀ᵐ x ∂wpField p.r, ∃ f, Q x f := by
    filter_upwards [sec_chord hK hp, ae_of_ae_map hW hv, ae_of_ae_map hW hgap, ae_of_ae_map hW he] with x ⟨l, L, hq, hc⟩ a2 a4 a5
    have hlaw : HasLawOn (κ (walls p x)) (l.field p 0) (gapHeights p.q).law := (a5 ▸ a4.2) l L.occ
    exact ⟨_, pat_cont L.occ.1.1 hq, hc, fun t ht => ⟨fun n j k c e v hR => L.val hG a2 hlaw hq ht hR, L.ex hG a2 hlaw hq ht⟩⟩
  have hE : ∃ E : WPField p.r → ℝ → Sph, ∀ᵐ x ∂wpField p.r, Q x (E x) := by
    have h1 : ∀ x, ∃ f, (∃ f, Q x f) → Q x f := fun x => by
      by_cases h : ∃ f, Q x f
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨fun _ => pole, fun h' => absurd h' h⟩
    choose E h2 using h1
    exact ⟨E, hQ.mono h2⟩
  obtain ⟨E, hE⟩ := hE
  have hval0 : ∀ t ∈ Ioo (0:ℝ) 1, AEMeasurable (fun x => E x t) (wpField p.r) := fun t ht => by
    have : StandardBorelSpace Sph := inferInstance
    refine aem_codes (N40_4Fin.stdAe_wp (N42_4Fin.r_pos hp)) (Y := (Cd × Eq2) × Sph) (ι := ℕ × ℕ × ℤ)
      (R := fun i => {z | Rv K p G (1 - t) i.1 i.2.1 i.2.2 (ℓ (hW.mk _ z.1)) (κ (hW.mk _ z.1)) (hF.mk _ z.1) z.2.1.1 z.2.1.2 z.2.2})
      (fun i => meas_rv hK0 hGm κ hW.measurable_mk (hℓ.comp hW.measurable_mk) hF.measurable_mk _ _ _ _) (v := Prod.snd) measurable_snd
      (f₀ := fun _ => pole) aemeasurable_const ?_
    filter_upwards [hE, hW.ae_eq_mk, hF.ae_eq_mk] with x a1 a2 a3
    obtain ⟨b1, b2⟩ := a1.2.2 t ht
    refine ⟨fun i y hy => ?_, fun hn => ?_⟩
    · have hy : Rv _ _ _ _ _ _ _ _ _ _ _ _ _ := hy
      rw [← a2, ← a3] at hy
      exact b1 _ _ _ _ _ _ hy
    · obtain ⟨n, j, k, c, e, v, h⟩ := b2
      refine absurd ?_ (hn (n, j, k) ((c, e), v))
      show Rv _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [← a2, ← a3]; exact h
  have hval : ∀ t ∈ Icc (0:ℝ) 1, AEMeasurable (fun x => E x t) (wpField p.r) := fun t ht => by
    have h1 : t ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 h1
    refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => hval0 (u n) (hu n)) ?_
    filter_upwards [hE] with x a1
    exact (a1.1 t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hut, Eventually.of_forall fun n => Ioo_subset_Icc_self (hu n)⟩)
  have hm : ∀ t ∈ Icc (0:ℝ) 1, AEMeasurable (fun x => dk (-(secIdx p (sectorField p x))) (E x t)) (wpField p.r) := fun t ht => by
    refine ⟨fun x => dk (-(secIdx p (hF.mk _ x))) ((hval t ht).mk _ x), N40_2Rep.meas_index
      (y := fun (m : ℤ) x => dk (-m) ((hval t ht).mk _ x)) ((measurable_secIdx p).comp hF.measurable_mk) (fun m =>
        (dk (-m)).continuous.measurable.comp (hval t ht).measurable_mk), ?_⟩
    filter_upwards [hF.ae_eq_mk, (hval t ht).ae_eq_mk] with x a1 a2
    rw [← a1, ← a2]
  refine (N28_2P3.aemeas_curve (E := fun t x => dk (-(secIdx p (sectorField p x))) (E x t)) (fun u => hm u u.2) ?_).congr ?_
  · filter_upwards [hE] with x a1
    exact (dk _).continuous.comp (continuousOn_iff_continuous_domRestrict.1 a1.1)
  · filter_upwards [hE] with x a1
    exact a1.2.1.symm

end IGBlueprint.Lib.N46_3Fin
