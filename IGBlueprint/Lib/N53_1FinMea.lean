import IGBlueprint.Lib.N53_1FinInt
import IGBlueprint.Lib.N48_6FinMsr

/-!
# Node 53.1: the interpolation is measurable

The argument of node 48.6 with the paired filling of a cell in place of its chord. `Rw`: the relation between the walls, the field and a code of
a lens with the value of the path at a time. `rw_val`, `rw_ex`: it fixes the value, and off the contacts of the walls there is a code. `meas_rw`:
it is Borel. `measStep'`: the step `MeasStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (pk lineArc lineArc_injOn)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N29_8Plane (Hs Cd ext0 fld0 fld0_eq Conf measurable_fld0)
open IGBlueprint.Lib.N42_4Fin (Lq Eq2 Rl Vl Gd rl_unique rl_exists exists_key2 meas_rl exists_vals ae_gd aem_walls aem_sector r_pos prob_wp)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift secIdx secIdx_shift measurable_secIdx)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_6Fin (Seen Lm lm_iff frac_mem ends_eq lines_eq rl_lens Fam exists_seen meas_law meas_runs meas_lm strip_back aem_low aem_codes pathStep)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

variable {K : ℝ} {F : HGraph} {p : Seed} {l : Lens} {d : Walls} {ℓ : Walls → Lq} {n j : ℕ} {k : ℤ} {y : ℝ} {μ : Measure PlaneField} {h : PlaneField}
  {G : ℕ → Set Cd} {c : Cd} {e : Eq2} {v : Sph}

/-- The filling of a cell, read from the field of the gap. -/
def cld (K : ℝ) (F : HGraph) (p : Seed) (h : PlaneField) (l : Lens) : Curve := pairG K F (sgn K (l.field p 0 h))

theorem cel_eq (hp : p.sector K) : cel K F p = cld K F p := by
  funext g l
  unfold cel cld Lens.signedGap sgn; rw [hp.2.1]

/-- **The relation between the data and the value of the path.** -/
structure Rw (K : ℝ) (F : HGraph) (p : Seed) (G : ℕ → Set Cd) (y : ℝ) (n j : ℕ) (k : ℤ) (q : Lq) (μ : Measure PlaneField) (h : PlaneField)
    (c : Cd) (e : Eq2) (v : Sph) : Prop where
  rl : Rl n j k q c e
  gap : c ∈ G n
  law : μ.map (fun g => fld0 p 0 (g, c)) = (gapHeights p.q).law
  mem : y ∈ Ioo e.1.1 e.1.2
  lim : Lm c.1.1 (exchange ((pairG K F (sgn K (fld0 p 0 (h, c)))).run ((e.1.2 - y) / (e.1.2 - e.1.1)))) v

variable {T : Set Lens} {u w : Lens → ℝ}

/-- **The relation fixes the value.** -/
theorem rw_val (hG : Seen G) (hd : Gd p d) (hv : Vl p ℓ d) [IsProbabilityMeasure μ] (hs : sectorShape K p d)
    (hlaw : ∀ l : Lens, l.occupied p d → HasLawOn μ (l.field p 0) (gapHeights p.q).law)
    (hT : ∀ l ∈ T, l.occupied p d ∧ l.scaled) (HF : Fam (wallLines p d).1 (wallLines p d).2 T (cld K F p h))
    (W : Wal (wallLines p d).1 (wallLines p d).2 T (wallLines p d).1.pos (Con (wallLines p d).1 (wallLines p d).2) u w)
    (hR : Rw K F p G y n j k (ℓ d) μ h c e v) :
    v = can T (cld K F p h) (wallLines p d).1.pos (Con (wallLines p d).1 (wallLines p d).2) u w y := by
  obtain ⟨e1, e2⟩ := lines_eq hd hv hR.rl
  have hg := (hG n c (e1 ▸ hd.two.lo) (e2 ▸ hd.two.up)).1 hR.gap
  rw [e1, e2] at hg
  -- the lens at the point
  obtain ⟨l₀, hl0, -, hdom⟩ := hs.2.2.2.2.1 _ ⟨_, hg, rfl⟩
  obtain ⟨l, hl, hll⟩ := HF.all l₀ hl0.1
  have hn : denseSeq ℂ n ∈ points l.dom := by
    rw [hll, hdom]; exact mem_connectedComponentIn hg
  obtain ⟨hlo, hls⟩ := hT l hl
  obtain ⟨h1, h2⟩ := rl_lens hd hv hlo hls (hlaw l hlo) hn hR.rl hR.law
  have hE := hR.rl.ends
  rw [e1, e2] at hE
  obtain ⟨h3, h4⟩ := ends_eq HF.str hlo.1.1 (hd.lift hlo) h1 (W.Zs (W.uZ l hl)) (W.Zs (W.wZ l hl)) (W.en l hl) (W.ex l hl) hE
  have hy := hR.mem
  have hlm := hR.lim
  rw [h3, h4] at hy hlm
  rw [h2 h] at hlm
  obtain ⟨h5, h6⟩ := frac_mem hy
  have h7 := can_lens (B := cld K F p h) W hl h5
  rw [h6] at h7
  rw [h7]
  exact (lm_iff hlo.1.1 (hd.lift hlo) h1 (HF.mem_cl hl (Ioo_subset_Icc_self h5))).1 hlm

/-- **There is a code off the contacts of the walls.** -/
theorem rw_ex (hG : Seen G) (hd : Gd p d) (hv : Vl p ℓ d) [IsProbabilityMeasure μ]
    (hlaw : ∀ l : Lens, l.occupied p d → HasLawOn μ (l.field p 0) (gapHeights p.q).law)
    (hT : ∀ l ∈ T, l.occupied p d ∧ l.scaled) (HF : Fam (wallLines p d).1 (wallLines p d).2 T (cld K F p h))
    (W : Wal (wallLines p d).1 (wallLines p d).2 T (wallLines p d).1.pos (Con (wallLines p d).1 (wallLines p d).2) u w)
    (hy : y ∈ Icc (0:ℝ) 1) (hyZ : y ∉ Con (wallLines p d).1 (wallLines p d).2) :
    ∃ n j k c e v, Rw K F p G y n j k (ℓ d) μ h c e v := by
  obtain ⟨l, hl, hyl⟩ := W.gap y hy hyZ
  obtain ⟨hlo, hls⟩ := hT l hl
  have hL := hd.lift hlo
  obtain ⟨n, j, k, hk⟩ := exists_key2 hL hls
  obtain ⟨c, e, hR⟩ := rl_exists hd hv hlo hls hk
  obtain ⟨h1, h2⟩ := rl_unique hd hv hlo hls hk hR
  obtain ⟨e1, e2⟩ := lines_eq hd hv hR
  have hE := hR.ends
  rw [e1, e2] at hE
  obtain ⟨h3, h4⟩ := ends_eq HF.str hlo.1.1 hL h1 (W.Zs (W.uZ l hl)) (W.Zs (W.wZ l hl)) (W.en l hl) (W.ex l hl) hE
  have h5 : ∀ g, fld0 p 0 (g, c) = l.field p 0 g := fun g => (fld0_eq p 0 (show c ∈ Conf from ⟨hR.chart.diff, hR.chart.inj⟩) g).trans (h2 g)
  refine ⟨n, j, k, c, e, _, hR, (hG n c (e1 ▸ hd.two.lo) (e2 ▸ hd.two.up)).2 ?_, ?_, ?_, (lm_iff hlo.1.1 hL h1 ?_).2 rfl⟩
  · rw [e1, e2]; exact N42_4Fin.dom_gap hlo.1 hk.pt
  · rw [← (hlaw l hlo).2]
    congr 1
    funext g; exact h5 g
  · rw [h3, h4]; exact hyl
  · rw [h3, h4, h5]
    exact HF.mem_cl hl (Ioo_subset_Icc_self (frac_mem hyl).1)

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The relation is Borel.** -/
theorem meas_rw (hF : Measurable (pairG K F)) {G : ℕ → Set Cd} (hG : ∀ n, MeasurableSet (G n)) (κ : Kernel Walls PlaneField) [IsMarkovKernel κ] {W : Ω → Walls} {q : Ω → Lq}
    {h : Ω → PlaneField} (hW : Measurable W) (hq : Measurable q) (hh : Measurable h) (y : ℝ) (n j : ℕ) (k : ℤ) :
    MeasurableSet {z : Ω × ((Cd × Eq2) × Sph) | Rw K F p G y n j k (q z.1) (κ (W z.1)) (h z.1) z.2.1.1 z.2.1.2 z.2.2} := by
  have hc : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.2.1.1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have he : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.2.1.2 := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hv : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.2.2 := measurable_snd.comp measurable_snd
  have hx : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.1 := measurable_fst
  have e0 : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.2.1.2.1.1 := (measurable_fst.comp measurable_fst).comp he
  have e1 : Measurable fun z : Ω × ((Cd × Eq2) × Sph) => z.2.1.2.1.2 := (measurable_snd.comp measurable_fst).comp he
  have h1 : MeasurableSet {z : Ω × ((Cd × Eq2) × Sph) | Rl n j k (q z.1) z.2.1.1 z.2.1.2} :=
    measurableSet_setOfPred.2 ((meas_rl n j k).comp ((hq.comp hx).prodMk (hc.prodMk he)))
  have h2 : MeasurableSet {z : Ω × ((Cd × Eq2) × Sph) | z.2.1.1 ∈ G n} := hc (hG n)
  have h3 := meas_law (p := p) κ (hW.comp hx) hc (gapHeights p.q).law
  have h4 : MeasurableSet {z : Ω × ((Cd × Eq2) × Sph) | y ∈ Ioo z.2.1.2.1.1 z.2.1.2.1.2} :=
    (measurableSet_lt e0 measurable_const).inter (measurableSet_lt measurable_const e1)
  have h5 : Measurable fun z : Ω × ((Cd × Eq2) × Sph) =>
      exchange ((pairG K F (sgn K (fld0 p 0 (h z.1, z.2.1.1)))).run ((z.2.1.2.1.2 - y) / (z.2.1.2.1.2 - z.2.1.2.1.1))) := by
    refine N17_2Rev.continuous_exchange.measurable.comp (meas_runs.comp (Measurable.prodMk ?_ ?_))
    · exact hF.comp ((meas_sgn K).comp ((measurable_fld0 p 0).comp ((hh.comp hx).prodMk hc)))
    · exact (e1.sub_const y).div (e1.sub e0)
  have h6 := meas_lm ((by fun_prop : Continuous fun c : Cd => c.1.1).measurable.comp hc) h5 hv
  refine (h1.inter (h2.inter (h3.inter (h4.inter h6)))).congr ?_
  ext z
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- The interpolation in the section of the representative. -/
theorem Lay.eq0 {g : PlaneField} {S : ℝ → ℂ} (H : Lay K F p g S) : lowInterpolation K F p g = strip S := by
  obtain ⟨h1, h2⟩ := H.low 0
  have e : (fun s => deck 0 (S s)) = S := funext fun s => by simp [deck]
  rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero, e] at h1 h2
  exact h2 _ (Classical.epsilon_spec (p := interpolates K F p g) ⟨_, h1⟩)

/-- **The path in the section.** -/
theorem sec_fill (H : Inp K F) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, sectorShape K p (walls p x) ∧ ∃ T : Set Lens,
    (∀ l ∈ T, l.occupied p (walls p x) ∧ l.scaled) ∧
    Fam (wallLines p (walls p x)).1 (wallLines p (walls p x)).2 T (cld K F p (sectorField p x)) ∧
    ∀ φ S', Run (wallLines p (walls p x)).1 (wallLines p (walls p x)).2 T (cld K F p (sectorField p x)) φ S' →
      lowInterpolation K F p x.rep = Curve.ofFun fun t => dk (-(secIdx p (sectorField p x))) (pt (stp S' t)) := by
  rw [← cel_eq (F := F) hp]
  filter_upwards [fil_ae H hp] with x a1
  obtain ⟨T, hT, hF⟩ := a1.fam H.narrow
  obtain ⟨φ, S, R⟩ := pathStep _ _ _ _ hF
  have hG := lay_of a1 hT R
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨h1, h2⟩ := a1.shf m
  have hd : walls p x = sectorWalls p (shift x.rep (m * p.r)) := congrArg (sectorWalls p) hm
  have hs : sectorShape K p (sectorWalls p (shift x.rep (m * p.r))) := shape_shf a1.shape h1 h2
  have R' := R.deck h1 h2 fun l hl => cel_shf (K := K) (G := F) a1.shape (hT l hl).1 m x.rep
  have hT' : ∀ l ∈ {l | dl l (-m) ∈ T}, l.occupied p (sectorWalls p (shift x.rep (m * p.r))) ∧ l.scaled := fun l hl => by
    have h3 := occ_shf a1.shape h1 h2 (hT _ hl).1
    have h4 := scaled_dl (j := m).2 (hT _ hl).2
    rw [dl_neg'] at h3 h4
    exact ⟨h3, h4⟩
  have hB : ∀ l ∈ {l | dl l (-m) ∈ T}, (cel K F p (shift x.rep (m * p.r)) l).trace = closure half := fun l hl => by
    have h5 := cel_shf (K := K) (G := F) a1.shape (hT _ hl).1 m x.rep
    rw [dl_neg'] at h5
    rw [h5]
    exact (a1.fil _ (hT _ hl).1 (hT _ hl).2).2
  rw [hd, hm, secIdx_shift (r_pos hp)]
  refine ⟨hs, _, hT', ⟨R'.str, R'.inc, R'.all, R'.one, R'.cpt, R'.ch⟩, fun φ' S' hR' => ?_⟩
  rw [hG.eq0]
  exact strip_back R.cS R.top R.bot m ((hG.low m).2 _ (interp_of hs hR' hB hT').1) hR'.cS hR'.top hR'.bot

/-- **The interpolation is measurable.** -/
theorem measStep' : MeasStep := by
  intro K F p H hp
  have := prob_wp hp
  have hW := aem_walls hp
  have hF := aem_sector hp
  obtain ⟨J, hJ, hgap⟩ := N40_4Fin.fieldStep K p hp
  obtain ⟨κ, hκ, he, -⟩ := N40_4Fin.exists_cl hJ
  obtain ⟨ℓ, hℓ, hv⟩ := exists_vals hp
  obtain ⟨G, hG, hGm⟩ := exists_seen
  -- the path of a realization
  let Q : WPField p.r → (ℝ → Sph) → Prop := fun x f => ContinuousOn f (Icc 0 1) ∧
    lowInterpolation K F p x.rep = Curve.ofFun (fun t => dk (-(secIdx p (sectorField p x))) (f t)) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      (∀ n j k c e v, Rw K F p G (1 - t) n j k (ℓ (walls p x)) (κ (walls p x)) (sectorField p x) c e v → v = f t) ∧
      ((∀ n j k c e v, ¬ Rw K F p G (1 - t) n j k (ℓ (walls p x)) (κ (walls p x)) (sectorField p x) c e v) →
        f t = pt (lineArc (wallLines p (walls p x)).1.pos (1 - t)))
  have hQ : ∀ᵐ x ∂wpField p.r, ∃ f, Q x f := by
    filter_upwards [sec_fill H hp, ae_of_ae_map hW hv, ae_of_ae_map hW (ae_gd hp), ae_of_ae_map hW hgap, ae_of_ae_map hW he]
      with x ⟨hs, T, hT, HF, hlow⟩ a2 a3 a4 a5
    obtain ⟨u, w, t₀, t₁, hC, W, W'⟩ := exists_wal HF.str HF.inc HF.all HF.one
    have R := HF.run W hC W'
    have hlaw : ∀ l : Lens, l.occupied p (walls p x) → HasLawOn (κ (walls p x)) (l.field p 0) (gapHeights p.q).law := a5 ▸ a4.2
    refine ⟨_, OnePoint.continuous_coe.comp_continuousOn (stp_cont R.cS R.top R.bot), hlow _ _ R, fun t ht => ⟨fun n j k c e v hR => ?_, fun hn => ?_⟩⟩
    · rw [rw_val hG a3 a2 hs hlaw hT HF W hR]; exact (HF.stp_pth W ht).symm
    · refine (HF.stp_pth W ht).trans (can_wall ?_)
      by_contra hy
      obtain ⟨n, j, k, c, e, v, h⟩ := rw_ex hG a3 a2 hlaw hT HF W ⟨by linarith [ht.2], by linarith [ht.1]⟩ hy
      exact hn n j k c e v h
  have hE : ∃ E : WPField p.r → ℝ → Sph, ∀ᵐ x ∂wpField p.r, Q x (E x) := by
    have h1 : ∀ x, ∃ f, (∃ f, Q x f) → Q x f := fun x => by
      by_cases h : ∃ f, Q x f
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨fun _ => pole, fun h' => absurd h' h⟩
    choose E h2 using h1
    exact ⟨E, hQ.mono h2⟩
  obtain ⟨E, hE⟩ := hE
  -- the values at a fixed time
  have hval : ∀ t ∈ Icc (0:ℝ) 1, AEMeasurable (fun x => E x t) (wpField p.r) := fun t ht => by
    have : StandardBorelSpace Sph := inferInstance
    refine aem_codes (N40_4Fin.stdAe_wp (r_pos hp)) (Y := (Cd × Eq2) × Sph) (ι := ℕ × ℕ × ℤ)
      (R := fun i => {z | Rw K F p G (1 - t) i.1 i.2.1 i.2.2 (ℓ (hW.mk _ z.1)) (κ (hW.mk _ z.1)) (hF.mk _ z.1) z.2.1.1 z.2.1.2 z.2.2})
      (fun i => meas_rw (N48_1Fin.meas_pairG H.fill.meas) hGm κ hW.measurable_mk (hℓ.comp hW.measurable_mk) hF.measurable_mk _ _ _ _) (v := Prod.snd) measurable_snd
      (aem_low hp (1 - t)) ?_
    filter_upwards [hE, hW.ae_eq_mk, hF.ae_eq_mk] with x a1 a2 a3
    obtain ⟨b1, b2⟩ := a1.2.2 t ht
    refine ⟨fun i y hy => ?_, fun hn => b2 fun n j k c e v h => ?_⟩
    · have hy : Rw _ _ _ _ _ _ _ _ _ _ _ _ _ _ := hy
      rw [← a2, ← a3] at hy
      exact b1 _ _ _ _ _ _ hy
    · refine hn (n, j, k) ((c, e), v) ?_
      show Rw _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [← a2, ← a3]; exact h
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

end IGBlueprint.Lib.N53_1Fin
