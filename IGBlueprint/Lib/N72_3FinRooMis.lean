import IGBlueprint.Lib.N72_3FinRooDefs
import IGBlueprint.Lib.N55_1FinMss

/-!
# Node 72.3: contacts with walls of far sheets

As in 55.1 (`hn_ae`, `miss_reg`, `miss_rep`), with the number `k` of the sheet in place of `1`: almost surely no lens has a double point at a contact of a wall with
the wall of the sheet `k`, if `k * r` is above the half period. Used for `k = 2` if the two walls run on one line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Str sgn meas_sgn crd shape_shf occ_shf real_mem)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_12Fin (lf lf_deck)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)
open IGBlueprint.Lib.N38_1Fin (Vis Many countStep isClosed_vis)
open IGBlueprint.Lib.N29_8Plane (Hs)
open IGBlueprint.Lib.N55_1Fin

attribute [-instance] curveTopology

variable {K : ℝ} {p : Seed} {a c : Passage} {l : Lens} {k : ℤ}

/-- The contacts of the walls with the walls of the sheet `k`. -/
def Qk (k : ℤ) (a c : Passage) : Set ℂ := range c.pos ∩ range (deck k ∘ a.pos)
def Ql (k : ℤ) (a c : Passage) : Set ℂ := range (deck (-k) ∘ c.pos) ∩ range a.pos

/-- **The contacts of different sheets have harmonic measure zero.** -/
theorem hk_ae (hp : p.sector K) (hr : period p.q / 2 < k * p.r) : ∀ᵐ x ∂wpField p.r,
    (wallLines p (walls p x)).2.harmonicNull (Qk k (wallLines p (walls p x)).1 (wallLines p (walls p x)).2) ∧
    (wallLines p (walls p x)).1.harmonicNull (Ql k (wallLines p (walls p x)).1 (wallLines p (walls p x)).2) := by
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  obtain ⟨Φ, S, F, hW⟩ := N54_3Fin.walls_step hg hk
  have := isProb_plaw hg
  filter_upwards [N40_3Fin.of_plaw hg (N52_1Fin.n52_1 p (plaw p) _ _ _ hg hk (N54_2Fin.frame_pair hg F (3*π/2) (π/2))), hW,
    N48_6Fin.shf_ae hp] with x h1 ⟨e1, e2⟩ h3
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := h3 m
  have hw : walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  rw [hw]
  have hS : ∀ (α : ℝ) (i n : ℤ), deck n ∘ (sheets p α (S α x.rep) i).pos = (sheets p α (S α x.rep) (i + n)).pos := fun α i n =>
    funext fun s => (lf_deck (p := p) i n s).symm
  have ha : (wallLines p (sectorWalls p (shift x.rep (m * p.r)))).1.pos = (sheets p (π/2) (S (π/2) x.rep) m).pos := by
    rw [b1.pos, show (wallLines p (sectorWalls p x.rep)).1.pos = (sheets p (π/2) (S (π/2) x.rep) 0).pos by rw [e1]; rfl, hS, zero_add]
  have hc : (wallLines p (sectorWalls p (shift x.rep (m * p.r)))).2.pos = (sheets p (3*π/2) (S (3*π/2) x.rep) m).pos := by
    rw [b2.pos, show (wallLines p (sectorWalls p x.rep)).2.pos = (sheets p (3*π/2) (S (3*π/2) x.rep) 0).pos by rw [e2]; rfl, hS, zero_add]
  rw [half_period] at hr
  have h2 := fun i : ℤ => h1 i (i + k) (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add]
    linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  unfold Qk Ql
  rw [ha, hc, hS, hS]
  constructor
  · exact hn_congr hc.symm (h2 m).1
  · have := (h2 (m + -k)).2.1
    rw [neg_add_cancel_right] at this
    exact hn_congr ha.symm this

/-- **The bad points of a lens are null.** -/
theorem badk_null (hi : l.incident a c) (h1 : c.harmonicNull (Qk k a c)) (h2 : a.harmonicNull (Ql k a c)) :
    volume {y : ℝ | ∃ x : ℝ, x ≠ 0 ∧ y = -x⁻¹ ∧ ∃ z ∈ Qk k a c ∪ Ql k a c, l.chart (realPt x) = packed z} = 0 := by
  have hE := ext_lens hi.1
  obtain ⟨z₀, -, h3⟩ := hi.2.1
  have h4 : points l.dom ⊆ a.above ∩ c.below := h3 ▸ connectedComponentIn_subset _ _
  have n1 := h1 _ _ hE (.inr (image_mono (h4.trans inter_subset_right)))
  have n2 := h2 _ _ hE (.inl (image_mono (h4.trans inter_subset_left)))
  have h5 : volume ({x : ℝ | x ≠ 0} ∩ ({x : ℝ | (Gl ∘ l.chart) (realPt x) ∈ pt '' Qk k a c} ∪ {x : ℝ | (Gl ∘ l.chart) (realPt x) ∈ pt '' Ql k a c})) = 0 :=
    measure_mono_null inter_subset_right (measure_union_null n1 n2)
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (f := fun x : ℝ => -x⁻¹)
    (fun x hx => ((differentiableAt_inv hx.1).neg).differentiableWithinAt) h5)
  rintro _ ⟨x, hx, rfl, z, hz, e⟩
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  have e' : (Gl ∘ l.chart) (realPt x) = pt z := by show Gl (l.chart (realPt x)) = _; rw [e, Gl_packed]
  exact hz.imp (fun h => ⟨z, h, e'.symm⟩) fun h => ⟨z, h, e'.symm⟩

/-- The bad set: a double point of the chord at a contact of two sheets. -/
def Bk (k : ℤ) (K : ℝ) : Set ((C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ))) :=
  {q | q.2.2.1 ≠ 0 ∧ (Tendsto (fun n => q.1.1 (up q.2.2.1 n)) atTop (𝓝 (q.1.2.2 q.2.2.2.1)) ∧ q.1.2.2 q.2.2.2.1 = deck k (q.1.2.1 q.2.2.2.2) ∨
    Tendsto (fun n => q.1.1 (up q.2.2.1 n)) atTop (𝓝 (q.1.2.1 q.2.2.2.2)) ∧ deck (-k) (q.1.2.2 q.2.2.2.1) = q.1.2.1 q.2.2.2.2) ∧
    ∃ n : ℕ, Vis (graphPath K (criticalPair K) (sgn K q.2.1)) (1 / ((n : ℝ) + 1)) 2 (realPt (-q.2.2.1⁻¹))}

theorem measBk (hK : 0 < K) : MeasurableSet (Bk k K) := by
  have m1 : Measurable fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) => q.2.2.1 := by fun_prop
  have hup : ∀ n, Continuous fun x : ℝ => up x n := fun n => Continuous.subtype_mk (by fun_prop) _
  have ev : ∀ {A : Type} [TopologicalSpace A] [LocallyCompactPair A ℂ], Continuous fun q : C(A, ℂ) × A => q.1 q.2 := by
    intro A _ _; fun_prop
  have m2 : ∀ n, Measurable fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) => q.1.1 (up q.2.2.1 n) := fun n => by
    have h1 : Continuous fun q : C(Hs, ℂ) × Hs => q.1 q.2 := by fun_prop
    exact h1.measurable.comp ((measurable_fst.comp measurable_fst).prodMk ((hup n).measurable.comp m1))
  have h2 : Continuous fun q : C(ℝ, ℂ) × ℝ => q.1 q.2 := by fun_prop
  have m3 : Measurable fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) => q.1.2.2 q.2.2.2.1 :=
    h2.measurable.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk (by fun_prop))
  have m4 : Measurable fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) => q.1.2.1 q.2.2.2.2 :=
    h2.measurable.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk (by fun_prop))
  have hd := fun m : ℤ => (N48_4Fin.deck_cont m).measurable
  have hg : Measurable fun f : HField => graphPath K (criticalPair K) (sgn K f) :=
    (N15_6.fieldGraph_graphPath hK (N3_2.ordered_adj _ _)).1.comp (meas_sgn K)
  have m5 : Measurable fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) =>
      (graphPath K (criticalPair K) (sgn K q.2.1), realPt (-q.2.2.1⁻¹)) :=
    (hg.comp (measurable_fst.comp measurable_snd)).prodMk (N8_1Fin.continuous_realPt.measurable.comp m1.inv.neg)
  refine (m1 (measurableSet_singleton 0).compl).inter (MeasurableSet.inter (.union ?_ ?_) ?_)
  · exact (measurableSet_tendsto_fun m2 m3).inter (measurableSet_eq_fun m3 ((hd k).comp m4))
  · exact (measurableSet_tendsto_fun m2 m4).inter (measurableSet_eq_fun ((hd (-k)).comp m3) m4)
  · have e : {q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) |
        ∃ n : ℕ, Vis (graphPath K (criticalPair K) (sgn K q.2.1)) (1 / ((n : ℝ) + 1)) 2 (realPt (-q.2.2.1⁻¹))} =
        ⋃ n : ℕ, (fun q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) =>
          (graphPath K (criticalPair K) (sgn K q.2.1), realPt (-q.2.2.1⁻¹))) ⁻¹' {x | Vis x.1 (1 / ((n : ℝ) + 1)) 2 x.2} := by
      ext q; simp only [mem_iUnion, mem_preimage, mem_ofPred_eq]
    show MeasurableSet {q : (C(Hs, ℂ) × (C(ℝ, ℂ) × C(ℝ, ℂ))) × HField × (ℝ × (ℝ × ℝ)) |
        ∃ n : ℕ, Vis (graphPath K (criticalPair K) (sgn K q.2.1)) (1 / ((n : ℝ) + 1)) 2 (realPt (-q.2.2.1⁻¹))}
    rw [e]
    exact MeasurableSet.iUnion fun n => m5 (isClosed_vis _ 2).measurableSet

/-- **No lens has a double point at a contact of two sheets**, in the regular section. -/
theorem missk_reg (hp : p.sector K) (hr : period p.q / 2 < k * p.r) : ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled →
    ∀ x' : ℝ, x' ≠ 0 → ∀ z ∈ Qk k (wallLines p (walls p x)).1 (wallLines p (walls p x)).2 ∪ Ql k (wallLines p (walls p x)).1 (wallLines p (walls p x)).2,
      l.chart (realPt x') = packed z → (crd K p (sectorField p x) l).visits (realPt (-x'⁻¹)) ≤ 1 := by
  have hK : 4 < K := hp.1
  obtain ⟨J, hJ, hR⟩ := N40_4Fin.fieldStep K p hp
  have h1 := code_back hp hJ (measBk (k := k) (K := K) (by linarith)) (by
    filter_upwards [hR, N42_4Fin.ae_walls hp (q := fun d => (wallLines p d).2.harmonicNull (Qk k (wallLines p d).1 (wallLines p d).2) ∧
      (wallLines p d).1.harmonicNull (Ql k (wallLines p d).1 (wallLines p d).2)) (hk_ae (k := k) hp hr)] with d hd ⟨n1, n2⟩ l hl hs
    obtain ⟨h2, h3⟩ := hd.2 l hl
    have h4 := miss_gap hK (badk_null (k := k) hl.1 n1 n2)
    rw [← hp.2.1, ← h3] at h4
    filter_upwards [ae_of_ae_map h2 h4] with y hy q w hq ⟨b1, b2, n, b3⟩
    have hv := hl.1.1
    have key : ∃ z ∈ Qk k (wallLines p d).1 (wallLines p d).2 ∪ Ql k (wallLines p d).1 (wallLines p d).2, l.chart (realPt w.1) = packed z := by
      simp only [hq.lift, hq.low, hq.upp] at b2
      rcases b2 with ⟨b4, b5⟩ | ⟨b4, b5⟩
      · exact ⟨_, .inl ⟨⟨_, rfl⟩, ⟨w.2.2, b5.symm⟩⟩, bdry hv b4⟩
      · exact ⟨_, .inr ⟨⟨w.2.1, b5⟩, ⟨_, rfl⟩⟩, bdry hv b4⟩
    have h5 := hy _ ⟨w.1, b1, rfl, key⟩
    exact absurd ((N38_1Fin.visits_of_many ⟨_, by positivity, b3⟩).trans h5) (by norm_num))
  filter_upwards [h1, N53_5Fin.two_ae hp, N42_4Fin.ae_gd hp |> ae_of_ae_map (N42_4Fin.aem_walls hp)] with x a1 ⟨_, a2⟩ a3 l hl hs x' hx z hz e
  by_contra hn
  have hv := hl.1.1
  have hL := a3.lift hl
  have hch := a2.chd l hl hs
  obtain ⟨n, hb⟩ := N38_1Fin.many_scale ((countStep _ (by
    show (crd K p (sectorField p x) l).run 0 ≠ (crd K p (sectorField p x) l).run 1
    rw [hch.st, hch.fn]; exact OnePoint.coe_ne_infty _) 2 _).2 (two_le_iff.1 (not_le.1 hn)))
  have hlift := bdry' hv e
  let F : C(Hs, ℂ) := ⟨fun z => l.liftMap z, continuousOn_iff_continuous_domRestrict.1 (N34_5FinDsk.lift_conf hv).1.continuousOn⟩
  have hq : Rel p l (walls p x) (F, ⟨_, a3.two.lo.cont⟩, ⟨_, a3.two.up.cont⟩) := ⟨fun _ => rfl, rfl, rfl⟩
  rcases hz with ⟨⟨s, e1⟩, t, e2⟩ | ⟨⟨s, e1⟩, t, e2⟩
  · exact a1 l hl hs _ (x', s, t) hq ⟨hx, .inl ⟨by show Tendsto _ _ (𝓝 (_)); rw [← e1] at hlift; exact hlift, e1.trans e2.symm⟩, n, hb⟩
  · exact a1 l hl hs _ (x', s, t) hq ⟨hx, .inr ⟨by show Tendsto _ _ (𝓝 (_)); rw [← e2] at hlift; exact hlift, e1.trans e2.symm⟩, n, hb⟩

/-- **No lens has a double point at a contact of two sheets**, in the stored section. -/
theorem missk_rep (hp : p.sector K) (hr : period p.q / 2 < k * p.r) : ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (sectorWalls p x.rep) → l.scaled →
    ∀ x' : ℝ, x' ≠ 0 → ∀ z ∈ Qk k (wa p x.rep) (wc p x.rep) ∪ Ql k (wa p x.rep) (wc p x.rep),
      l.chart (realPt x') = packed z → (crd K p x.rep l).visits (realPt (-x'⁻¹)) ≤ 1 := by
  filter_upwards [missk_reg hp hr, sec_ae hp] with x a1 G l hl hs x' hx z hz e
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := G.shf m
  have hw : walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  rw [hw, hm] at a1
  have h1 := a1 (dl l m) (occ_shf G.two.shape b1 b2 hl) (scaled_dl.2 hs) x' hx (deck m z) (by
    unfold Qk Ql
    rw [b1.pos, b2.pos]
    refine hz.imp ?_ ?_
    · rintro ⟨⟨s, e1⟩, t, e2⟩
      have e1 : (wc p x.rep).pos s = z := e1
      have e2 : deck k ((wa p x.rep).pos t) = z := e2
      refine ⟨⟨s, congrArg (deck m) e1⟩, t, ?_⟩
      rw [← e2]
      show deck k (deck m _) = deck m (deck k _)
      rw [deck_deck, deck_deck, add_comm]; rfl
    · rintro ⟨⟨s, e1⟩, t, e2⟩
      have e1 : deck (-k) ((wc p x.rep).pos s) = z := e1
      have e2 : (wa p x.rep).pos t = z := e2
      refine ⟨⟨s, ?_⟩, t, congrArg (deck m) e2⟩
      rw [← e1]
      show deck (-k) (deck m _) = deck m (deck (-k) _)
      rw [deck_deck, deck_deck, add_comm]; rfl) (by
    show dk m (l.chart (realPt x')) = _
    rw [e, dk_packed])
  rwa [N48_6Fin.crd_shf G.two.shape hl m x.rep] at h1

end IGBlueprint.Lib.N72_3Fin.Roo
