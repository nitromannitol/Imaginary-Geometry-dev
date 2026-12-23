import IGBlueprint.Lib.N55_1FinVwB

/-!
# Node 55.1: the counts of visits of the strip path, in both sections

`viewStep`: the step 3. The chord facts hold for all gaps by the conditional law of the gaps (`N42_4Fin.lawStep`); a whole period moves the
strip path by one deck translation, so its projection is the same in every section.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Chd Str Shf crd sgn meas_sgn strip shape_shf occ_shf concat_of exch_closure estp)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl expPacked_dk)
open IGBlueprint.Lib.N53_5Fin (Hi way Two two_ae)

variable {K : ℝ} {p : Seed} {g : PlaneField}

theorem cv_gap (hK : 4 < K) : ∀ᵐ f ∂(gapHeights (dual K)).law, Cv K (graphPath K (criticalPair K) (sgn K f)) := by
  have hK0 : 0 < K := by linarith
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, Cv K (graphPath K (criticalPair K) g) := by
    have h2 : ∀ᵐ b ∂chordal K (criticalPair K), Cv K b := chordStep K hK
    rw [show chordal K (criticalPair K) = (paired K (criticalPair K)).map Prod.fst from (N15_6.paired_fst hK0 hw).symm] at h2
    have hF := N15_6.fieldGraph_graphPath hK0 hw
    have h5 : (paired K (criticalPair K)).map Prod.fst = ((criticalPair K).field K).map (graphPath K (criticalPair K)) := by
      rw [← N4_1.paired_snd' hK0 hw, Measure.map_map hF.1 measurable_snd]
      exact Measure.map_congr (hF.2.mono fun x h => h.symm)
    rw [h5] at h2
    exact ae_of_ae_map hF.1.aemeasurable h2
  rw [← N53_5Fin.law_big hK] at h1
  exact ae_of_ae_map (meas_sgn K).aemeasurable h1

/-- The facts on one field and its sections. -/
structure Sec (K : ℝ) (p : Seed) (g : PlaneField) : Prop where
  two : Two K p g
  cv : ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → Cv K (crd K p g l)
  shf : ∀ m : ℤ, Shf m (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p (shift g (m * p.r)))).1 ∧
    Shf m (wallLines p (sectorWalls p g)).2 (wallLines p (sectorWalls p (shift g (m * p.r)))).2

theorem sec_ae (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, Sec K p x.rep := by
  have hq : ∀ᵐ f ∂(gapHeights p.q).law, Cv K (graphPath K (criticalPair K) (sgn K f)) := by
    rw [show p.q = dual K from hp.2.1]; exact cv_gap hp.1
  filter_upwards [two_ae hp, N48_6Fin.shf_ae hp, N42_4Fin.lawStep K p _ hp hq] with x ⟨a1, _⟩ a2 a5
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := a2 m
  have hw : walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  rw [hw, hm] at a5
  refine ⟨a1, fun l h1 h2 => ?_, a2⟩
  rw [← N48_6Fin.crd_shf a1.shape h1 m x.rep]
  exact a5 _ (occ_shf a1.shape b1 b2 h1) ((scaled_dl (j := m)).2 h2)

/-- The strip path below eight. -/
theorem low_path (hK : narrow K) (G : Sec K p g) : ∃ T φ S, (∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled) ∧
    N48_4Fin.Run (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2 T (crd K p g) φ S ∧
    ∀ m : ℤ, conicalPath K p (shift g (m * p.r)) = strip fun s => deck m (S s) := by
  have H : N48_6Fin.Sct K p g := ⟨G.two.shape, G.two.str, G.shf, G.two.chd⟩
  obtain ⟨T, hT, hF⟩ := H.fam hK
  obtain ⟨φ, S, R⟩ := N48_6Fin.pathStep _ _ _ _ hF
  have hS := N48_6Fin.stg_of H hT R
  refine ⟨T, φ, S, hT, R, fun m => ?_⟩
  obtain ⟨h1, h2⟩ := hS.low m
  rw [show conicalPath K p (shift g (m * p.r)) = lowStrip K p (shift g (m * p.r)) from ite_eq_left hK.2]
  exact h2 _ (Classical.epsilon_spec (p := concatenates K p (shift g (m * p.r))) ⟨_, h1⟩)

theorem shift_zero (g : PlaneField) (r : ℝ) : shift g (((0:ℤ):ℝ) * r) = g := by
  rw [Int.cast_zero, zero_mul]; exact N21_2.shift_zero g

theorem low_view (hK : narrow K) (G : Sec K p g) :
    Vw K (wa p g) (wc p g) (conicalPath K p g) ∧ ∀ m : ℤ, Pj K p (shift g (m * p.r)) = Pj K p g := by
  obtain ⟨T, φ, S, hT, R, hS⟩ := low_path hK G
  have h0 : conicalPath K p g = strip S := by
    have := hS 0
    rw [shift_zero] at this
    rw [this]; exact congrArg strip (deck0f S)
  constructor
  · rw [h0]
    exact (run_lz R fun l hl => (hT l hl).1).view (fun l hl => G.cv l (hT l hl).1 (hT l hl).2) (run_prj R)
  · intro m
    obtain ⟨h1, h2⟩ := G.shf m
    have hsh := G.two.shape
    have R' := R.deck h1 h2 (B' := fun l => crd K p (shift g (m * p.r)) l) fun l hl => N48_6Fin.crd_shf hsh (hT l hl).1 m g
    unfold Pj
    rw [hS m, h0, R'.map_exp, R.map_exp]
    refine N1_2.ofFun_congr fun u hu => ?_
    unfold estp
    rcases N29_5Fin.Icc_cases hu with rfl | rfl | h
    · rw [N48_4Fin.stp_zero, N48_4Fin.stp_zero]
    · rw [N48_4Fin.stp_one, N48_4Fin.stp_one]
    · rw [N48_4Fin.stp_mid _ h, N48_4Fin.stp_mid _ h, N34_5FinPrj.expPacked_pk, N34_5FinPrj.expPacked_pk, N29_5Fin.exp_deck]

/-- The one lens from eight on. -/
theorem high_hi (hK : 8 ≤ K) (G : Two K p g) : Hi (wa p g) (wc p g) (occupiedStrip p (sectorWalls p g)) (crd K p g (occupiedStrip p (sectorWalls p g))) :=
  have hG := G.shape.2.2.2.2.2.1 hK
  ⟨G.str, hG.1, hG.2, G.lens.1.1, G.chd _ G.lens.1 G.lens.2⟩

theorem high_path (hK : 8 ≤ K) (g : PlaneField) : conicalPath K p g =
    Curve.ofFun (way (occupiedStrip p (sectorWalls p g)) (crd K p g (occupiedStrip p (sectorWalls p g)))) := ite_eq_right (not_lt.2 hK)

theorem high_view (hK : 8 ≤ K) (G : Sec K p g) :
    Vw K (wa p g) (wc p g) (conicalPath K p g) ∧ ∀ m : ℤ, Pj K p (shift g (m * p.r)) = Pj K p g := by
  have key : ∀ {g}, Two K p g → _ := fun {g} (G : Two K p g) =>
    hi_lz (high_hi hK G) (fun l' h' => by
      have hG := G.shape.2.2.2.2.2.1 hK
      exact (N46_3Fin.dom_full hG.2 G.lens.1.1).trans (N46_3Fin.dom_full hG.2 h').symm)
      (by have := G.trace hK; exact this)
  obtain ⟨k1, k2, k3⟩ := key G.two
  constructor
  · rw [high_path hK]
    exact k1.view (by rintro _ rfl; exact G.cv _ G.two.lens.1 G.two.lens.2) k2
  · intro m
    obtain ⟨h1, h2⟩ := G.shf m
    have hsh := G.two.shape
    have hsh' := shape_shf hsh h1 h2
    have hG := hsh.2.2.2.2.2.1 hK
    have hG' := hsh'.2.2.2.2.2.1 hK
    have str' := G.two.str.deck h1 h2
    set l := occupiedStrip p (sectorWalls p g) with hl
    have ol := G.two.lens
    have o1 := occ_shf hsh h1 h2 ol.1
    have o2 := (scaled_dl (j := m)).2 ol.2
    have hex : (occupiedStrip p (sectorWalls p (shift g (m * p.r)))).occupied p (sectorWalls p (shift g (m * p.r))) ∧
        (occupiedStrip p (sectorWalls p (shift g (m * p.r)))).scaled :=
      Classical.epsilon_spec (p := fun l : Lens => l.occupied p (sectorWalls p (shift g (m * p.r))) ∧ l.scaled) ⟨_, o1, o2⟩
    set l' := occupiedStrip p (sectorWalls p (shift g (m * p.r))) with hl'
    obtain ⟨e1, e2⟩ := N46_3Fin.ends_full str' hG'.1 hex.1.1
    obtain ⟨e3, e4⟩ := N46_3Fin.ends_full str' hG'.1 o1.1
    obtain ⟨g1, g2⟩ := N48_4Fin.gapChord_same hsh'.2.2.2.1 str'.la str'.lc hsh'.1.1 hex.1.1 hex.1.2 hex.2 o1.1 o1.2 o2
      ((N46_3Fin.dom_full hG'.2 hex.1.1).trans (N46_3Fin.dom_full hG'.2 o1.1).symm) (e1.trans e3.symm) (e2.trans e4.symm) p (shift g (m * p.r))
    have hc : crd K p (shift g (m * p.r)) l' = crd K p g l := by
      rw [← N48_6Fin.crd_shf hsh ol.1 m g]
      unfold crd; rw [g1]
    have hway : ∀ t ∈ Icc (0:ℝ) 1, way l' (crd K p g l) t = dk m (way l (crd K p g l) t) := fun t ht =>
      g2 ((high_hi hK G.two).mem ht)
    have hcl := (high_hi hK G.two).cont
    have hc2 : ContinuousOn (fun t => dk m (way l (crd K p g l) t)) (Icc 0 1) := (dk m).continuous.comp_continuousOn hcl
    unfold Pj
    rw [high_path hK, high_path hK, ← hl, ← hl', hc,
      N1_2.ofFun_congr (g := fun t => dk m (way l (crd K p g l) t)) hway,
      N62_7Fin.map_ofFun hcl k3, N62_7Fin.map_ofFun hc2 (by simpa only [expPacked_dk] using k3)]
    simp only [expPacked_dk]
    rfl

/-- **Step 3.** -/
theorem viewStep : ViewStep := by
  intro K p hp
  filter_upwards [sec_ae hp] with x G
  obtain ⟨m, hm⟩ := sector_shift p x
  have h : Vw K (wa p x.rep) (wc p x.rep) (conicalPath K p x.rep) ∧ ∀ m : ℤ, Pj K p (shift x.rep (m * p.r)) = Pj K p x.rep := by
    rcases lt_or_ge K 8 with h | h
    · exact low_view ⟨hp.1, h⟩ G
    · exact high_view h G
  exact ⟨h.1, hm ▸ h.2 m⟩

end IGBlueprint.Lib.N55_1Fin
