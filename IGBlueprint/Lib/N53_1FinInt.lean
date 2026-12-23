import IGBlueprint.Lib.N53_1FinChd
import IGBlueprint.Lib.N48_6FinWrd

/-!
# Node 53.1: the path through the filled cells

`interp_of`: a path which runs through one scaled lens of each component along the paired filling gives an interpolation, and it is the only one.
This is `concat_of` of node 48.4 with the paired fillings in place of the chords. `cel_shf`: the filling of a cell moves with the sheets.
`pathStep`: the step `PathStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_2 (properLine_deck)
open IGBlueprint.Lib.N29_5Fin (lineArc pk packed_trace precedes_iff mem_closure_upSet mem_closure_downSet)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_6Fin (Fam Sct realStep pathStep)

variable {B : Lens → Curve} {T : Set Lens} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {K : ℝ} {G : HGraph} {p : Seed} {h g : PlaneField} {d : Walls} {l : Lens}

/-- **The filling of a cell on another sheet.** -/
theorem cel_shf (hs : sectorShape K p d) (hl : l.occupied p d) (m : ℤ) (g : PlaneField) :
    cel K G p (shift g (m * p.r)) (dl l m) = cel K G p g l := by
  have la := (line_iff.1 hs.1).2
  have lc := (line_iff.1 hs.2.1).2
  have hok := (N36_2Fin.incident_dl la (properLine_deck la 0) lc (properLine_deck lc 0) rfl rfl hl.1
    (a' := {(wallLines p d).1 with pos := deck 0 ∘ (wallLines p d).1.pos})
    (c' := {(wallLines p d).2 with pos := deck 0 ∘ (wallLines p d).2.pos})).1
  unfold cel Lens.signedGap
  rw [N48_6Fin.field_dl hl.1.1 hok (N40_4Fin.project_conf hl.1 hs.2.2.2.1).2.1 p m g]

/-- **The path covers the closed band.** -/
theorem full_trace (hsh : sectorShape K p d) (H : Run (wallLines p d).1 (wallLines p d).2 T B φ S)
    (hf : sectorFrontiers p d (strip S)) (hB : ∀ l ∈ T, (B l).trace = closure half) : (strip S).trace = packedSector p d := by
  have la := H.str.la
  have lc := H.str.lc
  have e : (strip S).trace = (fun u => pt (stp S u)) '' Icc 0 1 := N48_6Fin.strip_trace H.cS H.top H.bot
  refine hf.2.2.2.1.antisymm ?_
  rintro _ (rfl | rfl | ⟨z, ⟨h1, h2⟩, rfl⟩)
  · rw [← hf.2.1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · rw [← hf.1]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have wall : ∀ {a : Passage}, ProperLine a.pos → a.packedLine.trace ⊆ (strip S).trace → z ∈ range a.pos → packed z ∈ (strip S).trace := by
    rintro a hl hs ⟨s, rfl⟩
    refine hs ?_
    rw [packed_trace hl]
    exact ⟨_, ⟨Real.sigmoid s, Ioo_subset_Icc_self (sig_mem s), rfl⟩, congrArg pt (by rw [N29_5Fin.lineArc_mid (sig_mem s), lt_sig]; rfl)⟩
  rcases tri la z with h | h | h
  · exact absurd h ((mem_closure_upSet la).1 h1)
  · exact wall la hf.2.2.2.2.2.2.2.2.1.1 h
  rcases tri lc z with h' | h' | h'
  · have hz : z ∈ sectorInterior p d := ⟨h, h'⟩
    obtain ⟨l, hl, -, e1⟩ := hsh.2.2.2.2.1 _ ⟨z, hz, rfl⟩
    obtain ⟨l', hl', e2⟩ := H.all l hl.1
    have h3 : z ∈ points l'.dom := by rw [e2, e1]; exact mem_connectedComponentIn hz
    obtain ⟨x, hx, e3⟩ := (H.inc l' hl').1.2.2.2.1.surjOn (subset_closure (⟨z, h3, rfl⟩ : packed z ∈ l'.room))
    have h4 : exchange x ∈ (B l').trace := by rw [hB l' hl']; exact exch_closure hx
    obtain ⟨v, hv, e4⟩ := h4
    rw [e]
    refine ⟨Real.sigmoid (φ l' v), Ioo_subset_Icc_self (sig_mem _), ?_⟩
    show pt (stp S (Real.sigmoid (φ l' v))) = _
    rw [H.stp_lens hl' hv, e4, N3_2.exchange_exchange, e3]
  · exact wall lc hf.2.2.2.2.2.2.2.2.2.1.1 h'
  · exact absurd h' ((mem_closure_downSet lc).1 h2)

/-- **The strip path is the only interpolation of the lenses.** -/
theorem interp_of (hsh : sectorShape K p (sectorWalls p h))
    (H : Run (wallLines p (sectorWalls p h)).1 (wallLines p (sectorWalls p h)).2 T (cel K G p h) φ S)
    (hB : ∀ l ∈ T, (cel K G p h l).trace = closure half)
    (hT : ∀ l ∈ T, l.occupied p (sectorWalls p h) ∧ l.scaled) :
    interpolates K G p h (strip S) ∧ ∀ Y, interpolates K G p h Y → Y = strip S := by
  obtain ⟨s₀, s₁, t₀, t₁, -, W, W'⟩ := exists_wal H.str H.inc H.all H.one
  obtain ⟨P, hP⟩ := H.exists_pos W
  obtain ⟨P', hP'⟩ := H.exists_pos W'
  obtain ⟨χ, hX⟩ := H.exists_ck
  have la := H.str.la
  have lc := H.str.lc
  have hI : (wallLines p (sectorWalls p h)).1.I = univ := hsh.1.1
  have hG : InjOn Complex.exp ((wallLines p (sectorWalls p h)).1.gapRegion (wallLines p (sectorWalls p h)).2) := hsh.2.2.2.1
  have hfr := H.frontiers W hP W' hP'
  have hti := H.tiled W hP fun l hl => (hT l hl).1
  have hin : ∀ l : Lens, l.occupied p (sectorWalls p h) → l.scaled → l.inward (strip S) = pairedBlock K G p l h := by
    intro l hl hs
    obtain ⟨l', hl', e⟩ := H.all l hl.1
    obtain ⟨e1, e2, e3⟩ := H.str.twin hl.1 (H.inc l' hl') e
    have e4 : l.inward (strip S) = l'.inward (strip S) := by unfold Lens.inward; rw [e2, e3]
    obtain ⟨g1, g2⟩ := gapChord_same hG la lc hI (H.inc l' hl') (hT l' hl').1.2 (hT l' hl').2 hl.1 hl.2 hs e e2 e3 p h
    rw [e4, H.inward_eq W hP hX hl']
    unfold pairedBlock
    rw [show cel K G p h l = cel K G p h l' by unfold cel Lens.signedGap; rw [g1]]
    refine N17_2Chart.map_congr subset_rfl fun x hx => ?_
    exact g2 (exch_closure ((H.ch l' hl').sub hx))
  refine ⟨⟨hfr, hti, full_trace hsh H hfr hB, hin⟩, fun Y hY => ?_⟩
  have key : ∀ {Y}, interpolates K G p h Y → Sat (wallLines p (sectorWalls p h)).1 (wallLines p (sectorWalls p h)).2 T (cel K G p h)
      (wallLines p (sectorWalls p h)).1.pos (Con (wallLines p (sectorWalls p h)).1 (wallLines p (sectorWalls p h)).2) s₀ s₁ Y := by
    rintro Y ⟨⟨-, -, -, -, -, -, -, -, hb, -⟩, ⟨h1, -, h3, -⟩, -, h4⟩
    refine ⟨H.str, H.inc, H.one, H.ch, W, fun y hy => ?_, fun y hy y' hy' hyy => ?_, fun y hy => ?_, fun z hz hzn => ?_, fun l hl => ?_⟩
    · exact hb.1 (by rw [packed_trace la]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · have m : ∀ {y}, y ∈ Icc (0:ℝ) 1 → pt (lineArc (wallLines p (sectorWalls p h)).1.pos y) ∈ (wallLines p (sectorWalls p h)).1.packedLine.trace :=
        fun {y} hy => by rw [packed_trace la]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ((hb.2 _ (m hy) _ (m hy')).1 ((precedes_iff la hy hy').2 hyy)).2.2
    · exact h1 _ ((W.kon y (W.Zs hy)).2 hy)
    · obtain ⟨U, ⟨l, hl, -, h5, h6⟩, -⟩ := h3 z ⟨hz, hzn⟩
      obtain ⟨l', hl', e⟩ := H.all l hl.1
      obtain ⟨e1, e2, e3⟩ := H.str.twin hl.1 (H.inc l' hl') e
      refine ⟨l', hl', e1 ▸ h5, ?_⟩
      unfold Lens.inInterval at h6 ⊢
      rw [e2, e3]; exact h6
    · exact h4 l (hT l hl).1 (hT l hl).2
  exact (key hY).uniq (key ⟨hfr, hti, full_trace hsh H hfr hB, hin⟩)

/-- **An almost sure property of the critical field holds in all cells at once**, in every section of the field. -/
theorem cells_ae (hK : narrow K) (hp : p.sector K) {Ψ : HField → Prop} (hΨ : ∀ᵐ g ∂N48_3Fin.JJ K, Ψ g) :
    ∀ᵐ x ∂wpField p.r, ∀ n : ℤ, ∀ l : Lens, l.occupied p (sectorWalls p (shift x.rep (n * p.r))) → l.scaled →
      Ψ (l.signedGap p (shift x.rep (n * p.r))) := by
  have h1 : ∀ᵐ f ∂(gapHeights p.q).law, Ψ (sgn K f) := by
    rw [hp.2.1]
    have h2 : ∀ᵐ g ∂(gapHeights (dual K)).law.map (sgn K), Ψ g := by rw [law_signed hK]; exact hΨ
    exact ae_of_ae_map (meas_sgn K).aemeasurable h2
  filter_upwards [realStep K p hK hp, N42_4Fin.lawStep K p (fun f => Ψ (sgn K f)) hp h1] with x a1 a2 n l hl hs
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := a1.shf n
  obtain ⟨c1, c2⟩ := a1.shf m
  have hsn : sectorShape K p (sectorWalls p (shift x.rep (n * p.r))) := shape_shf a1.shape b1 b2
  -- back to the section of `rep`, and on to the section of the lower wall
  have h0 : (dl l (-n)).occupied p (sectorWalls p x.rep) := occ_shf hsn b1.symm b2.symm hl
  have h3 : (dl (dl l (-n)) m).occupied p (sectorWalls p (sectorField p x)) := by rw [hm]; exact occ_shf a1.shape c1 c2 h0
  have h4 := a2 _ h3 (scaled_dl.2 (scaled_dl.2 hs))
  have e : ∀ {d : Walls} {l : Lens}, sectorShape K p d → l.occupied p d → ∀ (m : ℤ) (g : PlaneField),
      (dl l m).field p 0 (shift g (m * p.r)) = l.field p 0 g := by
    intro d l hs hl m g
    have la := (line_iff.1 hs.1).2
    have lc := (line_iff.1 hs.2.1).2
    have hok := (N36_2Fin.incident_dl la (properLine_deck la 0) lc (properLine_deck lc 0) rfl rfl hl.1
      (a' := {(wallLines p d).1 with pos := deck 0 ∘ (wallLines p d).1.pos})
      (c' := {(wallLines p d).2 with pos := deck 0 ∘ (wallLines p d).2.pos})).1
    exact N48_6Fin.field_dl hl.1.1 hok (N40_4Fin.project_conf hl.1 hs.2.2.2.1).2.1 p m g
  have e1 : (dl (dl l (-n)) m).field p 0 (sectorField p x) = l.field p 0 (shift x.rep (n * p.r)) := by
    rw [hm, e a1.shape h0 m x.rep]
    have h5 := e a1.shape h0 n x.rep
    rw [dl_neg'] at h5; exact h5.symm
  rw [e1] at h4
  have e2 : l.signedGap p (shift x.rep (n * p.r)) = sgn K (l.field p 0 (shift x.rep (n * p.r))) := by
    unfold Lens.signedGap sgn; rw [hp.2.1]
  rw [e2]; exact h4

/-- What the path through the filled cells uses of the field `g`. -/
structure Fil (K : ℝ) (G : HGraph) (p : Seed) (g : PlaneField) : Prop extends Sct K p g where
  fil : ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → Chd (cel K G p g l) ∧ (cel K G p g l).trace = closure half

theorem fil_ae (H : Inp K G) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, Fil K G p x.rep := by
  have h1 := (chd_cel H).and (N48_3Fin.pair_ae H.narrow H.fill)
  filter_upwards [realStep K p H.narrow hp, cells_ae H.narrow hp h1] with x a1 a2
  refine ⟨a1, fun l hl hs => ?_⟩
  have h2 := a2 0 l (by rwa [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]) hs
  rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h2
  exact ⟨h2.1, h2.2.2.2.1⟩

/-- The lenses of a realization with their fillings. -/
theorem Fil.fam (hK : narrow K) (H : Fil K G p g) : ∃ T : Set Lens, (∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled) ∧
    Fam (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2 T (cel K G p g) := by
  obtain ⟨T, hT, hall, hone⟩ := exists_pick H.shape
  exact ⟨T, hT, H.str, fun l hl => (hT l hl).1.1, hall, hone, fun l hl => (H.shape.2.2.2.2.2.2 hK.2).2 _ (hT l hl).1.1.2.1,
    fun l hl => (H.fil l (hT l hl).1 (hT l hl).2).1⟩

/-- **The interpolation in every section**, for a path through the lenses. -/
theorem lay_of (H : Fil K G p g) (hT : ∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled)
    (R : Run (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2 T (cel K G p g) φ S) : Lay K G p g S := by
  refine ⟨R.cS, R.top, R.bot, fun j => ?_⟩
  obtain ⟨h1, h2⟩ := H.shf j
  have hT' : ∀ l ∈ {l | dl l (-j) ∈ T}, l.occupied p (sectorWalls p (shift g (j * p.r))) ∧ l.scaled := fun l hl => by
    have h3 := occ_shf H.shape h1 h2 (hT _ hl).1
    have h4 := scaled_dl (j := j).2 (hT _ hl).2
    rw [dl_neg'] at h3 h4
    exact ⟨h3, h4⟩
  refine interp_of (shape_shf H.shape h1 h2) (R.deck h1 h2 fun l hl => cel_shf H.shape (hT l hl).1 j g) (fun l hl => ?_) hT'
  have h5 := cel_shf (K := K) (G := G) H.shape (hT _ hl).1 j g
  rw [dl_neg'] at h5
  rw [h5]
  exact (H.fil _ (hT _ hl).1 (hT _ hl).2).2

/-- **Step `PathStep`.** -/
theorem pathStep' : PathStep := by
  intro K G p H hp
  filter_upwards [fil_ae H hp] with x a1
  obtain ⟨T, hT, hF⟩ := a1.fam H.narrow
  obtain ⟨φ, S, R⟩ := pathStep _ _ _ _ hF
  exact ⟨S, lay_of a1 hT R⟩

end IGBlueprint.Lib.N53_1Fin
