import IGBlueprint.Lib.N79_1DlvTal
import IGBlueprint.Lib.N79_1DmeLoc

/-!
# Node 79.1, line 2 of a grown cut: `Φ` keeps the two sides of line 1

`sideStep : N79_1Dlv.SideStep`. `on_iff`: a point of the open strip of `J` is on line 1 of `J` exactly when it is read on line 1 of `I`; the part of line 1 of `I`
before the tip is the grown piece, whose points are on the stub of `J`. Then `sides_carried` (N79_1DmeLoc), with a very high point of the strip.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dme

open IGBlueprint AnnularCut N79_1Dlv Set Filter Topology Complex
open IGBlueprint.Root79Tail (Grown Closes closedStrip)
open IGBlueprint.QGrow IGBlueprint.Root79Transport
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RingEdge (Read)
open scoped Real Classical

variable {I J : AnnularCut} {A B C : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

theorem endsI (R : Rest I J A B C T Φ Φc) : (value B.start).re = 0 ∧ (value B.finish).re = I.modulus := by
  obtain ⟨G, hG⟩ := R.ordI
  obtain ⟨-, h2, ⟨z, hz, h3⟩, -⟩ := hG.1 false
  have h2' : B.start = I.start false := h2
  have h3' : pt z = B.finish := h3
  refine ⟨?_, ?_⟩
  · rw [h2']; show (((if false then I.force else I.driver : ℝ) : ℂ) * Complex.I).re = 0; simp
  · rw [← h3']; exact hz

theorem line_at (K : AnnularCut) (D : Curve) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : (K.extendedLine D).pos u = value (D.run u) := by
  show (if u < 0 then value D.start + u else if u ≤ 1 then value (D.run u) else value D.finish + ((u - 1 : ℝ) : ℂ)) = _
  rw [ite_eq_right (not_lt.2 hu.1), ite_eq_left hu.2]

theorem readOf (g : Grown I J A T Φ) :
    Read I.modulus J.modulus (fun w => value (I.logPoint w)) (fun w => value (J.logPoint w)) Φ :=
  read_facts I J Φ g.markI g.markJ g.outer g.reads.1 g.reads.2.1

/-- The grown piece is not read from the strip of `J`. -/
theorem off_piece (g : Grown I J A T Φ) {w : ℂ} (hw : w ∈ J.openStrip) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    Φ w ≠ value ((A.part 0 T).run v) := by
  intro e
  obtain ⟨-, -, -, -, -, -, -, hstub, -, -⟩ := line_facts I J A T g.markI g.line g.time g.stub
  have mem : J.logPoint w ∈ J.stub.trace := by
    rw [← (g.reads.2.1 w hw).2, e, hstub]
    exact Or.inr ⟨v, hv, rfl⟩
  have reg : J.logPoint w ∈ J.region := (strip_facts J g.markJ).mem w hw
  exact reg.2 fun h => connectedComponentIn_subset _ _ h mem

/-- Line 1 of `I` before the tip is the grown piece. -/
theorem piece (R : Rest I J A B C T Φ Φc) {T₀ : ℝ} (hT : T₀ ∈ Ico (0 : ℝ) 1) (e : B.part T₀ 1 = C.map (read Φc)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) T₀) : ∃ v ∈ Icc (0 : ℝ) 1, B.run u = (A.part 0 T).run v := by
  have g := R.grown
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨t, ht, htA⟩ := R.pre
  have Tmem : T ∈ Icc (0 : ℝ) 1 := ⟨g.time.1.le, g.time.2.le⟩
  set σ : ℝ := t * T with hσ
  have prun : ∀ v ∈ Icc (0 : ℝ) 1, (A.part 0 T).run v = B.run (σ * v) := by
    intro v hv
    have Tv : T * v ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg Tmem.1 hv.1, (mul_le_of_le_one_right Tmem.1 hv.2).trans Tmem.2⟩
    rw [N48_3Fin.part_run A Tmem hv, ← htA, N48_3Fin.part_run B ht Tv, hσ, mul_assoc]
  have σI : σ ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 Tmem.1, (mul_le_of_le_one_right ht.1 Tmem.2).trans ht.2⟩
  obtain ⟨-, -, αpt, -, -, α1, -, -, -, -⟩ := line_facts I J A T g.markI g.line g.time g.stub
  obtain ⟨G, hG⟩ := R.ordJ
  have C0 : C.start = pt ((J.driver : ℂ) * Complex.I) := (hG.1 false).2.1
  obtain ⟨G', hG'⟩ := R.ordI
  have Bs : B.Simple := (hG'.1 false).1
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have base : (J.driver : ℂ) * Complex.I ∈ closedStrip J.modulus := by
    show ((J.driver : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
    simp [mJ.le]
  have tip : Φc (J.driver * Complex.I) = value (A.part 0 T).finish := by
    have : (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)).NeBot := IGBlueprint.Lib.N79_2.neBot_left mJ J.driver
    exact tendsto_nhds_unique (Root79Tail.closes_lim R.closes base) g.reads.2.2.2.1
  have e1 : B.run T₀ = B.run σ := by
    rw [← N31_6.start_part B T₀ 1, e, N62_6Fin.start_map' ((cont_lid R.closes mJ).mono R.traceJ), C0]
    show pt (Φc (J.driver * Complex.I)) = _
    rw [tip, ← α1, ← αpt 1 one, prun 1 one, mul_one]
  have e2 : T₀ = σ := Bs ⟨hT.1, hT.2.le⟩ σI e1
  rcases σI.1.eq_or_lt with h | h
  · have u0 : u = 0 := le_antisymm (by linarith [hu.2]) hu.1
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [prun 0 ⟨le_rfl, zero_le_one⟩, u0, mul_zero]
  · have hv : u / σ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1 h.le, (div_le_one h).2 (by linarith [hu.2])⟩
    exact ⟨_, hv, by rw [prun _ hv, mul_div_cancel₀ _ h.ne']⟩

/-- **On line 1 in `J`, on line 1 in `I`.** -/
theorem on_iff (R : Rest I J A B C T Φ Φc) {w : ℂ} (hw : w ∈ J.openStrip) :
    w ∈ range (J.extendedLine C).pos ↔ Φ w ∈ range (I.extendedLine B).pos := by
  have g := R.grown
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu, h2⟩ := ext_strip R.endsJ.1 R.endsJ.2 hw
    rw [← R.closes.eq hw, h2]
    exact R.on hu
  · rintro ⟨t, h⟩
    have hI := (g.reads.2.1 w hw).1
    obtain ⟨u, hu, h2⟩ := ext_strip (endsI R).1 (endsI R).2 (t := t) (by rw [h]; exact hI)
    rw [h] at h2
    obtain ⟨T₀, hT, e⟩ := R.rest
    rcases le_total u T₀ with a | a
    · obtain ⟨v, hv, h3⟩ := piece R hT e ⟨hu.1, a⟩
      exact (off_piece g hw hv (by rw [h2, h3])).elim
    · have h1 : B.run u ∈ (C.map (read Φc)).trace := by
        rw [← e, N60_4Fin.part_tr B hT.1 hT.2.le le_rfl]; exact ⟨u, ⟨a, hu.2⟩, rfl⟩
      rw [N61_3Fin.map_trace ((cont_lid R.closes mJ).mono R.traceJ)] at h1
      obtain ⟨_, ⟨v, hv, rfl⟩, h3⟩ := h1
      have h4 : Φ w = Φc (value (C.run v)) := by rw [h2, ← h3]; rfl
      have key : value (C.run v) ∈ J.openStrip := by
        rcases R.traceJ ⟨v, hv, rfl⟩ with (⟨z, hz, ez⟩ | ⟨z, hz, ez⟩) | ⟨z, hz, ez⟩
        · rw [← ez]; exact hz
        · refine (Root79Tail.base_notimg g R.closes z.im ⟨w, hw, ?_⟩).elim
          have hz' : z.re = 0 := hz
          have : (z.im : ℂ) * Complex.I = z := by apply Complex.ext <;> simp [hz']
          rw [this, h4, ← ez]; rfl
        · have hz' : z.re = J.modulus := hz
          have hm : z ∈ closedStrip J.modulus := by
            show z.re ∈ Icc 0 J.modulus
            rw [hz']; exact ⟨mJ.le, le_rfl⟩
          have h5 := (R.closes.edge z hm).1 hz'
          have h6 : Φ w = Φc z := by rw [h4, ← ez]; rfl
          have h7 : (Φ w).re < I.modulus := hI.2
          rw [h6, h5] at h7
          exact (lt_irrefl _ h7).elim
      have h5 : w = value (C.run v) := (readOf g).injOn hw key (by rw [h4, R.closes.eq key])
      exact ⟨v, by rw [line_at J C hv, h5]⟩

/-- `Φ` is open. -/
theorem open_map (g : Grown I J A T Φ) : ∀ U ⊆ J.openStrip, IsOpen U → IsOpen (Φ '' U) := by
  intro U hU Uo
  exact Root79Line2.reads_image_open ⟨1, 0, 0⟩ g.markI g.markJ g.reads Uo hU

/-- **`Φ` keeps the two sides of line 1.** -/
theorem sideStep : SideStep := by
  intro I J A B C T Φ Φc R
  have g := R.grown
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨H, hH⟩ := high R.properJ J.modulus
  obtain ⟨H', hH'⟩ := high R.properI I.modulus
  obtain ⟨M, hM⟩ := R.closes.near
  have So : IsOpen J.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  refine sides_carried R.properJ R.properI So (IGBlueprint.Lib.N79_2.convex_strip J.modulus).isPreconnected g.reads.1 (open_map g)
    (fun w hw => on_iff R hw) ?_
  set y : ℝ := max H (H' + M) with hy
  set w : ℂ := ⟨J.modulus / 2, y⟩ with hw
  have wS : w ∈ J.openStrip := ⟨half_pos mJ, half_lt_self mJ⟩
  have wc : w ∈ closedStrip J.modulus := ⟨wS.1.le, wS.2.le⟩
  have hI := (g.reads.2.1 w wS).1
  refine ⟨w, wS, hH w wc (le_max_left _ _), hH' _ ⟨hI.1.le, hI.2.le⟩ ?_⟩
  have h1 := (abs_le.1 (hM w wc)).1
  rw [R.closes.eq wS] at h1
  have h2 : H' + M ≤ w.im := le_max_right _ _
  linarith

end IGBlueprint.Lib.N79_1Dme
