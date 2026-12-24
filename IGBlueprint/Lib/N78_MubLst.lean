import IGBlueprint.Lib.N78_MhdWal
import IGBlueprint.Lib.N78_MpqBef
import IGBlueprint.Lib.N79_1OrdNot

/-!
# Node 78.1, `pair_harmonic`: the moving path in the chamber at the outer edge

`land_strict`: the moving path of an ordered pair lands strictly between the ends of the two walls. `last_in`: after its visit of the entrance of
the chamber at the outer edge it stays in the closure of this chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mub

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mpq IGBlueprint.Lib.N78_Mhd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Piece (sub_down below_of_up below_of_down last_stays between_right)
open IGBlueprint.Piece.N77_4 (Cross extPath extPath_mid extPath_left uc)
open IGBlueprint.Piece.N78_LastChamber (Path Held Bank all_heights half_disk preconnected_model sub_up mem_of_closure)

variable {I : AnnularCut} {A B : Curve} {second : Bool}

theorem off_left {x y : ℝ} {ζ : ℂ} (hζ : 0 < ζ.re) : pt ζ ∉ ((linePiece x y).map (atInfinity fun z => z * Complex.I)).trace := fun h => by
  obtain ⟨t, ht⟩ := (N79_1Rul.line_spec x y).2.2 h
  have h1 := congrArg Complex.re (N79_1RulHld.pt_emb.injective ht)
  simp at h1; linarith

/-- A wall off the left edge lies on a turn of the held line (`N78_Mhd.wall_turn`, also on the outer edge). -/
theorem wall_turn' (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) {ζ : ℂ} (hζ : 0 < ζ.re)
    (h : pt ζ ∈ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) : ∃ j : ℤ, pt (deck j ζ) ∈ A.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hz : ∀ j : ℤ, pole ∉ A.trace → pt ζ ∈ (AnnularCut.liftShift A j).trace → ∃ j : ℤ, pt (deck j ζ) ∈ A.trace := fun j hp h =>
    ⟨-j, by convert shift_back hp h using 2; simp only [deck]; push_cast; ring⟩
  have h0 : pt ζ ∈ A.trace → ∃ j : ℤ, pt (deck j ζ) ∈ A.trace := fun h => ⟨0, by simpa [deck] using h⟩
  cases second
  · have o : I.ordered (B, A) := o
    obtain ⟨-, P⟩ := arms_of hm o
    have hs := separated_of hI o
    have hH : Held I.modulus I.force A := by
      obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
      exact ⟨q1, q2, q3, q4, q5, P.pole⟩
    have n1 := IGBlueprint.Piece.near_right hs hH
    have n2 := IGBlueprint.Piece.near_left hs hH
    have fin : ∀ d : Curve, d.finish ∈ d.trace := fun d => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rcases h with h | h
    · have h : pt ζ ∈ (((linePiece I.driver (I.nearestBase A .right)).map (atInfinity (fun z => z*Complex.I))).join
         ((AnnularCut.liftShift A (-1)).between (pt ((I.nearestBase A .right)*Complex.I)) (AnnularCut.liftShift A (-1)).finish)).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start (d := AnnularCut.liftShift A (-1)) n1).symm)] at h
      exact hz _ P.pole (IGBlueprint.Piece.between_sub n1 (fin _) (h.resolve_left (off_left hζ)))
    · have h : pt ζ ∈ (((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).join
         (A.between (pt ((I.nearestBase A .left)*Complex.I)) A.finish)).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start n2).symm)] at h
      exact h0 (IGBlueprint.Piece.between_sub n2 (fin _) (h.resolve_left (off_left hζ)))
  · have o : I.ordered (A, B) := o
    obtain ⟨P, -⟩ := arms_of hm o
    rcases h with h | h
    · have h : pt ζ ∈ (((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).join A).trace := h
      rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans P.start.symm)] at h
      exact h0 (h.resolve_left (off_left hζ))
    · have h : pt ζ ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).join
         (AnnularCut.liftShift A 1)).trace := h
      have e2 : ((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).finish = (AnnularCut.liftShift A 1).start := by
        rw [(N79_1Rul.line_spec _ _).2.1, (P.shift 1).start]; push_cast; rw [mul_one]
      rw [N7_3Fin.trace_join e2] at h
      exact hz _ P.pole (h.resolve_left (off_left hζ))

/-- The only point of a held path on the outer edge is its end. -/
theorem edge_end {A : Curve} (h : A.firstTime I.oneEdge = 1) {x : Sph} (hx : x ∈ A.trace) (he : x ∈ I.oneEdge) : x = A.finish := by
  obtain ⟨t, ht, rfl⟩ := hx
  have h1 : A.firstTime I.oneEdge ≤ t := csInf_le ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩ (Or.inr ⟨ht, he⟩)
  rw [h] at h1
  rw [le_antisymm ht.2 h1]; rfl

/-- The end of the moving path is on no wall. -/
theorem finish_off (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) :
    B.finish ∉ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace := fun h => by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have key : B.finish ∈ I.oneEdge ∧ A.firstTime I.oneEdge = 1 ∧ ∀ j : ℤ, value A.finish ≠ deck j (value B.finish) := by
    cases second
    · have o : I.ordered (B, A) := o
      obtain ⟨P, Q⟩ := arms_of hm o
      refine ⟨(o.1 false).2.2.1, (o.1 true).2.2.2.2.1, fun j hj => N79_1Ord.ends_of_ordered P Q o (-j) ?_⟩
      rw [hj]; simp only [deck]; push_cast; ring
    · have o : I.ordered (A, B) := o
      obtain ⟨P, Q⟩ := arms_of hm o
      exact ⟨(o.1 true).2.2.1, (o.1 false).2.2.2.2.1, N79_1Ord.ends_of_ordered P Q o⟩
  obtain ⟨⟨ζ, hζ, e⟩, h1, h2⟩ := key
  have hζ : ζ.re = I.modulus := hζ
  rw [← e] at h
  obtain ⟨j, hj⟩ := wall_turn' hI o (by rw [hζ]; exact hm) h
  have h3 := edge_end h1 hj ⟨_, by simp [deck, hζ], rfl⟩
  exact h2 j (by rw [← h3, ← e]; rfl)

variable {X : Curve} {s : Bool} {F h₀ h₁ : ℝ} {b c a₀ a₁ : ℝ → ℂ}

theorem Fr.strict (R : Fr I A X s F h₀ h₁ b c a₀ a₁) (hm : 0 < I.modulus) (h : X.finish ∉ (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) :
    (uc X 1).im ∈ Ioo h₀ h₁ ∧ (uc X 1).re = I.modulus ∧ X.finish = pt (uc X 1) := by
  obtain ⟨σ, hX⟩ := R.held
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e : X.finish = pt (uc X 1) := hX.run one
  have re : (uc X 1).re = I.modulus := (hX.cross hm).one
  rw [e, R.first, R.second] at h
  refine ⟨⟨lt_of_le_of_ne R.heights.1 fun q => h (Or.inl ⟨_, ⟨1, one, rfl⟩, congrArg pt ?_⟩),
    lt_of_le_of_ne R.heights.2 fun q => h (Or.inr ⟨_, ⟨1, one, rfl⟩, congrArg pt ?_⟩)⟩, re, e⟩
  · exact Complex.ext (R.pb.one.trans re.symm) (R.pb.top.trans q)
  · exact Complex.ext (R.pc.one.trans re.symm) (R.pc.top.trans q.symm)

/-- **After the entrance of the chamber at the edge the moving path stays in its closure.** -/
theorem Fr.last_in (R : Fr I A X s F h₀ h₁ b c a₀ a₁) (hm : 0 < I.modulus) (h : X.finish ∉ (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)
    {D : Chamber} (hD : D ∈ I.disks A s) (e : (closure D.U ∩ I.oneEdge).Nonempty) (qX : D.enter ∈ X.trace) (off : D.enter ∉ I.oneEdge) :
    ∀ t ∈ Icc (X.firstTime {D.enter}) 1, X.run t ∈ closure D.U := by
  obtain ⟨P, near⟩ := R.pocket D hD e
  obtain ⟨σ, hX⟩ := R.held
  obtain ⟨hin, hre, hfin⟩ := Fr.strict R hm h
  set m := I.modulus with hmdef
  have Bb := R.pb.bank hm
  have Bc := R.pc.bank hm
  have Cx := hX.cross hm
  have Lx := Cx.properLine hm
  have hb : Below (extPath b) (extPath (uc X)) := below_of_down Bb.line Lx R.low
  have hc : Below (extPath (uc X)) (extPath c) := below_of_up Lx Bc.line R.high
  have ptinj : Function.Injective pt := OnePoint.coe_injective
  have popen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have pcont : Continuous pt := OnePoint.continuous_coe
  have cI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have run : ∀ t ∈ Icc (0 : ℝ) 1, X.run t = pt (uc X t) := fun t ht => hX.run ht
  have cl : ∀ w : ℂ, pt w ∈ closure D.U ↔ w ∈ closure (pt ⁻¹' D.U) := fun w => by
    rw [← popen.preimage_closure_eq_closure_preimage pcont]; rfl
  have finU : pt (uc X 1) ∈ closure D.U := by
    have := all_heights P hm R.lt Bb Bc _ hin
    rwa [show ((m : ℂ) + ((uc X 1).im : ℂ) * Complex.I) = uc X 1 by rw [← hre, Complex.re_add_im]] at this
  have far : ∀ t ∈ Icc (0 : ℝ) 1, t < 1 → (uc X t).re < m := fun t ht h1 =>
    lt_of_le_of_ne (Cx.re t ht).2 fun q => h1.ne ((hX.path hm).far t ht q)
  -- near the end it is in the chamber
  obtain ⟨r, hr, hball⟩ := half_disk P hm Bb Bc hre hin finU
  obtain ⟨δ, hδ, hlate⟩ : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ < t → t < 1 → pt (uc X t) ∈ D.U := by
    have h1 := (Cx.cont 1 cI1).tendsto (ball_mem_nhds (uc X 1) hr)
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨δ, hδ, fun t ht h3 h4 => hball _ (h2 ⟨?_, ht⟩) (far t ht h4)⟩
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨aI, Xa⟩ := N17_2Step.firstTime_spec qX
  set aq := X.firstTime {D.enter} with haq
  have edge1 : pt (uc X 1) ∈ I.oneEdge := ⟨_, hre, rfl⟩
  have aq1 : aq < 1 := lt_of_le_of_ne aI.2 fun q => off (by
    have : X.run aq = D.enter := Xa
    rw [← this, q, run 1 cI1]; exact edge1)
  intro t ht
  rcases ht.2.lt_or_eq with t1 | t1
  swap
  · rw [t1, run 1 cI1]; exact finU
  -- a later time in the chamber
  obtain ⟨a1, h1, h2⟩ := exists_between (max_lt (max_lt t1 aq1) (max_lt zero_lt_one (by linarith : 1 - δ < 1)))
  obtain ⟨h1a, h1b⟩ := max_lt_iff.1 h1
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1a
  obtain ⟨h5, h6⟩ := max_lt_iff.1 h1b
  have a1I : a1 ∈ Icc (0 : ℝ) 1 := ⟨h5.le, h2.le⟩
  have a1U := hlate a1 a1I h6 h2
  have ent : D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace := hD.2.2.2.1
  obtain ⟨sq, sqI, tq, tqI, esq, bq⟩ := R.times ent
  have no1 : ∀ (d : ℝ → ℂ) (h' : ℝ), Path m F h' d → ∀ x ∈ Icc (0 : ℝ) 1, D.enter = pt (d x) → x < 1 := fun d h' Pd x hx q =>
    lt_of_le_of_ne hx.2 fun q1 => off (by rw [q, q1]; exact ⟨_, Pd.one, rfl⟩)
  have sq1 := no1 b _ R.pb sq sqI esq
  have tq1 := no1 c _ R.pc tq tqI (by rw [esq, bq])
  have before : ∀ (d : ℝ → ℂ) (h' : ℝ), Path m F h' d → ∀ t, t < 1 → (extPath d t).re < m := by
    intro d h' Pd t t1
    rcases le_total t 0 with h | h
    · rw [extPath_left d h, Pd.zero]
      simp
      linarith
    · have tI : t ∈ Icc (0 : ℝ) 1 := ⟨h, t1.le⟩
      rw [extPath_mid d tI]
      exact lt_of_le_of_ne (Pd.re t tI).2 fun ez => t1.ne (Pd.far t tI ez)
  have after : ∀ (d : ℝ → ℂ) (h' : ℝ), Path m F h' d → ∀ t, 1 ≤ t → m ≤ (extPath d t).re := by
    intro d h' Pd t t1
    have e : extPath d t = d 1 + ((t - 1 : ℝ) : ℂ) := by
      rw [extPath, min_eq_left t1, max_eq_right zero_le_one, min_eq_right (zero_le_one.trans t1), max_eq_left (sub_nonneg.2 t1), zero_add]
    rw [e, Complex.add_re, Complex.ofReal_re, Pd.one]
    linarith
  have top : ∀ (d : ℝ → ℂ) (h' : ℝ), Path m F h' d → extPath d 1 = (m : ℂ) + (h' : ℂ) * Complex.I := by
    intro d h' Pd
    rw [extPath_mid d cI1]
    apply Complex.ext
    · simp [Pd.one]
    · simp [Pd.top]
  have meet : extPath b sq = extPath c tq := by rw [extPath_mid b sqI, extPath_mid c tqI, bq]
  have qcl : pt (extPath b sq) ∈ closure D.U := by rw [extPath_mid b sqI, ← esq]; exact near
  have cq : extPath b sq = extPath (uc X) aq := by
    rw [extPath_mid b sqI, extPath_mid (uc X) aI]
    refine ptinj ?_
    rw [← esq, ← run aq aI]; exact Xa.symm
  have Vpre : IsPreconnected (pt ⁻¹' D.U) := (preconnected_model P).preimage_of_isOpenMap ptinj popen fun z hz => by
    obtain ⟨w, -, ez⟩ := P.strip hz; exact ⟨w, ez⟩
  have Vs : pt ⁻¹' D.U ⊆ {w : ℂ | w.re ∈ Ioo 0 m} := fun w hw => by
    obtain ⟨v, hv, ez⟩ := P.strip hw; exact ptinj ez ▸ hv
  have key : extPath (uc X) '' Icc aq a1 ⊆ closure (pt ⁻¹' D.U) := by
    refine last_stays (β := extPath b) (γ := extPath c) (χ := extPath (uc X)) Bb.line Bc.line Lx hb hc (m := m) (h0 := h₀) (h1 := h₁)
      hm R.lt (IsOpen.preimage pcont (N79_1Rul.chart_strip hD.2.1).1.1.1.2.1.1) Vpre (fun w hw => ⟨sub_up P hm R.lt Bb Bc hw, sub_down P hm R.lt Bb Bc hw⟩)
      (fun w hw => P.free w hw) Vs (fun w hw hs nb ng => mem_of_closure P Bb.line Bc.line ((cl w).2 hw) hs nb ng) (between_right hm R.pb R.pc)
      Bb.far Bc.far Bb.bdd Bc.bdd (S := 1) (T := 1) (sq := sq) (tq := tq) (aq := aq) (a1 := a1)
      (top b _ R.pb) (top c _ R.pc) (before b _ R.pb) (after b _ R.pb) (before c _ R.pc) (after c _ R.pc) ?_ ?_ meet cq sq1 tq1
      (fun u v lt ez => P.no_later hm R.lt Bb Bc (hb.trans hc) meet ez lt qcl) ⟨uc X 1, (cl _).1 finU, hre, hin⟩ h4 ?_ ?_
    · intro x hx
      have xI : x ∈ Icc (0 : ℝ) 1 := ⟨sqI.1.trans hx.1, hx.2⟩
      rw [extPath_mid b xI]; exact (R.pb.re x xI).1
    · intro x hx
      have xI : x ∈ Icc (0 : ℝ) 1 := ⟨tqI.1.trans hx.1, hx.2⟩
      rw [extPath_mid c xI]; exact (R.pc.re x xI).1
    · rw [extPath_mid (uc X) a1I]; exact a1U
    · intro x hx
      have xI : x ∈ Icc (0 : ℝ) 1 := ⟨aI.1.trans hx.1.le, hx.2.le.trans a1I.2⟩
      rw [extPath_mid (uc X) xI]; exact far x xI (hx.2.trans h2)
  have tI : t ∈ Icc (0 : ℝ) 1 := ⟨aI.1.trans ht.1, ht.2⟩
  have h7 := key ⟨t, ⟨ht.1, h3.le⟩, rfl⟩
  rw [extPath_mid (uc X) tI] at h7
  rw [run t tI]; exact (cl _).2 h7

end IGBlueprint.Lib.N78_Mub
