import IGBlueprint.Lib.N69_2FinStp
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N64_6FinPts
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N62_7FinGeo

/-!
# Node 69.2: the assembly

`n69_2_steps`: the statement of 69.2 from the steps `StemStep`, `UnfoldStep`, `SheetStep`, `ChordStep`, `ResumeStep`, `PieceStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib

/-! ### Laps and translations -/

theorem lap_zero : lapAt 0 = pole := N64_6Fin.lapAt_zero
theorem lapOf_lap (t : ℝ) : lapOf (lapAt t) = t := N64_6Fin.lapOf_lapAt t

theorem shift_lap (m : ℤ) (t : ℝ) : coverShift m (lapAt t) = lapAt (t + m) := by
  show exchange (translate _ (exchange (exchange (realPt (fullTurn*t))))) = exchange (realPt (fullTurn*(t+m)))
  rw [N3_2.exchange_exchange]
  congr 1
  show pt (((fullTurn*t : ℝ) : ℂ) + (fullTurn : ℂ)*(m : ℂ)) = pt _
  congr 1; push_cast; ring

theorem shift_nil (x : Sph) : coverShift 0 x = x := by
  have h := N59_2Fin.coverShift_neg 0 x
  rw [N59_2Fin.coverShift_add] at h
  simpa using h

theorem lap_pole {t : ℝ} (h : lapAt t = pole) : t = 0 := by
  have h1 := congrArg lapOf h
  rwa [lapOf_lap, ← lap_zero, lapOf_lap] at h1

/-! ### The values of the charts at the two ends -/

variable {a : Arrival} {i : ℕ} {Ψ : SphereMap}

theorem tm_zero {e : ℝ} (he : e ≠ 0) : targetMap e (pt 0) = pt 0 := by
  show (if (0 : ℂ) = -(e : ℂ) then pole else pt (e*0/(e+0))) = pt 0
  rw [ite_eq_right (by rw [eq_comm, neg_eq_zero]; exact_mod_cast he)]; simp

theorem tr_real (p x : ℝ) : translate (p : ℂ) (realPt x) = realPt (x+p) := by
  show pt ((x : ℂ) + p) = pt ((x + p : ℝ) : ℂ); push_cast; rfl

theorem Rm_zero (h : i ≠ a.index.natAbs → gapV a i ≠ 0) : Rm a i (pt 0) = realPt (srcV a i) := by
  have h0 : translate (srcV a i : ℂ) (pt 0) = realPt (srcV a i) := by
    have := tr_real (srcV a i) 0; rwa [zero_add] at this
  unfold Rm
  split_ifs with hi
  · exact h0
  · show translate _ (targetMap _ (pt 0)) = _
    rw [tm_zero (h hi)]; exact h0

theorem Rm_pole (hi : i ≠ a.index.natAbs) : Rm a i pole = realPt (clsV a) := by
  unfold Rm
  rw [ite_eq_right hi]
  show translate _ (realPt (gapV a i)) = _
  rw [tr_real]; unfold gapV; congr 1; ring

theorem Rm_last : Rm a a.index.natAbs pole = pole := by unfold Rm; rw [ite_eq_left rfl]; rfl

theorem cht_pole (h : i ≠ a.index.natAbs → gapV a i ≠ 0) :
    chtV a i Ψ pole = coverShift (shfV a i) (Ψ (realPt (srcV a i))) := by
  show coverShift _ (Ψ (Rm a i (exchange pole))) = _
  rw [show exchange pole = pt 0 from N17_2Ends.exchange_pole, Rm_zero h]

theorem cht_zero (hi : i ≠ a.index.natAbs) : chtV a i Ψ (pt 0) = coverShift (shfV a i) (Ψ (realPt (clsV a))) := by
  show coverShift _ (Ψ (Rm a i (exchange (pt 0)))) = _
  rw [show exchange (pt 0) = pole from N17_2Ends.exchange_pt_zero, Rm_pole hi]

theorem cht_last : chtV a a.index.natAbs Ψ (pt 0) = coverShift (shfV a a.index.natAbs) (Ψ pole) := by
  show coverShift _ (Ψ (Rm a _ (exchange (pt 0)))) = _
  rw [show exchange (pt 0) = pole from N17_2Ends.exchange_pt_zero, Rm_last]

theorem gap_ne (hm : a.seam ∈ Ioo (a.port .left) (a.port .right)) : gapV a i ≠ 0 := by
  have h := hm.1.trans hm.2
  unfold gapV clsV srcV
  split_ifs <;> first | exact sub_ne_zero.2 hm.1.ne | exact sub_ne_zero.2 hm.2.ne' | exact sub_ne_zero.2 h.ne | exact sub_ne_zero.2 h.ne'

/-! ### The boundary of the first region -/

theorem front_img {u : ℂ} {S : Curve} {l : ℝ} (hU : Unfold u a S l Ψ) : frontier (Ψ '' half) = Ψ '' frontier half := by
  have hc : IsCompact (closure half) := isClosed_closure.isCompact
  have ho : IsOpen (Ψ '' half) := hU.chart.1.2.1.1
  have h1 : closure (Ψ '' half) = Ψ '' closure half :=
    (closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn hU.chart.2).isClosed).antisymm hU.chart.2.image_closure
  rw [ho.frontier_eq, h1, N17_2Far.isOpen_half.frontier_eq, hU.inj.image_sdiff_subset subset_closure]

theorem front_split {p q r : ℝ} (h : p ∈ Ioo q r) :
    frontier half = realPt '' uIcc p r ∪ realPt '' uIcc p q ∪ insert pole (realPt '' (Icc q r)ᶜ) := by
  ext x
  constructor
  · intro hx
    rcases N17_2Far.frontier_half_cases hx with rfl | ⟨t, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · by_cases ht : t ∈ Icc q r
      · rcases le_total t p with h1 | h1
        · exact Or.inl (Or.inr ⟨t, by rw [uIcc_of_ge h.1.le]; exact ⟨ht.1, h1⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨t, by rw [uIcc_of_le h.2.le]; exact ⟨h1, ht.2⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, ht, rfl⟩)
  · rintro ((⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | (rfl | ⟨t, -, rfl⟩))
    · exact N47_2Fin.realPt_front _
    · exact N47_2Fin.realPt_front _
    · exact N17_2Far.pole_mem_frontier
    · exact N47_2Fin.realPt_front _

theorem line_cl (p q : ℝ) : (linePiece p q).trace ⊆ closure half := by
  rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨t, -, rfl⟩; exact frontier_subset_closure (N47_2Fin.realPt_front _)

theorem line_img {u : ℂ} {S : Curve} {l : ℝ} (hU : Unfold u a S l Ψ) (p q : ℝ) :
    ((linePiece p q).map Ψ).trace = Ψ '' (realPt '' uIcc p q) := by
  rw [N67_1Fin.trace_map' (hU.chart.2.mono (line_cl p q)), N62_7Fin.Slit.line_trace]

theorem ends_cl (l : ℝ) : lapAt '' Icc l (l+1) = lapAt '' Ioo l (l+1) ∪ {lapAt l, lapAt (l+1)} := by
  rw [← Ioo_union_both (by linarith : l ≤ l+1), image_union, image_pair]

theorem front_all {u : ℂ} {S : Curve} {l : ℝ} (hU : Unfold u a S l Ψ) (hm : a.seam ∈ Ioo (a.port .left) (a.port .right)) :
    frontier (Ψ '' half) = ((linePiece a.seam (a.port .right)).map Ψ).trace ∪ ((linePiece a.seam (a.port .left)).map Ψ).trace ∪
      lapAt '' Icc l (l+1) := by
  rw [front_img hU, front_split hm, image_union, image_union, hU.free, line_img hU, line_img hU, ends_cl]
  have h1 : lapAt l ∈ Ψ '' (realPt '' uIcc a.seam (a.port .right)) := ⟨_, ⟨_, right_mem_uIcc, rfl⟩, hU.east⟩
  have h2 : lapAt (l+1) ∈ Ψ '' (realPt '' uIcc a.seam (a.port .left)) := ⟨_, ⟨_, right_mem_uIcc, rfl⟩, hU.west⟩
  ext x
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro (h | h | rfl | rfl)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)

theorem down_cont {G H' : SphereMap} {A : Set Sph} (hA : IsCompact A) (h : ContinuousOn Ψ A) (h' : ContinuousOn H' A)
    (he : EqOn (G ∘ Ψ) H' A) : ContinuousOn G (Ψ '' A) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨v, hv, hv'⟩ := continuousOn_iff_isClosed.1 h' t ht
  refine ⟨Ψ '' (v ∩ A), ((hA.inter_left hv).image_of_continuousOn (h.mono inter_subset_right)).isClosed, ?_⟩
  rw [← hv']
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    exact ⟨⟨y, ⟨by show H' y ∈ t; rw [← he hy]; exact hx, hy⟩, rfl⟩, y, hy, rfl⟩
  · rintro ⟨⟨y, ⟨hy, hyA⟩, rfl⟩, h2⟩
    exact ⟨by show G (Ψ y) ∈ t; have : G (Ψ y) = H' y := he hyA; rw [this]; exact hy, h2⟩

/-! ### The journey -/

theorem jny_ok {K : ℝ} {w : Word} {u : ℂ} {g : HField} {l : ℝ} {α : ℕ → ℂ → ℝ}
    (hS : StemGood u (low K w u g) (stm K w u g) l) (hU : Unfold u (low K w u g) (stm K w u g) l Ψ)
    (hC : ∀ i ≤ (low K w u g).index.natAbs, SheetGood K u g (low K w u g) (lapV (low K w u g) l i) (cpy K (low K w u g) l Ψ (α i) i) ∧
      (cpy K (low K w u g) l Ψ (α i) i).field K u g = fldV (low K w u g) i)
    (hE : ∀ i ≤ (low K w u g).index.natAbs, (chdV (low K w u g) i K).start = pt 0 ∧ (chdV (low K w u g) i K).finish = pole ∧
      (chdV (low K w u g) i K).trace ⊆ closure half)
    (hR : Goes u (low K w u g) (stm K w u g) (geometricBanks K w u g .right))
    (hP : ∀ i ≤ (low K w u g).index.natAbs, let F := chtV (low K w u g) i Ψ
      (fullLift K w u g).precedes (F (pt 0)) (F pole) ∧
        (chdV (low K w u g) i K).map F = (fullLift K w u g).between (F (pt 0)) (F pole)) :
    (jny K (low K w u g) (stm K w u g) l Ψ α).ofAccess K w u g := by
  set a := low K w u g with ha
  set S := stm K w u g with hSd
  set J := jny K a S l Ψ α with hJ
  have hm : a.seam ∈ Ioo (a.port .left) (a.port .right) := hS.slit.mid
  have hg : ∀ i, gapV a i ≠ 0 := fun i => gap_ne hm
  have hbase : J.base = l := by show l - a.index + 1 + a.index - 1 = l; ring
  have hor : ∀ i : ℕ, J.base + J.orient.sign*i = lapV a l i := fun i => by
    rw [hbase]
    show l + (if a.index < 0 then Side.right else .left).sign * i = l + ((if a.index < 0 then (i : ℤ) else -(i : ℤ) : ℤ) : ℝ)
    split_ifs <;> simp [Side.sign]
  have h0 : shfV a 0 = 0 := by unfold shfV; simp
  have hy : (J.copies ⟨0,Nat.zero_lt_succ _⟩).source = Ψ (realPt a.seam) := by
    show chtV a 0 Ψ pole = _
    rw [cht_pole fun _ => hg 0, h0, shift_nil]; unfold srcV; rw [ite_eq_left rfl]
  have he : (J.copies ⟨0,Nat.zero_lt_succ _⟩).east = lapAt l := by show lapAt (l + shfV a 0) = _; rw [h0]; simp
  have hw : (J.copies ⟨0,Nat.zero_lt_succ _⟩).west = lapAt (l+1) := by show lapAt (l + shfV a 0 + 1) = _; rw [h0]; simp
  have hreg : (J.copies ⟨0,Nat.zero_lt_succ _⟩).region = Ψ '' half := by
    show coverShift (shfV a 0) '' _ = _
    rw [h0, show coverShift 0 = id from funext shift_nil, image_id]
  have hcl : ∀ p q : ℝ, ((linePiece p q).map Ψ).map (coverOut u) = (linePiece p q).map a.stem.hydroChart := fun p q => by
    have h1 : ContinuousOn Ψ (linePiece p q).trace := hU.chart.2.mono (line_cl p q)
    have h2 : ContinuousOn (coverOut u) (Ψ '' (linePiece p q).trace) :=
      down_cont (N4_1.isCompact_trace _) h1 (hS.slit.contF.mono (line_cl p q)) fun x hx => hU.cover (line_cl p q hx)
    exact (N67_1Fin.map_map' h1 h2).trans (N67_1Fin.map_congr' (h2.comp h1 (mapsTo_image _ _)) fun x hx => hU.cover (line_cl p q hx))
  have hT : (S.map (coverShift 1)).finish = lapAt (l+1) := by
    rw [(N59_2Fin.map_facts' (N4_1.isCompact_trace S) subset_rfl (N59_2Fin.continuous_coverShift 1).continuousOn).2.1, hS.finish, shift_lap]; push_cast; rfl
  have hx : S.finish = lapAt l := hS.finish
  refine ⟨hS.lap, rfl, rfl, fun h => ?_, hS.jump.1, hS.image, ?_, ?_, hR, fun i => ?_, fun i j hij => ?_⟩
  · have h1 := lap_pole (hx ▸ h : lapAt l = pole)
    have h2 := hS.lap
    rw [h1] at h2
    have h3 : (0 : ℝ) < ((-a.index+1 : ℤ) : ℝ) := by push_cast; linarith [h2.1]
    have h4 : ((-a.index+1 : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h2.2]
    have h3' : 0 < -a.index+1 := by exact_mod_cast h3
    have h4' : -a.index+1 < 1 := by exact_mod_cast h4
    omega
  · show lapOf S.finish = _
    rw [hx, lapOf_lap, hbase]
  · refine ⟨hS.simple, hS.start, he.trans hx.symm, hw.trans hT.symm, hS.seam, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hy]; exact hU.common
    · rw [hy]; exact hU.last
    · rw [hy]; exact hU.cover (frontier_subset_closure (N47_2Fin.realPt_front _))
    · rw [hy, he]
      show (S.between _ _).map _ = _
      rw [← hU.right]; exact hcl _ _
    · rw [hy, hw]
      show ((S.map (coverShift 1)).between _ _).map _ = _
      rw [← hU.left]; exact hcl _ _
    · rw [hreg, hy, he, hw, hbase, front_all hU hm, hU.right, hU.left]; rfl
  · obtain ⟨n, hn⟩ := i
    have hn' : n ≤ a.index.natAbs := Nat.lt_succ_iff.1 hn
    obtain ⟨hC1, hC2⟩ := hC n hn'
    have hch : (J.copies ⟨n,hn⟩).chord K u g = (chdV a n K).map (chtV a n Ψ) := by
      show (jointGraph ((K,wrdV a n K),(cpy K a l Ψ (α n) n).field K u g)).map _ = _
      rw [hC2]; rfl
    show SlitCopy.marked (cpy K a l Ψ (α n) n) K u g (J.base + J.orient.sign*(n : ℝ)) ∧ _
    rw [hor n]
    refine ⟨⟨hC1.strip, hC1.sub, hC1.inj, hC1.arg, hC1.laps, hC1.legal, ?_⟩, hC1.cal, ?_, rfl, rfl, (hP n hn').1, hch.trans (hP n hn').2, ?_, ?_⟩
    · rw [show (cpy K a l Ψ (α n) n).chord K u g = (chdV a n K).map (chtV a n Ψ) from hch]
      have hF : ContinuousOn (chtV a n Ψ) (chdV a n K).trace := hC1.strip.1.1.2.mono (hE n hn').2.2
      obtain ⟨e1, e2, e3⟩ := N59_2Fin.map_facts' (N4_1.isCompact_trace _) subset_rfl hF
      refine ⟨e1.trans (congrArg _ (hE n hn').1), e2.trans (congrArg _ (hE n hn').2.1), ?_⟩
      rw [e3]
      have hs : chtV a n Ψ '' half = (cpy K a l Ψ (α n) n).region := hC1.strip.1.1.1.2.2.1.image_eq
      rw [← hs]
      exact (image_mono (hE n hn').2.2).trans hC1.strip.1.1.2.image_closure
    · rw [hreg]; rfl
    · intro h
      show chtV a n Ψ (pt 0) = pole
      have h' : n = a.index.natAbs := h
      rw [h', cht_last, hU.pole, shift_lap]
      have : (a.index : ℝ) + (shfV a a.index.natAbs : ℤ) = 0 := by
        unfold shfV
        split_ifs with h1
        · rw [Int.ofNat_natAbs_of_nonpos h1.le]; push_cast; ring
        · rw [Int.natAbs_of_nonneg (not_lt.1 h1)]; push_cast; ring
      rw [this, lap_zero]
    · intro h
      have h' : n ≠ a.index.natAbs := ne_of_lt h
      show chtV a n Ψ (pt 0) = (if a.index < 0 then Side.right else .left).select (lapAt (lapV a l n)) (lapAt (lapV a l n + 1))
      rw [cht_zero h']
      unfold clsV lapV
      split_ifs with h1
      · rw [hU.west, shift_lap]; show _ = lapAt _; congr 1; ring
      · rw [hU.east, shift_lap]; rfl
  · obtain ⟨n, hn⟩ := i
    obtain ⟨m, hm'⟩ := j
    obtain rfl : n + 1 = m := hij
    have h' : n ≠ a.index.natAbs := fun h => by
      have h2 : n + 1 < a.index.natAbs + 1 := hm'
      omega
    have h1 : (J.copies ⟨n+1,hm'⟩).source = J.orient.select (lapAt (lapV a l (n+1) + 1)) (lapAt (lapV a l (n+1))) := by
      show chtV a (n+1) Ψ pole = (if a.index < 0 then Side.right else .left).select _ _
      rw [cht_pole fun _ => hg _]
      unfold srcV lapV
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      split_ifs with h1
      · rw [hU.east, shift_lap]; rfl
      · rw [hU.west, shift_lap]; show _ = lapAt _; congr 1; ring
    refine ⟨h1, ?_⟩
    rw [h1]
    show chtV a n Ψ (pt 0) = (if a.index < 0 then Side.right else .left).select _ _
    rw [cht_zero h']
    unfold clsV lapV shfV
    split_ifs with h2
    · rw [hU.west, shift_lap]; show _ = lapAt _; congr 1; push_cast; ring
    · rw [hU.east, shift_lap]; show _ = lapAt _; congr 1; push_cast; ring

/-- **69.2 from its steps.** -/
theorem n69_2_steps (h1 : StemStep) (h2 : UnfoldStep) (h3 : SheetStep) (h4 : ChordStep) (h5 : ResumeStep) (h6 : PieceStep) : Statement := by
  intro K w u hK hw hu
  filter_upwards [h1 K w u hK hw hu, h4 K w u hK hw hu, h5 K w u hK hw hu, h6 K w u hK hw hu] with g g1 g4 g5 g6 hl
  obtain ⟨l, hS⟩ := g1 hl
  obtain ⟨Ψ, hU⟩ := h2 u _ _ l hu hS
  have h := h3 K w u g _ l Ψ hK hw hu hS hU
  choose! α hα using h
  exact ⟨_, jny_ok hS hU hα (g4 _ l hS) (g5 hl) (g6 hl l Ψ hS hU)⟩

end IGBlueprint.Lib.N69_2Fin
