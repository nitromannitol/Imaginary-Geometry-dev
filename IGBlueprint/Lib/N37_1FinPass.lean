import IGBlueprint.Lib.N37_1FinCell
import IGBlueprint.Lib.N37_1FinLine
import IGBlueprint.Lib.N32_3FinSiA

/-!
# Node 37.1, step `PassStep`: a passage of positive diameter crosses one of finitely many walls

If the passage crosses no wall of the marks in `Z`, its logarithm about each mark stays on one side of each lift of each wall, and
at most times it is off all walls. So two such times near its ends are in the same region of every mark, which is not possible for
two points which are not close (`CellStep`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N37_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (upSet downSet ProperLine)
open IGBlueprint.Lib.N31_6Fin (turn exists_turn shift_sides)
open IGBlueprint.Lib.N32_1Fin (World pth Lf Rt open_lf open_rt)
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (disj_sides cover_sides)
open IGBlueprint.Lib.N31_7Fin (tr)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {v : ℂ} {d : ℤ}

/-- A point off the lines whose lift is on one side stays on this side. -/
theorem same_side {f : ℝ → ℂ} (hf : ProperLine f) {b : ℝ → ℂ} {I : Set ℝ}
    (h : (∀ t ∈ I, b t ∉ upSet f) ∨ ∀ t ∈ I, b t ∉ downSet f) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hbt : b t ∉ range f) :
    (b s ∈ upSet f → b t ∈ upSet f) ∧ (b s ∈ downSet f → b t ∈ downSet f) := by
  have h1 : b t ∈ upSet f ∪ downSet f := by rw [hf.sides.2.2.2.1]; exact hbt
  exact ⟨fun h2 => h1.resolve_right ((h.resolve_left fun h3 => h3 s hs h2) t ht),
    fun h2 => h1.resolve_left ((h.resolve_right fun h3 => h3 s hs h2) t ht)⟩

theorem isClosed_line {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (range f) := by
  have h := hf.sides
  rw [← isOpen_compl_iff, ← h.2.2.2.1]
  exact h.1.union h.2.1

/-- The two ends of a path which stays on one side of all lifts are not in different regions. -/
theorem not_across (W : World k e e' S) (hv : v ∈ S) {b : ℝ → ℂ} {I : Set ℝ}
    (h1 : ∀ i, (∀ t ∈ I, b t ∉ upSet (line (e v) i)) ∨ ∀ t ∈ I, b t ∉ downSet (line (e v) i))
    (h2 : ∀ i, (∀ t ∈ I, b t ∉ upSet (line (e' v) i)) ∨ ∀ t ∈ I, b t ∉ downSet (line (e' v) i))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (ho : ∀ i, b t ∉ range (line (e v) i)) (ho' : ∀ i, b t ∉ range (line (e' v) i))
    (hL : prj v b s ∈ Lf e e' d v) : prj v b t ∈ Lf e e' d v := by
  obtain ⟨a, ha, h⟩ := hL
  obtain ⟨n, hn⟩ := exists_turn (add_right_cancel h).symm
  have hnL := W.nL v hv
  have hnR := W.nR v hv
  have g1 : b s ∈ upSet (line (e v) (0 + n)) := by rw [hn]; exact (shift_sides hnL 0 n a).1.2 ha.1
  have g2 : b s ∈ downSet (line (e' v) (0 + 1 - d + n)) := by rw [hn]; exact (shift_sides hnR _ n a).2.2 ha.2
  have g3 := (same_side (properLine hnL _) (h1 _) hs ht (ho _)).1 g1
  have g4 := (same_side (properLine hnR _) (h2 _) hs ht (ho' _)).2 g2
  have g5 : b t = (b t - turn n) + turn n := by ring
  rw [g5] at g3 g4
  refine ⟨b t - turn n, ⟨(shift_sides hnL 0 n _).1.1 g3, (shift_sides hnR _ n _).2.1 g4⟩, ?_⟩
  show Complex.exp (b t - turn n) + v = Complex.exp (b t) + v
  have : Complex.exp (turn n) = 1 := Complex.exp_eq_one_iff.2 ⟨n, by unfold turn fullTurn; push_cast; ring⟩
  rw [Complex.exp_sub, this, div_one]

/-- **Step `PassStep`.** -/
theorem passStep : PassStep := by
  intro k e e' S W hD c T F o ρ δ hδ
  obtain ⟨Z, hZ, hfin, hcell⟩ := cellStep k e e' S W hD c T F o ρ (δ / 2) (by linarith)
  refine ⟨Z, hZ, hfin, fun y hy hl hoff hA a b hab hN hdist => ?_⟩
  by_contra hcon
  push Not at hcon
  have : Countable Z := hfin.countable.to_subtype
  have hlog : ∀ v : Z, ∃ q : ℝ → ℂ, Continuous q ∧ prj v q = y := fun v => exists_log hy (hoff v v.2)
  choose q hqc hqp using hlog
  have hL := fun (v : Z) i => lineStep (e v) v y (q v) (ball o ρ) (W.nL v (hD (hZ v.2))) (hqc v) (hqp v) hl isOpen_ball
    (hA v v.2).1 a b hab hN (fun t ht s => (hcon v v.2 t ht s).1) i
  have hR := fun (v : Z) i => lineStep (e' v) v y (q v) (ball o ρ) (W.nR v (hD (hZ v.2))) (hqc v) (hqp v) hl isOpen_ball
    (hA v v.2).2 a b hab hN (fun t ht s => (hcon v v.2 t ht s).2) i
  -- the times off all walls
  let C : (Z × ℤ) ⊕ (Z × ℤ) → Set ℝ := Sum.elim (fun j => {t | q j.1 t ∈ range (line (e j.1) j.2)} ∩ Icc a b)
    (fun j => {t | q j.1 t ∈ range (line (e' j.1) j.2)} ∩ Icc a b)
  have hdense : Dense (⋂ j, (C j)ᶜ) := by
    refine dense_iInter_of_isOpen (fun j => ?_) fun j => ?_
    · rcases j with j | j
      · exact (((isClosed_line (properLine (W.nL _ (hD (hZ j.1.2))) _)).preimage (hqc j.1)).inter isClosed_Icc).isOpen_compl
      · exact (((isClosed_line (properLine (W.nR _ (hD (hZ j.1.2))) _)).preimage (hqc j.1)).inter isClosed_Icc).isOpen_compl
    · rcases j with j | j
      · exact interior_eq_empty_iff_dense_compl.1 (hL j.1 j.2).1
      · exact interior_eq_empty_iff_dense_compl.1 (hR j.1 j.2).1
  have near : ∀ r ∈ Icc a b, ∃ t ∈ Icc a b, t ∈ (⋂ j, (C j)ᶜ) ∧ dist (y t) (y r) < δ / 4 := fun r hr => by
    have h1 : r ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hr
    have h2 : y ⁻¹' ball (y r) (δ / 4) ∈ 𝓝 r := hy.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by linarith))
    obtain ⟨V, hV, hVo, hrV⟩ := _root_.mem_nhds_iff.1 h2
    obtain ⟨t, ⟨h3, h4⟩, h5⟩ := hdense.inter_open_nonempty (V ∩ Ioo a b) (hVo.inter isOpen_Ioo)
      (mem_closure_iff.1 h1 V hVo hrV)
    exact ⟨t, Ioo_subset_Icc_self h4, h5, hV h3⟩
  obtain ⟨a', ha', ha'C, ha'd⟩ := near a ⟨le_rfl, hab.le⟩
  obtain ⟨b', hb', hb'C, hb'd⟩ := near b ⟨hab.le, le_rfl⟩
  have hd2 : δ / 2 ≤ dist (y a') (y b') := by
    have h1 := dist_triangle4 (y a) (y a') (y b') (y b)
    rw [dist_comm (y a) (y a')] at h1
    linarith
  obtain ⟨v, hv, hvd⟩ := hcell (y a') (hN ⟨a', ha', rfl⟩) (y b') (hN ⟨b', hb', rfl⟩) hd2
  have hvS := hD (hZ hv)
  obtain ⟨d, hd⟩ := W.alt v hvS
  have offL : ∀ {t}, t ∈ Icc a b → t ∈ (⋂ j, (C j)ᶜ) → ∀ i, q ⟨v, hv⟩ t ∉ range (line (e v) i) := fun ht hC i h =>
    mem_iInter.1 hC (Sum.inl (⟨v, hv⟩, i)) ⟨h, ht⟩
  have offR : ∀ {t}, t ∈ Icc a b → t ∈ (⋂ j, (C j)ᶜ) → ∀ i, q ⟨v, hv⟩ t ∉ range (line (e' v) i) := fun ht hC i h =>
    mem_iInter.1 hC (Sum.inr (⟨v, hv⟩, i)) ⟨h, ht⟩
  have hqv : prj v (q ⟨v, hv⟩) = y := hqp ⟨v, hv⟩
  -- the points are in the regions
  have hin : ∀ {t}, t ∈ Icc a b → t ∈ (⋂ j, (C j)ᶜ) → y t ∈ Lf e e' d v ∪ Rt e e' d v := fun {t} ht hC => by
    rw [cover_sides W hvS hd]
    have h0 : ∀ E : PlaneRay, Nice E → (∀ i, q ⟨v, hv⟩ t ∉ range (line E i)) → ∀ r, pos E v r ≠ y t := fun E hE ho r h => by
      rw [← hqv, ← prj_line hE 0 v] at h
      obtain ⟨n, hn⟩ := exists_turn (add_right_cancel h).symm
      exact ho n ⟨r, by rw [hn, ← IGBlueprint.Lib.N31_6Fin.line_turn, zero_add]⟩
    rintro ((h | ⟨r, h⟩) | (h | ⟨r, h⟩))
    · exact hoff v hv t h
    · exact h0 _ (W.nL v hvS) (offL ht hC) r h
    · exact hoff v hv t h
    · exact h0 _ (W.nR v hvS) (offR ht hC) r h
  have hdis := disj_sides W hvS hd
  have hLc : ∀ {p}, p ∈ closure (Lf e e' d v) → p ∉ Rt e e' d v := fun hp h =>
    disjoint_left.1 (hdis.closure_left (open_rt W hvS d)) hp h
  have hRc : ∀ {p}, p ∈ closure (Rt e e' d v) → p ∉ Lf e e' d v := fun hp h =>
    disjoint_left.1 (hdis.closure_right (open_lf W hvS d)) h hp
  have hsL := fun i => (hL ⟨v, hv⟩ i).2
  have hsR := fun i => (hR ⟨v, hv⟩ i).2
  rcases hvd d hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := (hin ha' ha'C).resolve_right (hLc h1)
    have h4 := not_across W hvS hsL hsR ha' hb' (offL hb' hb'C) (offR hb' hb'C) (by rw [hqv]; exact h3)
    rw [hqv] at h4; exact hRc h2 h4
  · have h3 := (hin hb' hb'C).resolve_right (hLc h2)
    have h4 := not_across W hvS hsL hsR hb' ha' (offL ha' ha'C) (offR ha' ha'C) (by rw [hqv]; exact h3)
    rw [hqv] at h4; exact hRc h1 h4

end IGBlueprint.Lib.N37_1Fin
