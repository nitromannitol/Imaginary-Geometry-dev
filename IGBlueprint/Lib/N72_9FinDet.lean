import IGBlueprint.Lib.N72_9FinDsk
import IGBlueprint.Lib.N29_1SideTranslate
import IGBlueprint.Lib.N71_4Fin

/-!
# Node 72.9: a line above the left bank and below the next sheet of the right bank leaves the band

`exists_off`: the banks begin with the lines `L` (left) and `R` (right), `R` is below `L`, and `x` is strictly between `L` and the next sheet of
`R`. Then arbitrarily far to the left there are points of `x` whose projections are not in the projected band.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below mem_closure_upSet mem_closure_downSet)
open IGBlueprint.Lib.N71_4Fin (Mid enterStep)

theorem deck_apply (n : ℤ) (z : ℂ) : deck n z = z + ((fullTurn * n : ℝ) : ℂ) * Complex.I := by unfold deck; push_cast; ring

theorem deck_re (n : ℤ) (z : ℂ) : (deck n z).re = z.re := by rw [deck_apply]; simp

theorem deck_side {f : ℝ → ℂ} (hf : ProperLine f) (z : ℂ) :
    (deck 1 z ∈ upSet (deck 1 ∘ f) ↔ z ∈ upSet f) ∧ (deck 1 z ∈ downSet (deck 1 ∘ f) ↔ z ∈ downSet f) := by
  have h := N29_1.sides_translate hf (N29_2.properLine_deck hf 1) (w := ((fullTurn * (1 : ℤ) : ℝ) : ℂ) * Complex.I) (by
    rw [range_comp]; exact image_congr fun z _ => deck_apply 1 z) z
  rwa [← deck_apply] at h

theorem deck_add (m n : ℤ) (z : ℂ) : deck m (deck n z) = deck (m + n) z := by
  simp only [deck_apply]; push_cast; ring

/-- The sheets of a point between `L` and the next sheet of `R`. -/
theorem sheets_side {R L x : ℝ → ℂ} (hR : ProperLine R) (hRL : Below R L) (hM : Mid L x (deck 1 ∘ R)) {w : ℂ}
    (h1 : w ∈ upSet L) (h2 : w ∈ downSet (deck 1 ∘ R)) (n : ℤ) :
    (deck n w ∈ downSet R ∧ deck n w ∈ downSet L) ∨ (deck n w ∈ upSet L ∧ deck n w ∈ upSet R) := by
  have hd : ∀ z, z ∈ downSet (deck 1 ∘ R) → deck (-1) z ∈ downSet R := fun z hz =>
    (deck_side hR _).2.1 (by rw [deck_add]; simpa [deck_apply] using hz)
  have hu : ∀ z, z ∈ upSet L → deck 1 z ∈ upSet L := fun z hz =>
    hM.above.2 (hM.below.2 ((deck_side hR z).1.2 (hRL.2 hz)))
  have hdn : ∀ k : ℕ, deck (-(k + 1 : ℕ)) w ∈ downSet R := fun k => by
    induction k with
    | zero => simpa using hd w h2
    | succ k ih =>
      have h3 := hd _ (hM.below.1 (hM.above.1 (hRL.1 ih)))
      rw [deck_add] at h3
      convert h3 using 2; push_cast; ring
  have hup : ∀ k : ℕ, deck k w ∈ upSet L := fun k => by
    induction k with
    | zero => simpa [deck_apply] using h1
    | succ k ih =>
      have h3 := hu _ ih
      rw [deck_add] at h3
      convert h3 using 2; push_cast; ring
  rcases n with k | k
  · exact Or.inr ⟨hup k, hRL.2 (hup k)⟩
  · exact Or.inl ⟨hdn k, hRL.1 (hdn k)⟩

/-- **The line leaves the projected band.** -/
theorem exists_off {Z : BankPair} {X : Curve} (hZ : Z.encloses X) (hrim : ∀ C ∈ Z.disks, Disjoint C.U Z.rim)
    (h0 : X.start = pole) (h1 : X.finish = pt 0) {R L x : ℝ → ℂ} (hR : ProperLine R) (hRL : Below R L)
    (hM : Mid L x (deck 1 ∘ R)) {S : ℝ} (gL : ∀ t ≤ S, kp (L t) ∈ (Z .left).trace) (gR : ∀ t ≤ S, kp (R t) ∈ (Z .right).trace)
    (A : ℝ) : ∃ t, (x t).re < A ∧ pt (Complex.exp (x t)) ∉ coneProjection '' Z.closed := by
  obtain ⟨hord, -, hcl, hhalf⟩ := hZ
  obtain ⟨hb, -, hcon, -⟩ := hord
  have hS : ∀ s, (Z s).Simple := fun s => (hb s).1
  have hs0 : ∀ s, (Z s).start = pt 0 := fun s => (hb s).2.1.trans h1
  have hs1 : ∀ s, (Z s).finish = pole := fun s => (hb s).2.2.trans h0
  have htr : ∀ s, (Z s).trace ⊆ closure half := fun s => by
    cases s
    · exact (subset_union_left.trans subset_union_right).trans hcl
    · exact (subset_union_right.trans subset_union_right).trans hcl
  set ℓ : Side → ℝ → ℂ := fun s => s.select L R with hℓ
  have hline : ∀ s, ProperLine (ℓ s) := fun s => by cases s; exacts [hM.lo, hR]
  have hg : ∀ s, ∀ t ≤ S, kp (ℓ s t) ∈ (Z s).trace := fun s => by cases s; exacts [gL, gR]
  choose Lh M0 hLh using fun s => exists_ban (hS s) (hs0 s) (hs1 s) (htr s) (hline s) (hg s)
  set M := min 0 (min (M0 .left) (M0 .right)) with hMd
  have hM0 : M ≤ 0 := min_le_left _ _
  obtain ⟨M1, -, hl⟩ := hLh .left M ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨M2, -, hr⟩ := hLh .right M ((min_le_right _ _).trans (min_le_right _ _))
  set m := min (min M1 M2) M with hm
  have hmM : m ≤ M := min_le_right _ _
  have hB : ∀ s, Ban (Z s) (ℓ s) (Lh s) M m := fun s => by
    cases s
    · exact hl m ((min_le_left _ _).trans (min_le_left _ _))
    · exact hr m ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨t, ⟨hu, hd⟩, hre⟩ := enterStep L x (deck 1 ∘ R) hM (min m A)
  refine ⟨t, hre.trans_le (min_le_right _ _), ?_⟩
  rintro ⟨z, hz, he⟩
  have hrun0 : ∀ s, ∀ a ∈ Icc (0 : ℝ) 1, (Z s).run a ≠ pt 0 → a ∈ Ioc (0 : ℝ) 1 := fun s a ha h =>
    ⟨ha.1.lt_of_ne fun h' => h (h' ▸ hs0 s), ha.2⟩
  have hz0 : z ≠ pt 0 := by
    rintro rfl
    have h3 : coneProjection (pt 0) = pt 0 := by
      show dilation (-1) (coverDisk Complex.I (pt 0)) = _
      unfold coverDisk; rw [ite_eq_left rfl]; show pt _ = pt _; congr 1; simp
    rw [h3] at he
    exact Complex.exp_ne_zero _ (OnePoint.coe_injective he).symm
  have he' : Complex.exp (kv z) = Complex.exp (x t) := OnePoint.coe_injective (by
    have := proj_kp (kv z); rw [kp_kv hz0] at this; exact this.symm.trans he)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he'
  have hv : kv z = deck n (x t) := by rw [hn, deck_apply]; unfold fullTurn; push_cast; ring
  have hvre : (kv z).re < m := by rw [hv, deck_re]; exact hre.trans_le (min_le_left _ _)
  have hvM : (kv z).re < M := hvre.trans_le hmM
  have hside := sheets_side hR hRL hM hu hd n
  rw [← hv] at hside
  -- the point is not on the banks
  have hoff : ∀ s, kv z ∉ range (Lh s) → z ∉ (Z s).trace := fun s h ⟨a, ha, e⟩ =>
    h (e ▸ (hB s).run a (hrun0 s a ha (by rw [e]; exact hz0)))
  have hsd := fun s => (hB s).ext.sides'
  have hdown : ∀ s, kv z ∈ downSet (ℓ s) → kv z ∈ downSet (Lh s) := fun s h => ((hB s).down _ hvM).1 h
  have hupp : ∀ s, kv z ∈ upSet (ℓ s) → kv z ∈ upSet (Lh s) := fun s h => ((hB s).up _ hvM).1 h
  have hnr : ∀ s, kv z ∈ upSet (Lh s) ∪ downSet (Lh s) → kv z ∉ range (Lh s) := fun s h => (hsd s).2.2.2.1.subset h
  have hrz : z ∉ Z.rim := by
    rintro (h | h)
    · refine hoff .left (hnr _ ?_) h
      rcases hside with h3 | h3
      · exact Or.inr (hdown .left h3.2)
      · exact Or.inl (hupp .left h3.1)
    · refine hoff .right (hnr _ ?_) h
      rcases hside with h3 | h3
      · exact Or.inr (hdown .right h3.1)
      · exact Or.inl (hupp .right h3.2)
  obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.1 (hz.resolve_right hrz)
  have hvC : kp (kv z) ∈ C.U := by rwa [kp_kv hz0]
  rcases hside with h3 | h3
  · -- below the right bank: the left bank is above it
    refine no_disk hC hS hs0 hcon (hhalf C hC) (hrim C hC) hB hM0 (s := .left) (o := .right) (by simp) (hsd .right).2.1 (hsd .right).1
      (hsd .right).2.2.1.symm (by rw [union_comm]; exact (hsd .right).2.2.2.1) (hdown .right h3.1) hvC hvre fun a ha hlt h4 => ?_
    obtain ⟨u, hu'⟩ := (hB .left).run a ha
    have h5 : kv ((Z .left).run a) ∈ range L := by rw [← hu'] at hlt ⊢; exact (hB .left).far u hlt
    exact (mem_closure_upSet hR).1 (closure_mono hRL.2 (hM.lo.subset_closure_sides h5).1) (((hB .right).down _ hlt).2 h4)
  · refine no_disk hC hS hs0 hcon (hhalf C hC) (hrim C hC) hB hM0 (s := .right) (o := .left) (by simp) (hsd .left).1 (hsd .left).2.1
      (hsd .left).2.2.1 (hsd .left).2.2.2.1 (hupp .left h3.1) hvC hvre fun a ha hlt h4 => ?_
    obtain ⟨u, hu'⟩ := (hB .right).run a ha
    have h5 : kv ((Z .right).run a) ∈ range R := by rw [← hu'] at hlt ⊢; exact (hB .right).far u hlt
    exact (mem_closure_downSet hM.lo).1 (closure_mono hRL.1 (hR.subset_closure_sides h5).2) (((hB .left).up _ hlt).2 h4)

end IGBlueprint.Lib.N72_9Fin.Cut
