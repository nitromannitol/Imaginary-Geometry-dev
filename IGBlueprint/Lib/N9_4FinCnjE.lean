import IGBlueprint.Lib.N9_4FinCnjD

/-!
# Node 9.4: signed laws with the same end values are equivalent

`ref_ac`: the reference laws of two profiles whose walls have the same end values are mutually absolutely
continuous, read on a common refinement of the positions. `Q_ac`: so are the signed laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p q : Profile}

/-- A shape with given positions. -/
def shpF (P : Side → Finset ℝ) (hP : ∀ s, ∀ x ∈ P s, 0 < x) : Shp where
  n s := (P s).card
  x s i := s.sign * (P s).orderEmbOfFin rfl i
  mem s i := by
    show 0 < s.sign * (s.sign * _)
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
    exact hP s _ ((P s).orderEmbOfFin_mem rfl i)
  mono s i j h := by
    have e : ∀ i, |s.sign * (P s).orderEmbOfFin rfl i| = (P s).orderEmbOfFin rfl i := fun i => by
      rw [abs_mul, N6_5Fin.abs_sign, one_mul, abs_of_pos (hP s _ ((P s).orderEmbOfFin_mem rfl i))]
    show |s.sign * _| < |s.sign * _|
    rw [e, e]
    exact ((P s).orderEmbOfFin rfl).strictMono h

variable {P : Side → Finset ℝ} {hP : ∀ s, ∀ x ∈ P s, 0 < x}

theorem shpF_abs (s : Side) (i) : |(shpF P hP).x s i| = (P s).orderEmbOfFin rfl i := by
  show |s.sign * _| = _
  rw [abs_mul, N6_5Fin.abs_sign, one_mul, abs_of_pos (hP s _ ((P s).orderEmbOfFin_mem rfl i))]

/-- The partial sums of a wall on the shape. -/
def valF (k : ℝ) (P : Side → Finset ℝ) (hP : ∀ s, ∀ x ∈ P s, 0 < x) (u : Side → Wall) : Vals (shpF P hP) :=
  fun s j => avoid k + |(u s).val (abs ((shpF P hP).posn s j))|

/-- The positions below the position `j`. -/
theorem below (S : Shp) (s : Side) (j : Fin (S.n s + 1)) (i : Fin (S.n s)) :
    |S.x s i| ≤ |S.posn s j| ↔ i.castSucc < j := by
  refine Fin.cases ?_ (fun m => ?_) j
  · have h0 : |S.posn s 0| = 0 := by simp [Shp.posn]
    rw [h0]
    have h1 : S.x s i ≠ 0 := fun h => by
      have h2 := S.mem s i
      rw [h] at h2
      simp [Side.ray] at h2
    exact ⟨fun h => absurd (abs_nonpos_iff.1 h) h1, fun h => absurd h (Fin.not_lt_zero _)⟩
  · have h0 : S.posn s m.succ = S.x s m := by simp [Shp.posn]
    rw [h0, (S.mono s).le_iff_le, Fin.castSucc_lt_succ_iff]

theorem exists_mark (u : Side → Wall) (hu : ∀ s i, (u s).pos i ∈ P s) (s : Side) (i : (u s).Idx) :
    ∃ i' : Fin ((shpF P hP).n s), |(shpF P hP).x s i'| = (u s).pos i := by
  have : (u s).pos i ∈ range ((P s).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hu s i
  obtain ⟨i', h⟩ := this
  exact ⟨i', (shpF_abs (hP := hP) s i').trans h⟩

theorem val_at (u : Side → Wall) (hu : ∀ s i, (u s).pos i ∈ P s) (s : Side) {r : ℝ} {j}
    (hj : ∀ i, |(shpF P hP).x s i| ≤ r ↔ i.castSucc < j) :
    (u s).val |(shpF P hP).posn s j| = (u s).val r := by
  unfold Wall.val
  congr 1
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  obtain ⟨i', hi'⟩ := exists_mark (hP := hP) u hu s i
  rw [← hi', below, hj]

theorem cumF (u : Side → Wall) (hu : ∀ s i, (u s).pos i ∈ P s) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ((shpF P hP).word (valF k P hP u)).cum s r = avoid k + |(u s).val r| := by
  obtain ⟨j, hj⟩ := initial ((shpF P hP).mono s) r
  rw [Shp.cum_eq _ _ s hr, Finset.sum_congr rfl fun i _ => if_congr (hj i) rfl rfl, tele, add_sub_cancel]
  show avoid k + |(u s).val _| = _
  rw [val_at u hu s hj]

theorem last_top (u : Side → Wall) (hu : ∀ s i, (u s).pos i ∈ P s) (s : Side) :
    (u s).val |(shpF P hP).posn s (Fin.last _)| = (u s).top := by
  unfold Wall.val Wall.top
  congr 1
  refine Finset.sum_congr rfl fun i _ => ite_eq_left ?_
  obtain ⟨i', hi'⟩ := exists_mark (hP := hP) u hu s i
  rw [← hi', below]
  exact Fin.castSucc_lt_last _

/-- **The reference laws of walls with the same end values are equivalent.** -/
theorem ref_ac (hk : ordinary k) (hp : p.valid) (hq : q.valid) (h1 : p.one = none) (h2 : q.one = none)
    (hb : ∀ s, (p.wall s).bottom = (q.wall s).bottom) (ht : ∀ s, (p.wall s).top = (q.wall s).top) :
    q.reference k ≪ p.reference k := by
  classical
  let P : Side → Finset ℝ := fun s => Finset.univ.image (p.wall s).pos ∪ Finset.univ.image (q.wall s).pos
  have hP : ∀ s, ∀ x ∈ P s, 0 < x := fun s x hx => by
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact (hp.1 s).2 i
    · exact (hq.1 s).2 i
  have hPp : ∀ s i, (p.wall s).pos i ∈ P s := fun s i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hPq : ∀ s i, (q.wall s).pos i ∈ P s := fun s i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hlow : ∀ (u : Side → Wall) s j, avoid k ≤ valF k P hP u s j := fun u s j => by
    have := abs_nonneg ((u s).val (abs ((shpF P hP).posn s j)))
    show avoid k ≤ avoid k + _
    linarith
  have hgt : ∀ (u : Side → Wall) s j, -2 < valF k P hP u s j := fun u s j =>
    (N9_3Fin.avoid_low hk).trans_le (hlow u s j)
  have e : ∀ {p : Profile}, p.valid → p.one = none → (∀ s i, (p.wall s).pos i ∈ P s) →
      p.reference k = chordal k ((shpF P hP).word (valF k P hP p.wall)) := fun {p} hp h1 hu => by
    have ho : (p.protectedWord k).ordered := by
      unfold Profile.protectedWord; rw [wordFor_eq hp]; exact Shp.ordered _ _
    refine N14_1.chordal_eq_of_cum hk.1 ho (Shp.ordered _ _) fun s r hr => ?_
    unfold Profile.protectedWord
    rw [cum_word hp (Or.inl h1) k _ hr, cumF p.wall hu s hr]
  have hav : ∀ u : Side → Wall, ∀ᵐ c ∂chordal k ((shpF P hP).word (valF k P hP u)), c ∈ avS fun _ => True :=
    fun u => (ae_word hk (hgt u) fun s _ j => hlow u s j).mono fun c hc => hc.2.1
  have h0 : ∀ s, valF k P hP p.wall s 0 = valF k P hP q.wall s 0 := fun s => by
    have : |(shpF P hP).posn s 0| = 0 := by simp [Shp.posn]
    show avoid k + |(p.wall s).val _| = avoid k + |(q.wall s).val _|
    rw [this, N8_1Fin.val_zero (hp.1 s), N8_1Fin.val_zero (hq.1 s), hb]
  have hl : ∀ s, valF k P hP p.wall s (Fin.last _) = valF k P hP q.wall s (Fin.last _) := fun s => by
    show avoid k + |(p.wall s).val _| = avoid k + |(q.wall s).val _|
    rw [last_top p.wall hPp, last_top q.wall hPq, ht]
  obtain ⟨κ, -, h⟩ := dens_full (R := fun _ => True) hk (hgt p.wall) h0 hl (fun _ _ => trivial) (hav _) (hav _)
  rw [e hp h1 hPp, e hq h2 hPq, h]
  exact withDensity_absolutelyContinuous _ _

/-- The reference law is absolutely continuous with respect to the signed law. -/
theorem ref_Q (hk : ordinary k) (hp : p.valid) (hf : p.weighted k univ < ⊤) : p.reference k ≪ p.Q k := by
  have h1 : p.reference k ≪ p.weighted k := by
    refine withDensity_absolutelyContinuous' (aem_dens hk hp).ennreal_ofReal ?_
    exact (part_mid hk hp).mono fun c hc => (ENNReal.ofReal_pos.2 hc.2).ne'
  refine h1.trans ?_
  show p.weighted k ≪ (p.weighted k univ)⁻¹ • p.weighted k
  exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 hf.ne)

/-- **The signed laws of walls with the same end values are equivalent.** -/
theorem Q_ac (hk : ordinary k) (hp : p.valid) (hq : q.valid) (h1 : p.one = none) (h2 : q.one = none)
    (hb : ∀ s, (p.wall s).bottom = (q.wall s).bottom) (ht : ∀ s, (p.wall s).top = (q.wall s).top)
    (hf : p.weighted k univ < ⊤) (hg : q.weighted k univ < ⊤) : q.Q k ≪ p.Q k :=
  ((Q_facts hk hq hg).2.1.trans (ref_ac hk hp hq h1 h2 hb ht)).trans (ref_Q hk hp hf)

end IGBlueprint.Lib.N9_4Fin
