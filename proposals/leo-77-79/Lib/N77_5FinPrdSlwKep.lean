import IGBlueprint.Lib.N77_5FinFstKep

/-!
# 77.5, `SecondLaw`: the stubs are known from the head and the tail of the chord in one lens

`TipAt Y l X p a`: the chord of `X` in the lens `l` is at the time `a` in the open half-plane and over the point `p`.
`keep_head`, `keep_tail`: a path with the same chords in all other lenses whose chord has the head (the tail) of the chord of `X` up to the tip
has the same inner (outer) stub.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch Cl exists_cl agree key_eq Rd exists_rd outS cuts_neg trace_inv invert_exp once start_inv Nice ord_lifts)

/-- The time of a tip on the chord. -/
def TipAt (Y : Curve) (l : Lens) (X : Curve) (p : Sph) (a : ℝ) : Prop :=
  a ∈ Ioo (0 : ℝ) 1 ∧ (ch Y l X).run a ∈ half ∧ expPacked (l.chart ((ch Y l X).run a)) = p

section Cut

variable {a b b₁ : Passage} {l : Lens} {Z Z₁ : Curve} {τ τ₁ : ℝ → ℝ}

theorem cut_low (C : Cl l b Z τ) (C₁ : Cl l b₁ Z₁ τ₁) {T σ σ₁ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1) (hT : T ≤ τ σ)
    (he : Z₁.part 0 σ₁ = Z.part 0 σ) {t : ℝ} (htT : t ≤ T) (ht : b.pos t ∈ points l.dom) : b.pos t ∈ range b₁.pos := by
  obtain ⟨u, hu, rfl⟩ := C.onto t ht
  have key : ∀ v ∈ Ioo (0 : ℝ) 1, v ≤ σ → b.pos (τ v) ∈ range b₁.pos := by
    intro v hv hvσ
    refine C.common C₁ hv ?_
    have h4 : Z.run v ∈ (Z.part 0 σ).trace := by
      rw [N47_3Fin.trace_part Z le_rfl hσ.1.le hσ.2.le]; exact ⟨v, ⟨hv.1.le, hvσ⟩, rfl⟩
    rw [← he, N47_3Fin.trace_part Z₁ le_rfl hσ₁.1 hσ₁.2] at h4
    exact image_mono (Icc_subset_Icc_right hσ₁.2) h4
  rcases le_total u σ with h | h
  · exact key u hu h
  · rw [le_antisymm (htT.trans hT) (C.mono σ hσ u hu h)]
    exact key σ hσ le_rfl

theorem cut_high (C : Cl l b Z τ) (C₁ : Cl l b₁ Z₁ τ₁) {T σ σ₁ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hσ₁ : σ₁ ∈ Icc (0 : ℝ) 1) (hT : τ σ ≤ T)
    (he : Z₁.part σ₁ 1 = Z.part σ 1) {t : ℝ} (htT : T ≤ t) (ht : b.pos t ∈ points l.dom) : b.pos t ∈ range b₁.pos := by
  obtain ⟨u, hu, rfl⟩ := C.onto t ht
  have key : ∀ v ∈ Ioo (0 : ℝ) 1, σ ≤ v → b.pos (τ v) ∈ range b₁.pos := by
    intro v hv hvσ
    refine C.common C₁ hv ?_
    have h4 : Z.run v ∈ (Z.part σ 1).trace := by
      rw [N47_3Fin.trace_part Z hσ.1.le hσ.2.le le_rfl]; exact ⟨v, ⟨hvσ, hv.2.le⟩, rfl⟩
    rw [← he, N47_3Fin.trace_part Z₁ hσ₁.1 hσ₁.2 le_rfl] at h4
    exact image_mono (Icc_subset_Icc_left hσ₁.1) h4
  rcases le_total σ u with h | h
  · exact key u hu h
  · rw [le_antisymm (C.mono u hu σ hσ h) (hT.trans htT)]
    exact key σ hσ le_rfl

/-- An interior point of the chord lies in the lens. -/
theorem cl_dom (C : Cl l b Z τ) (hl : l.valid) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (h : Z.run u ∈ half) : b.pos (τ u) ∈ points l.dom := by
  obtain ⟨w, hw, e⟩ := hl.2.1 h
  rw [← C.lift u hu]
  show unpack (l.chart (pt (value (Z.run u)))) ∈ _
  rw [(C.val u hu).1, ← e, N29_5.unpack_packed]
  exact hw

end Cut

/-- A point of the lens is not over the outer line. -/
theorem off_line {a b : Passage} (h : Core a.pos b.pos) {l : Lens} (hl : l.incident a (a.translate 1)) {w : ℂ} (hw : w ∈ points l.dom) (r : ℝ) :
    Complex.exp w ≠ Complex.exp (a.pos r) := by
  have h1 := (bijOn_gap h.lf (h.lo.trans h.hi)).mapsTo (Lin.dom_sub hl hw)
  exact fun e => h1 (Or.inr ⟨_, ⟨r, rfl⟩, e.symm⟩)

variable {Y : Curve} {ι : Type} {L : ι → Lens} {X X₁ : Curve} {s t : ℝ}

/-- The time of the line over a tip of the chord. -/
theorem tip_time {b : Passage} {l : Lens} {Z : Curve} {τ : ℝ → ℝ} (h : Core (heldLift Y).pos b.pos)
    (hl : l.incident (heldLift Y) ((heldLift Y).translate 1)) (C : Cl l b Z τ) {u r : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hh : Z.run u ∈ half)
    (he : expPacked (l.chart (Z.run u)) = pt (Complex.exp (b.pos r))) :
    τ u = r ∧ ∀ x, Complex.exp (b.pos r) ≠ Complex.exp ((heldLift Y).pos x) := by
  have h1 := (C.half (Lin.lift_ok h hl) (Ioo_subset_Icc_self hu) hh).2
  have h2 : Complex.exp (b.pos r) = Complex.exp (b.pos (τ u)) := OnePoint.coe_injective (he.symm.trans h1)
  have h3 := off_line h hl (cl_dom C hl.1 hu hh)
  exact ⟨(once h h3 h2).symm, fun x => h2 ▸ h3 x⟩

/-- **The inner stub is known from the head.** -/
theorem keep_head (hF : Fam Y L) (hX : Nice X Y) (hX₁ : Nice X₁ Y) {i : ι} (hout : ∀ j ≠ i, ch Y (L j) X₁ = ch Y (L j) X) {a a₁ : ℝ}
    (ha : TipAt Y (L i) X (orderedPrefix X s).finish a) (ha₁ : a₁ ∈ Icc (0 : ℝ) 1)
    (he : (ch Y (L i) X₁).part 0 a₁ = (ch Y (L i) X).part 0 a) {c c₁ : ℝ ≃o ℝ} {κ κ₁ : ℝ → ℝ}
    (R : Rd X (relativeLift (heldLift Y) X).pos c κ) (R₁ : Rd X₁ (relativeLift (heldLift Y) X₁).pos c₁ κ₁) :
    orderedPrefix X₁ s = orderedPrefix X s ∧ singleTip X₁ s ∧
      (relativeLift (heldLift Y) X₁).pos (c₁ s) = (relativeLift (heldLift Y) X).pos (c s) := by
  have ho := ord_lifts hX.ord
  have hc := core_of_ordered ho
  have hc₁ := core_of_ordered (ord_lifts hX₁.ord)
  choose τ hτ using fun i => exists_cl hc (hF.inc i).1
  choose τ₁ hτ₁ using fun i => exists_cl hc₁ (hF.inc i).1
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨e1, e2⟩ := tip_time hc (hF.inc i).1 (hτ i) a1 a2 (a3.trans (R.finish s))
  have S1 := agree (N77_5Second.triple_of ho).1 hc₁.lg hF.all (J := Iic (c s)) (by rw [interior_Iic, closure_Iio]) fun t ht j hj => by
    by_cases hji : j = i
    · subst hji; exact cut_low (hτ j) (hτ₁ j) a1 ha₁ e1.ge he ht hj
    · exact key_eq (hτ j) (hτ₁ j) (hout j hji) hj
  obtain ⟨P1, E1, -⟩ := R.keep R₁ hc.lg hc₁.lg S1
  exact ⟨P1, R₁.singleTip fun x => once hc₁ (t := c₁ s) (t' := x) (by rw [E1]; exact e2), E1⟩

/-- The start of the outer stub. -/
theorem out_start {f : ℝ → ℂ} {d : ℝ ≃o ℝ} {δ : ℝ → ℝ} (N : Rd (invertedReverse X) (ngl f) d δ) :
    (invertedReverse (orderedPrefix (invertedReverse X) t)).start = pt (Complex.exp (f (-(d t)))) := by
  rw [start_inv, N.finish, invert_exp]
  simp only [ngl, neg_neg]

/-- **The outer stub is known from the tail.** -/
theorem keep_tail (hF : Fam Y L) (hX : Nice X Y) (hX₁ : Nice X₁ Y) {i : ι} (hout : ∀ j ≠ i, ch Y (L j) X₁ = ch Y (L j) X) {a a₁ : ℝ}
    (ha : TipAt Y (L i) X (invertedReverse (orderedPrefix (invertedReverse X) t)).start a) (ha₁ : a₁ ∈ Icc (0 : ℝ) 1)
    (he : (ch Y (L i) X₁).part a₁ 1 = (ch Y (L i) X).part a 1) {d d₁ : ℝ ≃o ℝ} {δ δ₁ : ℝ → ℝ}
    (N : Rd (invertedReverse X) (ngl (relativeLift (heldLift Y) X).pos) d δ)
    (N₁ : Rd (invertedReverse X₁) (ngl (relativeLift (heldLift Y) X₁).pos) d₁ δ₁) :
    orderedPrefix (invertedReverse X₁) t = orderedPrefix (invertedReverse X) t ∧ singleTip (invertedReverse X₁) t ∧
      (relativeLift (heldLift Y) X₁).pos (-(d₁ t)) = (relativeLift (heldLift Y) X).pos (-(d t)) ∧
      ∀ x, Complex.exp ((relativeLift (heldLift Y) X₁).pos (-(d₁ t))) ≠ Complex.exp ((heldLift Y).pos x) := by
  have ho := ord_lifts hX.ord
  have hc := core_of_ordered ho
  have hc₁ := core_of_ordered (ord_lifts hX₁.ord)
  choose τ hτ using fun i => exists_cl hc (hF.inc i).1
  choose τ₁ hτ₁ using fun i => exists_cl hc₁ (hF.inc i).1
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨e1, e2⟩ := tip_time hc (hF.inc i).1 (hτ i) a1 a2 (a3.trans (out_start N))
  have S2 := agree (N77_5Second.triple_of ho).1 hc₁.lg hF.all (J := Ici (-(d t))) (by rw [interior_Ici, closure_Ioi]) fun t ht j hj => by
    by_cases hji : j = i
    · subst hji; exact cut_high (hτ j) (hτ₁ j) a1 ha₁ e1.le he ht hj
    · exact key_eq (hτ j) (hτ₁ j) (hout j hji) hj
  have S2' : ngl (relativeLift (heldLift Y) X).pos '' Iic (d t) ⊆ range (ngl (relativeLift (heldLift Y) X₁).pos) := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨q, hq⟩ := S2 ⟨-r, show -(d t) ≤ -r from neg_le_neg hr, rfl⟩
    exact ⟨-q, by simp only [ngl, neg_neg, hq]⟩
  obtain ⟨P2, E2, -⟩ := N.keep N₁ (proper_ngl hc.lg) (proper_ngl hc₁.lg) S2'
  have E2' : (relativeLift (heldLift Y) X₁).pos (-(d₁ t)) = (relativeLift (heldLift Y) X).pos (-(d t)) := neg_injective E2
  have e3 : ∀ x, Complex.exp ((relativeLift (heldLift Y) X₁).pos (-(d₁ t))) ≠ Complex.exp ((heldLift Y).pos x) := by rw [E2']; exact e2
  refine ⟨P2, N₁.singleTip fun x hx => ?_, E2', e3⟩
  have h3 : Complex.exp ((relativeLift (heldLift Y) X₁).pos (-x)) = Complex.exp ((relativeLift (heldLift Y) X₁).pos (-(d₁ t))) := by
    have h4 : Complex.exp (-(relativeLift (heldLift Y) X₁).pos (-x)) = Complex.exp (-(relativeLift (heldLift Y) X₁).pos (-(d₁ t))) := hx
    rwa [Complex.exp_neg, Complex.exp_neg, inv_inj] at h4
  exact neg_injective (once hc₁ (t := -(d₁ t)) (t' := -x) e3 h3)

end IGBlueprint.Lib.N77_5FinPrd
