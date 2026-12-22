import IGBlueprint.Lib.N7_4FinF

/-!
# Node 7.4: the first line, seen from the region beyond the second

`RegData k s w e X ζ B y₁`: the field `X g`, with the data `B`, is the field `g` in the chart `ζ` of a
region beyond a line launched at `e`; the point `y₁` is the root of the line, and before it the chart
follows the ray opposite to `s`. `outer_line`: the line of the original height launched at `0` is the
line launched in the region, if one of them stays in the window beyond the second line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Cls Fit FRel)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {ζ : SphereMap} {X : HField → HField}

/-- One argument serves for all fields. -/
theorem exists_arg (h : ∀ g, FRel k s ζ g (X g)) (hy : ∃ y : ℝ, ζ (realPt y) ∈ s.opp.physicalRay) :
    ∃ A : ℂ → ℝ, Lift IGBlueprint.H (localCoord ζ) A ∧
      (∀ y : ℝ, ζ (realPt y) ∈ s.opp.physicalRay → Tendsto A (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)) ∧
      ∀ g, X g = readField k (localCoord ζ) A g := by
  obtain ⟨A, h1, h2, -⟩ := h 0
  exact ⟨A, h1, h2, fun g => (h g).unique ⟨A, h1, h2, rfl⟩ hy⟩

/-- Reading through a translated chart. -/
theorem read_translate (hζ : Emb ζ) {A : ℂ → ℝ} (hA : Lift IGBlueprint.H (localCoord ζ) A) (e : ℝ)
    (h : HField) : readField k (localCoord (aff 1 e ∘ ζ)) A h =
      readField k (localCoord ζ) A (shiftField e h) := by
  unfold readField
  rw [show shiftField e h = coordField hWin (fun z : ℂ => z + (e : ℂ)) (fun _ => 0) (chi k) h from
    (coordField_scale hWin _ _ h).symm]
  refine (N14_1.coordField_comp_on (chi k) (shift_diff e).differentiableOn (shift_injOn e)
    (shift_mapsTo e) continuousOn_const hζ.diff hζ.injH hζ.mapsH hA.1 (fun z hz => ?_)
    (fun z _ => by simp) h).symm
  show localCoord ζ z + (e : ℂ) = value (aff 1 e (ζ (pt z)))
  rw [hζ.pt_eq hz, N17_2Chart.aff_pt, Complex.ofReal_one, one_mul]
  rfl

/-- An added constant passes through a reading. -/
theorem read_shift {ψ : SphereMap} (hψ : Emb ψ) {A : ℂ → ℝ} (hA : ContinuousOn A IGBlueprint.H) (d : ℝ)
    (h : HField) : readField k (localCoord ψ) A (shift h d) = shift (readField k (localCoord ψ) A h) d := by
  have h1 := PlaneTurn.pullAdd_shift (U := hWin) (V := hWin) (f := localCoord ψ) hψ.diff hψ.injH hψ.mapsH
    (g := fun z => -chi k * A z) (g' := fun z => -chi k * A z) (hA.const_mul _) d 0
    (fun _ _ => (sub_zero _).symm) h
  rw [sub_zero] at h1
  exact h1

theorem shiftField_shift (e d : ℝ) (h : HField) :
    shiftField e (shift h d) = shift (shiftField e h) d := by
  have h1 := PlaneTurn.pullAdd_shift (U := hWin) (V := hWin) (f := fun z : ℂ => z + (e : ℂ))
    (shift_diff e).differentiableOn (shift_injOn e) (shift_mapsTo e)
    (g := fun _ => -1 * 0) (g' := fun _ => -1 * 0) continuousOn_const d 0
    (fun _ _ => (sub_zero _).symm) h
  rw [sub_zero] at h1
  exact h1

theorem shift_undo (u : HField) (e : ℝ) : shift (shift u e) (-e) = u := by
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  ring

theorem aff_zero (p : Sph) : aff 1 0 p = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show aff 1 0 (pt z) = pt z
    rw [N17_2Chart.aff_pt]
    simp

theorem shiftField_zero (h : HField) : shiftField 0 h = h := by
  have h1 := FRel.scale (k := 1) (s := .left) one_pos 0 h
  rw [show aff 1 0 = (id : SphereMap) from funext aff_zero] at h1
  rw [← affPull_one]
  exact h1.unique (FRel.refl h) ⟨1, N7_3Fin.mem_opp.2 (by
    rw [sign_left]
    norm_num)⟩

theorem shiftField_add (e e' : ℝ) (h : HField) :
    shiftField e (shiftField e' h) = shiftField (e + e') h :=
  N14_1.coordField_comp_on 1 (shift_diff e').differentiableOn (shift_injOn e')
    (shift_mapsTo e') continuousOn_const (shift_diff e).differentiableOn (shift_injOn e)
    (shift_mapsTo e) continuousOn_const (fun z _ => by
      show z + (e : ℂ) + (e' : ℂ) = z + ((e + e' : ℝ) : ℂ)
      push_cast; ring) (fun z _ => by simp) h

theorem shiftField_undo (e : ℝ) (h : HField) : shiftField e (shiftField (-e) h) = h := by
  rw [shiftField_add, add_neg_cancel, shiftField_zero]

/-- The word of the first line in its canonical form. -/
def can (k : ℝ) (w : Word) : Word := (base k w).word k 0 0

/-- A field read in the region beyond a line launched at `e`. -/
structure RegData (k : ℝ) (s : Side) (w : Word) (e : ℝ) (X : HField → HField) (ζ : SphereMap)
    (B : Steps) (y₁ : ℝ) : Prop where
  emb : Emb ζ
  rel : ∀ g, FRel k s ζ g (X g)
  val : B.valid
  tip : ζ (realPt y₁) = pt 0
  off : ∀ y : ℝ, s.sign * y < s.sign * y₁ → ζ (realPt y) ∈ s.opp.physicalRay
  dat : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, s.sign * y < s.sign * y₁ → ∀ v : ℝ,
    ζ (realPt y) = realPt v → B.value y = w.heights k (v + e) + hh k s

/-- The word of the first line in the region, launched at `o`. -/
def mword (k : ℝ) (s : Side) (B : Steps) (o : ℝ) : Word := (up B (-hh k s)).word k o 0

/-- **The first line, seen from the region beyond the second.** -/
theorem outer_line (hk : ordinary k) (h41 : Local41 k) {w : Word} (hw : (can k w).ready) {e : ℝ}
    {B : Steps} {y₁ o : ℝ} (hR : RegData k s w e X ζ B y₁) (ho : ζ (realPt o) = realPt (-e))
    (hoy : s.sign * o < s.sign * y₁) (hmR : (mword k s B o).ready) (Φ : Fam k (can k w))
    {μ : Measure HField} [IsProbabilityMeasure μ]
    (hm : AEMeasurable (fun g => shiftField o (shift (X g) (-hh k s))) μ)
    (hlaw : μ.map (fun g => shiftField o (shift (X g) (-hh k s))) = (mword k s B o).field k)
    {T : HField → HField}
    (hT : ∀ᵐ g ∂μ, shiftField e (shift (T g) (hh k s)) = g)
    (hgood : ∀ᵐ g ∂μ, Φ.good (T g) ∧ Line (graphPath k (can k w) (T g))) :
    ∀ᵐ g ∂μ,
      let c := graphPath k (mword k s B o) (shiftField o (shift (X g) (-hh k s)))
      let d := graphPath k (can k w) (T g)
      Line c ∧ (c.Simple → Stay s.opp (o - y₁) c → d = c.map (aff 1 e ∘ ζ ∘ aff 1 o)) ∧
        (d.Simple → d.run 1 = pole →
          (∀ t ∈ Ico (0 : ℝ) 1, ∀ y : ℝ, s.sign * y₁ ≤ s.sign * y → d.run t ≠ aff 1 e (ζ (realPt y))) →
          d = c.map (aff 1 e ∘ ζ ∘ aff 1 o)) := by
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_arg hR.rel ⟨o, hR.off o hoy⟩
  obtain ⟨S', hS', hdat⟩ := hR.dat
  have hE : Emb (aff 1 e ∘ ζ) := (Emb.aff one_pos e).comp hR.emb
  have hos : s.opp.sign = -s.sign := N7_3Fin.sign_opp s
  have hread : ∀ᵐ g ∂μ, readField k (localCoord (aff 1 e ∘ ζ)) A (T g) = shift (X g) (-hh k s) := by
    filter_upwards [hT] with g hg
    rw [read_translate hR.emb hA1]
    have h1 : shift (shiftField e (T g)) (hh k s) = g := by rw [← shiftField_shift]; exact hg
    have h2 : shiftField e (T g) = shift g (-hh k s) := by
      conv_rhs => rw [← h1]
      rw [shift_undo]
    rw [h2, read_shift hR.emb hA1.1, hA3 g]
  have hm' : AEMeasurable (fun g => shiftField o (readField k (localCoord (aff 1 e ∘ ζ)) A (T g))) μ :=
    hm.congr (hread.mono fun g hg => by
      show shiftField o _ = shiftField o _
      rw [hg])
  have hlaw' : μ.map (fun g => shiftField o (readField k (localCoord (aff 1 e ∘ ζ)) A (T g))) =
      (mword k s B o).field k := by
    rw [← hlaw]
    exact Measure.map_congr (hread.mono fun g hg => by
      show shiftField o _ = shiftField o _
      rw [hg])
  have hreal : ∀ y : ℝ, 0 < s.opp.sign * (y - y₁) → ∃ v, ζ (realPt y) = realPt v := fun y hy => by
    obtain ⟨v, -, hv⟩ := hR.off y (by rw [hos] at hy; linarith)
    exact ⟨v, hv.symm⟩
  have h0 : (aff 1 e ∘ ζ) (realPt o) = realPt 0 := by
    show aff 1 e (ζ (realPt o)) = _
    rw [ho, N7_3Fin.aff_realPt]
    congr 1
    ring
  have hlift : Lift IGBlueprint.H (localCoord (aff 1 e ∘ ζ)) A := by
    have h1 := N14_1.lift_comp_on QuantumZipper.isOpen_H QuantumZipper.isOpen_H
      (Emb.aff one_pos e).diff hR.emb.diff hR.emb.mapsH (N7_3Fin.lift_aff one_pos e) hA1
    have h2 : EqOn (localCoord (aff 1 e) ∘ localCoord ζ) (localCoord (aff 1 e ∘ ζ)) IGBlueprint.H :=
      fun z hz => by
        show value (aff 1 e (pt (localCoord ζ z))) = value (aff 1 e (ζ (pt z)))
        rw [hR.emb.pt_eq hz]
    refine N6_4Fin.lift_congr ?_ h2.symm
    simp only [zero_add] at h1
    exact h1
  have h7 := line_eq hk h41 (b := base k w) (b' := up B (-hh k s)) (base_valid k w)
    (up_valid hR.val _) (x₀ := o) (y₀ := 0) (e := y₁) hw hmR hE (s := s.opp)
    (by rw [hos]; linarith)
    (fun y hy => by
      obtain ⟨v, hv⟩ := hreal y hy
      exact ⟨1 * v + e, by show aff 1 e (ζ (realPt y)) = _; rw [hv, N7_3Fin.aff_realPt]⟩)
    h0 hS' (fun y hyS hy v hv => by
      obtain ⟨v', hv'⟩ := hreal y hy
      have h1 := hdat y hyS (by rw [hos] at hy; linarith) v' hv'
      have h2 : v' + e = v := by
        have : aff 1 e (ζ (realPt y)) = realPt v := hv
        rw [hv', N7_3Fin.aff_realPt, one_mul] at this
        exact N7_3Fin.realPt_inj this
      show B.value y + -hh k s = w.heights k v
      rw [h1, h2]; ring)
    (a := A) hlift (hA2 o (hR.off o hoy)) Φ (h := T) hm' hlaw'
    (hgood.mono fun g hg => by rw [shiftField_zero]; exact hg)
  have hrel : rel (aff 1 e ∘ ζ) o 0 = aff 1 e ∘ ζ ∘ aff 1 o := by
    funext p
    show aff 1 (-0) _ = _
    rw [neg_zero, aff_zero]
    rfl
  filter_upwards [h7, hread] with g h7 hg
  simp only [hg, shiftField_zero, hrel] at h7
  refine ⟨h7.1, h7.2.1, fun h1 h2 h3 => h7.2.2 h1 h2 fun t ht y hy => ?_⟩
  rw [aff_zero]
  exact h3 t ht y (by rw [hos] at hy; linarith)

end IGBlueprint.Lib.N7_4Fin
