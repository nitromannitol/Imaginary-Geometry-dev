import IGBlueprint.Lib.N48_2FinRdy

/-!
# Node 48.2: the colors in the slices

`Labs`: the list of labels covers the marks of the disk. `Env.col_slice`: for almost every value of the data off the disk and almost every signed
field there is a plane field with these data and this signed field for which the facts at the mark hold, and for which the two sides have the colors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N36_2Fin (swp ray_swp)
open IGBlueprint.Lib.N36_2Fin.Fie (bas)
open IGBlueprint.Lib.N48_3Fin (JJ)

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The list covers the labels of the marks in the disk. -/
def Labs (l : Lens) (z : ℂ) (zs : SeedList) : Prop := ∀ u ∈ dy, u ∈ points (l.window z) → ∃ j, zs j ∈ H ∧ Iv l z (zs j) = u

/-- The facts at a mark for one plane field. -/
structure Fct (K : ℝ) (G : HGraph) (F : WPField (sd (dual K)).r → PlaneRay) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : Prop where
  mem : h ∈ EE K b q L R i m
  mkd : Mkd K G b q L R i m h
  tw : Tw (dual K) q (q b) (L · h) (R · h) (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) h) (ctr (dual K) (swp (dual K) h)) i m
      (lE K b q L R i h) (lp K G b q L R i m h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m))
  rdy : Rdy F q L R h

/-- **The colors for one plane field.** -/
theorem Fct.color {b i m : ℕ} {h : PlaneField} (f : Fct K G F b q L R i m h) (hk : flowing (dual K)) (hdy : dy ⊆ range q) {g : HField}
    (cov : ∀ s : Side, ∀ a, Cvr (dual K) s.θ ((criticalPair K).unsigned K) (lE K b q L R i h) (q i) (-g) (ray F s.θ (q a) (swp (dual K) h)) (q a))
    {zs : SeedList} (hz : Labs (lE K b q L R i h) (q i) zs) (s : Side) : (AA K G b q L R i m h).colorOn K (Wn K G b q L R i m h).1 g zs s := by
  obtain ⟨r1, r2⟩ := ray_swp (F := F) hk h
  have cL : ∀ u ∈ dy, Cvr (dual K) Side.left.θ ((criticalPair K).unsigned K) (lE K b q L R i h) (q i) (-g) (rays F (-π / 2) h u) u := fun u hu => by
    obtain ⟨a, rfl⟩ := hdy hu
    have h3 := cov .left a
    have h4 : ray F Side.left.θ (q a) (swp (dual K) h) = rays F (-π / 2) h (q a) := by rw [θ_left]; exact congrFun r1 (q a)
    rwa [h4] at h3
  have cR : ∀ u ∈ dy, Cvr (dual K) Side.right.θ ((criticalPair K).unsigned K) (lE K b q L R i h) (q i) (-g) (rays F (π / 2) h u) u := fun u hu => by
    obtain ⟨a, rfl⟩ := hdy hu
    have h3 := cov .right a
    have h4 : ray F Side.right.θ (q a) (swp (dual K) h) = rays F (π / 2) h (q a) := by rw [θ_right]; exact congrFun r2 (q a)
    rwa [h4] at h3
  have S := f.tw
  have hr : Rsp (Bb (lE K b q L R i h) (lp K G b q L R i m h) (q i) (q m) ((cB K G b q L R i h).byLabel (lb (lE K b q L R i h) (q i) (q m))))
      (al K G b q L R i m h) (((cB K G b q L R i h).byLabel (lb (lE K b q L R i h) (q i) (q m))).endImage .left)
      (((cB K G b q L R i h).byLabel (lb (lE K b q L R i h) (q i) (q m))).endImage .right) (i0 L R i m h) (Wn K G b q L R i m h).1 (Wn K G b q L R i m h).2 := f.mkd.rsp
  have h1 := f.rdy.idx i
  have h2 := f.rdy.idx' m
  have h3 := f.rdy.fR m
  have h4 := f.rdy.fL m
  have key := Tw.color (K := K) (g := g) (zs := zs) (e := rays F (-π / 2) h) (e' := rays F (π / 2) h) S f.rdy.W f.rdy.W' hdy h1 h2 h3 h4 cL cR hz hr s
  unfold AA
  exact key

theorem le_bas {b i : ℕ} {h h' : PlaneField} (e : bas (dual K) (q b) q L R i h' = bas (dual K) (q b) q L R i h) : lE K b q L R i h' = lE K b q L R i h := by
  rw [← dk_bas, ← dk_bas, e]

/-- The colors for a plane field with the same disk. -/
theorem Fct.color' {b i m : ℕ} {h h' : PlaneField} (f : Fct K G F b q L R i m h') (hk : flowing (dual K)) (hdy : dy ⊆ range q) {g : HField}
    (el : lE K b q L R i h' = lE K b q L R i h)
    (cov : ∀ s : Side, ∀ a, Cvr (dual K) s.θ ((criticalPair K).unsigned K) (lE K b q L R i h) (q i) (-g) (ray F s.θ (q a) (swp (dual K) h')) (q a))
    {zs : SeedList} (hz : Labs (lE K b q L R i h) (q i) zs) (s : Side) : (AA K G b q L R i m h').colorOn K (Wn K G b q L R i m h').1 g zs s := by
  rw [← el] at cov hz
  exact f.color hk hdy cov hz s

namespace Env
variable (E : Env K G F q L R)
include E

theorem fct_ae (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m, Fct K G F b q L R i m h := by
  filter_upwards [(E.mark_rr b i m).2, E.pe_tw b i m, E.pe_ae.2 (E.rdy_ae.mono fun _ h _ => h), E.pe_mem b i m] with h h1 h2 h3 h4
  exact ⟨h4, h1, h2.2, h3⟩

/-- The facts and the coverings in the slices. -/
theorem fct_slice (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m, ∀ᵐ g ∂JJ K, ∃ h',
    bas (dual K) (q b) q L R i h' = bas (dual K) (q b) q L R i h ∧ gG K b q L R i h' = g ∧ Fct K G F b q L R i m h' :=
  E.slice_ae b i m (p := fun y g => ∃ h', bas (dual K) (q b) q L R i h' = y ∧ gG K b q L R i h' = g ∧ Fct K G F b q L R i m h')
    ((E.fct_ae b i m).mono fun h h0 => ⟨h, rfl, rfl, h0⟩)

theorem cvr_slice (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m, ∀ᵐ g ∂JJ K, ∀ h', Rdy F q L R h' → lE K b q L R i h' = lE K b q L R i h → gG K b q L R i h' = g →
    ∀ s : Side, ∀ a, Cvr (dual K) s.θ ((criticalPair K).unsigned K) (lE K b q L R i h) (q i) (-g) (ray F s.θ (q a) (swp (dual K) h')) (q a) := by
  refine (E.fct_ae b i m).mono fun h hf => E.cvr_ae hf.tw.val (fun w hw v hv e => hf.tw.prj_inj hw hv (congrArg (· + q i) e)) b i

/-- **The colors in the slices.** -/
theorem col_slice (hdy : dy ⊆ range q) (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m, ∀ᵐ g ∂JJ K, ∃ h',
    bas (dual K) (q b) q L R i h' = bas (dual K) (q b) q L R i h ∧ gG K b q L R i h' = g ∧ Fct K G F b q L R i m h' ∧
      ∀ zs, Labs (lE K b q L R i h) (q i) zs → ∀ s, (AA K G b q L R i m h').colorOn K (Wn K G b q L R i m h').1 g zs s := by
  refine ((E.fct_slice b i m).and (E.cvr_slice b i m)).mono fun h h2 => (h2.1.and h2.2).mono fun g h3 => ?_
  obtain ⟨⟨h', e1, e2, f⟩, hc⟩ := h3
  have hc' := hc h' f.rdy (le_bas e1) e2
  have key := fun zs hz s => f.color' (zs := zs) E.flow hdy (le_bas e1) hc' hz s
  exact ⟨h', e1, e2, f, key⟩

omit E in
/-- The piece in the slice. -/
theorem _root_.IGBlueprint.Lib.N48_2Fin.aa_slice {b i m : ℕ} {h h' : PlaneField} {g : HField}
    (e1 : bas (dual K) (q b) q L R i h' = bas (dual K) (q b) q L R i h) (e2 : gG K b q L R i h' = g) :
    AA K G b q L R i m h' = Ap K G (lm K b q i m (bas (dual K) (q b) q L R i h)) g :=
  (aa_ap b i m h').trans (congrArg₂ (fun y g => Ap K G (lm K b q i m y) g) e1 e2)

end Env
end IGBlueprint.Lib.N48_2Fin
