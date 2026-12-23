import IGBlueprint.Lib.S2_N11_4Repaired
import IGBlueprint.Labels
import IGBlueprint.BoxData
import IGBlueprint.Lib.N11_3FinGeo
import IGBlueprint.Lib.N11_4CupShield
import IGBlueprint.Lib.N14_2Slit

/-!
# Node 11.4: what a label must carry besides `valid` and `covers`

`LabelBox` (S1, S2): the box of a label is the box of a `BoxData`, and the crossing of every curve
that uses the label lies in its compact set. `Separated` (S3): for every declared triple the boxes and
tubes of a middle label and of a walk label, and of the two walk labels, keep apart. Nothing is asked
of the two middle labels against each other (IG.tex 5700–5705).

All three are conditions on the labels only. None is a bound at a single curve.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

/-! ### S1 and S2 -/

/-- S1 and S2 for one label at the end `e`, with one `N` and `H` for the whole scheme. -/
structure LabelBox (A : ArcLabel) (e : End) (N : ℕ) (H : ℝ) (F : BoxData) : Prop where
  box : F.box = A.B
  side : F.endAt = e
  outer : F.outer = A.broad
  -- members of `F.K` need not meet `v` and `w` only at their ends: that is not closed under limits
  valid : N11_4R.boxValid F N H
  launch : F.fixed.launch ∈ F.box.F '' {z ∈ EndBox.frame | 2 < z.re}
  crossing : ∀ c, halfChord c → c.Simple → A.uses e false c → F.box.crossing (e.outward c) ∈ F.K

/-- The first passage through `w` of what follows the last `v` is the crossing. -/
theorem through_fromV {E : EndBox} (hE : E.valid) (z : Curve) :
    (E.fromV z).through E.w = E.crossing z := by
  have hz := N11_3Fin.run_cont z
  obtain ⟨T, σ, c, hTw, -⟩ := N11_3Fin.exists_cut hE z
  have hσ : σ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hf : E.fromV z = N11_3Fin.seg z.run σ 1 := by
    unfold EndBox.fromV
    rw [c.toV]
    have h := N11_3Fin.seg_after (F := z.run) hz N11_3Fin.I0 N11_3Fin.I1 hσ
    rw [← N11_3Fin.seg_run z, show (0 : ℝ) + (1 - 0) * σ = σ by ring] at h
    exact h
  obtain ⟨x, hx, h1, h2, h3⟩ :=
    N11_3Fin.seg_through hz hσ N11_3Fin.I1 (N11_3Fin.w_closed hE)
  rw [hf, h3, c.cross]
  congr 1
  have mul : σ + (1 - σ) * x ≤ T := by
    by_contra k
    rw [not_le] at k
    have T1 : T < 1 := k.trans_le (N11_3Fin.mid_mem hσ N11_3Fin.I1 hx).2
    have σ1 : 0 < 1 - σ := by linarith [c.σ_mem.2]
    set y := (T - σ) / (1 - σ) with hy
    have e : σ + (1 - σ) * y = T := by rw [hy, mul_div_cancel₀ _ σ1.ne']; ring
    have yI : y ∈ unitInterval :=
      ⟨div_nonneg (by linarith [c.σ_mem.2]) σ1.le, (div_le_one σ1).2 (by linarith)⟩
    have yx : y < x := by
      rw [hy, div_lt_iff₀ σ1]
      nlinarith
    exact h1 y yI yx (e ▸ hTw T1)
  refine le_antisymm mul (not_lt.1 fun k => ?_)
  have x1 : x < 1 := by
    refine lt_of_le_of_ne hx.2 fun h => ?_
    rw [h, mul_one, add_sub_cancel] at k
    exact absurd c.T_mem.2 (not_le.2 k)
  exact c.w_off _ (N11_3Fin.mid_mem hσ N11_3Fin.I1 hx) k (h2 x1)

/-- S2 holds for a label whose arc test keeps the first passage through `w` in `K`. -/
theorem crossing_of_check {A : ArcLabel} {e : End} {K : Set Curve} (hB : A.B.valid)
    (h : ∀ x ∈ A.checkArc, x.through A.B.w ∈ K) (c : Curve) (hc : A.uses e false c) :
    A.B.crossing (e.outward c) ∈ K := by
  have := h _ hc.2.1
  rwa [through_fromV hB] at this

/-! ### S3 -/

/-- The box of a label, moved by the offset `t` towards the end `e`. -/
def boxAt (e : End) (t : ℝ) (B : EndBox) : Set Sph := dilation (Real.exp (e.sign * t)) '' B.area

/-- The patches of a tube, moved likewise. -/
def tubeAt (e : End) (t : ℝ) (T : Tube) : Set Sph :=
  ⋃ k ∈ Iio T.n, dilation (Real.exp (e.sign * t)) '' T.patch k

/-- Two labels at offsets `s`, `t`: the boxes are disjoint, and each closed tube misses the other box. -/
structure Apart (e : End) (s t : ℝ) (X Y : ArcLabel) : Prop where
  boxes : Disjoint (boxAt e s X.B) (boxAt e t Y.B)
  left : Disjoint (closure (tubeAt e s X.broad)) (boxAt e t Y.B)
  right : Disjoint (boxAt e s X.B) (closure (tubeAt e t Y.broad))

/-- S3, for every triple that `fits` declares. -/
def Separated (A : Labels) (p : Profile) (e : End) (L : ℝ) : Prop :=
  ∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
    Apart e (a * L) ((max a b : ℕ) * L) (A.mid i) (A.edge h s) ∧
    Apart e (b * L) ((max a b : ℕ) * L) (A.mid j) (A.edge h s) ∧
    ∀ s', s' ≠ s → e.wallValue (p.wall s') ≠ 0 →
      Apart e ((max a b : ℕ) * L) ((max a b : ℕ) * L) (A.edge h s) (A.edge h s')

/-- S1 to S3 for the labels at one end. -/
structure Boxed (A : Labels) (p : Profile) (e : End) (L : ℝ) (N : ℕ) (H : ℝ) : Prop where
  mid : ∀ i, ∃ F, LabelBox (A.mid i) e N H F
  edge : ∀ j s, e.wallValue (p.wall s) ≠ 0 → ∃ F, LabelBox (A.edge j s) e N H F
  apart : Separated A p e L

/-! ### An example

The middle label sits on the cup box. The walk labels sit on the cup box scaled by `3` and `9`, and
are declared at equal offsets only: the tube of the cup box is one disc, which reaches every deeper
level. S1 and S2 are shown for the middle label, S3 for the scheme; S1 of the walk labels is not
shown here, and no curve that uses a label is exhibited. -/

/-- The label on the cup box. -/
def cupLabel (η : ℝ) (K : Set Curve) : ArcLabel :=
  ⟨(cupData η K).box, {x | x.through (cupData η K).box.w ∈ K}, (cupData η K).outer,
    (cupData η K).outer⟩

theorem cupLabel_box {η : ℝ} (he : Eta η) {K : Set Curve} (hKc : compactCurves K)
    (hK : ∀ c ∈ K, (cupData η K).box.across c) :
    LabelBox (cupLabel η K) .bottom 1 1 (cupData η K) := by
  have hv := N11_4R.boxValid_of (cupData_valid he hKc hK (N := 1) le_rfl (H := 1) le_rfl).1
  refine ⟨rfl, rfl, rfl, hv, ?_, fun c _ _ hc => ?_⟩
  · rw [show (cupData η K).fixed = fixedStage from rfl, fixed_launch]
    refine ⟨4, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
    have e : boxF η 4 = Complex.I := by rw [boxF, sub_self, mul_zero, add_zero, mul_one]
    exact congrArg pt e
  · exact crossing_of_check (A := cupLabel η K) (e := .bottom) (K := K) hv.1 (fun _ hx => hx) c hc

/-- A walk label on the cup box scaled by `m`, with one disc as its tube. -/
def walkLabel (η m : ℝ) : ArcLabel :=
  ⟨⟨fun z => pt (m * boxF η z)⟩, ∅,
    ⟨1, fun _ => pt '' Metric.ball ((m : ℂ) * Complex.I) (m / 3)⟩, ⟨1, fun _ => ∅⟩⟩

def exLabels (η : ℝ) (K : Set Curve) : Labels where
  m := 1
  w := 1
  mid _ := cupLabel η K
  edge _ s := walkLabel η (if s = .left then 3 else 9)
  fits _ _ _ a b := a = b

/-- Points of the plane whose norm lies in `S`. -/
def shell (S : Set ℝ) : Set Sph := pt '' {w : ℂ | ‖w‖ ∈ S}

theorem shell_disj {S T : Set ℝ} (h : Disjoint S T) : Disjoint (shell S) (shell T) := by
  refine disjoint_image_of_injective pt_inj (disjoint_left.2 fun w hS hT => ?_)
  exact disjoint_left.1 h hS hT

theorem boxF_norm {η : ℝ} (he : Eta η) {z : ℂ} (hz : z ∈ EndBox.frame) :
    3 / 5 ≤ ‖boxF η z‖ ∧ ‖boxF η z‖ ≤ 5 / 4 := by
  have h1 := he.pos
  have h2 : η ≤ 1 / 20 := by
    have := he.le
    linarith
  obtain ⟨⟨r1, r2⟩, i1⟩ := hz
  have i2 := abs_le.1 i1
  have e : boxF η z = (-(η * z.im) : ℝ) + (1 + η * (z.re - 4) : ℝ) * Complex.I := boxF_eq η z
  have him : (boxF η z).im = 1 + η * (z.re - 4) := by rw [e]; simp
  have hre : (boxF η z).re = -(η * z.im) := by rw [e]; simp
  constructor
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [him]
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [him, hre]
    have a : |-(η * z.im)| ≤ 1 / 5 := by
      rw [abs_neg, abs_mul, abs_of_pos h1]
      nlinarith [abs_nonneg z.im]
    have b : |1 + η * (z.re - 4)| ≤ 1 + 1 / 20 := by
      rw [abs_le]
      constructor <;> nlinarith
    linarith

theorem apart_same {e : End} {t : ℝ} {X Y : ArcLabel}
    (h1 : Disjoint X.B.area Y.B.area)
    (h2 : Disjoint (closure (⋃ k ∈ Iio X.broad.n, X.broad.patch k)) Y.B.area)
    (h3 : Disjoint X.B.area (closure (⋃ k ∈ Iio Y.broad.n, Y.broad.patch k))) :
    Apart e t t X Y := by
  set r := Real.exp (e.sign * t) with hr
  have r0 : 0 < r := Real.exp_pos _
  have f : dilation r = ⇑(N14_2.dilationHomeo r0) := rfl
  have tube : ∀ T : Tube, closure (tubeAt e t T) =
      dilation r '' closure (⋃ k ∈ Iio T.n, T.patch k) := fun T => by
    unfold tubeAt
    rw [← hr, f, Homeomorph.image_closure, image_iUnion₂]
  have d : ∀ {U V : Set Sph}, Disjoint U V → Disjoint (dilation r '' U) (dilation r '' V) :=
    fun h => disjoint_image_of_injective (by rw [f]; exact (N14_2.dilationHomeo r0).injective) h
  refine ⟨d h1, ?_, ?_⟩
  · rw [tube]
    exact d h2
  · rw [tube]
    exact d h3

theorem cup_area {η : ℝ} (he : Eta η) (K : Set Curve) :
    (cupData η K).box.area ⊆ shell (Icc (3 / 5) (5 / 4)) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨boxF η z, boxF_norm he hz, rfl⟩

theorem walk_area {η m : ℝ} (he : Eta η) (hm : 0 < m) :
    (walkLabel η m).B.area ⊆ shell (Icc (m * (3 / 5)) (m * (5 / 4))) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨m * boxF η z, ?_, rfl⟩
  have := boxF_norm he hz
  rw [mem_setOf_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
  exact ⟨mul_le_mul_of_nonneg_left this.1 hm.le, mul_le_mul_of_nonneg_left this.2 hm.le⟩

theorem closure_shell {S : Set Sph} {V : Set ℂ} {I : Set ℝ} (hV : IsCompact V)
    (hS : S ⊆ pt '' V) (hI : ∀ w ∈ V, ‖w‖ ∈ I) : closure S ⊆ shell I :=
  (closure_minimal hS (hV.image pt_cont).isClosed).trans (image_mono hI)

theorem cup_tube {η : ℝ} (he : Eta η) (K : Set Curve) :
    closure (⋃ k ∈ Iio (cupLabel η K).broad.n, (cupLabel η K).broad.patch k) ⊆
      shell (Iic (1 - 18 / 5 * η)) := by
  refine closure_shell (isCompact_closedBall (0 : ℂ) (1 - 18 / 5 * η)) ?_
    (fun w hw => mem_closedBall_zero_iff.1 hw)
  refine iUnion₂_subset fun _ _ => image_mono fun w hw => ?_
  exact mem_closedBall_zero_iff.2 (le_of_lt hw)

theorem walk_tube (η : ℝ) {m : ℝ} (hm : 0 < m) :
    closure (⋃ k ∈ Iio (walkLabel η m).broad.n, (walkLabel η m).broad.patch k) ⊆
      shell (Icc (m * (2 / 3)) (m * (4 / 3))) := by
  refine closure_shell (isCompact_closedBall ((m : ℂ) * Complex.I) (m / 3))
    (iUnion₂_subset fun _ _ => image_mono Metric.ball_subset_closedBall) fun w hw => ?_
  rw [mem_closedBall_iff_norm] at hw
  have n : ‖(m : ℂ) * Complex.I‖ = m := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
  have a := norm_sub_norm_le w ((m : ℂ) * Complex.I)
  have b := norm_sub_norm_le ((m : ℂ) * Complex.I) w
  rw [norm_sub_rev] at b
  rw [n] at a b
  constructor <;> linarith

/-- **S1 and S2 on the middle label, S3 on the scheme**, for one `fits` that is not empty. -/
theorem example_labels {η : ℝ} (he : Eta η) {K : Set Curve} (hKc : compactCurves K)
    (hK : ∀ c ∈ K, (cupData η K).box.across c) (p : Profile) (L : ℝ) :
    (∀ i, ∃ F, LabelBox ((exLabels η K).mid i) .bottom 1 1 F) ∧
      Separated (exLabels η K) p .bottom L ∧
      (exLabels η K).fits ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ 0 0 := by
  refine ⟨fun _ => ⟨_, cupLabel_box he hKc hK⟩, ?_, rfl⟩
  intro i h j a b hab s _
  change a = b at hab
  subst hab
  have small : 0 < 1 - 18 / 5 * η ∧ 1 - 18 / 5 * η < 1 := by
    have := he.pos
    have := he.le
    exact ⟨by linarith, by linarith⟩
  have three : ∀ s : Side, (if s = .left then (3 : ℝ) else 9) = 3 ∨
      (if s = .left then (3 : ℝ) else 9) = 9 := fun s => by cases s <;> simp
  have midwalk : ∀ m : ℝ, m = 3 ∨ m = 9 → ∀ t,
      Apart .bottom t t (cupLabel η K) (walkLabel η m) := by
    intro m hm t
    have m0 : 0 < m := by rcases hm with rfl | rfl <;> norm_num
    refine apart_same ?_ ?_ ?_
    · refine (shell_disj ?_).mono (cup_area he K) (walk_area he m0)
      refine disjoint_left.2 fun x h1 h2 => ?_
      rcases hm with rfl | rfl <;> linarith [h1.2, h2.1]
    · refine (shell_disj ?_).mono (cup_tube he K) (walk_area he m0)
      refine disjoint_left.2 fun x h1 h2 => ?_
      rw [mem_Iic] at h1
      rcases hm with rfl | rfl <;> linarith [small.2, h2.1]
    · refine (shell_disj ?_).mono (cup_area he K) (walk_tube η m0)
      refine disjoint_left.2 fun x h1 h2 => ?_
      rcases hm with rfl | rfl <;> linarith [h1.2, h2.1]
  have walks : ∀ m n : ℝ, m = 3 ∧ n = 9 ∨ m = 9 ∧ n = 3 → ∀ t,
      Apart .bottom t t (walkLabel η m) (walkLabel η n) := by
    intro m n h t
    have m0 : 0 < m := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    have n0 : 0 < n := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    refine apart_same ?_ ?_ ?_
    · refine (shell_disj ?_).mono (walk_area he m0) (walk_area he n0)
      refine disjoint_left.2 fun x h1 h2 => ?_
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · refine (shell_disj ?_).mono (walk_tube η m0) (walk_area he n0)
      refine disjoint_left.2 fun x h1 h2 => ?_
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · refine (shell_disj ?_).mono (walk_area he m0) (walk_tube η n0)
      refine disjoint_left.2 fun x h1 h2 => ?_
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [max_self]
  refine ⟨midwalk _ (three s) _, midwalk _ (three s) _, fun s' hs _ => walks _ _ ?_ _⟩
  cases s <;> cases s' <;> simp at hs ⊢

end IGBlueprint.Lib.N11_4
