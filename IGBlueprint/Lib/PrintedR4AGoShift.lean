import IGBlueprint.Boundary

/-!
# Boundary data moved so that the start of the line is at zero
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint

/-- The boundary data seen from `x`. -/
def shiftSteps (b : Steps) (x : ℝ) : Steps :=
  ⟨fun y => b.value (y + x), b.changes.image fun c => c - x⟩

theorem valid_shiftSteps {b : Steps} (hb : b.valid) (x : ℝ) : (shiftSteps b x).valid := by
  intro y hy
  have h : y + x ∉ b.changes := fun h =>
    hy (Finset.mem_image.2 ⟨y + x, h, by ring⟩)
  exact (continuous_add_const x).continuousAt.eventually (hb _ h)

theorem leftLim_shift (b : ℝ → ℝ) (x y : ℝ) :
    leftLim (fun z => b (z + x)) y = leftLim b (y + x) := by
  have e : map (fun z => z + x) (𝓝[<] y) = 𝓝[<] (y + x) := by
    have h := (Homeomorph.addRight x).isEmbedding.map_nhdsWithin_eq (Iio y) y
    simpa [image_add_const_Iio] using h
  unfold leftLim limUnder
  rw [← e, map_map]
  rfl

theorem rightLim_shift (b : ℝ → ℝ) (x y : ℝ) :
    rightLim (fun z => b (z + x)) y = rightLim b (y + x) := by
  have e : map (fun z => z + x) (𝓝[>] y) = 𝓝[>] (y + x) := by
    have h := (Homeomorph.addRight x).isEmbedding.map_nhdsWithin_eq (Ioi y) y
    simpa [image_add_const_Ioi] using h
  unfold rightLim limUnder
  rw [← e, map_map]
  rfl

theorem jumpSet_shift (b : ℝ → ℝ) (J : Finset ℝ) (x : ℝ) :
    jumpSet (fun y => b (y + x)) (J.image fun c => c - x) =
      (jumpSet b J).image fun c => c - x := by
  unfold jumpSet
  rw [Finset.filter_image]
  congr 1
  refine Finset.filter_congr fun c _ => ?_
  rw [leftLim_shift, rightLim_shift, sub_add_cancel]

/-- The increasing enumeration of a moved finite set. -/
theorem orderEmb_sub {s t : Finset ℝ} {x : ℝ} (ht : t = s.image fun c => c - x)
    (hc : t.card = s.card) (j : Fin t.card) :
    t.orderEmbOfFin rfl j = s.orderEmbOfFin rfl (j.cast hc) - x := by
  have h : (fun j : Fin t.card => s.orderEmbOfFin rfl (j.cast hc) - x) =
      t.orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique rfl (fun i => ?_) fun i j hij => ?_
    · have := Finset.mem_image_of_mem (fun c => c - x)
        (s.orderEmbOfFin_mem rfl (i.cast hc))
      rwa [← ht] at this
    · exact sub_lt_sub_right ((s.orderEmbOfFin rfl).strictMono
        (show i.cast hc < j.cast hc from hij)) x
  exact (congrFun h j).symm

/-- The word of the line from `x` is the word of the line from zero of the moved data. -/
theorem word_shiftSteps (b : Steps) (k x θ : ℝ) :
    (shiftSteps b x).word k 0 θ = b.word k x θ := by
  set s := (jumpSet b.value b.changes).filter (· < x) with hs
  set s' := (jumpSet b.value b.changes).filter (x < ·) with hs'
  set t := (jumpSet (shiftSteps b x).value (shiftSteps b x).changes).filter (· < 0) with ht
  set t' := (jumpSet (shiftSteps b x).value (shiftSteps b x).changes).filter (0 < ·) with ht'
  have e : t = s.image fun c => c - x := by
    rw [ht, hs]
    show (jumpSet (fun y => b.value (y + x)) (b.changes.image fun c => c - x)).filter _ = _
    rw [jumpSet_shift, Finset.filter_image]
    congr 1
    exact Finset.filter_congr fun c _ => sub_neg
  have e' : t' = s'.image fun c => c - x := by
    rw [ht', hs']
    show (jumpSet (fun y => b.value (y + x)) (b.changes.image fun c => c - x)).filter _ = _
    rw [jumpSet_shift, Finset.filter_image]
    congr 1
    exact Finset.filter_congr fun c _ => sub_pos
  have hc : t.card = s.card := by
    rw [e]; exact Finset.card_image_of_injective _ sub_left_injective
  have hc' : t'.card = s'.card := by
    rw [e']; exact Finset.card_image_of_injective _ sub_left_injective
  have hL : leftLim (shiftSteps b x).value 0 = leftLim b.value x := by
    show leftLim (fun y => b.value (y + x)) 0 = _
    rw [leftLim_shift, zero_add]
  have hR : rightLim (shiftSteps b x).value 0 = rightLim b.value x := by
    show rightLim (fun y => b.value (y + x)) 0 = _
    rw [rightLim_shift, zero_add]
  have hLy : ∀ y, leftLim (shiftSteps b x).value (y - x) = leftLim b.value y := fun y => by
    show leftLim (fun z => b.value (z + x)) (y - x) = _
    rw [leftLim_shift, sub_add_cancel]
  have hRy : ∀ y, rightLim (shiftSteps b x).value (y - x) = rightLim b.value y := fun y => by
    show rightLim (fun z => b.value (z + x)) (y - x) = _
    rw [rightLim_shift, sub_add_cancel]
  have ofFn_eq : ∀ {n m : ℕ} (h : n = m) (F : Fin n → ℝ × ℝ) (G : Fin m → ℝ × ℝ),
      (∀ i, F i = G (i.cast h)) → List.ofFn F = List.ofFn G := by
    intro n m h F G hFG
    subst h
    exact congrArg List.ofFn (funext fun i => by simpa using hFG i)
  unfold Steps.word
  have hN : t.card + 1 = s.card + 1 := by rw [hc]
  have hN' : t'.card + 1 = s'.card + 1 := by rw [hc']
  congr 1
  · refine ofFn_eq (show flowLineNL (shiftSteps b x).value (shiftSteps b x).changes 0 =
      flowLineNL b.value b.changes x from hN) _ _ fun i => ?_
    revert i
    refine Fin.cases (motive := fun i : Fin (t.card + 1) => _) ?_ fun i => ?_
    · refine Prod.ext rfl ?_
      show -(leftLim (shiftSteps b x).value 0 + _) / _ - 1 = -(leftLim b.value x + _) / _ - 1
      rw [hL]
    · have h1 := orderEmb_sub e hc (Fin.rev i)
      have h2 : (Fin.rev i).cast hc = Fin.rev (i.cast hc) := by
        ext; simp [Fin.val_rev, hc]
      rw [h2] at h1
      refine Prod.ext ?_ ?_
      · show t.orderEmbOfFin rfl (Fin.rev i) - 0 = s.orderEmbOfFin rfl (Fin.rev (i.cast hc)) - x
        rw [h1, sub_zero]
      · show (rightLim (shiftSteps b x).value (t.orderEmbOfFin rfl (Fin.rev i)) -
            leftLim (shiftSteps b x).value (t.orderEmbOfFin rfl (Fin.rev i))) / _ =
          (rightLim b.value (s.orderEmbOfFin rfl (Fin.rev (i.cast hc))) -
            leftLim b.value (s.orderEmbOfFin rfl (Fin.rev (i.cast hc)))) / _
        rw [h1, hLy, hRy]
  · refine ofFn_eq (show flowLineNR (shiftSteps b x).value (shiftSteps b x).changes 0 =
      flowLineNR b.value b.changes x from hN') _ _ fun i => ?_
    revert i
    refine Fin.cases (motive := fun i : Fin (t'.card + 1) => _) ?_ fun i => ?_
    · refine Prod.ext rfl ?_
      show (rightLim (shiftSteps b x).value 0 + _) / _ - 1 = (rightLim b.value x + _) / _ - 1
      rw [hR]
    · have h1 := orderEmb_sub e' hc' i
      refine Prod.ext ?_ ?_
      · show t'.orderEmbOfFin rfl i - 0 = s'.orderEmbOfFin rfl (i.cast hc') - x
        rw [h1, sub_zero]
      · show (rightLim (shiftSteps b x).value (t'.orderEmbOfFin rfl i) -
            leftLim (shiftSteps b x).value (t'.orderEmbOfFin rfl i)) / _ =
          (rightLim b.value (s'.orderEmbOfFin rfl (i.cast hc')) -
            leftLim b.value (s'.orderEmbOfFin rfl (i.cast hc'))) / _
        rw [h1, hLy, hRy]

end IGBlueprint.PrintedIV.R4A
