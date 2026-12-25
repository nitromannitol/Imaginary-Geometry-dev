import IGBlueprint.Lib.PrintedP8bTop
import IGBlueprint.Lib.N29_11FinContact
import IGBlueprint.Lib.N31_6FinArm
import IGBlueprint.Lib.N29_1ChartOrientation

/-!
The interaction rule for `A = 0`: after a bounce two plane rays never cross.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedIV.Zero

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.PrintedIV.Top
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-! ### Height differences -/

theorem window_eq {k D : ℝ} {e : Side} {n m : ℤ} (hχ : 0 < chi k)
    (h : e.sign * (D + n * period k) ∈ Ioo 0 (π * chi k))
    (h' : e.sign * (D + m * period k) ∈ Ioo (-π * chi k) 0) : False := by
  have hP : 0 < π * chi k := mul_pos Real.pi_pos hχ
  have d : e.sign * (D + m * period k) - e.sign * (D + n * period k) =
      (π * chi k) * (2 * (e.sign * (m - n))) := by unfold period; ring
  have h1 : (π * chi k) * (-2) < (π * chi k) * (2 * (e.sign * (m - n))) := by
    rw [← d]; linarith [h.2, h'.1]
  have h2 : (π * chi k) * (2 * (e.sign * (m - n))) < (π * chi k) * 0 := by
    rw [← d]; linarith [h.1, h'.2]
  have h3 := lt_of_mul_lt_mul_left h1 hP.le
  have h4 := lt_of_mul_lt_mul_left h2 hP.le
  cases e <;> simp only [Side.sign] at h3 h4
  · have a : (n : ℝ) < m := by linarith
    have b : (m : ℝ) < n + 1 := by linarith
    have a' : n < m := by exact_mod_cast a
    have b' : m < n + 1 := by exact_mod_cast b
    omega
  · have a : (m : ℝ) < n := by linarith
    have b : (n : ℝ) < m + 1 := by linarith
    have a' : m < n := by exact_mod_cast a
    have b' : n < m + 1 := by exact_mod_cast b
    omega

theorem not_dir {k D : ℝ} {e : Side} {n : ℤ} (hχ : 0 < chi k)
    (h : e.sign * (D + n * period k) ∈ Ioo 0 (π * chi k)) : ¬ Dir k D e :=
  fun ⟨_, hm⟩ => window_eq hχ h hm

theorem not_dir_opp {k D : ℝ} {e : Side} {n : ℤ} (hχ : 0 < chi k)
    (h : e.sign * (D + n * period k) ∈ Ioo 0 (π * chi k)) : ¬ Dir k (D + π * chi k) e.opp := by
  rintro ⟨m, hm⟩
  have hP : 0 < π * chi k := mul_pos Real.pi_pos hχ
  have hs : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
  rw [hs] at hm
  have d : -(-e.sign * (D + π * chi k + m * period k)) - e.sign * (D + n * period k) =
      (π * chi k) * (e.sign * (1 + 2 * (m - n))) := by unfold period; ring
  have h1 : (π * chi k) * (-1) < (π * chi k) * (e.sign * (1 + 2 * (m - n))) := by
    rw [← d]; linarith [h.2, hm.2]
  have h2 : (π * chi k) * (e.sign * (1 + 2 * (m - n))) < (π * chi k) * 1 := by
    rw [← d]; linarith [h.1, hm.1]
  have h3 := lt_of_mul_lt_mul_left h1 hP.le
  have h4 := lt_of_mul_lt_mul_left h2 hP.le
  have key : ¬ (-1 < (1 : ℝ) + 2 * (m - n) ∧ (1 : ℝ) + 2 * (m - n) < 1) := by
    rintro ⟨a, b⟩
    have a' : (-1 : ℤ) < 1 + 2 * (m - n) := by exact_mod_cast a
    have b' : (1 : ℤ) + 2 * (m - n) < 1 := by exact_mod_cast b
    omega
  refine key ?_
  cases e <;> simp only [Side.sign] at h3 h4
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-! ### The plane statement -/

theorem tr_line_eq (e : PlaneRay) (i n : ℤ) : tr n (line e i) = line e (i + n) := by
  funext t; simp only [tr, line, deck]; push_cast; ring

/-- Two rays of one field which meet with the second on one side of the first, at a height
difference in `(0, πχ)`, do not cross at later times of the second. -/
theorem plane_stays {k D : ℝ} (hχ : 0 < chi k) {e₁ e₁' e₂ : PlaneRay} {w₁ w₂ : ℂ}
    (he₁ : Nice e₁) (he₁' : Nice e₁')
    (inj : Function.Injective (pos e₁ w₁))
    (disj : ∀ a c, pos e₁ w₁ a ≠ pos e₁' w₁ c)
    (hne : ∀ c, pos e₂ w₂ c ≠ w₁) (hR₂ : Ridge (pos e₂ w₂) w₂)
    (nr : ∀ s t, pos e₁ w₁ s = pos e₂ w₂ t → NR k D (pos e₁ w₁) (pos e₂ w₂) s t)
    (nr' : ∀ s t, pos e₁' w₁ s = pos e₂ w₂ t →
      NR k (D + π * chi k) (pos e₁' w₁) (pos e₂ w₂) s t)
    {e : Side} {n : ℤ} (hD : e.sign * (D + n * period k) ∈ Ioo 0 (π * chi k))
    {a c : ℝ} (hac : pos e₁ w₁ a = pos e₂ w₂ c) {f : Flattening}
    (hf : f.straight (pass (pos e₁ w₁)) a)
    (hon : ∀ᶠ r in 𝓝 c, 0 ≤ f.height e (pass (pos e₂ w₂)) r)
    :
    (∀ a' c' : ℝ, c < c' → pos e₁ w₁ a' = pos e₂ w₂ c' → ∀ (e' : Side) (f' : Flattening),
      f'.straight (pass (pos e₁ w₁)) a' → ¬ f'.switched e' (pass (pos e₂ w₂)) c') ∧
      ∀ (e' : Side) (f' : Flattening), f'.straight (pass (pos e₁ w₁)) a →
        ¬ f'.switched e' (pass (pos e₂ w₂)) c := by
  obtain ⟨b, hb, hbx⟩ := exists_log hR₂.cont hne
  have nr1 := noRun_of_nr he₁ hR₂ nr
  have nr1' := noRun_of_nr he₁' hR₂ nr'
  have hA0 := prj_line he₁ 0 w₁
  have hbat : ∀ r, Complex.exp (b r) + w₁ = pos e₂ w₂ r := fun r => congrFun hbx r
  obtain ⟨i, hi⟩ := exists_deck (M := line e₁) (line_deck e₁) (b := b) (z := w₁)
    (s := a) (t := c) (by rw [hA0, hac, ← hbx])
  set A := line e₁ i with hAdef
  have hA : ProperLine A := properLine he₁ i
  have hAp : prj w₁ A = pos e₁ w₁ := prj_line he₁ i w₁
  have htr : ∀ m, prj w₁ (tr m A) = pos e₁ w₁ := fun m => by
    rw [hAdef, tr_line_eq]; exact prj_line he₁ _ _
  have htr' : ∀ j, prj w₁ (tr j (line e₁' 0)) = pos e₁' w₁ := fun j => by
    rw [tr_line_eq]; exact prj_line he₁' _ _
  have hR : ProperLine (line e₁' 0) := properLine he₁' 0
  have hpr : ∀ (M : ℝ → ℂ) (s r : ℝ), M s = b r → prj w₁ M s = pos e₂ w₂ r := fun M s r h => by
    rw [← hbx]; exact prj_eq h
  -- the two directions of crossing are excluded
  have key : ∀ (m : ℤ) (s r : ℝ), tr m A s = b r → ∀ F : Flattening,
      F.straight (pass (pos e₁ w₁)) s →
        ¬ Switches b (sd1 (tr m A) e) (sd1 (tr m A) e.opp) r := by
    intro m s r h F hF hsw
    have hpos : pos e₁ w₁ s = pos e₂ w₂ r := by rw [← htr m]; exact hpr _ _ _ h
    have h1 := (switched_iff (tr_line hA m) hb (z := w₁) h (F := F) (by rw [htr]; exact hF) e).2 hsw
    rw [hbx] at h1
    exact not_dir hχ hD ((nr s r hpos).dir e F hF h1)
  have hcr : ∀ u, b u ∈ range A → ¬ Switches b (sd1 A e) (sd1 A e.opp) u := by
    rintro r ⟨s, hs⟩
    obtain ⟨F, hF⟩ := Lib.N28_4Fin.exists_flat (locArc_line hA w₁ s)
    rw [hAp] at hF
    have := key 0 s r (by rw [tr_zero]; exact hs) F hF
    rwa [tr_zero] at this
  have hcrR : ∀ (j : ℤ) (u), b u ∈ range (tr j (line e₁' 0)) →
      ¬ Switches b (sd1 (tr j (line e₁' 0)) e.opp) (sd1 (tr j (line e₁' 0)) e) u := by
    rintro j r ⟨s, hs⟩ hsw
    have hRj := tr_line hR j
    obtain ⟨F, hF⟩ := Lib.N28_4Fin.exists_flat (locArc_line hRj w₁ s)
    have hopp : e.opp.opp = e := by cases e <;> rfl
    have h1 := (switched_iff hRj hb (z := w₁) hs (F := F) hF e.opp).2 (by rwa [hopp])
    rw [htr'] at hF
    rw [hbx] at h1
    have hpos : pos e₁' w₁ s = pos e₂ w₂ r := by rw [← htr' j]; exact hpr _ _ _ hs
    exact not_dir_opp hχ hD ((nr' s r hpos).dir e.opp F hF h1)
  have hAA : ∀ m : ℤ, m ≠ 0 → Disjoint (range A) (range (tr m A)) := by
    intro m hm
    rw [Set.disjoint_left]
    rintro q ⟨s, rfl⟩ ⟨r, hr⟩
    have h1 : pos e₁ w₁ r = pos e₁ w₁ s := by
      have := prj_eq (z := w₁) (f := tr m A) (b := A) hr
      rwa [htr, hAp] at this
    rw [inj h1] at hr
    have h2 : A s + fullTurn * m * Complex.I = A s + 0 := by rw [add_zero]; exact hr
    have h3 := add_left_cancel h2
    have h4 : (fullTurn : ℂ) ≠ 0 := by
      exact_mod_cast (show fullTurn ≠ 0 by unfold fullTurn; positivity)
    simp [h4, Complex.I_ne_zero, hm] at h3
  have hAR : ∀ m : ℤ, Disjoint (range (line e₁' 0)) (range (tr m A)) := by
    intro m
    rw [Set.disjoint_left]
    rintro q ⟨s, rfl⟩ ⟨r, hr⟩
    have := prj_eq (z := w₁) (f := tr m A) (b := line e₁' 0) hr
    rw [htr, prj_line he₁'] at this
    exact disj _ _ this
  have harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range A := fun u v huv =>
    nr1 b hb hbx i u v huv
  have harcR : ∀ (j : ℤ) (u v), u < v → ¬ b '' Icc u v ⊆ range (tr j (line e₁' 0)) :=
    fun j u v huv => by
      rw [tr_line_eq]; exact nr1' b hb hbx _ u v huv
  have ht : b c ∈ range A := ⟨a, hi⟩
  have hon' : ∀ᶠ r in 𝓝 c, b r ∈ closure (sd1 A e) := by
    have hfa : f.straight (pass (prj w₁ A)) a := by rw [hAp]; exact hf
    obtain ⟨W, hW, hside⟩ := IGBlueprint.Lib.N29_1.oriented_projected_sides
      (a := (⟨univ, A, fun _ _ => 0, 0⟩ : Passage)) (z := w₁) hA hfa
    have hn : ∀ᶠ r in 𝓝 c, b r ∈ W := hb.continuousAt.preimage_mem_nhds (hi ▸ hW)
    filter_upwards [hn, hon] with r hr h0
    have hopp : ¬ 0 < f.height e.opp (pass (pos e₂ w₂)) r := by
      have : f.height e.opp (pass (pos e₂ w₂)) r = -f.height e (pass (pos e₂ w₂)) r := by
        unfold Flattening.height; cases e <;> simp [Side.opp, Side.sign]
      rw [this]; linarith
    have hnot : b r ∉ sd1 A e.opp := fun hm => by
      refine hopp ?_
      rw [← hbx, IGBlueprint.Lib.N27_3Fin.height_pos_iff]
      cases e
      · exact (hside _ hr).2.2 hm
      · exact (hside _ hr).1.2 hm
    obtain ⟨-, -, -, hcov, -, -, -, -, hfr⟩ := hA.sides'
    by_cases hrg : b r ∈ range A
    · cases e
      · exact (hfr hrg).1
      · exact (hfr hrg).2
    · have hm : b r ∈ upSet A ∪ downSet A := by rw [hcov]; exact hrg
      refine subset_closure ?_
      cases e
      · exact hm.resolve_right hnot
      · exact hm.resolve_left hnot
  refine ⟨fun a' c' hcc hac' e' f' hf' hsw => ?_, fun e' f' hf' hsw => ?_⟩
  swap
  · have h1 := (switched_iff hA hb (z := w₁) hi (F := f') (by rw [hAp]; exact hf') e').1
      (by rw [hbx]; exact hsw)
    have h2 := (switched_iff hA hb (z := w₁) hi (F := f) (by rw [hAp]; exact hf) e').2 h1
    rw [hbx] at h2
    have hneg : ∀ r, f.height e.opp (pass (pos e₂ w₂)) r = -f.height e (pass (pos e₂ w₂)) r :=
      fun r => by unfold Flattening.height; cases e <;> simp [Side.opp, Side.sign]
    have hno : ∀ᶠ r in 𝓝 c, ¬ 0 < f.height e.opp (pass (pos e₂ w₂)) r :=
      hon.mono fun r h0 => by rw [hneg]; linarith
    have hopp : e.opp.opp = e := by cases e <;> rfl
    rcases show e' = e ∨ e' = e.opp by cases e <;> cases e' <;> simp [Side.opp] with rfl | rfl
    · exact h2.2 (hno.filter_mono nhdsWithin_le_nhds)
    · exact h2.1 (hno.filter_mono nhdsWithin_le_nhds)
  have hbc' : prj w₁ A a' = prj w₁ b c' := by rw [hAp, hbx]; exact hac'
  obtain ⟨m, hm⟩ := exists_deck (M := fun m => tr m A) (z := w₁) (b := b)
    (fun m t => by rw [tr_zero]; rfl) (s := a') (t := c') (by rw [tr_zero]; exact hbc')
  have hsw' : f'.switched e' (pass (prj w₁ b)) c' := by rw [hbx]; exact hsw
  have h1 := (switched_iff (tr_line hA m) hb (z := w₁) hm (F := f') (by rw [htr]; exact hf')
    e').1 hsw'
  rcases show e' = e ∨ e' = e.opp by cases e <;> cases e' <;> simp [Side.opp] with rfl | rfl
  · exact key m a' c' hm f' hf' h1
  · have hopp : e.opp.opp = e := by cases e <;> rfl
    rw [hopp] at h1
    exact stays e hA hR hb hAA hAR harc harcR hcr hcrR ht hon' hcc m ⟨a', hm⟩ h1

end IGBlueprint.PrintedIV.Zero
