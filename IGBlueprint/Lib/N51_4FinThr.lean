import IGBlueprint.Lib.N57_2FinIs
import IGBlueprint.Lib.N47_2FinEdgCut

/-!
# Node 51.4: the first hit of a set by a part of a curve

`through_ofFun`: the first hit of any set `A` (it need not be closed) in an arbitrary clock. `through_head`: a curve and its first part up to a point of
`A` have the same first hit. `contact_cut`: a contact of the banks is a cut of the curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib

variable {F : ℝ → Sph} {A : Set Sph}

/-- The first time in `[0,1]`, or `1`. -/
def fst1 (F : ℝ → Sph) (A : Set Sph) : ℝ := sInf (insert 1 {t ∈ Icc (0:ℝ) 1 | F t ∈ A})

theorem fst1_set : BddBelow (insert 1 {t ∈ Icc (0:ℝ) 1 | F t ∈ A}) ∧ (insert 1 {t ∈ Icc (0:ℝ) 1 | F t ∈ A}) ⊆ Icc 0 1 := by
  have h : (insert 1 {t ∈ Icc (0:ℝ) 1 | F t ∈ A}) ⊆ Icc 0 1 := insert_subset ⟨zero_le_one, le_rfl⟩ fun t ht => ht.1
  exact ⟨⟨0, fun t ht => (h ht).1⟩, h⟩

theorem fst1_mem : fst1 F A ∈ Icc (0:ℝ) 1 :=
  ⟨le_csInf (insert_nonempty _ _) fun _ ht => (fst1_set.2 ht).1, csInf_le fst1_set.1 (mem_insert _ _)⟩

/-- **The first hit in an arbitrary clock.** -/
theorem through_ofFun (hF : ContinuousOn F (Icc 0 1)) : (Curve.ofFun F).through A = Curve.ofFun fun s => F (fst1 F A * s) := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hm := fst1_mem (F := F) (A := A)
  have h1 : (Curve.ofFun F).firstTime A = φ (fst1 F A) := by
    have e : insert 1 {t ∈ unitInterval | (Curve.ofFun F).run t ∈ A} = φ '' insert 1 {t ∈ Icc (0:ℝ) 1 | F t ∈ A} := by
      rw [image_insert_eq, hφ.one]
      congr 1
      ext t
      constructor
      · rintro ⟨ht, h⟩
        obtain ⟨u, hu, rfl⟩ := hφ.surj ht
        have h' : (Curve.ofFun F).run (φ u) ∈ A := h
        rw [hφ.run u hu] at h'
        exact ⟨u, ⟨hu, h'⟩, rfl⟩
      · rintro ⟨u, ⟨hu, h⟩, rfl⟩
        exact ⟨hφ.maps hu, by rw [hφ.run u hu]; exact h⟩
    show sInf _ = _
    rw [e]
    exact (MonotoneOn.map_csInf_of_continuousWithinAt ((hφ.cont _ hm).mono fst1_set.2) (hφ.mono.mono fst1_set.2) (insert_nonempty _ _)
      fst1_set.1).symm
  have h2 := N47_2Fin.part_of (d := Curve.ofFun F) (G := F) (σ := φ) (a := 0) (b := fst1 F A) hm.1 (hφ.cont.mono (Icc_subset_Icc_right hm.2))
    (hφ.mono.mono (Icc_subset_Icc_right hm.2)) fun t ht => hφ.run t ⟨ht.1, ht.2.trans hm.2⟩
  show (Curve.ofFun F).part 0 _ = _
  rw [h1]
  rw [hφ.zero] at h2
  rw [h2]
  congr 1; funext s; rw [zero_add, sub_zero]

theorem unit_mul {x s : ℝ} (hx : x ≤ 1) (hs : s ∈ Icc (0:ℝ) 1) : x * s ≤ 1 := by nlinarith [hs.1, hs.2]

/-- **The first part decides the first hit.** -/
theorem through_head (hF : ContinuousOn F (Icc 0 1)) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (h : F x ∈ A) :
    (Curve.ofFun fun s => F (x * s)).through A = (Curve.ofFun F).through A := by
  have hG : ContinuousOn (fun s => F (x * s)) (Icc 0 1) := hF.comp (by fun_prop) fun s hs => ⟨mul_nonneg hx.1.le hs.1, unit_mul hx.2 hs⟩
  have e : x * fst1 (fun s => F (x * s)) A = fst1 F A := by
    have h1 := fst1_mem (F := fun s => F (x * s)) (A := A)
    refine le_antisymm (le_csInf (insert_nonempty _ _) fun t ht => ?_) ?_
    · have ht' := fst1_set.2 ht
      rcases le_total t x with h2 | h2
      · have h3 : fst1 (fun s => F (x * s)) A ≤ t / x := by
          have hd : t / x ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht'.1 hx.1.le, (div_le_one hx.1).2 h2⟩
          refine csInf_le fst1_set.1 (Or.inr ⟨hd, ?_⟩)
          show F (x * (t / x)) ∈ A
          rw [mul_div_cancel₀ _ hx.1.ne']
          rcases ht with rfl | ht
          · rwa [le_antisymm hx.2 h2] at h
          · exact ht.2
        rwa [le_div_iff₀ hx.1, mul_comm] at h3
      · exact (mul_le_of_le_one_right hx.1.le h1.2).trans h2
    · have h3 : fst1 F A / x ≤ fst1 (fun s => F (x * s)) A := by
        refine le_csInf (insert_nonempty _ _) fun t ht => ?_
        rw [div_le_iff₀ hx.1, mul_comm]
        have ht' := fst1_set.2 ht
        refine csInf_le fst1_set.1 (Or.inr ⟨⟨mul_nonneg hx.1.le ht'.1, unit_mul hx.2 ht'⟩, ?_⟩)
        rcases ht with rfl | ht
        · rwa [mul_one]
        · exact ht.2
      rwa [div_le_iff₀ hx.1, mul_comm] at h3
  rw [through_ofFun hG, through_ofFun hF]
  congr 1; funext s
  rw [← e, mul_assoc]

/-- The first part of a curve. -/
theorem part_head (c : Curve) (x : ℝ) : c.part 0 x = Curve.ofFun fun s => c.run (x * s) := by
  unfold Curve.part; congr 1; funext s; rw [zero_add, sub_zero]

/-- **The same for the image of a curve.** -/
theorem through_image {c : Curve} {Φ : SphereMap} (hΦ : ContinuousOn Φ c.trace) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (h : Φ (c.run x) ∈ A) :
    ((c.part 0 x).map Φ).through A = (c.map Φ).through A := by
  have hc := N17_2Window.continuous_run c
  have h1 : ContinuousOn (Φ ∘ c.run) (Icc 0 1) := hΦ.comp hc.continuousOn fun s hs => ⟨s, hs, rfl⟩
  have h2 : ContinuousOn (fun s => Φ (c.run (x * s))) (Icc 0 1) :=
    h1.comp (by fun_prop) fun s hs => ⟨mul_nonneg hx.1.le hs.1, unit_mul hx.2 hs⟩
  rw [part_head, N62_7Fin.map_ofFun (F := fun s => c.run (x * s)) (hc.comp (continuous_const.mul continuous_id)).continuousOn h2]
  exact through_head (F := Φ ∘ c.run) h1 hx h

theorem through_part {c : Curve} {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (h : c.run x ∈ A) : (c.part 0 x).through A = c.through A := by
  conv_rhs => rw [← N62_7Fin.ofFun_run c]
  rw [part_head]
  exact through_head (N17_2Window.continuous_run c).continuousOn hx h

/-- **A contact is a cut.** -/
theorem contact_cut {Z : BankPair} {X : Curve} (hZ : Z.ordered X) {z : Sph} (hz : z ∈ Z.contacts) (h0 : X.start ≠ z) (h1 : X.finish ≠ z)
    {T : ℝ} (hT : T ∈ unitInterval) (he : X.run T = z) : N57_1Fin.Cut X.run T := by
  have hv := hZ.2.2.2.2.2.2.2.2.1 z hz
  refine ⟨⟨lt_of_le_of_ne hT.1 fun e => h0 (by rw [← he, ← e]; rfl), lt_of_le_of_ne hT.2 fun e => h1 (by rw [← he, e]; rfl)⟩,
    fun a ha b hb hab => ?_⟩
  have haI : a ∈ unitInterval := ⟨ha.1, ha.2.trans hT.2⟩
  have hbI : b ∈ unitInterval := ⟨hT.1.trans hb.1, hb.2⟩
  have e := N47_2Fin.cut_split hZ hz hT he haI hbI ha.2 hb.1 hab
  exact ⟨N17_3Fin.visit_unique hv haI hT e he, N17_3Fin.visit_unique hv hbI hT (hab.symm.trans e) he⟩

end IGBlueprint.Lib.N51_4Fin
