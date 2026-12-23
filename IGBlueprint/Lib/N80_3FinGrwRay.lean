import IGBlueprint.Lib.N80_3FinColPts
import IGBlueprint.Lib.N79_1DrivenPrefix
import IGBlueprint.Lib.N27_1StoppedRead
import IGBlueprint.Lib.N80_3FinClkInn

/-!
# Node 80.3, `GrowStep`: the common ray of nested cuts

`ray_eq`: two generated rays with one prefix have one capacity and one driver, up to a number of turns.
`sub_ray`: a cut whose stub is an initial piece of the stub of another one lies on its ray.
`stubs_nested`: the stubs of two cuts grown along nested lines are nested.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Grw

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N47_2Fin (part_of)

/-! ### Rays with one prefix -/

/-- The ray without its force. -/
def bare (e : PlaneRay) : PlaneRay := ⟨e.U, fun _ => 0, e.η⟩

theorem bare_gen {e : PlaneRay} (h : e.generated) : (bare e).generated := fun T => by
  obtain ⟨h1, h2, h3, h4⟩ := h T
  exact ⟨h1, h2, h3, fun s hs => ⟨⟨le_rfl, Real.two_pi_pos.le⟩, (h4 s hs).2.1, (h4 s hs).2.2.1, (h4 s hs).2.2.2⟩⟩

theorem cont_U {e : PlaneRay} (h : e.generated) : Continuous e.U :=
  continuous_iff_continuousAt.2 fun t => ((h (t + 1)).2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem cont_η {e : PlaneRay} (h : e.generated) : Continuous e.η :=
  continuous_iff_continuousAt.2 fun t => ((h (t + 1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem bare_reg {e : PlaneRay} (h : e.generated) : bare e ∈ N22_1.PrefixRegular :=
  N22_1.prefixRegular_of_cont ⟨⟨cont_U (bare_gen h), cont_η (bare_gen h)⟩, continuous_const⟩ (h 0).1

/-- **Two generated rays with one prefix** have one capacity, one path and one driver up to turns. -/
theorem ray_eq {e e' : PlaneRay} (h : e.generated) (h' : e'.generated) {s s' : ℝ} (hs : e.prefixTo s = e'.prefixTo s') :
    s = s' ∧ EqOn e.η e'.η (Iic s) ∧ ∃ n : ℤ, ∀ u ≤ s, e.U u = e'.U u + n * fullTurn := by
  obtain ⟨h1, h2⟩ := N27_1.PrefixPath.eq_of_prefixTo (bare_gen h) (bare_gen h') (bare_reg h) (bare_reg h') hs
  subst h1
  exact ⟨rfl, h2, N27_1.StoppedRead.U_shift_of_prefix_to (h s) (h' s) h2⟩

/-- A part of the prefix of a ray is a prefix of the ray, or the constant curve. -/
theorem prefix_part {e : PlaneRay} (hg : e.generated) (t : ℝ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (e.prefixTo t).part 0 σ = Curve.const (pt 0) ∨ ∃ t' ≤ t, (e.prefixTo t).part 0 σ = e.prefixTo t' := by
  obtain ⟨κ, hκ⟩ := exists_clocked (N79_1Driven.continuousOn_prefix hg t)
  obtain ⟨w, hw, rfl⟩ := hκ.surj hσ
  have hpart : (e.prefixTo t).part 0 (κ w) = Curve.ofFun fun s =>
      if 0 + (w - 0) * s ≤ 0 then pt 0 else pt (e.η (t + Real.log (0 + (w - 0) * s))) := by
    have h1 : (e.prefixTo t).part (κ 0) (κ w) = Curve.ofFun fun s =>
        (fun r : ℝ => if r ≤ 0 then pt 0 else pt (e.η (t + Real.log r))) (0 + (w - 0) * s) :=
      part_of (d := e.prefixTo t) hw.1 (hκ.cont.mono (Icc_subset_Icc le_rfl hw.2))
        (hκ.mono.mono (Icc_subset_Icc le_rfl hw.2)) fun s hs => hκ.run s (Icc_subset_Icc le_rfl hw.2 hs)
    rwa [hκ.zero] at h1
  rcases hw.1.eq_or_lt with hw0 | hw0
  · left
    rw [hpart]
    refine N1_2.ofFun_congr fun s _ => ?_
    rw [← hw0]; simp
  · refine Or.inr ⟨t + Real.log w, by linarith [Real.log_nonpos hw0.le hw.2], ?_⟩
    rw [hpart]
    refine N1_2.ofFun_congr fun s hs => ?_
    have e1 : 0 + (w - 0) * s = w * s := by ring
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [e1, ite_eq_right (not_le.2 (mul_pos hw0 h)), ite_eq_right (not_le.2 h), Real.log_mul hw0.ne' h.ne', add_assoc]

theorem prefix_ne_const {e : PlaneRay} (hg : e.generated) (t : ℝ) : e.prefixTo t ≠ Curve.const (pt 0) := fun h => by
  have h1 : (e.prefixTo t).trace ⊆ {pt 0} := by
    rw [h]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_clocked (F := fun _ : ℝ => pt 0) continuousOn_const
    obtain ⟨u, hu, rfl⟩ := hφ.surj hs
    exact hφ.run u hu
  rw [N27_1.PrefixState.trace_prefixTo hg] at h1
  have h2 : ∀ u ≤ t, e.η u = 0 := fun u hu => OnePoint.coe_injective (h1 ⟨_, mem_insert_of_mem _ ⟨u, hu, rfl⟩, rfl⟩)
  exact N74_1Ray.not_const_eta hg (sub_one_lt t) fun x hx => (h2 x hx.2).trans (h2 _ (by linarith)).symm

/-- **A shorter stub of another ray** lies on the ray of the longer stub, at its own time. -/
theorem sub_ray {e e' : PlaneRay} (h : e.generated) (h' : e'.generated) {s t : ℝ} (hp : (e.prefixTo s).Prefix (e'.prefixTo t)) :
    s ≤ t ∧ e.prefixTo s = e'.prefixTo s := by
  obtain ⟨σ, hσ, hp⟩ := hp
  rcases prefix_part h' t hσ with h1 | ⟨t', ht', h1⟩
  · exact absurd (hp.symm.trans h1) (prefix_ne_const h s)
  · have h2 := hp.symm.trans h1
    obtain rfl := (ray_eq h h' h2).1
    exact ⟨ht', h2⟩

/-! ### Nested stubs -/

theorem part_nest (L : Curve) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : (L.part 0 a).Prefix (L.part 0 b) := by
  rcases (ha.trans hab).eq_or_lt with h | h
  · obtain rfl : a = b := le_antisymm hab (h ▸ ha)
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, N60_4Fin.part_all _⟩
  · refine ⟨a / b, ⟨div_nonneg ha h.le, (div_le_one h).2 hab⟩, ?_⟩
    rw [N1_1.part_part L ⟨h.le, hb⟩ ⟨div_nonneg ha h.le, (div_le_one h).2 hab⟩, mul_div_cancel₀ _ h.ne']

/-- Initial pieces of nested curves are nested. -/
theorem parts_nested {A B : Curve} (h : A.Prefix B ∨ B.Prefix A) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (A.part 0 a).Prefix (B.part 0 b) ∨ (B.part 0 b).Prefix (A.part 0 a) := by
  have key : ∀ (L : Curve) (c d : ℝ), c ∈ Icc (0 : ℝ) 1 → d ∈ Icc (0 : ℝ) 1 → (L.part 0 c).Prefix (L.part 0 d) ∨ (L.part 0 d).Prefix (L.part 0 c) :=
    fun L c d hc hd => (le_total c d).imp (fun h => part_nest L hc.1 h hd.2) fun h => part_nest L hd.1 h hc.2
  rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · rw [N1_1.part_part B ht ha]
    exact key B _ _ (unitInterval.mul_mem ht ha) hb
  · rw [N1_1.part_part A ht hb]
    exact key A _ _ ha (unitInterval.mul_mem ht hb)

/-- The stub joined with a piece is an initial piece of the stub joined with the whole. -/
theorem join_nest {S C B : Curve} {Φ : Sph → Sph} (hCB : C.Prefix B) (hΦ : ContinuousOn Φ B.trace) (hS : S.finish = Φ B.start) :
    (S.join (C.map Φ)).Prefix (S.join (B.map Φ)) := by
  obtain ⟨u, hu, rfl⟩ := hCB
  have hSM : S.finish = (B.map Φ).start := by
    rw [hS]; exact ((N7_4Fin.map_facts' hΦ).1).symm
  obtain ⟨θ, hθ, j1, j2⟩ := N60_4Fin.join_split hSM
  have hF : ContinuousOn (fun s => Φ (B.run s)) (Icc 0 1) :=
    hΦ.comp (N60_4Fin.run_cont B).continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨κ, hκ⟩ := exists_clocked hF
  have hM : (B.map Φ).part 0 (κ u) = (B.part 0 u).map Φ := by
    have h1 : (B.map Φ).part (κ 0) (κ u) = Curve.ofFun fun s => Φ (B.run (0 + (u - 0) * s)) :=
      part_of (d := B.map Φ) hu.1 (hκ.cont.mono (Icc_subset_Icc le_rfl hu.2))
        (hκ.mono.mono (Icc_subset_Icc le_rfl hu.2)) fun s hs => hκ.run s (Icc_subset_Icc le_rfl hu.2 hs)
    rw [hκ.zero] at h1
    rw [h1, N60_4Fin.part_map le_rfl hu.1 hu.2 hΦ]
  obtain ⟨κ', hκ'0, -, κs, -, hκ'⟩ := N60_4Fin.sub_part (S.join (B.map Φ)) θ 1
  obtain ⟨a, ha, hav⟩ := κs (hκ.maps hu)
  set σ := θ + (1 - θ) * a with hσ
  have hθσ : θ ≤ σ := by
    have := mul_nonneg (sub_nonneg.2 hθ.2) ha.1
    linarith
  have hσ1 : σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.2 hθ.2)
    linarith
  have hAσ : (B.part 0 u).map Φ = (S.join (B.map Φ)).part θ σ := by
    have h1 := hκ' 0 a le_rfl ha.1 ha.2
    rw [hκ'0, hav, j2] at h1
    rw [← hM, h1, show θ + (1 - θ) * 0 = θ by ring]
  refine ⟨σ, ⟨hθ.1.trans hθσ, hσ1⟩, ?_⟩
  have h1 := N60_4Fin.join_adj (S.join (B.map Φ)) hθ.1 hθσ
  rw [j1, ← hAσ] at h1
  exact h1.symm

end IGBlueprint.Lib.N80_3Fin.Grw
