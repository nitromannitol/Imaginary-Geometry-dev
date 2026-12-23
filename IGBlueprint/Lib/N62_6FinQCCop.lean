import IGBlueprint.Lib.N62_6FinQCFit
import IGBlueprint.Lib.N63_9FinCrv
import IGBlueprint.Lib.N63_6FinJnt
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N62_6FinQCTol
import IGBlueprint.Lib.N63_6FinOut

/-!
# Node 62.6, `CopiesStep`: from the local witness to the copies

`tail_map`, `head_map`: the image of a final or initial part of a curve is such a part of the image, if the end of the image is taken only finitely often.
`witness_copies`: the witness of the local rule, read with the charts of the two chords, is a witness for the two copies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos exists_clocked ofFun_reparam target_pole target_zero)
open IGBlueprint.Lib.N63_6Fin (Plain cpy slt)

/-! ### Parts of an image -/

variable {c : Curve} {Φ : SphereMap}

/-- A clock of the image. -/
theorem image_clock (hΦ : ContinuousOn Φ c.trace) : ∃ φ, N62_7Fin.Clk φ ∧ ∀ u ∈ Icc (0:ℝ) 1, (c.map Φ).run (φ u) = Φ (c.run u) := by
  obtain ⟨φ, hφ⟩ := exists_clocked (F := fun u => Φ (c.run u)) (hΦ.comp (N59_2Fin.continuous_run c).continuousOn fun u hu => ⟨u, hu, rfl⟩)
  exact ⟨φ, hφ.toClk, hφ.run⟩

theorem not_finite_image (hc : c.Simple) {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) : ¬ (c.run '' Icc s t).Finite := fun h =>
  Icc_infinite hst (h.of_finite_image (hc.mono (Icc_subset_Icc h0 h1)))

theorem tail_map (hc : c.Simple) (hΦ : ContinuousOn Φ c.trace) (hf : {q ∈ c.trace | Φ q = Φ c.finish}.Finite) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ t' ∈ Ico (0:ℝ) 1, (c.part t 1).map Φ = (c.map Φ).part t' 1 := by
  obtain ⟨φ, hφ, hr⟩ := image_clock hΦ
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have m := hφ.maps ht'
  have hlt : φ t < 1 := by
    refine lt_of_le_of_ne m.2 fun h => not_finite_image hc ht.1.le ht.2 le_rfl (hf.subset ?_)
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨ht.1.le.trans hu.1, hu.2⟩
    have h2 : φ u = 1 := le_antisymm (hφ.maps hu').2 (h ▸ hφ.mono ht' hu' hu.1)
    refine ⟨⟨u, hu', rfl⟩, ?_⟩
    show Φ (c.run u) = Φ (c.run 1)
    rw [← hr u hu', ← hr 1 ⟨zero_le_one, le_rfl⟩, h2, hφ.one]
  refine ⟨φ t, ⟨m.1, hlt⟩, ?_⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht.2
  have h1f : 0 < 1 - φ t := sub_pos.2 hlt
  have hin : ∀ r ∈ Icc (0:ℝ) 1, t + (1 - t) * r ∈ Icc t 1 := fun r h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  rw [N60_4Fin.part_map ht.1.le ht.2.le le_rfl hΦ]
  refine ofFun_reparam (φ := fun r => (φ (t + (1 - t) * r) - φ t) / (1 - φ t)) ((N59_2Fin.continuous_run _).comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ ?_
  · intro r h r' h' hrr
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hφ.mono ⟨ht.1.le.trans (hin r h).1, (hin r h).2⟩ ⟨ht.1.le.trans (hin r' h').1, (hin r' h').2⟩
      (by nlinarith)) _) h1f.le
  · intro r h
    have h2 := hin r h
    have h3 : t + (1 - t) * r ∈ Icc (0:ℝ) 1 := ⟨ht.1.le.trans h2.1, h2.2⟩
    exact ⟨div_nonneg (sub_nonneg.2 (hφ.mono ht' h3 h2.1)) h1f.le, (div_le_one h1f).2 (sub_le_sub_right (hφ.maps h3).2 _)⟩
  · intro y hy
    obtain ⟨u, hu, hu'⟩ := hφ.surj (show φ t + (1 - φ t) * y ∈ Icc (0:ℝ) 1 from ⟨by nlinarith [m.1, hy.1], by nlinarith [hy.2]⟩)
    rcases le_total t u with h | h
    · refine ⟨(u - t) / (1 - t), ⟨div_nonneg (sub_nonneg.2 h) h1t.le, (div_le_one h1t).2 (sub_le_sub_right hu.2 _)⟩, ?_⟩
      show (φ (t + (1 - t) * ((u - t) / (1 - t))) - φ t) / (1 - φ t) = y
      rw [mul_div_cancel₀ _ h1t.ne', add_sub_cancel, hu']; field_simp; ring
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have h2 := hφ.mono hu ht' h
      have h3 : y = 0 := by
        rw [hu'] at h2
        have : (1 - φ t) * y ≤ 0 := by linarith
        exact le_antisymm (by by_contra h4; exact absurd this (not_le.2 (mul_pos h1f (not_le.1 h4)))) hy.1
      show (φ (t + (1 - t) * 0) - φ t) / (1 - φ t) = y
      rw [mul_zero, add_zero, sub_self, zero_div, h3]
  · intro r h
    have h2 := hin r h
    show (c.map Φ).run (φ t + (1 - φ t) * ((φ (t + (1 - t) * r) - φ t) / (1 - φ t))) = _
    rw [mul_div_cancel₀ _ h1f.ne', add_sub_cancel]
    exact hr _ ⟨ht.1.le.trans h2.1, h2.2⟩

theorem head_map (hc : c.Simple) (hΦ : ContinuousOn Φ c.trace) (hf : {q ∈ c.trace | Φ q = Φ c.start}.Finite) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ t' ∈ Ioc (0:ℝ) 1, (c.part 0 t).map Φ = (c.map Φ).part 0 t' := by
  obtain ⟨φ, hφ, hr⟩ := image_clock hΦ
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have m := hφ.maps ht'
  have hlt : 0 < φ t := by
    refine lt_of_le_of_ne m.1 fun h => not_finite_image hc le_rfl ht.1 ht.2.le (hf.subset ?_)
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans ht.2.le⟩
    have h2 : φ u = 0 := le_antisymm (h ▸ hφ.mono hu' ht' hu.2) (hφ.maps hu').1
    refine ⟨⟨u, hu', rfl⟩, ?_⟩
    show Φ (c.run u) = Φ (c.run 0)
    rw [← hr u hu', ← hr 0 ⟨le_rfl, zero_le_one⟩, h2, hφ.zero]
  refine ⟨φ t, ⟨hlt, m.2⟩, ?_⟩
  have hin : ∀ r ∈ Icc (0:ℝ) 1, 0 + (t - 0) * r ∈ Icc 0 t := fun r h => ⟨by nlinarith [h.1, ht.1], by nlinarith [h.2, ht.1]⟩
  have hin' : ∀ r ∈ Icc (0:ℝ) 1, 0 + (t - 0) * r ∈ Icc (0:ℝ) 1 := fun r h => ⟨(hin r h).1, (hin r h).2.trans ht.2.le⟩
  rw [N60_4Fin.part_map le_rfl ht.1.le ht.2.le hΦ]
  refine ofFun_reparam (φ := fun r => φ (0 + (t - 0) * r) / φ t) ((N59_2Fin.continuous_run _).comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ ?_
  · intro r h r' h' hrr
    exact div_le_div_of_nonneg_right (hφ.mono (hin' r h) (hin' r' h') (by nlinarith [ht.1])) hlt.le
  · intro r h
    exact ⟨div_nonneg (hφ.maps (hin' r h)).1 hlt.le, (div_le_one hlt).2 (hφ.mono (hin' r h) ht' (hin r h).2)⟩
  · intro y hy
    obtain ⟨u, hu, hu'⟩ := hφ.surj (show φ t * y ∈ Icc (0:ℝ) 1 from ⟨mul_nonneg hlt.le hy.1, by nlinarith [hy.2, hy.1, m.2]⟩)
    rcases le_total u t with h | h
    · refine ⟨u / t, ⟨div_nonneg hu.1 ht.1.le, (div_le_one ht.1).2 h⟩, ?_⟩
      show φ (0 + (t - 0) * (u / t)) / φ t = y
      rw [sub_zero, zero_add, mul_div_cancel₀ _ ht.1.ne', hu', mul_div_cancel_left₀ _ hlt.ne']
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      have h2 := hφ.mono ht' hu h
      rw [hu'] at h2
      have h3 : y = 1 := le_antisymm hy.2 (by by_contra h4; nlinarith [not_le.1 h4])
      show φ (0 + (t - 0) * 1) / φ t = y
      rw [mul_one, sub_zero, zero_add, div_self hlt.ne', h3]
  · intro r h
    show (c.map Φ).run (0 + (φ t - 0) * (φ (0 + (t - 0) * r) / φ t)) = _
    rw [sub_zero, zero_add, mul_div_cancel₀ _ hlt.ne']
    exact hr _ (hin' r h)

/-! ### The copies as images of the chords -/

variable {a : Arrival}

/-- The map of the chord `j` to the half-plane. -/
def mpC (a : Arrival) (j : ℕ) : SphereMap := a.place a.chosen ∘ if j < a.turns then targetMap (-a.width) else id

theorem mpC_facts (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) : ContinuousOn (mpC a j) (closure half) ∧ mpC a j (pt 0) = realPt a.x ∧
    (j < a.turns → mpC a j pole = realPt a.x) ∧ {q ∈ closure half | mpC a j q = realPt a.x}.Finite := by
  have hW := width_pos S
  have hne : -a.width ≠ 0 := neg_ne_zero.2 hW.ne'
  obtain ⟨p1, p2, p3, -⟩ := N62_7Fin.place_facts S a.chosen
  unfold mpC
  by_cases h : j < a.turns
  · rw [ite_eq_left h]
    refine ⟨p1.comp (N33_1Fin.continuous_targetMap hne).continuousOn (N63_6Fin.target_cl hW), ?_, fun _ => p3, ?_⟩
    · show a.place a.chosen (targetMap (-a.width) (pt 0)) = _
      rw [target_zero hW, p2]
    · refine (Set.toFinite ({pt 0, pole} : Set Sph)).subset ?_
      rintro q ⟨h1, h2⟩
      rcases N63_9Fin.corner_only S a.chosen (N63_6Fin.target_cl hW h1) h2 with h3 | h3
      · exact Or.inl ((N33_1FinBd.mob_target hne).bij.injective (h3.trans (target_zero hW).symm))
      · exact Or.inr ((N33_1FinBd.mob_target hne).bij.injective h3)
  · rw [ite_eq_right h]
    exact ⟨p1, p2, fun h' => absurd h' h, (Set.toFinite ({pt 0, realPt (-a.width)} : Set Sph)).subset fun q hq => N63_9Fin.corner_only S a.chosen hq.1 hq.2⟩

theorem cpy_eq (S : Slit a.stem a.z a.x a.port a.seam) {j : ℕ} (hc : (N63_6Fin.chd a j).trace ⊆ closure half) : cpy a j = (N63_6Fin.chd a j).map (mpC a j) := by
  have hW := width_pos S
  have hs : slt a j = if j < a.turns then (N63_6Fin.chd a j).map (targetMap (-a.width)) else N63_6Fin.chd a j := rfl
  show (slt a j).map (a.place a.chosen) = _
  rw [hs]
  unfold mpC
  by_cases h : j < a.turns
  · rw [ite_eq_left h, ite_eq_left h]
    refine N67_1Fin.map_map' (N33_1Fin.continuous_targetMap (neg_ne_zero.2 hW.ne')).continuousOn ((N62_7Fin.place_facts S a.chosen).1.mono ?_)
    rintro _ ⟨q, hq, rfl⟩; exact N63_6Fin.target_cl hW (hc hq)
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- **The witness for the copies.** -/
theorem witness_copies (S : Slit a.stem a.z a.x a.port a.seam) (hP : ∀ j ≤ a.turns, Plain (N63_6Fin.chd a j)) {v : ℕ → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hjt : j ≤ a.turns) {A B : HeldStage} (hA : Stg a v (j-1) A) (hB : Stg a v j B) {r b : ℝ}
    (h : localWitness a a.chosen b r A B (chF a.width) (chS a j)) : witness a a.chosen b (cpy a (j-1)) (cpy a j) := by
  have hW := width_pos S
  have hj1 : j - 1 < a.turns := by omega
  obtain ⟨t, ht, s, hs, ⟨hX, -⟩, ⟨hY, -⟩, hw⟩ := h
  have P := hP (j-1) hj1.le
  have P' := hP j hjt
  obtain ⟨c1, c2, c3, c4⟩ := mpC_facts S (j-1)
  obtain ⟨d1, d2, -, d4⟩ := mpC_facts S j
  -- the two arcs as images
  have eX : (A.X.path.part t 1).map (a.place a.chosen ∘ translate (-a.width) ∘ (chF a.width).inv r) = ((N63_6Fin.chd a (j-1)).part t 1).map (mpC a (j-1)) := by
    rw [← hA.path]
    refine N60_4Fin.map_congr fun p hp => ?_
    show a.place a.chosen (translate (-(a.width:ℂ)) ((chF a.width).inv r p)) = _
    rw [chF_inv hW (hX hp)]
    show _ = a.place a.chosen ((if j - 1 < a.turns then targetMap (-a.width) else id) p)
    rw [ite_eq_left hj1]
  have eY : (B.X.path.part 0 s).map (a.place a.chosen ∘ (chS a j).inv r) = ((N63_6Fin.chd a j).part 0 s).map (mpC a j) := by
    rw [← hB.path]
    refine N60_4Fin.map_congr fun p hp => ?_
    have h1 := hY hp
    show a.place a.chosen ((chS a j).inv r p) = a.place a.chosen ((if j < a.turns then targetMap (-a.width) else id) p)
    unfold chS at h1 ⊢
    by_cases h2 : j < a.turns
    · rw [ite_eq_left h2] at h1 ⊢; rw [ite_eq_left h2, chG_inv hW h1]
    · rw [ite_eq_right h2] at h1 ⊢; rw [ite_eq_right h2, chI_inv h1]; rfl
  obtain ⟨t', ht', e1⟩ := tail_map P.simple (c1.mono P.sub) (c4.subset fun q hq => ⟨P.sub hq.1, by rw [hq.2, P.finish, c3 hj1]⟩) ht
  obtain ⟨s', hs', e2⟩ := head_map P'.simple (d1.mono P'.sub) (d4.subset fun q hq => ⟨P'.sub hq.1, by rw [hq.2, P'.start, d2]⟩) hs
  rw [← cpy_eq S P.sub] at e1
  rw [← cpy_eq S P'.sub] at e2
  have hend : (cpy a (j-1)).finish = (cpy a j).start := ((N63_6Fin.copy_ends S P).2.1 hj1).trans (N63_6Fin.copy_ends S P').1.symm
  intro ε hε
  obtain ⟨y, h1, h2, -, t₂, ht₂, s₂, hs₂, h3⟩ := hw ε hε
  rw [eX, eY, e1, e2] at h3
  obtain ⟨κ, k0, k1, k2, -, -, k3⟩ := sub_clock (cpy a (j-1)) t' 1
  obtain ⟨l, l0, l1, l2, -, -, l3⟩ := sub_clock (cpy a j) 0 s'
  obtain ⟨u, hu, rfl⟩ := k2 (show t₂ ∈ unitInterval from ⟨ht₂.1.le, ht₂.2.le⟩)
  obtain ⟨w, hv, rfl⟩ := l2 (show s₂ ∈ unitInterval from ⟨hs₂.1.le, hs₂.2.le⟩)
  have u0 : 0 < u := hu.1.lt_of_ne fun h => by rw [← h, k0] at ht₂; exact lt_irrefl _ ht₂.1
  have u1 : u < 1 := hu.2.lt_of_ne fun h => by rw [h, k1] at ht₂; exact lt_irrefl _ ht₂.2
  have w0 : 0 < w := hv.1.lt_of_ne fun h => by rw [← h, l0] at hs₂; exact lt_irrefl _ hs₂.1
  have w1 : w < 1 := hv.2.lt_of_ne fun h => by rw [h, l1] at hs₂; exact lt_irrefl _ hs₂.2
  have p1 := k3 u 1 hu.1 hu.2 le_rfl
  have p2 := l3 0 w le_rfl hv.1 hv.2
  rw [k1, show t' + (1 - t') * 1 = 1 by ring] at p1
  rw [l0, show 0 + (s' - 0) * 0 = 0 by ring, show 0 + (s' - 0) * w = s' * w by ring] at p2
  rw [p1, p2] at h3
  refine ⟨y, h1, h2, hend, t' + (1 - t') * u, ⟨?_, ?_⟩, s' * w, ⟨mul_pos hs'.1 w0, ?_⟩, h3⟩
  · have := mul_pos (sub_pos.2 ht'.2) u0; linarith [ht'.1]
  · nlinarith [mul_pos (sub_pos.2 ht'.2) (sub_pos.2 u1)]
  · nlinarith [mul_pos hs'.1 (sub_pos.2 w1), hs'.2]

end IGBlueprint.Lib.N62_6Fin.QC
