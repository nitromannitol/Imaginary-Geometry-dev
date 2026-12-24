import IGBlueprint.Lib.N11_4LrsFin
import IGBlueprint.Lib.N11_4GeoKeep
import IGBlueprint.Lib.N11_4GeoLabel

/-!
# Node 11.4, the room clause for the labels: along the chord which uses a label

`along`: the box of a label which a chord uses is joined to the far levels, beside the chord, off the levels beyond `7L` and off every closed set which misses the
box and the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo

local notation "I" => unitInterval

/-- What follows the last visit of `v`, for a chord which passes the box. -/
theorem fromV_run {E : EndBox} (hE : E.valid) {z : Curve} (hz : E.passes z) :
    ∃ σ ∈ I, E.fromV z = z.part σ 1 ∧ z.run σ ∈ E.v := by
  obtain ⟨T, σ, hc, -⟩ := N11_3Fin.exists_cut hE z
  have hσ : σ ∈ I := ⟨hc.σ_mem.1, hc.σ_mem.2.trans hc.T_mem.2⟩
  refine ⟨σ, hσ, ?_, ?_⟩
  · have h := N11_3Fin.seg_after (F := z.run) (N11_3Fin.run_cont z) N11_3Fin.I0 N11_3Fin.I1 hσ
    have e1 : (0 : ℝ) + (1 - 0) * σ = σ := by ring
    rw [e1, ← N11_3Fin.seg_run] at h
    change z.after (E.toV z) = _
    rw [hc.toV]
    exact h
  · have h := hz.2.1.2.1
    rwa [hc.cross, (N11_3Fin.seg_ends (N11_3Fin.run_cont z) hσ hc.T_mem).1] at h

theorem outward_finish {e : End} {y : Curve} (hy : halfChord y) : (e.outward y).run 1 = e.turn pole := by
  cases e
  · exact hy.2.1
  · have h : (y.rev).finish = y.start := N31_6.finish_rev y
    have h2 : End.top.turn pole = pt 0 := N17_2Ends.exchange_pole
    rw [h2]
    exact h.trans hy.1

/-- The curve which `along` follows. -/
theorem used_run {X : ArcLabel} {K : Set Curve} {e : End} {L : ℝ} (hL : 1 ≤ L) (hB : X.B.valid) (hb : X.B.area ⊆ band 0 (L / 2))
    (hchk : X.checkArc = checkArc e L K) {y : Curve} (hu : Uses X e y) :
    ∃ G : ℝ → Sph, ContinuousOn G I ∧ G 0 ∈ X.B.area ∧ G 1 = e.turn pole ∧ (∀ u ∈ I, G u ∈ y.trace) ∧
      (∀ u ∈ I, G u ∉ e.near (5 * L)) ∧ (∀ u ∈ I, u < 1 → G u ≠ pole ∧ G u ≠ pt 0) := by
  obtain ⟨hy, hs, hp, hc, -⟩ := hu
  obtain ⟨σ, hσ, h1, h2⟩ := fromV_run hB hp
  rw [h1, hchk] at hc
  set z := e.outward y with hz
  have hzs : z.Simple := N11_4Ce.simple_outward e hs
  have cz := N11_3Fin.run_cont z
  have area : z.run σ ∈ X.B.area := by
    obtain ⟨w, hw, h⟩ := h2
    exact ⟨w, hw.1, h⟩
  have fin : z.run 1 = e.turn pole := outward_finish hy
  have σ1 : σ < 1 := by
    refine lt_of_le_of_ne hσ.2 fun h => ?_
    rw [h, fin] at area
    obtain ⟨w, -, hw⟩ := hB.2.2 area
    cases e
    · exact OnePoint.coe_ne_infty w hw
    · have h3 : End.top.turn pole = pt 0 := N17_2Ends.exchange_pole
      obtain ⟨w', hw', hw2⟩ := hB.2.2 area
      rw [h3] at hw2
      have h4 : w' = 0 := OnePoint.coe_injective hw2
      rw [h4] at hw'
      exact lt_irrefl (0 : ℝ) hw'
  have maps : ∀ u ∈ I, σ + (1 - σ) * u ∈ I := fun u hu =>
    ⟨add_nonneg hσ.1 (mul_nonneg (by linarith) hu.1), by nlinarith [hu.2]⟩
  let G : ℝ → Sph := fun u => z.run (σ + (1 - σ) * u)
  have cG : ContinuousOn G I := cz.comp (by fun_prop) maps
  have G0 : G 0 = z.run σ := by simp only [G]; rw [mul_zero, add_zero]
  have G1 : G 1 = e.turn pole := by rw [← fin]; simp only [G]; congr 1; ring
  have ret : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → high (-(4 * L) + L / 10) (e.turn (G u)) → ¬ low (-(4 * L) - L / 10) (e.turn (G v)) := by
    have h3 := hc.2 4 (by simp) Side.left
    rw [show Side.left.sign * (4 * L) = -(4 * L) by simp only [Side.sign]; ring] at h3
    have h4 : (z.part σ 1).map e.turn = Curve.ofFun fun u => e.turn (G u) :=
      N11_1FinFin.map_path cG (N11_4Md.turn_cont e).continuousOn
    rw [h4] at h3
    exact (N11_4Ar.noReturn_ofFun ((N11_4Md.turn_cont e).comp_continuousOn cG) (by linarith)).1 h3
  have start : high (-(4 * L) + L / 10) (e.turn (G 0)) := by
    have h3 := not_near_of_band e (show L / 2 ≤ L by linarith) (hb area)
    rw [G0]
    exact N11_4Fam.high_mono (by linarith) (N11_4Fam.high_of_not_low (show -(2 * L) < -L by linarith) h3)
  have off : ∀ u ∈ I, G u ∉ e.near (5 * L) := fun u hu h =>
    ret 0 N11_3Fin.I0 u hu hu.1 start (N11_4Md.low_mono (by linarith) h)
  refine ⟨G, cG, G0 ▸ area, G1, fun u hu => ?_, off, fun u hu hu1 => ?_⟩
  · have h3 : G u ∈ z.trace := ⟨_, maps u hu, rfl⟩
    rw [hz, N11_4La.trace_outward] at h3
    exact h3
  · have n1 : G u ≠ e.turn pole := fun h => by
      have h3 := hzs (maps u hu) (maps 1 N11_3Fin.I1) (h.trans G1.symm)
      have h4 : (1 - σ) * u = (1 - σ) * 1 := by linarith
      exact hu1.ne (mul_left_cancel₀ (by linarith) h4)
    have n2 : G u ≠ e.turn (pt 0) := fun h => off u hu (by
      change low _ (e.turn (G u))
      rw [h, N11_4Md.turn_turn]
      exact Or.inl rfl)
    constructor <;> intro h
    · rcases ends_turn e (Or.inr h) with h3 | h3
      exacts [n2 h3, n1 h3]
    · rcases ends_turn e (Or.inl h) with h3 | h3
      exacts [n2 h3, n1 h3]

theorem ends_turn' (e : End) : e.turn pole = pt 0 ∨ e.turn pole = pole := by
  cases e
  · exact Or.inr rfl
  · exact Or.inl N17_2Ends.exchange_pole

/-- **Along the chord.** -/
theorem along {X : ArcLabel} {K : Set Curve} {e : End} {L D o : ℝ} (hL : 1 ≤ L) (hB : X.B.valid) (hb : X.B.area ⊆ band 0 (L / 2))
    (hchk : X.checkArc = checkArc e L K) {c : Curve} (hu : Uses X e (moveHeight (e.sign * (D + o)) c)) (o1 : o ≤ L)
    {Z : Set Sph} (hZ : IsClosed Z) (hZb : Disjoint (boxAt e o X.B) Z) (hZc : ∀ q ∈ Z, dilation (Real.exp (e.sign * D)) q ∉ c.trace)
    (hZf : ∀ q ∈ Z, ¬ high (32 * L) (e.turn q)) :
    ∃ E : Set Sph, IsPreconnected E ∧ E ⊆ half ∧ boxAt e o X.B ⊆ E ∧ farOut e (32 * L) ⊆ E ∧ Disjoint E (closure (e.near (7 * L)) ∪ Z) := by
  obtain ⟨G, cG, G0, G1, Gt, Gn, Ge⟩ := used_run hL hB hb hchk hu
  have cT := N11_4Md.turn_cont e
  set N : Set Sph := closure (e.near (7 * L)) with hN
  have nearO : ∀ q, q ∉ e.near (5 * L) → dilation (Real.exp (e.sign * o)) q ∉ N := by
    intro q hq h
    have h1 := closure_near e (show 6 * L < 7 * L by linarith) h
    rw [show 6 * L = (6 * L - o) + o by ring, dil_near] at h1
    exact hq (N11_4Md.near_mono (by linarith) h1)
  have boxHalf : boxAt e o X.B ⊆ half := by
    rintro _ ⟨q, hq, rfl⟩
    exact dil_open_half (hB.2.2 hq)
  have boxN : Disjoint (boxAt e o X.B) N := by
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ h
    exact nearO q (not_near_of_band e (by linarith) (hb hq)) h
  have boxC : IsPreconnected (boxAt e o X.B) := by
    have h : Convex ℝ EndBox.frame := by
      have h1 : EndBox.frame = ({z : ℂ | -4 ≤ z.re} ∩ {z | z.re ≤ 5}) ∩ ({z | -4 ≤ z.im} ∩ {z | z.im ≤ 4}) := by
        ext z
        simp only [EndBox.frame, mem_ofPred_eq, mem_Icc, mem_inter_iff, abs_le]
      rw [h1]
      exact ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
    exact (h.isPreconnected.image _ hB.1).image _ (dil_cont _).continuousOn
  have hcl : (moveHeight (e.sign * (D + o)) c).trace ⊆ closure half := hu.1.2.2
  -- a time near the end
  have hopen : IsOpen {q | high (33 * L) (e.turn q)} := (N14_1.isOpen_high _).preimage cT
  have cκ : ContinuousOn (fun u => dilation (Real.exp (e.sign * o)) (G u)) I := (dil_cont _).comp_continuousOn cG
  obtain ⟨β, hβ0, hβ1, hβ⟩ : ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ high (33 * L) (e.turn (dilation (Real.exp (e.sign * o)) (G β))) := by
    have h1 : dilation (Real.exp (e.sign * o)) (G 1) ∈ {q | high (33 * L) (e.turn q)} := by
      rw [G1]
      have h2 : dilation (Real.exp (e.sign * o)) (e.turn pole) = e.turn pole := by
        rcases ends_turn' e with h | h <;> rw [h]
        · exact congrArg pt (mul_zero _)
        · rfl
      rw [h2]
      change high _ (e.turn (e.turn pole))
      rw [N11_4Md.turn_turn]
      exact Or.inl rfl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((cκ 1 N11_3Fin.I1).preimage_mem_nhdsWithin (hopen.mem_nhds h1))
    refine ⟨max 0 (1 - ε / 2), le_max_left _ _, max_lt one_pos (by linarith), hball ⟨?_, le_max_left _ _, max_le zero_le_one (by linarith)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h2 := le_max_right 0 (1 - ε / 2)
    have h3 : max 0 (1 - ε / 2) < 1 := max_lt one_pos (by linarith)
    constructor <;> linarith
  have sub : Icc 0 β ⊆ I := fun u hu => ⟨hu.1, hu.2.trans hβ1.le⟩
  have chord : ∀ u ∈ I, dilation (Real.exp (e.sign * D)) (dilation (Real.exp (e.sign * o)) (G u)) ∈ c.trace := by
    intro u hu
    have h1 := Gt u hu
    rw [trace_moved] at h1
    obtain ⟨q, hq, h2⟩ := h1
    rw [← h2, dil_exp, dil_exp, show e.sign * D + e.sign * o + -(e.sign * (D + o)) = 0 by ring, dil_zero_exp]
    exact hq
  have npole : ∀ u ∈ Icc 0 β, dilation (Real.exp (e.sign * o)) (G u) ≠ pole := by
    intro u hu
    obtain ⟨z, hz⟩ := exists_pt (Ge u (sub hu) (hu.2.trans_lt hβ1)).1
    rw [hz]
    exact OnePoint.coe_ne_infty _
  have off : ∀ u ∈ Icc 0 β, dilation (Real.exp (e.sign * o)) (G u) ∉ N ∪ Z := by
    rintro u hu (h | h)
    · exact nearO _ (Gn u (sub hu)) h
    · exact hZc _ h (chord u (sub hu))
  obtain ⟨E, cE, hE, E0, dE, q, hq1, hq2⟩ := tube_along (κ := fun u => dilation (Real.exp (e.sign * o)) (G u)) hβ0 (cκ.mono sub)
    (fun u hu => dil_half (hcl (Gt u (sub hu)))) npole (dil_open_half (hB.2.2 G0)) (O := N ∪ Z) (isClosed_closure.union hZ) off
    ((N14_1.isOpen_high (32 * L)).preimage cT) (N11_4Fam.high_mono (by linarith) hβ)
  have hF : q ∈ farOut e (32 * L) := ⟨hE hq1, hq2⟩
  have h0 : dilation (Real.exp (e.sign * o)) (G 0) ∈ boxAt e o X.B := ⟨_, G0, rfl⟩
  refine ⟨(boxAt e o X.B ∪ E) ∪ farOut e (32 * L), (boxC.union _ h0 E0 cE).union q (Or.inr hq1) hF (farOut_conn _ _),
    union_subset (union_subset boxHalf hE) inter_subset_left, subset_union_left.trans subset_union_left, subset_union_right,
    ((boxN.union_right hZb).union_left dE).union_left ?_⟩
  rw [disjoint_left]
  rintro p ⟨-, hp⟩ (h | h)
  · have h1 := closure_near e (show 0 < 7 * L by linarith) h
    exact high_low (show -0 ≤ 32 * L by linarith) hp h1
  · exact hZf p h hp

end IGBlueprint.Lib.N11_4Lrs
