import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.S2_N11_4FrDRoot

/-!
# Node 11.4, `BaseStep`: the fixed cut, with its points described

`domain_kinds`: the domain of `N11_4FrD.domainStep`, with four facts of that construction which `FreeDomain` does not tell:
the hull lies in the window of `5L`; a point of the cut in the window lies in the box or on the central arc `b`; one follower
joins the end to the box, and each of its points lies beyond `7L` or in a patch of the broad tube which is not the last.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Rba

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N11_4FrD

/-- **The fixed cut.** The construction of `N11_4FrD.domainStep`, repeated for its by-products. -/
theorem domain_kinds {J : Junction} (hJ : J.OK) (hU : ∃ c, Uses (J.box .free).X J.e c) :
    ∃ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S ∧ S ⊆ J.e.near (-(5 * J.L)) ∧
      (∃ b ∈ J.midK J.i, ∀ p ∈ K₁, p ∉ Win J ∨ p ∈ (J.box .free).F.box.area ∨ p ∈ b.trace) ∧
      ∃ R ⊆ S, IsPreconnected R ∧ R ⊆ J.e.near (-(4 * J.L)) ∧ J.e.turn (pt 0) ∈ R ∧
        (J.box .free).F.box.F ⟨1, 0⟩ ∈ R ∧
        ∀ q ∈ R, q ∈ (J.box .free).F.box.area ∨ q ∈ J.e.near (7 * J.L) ∨
          ∃ k, k + 1 < (J.A.mid J.i).broad.n ∧ q ∈ (J.A.mid J.i).broad.patch k := by
  obtain ⟨c, hc⟩ := hU
  have hL := hJ.pos
  have hbox := hJ.models.midBox J.i
  have hin := hJ.models.midInner J.i
  have hthr := (hJ.models.midThrough J.i).1
  have hval := hJ.valid.1 J.i
  obtain ⟨r₀, hr, hfl, hfg, hfr⟩ := hin.fixed
  have hBe : (J.mid J.i).box = (J.A.mid J.i).B := hbox.box
  have hOe : (J.mid J.i).outer = (J.A.mid J.i).broad := hbox.outer
  set F := J.mid J.i with hF
  set B := (J.A.mid J.i).B with hBd
  have hB : B.valid := hval.1
  have hstart := hin.start
  rw [hBe, hOe] at hstart
  have hBW : B.area ⊆ J.e.near (-(12 * J.L)) := fun p hp =>
    near_sub _ (by linarith) (Front.band_near J.e hL (hB.2.2 hp) (hval.2.1 hp))
  -- the central arc
  obtain ⟨t, ht, hmem, hfar, -⟩ := hJ.central.midArc J.i c hc
  obtain ⟨-, hcK⟩ := hJ.central.midCompact J.i
  obtain ⟨-, k2, k3, -, k5, k6⟩ := hcK _ hmem
  set b := centralPart (J.A.mid J.i) J.e c with hb
  set z := J.e.outward c with hz
  have hzC := N11_3Fin.run_cont z
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hB z
  have hσ : σ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  have hbs : b = N11_3Fin.seg z.run σ 1 := by
    show B.fromV z = _
    unfold EndBox.fromV; rw [k.toV]
    have h := N11_3Fin.seg_after hzC N11_3Fin.I0 N11_3Fin.I1 hσ
    rw [← N11_3Fin.seg_run z, show (0:ℝ)+(1-0)*σ = σ by ring] at h
    exact h
  have hpass : B.passes z := hc.2.2.1
  have hσv : z.run σ ∈ B.v := by
    have h := hpass.2.1.2.1
    rwa [k.cross, (N11_3Fin.seg_ends hzC hσ k.T_mem).1] at h
  have hv : (b.part 0 t).start ∈ B.v := by
    rw [N31_6.start_part]
    show b.start ∈ B.v
    rw [hbs, (N11_3Fin.seg_ends hzC hσ N11_3Fin.I1).1]
    exact hσv
  have hfin : (b.part 0 t).finish ∉ J.e.near (-(12 * J.L)) := by
    rw [N31_6.finish_part]
    exact fun h => hfar (near_sub _ (by linarith) h)
  obtain ⟨K, hK⟩ := exists_cut hB hr hBW k6 hv k2 hfin
  -- the followers
  set E : Set Curve := {d | (J.A.mid J.i).broad.follows d ∧ d.start ∈ B.v ∧ d.trace ⊆ closure half} with hEd
  have hE1 : ∀ d ∈ E, (J.A.mid J.i).broad.follows d ∧ d.trace ⊆ closure half ∧
      Disjoint d.trace (B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) := by
    rintro d ⟨h1, h2, h3⟩
    have h := (hbox.valid.2.2.2.2.2.2.2.2.2.2.2.2.1 d (hOe ▸ h1) (by rw [hBe]; exact h2)).2
    rw [hBe, N14_1.trace_rev_eq] at h
    exact ⟨h1, h3, h⟩
  have hoff := followers_off hB hL hthr hstart k3 k5.1 hK hE1
  have hE2 : ∀ d ∈ E, d.start ∈ B.F '' fore ∧ d.trace ⊆ closure half := by
    rintro d ⟨h1, ⟨w, hw, h2⟩, h3⟩
    refine ⟨?_, h3⟩
    obtain ⟨w', hw', h4⟩ := hstart (subset_closure (follows_patch hthr.ends.1 h1).1)
    have : w' = w := hB.2.1 hw'.1 hw.1 (h4.trans h2.symm)
    subst this
    exact ⟨w', ⟨⟨by rw [hw.2]; norm_num, by rw [hw.2]; norm_num⟩, hw'.2⟩, h4⟩
  set p₀ := J.e.turn (pt 0) with hp₀d
  have hp₀ : p₀ ∉ half := fun h => by
    obtain ⟨w, hw, e1⟩ := (turn_mem_half J.e _).1 h
    rw [OnePoint.coe_injective e1] at hw
    exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  have hd : ∃ d ∈ E, p₀ ∈ d.trace := by
    have h1 : (B.toV z).trace = z.run '' Icc 0 σ := by
      rw [k.toV, N11_3Fin.seg_trace hzC N11_3Fin.I0 hσ, uIcc_of_le hσ.1]
    refine ⟨(B.toV z).rev, ⟨hc.2.2.2.2, ?_, ?_⟩, ?_⟩
    · rw [N31_6.start_rev, k.toV, (N11_3Fin.seg_ends hzC N11_3Fin.I0 hσ).2]
      exact hσv
    · rw [N14_1.trace_rev_eq, h1]
      have h2 : z.trace = c.trace := by
        rw [hz]
        cases J.e
        · rfl
        · exact N14_1.trace_rev_eq c
      exact (image_mono (Icc_subset_Icc le_rfl hσ.2)).trans ((show z.trace ⊆ closure half by rw [h2]; exact hc.1.2.2))
    · rw [N14_1.trace_rev_eq, h1, hp₀d, ← outward_start J.e hc.1]
      exact mem_image_of_mem _ ⟨le_rfl, hσ.1⟩
  obtain ⟨U, hU, u1, u2, u3, u4⟩ := exists_domain hB hBW hr hK hE2 hoff hp₀ hd
  have hX : {z : ℂ | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1} ⊆ fore := fun w hw =>
    ⟨⟨by linarith [hw.1.1], hw.1.2⟩, by linarith [hw.2]⟩
  have hXc : IsClosed (B.F '' fore) := (box_compact hB
    (((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const)).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const)) fore_sub).isClosed
  have hEc : closure (⋃ d ∈ E, d.trace) ⊆ closure half :=
    closure_minimal (iUnion₂_subset fun d hd => hd.2.2) isClosed_closure
  obtain ⟨d₀, hd₀, hpd⟩ := hd
  have hEsub : ∀ d ∈ E, d.trace ⊆ closure (⋃ d ∈ E, d.trace) := fun d hdE =>
    (subset_biUnion_of_mem (u := fun d : Curve => d.trace) hdE).trans subset_closure
  have hT4 : ∀ d ∈ E, d.trace ⊆ J.e.near (-(4 * J.L)) := by
    rintro d ⟨h1, -, h3⟩ q hq
    obtain ⟨i, hi, h⟩ := (follows_patch hthr.ends.1 h1).2 q hq
    exact hthr.banks i hi ⟨h, h3 hq⟩
  have hXa : B.F '' fore ⊆ B.area := image_mono fore_sub
  have h10 : (⟨1, 0⟩ : ℂ) ∈ fore := ⟨by constructor <;> norm_num, by norm_num⟩
  have hsf : d₀.start ∈ d₀.trace ∩ B.F '' fore := ⟨mem_image_of_mem _ N11_3Fin.I0, (hE2 d₀ hd₀).1⟩
  have hfc : IsPreconnected (B.F '' fore) := by
    have e : fore = {z : ℂ | z.re ∈ Icc (-1) 2 ∧ |z.im| ≤ 2} := rfl
    rw [e]
    exact (convex_box _ _ _).isPreconnected.image _ (hB.1.mono fore_sub)
  refine ⟨r₀, K, U, closure (⋃ d ∈ E, d.trace) ∪ B.F '' fore, ?_, union_subset ?_ ?_, ⟨b.part 0 t, hmem, fun p hp => ?_⟩, d₀.trace ∪ B.F '' fore,
    union_subset_union_left _ (hEsub d₀ hd₀), IsPreconnected.union _ hsf.1 hsf.2 (trace_conn d₀) hfc,
    union_subset (hT4 d₀ hd₀) (fun p hp => near_sub _ (by linarith) (Front.band_near J.e hL (hB.2.2 (hXa hp)) (hval.2.1 (hXa hp)))), Or.inl hpd, ?_, fun q hq => ?_⟩
  · exact {
      range := hr
      launch := hfl
      goal := hfg
      region := hfr
      closed := hK.closed
      conn := hK.conn
      loc := hK.loc
      far := hK.far
      low := hK.low
      block := by show F.box.F '' _ ⊆ K; rw [hBe]; exact hK.block
      comp := hU
      inner := by show F.box.F '' _ ⊆ U; rw [hBe]; exact u1
      shore := u3
      hull := (isClosed_closure.union hXc).isCompact
      hull_half := union_subset hEc (((image_mono fore_sub).trans hB.2.2).trans subset_closure)
      hull_off := disjoint_union_left.2 ⟨hoff, fore_off hB hBW hK⟩
      hull_in := by
        rintro p ⟨h | h, hp⟩
        exacts [u4 ⟨h, hp⟩, u2 h]
      base := Or.inl (hEsub d₀ hd₀ hpd)
      crossing := by show F.box.F '' _ ⊆ _; rw [hBe]; exact (image_mono hX).trans subset_union_right
      outer := by
        intro d h1 h2 h3
        have h1' : (J.A.mid J.i).broad.follows d := hOe ▸ h1
        have h2' : d.start ∈ B.v := hBe ▸ h2
        exact (hEsub d ⟨h1', h2', h3⟩).trans subset_union_left }
  · exact (closure_mono (iUnion₂_subset hT4)).trans (N11_4Fre.closure_near J.e (by linarith))
  · exact fun p hp => near_sub _ (by linarith) (Front.band_near J.e hL (hB.2.2 (hXa hp)) (hval.2.1 (hXa hp)))
  · show p ∉ Win J ∨ p ∈ F.box.area ∨ _
    rw [hBe]
    rcases hK.kinds p hp with h | ⟨w, hw, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨w, ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, by linarith [hw.2]⟩, h⟩)
    · exact Or.inr (Or.inr h)
  · show F.box.F _ ∈ _
    rw [hBe]
    exact Or.inr (mem_image_of_mem _ h10)
  · rcases hq with hq | hq
    swap
    · refine Or.inl ?_
      show q ∈ F.box.area
      rw [hBe]
      exact hXa hq
    refine Or.inr ?_
    obtain ⟨i, hi, h⟩ := (follows_patch hthr.ends.1 hd₀.1).2 q hq
    by_cases k : i + 1 < (J.A.mid J.i).broad.n
    · exact Or.inr ⟨i, k, h⟩
    · have h4 : i = (J.A.mid J.i).broad.n - 1 := by omega
      have h5 := hthr.ends.2.2.1 ⟨h4 ▸ h, hd₀.2.2 hq⟩
      exact Or.inl (by rwa [show ((8 : ℝ) - 1) * J.L = 7 * J.L by ring] at h5)

end IGBlueprint.Lib.N11_4Rba
