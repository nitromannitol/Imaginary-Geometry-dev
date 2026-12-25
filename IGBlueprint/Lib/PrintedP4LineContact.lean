import IGBlueprint.Lib.PrintedP4LastSentenceH
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N35_3Ends

/-! IG IV Theorem 1.8, last sentence, lines from the real line: a flow line from the tip which is
followed up to its first contact makes it at the same point as the line, after the same curve.
Only endpoints of equal curve pieces and compactness are used. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib

/-- A continuous passage piece ends at the point of the passage. -/
theorem piece_finish_of_continuousOn (B : Passage) {s u : ℝ} (hsu : s ≤ u)
    (h : ContinuousOn B.pos (Icc s u)) : (B.piece s u).finish = pt (B.pos u) := by
  have hm : MapsTo (fun y : ℝ => s + (u - s) * y) unitInterval (Icc s u) := by
    intro y hy
    have h0 : 0 ≤ u - s := sub_nonneg.2 hsu
    refine ⟨le_add_of_nonneg_right (mul_nonneg h0 hy.1), ?_⟩
    have := mul_le_mul_of_nonneg_left hy.2 h0
    linarith
  have hg : ContinuousOn (fun y : ℝ => pt (B.pos (s + (u - s) * y))) unitInterval :=
    (show Continuous pt from OnePoint.continuous_coe).comp_continuousOn
      (h.comp (Continuous.continuousOn (by fun_prop)) hm)
  have := N35_3.finish_ofFun' hg
  unfold Passage.piece
  rw [this]
  simp

/-- A generated boundary stage has a continuous trace up to its lifetime. -/
theorem continuousOn_linePos {W : ℝ≥0 → ℝ} {Y : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ}
    (h : (bdryStage W Y ζ x).generated) {s u : ℝ} (hu : (u.toNNReal : ℝ≥0∞) < ζ) :
    ContinuousOn (linePassage Y ζ).pos (Icc s u) := by
  have hc : ContinuousOn (fun t : ℝ≥0 => Y (min (t : ℝ≥0∞) ζ).toNNReal - x)
      {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} := h.1.2.1
  have hY : ContinuousOn Y {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} := by
    refine (hc.add (continuousOn_const (c := (x : ℂ)))).congr fun t ht => ?_
    have : min (t : ℝ≥0∞) ζ = t := min_eq_left ht
    simp [this]
  refine hY.comp continuous_real_toNNReal.continuousOn fun v hv => ?_
  exact (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hv.2)).trans hu.le

theorem lineToContact : LineToContact := by
  intro k x h' A T Z W η ζ s _ ho W' Y ζ' τ τ' w w' hB hY hall
  set B := linePassage η ζ with hBdef
  set C := linePassage Y ζ' with hCdef
  obtain ⟨hsτ, hBin, hBlim, hBend⟩ := hB
  obtain ⟨hsτ', hCin, hClim, hCend⟩ := hY
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2
  have nn : ∀ v : ℝ, (s : ℝ) ≤ v → ((v.toNNReal : ℝ≥0) : ℝ) = v := fun v hv =>
    Real.coe_toNNReal v (hs0.trans hv)
  have lt_nn : ∀ v : ℝ, (s : ℝ) < v → s < v.toNNReal := fun v hv => by
    rw [← NNReal.coe_lt_coe, nn v hv.le]; exact hv
  have freeB : ∀ u : ℝ, (s : ℝ) < u → u < τ → ∀ v ∈ Icc s u.toNNReal,
      (v : ℝ≥0∞) < ζ ∧ η v ∈ H ∧ η v ∉ T := by
    intro u hsu hu v hv
    have hvu : (v : ℝ) ≤ u := by
      have := NNReal.coe_le_coe.2 hv.2
      rwa [nn u hsu.le] at this
    have := hBin v ⟨NNReal.coe_le_coe.2 hv.1, hvu.trans_lt hu⟩
    have e : B.pos v = η v := by simp [hBdef, linePassage]
    refine ⟨?_, e ▸ this.2.1, e ▸ this.2.2⟩
    have h1 := this.1
    simp only [hBdef, linePassage, mem_setOf_eq, Real.toNNReal_coe] at h1
    exact h1.2
  have contB : ∀ u : ℝ, (s : ℝ) < u → u < τ → ContinuousOn B.pos (Icc (s : ℝ) u) := by
    intro u hsu hu
    have h1 := ho.1 u.toNNReal (lt_nn u hsu) (freeB u hsu hu)
    exact continuousOn_linePos h1.regular.2.2 (hBin u ⟨hsu.le, hu⟩).1.2
  have contC : ∀ u : ℝ, (s : ℝ) < u → u < τ' → ContinuousOn C.pos (Icc (s : ℝ) u) := by
    intro u hsu hu
    have h1 := hall u.toNNReal (lt_nn u hsu) (by rw [nn u hsu.le]; exact hu)
    exact continuousOn_linePos h1.regular.2.2 (hCin u ⟨hsu.le, hu⟩).1.2
  -- equal pieces end at the same point
  have ends : ∀ a b : ℝ, (s : ℝ) < a → a < τ → (s : ℝ) < b → b < τ' →
      B.piece s a = C.piece s b → B.pos a = C.pos b := by
    intro a b ha ha' hb hb' e
    have := congrArg Curve.finish e
    rw [piece_finish_of_continuousOn B ha.le (contB a ha ha'),
      piece_finish_of_continuousOn C hb.le (contC b hb hb')] at this
    exact OnePoint.coe_injective this
  -- the closed initial parts stay off the boundary of the domain which is left
  have compB : ∀ u : ℝ, (s : ℝ) < u → u < τ → IsClosed (B.pos '' Icc (s : ℝ) u) ∧
      ∀ z ∈ B.pos '' Icc (s : ℝ) u, z ∈ H ∧ z ∉ T := by
    intro u hsu hu
    refine ⟨(isCompact_Icc.image_of_continuousOn (contB u hsu hu)).isClosed, ?_⟩
    rintro z ⟨v, hv, rfl⟩
    exact (hBin v ⟨hv.1, hv.2.trans_lt hu⟩).2
  have compC : ∀ u : ℝ, (s : ℝ) < u → u < τ' → IsClosed (C.pos '' Icc (s : ℝ) u) ∧
      ∀ z ∈ C.pos '' Icc (s : ℝ) u, z ∈ H ∧ z ∉ T := by
    intro u hsu hu
    refine ⟨(isCompact_Icc.image_of_continuousOn (contC u hsu hu)).isClosed, ?_⟩
    rintro z ⟨v, hv, rfl⟩
    exact (hCin v ⟨hv.1, hv.2.trans_lt hu⟩).2
  have same : ∀ a b : ℝ, (s : ℝ) < a → a < τ → (s : ℝ) < b → b < τ' →
      (∃ c ∈ Ioc (s : ℝ) a, B.piece s c = C.piece s b) ∨
        ∃ c ∈ Ioc (s : ℝ) b, C.piece s c = B.piece s a := by
    intro a b ha ha' hb hb'
    have h1 := hall b.toNNReal (lt_nn b hb) (by rw [nn b hb.le]; exact hb')
    have h2 := ho.2 W' Y ζ' b.toNNReal a.toNNReal h1 (lt_nn a ha) (freeB a ha ha')
    unfold SameUpTo at h2
    rwa [nn a ha.le, nn b hb.le] at h2
  have nbrC : ∀ᶠ t in 𝓝[<] τ', t ∈ Ioo (s : ℝ) τ' := Ioo_mem_nhdsLT hsτ'
  have nbrB : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo (s : ℝ) τ := Ioo_mem_nhdsLT hsτ
  have left : ∀ u ∈ Ioo (s : ℝ) τ, ∃ u' ∈ Ioo (s : ℝ) τ', B.piece s u = C.piece s u' := by
    intro u hu
    by_contra hcon
    have h1 : ∀ᶠ t in 𝓝[<] τ', C.pos t ∈ B.pos '' Icc (s : ℝ) u := by
      filter_upwards [nbrC] with t ht
      rcases same u t hu.1 hu.2 ht.1 ht.2 with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
      · exact ⟨c, ⟨hc.1.le, hc.2⟩,
          ends c t hc.1 (hc.2.trans_lt hu.2) ht.1 ht.2 e⟩
      · exact (hcon ⟨c, ⟨hc.1, hc.2.trans_lt ht.2⟩, e.symm⟩).elim
    have h2 := (compB u hu.1 hu.2).2 w' ((compB u hu.1 hu.2).1.mem_of_tendsto hClim h1)
    exact hCend.elim h2.2 fun h => h h2.1
  have right : ∀ u' ∈ Ioo (s : ℝ) τ', ∃ u ∈ Ioo (s : ℝ) τ, B.piece s u = C.piece s u' := by
    intro u' hu'
    by_contra hcon
    have h1 : ∀ᶠ t in 𝓝[<] τ, B.pos t ∈ C.pos '' Icc (s : ℝ) u' := by
      filter_upwards [nbrB] with t ht
      rcases same t u' ht.1 ht.2 hu'.1 hu'.2 with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
      · exact (hcon ⟨c, ⟨hc.1, hc.2.trans_lt ht.2⟩, e⟩).elim
      · exact ⟨c, ⟨hc.1.le, hc.2⟩,
          (ends t c ht.1 ht.2 hc.1 (hc.2.trans_lt hu'.2) e.symm).symm⟩
    have h2 := (compC u' hu'.1 hu'.2).2 w ((compC u' hu'.1 hu'.2).1.mem_of_tendsto hBlim h1)
    exact hBend.elim h2.2 fun h => h h2.1
  refine ⟨?_, left, right⟩
  by_contra hne
  obtain ⟨U, V, hU, hV, hwU, hwV, hUV⟩ := t2_separation hne
  obtain ⟨a₀, ha₀, hsub⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hsτ).1 (hBlim (hU.mem_nhds hwU))
  -- a time of the line after which it is near its contact point
  obtain ⟨a₁, ha₁, ha₁'⟩ := exists_between ha₀.2
  have ha₁s : (s : ℝ) < a₁ := ha₀.1.trans_lt ha₁
  have hK := compB a₁ ha₁s ha₁'
  have hw'K : w' ∉ B.pos '' Icc (s : ℝ) a₁ := fun h =>
    hCend.elim (hK.2 w' h).2 fun h' => h' (hK.2 w' h).1
  have h1 : ∀ᶠ t in 𝓝[<] τ', False := by
    filter_upwards [nbrC, hClim (hV.mem_nhds hwV), hClim (hK.1.isOpen_compl.mem_nhds hw'K)]
      with t ht htV htK
    obtain ⟨c, hc, e⟩ := right t ht
    have ec := ends c t hc.1 hc.2 ht.1 ht.2 e
    have htV' : C.pos t ∈ V := htV
    have htK' : C.pos t ∉ B.pos '' Icc (s : ℝ) a₁ := htK
    rcases le_or_gt c a₁ with h | h
    · exact htK' (ec ▸ ⟨c, ⟨hc.1.le, h⟩, rfl⟩)
    · have hcU : B.pos c ∈ U := hsub ⟨ha₁.trans h, hc.2⟩
      exact Set.disjoint_left.1 hUV hcU (ec ▸ htV')
  obtain ⟨_, h⟩ := h1.exists
  exact h

end IGBlueprint.PrintedIV
