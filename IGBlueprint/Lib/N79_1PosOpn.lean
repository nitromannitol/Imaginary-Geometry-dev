import IGBlueprint.Lib.N79_1PosOpnPts
import IGBlueprint.Lib.N79_1PosIns
import IGBlueprint.Lib.N79_1PosLanFin

/-!
# Step 1a of 79.1, `OpeningStep` from its two parts

`ae_touch`: where the reference path meets the inner edge again. `openingStep_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin (RibbonFits)
open IGBlueprint.Lib.N79_1PosSta (edgeWord)

variable {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool} {T : Tube}

/-- The curve meets the inner edge again only in the opening of the second band, off the mark. -/
def Touch (I : AnnularCut) (_m : Bool → ℝ) (η : ℝ) (j : Bool) (G : Curve) : Prop :=
  ∀ u ∈ Ioo (0:ℝ) 1, G.run u ∈ I.base → G.Simple ∧ j = true ∧
    ∃ y : ℝ, G.run u = pt (y * Complex.I) ∧ |y - mark I j| < η * I.modulus ∧ y ≠ mark I j

theorem ae_touch (hp : p.good) (hs : 0 < I.modulus) (hη : 0 < η) (hR : RibbonFits I m η) (hT : T.fits p I m η j) :
    ∀ᵐ x ∂paired p.q T.word, Touch I m η j (T.path I m η j x.1) := by
  have hq : flowing p.q := hp.1
  have hw := hT.2.2.2.1
  have h3 := N79_1PosLan.cht_of hs hη hT
  have hf := h3.chart
  have hinj : InjOn T.chart (closure half) := N79_1PosLan.inj_ext h3.chart (fun ⟨w, hw, e⟩ => by
      have e1 := OnePoint.coe_injective e
      have h4 := hw.1.2
      rw [e1] at h4; simp at h4) N79_1PosLan.band_convex Fld.band_bounded fun w hw => hw.1.1
  have h2 : ∀ᵐ c ∂chordal p.q T.word, c.Simple ∧ c.trace ⊆ closure half ∧ c.start = pt 0 ∧
      (j = false → N79_1PosLan.Off I m (2 * η) j T.chart c) := by
    have h5 : ∀ᵐ c ∂chordal p.q T.word, j = false → N79_1PosLan.Off I m (2 * η) j T.chart c := by
      cases j
      · filter_upwards [N79_1PosLan.ae_off hp hs hη hR hT] with c hc _ using hc
      · exact .of_forall fun c hc => absurd hc (by simp)
    filter_upwards [N5_2.ae_chordal_simple_ready hq hw, N11_3Fin.ae_trace_half ⟨hq.1, by linarith [hq.2]⟩ hw,
      N15_1.ae_start_ready hq.1 hw, h5] with c c1 c2 c3 c4 using ⟨c1, c2, c3, c4⟩
  rw [← N4_5ZT.paired_fst hq.1 hw.1] at h2
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with x hx
  obtain ⟨c1, c2, c3, c4⟩ := hx
  set c := x.1 with hc
  set K := c.map T.chart with hK
  have x2 : K.Simple := N7_3Fin.simple_map c1 c2 hf.1.2 hinj
  have x3 : K.run 0 = pt (mark I j * Complex.I) := by
    have h4 : K.start = pt (mark I j * Complex.I) := by
      rw [N27_4.start_map_eq isClosed_closure.isCompact c2 hf.1.2, c3]; exact hf.2.1
    exact h4
  set σ := K.firstTime (pt '' mouth I m j η)ᶜ with hσ
  have hσI : σ ∈ Icc (0:ℝ) 1 := N15_3G1Cut.firstTime_mem K _
  intro u hu hus
  have hG : T.path I m η j c = K.part 0 σ := rfl
  rw [hG] at hus ⊢
  have hrun : (K.part 0 σ).run u = K.run (σ * u) := N1_1.part_run K hσI ⟨hu.1.le, hu.2.le⟩
  rw [hrun] at hus ⊢
  have hσ0 : 0 < σ := by
    have hcl : ∀ s ∈ Icc (0:ℝ) 1, K.run s ∈ pt '' N79_1PosLan.cban I m j (2 * η) := fun s hs' => by
      rw [← N79_1PosLan.closure_band hs (by linarith)]
      obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock c1 (hf.1.2.mono c2)
      obtain ⟨v, hv, ev⟩ := hφ.surj hs'
      rw [← ev, hr v hv]
      have h6 := hf.1.2.image_closure (mem_image_of_mem T.chart (c2 ⟨v, hv, rfl⟩))
      rwa [hf.1.1.2.2.1.image_eq] at h6
    have hop : IsOpen (pt '' {w : ℂ | w.re < I.modulus ∧ |w.im - (mark I j + m j * w.re)| < η * I.modulus}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (show Continuous fun w : ℂ => |w.im - (mark I j + m j * w.re)| by fun_prop) continuous_const))
    have hev : ∀ᶠ s in 𝓝 (0:ℝ), K.run s ∈ pt '' {w : ℂ | w.re < I.modulus ∧ |w.im - (mark I j + m j * w.re)| < η * I.modulus} := by
      refine (N17_2Window.continuous_run K).continuousAt.eventually (hop.mem_nhds ?_)
      rw [x3]
      exact ⟨_, ⟨by simpa using hs, by simpa using mul_pos hη hs⟩, rfl⟩
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    refine (lt_min hδ one_pos).trans_le (le_csInf (insert_nonempty _ _) ?_)
    rintro s (rfl | ⟨hs1, hs2⟩)
    · exact min_le_right _ _
    · by_contra hlt
      have h7 : s < δ := (not_le.1 hlt).trans_le (min_le_left _ _)
      obtain ⟨w, hw1, e1⟩ := hδ' (show dist s 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs1.1]; exact h7)
      obtain ⟨w', hw2, e2⟩ := hcl s hs1
      have e3 : w' = w := OnePoint.coe_injective (e2.trans e1.symm)
      exact hs2 ⟨w, ⟨⟨by rw [← e3]; exact hw2.1.1, hw1.1⟩, hw1.2⟩, e1⟩
  have hlt : σ * u < σ := by nlinarith [hu.2]
  have h0 : 0 < σ * u := mul_pos hσ0 hu.1
  have hmo : K.run (σ * u) ∈ pt '' mouth I m j η := by
    by_contra h
    exact absurd (N15_3G1Cut.firstTime_le ⟨h0.le, hlt.le.trans hσI.2⟩ h) (not_le.2 hlt)
  obtain ⟨w, hw1, hw'⟩ := hmo
  have hwr : w.re = 0 := by
    obtain ⟨w', h5, h6⟩ := hus
    rw [← hw'] at h6
    rw [← OnePoint.coe_injective h6]; exact h5
  have hwy : w = (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hwr]
  have hwn : |w.im - mark I j| < η * I.modulus := by
    have h5 : |w.im - (mark I j + m j * w.re)| < η * I.modulus := hw1.2
    rwa [hwr, mul_zero, add_zero] at h5
  refine ⟨N4_5B.simple_part x2 le_rfl hσ0 hσI.2, ?_, w.im, by rw [← hw', ← hwy], hwn, fun e => ?_⟩
  · by_contra hj
    have hj : j = false := by simpa using hj
    obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock c1 (hf.1.2.mono c2)
    obtain ⟨v, hv, ev⟩ := hφ.surj (show σ * u ∈ Icc (0:ℝ) 1 from ⟨h0.le, hlt.le.trans hσI.2⟩)
    have e4 : T.chart (c.run v) = pt w := by rw [← hr v hv, ev, hw']
    rcases N7_3Fin.closed_cases (c2 ⟨v, hv, rfl⟩) with h1 | h1 | ⟨x', h1⟩
    · obtain ⟨w', hw2, e5⟩ := hf.1.1.2.2.1.mapsTo h1
      rw [OnePoint.coe_injective (e5.trans e4)] at hw2
      exact hw2.1.1.ne' hwr
    · rw [h1, hf.2.2] at e4
      have := congrArg Complex.re (OnePoint.coe_injective e4)
      rw [hwr] at this
      simp at this
      exact hs.ne' this
    · by_cases hx : x' = 0
      · have h2 : c.run v = c.run 0 := by
          rw [h1, hx, N7_3Fin.realPt_zero]; exact c3.symm
        rw [c1 hv ⟨le_rfl, zero_le_one⟩ h2, hφ.zero] at ev
        exact h0.ne ev
      · rw [h1] at e4
        refine c4 hj x' hx (by rw [e4]; exact hwr) ?_ ⟨v, hv, h1⟩
        rw [e4]
        show |w.im - (mark I j + m j * w.re)| < _
        rw [hwr, mul_zero, add_zero]; nlinarith [mul_pos hη hs]
  · have h5 : K.run (σ * u) = K.run 0 := by rw [← hw', hwy, e, x3]
    exact h0.ne' (x2 ⟨h0.le, hlt.le.trans hσI.2⟩ ⟨le_rfl, zero_le_one⟩ h5)

/-- **`OpeningStep` from its two parts.** -/
theorem openingStep_of (hF : FieldStep) (hC : CoverStep) (hS : ShortStep) : OpeningStep := by
  intro p I m η hp hI hs hm hη hR j T hT F hFc
  have hM : 0 < I.modulus := hI.2.2.2.1
  have h1 : ∀ᵐ h ∂I.gaussian p, Touch I m η j (F (stripRead p I j (bandWin I m η j) h)) := by
    refine ae_strip' hF hp hI hs hm hη hR hT (P := fun k => Touch I m η j (F k)) ?_
    filter_upwards [ae_touch hp hM hη hR hT, hFc.2] with x x1 x2
    rw [x2]; exact x1
  cases j
  · filter_upwards [h1] with h h2 A hA t u ht hu hc hst
    have hrun : A.run t = (F (stripRead p I false (bandWin I m η false) h)).run u := by
      have := run_common ⟨ht.le, hc.1.2.le⟩ ⟨hu.le, hc.2.1.2.le⟩ hc.2.2 (s := 1) ⟨zero_le_one, le_rfl⟩
      simpa using this
    exact absurd (h2 u ⟨hu, hc.2.1.2⟩ (hrun ▸ hst)).2.1 (by simp)
  have hcov : ∀ᵐ h ∂I.gaussian p, ∀ c ε y : ℚ, 0 < (ε:ℝ) → 2 * (ε:ℝ) < min π I.modulus → |(y:ℝ) - (c:ℝ)| < (ε:ℝ) →
      (edgeWord p I true c ε y).ready → (I.edgeLine p true c ε y h).Simple ∧ ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ,
        (I.edgeLine p true c ε y h).run τ = pt (y₀ * Complex.I) → I.driver < y₀ → y₀ < I.driver + fullTurn → y₀ ≠ I.force →
      |y₀ - (c:ℝ)| < (ε:ℝ) ∧ ∀ r : ℝ, 0 < r → ∃ y' : ℚ, |(y':ℝ) - y₀| < r ∧ |(y':ℝ) - (c:ℝ)| < (ε:ℝ) ∧ (edgeWord p I true c ε y').ready ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
          ((I.edgeLine p true c ε y h).part a b).subarc ((I.edgeLine p true c ε y' h).through (capOut y' r)) := by
    simp only [ae_all_iff]
    intro c ε y k1 k2 k3 k4
    exact hC p I hp hI c ε y k1 k2 k3 k4
  have hsh : ∀ᵐ h ∂I.gaussian p, ∀ c ε y r : ℚ, 0 < (ε:ℝ) → 2 * (ε:ℝ) < min π I.modulus → (edgeWord p I true c ε y).ready → 0 < (r:ℝ) →
      |(y:ℝ) - c| + 4 * r < ε → 4 * (r:ℝ) < I.modulus → 4 * (r:ℝ) ≤ |(y:ℝ) - mark I true| →
      |(y:ℝ) - mark I true| + 4 * r * (1 + |m true|) < 3 / 2 * η * I.modulus →
        ApartRays ((I.edgeLine p true c ε y h).through (capOut y r)) (F (stripRead p I true (bandWin I m η true) h)) := by
    simp only [ae_all_iff]
    intro c ε y r k1 k2 k3 k4 k5 k6 k7 k8
    exact hS p I m η hp hI hs hm hη hR T hT F hFc c ε y r k1 k2 k3 k4 k5 k6 k7 k8
  filter_upwards [h1, hcov, hsh] with h h2 h3 h4 A hA t u ht hu hc hst
  have hA' : A.Simple := hA.1
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht, hc.1.2⟩
  have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu, hc.2.1.2⟩
  set G := F (stripRead p I true (bandWin I m η true) h) with hG
  have hrun : A.run t = G.run u := by
    have := run_common ⟨ht.le, ht'.2.le⟩ ⟨hu.le, hu'.2.le⟩ hc.2.2 (s := 1) ⟨zero_le_one, le_rfl⟩
    simpa using this
  obtain ⟨hGs, -, y₀, e₀, d1, d2⟩ := h2 u hu' (hrun ▸ hst)
  obtain ⟨c, ε, y, a, b, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hA.2.2.2.2.2 t ⟨ht.le, ht'.2⟩ hst
  obtain ⟨a0, at', x, rfl⟩ : 0 < a ∧ a < t ∧ ∃ x : ℚ, y = x := by
    rcases k4 with ⟨e, -⟩ | k4
    · exact absurd e ht.ne'
    · exact k4
  have k1' : (0:ℝ) < ε := by exact_mod_cast k1
  obtain ⟨hLs, hL⟩ := h3 c ε x k1' k2 k3 k5
  obtain ⟨τ, hτ, eτ, hcut⟩ := time_in hA' hLs a0.le at' k6 k7.le k8
  have hmk : mark I true = I.force := rfl
  obtain ⟨z1, z2⟩ := abs_lt.1 d1
  obtain ⟨z3, z4⟩ := hR.2.1
  have hηM' : 0 < η * I.modulus := mul_pos hη hM
  rw [hmk] at z1 z2
  obtain ⟨g1, g2⟩ := hL τ hτ y₀ (by rw [eτ, hrun, e₀]) (by nlinarith) (by nlinarith) d2
  -- the radius
  have d3 : 0 < |y₀ - mark I true| := abs_pos.2 (sub_ne_zero.2 d2)
  have q0 : 0 < 5 + 4 * |m true| := by positivity
  have hηM : 0 < η * I.modulus := mul_pos hη hM
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0:ℝ) < min (min ((ε - |y₀ - c|) / 5) (I.modulus / 4))
      (min (|y₀ - mark I true| / 5) (η * I.modulus / 2 / (5 + 4 * |m true|))) from
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by positivity)))
  have r1 : (r:ℝ) < (ε - |y₀ - c|) / 5 := hr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : (r:ℝ) < I.modulus / 4 := hr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : (r:ℝ) < |y₀ - mark I true| / 5 := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have r4 := (lt_div_iff₀ q0).1 (hr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨y', f1, f2, f3, a', b', f4, f5, f6, f7, f8⟩ := g2 r hr0
  obtain ⟨a₁, b₁, w1, w2, w3, w4, w5⟩ := hcut a' b' f4 f5 f6 f7
  have t1 : |(y':ℝ) - c| ≤ |(y':ℝ) - y₀| + |y₀ - c| := abs_sub_le _ _ _
  have t2 : |(y':ℝ) - mark I true| ≤ |(y':ℝ) - y₀| + |y₀ - mark I true| := abs_sub_le _ _ _
  have t3 : |y₀ - mark I true| ≤ |y₀ - (y':ℝ)| + |(y':ℝ) - mark I true| := abs_sub_le _ _ _
  rw [abs_sub_comm y₀ (y':ℝ)] at t3
  have hap := h4 c ε y' r k1' k2 f3 hr0 (by linarith) (by linarith) (by linarith) (by nlinarith)
  -- the same arc, twice: the path itself, and the short line
  have hself : (G.part 0 1).subarc G := ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  exact further_of_rays hA' hGs ht' hu' hc.2.2 w1 w2 w3 w4 le_rfl hu hu'.2 le_rfl (N63_1Fin.subarc_trans w5 f8) hself hap

end IGBlueprint.Lib.N79_1Pos
