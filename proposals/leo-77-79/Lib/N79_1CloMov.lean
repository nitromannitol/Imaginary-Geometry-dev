import IGBlueprint.Lib.N79_1CloLoc
import IGBlueprint.Lib.N50_2FinEjn
import IGBlueprint.Lib.N48_3FinClk
import IGBlueprint.Lib.GaTransport79

/-!
# Node 79.1, `CutLocal`: a line moved to another field

`follows_move`: an initial piece of a line which stays off `K` follows every field which agrees with the first one off `K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1PosSta (E)

variable {p : PairParameters} {I : AnnularCut} {K : Set ℂ} {h h' : Fld I.window}

/-- Near a point of the left side of the strip which is not read in `K`, nothing is read in `K`. -/
theorem free_near (hI : I.marked) (hK : IsCompact K) {w : ℂ} (hw : w.re ∈ Ico 0 I.modulus) (hn : I.logPoint w ∉ pt '' K) :
    ∃ N ∈ 𝓝 w, N ∩ I.openStrip ⊆ Free I K := by
  have hc := (IGBlueprint.QGrow.strip_facts I hI).cont w ⟨hw.1, hw.2.le⟩
  have hcl : IsClosed (pt '' K) := (hK.image OnePoint.continuous_coe).isClosed
  have h1 : ∀ᶠ v in 𝓝[{w : ℂ | w.re ∈ Icc 0 I.modulus}] w, I.logPoint v ∉ pt '' K := hc.eventually (hcl.isOpen_compl.mem_nhds hn)
  obtain ⟨N, hN, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  refine ⟨N, hN, fun v hv => ⟨hv.2, fun h3 => ?_⟩⟩
  have hv2 : v.re ∈ Ioo 0 I.modulus := hv.2
  refine h2 ⟨hv.1, ⟨hv2.1.le, hv2.2.le⟩⟩ ?_
  exact ⟨E I v, h3, (I.logPoint_read hI).1 v hv.2⟩

/-- A shorter piece, in the clock of an initial piece. -/
theorem short_piece {A R : Curve} (hA : A.Simple) {T : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) {t a b : ℝ} (ha : 0 ≤ a) (hat : a ≤ T * t) (ht : t < 1)
    (htb : T * t < b) (hab : a < b) (hb : b < 1) (hs : (A.part a b).subarc R) :
    ∃ b' : ℝ, t < b' ∧ b' < 1 ∧ ((A.part 0 T).part (a / T) b').subarc R := by
  have hT0 := hT.1
  have htT : T * t < T := by nlinarith
  set m := min b ((T * t + T) / 2) with hm
  have h1 : T * t < m := lt_min htb (by linarith)
  have h2 : m < T := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨m / T, (lt_div_iff₀ hT0).2 (by linarith), (div_lt_one hT0).2 h2, ?_⟩
  rw [N50_2Fin.TailE.part_part A ⟨hT0.le, hT.2.le⟩ ⟨div_nonneg ha hT0.le, (div_le_one hT0).2 ((hat.trans htT.le))⟩
    ⟨div_nonneg (ha.trans (hat.trans h1.le)) hT0.le, (div_le_one hT0).2 h2.le⟩, mul_div_cancel₀ _ hT0.ne', mul_div_cancel₀ _ hT0.ne']
  exact N79_1Graphs.subarc_shorten hA ha (hat.trans_lt h1) (min_le_left _ _) hb.le hs

theorem follows_move (hI : I.marked) (hK : IsCompact K) (e : restrictField (off I K) h = restrictField (off I K) h') {s : Bool}
    {A : Curve} (hA : A.Simple) (hF : FollowsNear p I h s A) (htr : A.trace ⊆ I.strip ∪ I.base) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1)
    (hoff : ∀ t ∈ Icc (0:ℝ) T, I.logPoint (value (A.run t)) ∉ pt '' K) : I.follows p h' s (A.part 0 T) := by
  have hT0 := hT.1
  have hTI : T ∈ unitInterval := ⟨hT.1.le, hT.2.le⟩
  have hM : 0 < I.modulus := hI.2.2.2.1
  have near : ∀ t ∈ Icc (0:ℝ) T, ∃ N ∈ 𝓝 (value (A.run t)), N ∩ I.openStrip ⊆ Free I K := fun t ht => by
    refine free_near hI hK ?_ (hoff t ht)
    rcases htr ⟨t, ⟨ht.1, ht.2.trans hT.2.le⟩, rfl⟩ with ⟨w, hw, e'⟩ | ⟨w, hw, e'⟩
    · rw [← e']; exact ⟨hw.1.le, hw.2⟩
    · rw [← e']; show w.re ∈ _; rw [show w.re = 0 from hw]; exact ⟨le_rfl, hM⟩
  constructor
  · intro t ht hst
    have hTt : T * t ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hT0 ht.1, by nlinarith [ht.1, ht.2, hT.2]⟩
    rw [N48_3Fin.part_run A hTI ⟨ht.1.le, ht.2.le⟩] at hst
    obtain ⟨N, hN, hNF⟩ := near (T * t) ⟨hTt.1.le, by nlinarith [ht.2]⟩
    obtain ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hF.1 (T * t) hTt hst N hN
    obtain ⟨b', g1, g2, g3⟩ := short_piece hA hT h9.le h10.le ht.2 h11 (h10.trans h11) h12 h13
    have hη : (η : ℝ) < ε := by exact_mod_cast h4
    have hO : ball c (η : ℝ) ⊆ Free I K := fun w hw => by
      have hw' : w ∈ ball c (ε : ℝ) := ball_subset_ball hη.le hw
      refine hNF ⟨h8 hw', ?_⟩
      have h14 : pt w ∈ I.strip := h7 (mem_image_of_mem pt (by rw [show points (win (ball c (ε:ℝ))) = ball c ε from isOpen_ball.interior_eq]; exact hw'))
      obtain ⟨w', hw1, hw2⟩ := h14
      rw [← OnePoint.coe_injective hw2]; exact hw1
    refine ⟨c, z, δ, η, ε, a / T, b', h1, h2, h3, h4, h5, h6, h7, div_pos h9 hT0, (div_lt_iff₀ hT0).2 (by linarith), g1, g2, ?_⟩
    rw [← localRay_eq hI hK.isClosed e s _ _ z (by linarith) hO]
    exact g3
  · intro t ht hst
    have hTt : T * t ∈ Ico (0:ℝ) 1 := ⟨mul_nonneg hT0.le ht.1, by nlinarith [ht.1, ht.2, hT.2]⟩
    rw [N48_3Fin.part_run A hTI ⟨ht.1, ht.2.le⟩] at hst
    obtain ⟨N, hN, hNF⟩ := near (T * t) ⟨hTt.1, by nlinarith [ht.2]⟩
    obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hF.2 (T * t) hTt hst N hN
    have ha : 0 ≤ a ∧ a ≤ T * t := by
      rcases h5 with ⟨h, h', -⟩ | ⟨h, h', -⟩
      · rw [h', h]; exact ⟨le_rfl, le_rfl⟩
      · exact ⟨h.le, h'.le⟩
    obtain ⟨b', g1, g2, g3⟩ := short_piece hA hT ha.1 ha.2 ht.2 h7 (ha.2.trans_lt h7) h8 h9
    have hε : (0:ℝ) < ε := by exact_mod_cast h1
    refine ⟨c, ε, y, a / T, b', h1, h2, h3, ?_, h6, g1, g2, ?_⟩
    · rcases h5 with ⟨h, h', h''⟩ | ⟨h, h', h''⟩
      · refine Or.inl ⟨?_, by rw [h', zero_div], h''⟩
        rcases mul_eq_zero.1 h with h0 | h0
        · exact absurd h0 hT0.ne'
        · exact h0
      · exact Or.inr ⟨div_pos h hT0, (div_lt_iff₀ hT0).2 (by linarith), h''⟩
    · rw [← edgeLine_eq hI hK.isClosed e s y (h2.trans_le (min_le_left _ _)) fun ζ hζ hζ' => hNF ⟨h4 ζ hζ hζ', ?_⟩]
      · exact g3
      · have h10 : (-Complex.I * ζ).re = ζ.im := by simp
        have h11 : ζ.im ≤ ‖ζ + ((c:ℝ):ℂ)‖ := by
          have := Complex.abs_im_le_norm (ζ + ((c:ℝ):ℂ))
          rw [Complex.add_im, Complex.ofReal_im, add_zero] at this
          exact (le_abs_self _).trans this
        show (-Complex.I * ζ).re ∈ Ioo 0 I.modulus
        rw [h10]
        have h12 := h2.trans_le (min_le_right _ _)
        exact ⟨hζ, by linarith⟩

end IGBlueprint.Lib.N79_1Clo
