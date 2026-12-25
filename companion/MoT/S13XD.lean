import MoT.S13XB
import MoT.S13XC

/-!
# 13.X, part D: "the cut matches" is kept by the mirror
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13X

open MoT.Anc MoT.Sk13
open IGBlueprint.Lib.N72_8Fin.Mi (fM)

variable {γ : ℝ}

theorem bankPos_flip {r : RawChain HField} {m : ℕ} (hm : (r m).isSome) (s : Side) (x : ℝ) :
    bankPos γ (r.map flip) s m x = bankPos γ r s.opp m x := by
  unfold bankPos
  rw [prefix_flip, flip_fieldAt hm, bankLen_flip]

/-- The seam: the two chains and the two banks are exchanged. -/
theorem matched_mir {d e : CutData} {s t : Side} (h : Matched γ d s e t) : Matched γ (mD e) t.opp (mD d) s.opp := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : ∀ {d : CutData} {m}, ((mD d).out m).isSome → (d.out m).isSome := fun {d m} hm => by rwa [← flip_isSome d.out m]
  have hb : ∀ {d : CutData} {m} (_ : ((mD d).out m).isSome) (s : Side) (x : ℝ), bankPos γ (mD d).out s.opp m x = bankPos γ d.out s m x :=
    fun {d m} hm s x => by rw [show (mD d).out = d.out.map flip from rfl, bankPos_flip (hs hm), opp_opp]
  refine ⟨fun m x hm hx => ?_, fun m x hm hx => ?_, fun m m' x y hm hm' hx hy => ?_⟩
  · rw [hb hm]; exact h2 m x (hs hm) hx
  · rw [hb hm]; exact h1 m x (hs hm) hx
  · rw [hb hm, hb hm', eq_comm (b := bankPos γ d.out s m' y), ← h3 m' m y x (hs hm') (hs hm) hy hx]
    show (e.idx m = d.idx m' ∧ (e.piece m).u t.opp.opp x = (d.piece m').u s.opp.opp y) ↔ _
    rw [opp_opp, opp_opp, eq_comm, eq_comm (a := (e.piece m).u t x)]

theorem outer_mir (F : SphereMap) (s : Side) (B : Set ℝ) : outerImage (fM F) s B = Neg.neg ⁻¹' outerImage F s.opp B := by
  ext v
  refine exists_congr fun x => and_congr_right fun _ => ?_
  show mirror (F (mirror (realPt (s.sign * x)))) = realPt v ↔ F (realPt (s.opp.sign * x)) = realPt (-v)
  rw [mir_real, show -(s.sign * x) = s.opp.sign * x by rw [sign_opp]; ring, ← mir_real, ← mir_inj, Lib.N1_1.mirror_mirror]

theorem realTrace_mir (c : Curve) : (c.map mirror).realTrace = Neg.neg ⁻¹' c.realTrace := by
  ext x
  show realPt x ∈ (c.map mirror).trace ↔ realPt (-x) ∈ c.trace
  rw [← Lib.N15_5.mirror_trace_iff (c := c), mir_real, neg_neg]

theorem finiteTrace_mir (c : Curve) : (c.map mirror).finiteTrace = sg ⁻¹' c.finiteTrace := by
  ext z
  show pt z ∈ (c.map mirror).trace ↔ pt (sg z) ∈ c.trace
  rw [← Lib.N15_5.mirror_trace_iff (c := c), Lib.N1_1.mirror_pt]
  show _ ↔ pt (sg (sg z)) ∈ _
  rw [sg_sg]

theorem image_mC (f : ℂ → ℂ) (B : Set ℂ) : sg ⁻¹' (mC f '' B) = f '' (sg ⁻¹' B) := by
  ext w
  constructor
  · rintro ⟨z, hz, e⟩
    exact ⟨sg z, by rwa [mem_preimage, sg_sg], sg_inj e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨sg z, hz, by simp only [mC, sg_sg]⟩

/-- **"The cut matches" in the mirror.** -/
theorem matches_mir {r : RawChain (Dec hWin 1)} {d : Side → CutData} (h : Matches γ r d) : Matches γ (mR r) fun s => mD (d s.opp) where
  seam := matched_mir h.seam
  outer s m l' g hg l h' c hr B hB hBm := by
    obtain ⟨g0, h1, rfl⟩ := flip_some hg
    obtain ⟨⟨h0, c0⟩, h2, h3⟩ := map_some hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    rw [bankLen_flip, h.outer s.opp m l' g0 h1 l h0 c0 h2 B hB hBm, qLen_flip, neg_map_apply]
    congr 1
    show _ = Neg.neg ⁻¹' outerImage (fM _) s B
    rw [outer_mir]
    ext x; simp only [mem_preimage, neg_neg]
  contact i l h' c hr := by
    obtain ⟨⟨h0, c0⟩, h2, h3⟩ := map_some hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    obtain ⟨a1, a2⟩ := h.contact i l h0 c0 h2
    refine ⟨by rw [qLen_flip]; exact vagueR_mir (mir_flip h0) (by rwa [neg_zero_compl]), ?_⟩
    rw [qLen_flip, neg_map_apply]
    show qLen γ h0 (Neg.neg ⁻¹' ((c0 0).map mirror).realTrace) = 0
    rw [realTrace_mir]
    refine Eq.trans ?_ a2
    congr 1; ext x; simp only [mem_preimage, neg_neg]
  area s m l' g hg l h' c hr B hB hBm := by
    obtain ⟨g0, h1, rfl⟩ := flip_some hg
    obtain ⟨⟨h0, c0⟩, h2, h3⟩ := map_some hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    rw [qArea_flip, sg_map_apply, h.area s.opp m l' g0 h1 l h0 c0 h2 (sg ⁻¹' B)
      (show sg ⁻¹' B ⊆ H from fun z hz => (mi_half z).2 (hB hz)) (sg_meas hBm), qArea_flip, sg_map_apply]
    show _ = qArea γ h0 (sg ⁻¹' (localCoord (fM _) '' B))
    rw [lc_mir, image_mC]
  lost i l h' c hr := by
    obtain ⟨⟨h0, c0⟩, h2, h3⟩ := map_some hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    obtain ⟨a1, a2⟩ := h.lost i l h0 c0 h2
    refine ⟨by rw [qArea_flip]; exact vague_mir mi_half (mir_flip h0) a1, ?_⟩
    rw [qArea_flip, sg_map_apply]
    show qArea γ h0 (sg ⁻¹' ((c0 0).map mirror).finiteTrace) = 0
    rw [finiteTrace_mir]
    refine Eq.trans ?_ a2
    congr 1; ext x; simp only [mem_preimage, sg_sg]
  diffuse s m l' g hg t := by
    obtain ⟨g0, h1, rfl⟩ := flip_some hg
    rw [bankLen_flip]
    exact h.diffuse s.opp m l' g0 h1 t.opp

/-- The mirror keeps "the lists exist, and every cut matches". -/
theorem cut_mir {r : RawChain (Dec hWin 1)} (hr : GoodC r) (h : (∃ d, IsCut γ r d) ∧ ∀ d, IsCut γ r d → Matches γ r d) :
    (∃ d, IsCut γ (mR r) d) ∧ ∀ d, IsCut γ (mR r) d → Matches γ (mR r) d := by
  obtain ⟨⟨d, hd⟩, h1⟩ := h
  refine ⟨⟨_, isCut_mir hr hd⟩, fun d hd => ?_⟩
  have h2 := isCut_mir (goodC_mir hr) hd
  rw [mR_mR] at h2
  have h3 := matches_mir (h1 _ h2)
  simpa only [opp_opp, mD_mD] using h3

end MoT.S13X
