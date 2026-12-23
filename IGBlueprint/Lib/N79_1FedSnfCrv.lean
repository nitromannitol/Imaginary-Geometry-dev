import IGBlueprint.Lib.N79_1FedSnfBas
import IGBlueprint.Lib.N79_1FedSnfFib
import IGBlueprint.Lib.N79_1RefCurve
import IGBlueprint.Lib.N47_3FinEar

/-!
# Second line of node 79.1: the curve of the second line

`fore_curve`: the path of `foreWord p I`, read in the strip and stopped at a level (statement and proof of the other group, `79.1/SecondLine.lean`, with
`N79_1F.ae_forceWord` for the open `force_tip`). `extend`: a line `A` with `RefPath I x r A` is a first piece of this curve for each level beyond `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1FedSnd (RefLineAt)

/-- the radial path of the second word, read back in the strip and stopped at the level `x` -/
theorem fore_curve (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (foreWord p I),
      (G r).Simple ∧ (G r).start = I.start true ∧ (G r).finish ∈ I.strip ∧ (G r).trace ⊆ I.strip ∪ I.base ∧
      (G r).finish ∈ QLines.level x ∧ (G r).firstTime (QLines.level x) = 1 ∧ RefPath I x r (G r) := by
  obtain ⟨hR, hL⟩ := N79_1FedSnd.weights_gt p hp
  have hxw := Ioo_subset_Icc_self (gap_mem' hI hs ht)
  obtain ⟨hg, hst, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨α, hα, hanti, hαper, hαd, -, hlim⟩ := ref_edge I hI ht
  obtain ⟨hd, h1, hper, hinj, himg, hcpt, hmod, harg, hargOf⟩ := ref_read I hI ht
  have hforce : α I.force = refForce I := by
    have hSeq : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus} := rfl
    have hm : 0 < I.modulus := hI.2.2.2.1
    have : (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [hSeq]
      have e : {w : ℂ | w.re ∈ Ioo 0 I.modulus} = Ioo 0 I.modulus ×ℂ (univ : Set ℝ) := by
        ext w; simp [Complex.mem_reProdIm]
      rw [e, Complex.closure_reProdIm, closure_Ioo hm.ne, closure_univ]
      exact ⟨by simp [hm.le], trivial⟩
    exact (hlim I.force).limUnder_eq.symm
  have htip : ∀ᵐ r ∂radial p.q 0 (foreWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W ∧
      Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      Function.Injective (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * IGBlueprint.Lib.N23_1.radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = α I.force := by
    rw [hforce]
    exact N79_1F.ae_forceWord hp.1 hR hL hxw
  obtain ⟨G, hG, hae⟩ := IGBlueprint.Lib.N79_1RefCurve.ref_curve_path hg hx
    (rfl : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus}) hd h1 hper hinj himg hcpt hα hanti hαper harg hargOf
    hlim hmod (logPoint_cont I hI) (logPoint_domain I hI hg hst) (fun w _ => rfl) htip
  refine ⟨G, hG, (hae.and htip).mono fun r hr => ?_⟩
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, -, τ, hτ, Pt, hPc, hPi, hPu, hGe, -⟩, -, hcov, -, hexp, -⟩ := hr
  refine ⟨r1, r2, r3, r4, r5, r6, τ, hτ, Pt, hPc, hPi, fun u hu => ⟨(hPu u hu).1, (hPu u hu).2.1⟩, ?_, hcov, hGe⟩
  intro u hu h1
  refine lt_of_le_of_ne (hPu u hu).1.1 fun h0 => ?_
  have h2 := ((hPu u hu).2.2 h0.symm).1
  rw [← hexp u, Complex.norm_exp] at h1
  simp [Complex.mul_re, h2] at h1

/-- The same as a line `RefLineAt`. -/
theorem fore_line {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (foreWord p I), RefLineAt I x r true (G r) := by
  obtain ⟨G, hG, h⟩ := fore_curve p I hp hI hs ht x hx
  refine ⟨G, hG, h.mono fun r hr => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
  exact ⟨h1, h2, h3, h4, h5, h6, fun e => absurd e (by simp), h7⟩

variable {I : AnnularCut} {x x₂ : ℝ} {r : Radial} {A G : Curve} {τ : ℝ≥0} {Pt : ℝ≥0 → ℂ}

theorem RefPath.rp (h : RefPath I x r A) : ∃ τ Pt, Rp I x r A τ Pt := by
  obtain ⟨τ, hτ, Pt, a1, a2, a3, a4, -, a6⟩ := h
  exact ⟨τ, Pt, hτ, a1, a2, fun u hu => (a3 u hu).1, fun u hu => (a3 u hu).2, a4, a6⟩

/-- **The line is a first piece of the line at a further level.** -/
theorem extend (hI : I.marked) (ht : TipRead I) (hA : N23_1Fin.AllGen r.W) (hP : Rp I x r A τ Pt) (hx : x < x₂) (hG : RefLineAt I x₂ r true G) :
    ∃ b ∈ Ioo (0:ℝ) 1, A = G.part 0 b := by
  obtain ⟨τ₂, Pt₂, hP₂⟩ := hG.path
  have hw : Rp I x₂ r A τ Pt := ⟨hP.pos, hP.cont, hP.inj, fun u hu => ⟨(hP.re u hu).1, (hP.re u hu).2.trans hx.le⟩, hP.ins, hP.bd, hP.eq⟩
  have hlt : τ < τ₂ := by
    by_contra hcon
    have hle := not_lt.1 hcon
    have h1 := path_eq hI ht hA hP₂ hw hle (⟨zero_le, le_rfl⟩ : τ₂ ∈ Icc 0 τ₂)
    obtain ⟨φ, hφ⟩ := hP₂.clock
    have h2 := hφ ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    rw [N46_1.iso_one] at h2
    have h3 : G.finish = pt (Pt₂ τ₂) := by
      refine Eq.trans h2 ?_
      show pt (Pt₂ ((1:ℝ).toNNReal * τ₂)) = _
      rw [Real.toNNReal_one, one_mul]
    obtain ⟨z, hz, e⟩ := hG.2.2.2.2.1
    rw [h3] at e
    have h4 : (Pt₂ τ₂).re = x₂ := by rw [← OnePoint.coe_injective e]; exact hz
    rw [h1] at h4
    linarith [(hP.re τ₂ hle).2]
  obtain ⟨b, b1, b2, b3⟩ := piece_zero hP₂ (b := τ) (by exact_mod_cast hP.pos) (by exact_mod_cast hlt)
  refine ⟨b, ⟨b1, b2⟩, ?_⟩
  rw [b3, hP.eq]
  refine N46_1.ofFun_congr fun w hw' => ?_
  have e : ((τ : ℝ) * w).toNNReal = w.toNNReal * τ := by
    rw [mul_comm, Real.toNNReal_mul hw'.1, Real.toNNReal_coe]
  show pt (Pt _) = pt (Pt₂ _)
  rw [e]
  exact congrArg pt (path_eq hI ht hA hw hP₂ hlt.le (hP.mul_le hw'))

end IGBlueprint.Lib.N79_1FedSnf
