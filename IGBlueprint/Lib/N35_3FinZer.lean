import IGBlueprint.Lib.N35_3FinZerOpen

/-!
# Node 35.3: two radial branches of one field agree near the start

* `radial_reads`: almost surely the first piece of a radial branch in the window of a valid opening is read from the local
  field by every graph over the reference law of the chordal word of the opening. With `first_piece_unique` this compares
  the branch with any follower whose local field and first piece have that reference law, also a chordal graph.
* `zero35Fifty`: two branches of one field, seen from two targets, agree as long as the first one stays in the cap of radius
  `(1-|T 0|)/50` at the tip.
* `zero35Z`: the same with the cap of radius `(1-|T 0|)/100`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N35_3Zer

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

theorem regular_reg {o : Opening} {r : Radial} (h : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0) ∧
    Continuous r.W ∧ r.W 0 = o.a.w) : Reg o r := ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.2.2⟩

theorem aemeasurable_read {K : ℝ} (hK : 0 < K) {o : Opening} (hv : o.valid) (ht : -2 < o.a.total) (C : ℝ) :
    AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField K 0 C x.2)) (diskK K 0 C o.a) := by
  refine ⟨fun x => (N24_1.cutM o x.1, o.localField K 0 C x.2),
    ((N24_1.measurable_cutM o).comp measurable_fst).prodMk ((measurable_localField hv K C).comp measurable_snd), ?_⟩
  filter_upwards [ae_regular hK hv.1 ht C] with x hx
  exact Prod.ext (N24_1.cutM_eq hv.2.1 hv.2.2.1 hx.2.1 hx.1 hx.2.2.2.1 hx.2.2.2.2) rfl

/-- **Every graph over the reference law reads the first piece of the radial branch.** -/
theorem radial_reads {K : ℝ} (hK : 0 < K) {o : Opening} (hv : o.valid) (ht : -2 < o.a.total) (C : ℝ)
    {G : Fld (hCap (2 * o.R)) → Curve} (hG : ∀ᵐ x ∂o.reference K, G x.2 = x.1) :
    ∀ᵐ x ∂diskK K 0 C o.a, G (o.localField K 0 C x.2) = o.cut x.1 :=
  ae_of_ae_map (aemeasurable_read hK hv ht C)
    ((n24_1.2 K 0 C o hK hv).1.2.1.1.ae_le hG)

variable {a a' : CircleWord} {C C' θ : ℝ} {c : ℂ} {L : ℂ → ℝ}

/-- **The first pieces of the two branches in a common window are equal.** -/
theorem cuts_agree {K : ℝ} (hK : 0 < K) {z z' : ℂ} {R x : ℝ} (hv : (Opening.mk a z R x).valid)
    (hv' : (Opening.mk a' z' R x).valid)
    (m : Match (Opening.mk a z R x) (Opening.mk a' z' R x) (aut θ c)) (hc : ‖c‖ < 1)
    (ht : -2 < a.total) (ht' : -2 < a'.total) (hs : a.strength K = 0) (hs' : a'.strength K = 0)
    (hL : ContinuousOn L D) (hLT : ∀ d ∈ D, cis (L d) * (‖deriv (aut θ c) d‖ : ℂ) = deriv (aut θ c) d)
    (hh : ∀ d ∈ D, a'.harmonic K C' d = a.harmonic K C (aut θ c d) - chi K * L d)
    (h0 : a'.atGap 0 = a.atGap 0) {F : DiskField → Radial} (hF : DiskVersion K 0 C' a' F) :
    ∀ᵐ y ∂diskK K 0 C a, let r' := F (coordField dWin (aut θ c) L (chi K) y.2)
      (Opening.mk a' z' R x).cut r' = (Opening.mk a z R x).cut y.1 ∧
      Reg (Opening.mk a z R x) y.1 ∧ Reg (Opening.mk a' z' R x) r' ∧ Tendsto r'.tip atTop (𝓝 0) := by
  set o := Opening.mk a z R x
  set o' := Opening.mk a' z' R x
  obtain ⟨G, -, -, hG⟩ := (n24_1.2 K 0 C o hK hv).1.2.2
  have href : o'.reference K = o.reference K := by
    show (paired K o'.word).map _ = (paired K o.word).map _
    rw [m.paired_eq (K := K) (C := C) (C' := C') hK hs hs' hL hLT hh h0]
  have hG' : ∀ᵐ x ∂o'.reference K, G x.2 = x.1 := by rw [href]; exact hG
  have h1 := radial_reads hK hv ht C hG
  have h2 := (radial_reads hK hv' ht' C' hG').and (ae_regular hK hv'.1 ht' C')
  have hin : ∀ d ∈ D, ‖d‖ ≤ 1 := fun d hd => (mem_ball_zero_iff.1 hd).le
  have hl := pair_law (S := autI θ c) hK hv.1 hv'.1 (aut_bij hc) (fun d hd => aut_diff hc (hin d hd))
    (fun d hd => autI_mem hc hd) (fun d hd => autI_diff hc (hin d hd)) (fun d hd => autI_aut hc (hin d hd))
    (fun d hd => aut_autI hc (hin d hd)) hL hh hF
  rw [← hl.2] at h2
  filter_upwards [h1, ae_of_ae_map hl.1 h2, ae_regular hK hv.1 ht C] with y h3 h4 h5
  refine ⟨?_, regular_reg h5, regular_reg h4.2, h4.2.2.2.1⟩
  have h6 := localField_match hv hv' m hs hs' (aut_mem hc) (aut_injOn hc) hL hLT hh h0 y.2
  rw [← h4.1, ← h3]
  exact congrArg G h6

end IGBlueprint.Lib.N35_3Zer

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_3Zer

/-- Two radial branches of one field agree near the start, with the cap of radius `(1-|T 0|)/50`. -/
def Zero35Fifty : Prop :=
  ∀ (K : ℝ) (_ : 4 < K) (a : CircleWord) (C : ℝ) (a' : CircleWord) (C' : ℝ)
    (T : ℂ → ℂ) (L : ℂ → ℝ) (_ : a.legal) (_ : a.total = K-6) (_ : a.strength K = 0)
    (_ : Partner35Z K a C a' C' T L) (F : DiskField → Radial) (_ : DiskVersion K 0 C' a' F),
    ∀ᵐ x ∂diskK K 0 C a, let r' := F (coordField dWin T L (chi K) x.2)
      ∀ q' : ℝ≥0, (∀ y ∈ D, y ∉ x.1.dom q' → ‖y - cis a.w‖ < (1 - ‖T 0‖)/50) →
        ∃ s' ∈ unitInterval, (r'.path.map (sphT35 T)).part 0 s' =
          Curve.ofFun fun s => pt (x.1.tip ((q':ℝ)*s).toNNReal)

/-- **Two branches of one field agree near the start.** -/
theorem zero35Fifty : Zero35Fifty := by
  intro K hK a C a' C' T L ha hat has hp F hF
  have hK0 : 0 < K := by linarith
  obtain ⟨⟨⟨θ, c, hcD, rfl⟩, ha', hat', has', hw, hL, hLT, hh⟩, h0⟩ := hp
  have hc : ‖c‖ < 1 := mem_ball_zero_iff.1 hcD
  change ∀ᵐ x ∂diskK K 0 C a, let r' := F (coordField dWin (aut θ c) L (chi K) x.2)
    ∀ q' : ℝ≥0, (∀ y ∈ D, y ∉ x.1.dom q' → ‖y - cis a.w‖ < (1 - ‖aut θ c 0‖)/50) →
      ∃ s' ∈ unitInterval, (r'.path.map (sphT35 (aut θ c))).part 0 s' =
        Curve.ofFun fun s => pt (x.1.tip ((q':ℝ)*s).toNNReal)
  obtain ⟨z, z', R, x, hv, hv', m, hwin⟩ := exists_openings ha ha' hc hw
  filter_upwards [cuts_agree hK0 hv hv' m hc (by rw [hat]; linarith) (by rw [hat']; linarith) has has' hL hLT hh h0 hF]
    with y ⟨h1, h2, h3, h4⟩ r' q hq
  rw [norm_aut_zero] at hq
  exact common_prefix m (fun d hd => (aut_diff hc (mem_closedBall_zero_iff.1 hd)).continuousAt.continuousWithinAt)
    h2 h3 h4 h1 (time_ge m.geo h2 hq hwin)

/-- The statement with the smaller cap. -/
theorem zero35Z : Zero35Z := by
  intro K hK a C a' C' T L ha hat has hp F hF
  obtain ⟨θ, c, hcD, hT⟩ := hp.1.1
  have hc : ‖T 0‖ < 1 := by
    rw [hT]
    show ‖aut θ c 0‖ < 1
    rw [norm_aut_zero]; exact mem_ball_zero_iff.1 hcD
  filter_upwards [zero35Fifty K hK a C a' C' T L ha hat has hp F hF] with x hx r' q hq
  exact hx q fun y hy hy' => (hq y hy hy').trans_le (by linarith)

end IGBlueprint.Lib.N35_3
