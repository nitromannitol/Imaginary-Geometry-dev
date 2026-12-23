import IGBlueprint.Lib.N79_1PdvStp
import IGBlueprint.Lib.N79_1Bew
import IGBlueprint.Lib.N79_1FedPdwCod

/-!
# Second line of node 79.1: `WallCodeT`

The proof of `N79_1FedPdwCod.wallCode` for the word with three marks. `past_congr`: two paths with `Rg` and the same driver up to `s` have the same past up to `s`. `data_codS`: the
measurable line and the families of paths of the past, for either line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pwm

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedBev IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPdw
open IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1FedSnf IGBlueprint.Lib.N79_1Pdv
open IGBlueprint.Lib.N79_1Trw (Rg)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pc measurable_pd stdAe_std stdAe_pair pd_pc cod measurable_cod decode_cod)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N22_1Fin.fldStd
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {s : ℝ≥0}

/-- All paths of a cut start at one point. -/
theorem start_same (hI : I.marked) (ht : TipRead I) {r r' : Radial} (hr : Rg r) (hr' : Rg r') (h0 : r.W 0 = r'.W 0) {A A' : Curve} {τ τ' : ℝ≥0}
    {Pt Pt' : ℝ≥0 → ℂ} (hP : Rp I x r A τ Pt) (hP' : Rp I x r' A' τ' Pt') : Pt 0 = Pt' 0 := by
  obtain ⟨α, -, ha, -, -, -, h3⟩ := ref_edge I hI ht
  obtain ⟨-, hlt, -⟩ := ref_read I hI ht
  have key : ∀ {r : Radial} {A : Curve} {τ : ℝ≥0} {Pt : ℝ≥0 → ℂ}, Rg r → Rp I x r A τ Pt → (Pt 0).re = 0 ∧ α (Pt 0).im = r.W 0 := fun {r A τ Pt} hr hP => by
    have hA := hr.gen
    have hW0 : radialCoverTip r.W 0 = (r.W 0 : ℂ) := N23_1.radialCoverTip_zero hA.cont (hA.gen0 0)
    have hb : (Pt 0).re = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) (hP.re 0 zero_le).1
      obtain ⟨a, b, -⟩ := hP.ins 0 zero_le h
      have := hlt _ a
      rw [b, tip_norm hr.exp, hW0] at this
      simp at this
    refine ⟨hb, ?_⟩
    have := edge_val hA hr.cont hr.exp h3 hP zero_le hb
    rw [hW0] at this
    exact_mod_cast this.symm
  obtain ⟨a, b⟩ := key hr hP
  obtain ⟨a', b'⟩ := key hr' hP'
  exact Complex.ext (a.trans a'.symm) (ha.injective (b.trans (h0.trans b'.symm)))

/-- **The past up to `s` depends only on the driver up to `s`.** -/
theorem past_sub (hI : I.marked) (ht : TipRead I) {r r' : Radial} (hr : Rg r) (hr' : Rg r') (h : EqOn r.W r'.W (Iic s))
    (hl' : ∃ A τ Pt, Rp I x r' A τ Pt) : Past I x r s ⊆ Past I x r' s := by
  rintro w ⟨A, τ, Pt, hP, u, hus, huτ, rfl⟩
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with h0 | h0
  · obtain ⟨A', τ', Pt', hP'⟩ := hl'
    have hu : u = 0 := le_antisymm (hus.trans h0.ge) zero_le
    refine ⟨A', τ', Pt', hP', 0, zero_le, zero_le, ?_⟩
    rw [hu, start_same hI ht hr hr' (h (mem_Iic.2 zero_le)) hP hP']
  · obtain ⟨A', hP'⟩ := rp_other h hP h0
    exact ⟨A', _, Pt, hP', u, hus, le_min huτ hus, rfl⟩

theorem past_congr (hI : I.marked) (ht : TipRead I) {r r' : Radial} (hr : Rg r) (hr' : Rg r') (h : EqOn r.W r'.W (Iic s))
    (hl : ∃ A τ Pt, Rp I x r A τ Pt) (hl' : ∃ A τ Pt, Rp I x r' A τ Pt) : Past I x r s = Past I x r' s :=
  (past_sub hI ht hr hr' h hl').antisymm (past_sub hI ht hr' hr h.symm hl)

/-- The second path has what is used of a path here. -/
theorem rg_of {r : Radial} (h : Rs p I r) : Rg r := ⟨h.gen, h.cont, h.exp⟩

/-- What holds for almost every code, and the measurable data, for either line. -/
theorem data_codS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (s₀ : Bool) :
      ∃ G : Radial → Curve, Measurable G ∧ (∀ᵐ y ∂L (refWordAt p I s₀), Rg y.1 ∧ RefLineAt I x y.1 s₀ (G y.1)) ∧
      (∀ᵐ z ∂(L (refWordAt p I s₀)).map pc, Rg (pd z).1 ∧ RefLineAt I x (pd z).1 s₀ (G (pd z).1)) ∧
      ∀ s : ℚ≥0, ∃ F : Fm, ∀ᵐ z ∂(L (refWordAt p I s₀)).map pc, Is F I x s z := by
  have hPr : IsProbabilityMeasure (L (refWordAt p I s₀)) := hL.1.2 _ (refWordAt_ordered p I hp hI hs ht s₀)
  obtain ⟨G, hG, h0⟩ := N79_1Bew.line_ae hp hI hs ht hx hL s₀
  have h1 : ∀ᵐ z ∂(L (refWordAt p I s₀)).map pc, Rg (pd z).1 ∧ RefLineAt I x (pd z).1 s₀ (G (pd z).1) :=
    N79_1Fed.ae_code (Q := fun y => Rg y.1 ∧ RefLineAt I x y.1 s₀ (G y.1)) (N79_1Sty.cset_aeS hp hI hs ht hL) h0
  refine ⟨G, hG, h0, h1, fun s => ?_⟩
  obtain ⟨α, hα, -, -, -, h2, h3⟩ := ref_edge I hI ht
  obtain ⟨E, f, e1, e2, e3⟩ := N79_1Bew.past_family (Q := (L (refWordAt p I s₀)).map pc) ⟨hI, ht, hx, hα, h3, h2⟩ (h1.mono fun z hz => hz.1) s
  refine ⟨⟨E, f, e1, e2⟩, e3.mono fun z hz w => (hz w).trans ?_⟩
  exact exists_congr fun n => and_congr_right fun _ => exists_congr fun v => dist_eq_zero.symm

/-- **The wall is read from the past.** -/
theorem wallCodeT : WallCodeT := by
  intro p I hp hI hs ht x hx L hL s k o ρ
  have hPr : IsProbabilityMeasure (L (foreWord p I)) := hL.1.2 _ (fore_legal hp hI hs ht).1
  obtain ⟨G, hG, h0', h1, hF⟩ := data_codS hp hI hs ht hx hL true
  have h0 : ∀ᵐ y ∂L (foreWord p I), Rs p I y.1 ∧ RefLineAt I x y.1 true (G y.1) := by
    filter_upwards [ae_rs hp hI hs ht hL, h0'] with y a b using ⟨a, b.2⟩
  obtain ⟨F, h2⟩ := hF s
  have hcs : ∀ᵐ y ∂L (foreWord p I), y.1 ∈ N21_3.Cset := N79_1Sty.cset_aeS (s₀ := true) hp hI hs ht hL
  have hm : AEMeasurable (fun y : DiskPair => code (N79_1FedPsd.pastWall I x y.1 s k o ρ)) (L (foreWord p I)) := by
    refine ((code_ae F k o ρ _).comp_measurable measurable_pc).congr ?_
    filter_upwards [hcs, ae_of_ae_map measurable_pc.aemeasurable h2] with y a b
    have := wq_eq b k o ρ
    rw [pd_pc a] at this
    exact congrArg code this.symm
  refine N26_1Fin.inj_factor (c := id) (d := id) (stdAe_pair hcs) ((measurable_cod (s : ℝ≥0)).comp measurable_fst).aemeasurable hm measurable_id measurable_id
    (.of_forall fun _ => rfl) h0 fun y hy y' hy' e => ?_
  have e1 : N24_2Fin.stp (s : ℝ≥0) y.1 = N24_2Fin.stp (s : ℝ≥0) y'.1 := by
    rw [← decode_cod hy.1.gp.cset hy.1.gp.life, ← decode_cod hy'.1.gp.cset hy'.1.gp.life]
    exact congrArg _ e
  have hW : EqOn y.1.W y'.1.W (Iic (s : ℝ≥0)) := fun u hu => by
    have := congrFun (congrArg Radial.W e1) u
    simpa [N24_2Fin.stp, min_eq_right (mem_Iic.1 hu), min_eq_left (mem_Iic.1 hu)] using this
  obtain ⟨τ, Pt, hP⟩ := RefLineAt.path hy.2
  obtain ⟨τ', Pt', hP'⟩ := RefLineAt.path hy'.2
  show code (N79_1FedPsd.pastWall I x y.1 s k o ρ) = code (N79_1FedPsd.pastWall I x y'.1 s k o ρ)
  unfold N79_1FedPsd.pastWall
  rw [past_congr hI ht (rg_of hy.1) (rg_of hy'.1) hW ⟨_, _, _, hP⟩ ⟨_, _, _, hP'⟩]

end IGBlueprint.Lib.N79_1Pwm
