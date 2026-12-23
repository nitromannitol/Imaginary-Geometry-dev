import IGBlueprint.Lib.N37_4FinTipSmp
import IGBlueprint.Lib.N37_4FinTipKer
import IGBlueprint.Lib.N37_4FinHtsMat
import IGBlueprint.Lib.N37_4FinTipRun

/-!
# Node 37.4: the path in the views at the tip, from the partner chords

`tipTrace_from : RefStep → TipTrace`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin

variable {p : Seed} {U C : Window} {a : Ray} {S : PrefixStop} {J : Measure (MaxPair U)} {D₀ : Window → SlitFace}
  {G₀ : (C : Window) → Fld C → Response} {f : ℚ → Ray → ℤ} {w₀ : (V : Oth U a C) → Fld V.1} {c : Curve} {𝒢 : HField → Curve}

/-- What is used of a sample. -/
structure Smpl (p : Seed) (U C : Window) (a : Ray) (S : PrefixStop) (𝒢 : HField → Curve) (y : MaxPair U) : Prop where
  vb : Vb U y.1
  mate : ∀ T ∈ Alive U y.1, ∃ e, Mate U y.1 T e
  ref : Ev U C S y.1 → ∀ (n : ℕ) (i : Chx), Tt U C S y.1 < Ray.endTime U y.1 n → IdxAt p U C a y.1 n (Tt U C S y.1) i →
    ∃ a' k t, Ptn p 𝒢 i (y.1 n) y.2 (Tt U C S y.1) (Ray.endTime U y.1 n) a' k t

/-- **The path in a view, in one fibre.** -/
theorem trace_fibre (h : Fib p U a J) (hq : flowing p.q) (hρ : -2 < p.ρ) (hD : SlitFace.decomposition p U a D₀) (hC : Face U a C) (hS : S.Valid)
    {κ : Measure (Reply C)} [IsProbabilityMeasure κ] (hκ : ∀ᵐ x ∂κ, ∃ y, Src p U C a S D₀ G₀ f w₀ c x y ∧ Smpl p U C a S 𝒢 y)
    (hB : Greenian (Rm C c)) {M : Fld C} (hg : GreenGiven κ ⊥ Prod.snd (fun _ => M) fun _ => points (Rm C c)) (hM : HarmonicDist M (points (Rm C c)))
    {v : SlitView} (hv : v.atTip (Rm C c) c) {φ : ℝ} {L : ℂ → ℂ} {α : ℂ → ℝ} (hb : bankHeights v p φ 0 0 L α M) : traced v p φ 0 0 L α c κ := by
  intro N hN hNI G hG
  obtain ⟨x₀, y₀, s₀, -⟩ := hκ.exists
  have hT₀ := s₀.hit hS
  have hbt₀ := s₀.bt hC hS
  set T := Tt U C S y₀.1 with hT
  have h0U : (0 : ℂ) ∈ points U := by
    rw [← s₀.ok.rg.ex.2]; exact mem_iUnion.2 ⟨0, (s₀.ok.rg.ex.1 0).1.1⟩
  obtain ⟨n, hn, hV, hW⟩ := exists_room s₀.ok.gd.fine hC.le h0U hT₀.1 (by rw [hbt₀]; exact hv) hN hNI
  have hCadm : LQGMetric.ZBAdmissible C := InteractingSLE.GFF.zbAdmissible_mono hC.le h.adm
  filter_upwards [hκ, view_sample hq hCadm (rm_le C c) hB hv.1 hb hM hg hN hNI (ae_bgood (E := (y₀.1 n).absolute T) (T := T) (v := v) hq hN hG)]
    with x ⟨y, s, hy⟩ ⟨w, hw, hk⟩
  obtain ⟨e1, e2⟩ := s₀.same s hD hC h.opn hS
  rw [← hT] at e1 e2
  have hTy := s.hit hS
  have hbt := s.bt hC hS
  have href := hy.ref s.ev n
  rw [e1] at hTy hbt href
  have hny : T < Ray.endTime U y.1 n := exit_lt s₀.ok.gd.fine s.ok.gd.fine e2 hn
  have hEy : (y.1 n).absolute T = (y₀.1 n).absolute T := (congrFun e2 n).symm
  have hVy : (y.1 n).trace T ⊆ points (exhauster U n) := by
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · exact hV (Or.inl rfl)
    · rw [abs_eta hEy hu]; exact hV (Or.inr ⟨u, hu, rfl⟩)
  have h1 := end_one (n := n) (E := (y₀.1 n).absolute T) h hq hρ s.ok.gd s.ok.rg hy.vb (hy.mate T hTy.1.1) hC hTy.1 hTy.2.2.2 (by rw [hbt]; exact hv) hN hNI
    hny hVy hW hEy (fun i hi => href i hny hi) hb.1 hw (by rw [s.fld]; exact hk)
  rw [hbt, s.fld, s.part hC hS] at h1
  exact h1

/-- **`TipTrace` from the partner chords.** -/
theorem tipTrace_from (hRef : RefStep) : TipTrace := by
  unfold TipTrace TipFib
  refine @AeLaw.of_can _ ?_
  intro p U θ m Q hstd hd K hK
  have hQ := isProb hd
  have hs := N37_2Fin.samples_sv hd
  have hp : p.good := hs.1
  have hq : flowing p.q := ⟨hs.1.1, hs.2.1⟩
  obtain ⟨𝒢, h𝒢⟩ := exists_grd hq
  have hF : ∀ᵐ z ∂Q, _ := ae_of_ae_map measurable_fst.aemeasurable (ae_fibre faceStep passStep measStep fieldStep (localStep passStep) hd hK)
  filter_upwards [ae_fib' hd hK, hF, fibre_can hK (R := fun z => Vb U z.2.1) (ae_vb_can hd),
    fibre_can hK (R := fun z => ∀ T ∈ Alive U z.2.1, ∃ e, Mate U z.2.1 T e) (ae_mates (can U p θ) m Q hd), hRef p U θ m Q hd K hK] with z h hf hvb hmt href
  obtain ⟨D₀, G, F⟩ := hf
  intro d hdv hni h0 S hS K' hK'
  have hC : Face U z.1 d.C := hdv.1
  have hr : ∀ C, Face U z.1 C → Measurable fun h : Fld U => restrictField C h := fun C hC => N2_3R.measurable_restrictField hC.le
  obtain ⟨i, hok⟩ := ae_tok h F
  have hsm : ∀ᵐ y ∂K z.1, Smpl p U d.C z.1 S 𝒢 y := by
    filter_upwards [hvb, hmt, href d.C S hC hS 𝒢 h𝒢] with y k1 k2 k3 using ⟨k1, k2, k3⟩
  obtain ⟨w₀, hw⟩ := tip_fibre h F hr hC h0 hS hsm hK' hok
  filter_upwards [hw, hK'.2.2.2.1] with c h1 h2 M hM v hv L α hb
  refine trace_fibre h hq hp.2 F.dec hC hS h1 ⟨?_, ?_⟩ hM.1 hM.2 hv hb
  · obtain ⟨x, hx⟩ := hv.1.2.2.2.2.1.2.1.2.nonempty
    obtain ⟨w, hw, -⟩ := hx
    exact ⟨w, hv.1.1 hw⟩
  · exact InteractingSLE.GFF.zbAdmissible_mono ((rm_le d.C c).trans hC.le) h.adm

end IGBlueprint.Lib.N37_4Fin
