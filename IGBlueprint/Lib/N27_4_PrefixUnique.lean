import IGBlueprint.Lib.N27_4TwoSlitChain
import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N29_4HullEquality

/-!
# Node 27.4: deterministic uniqueness of a positive cut (cards 73 and 74)

Two generated stages whose positive cuts at capacity time `s` are initial arcs of one injective
chart have the same cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

private theorem hcap_stage_track {c : Stage} (hc : c.generated) (hW : Continuous c.W)
    (h0 : c.W 0 = 0) (hl : c.life = ⊤) (s : ℝ≥0) (hA : IsHPHull (fillH (c.track s))) :
    HPHull.hcap ⟨fillH (c.track s), hA⟩ = 2 * (s : ℝ) := by
  have hfh : QuantumZipper.fwdHull (fun r : ℝ => c.W r.toNNReal) (s : ℝ) = fillH (c.track s) :=
    InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hc.1
      (hl ▸ ENNReal.coe_lt_top)
  have hcW : Continuous (fun r : ℝ => c.W r.toNNReal) := hW.comp continuous_real_toNNReal
  have hc0 : (fun r : ℝ => c.W r.toNNReal) 0 = 0 := by simpa using h0
  have h := hcap_fwdHull hcW hc0 (t := (s : ℝ)) s.coe_nonneg
  simpa only [hfh] using h

/-- One direction of card 74: if the first parameter is the smaller one, the two agree. -/
private theorem endpoint_le_eq {a b : Stage} {s sq t t' : ℝ≥0} {f : ℝ≥0 → ℂ}
    (ha : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hb : b.generated) (hWb : Continuous b.W) (h0b : b.W 0 = 0) (hlb : b.life = ⊤)
    (hsb : b.path.Simple) (hhb : halfChord b.path) (hintb : MapsTo b.path.run (Ioo 0 1) half)
    (hf : InjOn f (Icc 0 sq)) (ht : t ≤ sq) (ht' : t' ≤ sq)
    (hTa : a.track s = f '' Icc 0 t) (hTb : b.track s = f '' Icc 0 t')
    (hηa : a.η s = f t) (hηb : b.η s = f t') (htt : t ≤ t') : t = t' := by
  rcases eq_or_ne s 0 with rfl | hs0
  · have h1 : f t = 0 := by rw [← hηa]; exact ha.1.1
    have h2 : f t' = 0 := by rw [← hηb]; exact hb.1.1
    exact hf ⟨zero_le, ht⟩ ⟨zero_le, ht'⟩ (h1.trans h2.symm)
  have hs : 0 < s := pos_iff_ne_zero.2 hs0
  have hca : Continuous a.η := N2_5.continuous_eta_of_generated ha
  have hcb : Continuous b.η := N2_5.continuous_eta_of_generated hb
  have hAa : IsHPHull (fillH (a.track s)) := N29_3.isHPHull hca ha.1.1 s
  have hAb : IsHPHull (fillH (b.track s)) := N29_3.isHPHull hcb hb.1.1 s
  have hsub : fillH (a.track s) ⊆ fillH (b.track s) := by
    refine fillH_mono ?_
    rw [hTa, hTb]
    exact image_mono (Icc_subset_Icc_right htt)
  have heq : fillH (a.track s) = fillH (b.track s) :=
    N29_4.hull_eq_of_subset_of_hcap_eq (A := ⟨_, hAa⟩) (B := ⟨_, hAb⟩) hsub
      ((hcap_stage_track ha hWa h0a hla s hAa).trans
        (hcap_stage_track hb hWb h0b hlb s hAb).symm)
  have hH : b.η s ∈ QuantumZipper.H := eta_mem_H_of_pos hb hWb h0b hlb hsb hhb hintb hs
  have htr : b.η s ∈ b.track s := ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
  have hcl : b.η s ∈ closure (QuantumZipper.H \ fillH (b.track s)) := by
    refine mem_closure_of_tendsto (hcb.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi s))) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact tail_subset_compl_fillH hb hWb h0b hlb hsb hhb hintb u hu
  have hfr : b.η s ∈ frontier (QuantumZipper.H \ fillH (a.track s)) ∩ QuantumZipper.H := by
    rw [heq]
    exact ⟨⟨hcl, fun h => (interior_subset h).2 (inter_subset_fillH ⟨hH, htr⟩)⟩, hH⟩
  have hmem : b.η s ∈ a.track s :=
    frontier_compl_fillH_inter_H_subset_compact (K := a.track s) (isCompact_Icc.image hca) hfr
  rw [hTa, hηb] at hmem
  obtain ⟨u, hu, hue⟩ := hmem
  have hut : u = t' := hf ⟨zero_le, hu.2.trans ht⟩ ⟨zero_le, ht'⟩ hue
  exact le_antisymm htt (hut ▸ hu.2)

/-- Card 74: two positive cuts at `s` which are initial arcs of one injective chart, with the
tips as their endpoints, are equal. -/
theorem track_eq_of_chart_endpoint {a b : Stage} {s sq t t' : ℝ≥0} {f : ℝ≥0 → ℂ}
    (ha : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hsa : a.path.Simple) (hha : halfChord a.path) (hinta : MapsTo a.path.run (Ioo 0 1) half)
    (hb : b.generated) (hWb : Continuous b.W) (h0b : b.W 0 = 0) (hlb : b.life = ⊤)
    (hsb : b.path.Simple) (hhb : halfChord b.path) (hintb : MapsTo b.path.run (Ioo 0 1) half)
    (hf : InjOn f (Icc 0 sq)) (ht : t ≤ sq) (ht' : t' ≤ sq)
    (hTa : a.track s = f '' Icc 0 t) (hTb : b.track s = f '' Icc 0 t')
    (hηa : a.η s = f t) (hηb : b.η s = f t') :
    t = t' ∧ a.track s = b.track s ∧ a.η s = b.η s := by
  have h : t = t' := by
    rcases le_total t t' with htt | htt
    · exact endpoint_le_eq ha hWa h0a hla hb hWb h0b hlb hsb hhb hintb hf ht ht' hTa hTb
        hηa hηb htt
    · exact (endpoint_le_eq hb hWb h0b hlb ha hWa h0a hla hsa hha hinta hf ht' ht hTb hTa
        hηb hηa htt).symm
  subst h
  exact ⟨rfl, hTa.trans hTb.symm, hηa.trans hηb.symm⟩

/-- A simple half chord read at the parameters `t / (1 + t)` is a chart for the track. -/
private theorem path_reading {c : Stage} (hc : c.generated) (hl : c.life = ⊤)
    (hsimp : c.path.Simple) (hhalf : halfChord c.path) (s : ℝ≥0) :
    InjOn (fun v : ℝ≥0 => value (c.path.run ((v : ℝ) / (1 + v)))) univ ∧
    ∃ t : ℝ≥0, (t : ℝ) / (1 + t) = StrongMarkov.cl c s ∧
      c.track s = (fun v : ℝ≥0 => value (c.path.run ((v : ℝ) / (1 + v)))) '' Icc 0 t ∧
      c.η s = value (c.path.run ((t : ℝ) / (1 + t))) := by
  set φ : ℝ≥0 → ℝ := fun v => (v : ℝ) / (1 + v) with hφ
  have hpos : ∀ v : ℝ≥0, (0 : ℝ) < 1 + v := fun v => by positivity
  have hφI : ∀ v, φ v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨div_nonneg v.coe_nonneg (hpos v).le, (div_le_one (hpos v)).2 (by linarith)⟩
  have hφlt : ∀ v, φ v < 1 := fun v => (div_lt_one (hpos v)).2 (by linarith)
  have hφle : ∀ v w, φ v ≤ φ w → v ≤ w := fun v w h => by
    rw [hφ] at h
    dsimp only at h
    rw [div_le_div_iff₀ (hpos v) (hpos w)] at h
    exact NNReal.coe_le_coe.1 (by nlinarith)
  have h1 : c.path.run 1 = pole := hhalf.2.1
  have h0 : c.path.run 0 = pt 0 := hhalf.1
  have hfin : ∀ v, pt (value (c.path.run (φ v))) = c.path.run (φ v) := fun v =>
    N74_1Full.pt_value fun h => (hφlt v).ne
      (hsimp (hφI v) ⟨zero_le_one, le_rfl⟩ (h.trans h1.symm))
  have hinj : InjOn (fun v : ℝ≥0 => value (c.path.run (φ v))) univ := by
    intro v _ w _ h
    have hrun : c.path.run (φ v) = c.path.run (φ w) := by
      rw [← hfin v, ← hfin w]
      exact congrArg pt h
    have he : φ v = φ w := hsimp (hφI v) (hφI w) hrun
    exact le_antisymm (hφle _ _ he.le) (hφle _ _ he.ge)
  have hrun : ∀ u, c.path.run (StrongMarkov.cl c u) = pt (c.η u) := run_cl_eq_pt_eta hc hl
  have hcl1 : ∀ u, StrongMarkov.cl c u < 1 := fun u => by
    refine lt_of_le_of_ne (StrongMarkov.cl_mem c u).2 fun h => ?_
    have := hrun u
    rw [h, h1] at this
    exact OnePoint.coe_ne_infty (c.η u) this.symm
  have hr : ∀ u, ∃ r : ℝ≥0, φ r = StrongMarkov.cl c u := fun u => by
    have hd : 0 < 1 - StrongMarkov.cl c u := by linarith [hcl1 u]
    refine ⟨Real.toNNReal (StrongMarkov.cl c u / (1 - StrongMarkov.cl c u)), ?_⟩
    have hn : 0 ≤ StrongMarkov.cl c u / (1 - StrongMarkov.cl c u) :=
      div_nonneg (StrongMarkov.cl_mem c u).1 hd.le
    simp only [hφ, Real.coe_toNNReal _ hn]
    field_simp
    ring
  choose r hr using hr
  have hη : ∀ u v, φ v = StrongMarkov.cl c u → c.η u = value (c.path.run (φ v)) :=
    fun u v h => by
      rw [h, hrun]
      rfl
  have hcl0 : StrongMarkov.cl c 0 = 0 := by
    refine hsimp (StrongMarkov.cl_mem c 0) ⟨le_rfl, zero_le_one⟩ ?_
    rw [hrun, h0, hc.1.1]
  refine ⟨hinj, r s, hr s, ?_, hη s (r s) (hr s)⟩
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨r u, ⟨zero_le, hφle _ _ ?_⟩, (hη u (r u) (hr u)).symm⟩
    rw [hr, hr]
    exact StrongMarkov.cl_mono c hu.2
  · rintro ⟨v, hv, rfl⟩
    have hvs : φ v ≤ StrongMarkov.cl c s := by
      rw [← hr s, hφ]
      have h := hv.2
      dsimp only
      rw [div_le_div_iff₀ (hpos v) (hpos (r s))]
      have : (v : ℝ) ≤ r s := NNReal.coe_le_coe.2 h
      nlinarith
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ s)
      (StrongMarkov.continuous_cl c).continuousOn
      (show φ v ∈ Icc (StrongMarkov.cl c 0) (StrongMarkov.cl c s) from
        ⟨by rw [hcl0]; exact (hφI v).1, hvs⟩)
    exact ⟨u, hu, hη u v hue.symm⟩

/-- Card 73: two generated stages with the same simple interior path have the same track, tip and
clock time at every capacity time. -/
theorem track_eq_of_path_eq {a b : Stage} (s : ℝ≥0)
    (ha : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hb : b.generated) (hWb : Continuous b.W) (h0b : b.W 0 = 0) (hlb : b.life = ⊤)
    (hsimp : a.path.Simple) (hhalf : halfChord a.path) (hint : MapsTo a.path.run (Ioo 0 1) half)
    (hpath : a.path = b.path) :
    a.track s = b.track s ∧ a.η s = b.η s ∧ StrongMarkov.cl a s = StrongMarkov.cl b s := by
  have hsb : b.path.Simple := hpath ▸ hsimp
  have hhb : halfChord b.path := hpath ▸ hhalf
  have hintb : MapsTo b.path.run (Ioo 0 1) half := hpath ▸ hint
  obtain ⟨hinj, t, htcl, htr, hη⟩ := path_reading ha hla hsimp hhalf s
  obtain ⟨-, t', htcl', htr', hη'⟩ := path_reading hb hlb hsb hhb s
  rw [← hpath] at htr' hη'
  have h := track_eq_of_chart_endpoint (sq := max t t') ha hWa h0a hla hsimp hhalf hint
    hb hWb h0b hlb hsb hhb hintb (hinj.mono (subset_univ _)) (le_max_left _ _)
    (le_max_right _ _) htr htr' hη hη'
  exact ⟨h.2.1, h.2.2, by rw [← htcl, ← htcl', h.1]⟩

end IGBlueprint.Lib.N27_4
