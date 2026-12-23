import RedrawnUp
import KLevel
import IGBlueprint.Lib.N11_4CutGeom
import IGBlueprint.Lib.N11_4Stop
import IGBlueprint.Lib.N27_4PosCutActual
import IGBlueprint.Lib.N10_7Later
import IGBlueprint.Lib.StrongMarkovLive

/-!
# Reading the redrawn chord up at the first hit of `w`

For a chord `d₀` of `half` from `0` to infinity: almost every chord which passes through the two boxes
of a copy and whose open trace lies in the region consists, at the first hit of `w` of the first box,
of the crossing of that box followed by an arc of the middle, and then of the rest.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Redrawn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Cut

noncomputable section

local notation "I" => unitInterval

theorem pt0_off_up : (pt 0 : Sph) ∉ half := by
  rintro ⟨z, hz, h⟩
  have e : z = 0 := OnePoint.coe_injective h
  rw [e] at hz
  exact lt_irrefl (0:ℝ) hz

theorem pole_off_up : pole ∉ half := by
  rintro ⟨z, -, h⟩
  exact OnePoint.coe_ne_infty z h

/-! ### Chords of the half plane -/

open IGBlueprint.Lib.N27_4 in
theorem ae_chord_up {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ halfChord c ∧ ∀ s, noRealInterval c s := by
  have key : ∀ s : Side, ∀ᵐ c ∂chordal k w, c.Simple ∧ halfChord c ∧ noRealInterval c s := by
    intro s
    obtain ⟨e, X, h, hstd, ⟨hXm, ⟨F, B, hC⟩, -⟩, -, hlaw⟩ := exists_standard_coupling hk.1 hw.1
    haveI : IsProbabilityMeasure e.law := hC.1
    haveI : StandardBorelSpace e.space := hstd
    have hXh : Measurable fun ω => (X ω, h ω) := hXm.prodMk hC.2.1.2.1
    have hstage : ∀ᵐ ω ∂e.law, (X ω).generated ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤ := by
      have h1 := ae_coupled_stage hk hw
      rw [← hlaw] at h1
      exact ae_of_ae_map hXh.aemeasurable h1
    have hX_law : e.law.map X = stageLaw k w := by
      rw [← N15_6.coupled_fst hk.1 hw.1, ← hlaw, Measure.map_map measurable_fst hXh]; rfl
    have hpath_aem : AEMeasurable Stage.path (e.law.map X) := by
      rw [hX_law]; exact PathMeasurable.aemeasurable_path hk.1 hw.1
    have hchord : chordal k w = e.law.map (Stage.path ∘ X) := by
      rw [N3_2.chordal_eq hk.1 hw.1 (N2_6.isStageLaw_stageLaw hk.1 hw.1), ← hX_law,
        AEMeasurable.map_map_of_aemeasurable hpath_aem hXm.aemeasurable]
    have hpath_e : AEMeasurable (Stage.path ∘ X) e.law := hpath_aem.comp_measurable hXm
    have hsimp : ∀ᵐ ω ∂e.law, (X ω).path.Simple ∧ halfChord (X ω).path := by
      have h1 := N5_3.ae_legal_chord hk hw
      rw [hchord] at h1
      exact ae_of_ae_map hpath_e h1
    rw [hchord, Measure.map_congr hpath_e.ae_eq_mk]
    refine AeFactor.ae_map_of_ae hpath_e.measurable_mk ?_
    filter_upwards [hsimp, hstage, hpath_e.ae_eq_mk] with ω h1 h2 h3
    rw [← h3]
    exact ⟨h1.1, h1.2, IGBlueprint.Lib.N27_4.noRealInterval_of_simple_generated h2.1 h2.2.1 h2.2.2.1
      (by rw [h2.2.2.2]; exact ENNReal.zero_lt_top) h1.1 h1.2.1 h1.2.2.1 s⟩
  filter_upwards [key .left, key .right] with c h1 h2
  refine ⟨h1.1, h1.2.1, fun s => ?_⟩
  cases s
  exacts [h1.2.2, h2.2.2]

/-- A chord with no real interval does not stay on the boundary during an interval of time. -/
theorem no_arc_up {c : Curve} (hs : c.Simple) (hcl : c.trace ⊆ closure half) (h1 : c.run 1 = pole)
    (hnr : ∀ s, noRealInterval c s) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1)
    (hoff : ∀ u ∈ Icc α β, c.run u ∉ half) : False := by
  have hI : ∀ u ∈ Ioo α β, u ∈ I := fun u hu => ⟨hα.trans hu.1.le, hu.2.le.trans hβ⟩
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hreal : ∀ u ∈ Ioo α β, c.run u = pt (((value (c.run u)).re : ℝ) : ℂ) := by
    intro u hu
    have hne : c.run u ≠ pole := by
      intro h
      have := hs (hI u hu) h1I (h.trans h1.symm)
      linarith [hu.2]
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hmem : c.run u ∈ closure half := hcl ⟨u, hI u hu, rfl⟩
    have hz' : pt z = c.run u := hz
    have him : 0 ≤ z.im := IGBlueprint.Lib.N10_7.im_nonneg_of_mem_closure_half (hz' ▸ hmem)
    have h0 : z.im = 0 := by
      refine le_antisymm (not_lt.1 fun h => hoff u (Ioo_subset_Icc_self hu) ?_) him
      rw [← hz']
      exact ⟨z, h, rfl⟩
    have hv : value (c.run u) = z := by rw [← hz']; rfl
    rw [hv, ← hz']
    congr 1
    exact Complex.ext rfl h0
  set g : ℝ → ℝ := fun u => (value (c.run u)).re with hg
  have gc : ContinuousOn g (Ioo α β) := by
    have hemb : IsEmbedding (fun x : ℝ => (pt (x:ℂ))) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding
    rw [hemb.continuousOn_iff]
    refine ((N11_3Fin.run_cont c).mono fun u hu => hI u hu).congr fun u hu => ?_
    exact (hreal u hu).symm
  have ginj : InjOn g (Ioo α β) := by
    intro u hu v hv h
    refine hs (hI u hu) (hI v hv) ?_
    rw [hreal u hu, hreal v hv]
    exact congrArg (fun x : ℝ => pt (x:ℂ)) h
  obtain ⟨u1, hu1, u2, hu2, h12⟩ : ∃ u1 ∈ Ioo α β, ∃ u2 ∈ Ioo α β, u1 < u2 := by
    refine ⟨α + (β - α)/3, ⟨by linarith, by linarith⟩, α + 2*(β - α)/3, ⟨by linarith, by linarith⟩, by linarith⟩
  have hne : g u1 ≠ g u2 := fun h => h12.ne (ginj hu1 hu2 h)
  have himg : uIcc (g u1) (g u2) ⊆ g '' Ioo α β :=
    ((isPreconnected_Ioo.image g gc).ordConnected).uIcc_subset (mem_image_of_mem _ hu1) (mem_image_of_mem _ hu2)
  have hsub : uIcc (g u1) (g u2) ⊆ c.realTrace := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := himg hx
    exact ⟨u, hI u hu, hreal u hu⟩
  have hlt : min (g u1) (g u2) < max (g u1) (g u2) := min_lt_max.2 hne
  have side : ∃ (s : Side) (a b : ℝ), a < b ∧ Ioo a b ⊆ uIcc (g u1) (g u2) ∩ s.ray := by
    rcases lt_or_ge 0 (max (g u1) (g u2)) with h | h
    · refine ⟨.right, max (min (g u1) (g u2)) 0, max (g u1) (g u2), max_lt hlt h, fun x hx => ⟨?_, ?_⟩⟩
      · exact ⟨(le_max_left _ _).trans hx.1.le, hx.2.le⟩
      · show 0 < Side.sign .right * x
        have : 0 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
        simpa [Side.sign] using this
    · refine ⟨.left, min (g u1) (g u2), max (g u1) (g u2), hlt, fun x hx => ⟨?_, ?_⟩⟩
      · exact ⟨hx.1.le, hx.2.le⟩
      · show 0 < Side.sign .left * x
        have : x < 0 := lt_of_lt_of_le hx.2 h
        simp [Side.sign]
        linarith
  obtain ⟨s, a, b, hab, hsb⟩ := side
  have : Ioo a b ⊆ interior (c.realTrace ∩ s.ray) :=
    interior_maximal (hsb.trans (inter_subset_inter_left _ hsub)) isOpen_Ioo
  have hm : (a+b)/2 ∈ interior (c.realTrace ∩ s.ray) := this ⟨by linarith, by linarith⟩
  have hz : interior (c.realTrace ∩ s.ray) = ∅ := hnr s
  rw [hz] at hm
  exact hm

/-! ### Arcs of a continuous injective path -/

theorem simple_seg_up {F : ℝ → Sph} (hF : ContinuousOn F I) (hinj : InjOn F I) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (hab : a ≠ b) : (seg F a b).Simple := by
  obtain ⟨φ, -, -, -, -, -, hs, hr⟩ :=
    IGBlueprint.Lib.N11_1FinFin.clock_exists (N11_3Fin.seg_cont hF ha hb)
  intro t ht t' ht' h
  obtain ⟨s, hsI, rfl⟩ := hs t ht
  obtain ⟨s', hsI', rfl⟩ := hs t' ht'
  have e : F (a + (b - a) * s) = F (a + (b - a) * s') := by
    rw [← hr s hsI, ← hr s' hsI']
    exact h
  have := hinj (N11_3Fin.mid_mem ha hb hsI) (N11_3Fin.mid_mem ha hb hsI') e
  have : s = s' := mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hab)) (by linarith)
  rw [this]

/-- The times of the passage of a simple path through a box, in the parameter of the path. -/
theorem cuts_up {B : EndBox} (hB : B.valid) {H : ℝ → Sph} (hH : ContinuousOn H I) (hinj : InjOn H I)
    (h0 : H 0 ∉ half) (h1 : H 1 ∉ half) (hp : B.passes (seg H 0 1)) :
    ∃ α τ : ℝ, 0 < α ∧ α < τ ∧ τ < 1 ∧ H α ∈ B.v ∧ H τ ∈ B.w ∧ (∀ s ∈ I, α < s → H s ∉ B.v) ∧
      (∀ s ∈ I, s < τ → H s ∉ B.w) := by
  have I0 : (0:ℝ) ∈ I := N11_3Fin.I0
  have I1 : (1:ℝ) ∈ I := N11_3Fin.I1
  set z := seg H 0 1 with hz
  have zs : z.Simple := simple_seg_up hH hinj I0 I1 zero_ne_one
  obtain ⟨φ, hmono, -, hmaps, p0, p1, hsur, hr⟩ :=
    IGBlueprint.Lib.N11_1FinFin.clock_exists (N11_3Fin.seg_cont hH I0 I1)
  have hr' : ∀ s ∈ I, z.run (φ s) = H s := fun s hs => by
    have := hr s hs
    rw [show (0:ℝ) + (1 - 0) * s = s by ring] at this
    exact this
  have harea : ∀ (x : ℝ), B.line x ⊆ half := fun x => (line_subset_area B x).trans hB.2.2
  have e0 : z.run 0 = H 0 := by
    have := hr' 0 I0
    rwa [p0] at this
  have e1 : z.run 1 = H 1 := by
    have := hr' 1 I1
    rwa [p1] at this
  obtain ⟨a, τ, ha, haτ, hτ, hav, hτw, hoff, hfirst, -, -⟩ := passes_times hB zs hp
    ⟨fun h => h0 (e0 ▸ harea 0 h), fun h => h0 (e0 ▸ harea 2 h)⟩
    ⟨fun h => h1 (e1 ▸ harea 0 h), fun h => h1 (e1 ▸ harea 2 h)⟩
  obtain ⟨α, hα, hαa⟩ := hsur a ⟨ha.le, haτ.le.trans hτ.le⟩
  obtain ⟨t, ht, htτ⟩ := hsur τ ⟨(ha.trans haτ).le, hτ.le⟩
  have strict : ∀ s ∈ I, ∀ s' ∈ I, s < s' → φ s < φ s' := by
    intro s hs s' hs' h
    refine lt_of_le_of_ne (hmono hs hs' h.le) fun e => h.ne (hinj hs hs' ?_)
    rw [← hr' s hs, ← hr' s' hs', e]
  have lt_of : ∀ s ∈ I, ∀ s' ∈ I, φ s < φ s' → s < s' := by
    intro s hs s' hs' h
    by_contra hc
    exact not_le.2 h (hmono hs' hs (not_lt.1 hc))
  have hav' : H α ∈ B.v := by rw [← hr' α hα, hαa]; exact hav
  have hτw' : H t ∈ B.w := by rw [← hr' t ht, htτ]; exact hτw
  refine ⟨α, t, ?_, ?_, ?_, hav', hτw', ?_, ?_⟩
  · refine lt_of 0 I0 α hα ?_
    rw [p0, hαa]
    exact ha
  · refine lt_of α hα t ht ?_
    rw [hαa, htτ]
    exact haτ
  · refine lt_of t ht 1 I1 ?_
    rw [p1, htτ]
    exact hτ
  · intro s hs h hv
    have h' := strict α hα s hs h
    rw [hαa] at h'
    exact hoff (φ s) (hmaps hs) h' (by rw [hr' s hs]; exact hv)
  · intro s hs h hw
    have h' := strict s hs t ht h
    rw [htτ, hfirst] at h'
    refine not_le.2 h' (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hmaps hs, by rw [hr' s hs]; exact hw⟩))
    rintro x (rfl | hx)
    exacts [zero_le_one, hx.1.1]

/-- `startIn` read in the parameter of the path. -/
theorem startIn_seg_up {F : ℝ → Sph} (hF : ContinuousOn F I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    {K : Set Curve} {e : End} {n m : ℝ} :
    startIn K e n m (seg F a b) ↔ ∃ x ∈ I, seg F a (a + (b - a) * x) ∈ K ∧
      F (a + (b - a) * x) ∉ e.near (-n) ∧ ∀ y ∈ Icc x 1, F (a + (b - a) * y) ∉ e.near (-m) := by
  have I0 : (0:ℝ) ∈ I := N11_3Fin.I0
  obtain ⟨φ, hmono, hcont, hmaps, p0, p1, hsur, hr⟩ :=
    IGBlueprint.Lib.N11_1FinFin.clock_exists (N11_3Fin.seg_cont hF ha hb)
  have hr' : ∀ s ∈ I, (seg F a b).run (φ s) = F (a + (b - a) * s) := hr
  have hpart : ∀ x ∈ I, (seg F a b).part 0 (φ x) = seg F a (a + (b - a) * x) := by
    intro x hx
    have h := N11_3Fin.part_seg (G := fun s => F (a + (b - a) * s)) hmono hcont hmaps hr I0 hx
    rw [p0] at h
    refine h.trans ?_
    unfold seg
    congr 1
    funext y
    congr 1
    ring
  have run_at : ∀ x ∈ I, ∀ u ∈ Icc (φ x) 1, ∃ y ∈ Icc x 1, (seg F a b).run u = F (a + (b - a) * y) := by
    intro x hx u hu
    have huI : u ∈ I := ⟨(hmaps hx).1.trans hu.1, hu.2⟩
    obtain ⟨y, hy, rfl⟩ := hsur u huI
    rcases le_or_gt x y with h | h
    · exact ⟨y, ⟨h, hy.2⟩, hr' y hy⟩
    · have : φ y = φ x := le_antisymm (hmono hy hx h.le) hu.1
      exact ⟨x, ⟨le_rfl, hx.2⟩, by rw [this]; exact hr' x hx⟩
  constructor
  · rintro ⟨t, ht, hK, hn, hm⟩
    obtain ⟨x, hx, rfl⟩ := hsur t ht
    refine ⟨x, hx, by rwa [hpart x hx] at hK, by rwa [hr' x hx] at hn, fun y hy => ?_⟩
    have hyI : y ∈ I := ⟨hx.1.trans hy.1, hy.2⟩
    rw [← hr' y hyI]
    exact hm (φ y) ⟨hmono hx hyI hy.1, (hmaps hyI).2⟩
  · rintro ⟨x, hx, hK, hn, hm⟩
    refine ⟨φ x, hmaps hx, by rwa [hpart x hx], by rwa [hr' x hx], fun u hu => ?_⟩
    obtain ⟨y, hy, e1⟩ := run_at x hx u hu
    rw [e1]
    exact hm y hy

/-! ### Levels -/

theorem level_near_top_up {s M : ℝ} {p : Sph} (h0 : p ≠ pt 0) (h1 : p ≠ pole) (h : level p < s - M)
    (hn : dilation (Real.exp (-s)) p ∈ End.near .top (-M)) : False := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
  have hz : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
  set w : ℂ := (Real.exp (-s) : ℂ) * z with hw
  have hw0 : w ≠ 0 := mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') hz
  have e : End.turn .top (dilation (Real.exp (-s)) (pt z)) = pt (((-1 : ℝ) : ℂ) * w⁻¹) := by
    show exchange (pt w) = _
    unfold exchange
    show dilation (-1) (invert (pt w)) = _
    have : invert (pt w) = pt w⁻¹ := by
      show (if w = 0 then pole else pt w⁻¹) = pt w⁻¹
      rw [if_neg hw0]
    rw [this]
    rfl
  have hn' : low (- -M) (End.turn .top (dilation (Real.exp (-s)) (pt z))) := hn
  rw [neg_neg, e] at hn'
  have hne : ((-1 : ℝ) : ℂ) * w⁻¹ ≠ 0 := by
    refine mul_ne_zero (by norm_num) (inv_ne_zero hw0)
  rcases hn' with h' | ⟨-, h'⟩
  · exact hne (OnePoint.coe_injective h')
  · have l : level (pt (((-1 : ℝ) : ℂ) * w⁻¹)) = s - level (pt z) := by
      show Real.log ‖((-1 : ℝ) : ℂ) * w⁻¹‖ = s - Real.log ‖z‖
      rw [norm_mul, norm_inv, hw, norm_mul, Complex.norm_real, Complex.norm_real]
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, show ‖(-1:ℝ)‖ = 1 by norm_num, one_mul,
        Real.log_inv, Real.log_mul (Real.exp_pos _).ne' hz', Real.log_exp]
      ring
    rw [l] at h'
    have : level ((z : Sph)) = level (pt z) := rfl
    linarith

/-! ### The far part of the half plane -/

theorem far_preconnected_up {R : ℝ} (hR : 0 < R) : IsPreconnected (pt '' {z : ℂ | z ∈ QuantumZipper.H ∧ R < ‖z‖}) := by
  set S : Set ℂ := {w | Real.log R < w.re ∧ 0 < w.im ∧ w.im < π} with hS
  have hSc : Convex ℝ S := by
    have h1 : Convex ℝ {w : ℂ | Real.log R < w.re} := convex_halfSpace_re_gt _
    have h2 : Convex ℝ {w : ℂ | 0 < w.im} := convex_halfSpace_im_gt _
    have h3 : Convex ℝ {w : ℂ | w.im < π} := convex_halfSpace_im_lt _
    exact h1.inter (h2.inter h3)
  have e : {z : ℂ | z ∈ QuantumZipper.H ∧ R < ‖z‖} = Complex.exp '' S := by
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      have hz' : 0 < z.im := hz
      have hz0 : z ≠ 0 := fun h => by rw [h] at hz'; simp at hz'
      refine ⟨Complex.log z, ⟨?_, ?_, ?_⟩, Complex.exp_log hz0⟩
      · rw [Complex.log_re]
        exact Real.log_lt_log hR hn
      · rw [Complex.log_im]
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) fun h => ?_
        exact hz'.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
      · rw [Complex.log_im]
        refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => ?_
        exact hz'.ne' (Complex.arg_eq_pi_iff.1 h).2
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · show 0 < (Complex.exp w).im
        rw [Complex.exp_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h2 h3)
      · rw [Complex.norm_exp]
        exact (Real.log_lt_iff_lt_exp hR).1 h1
  rw [e]
  exact ((hSc.isPreconnected.image _ Complex.continuous_exp.continuousOn)).image _
    OnePoint.continuous_coe.continuousOn

/-! ### The preimage of a chord of the region -/

/-- A chord of `d₀` whose open trace lies in the region is the image of a path which is in `half`
except at its two ends. -/
theorem path_up {d₀ : ChordData} (hd₀ : d₀.good) (hla : d₀.launch = pt 0) (hgo : d₀.goal = pole)
    {c x : Curve} (hcs : c.Simple) (hch : halfChord c) (hnr : ∀ s, noRealInterval c s)
    (hx : c.map d₀.f = x) (hxm : halfChord x) (hop : x.openTrace ⊆ d₀.region) :
    ContinuousOn (d₀.f ∘ c.run) I ∧ InjOn (d₀.f ∘ c.run) I ∧ x = seg (d₀.f ∘ c.run) 0 1 ∧
      d₀.f (c.run 0) = pt 0 ∧ d₀.f (c.run 1) = pole ∧ c.run 1 = pole ∧ (∀ t ∈ Ioo (0:ℝ) 1, c.run t ∈ half) := by
  have I0 : (0:ℝ) ∈ I := N11_3Fin.I0
  have I1 : (1:ℝ) ∈ I := N11_3Fin.I1
  set G : ℝ → Sph := d₀.f ∘ c.run with hG
  have hcl : c.trace ⊆ closure half := hch.2.2
  have run_cl : ∀ t ∈ I, c.run t ∈ closure half := fun t ht => hcl ⟨t, ht, rfl⟩
  have c0 : c.run 0 = pt 0 := hch.1
  have c1 : c.run 1 = pole := hch.2.1
  have Gc : ContinuousOn G I := hd₀.2.1.2.comp (N11_3Fin.run_cont c) fun t ht => run_cl t ht
  have G0 : G 0 = pt 0 := by
    show d₀.f (c.run 0) = pt 0
    rw [c0]
    exact hla
  have G1 : G 1 = pole := by
    show d₀.f (c.run 1) = pole
    rw [c1]
    exact hgo
  have hx' : x = seg G 0 1 := by
    rw [← hx, N11_3Fin.seg_all]
    rfl
  have p0 : pt 0 ∉ half := pt0_off_up
  have pp : pole ∉ half := pole_off_up
  have regsub : d₀.region ⊆ half := hd₀.2.2
  obtain ⟨φ, hmono, -, hmaps, φ0, φ1, -, hr⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists Gc
  have hr' : ∀ t ∈ I, x.run (φ t) = G t := fun t ht => by
    rw [hx', N11_3Fin.seg_all]
    exact hr t ht
  have x0 : x.run 0 = pt 0 := hxm.1
  have x1 : x.run 1 = pole := hxm.2.1
  have hmid : ∀ t ∈ I, φ t ∈ Ioo (0:ℝ) 1 → c.run t ∈ half := by
    intro t ht h
    have hr1 : G t ∈ d₀.region := by
      rw [← hr' t ht]
      exact hop ⟨φ t, h, rfl⟩
    by_contra hn
    by_cases hp : c.run t = pole
    · have : G t = pole := by
        show d₀.f (c.run t) = pole
        rw [hp]; exact hgo
      exact pp (regsub (this ▸ hr1))
    · exact boundary_off hd₀ (run_cl t ht) hn hp hr1
  have hoff_of : ∀ t ∈ I, G t = pt 0 ∨ G t = pole → c.run t ∉ half := by
    intro t ht h hn
    have : G t ∈ half := regsub (mem_image_of_mem _ hn)
    rcases h with h | h <;> rw [h] at this
    exacts [p0 this, pp this]
  have inner : ∀ t ∈ Ioo (0:ℝ) 1, φ t ∈ Ioo (0:ℝ) 1 := by
    intro t ht
    have htI : t ∈ I := Ioo_subset_Icc_self ht
    refine ⟨lt_of_le_of_ne (hmaps htI).1 fun h => ?_, lt_of_le_of_ne (hmaps htI).2 fun h => ?_⟩
    · refine no_arc_up hcs hcl c1 hnr le_rfl ht.1 ht.2.le fun u hu => ?_
      have huI : u ∈ I := ⟨hu.1, hu.2.trans ht.2.le⟩
      refine hoff_of u huI (Or.inl ?_)
      have : φ u = 0 := le_antisymm ((hmono huI htI hu.2).trans h.symm.le) (hmaps huI).1
      rw [← hr' u huI, this, x0]
    · refine no_arc_up hcs hcl c1 hnr ht.1.le ht.2 le_rfl fun u hu => ?_
      have huI : u ∈ I := ⟨ht.1.le.trans hu.1, hu.2⟩
      refine hoff_of u huI (Or.inr ?_)
      have : φ u = 1 := le_antisymm (hmaps huI).2 (h.symm.le.trans (hmono htI huI hu.1))
      rw [← hr' u huI, this, x1]
  have chalf : ∀ t ∈ Ioo (0:ℝ) 1, c.run t ∈ half := fun t ht => hmid t (Ioo_subset_Icc_self ht) (inner t ht)
  have Gin : ∀ t ∈ Ioo (0:ℝ) 1, G t ∈ half := fun t ht => regsub (mem_image_of_mem _ (chalf t ht))
  have split : ∀ t ∈ I, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0:ℝ) 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  have ne01 : (pt 0 : Sph) ≠ pole := OnePoint.coe_ne_infty 0
  have Ginj : InjOn G I := by
    intro s hs t ht h
    rcases split s hs with rfl | rfl | hs' <;> rcases split t ht with rfl | rfl | ht'
    · rfl
    · rw [G0, G1] at h; exact absurd h ne01
    · rw [G0] at h; exact absurd (h ▸ Gin t ht') p0
    · rw [G0, G1] at h; exact absurd h.symm ne01
    · rfl
    · rw [G1] at h; exact absurd (h ▸ Gin t ht') pp
    · rw [G0] at h; exact absurd (h ▸ Gin s hs') p0
    · rw [G1] at h; exact absurd (h ▸ Gin s hs') pp
    · refine hcs hs ht (hd₀.2.1.1.2.2.1.injOn (chalf s hs') (chalf t ht') h)
  exact ⟨Gc, Ginj, hx', G0, G1, c1, chalf⟩

end

end IGBlueprint.R11w.Redrawn

#print axioms IGBlueprint.R11w.Redrawn.path_up
#print axioms IGBlueprint.R11w.Redrawn.cuts_up
