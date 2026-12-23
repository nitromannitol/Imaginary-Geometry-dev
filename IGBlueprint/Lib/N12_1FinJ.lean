import IGBlueprint.Lib.N74_1Mod
import IGBlueprint.S12Data
import IGBlueprint.Lib.N6_5FinTwo
import IGBlueprint.Lib.N8_1FinWeak
import IGBlueprint.Lib.N12_1FinTT

/-!
# Node 12.1: the end record of a curve

`endDistance h` is a pseudometric below the distance of curves (`measurable_J`), it decreases with `h`
(`J_mono`), and two simple chords with common small stubs at both ends have the same record from some
height on (`J_eq`, `J_rev_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N6_5Fin (Par par_rev stubs_parts share Share)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-! ### The collapsed distance -/

theorem sdn (x y : Sph) : 0 ≤ sdist x y := IGBlueprint.Lib.sdist_nonneg x y

theorem central_set (h : ℝ) (x : Sph) : BddBelow {r | ∃ y ∈ band 0 |h|, r = sdist x y} :=
  ⟨0, by rintro _ ⟨y, -, rfl⟩; exact sdn _ _⟩

theorem pt_one_band (h : ℝ) : pt 1 ∈ band 0 |h| := by
  have h0 := abs_nonneg h
  have h1 : level (pt 1) = 0 := by
    show Real.log ‖(1 : ℂ)‖ = 0
    simp
  refine ⟨?_, ?_⟩
  · rintro (h2 | ⟨-, h2⟩)
    · exact absurd h2 (OnePoint.coe_ne_infty _)
    · rw [h1] at h2; linarith
  · rintro (h2 | ⟨-, h2⟩)
    · exact one_ne_zero (OnePoint.coe_injective h2)
    · rw [h1] at h2; linarith

theorem central_nonneg (h : ℝ) (x : Sph) : 0 ≤ centralDist h x :=
  Real.sInf_nonneg (by rintro _ ⟨y, -, rfl⟩; exact sdn _ _)

theorem central_lip (h : ℝ) (x y : Sph) : centralDist h x ≤ sdist x y + centralDist h y := by
  rw [← sub_le_iff_le_add']
  refine le_csInf ⟨_, pt 1, pt_one_band h, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 : centralDist h x ≤ sdist x z := csInf_le (central_set h x) ⟨z, hz, rfl⟩
  linarith [CurveBorel.sdist_triangle x y z]

theorem central_zero {h : ℝ} {x : Sph} (hx : x ∈ band 0 |h|) : centralDist h x = 0 :=
  le_antisymm (csInf_le (central_set h x) ⟨x, hx, (CurveBorel.sdist_self x).symm⟩) (central_nonneg h x)

theorem band_mono {h h' : ℝ} (h0 : 0 < h) (hh : h ≤ h') : band 0 |h| ⊆ band 0 |h'| := by
  rw [abs_of_pos h0, abs_of_pos (h0.trans_le hh)]
  rintro x ⟨h1, h2⟩
  refine ⟨fun h3 => h1 ?_, fun h3 => h2 ?_⟩
  · exact h3.imp id fun h3 => ⟨h3.1, by linarith [h3.2]⟩
  · exact h3.imp id fun h3 => ⟨h3.1, by linarith [h3.2]⟩

theorem central_mono {h h' : ℝ} (h0 : 0 < h) (hh : h ≤ h') (x : Sph) : centralDist h' x ≤ centralDist h x := by
  refine csInf_le_csInf (central_set h' x) ⟨_, pt 1, pt_one_band h, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, band_mono h0 hh hy, rfl⟩

theorem coll_nonneg (h : ℝ) (x y : Sph) : 0 ≤ collapsedDist h x y :=
  le_min (sdn _ _) (add_nonneg (central_nonneg _ _) (central_nonneg _ _))

theorem coll_le (h : ℝ) (x y : Sph) : collapsedDist h x y ≤ sdist x y := min_le_left _ _

theorem coll_comm (h : ℝ) (x y : Sph) : collapsedDist h x y = collapsedDist h y x := by
  unfold collapsedDist
  rw [CurveBorel.sdist_comm, add_comm]

theorem coll_tri (h : ℝ) (x y z : Sph) : collapsedDist h x z ≤ collapsedDist h x y + collapsedDist h y z := by
  have h1 := central_lip h x y
  have h2 := central_lip h z y
  rw [CurveBorel.sdist_comm] at h2
  have h3 := CurveBorel.sdist_triangle x y z
  have h4 := central_nonneg h x
  have h5 := central_nonneg h y
  have h6 := central_nonneg h z
  unfold collapsedDist
  rcases min_cases (sdist x y) (centralDist h x + centralDist h y) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
    rcases min_cases (sdist y z) (centralDist h y + centralDist h z) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
    rw [e1, e2]
  · exact (min_le_left _ _).trans h3
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem coll_mono {h h' : ℝ} (h0 : 0 < h) (hh : h ≤ h') (x y : Sph) :
    collapsedDist h' x y ≤ collapsedDist h x y :=
  min_le_min le_rfl (add_le_add (central_mono h0 hh x) (central_mono h0 hh y))

/-! ### The distance of the ends -/

/-- The cost of one matching. -/
def cst (h : ℝ) (c d : Curve) (f : I ≃o I) : ℝ := sSup (range fun t => collapsedDist h (c.rep t) (d.rep (f t)))

theorem cst_bdd (h : ℝ) (c d : Curve) (f : I ≃o I) :
    BddAbove (range fun t => collapsedDist h (c.rep t) (d.rep (f t))) :=
  ⟨Real.pi, by rintro _ ⟨t, rfl⟩; exact (coll_le _ _ _).trans (CurveBorel.sdist_le_pi _ _)⟩

theorem le_cst (h : ℝ) (c d : Curve) (f : I ≃o I) (t : I) :
    collapsedDist h (c.rep t) (d.rep (f t)) ≤ cst h c d f := le_csSup (cst_bdd h c d f) ⟨t, rfl⟩

theorem cst_le {h : ℝ} {c d : Curve} {f : I ≃o I} {r : ℝ}
    (hr : ∀ t, collapsedDist h (c.rep t) (d.rep (f t)) ≤ r) : cst h c d f ≤ r :=
  csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hr t)

theorem cst_nonneg (h : ℝ) (c d : Curve) (f : I ≃o I) : 0 ≤ cst h c d f :=
  (coll_nonneg _ _ _).trans (le_cst h c d f 0)

theorem end_bdd (h : ℝ) (c d : Curve) : BddBelow {r | ∃ f : I ≃o I, r = cst h c d f} :=
  ⟨0, by rintro _ ⟨f, rfl⟩; exact cst_nonneg _ _ _ _⟩

theorem end_le (h : ℝ) (c d : Curve) (f : I ≃o I) : endDistance h c d ≤ cst h c d f :=
  csInf_le (end_bdd h c d) ⟨f, rfl⟩

theorem end_nonneg (h : ℝ) (c d : Curve) : 0 ≤ endDistance h c d :=
  Real.sInf_nonneg (by rintro _ ⟨f, rfl⟩; exact cst_nonneg _ _ _ _)

theorem le_end {h : ℝ} {c d : Curve} {r : ℝ} (hr : ∀ f, r ≤ cst h c d f) : r ≤ endDistance h c d :=
  le_csInf ⟨_, OrderIso.refl _, rfl⟩ (by rintro _ ⟨f, rfl⟩; exact hr f)

theorem end_tri (h : ℝ) (c d e : Curve) : endDistance h c e ≤ endDistance h c d + endDistance h d e := by
  rw [← sub_le_iff_le_add']
  refine le_end fun g => ?_
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine le_end fun f => ?_
  rw [sub_le_iff_le_add]
  refine (end_le h c e (f.trans g)).trans (cst_le fun t => ?_)
  exact (coll_tri _ _ (d.rep (f t)) _).trans (add_le_add (le_cst h c d f t) (le_cst h d e g (f t)))

theorem end_comm_le (h : ℝ) (c d : Curve) : endDistance h c d ≤ endDistance h d c := by
  refine le_end fun f => (end_le h c d f.symm).trans (cst_le fun t => ?_)
  rw [coll_comm]
  have h1 := le_cst h d c f (f.symm t)
  rwa [OrderIso.apply_symm_apply] at h1

theorem end_comm (h : ℝ) (c d : Curve) : endDistance h c d = endDistance h d c :=
  le_antisymm (end_comm_le _ _ _) (end_comm_le _ _ _)

theorem end_self (h : ℝ) (c : Curve) : endDistance h c c = 0 :=
  le_antisymm ((end_le h c c (OrderIso.refl _)).trans (cst_le fun t =>
    (coll_le _ _ _).trans (CurveBorel.sdist_self _).le)) (end_nonneg _ _ _)

theorem end_mono {h h' : ℝ} (h0 : 0 < h) (hh : h ≤ h') (c d : Curve) :
    endDistance h' c d ≤ endDistance h c d :=
  le_end fun f => (end_le h' c d f).trans (cst_le fun t => (coll_mono h0 hh _ _).trans (le_cst h c d f t))

theorem end_le_fd (h : ℝ) (c d : Curve) : endDistance h c d ≤ Curve.fd c d := by
  rw [← N74_1Mod.matchCost_rep]
  refine le_csInf ⟨_, OrderIso.refl _, rfl⟩ ?_
  rintro _ ⟨f, rfl⟩
  refine (end_le h c d f).trans (cst_le fun t => (coll_le _ _ _).trans ?_)
  exact le_csSup (⟨Real.pi, by rintro _ ⟨t, rfl⟩; exact CurveBorel.sdist_le_pi _ _⟩ :
    BddAbove (range fun u => sdist (c.rep u) (d.rep (f u)))) ⟨t, rfl⟩

theorem J_eq_iff (h : ℝ) (c d : Curve) : J h c = J h d ↔ endDistance h c d = 0 := by
  refine ⟨fun h1 => ?_, fun h1 => Quot.sound h1⟩
  have h2 := Quot.eqvGen_exact h1
  induction h2 with
  | rel x y h => exact h
  | refl x => exact end_self h x
  | symm x y _ ih => rw [end_comm]; exact ih (Quot.eqvGen_sound (by assumption))
  | trans x y z hxy hyz ih1 ih2 =>
    refine le_antisymm ((end_tri h x y z).trans ?_) (end_nonneg _ _ _)
    rw [ih1 (Quot.eqvGen_sound hxy), ih2 (Quot.eqvGen_sound hyz), add_zero]

theorem J_mono {h h' : ℝ} (h0 : 0 < h) (hh : h ≤ h') {c d : Curve} (he : J h c = J h d) :
    J h' c = J h' d := by
  rw [J_eq_iff] at he ⊢
  exact le_antisymm ((end_mono h0 hh c d).trans he.le) (end_nonneg _ _ _)

theorem continuous_end (h : ℝ) (c : Curve) : Continuous (endDistance h c) := by
  refine N8_1Fin.cont_of_fd fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  have h1 := end_le_fd h x y
  have h2 := end_tri h c x y
  have h3 := end_tri h c y x
  rw [end_comm h y x] at h3
  rw [abs_lt]
  constructor <;> linarith

theorem measurable_J (h : ℝ) : Measurable (J h) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨c, r, rfl⟩
  have e : J h ⁻¹' (J h '' {d | endDistance h c d < r}) = {d | endDistance h c d < r} := by
    ext d
    refine ⟨?_, fun hd => ⟨d, hd, rfl⟩⟩
    rintro ⟨d', hd', he⟩
    rw [J_eq_iff] at he
    have h1 := end_tri h c d' d
    rw [he, add_zero] at h1
    exact h1.trans_lt hd'
  rw [e]
  exact (isOpen_lt (continuous_end h c) continuous_const).measurableSet

/-! ### Curves with common ends -/

/-- A matching which is exact off the band. -/
def Mat (h : ℝ) (c d : Curve) : Prop := ∃ e : I ≃o I, ∀ t, c.rep t = d.rep (e t) ∨
  (c.rep t ∈ band 0 |h| ∧ d.rep (e t) ∈ band 0 |h|)

theorem Mat.J {h : ℝ} {c d : Curve} (hm : Mat h c d) : J h c = J h d := by
  obtain ⟨e, he⟩ := hm
  rw [J_eq_iff]
  refine le_antisymm ((end_le h c d e).trans (cst_le fun t => ?_)) (end_nonneg _ _ _)
  rcases he t with h1 | ⟨h1, h2⟩
  · rw [h1]; exact (coll_le _ _ _).trans (CurveBorel.sdist_self _).le
  · exact (min_le_right _ _).trans (by rw [central_zero h1, central_zero h2, add_zero])

theorem iso_of {φ : ℝ → ℝ} (hm : ∀ t ∈ I, φ t ∈ I) (hs : StrictMonoOn φ I)
    (hsu : ∀ u ∈ I, ∃ t ∈ I, φ t = u) : ∃ e : I ≃o I, ∀ t : I, ((e t : I) : ℝ) = φ t := by
  let f : I → I := fun t => ⟨φ t, hm t t.2⟩
  have h1 : StrictMono f := fun a b hab => hs a.2 b.2 hab
  have h2 : Function.Surjective f := fun u => by
    obtain ⟨t, ht, he⟩ := hsu u u.2
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  exact ⟨h1.orderIsoOfSurjective f h2, fun t => rfl⟩

theorem rev_iso {c : Curve} (hc : c.Simple) : ∃ e : I ≃o I, ∀ t, c.rev.rep (e t) = c.rep (unitInterval.symm t) := by
  obtain ⟨φ, h⟩ := par_rev hc
  obtain ⟨e, he⟩ := iso_of h.mem h.mono h.surj
  refine ⟨e, fun t => ?_⟩
  have h1 := h.run t t.2
  rw [← he, N17_2Chart.run_coe] at h1
  rw [h1, ← unitInterval.coe_symm_eq, N17_2Chart.run_coe]

theorem Mat.rev {h : ℝ} {c d : Curve} (hc : c.Simple) (hd : d.Simple) (hm : Mat h c d) : Mat h c.rev d.rev := by
  obtain ⟨e, he⟩ := hm
  obtain ⟨a, ha⟩ := rev_iso hc
  obtain ⟨b, hb⟩ := rev_iso hd
  let f : I → I := fun t => unitInterval.symm (e (unitInterval.symm t))
  have h1 : StrictMono f := fun x y hxy =>
    unitInterval.strictAnti_symm (e.strictMono (unitInterval.strictAnti_symm hxy))
  have h2 : Function.Surjective f := fun u =>
    ⟨unitInterval.symm (e.symm (unitInterval.symm u)), by simp [f]⟩
  let g : I ≃o I := h1.orderIsoOfSurjective f h2
  refine ⟨(a.symm.trans g).trans b, fun t => ?_⟩
  have e1 : c.rev.rep t = c.rep (unitInterval.symm (a.symm t)) := by
    rw [← ha, OrderIso.apply_symm_apply]
  have e2 : d.rev.rep (((a.symm.trans g).trans b) t) = d.rep (e (unitInterval.symm (a.symm t))) := by
    show d.rev.rep (b (f (a.symm t))) = _
    rw [hb]
    simp [f]
  rw [e1, e2]
  exact he _

/-- A compact set off the two ends lies in a wide band. -/
theorem exists_band {K : Set Sph} (hK : IsCompact K) (h0 : pt 0 ∉ K) (h1 : pole ∉ K) :
    ∃ H : ℝ, 0 < H ∧ K ⊆ band 0 |H| := by
  have hc : ContinuousOn level K := by
    intro x hx
    have hx1 : x ≠ pole := fun h => h1 (h ▸ hx)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx1
    have hz : z ≠ 0 := fun h => h0 (h ▸ hx)
    refine ContinuousAt.continuousWithinAt ?_
    refine (OnePoint.continuousAt_coe (f := level)).2 ?_
    show ContinuousAt (fun w : ℂ => Real.log ‖w‖) z
    exact ContinuousAt.log continuous_norm.continuousAt (norm_ne_zero_iff.2 hz)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 1, by positivity, fun x hx => ?_⟩
  have h2 := hC x hx
  rw [Real.norm_eq_abs, abs_le] at h2
  have h3 : C ≤ |max C 1| := (le_max_left _ _).trans (le_abs_self _)
  refine ⟨?_, ?_⟩
  · rintro (h4 | ⟨-, h4⟩)
    · exact h1 (h4 ▸ hx)
    · linarith
  · rintro (h4 | ⟨-, h4⟩)
    · exact h0 (h4 ▸ hx)
    · linarith

theorem mid_compact {x : Curve} (hx : Good x) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    IsCompact (x.run '' Icc a b) ∧ pt 0 ∉ x.run '' Icc a b ∧ pole ∉ x.run '' Icc a b := by
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hs : Icc a b ⊆ I := Icc_subset_Icc ha.le hb.le
  refine ⟨isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run x).mono hs), ?_, ?_⟩
  · rintro ⟨t, ht, he⟩
    have := hx.1 (hs ht) h0I (he.trans hx.2.1.symm)
    linarith [ht.1]
  · rintro ⟨t, ht, he⟩
    have := hx.1 (hs ht) h1I (he.trans hx.2.2.1.symm)
    linarith [ht.2]

theorem exists_mat {x y : Curve} (hx : Good x) (hy : Good y) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (h : stubs r (x, x.rev) = stubs r (y, y.rev)) : ∃ H : ℝ, 0 < H ∧ Mat H x y := by
  obtain ⟨a, b, u, v, ha, hab, hb, hu, huv, hv, e1, e2⟩ := stubs_parts hx hy hr hr1 h
  obtain ⟨θ, hθ⟩ := share hx.1 hy.1 le_rfl ha (hab.trans hb).le le_rfl hu (huv.trans hv).le e1
  obtain ⟨η, hη⟩ := share hx.1 hy.1 (ha.trans hab).le hb le_rfl (hu.trans huv).le hv le_rfl e2
  have hd := sub_pos.2 hab
  have hd' := sub_pos.2 huv
  let μ : ℝ → ℝ := fun t => u + (v - u) * ((t - a) / (b - a))
  have μa : μ a = u := by simp [μ]
  have μb : μ b = v := by simp [μ, div_self hd.ne']
  have μm : StrictMono μ := fun s t hst => by
    have h1 : (s - a) / (b - a) < (t - a) / (b - a) := div_lt_div_of_pos_right (by linarith) hd
    have := mul_lt_mul_of_pos_left h1 hd'
    show u + _ < u + _
    linarith
  let ψ : ℝ → ℝ := fun t => if t ≤ a then θ t else if t ≤ b then μ t else η t
  have ψ1 : ∀ t, t ≤ a → ψ t = θ t := fun t ht => by simp only [ψ, ite_eq_left ht]
  have ψ2 : ∀ t, a ≤ t → t ≤ b → ψ t = μ t := fun t h1 h2 => by
    rcases h1.eq_or_lt with rfl | h1
    · rw [ψ1 _ le_rfl, hθ.right, μa]
    · simp only [ψ, ite_eq_right (not_le.2 h1), ite_eq_left h2]
  have ψ3 : ∀ t, b ≤ t → ψ t = η t := fun t h1 => by
    rcases h1.eq_or_lt with rfl | h1
    · rw [ψ2 _ hab.le le_rfl, μb, hη.left]
    · simp only [ψ, ite_eq_right (not_le.2 (hab.trans h1)), ite_eq_right (not_le.2 h1)]
  have m1 : ∀ t, a ≤ t → t ≤ b → μ t ∈ Icc u v := fun t h1 h2 => by
    rw [← μa, ← μb]
    exact ⟨μm.monotone h1, μm.monotone h2⟩
  have hmem : ∀ t ∈ I, ψ t ∈ I := fun t ht => by
    rcases le_total t a with h1 | h1
    · rw [ψ1 t h1]
      have h2 := hθ.mem t ⟨ht.1, h1⟩
      exact ⟨h2.1, h2.2.trans (huv.trans hv).le⟩
    rcases le_total t b with h2 | h2
    · rw [ψ2 t h1 h2]
      exact ⟨hu.le.trans (m1 t h1 h2).1, (m1 t h1 h2).2.trans hv.le⟩
    · rw [ψ3 t h2]
      have h3 := hη.mem t ⟨h2, ht.2⟩
      exact ⟨(hu.trans huv).le.trans h3.1, h3.2⟩
  have s1 : StrictMonoOn ψ (Icc 0 a) := hθ.mono.congr fun t ht => (ψ1 t ht.2).symm
  have s2 : StrictMonoOn ψ (Icc a b) := (μm.strictMonoOn _).congr fun t ht => (ψ2 t ht.1 ht.2).symm
  have s3 : StrictMonoOn ψ (Icc b 1) := hη.mono.congr fun t ht => (ψ3 t ht.1).symm
  have s12 : StrictMonoOn ψ (Icc 0 b) := by
    have := s1.union s2 (c := a) ⟨right_mem_Icc.2 ha.le, fun t ht => ht.2⟩
      ⟨left_mem_Icc.2 hab.le, fun t ht => ht.1⟩
    rwa [Icc_union_Icc_eq_Icc ha.le hab.le] at this
  have s123 : StrictMonoOn ψ I := by
    have := s12.union s3 (c := b) ⟨right_mem_Icc.2 (ha.trans hab).le, fun t ht => ht.2⟩
      ⟨left_mem_Icc.2 hb.le, fun t ht => ht.1⟩
    rwa [Icc_union_Icc_eq_Icc (ha.trans hab).le hb.le] at this
  have hsurj : ∀ w ∈ I, ∃ t ∈ I, ψ t = w := fun w hw => by
    rcases le_total w u with h1 | h1
    · obtain ⟨t, ht, he⟩ := hθ.surj w ⟨hw.1, h1⟩
      exact ⟨t, ⟨ht.1, ht.2.trans (hab.trans hb).le⟩, (ψ1 t ht.2).trans he⟩
    rcases le_total w v with h2 | h2
    · have hq : (w - u) / (v - u) ∈ I := ⟨div_nonneg (sub_nonneg.2 h1) hd'.le,
        (div_le_one hd').2 (by linarith)⟩
      have h3 := mul_nonneg hd.le hq.1
      have h4 := mul_le_mul_of_nonneg_left hq.2 hd.le
      have h5 : a ≤ a + (b - a) * ((w - u) / (v - u)) := by linarith
      have h6 : a + (b - a) * ((w - u) / (v - u)) ≤ b := by linarith
      refine ⟨_, ⟨ha.le.trans h5, h6.trans hb.le⟩, (ψ2 _ h5 h6).trans ?_⟩
      show u + (v - u) * ((a + (b - a) * ((w - u) / (v - u)) - a) / (b - a)) = w
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne', mul_div_cancel₀ _ hd'.ne', add_sub_cancel]
    · obtain ⟨t, ht, he⟩ := hη.surj w ⟨h2, hw.2⟩
      exact ⟨t, ⟨(ha.trans hab).le.trans ht.1, ht.2⟩, (ψ3 t ht.1).trans he⟩
  obtain ⟨e, he⟩ := iso_of hmem s123 hsurj
  obtain ⟨c1, c2, c3⟩ := mid_compact hx ha hb
  obtain ⟨c4, c5, c6⟩ := mid_compact hy hu hv
  obtain ⟨H, hH, hsub⟩ := exists_band (c1.union c4) (by simp only [mem_union, not_or]; exact ⟨c2, c5⟩)
    (by simp only [mem_union, not_or]; exact ⟨c3, c6⟩)
  refine ⟨H, hH, e, fun t => ?_⟩
  have r1 : x.rep t = x.run t := (N17_2Chart.run_coe x t).symm
  have r2 : y.rep (e t) = y.run (ψ t) := by rw [← he, N17_2Chart.run_coe]
  rw [r1, r2]
  rcases le_total (t : ℝ) a with h1 | h1
  · left; rw [ψ1 _ h1]; exact (hθ.run t ⟨t.2.1, h1⟩).symm
  rcases le_total (t : ℝ) b with h2 | h2
  · right
    rw [ψ2 _ h1 h2]
    exact ⟨hsub (Or.inl ⟨t, ⟨h1, h2⟩, rfl⟩), hsub (Or.inr ⟨_, m1 _ h1 h2, rfl⟩)⟩
  · left; rw [ψ3 _ h2]; exact (hη.run t ⟨h2, t.2.2⟩).symm

end IGBlueprint.Lib.N12_1Fin
