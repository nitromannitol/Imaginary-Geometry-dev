import IGBlueprint.Lib.N36_2FinFwd
import IGBlueprint.Lib.N14_2FinReturn
import IGBlueprint.Lib.N32_3Fin

/-!
# Node 36.2, step `BlockStep`: the disk and the future path

`Lnk`: the traversal `A` of a disk follows the future path at the times `g s`, and all visits of the disk are such times.
`link`: this holds for each disk of a mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

theorem openH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- **The traversal `A` of the disk `V` follows the path `E`.** -/
structure Lnk (A : Curve) (f : SphereMap) (E : ℝ → Sph) (V : Set Sph) (g : I → I) : Prop where
  mono : StrictMono g
  cont : Continuous g
  eq : ∀ s : I, f (A.run s) = E (g s)
  ran : ∀ u : I, E u ∈ V → u ∈ range g
  cvx : Cvx {u : I | E u ∈ V}
  ends : ∀ s : I, g s ∈ closure {u : I | E u ∈ V}
  bij : BijOn f half V
  cf : ContinuousOn f (closure half)
  bd : ∀ x ∈ closure half, f x ∈ V → x ∈ half
  start : A.start = pt 0
  finish : A.finish = pole
  trace : A.trace = closure half

theorem rep_nc {A : Curve} (h : A.start ≠ A.finish) : NC A.run := by
  intro a ha b hb hab
  obtain ⟨t, h1, h2, h3⟩ := N1_1.rep_ne_on_interval A (N1_1.Lc_pos_of_ne h) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab
  refine ⟨t, ⟨h1, h2⟩, ?_⟩
  rw [N1_2.run_eq_rep, show a = ((⟨a, ha⟩ : I) : ℝ) from rfl, N1_2.run_eq_rep]
  exact h3

section Countable

attribute [local instance] CurveBorel.sphMetric

/-- A path which moves in the countable fibers of a map is mapped to a path which is constant on no interval. -/
theorem nc_comp {A : Curve} {f : SphereMap} (nA : NC A.run) (hA : A.trace ⊆ closure half)
    (hf : ∀ p, {x ∈ closure half | f x = p}.Countable) : NC (f ∘ A.run) := by
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  have h1 : A.run '' Icc a b ⊆ {x ∈ closure half | f x = f (A.run a)} := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hA ⟨t, ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, rfl⟩, hn t ht⟩
  have h2 : (A.run '' Icc a b).Subsingleton :=
    (hf _).isTotallyDisconnected _ h1 (isPreconnected_Icc.image _ (N36_2Fin.cont A).continuousOn)
  obtain ⟨t, ht, hne⟩ := nA a ha b hb hab
  exact hne (h2 ⟨t, ht, rfl⟩ ⟨a, left_mem_Icc.2 hab.le, rfl⟩)

end Countable

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ} {l : Lens}

/-- The disk in the sphere. -/
abbrev vis (l : Lens) (z : ℂ) : Set Sph := onSphere (l.window z)

theorem vis_eq (l : Lens) (z : ℂ) : vis l z = pt '' points (l.window z) := rfl

theorem fib_countable (hv : l.valid) (hc : IsCompact (closure (points l.dom))) (z : ℂ) (p : Sph) :
    {x ∈ closure half | l.chartAt z x = p}.Countable := by
  obtain ⟨-, hm, -, hb, -⟩ := hv
  have hr : closure l.room ⊆ packed '' closure (points l.dom) := by
    refine closure_minimal (image_mono subset_closure) (hc.image ?_).isClosed
    exact OnePoint.continuous_coe.comp N29_5Fin.continuous_pk
  refine Set.MapsTo.countable_of_injOn (f := l.chart)
    (t := packed '' ({w | Complex.exp w + z = value p})) ?_ (hb.injOn.mono fun x hx => hx.1) ?_
  · rintro x ⟨hx, he⟩
    obtain ⟨w, -, hw⟩ := hr (hb.mapsTo hx)
    refine ⟨w, ?_, hw⟩
    have h1 : l.chartAt z x = pt (Complex.exp w + z) := by
      show translate z (expPacked (l.chart x)) = _
      rw [← hw, N29_5Fin.packed_eq, N34_5FinPrj.expPacked_pk]; rfl
    show Complex.exp w + z = value p
    rw [← he, h1]; rfl
  · refine Set.Countable.image ?_ _
    by_cases h : ∃ w₀, Complex.exp w₀ + z = value p
    · obtain ⟨w₀, h0⟩ := h
      refine (countable_range fun n : ℤ => w₀ + n * (2 * π * Complex.I)).mono fun w hw => ?_
      have : Complex.exp w = Complex.exp w₀ := add_right_cancel (hw.trans h0.symm)
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
      exact ⟨n, hn.symm⟩
    · push Not at h
      rw [show {w | Complex.exp w + z = value p} = ∅ from eq_empty_iff_forall_notMem.2 h]
      exact countable_empty

/-- **The chart is open.** -/
theorem open_img {f : SphereMap} {V : Set Sph} (h : IsUniformization f half V) (hV : pole ∉ V) {B : Set ℂ} (hB : IsOpen B)
    (hBH : B ⊆ H) : IsOpen (f '' (pt '' B)) := by
  obtain ⟨-, -, hb, -, hd⟩ := h
  have hfin : ∀ z ∈ H, f (pt z) ≠ pole := fun z hz e => hV (e ▸ hb.mapsTo ⟨z, hz, rfl⟩)
  have hF : DifferentiableOn ℂ (localCoord f) H := fun z hz => (hd z ⟨z, hz, rfl⟩ (hfin z hz)).differentiableWithinAt
  have hv : ∀ z ∈ H, pt (localCoord f z) = f (pt z) := fun z hz => N14_2Fin.pt_value_eq (hfin z hz)
  have hi : InjOn (localCoord f) H := fun z hz w hw e =>
    OnePoint.coe_injective (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ((hv z hz).symm.trans ((congrArg pt e).trans (hv w hw))))
  have e : f '' (pt '' B) = pt '' (localCoord f '' B) := by
    rw [image_image, image_image]
    exact image_congr fun z hz => (hv z (hBH hz)).symm
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hF hi hB hBH)

/-- The boundary of the half-plane is not mapped into the disk. -/
theorem bd_of {f : SphereMap} {V : Set Sph} (h : Extended f half V) (hV : pole ∉ V) : ∀ x ∈ closure half, f x ∈ V → x ∈ half := by
  intro x hx hf
  obtain ⟨y, hy, hyx⟩ := h.1.2.2.1.surjOn hf
  by_contra hn
  have hne : x ≠ y := fun e => hn (e ▸ hy)
  obtain ⟨N, M, oN, oM, mN, mM, hd⟩ := t2_separation hne
  obtain ⟨w, hw, rfl⟩ := hy
  have hB : IsOpen (H ∩ pt ⁻¹' M) := openH.inter (oM.preimage OnePoint.continuous_coe)
  have h1 := (open_img h.1 hV hB inter_subset_left).mem_nhds ⟨pt w, ⟨w, ⟨hw, mM⟩, rfl⟩, hyx⟩
  have h2 : ∀ᶠ p in 𝓝[closure half] x, f p ∈ f '' (pt '' (H ∩ pt ⁻¹' M)) := h.2 x hx h1
  have h3 : ∃ᶠ p in 𝓝 x, p ∈ half := mem_closure_iff_frequently.1 hx
  obtain ⟨p, hp, hp1, hp2⟩ := (h3.and_eventually ((eventually_nhdsWithin_iff.1 h2).and (oN.mem_nhds mN))).exists
  obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hp1 (subset_closure hp)
  have e2 := h.1.2.2.1.injOn ⟨v, hv.1, rfl⟩ hp e
  exact hd.le_bot ⟨hp2, e2 ▸ hv.2⟩

theorem pole_vis (z : ℂ) : pole ∉ vis l z := by
  rintro ⟨w, -, h⟩
  exact OnePoint.coe_ne_infty _ h

/-- The data of a disk of a mark. -/
theorem disk_data (G : Geo k q L R c) (hl : l.atWalls k (wls (L i) (R i)) .right) :
    Extended (l.chartAt (q i)) half (vis l (q i)) ∧ l.orderedBlock (q i) (c.side (q i) .right) ∧
      ∀ p, {x ∈ closure half | l.chartAt (q i) x = p}.Countable := by
  rcases le_or_gt k 2 with h | h
  · obtain ⟨h1, h2, h3, -⟩ := (G.one h i).2 l hl
    rw [← h1] at h2
    exact ⟨h2.1.1, h3, fun p => (Set.Subsingleton.countable fun x hx y hy => h2.2 hx.1 hy.1 (hx.2.trans hy.2.symm))⟩
  · obtain ⟨h1, h2, -, h4⟩ := (G.many h i .right).2.2 l hl
    refine ⟨h2.1, ?_, fib_countable hl.1.1 h1 _⟩
    have : c.outward (q i) .right = c.side (q i) .right := by
      unfold Contour.outward Side.select
      exact ite_eq_right (by simp)
    rwa [this] at h4

theorem contour_area (G : Geo k q L R c) : c.atArea := by
  obtain ⟨_, _, _, F, _, _⟩ := G.world
  exact F.area

/-- **The traversal of a disk follows the future path.** -/
theorem link (G : Geo k q L R c) (hl : l.atWalls k (wls (L i) (R i)) .right) : ∃ g,
    Lnk (l.traversalOf (q i) (c.side (q i) .right)) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) g := by
  obtain ⟨hf, ⟨h1, h2, h3, h4⟩, h5⟩ := disk_data G hl
  have ha := contour_area G
  set a := c.side (q i) .right with had
  set A := l.traversalOf (q i) a with hAd
  obtain ⟨a1, a2, a3, a4⟩ : l.inCoordinates (q i) a A := Classical.epsilon_spec h4.exists
  set S := l.hits (q i) a with hSd
  have hSI : S ⊆ I := fun t ht => ht.1
  have hb : BddBelow S := bddBelow_Icc.mono hSI
  have hb' : BddAbove S := bddAbove_Icc.mono hSI
  have hα : sInf S ∈ I := ⟨le_csInf h1 fun t ht => (hSI ht).1, (csInf_le hb h1.some_mem).trans (hSI h1.some_mem).2⟩
  have hβ : sSup S ∈ I := ⟨(hSI h1.some_mem).1.trans (le_csSup hb' h1.some_mem), csSup_le h1 fun t ht => (hSI ht).2⟩
  have hle : sInf S ≤ sSup S := (csInf_le hb h1.some_mem).trans (le_csSup hb' h1.some_mem)
  have hlt : sInf S < sSup S := by
    refine lt_of_le_of_ne hle fun e => ?_
    have h6 : (l.block (q i) a).trace = a.run '' Icc (sInf S) (sSup S) := N15_1.trace_part a hα.1 hle hβ.2
    rw [← e, Icc_self, image_singleton] at h6
    rw [h6] at h3
    have h7 : (vis l (q i)).Subsingleton := fun x hx y hy => by
      have e1 := h3 ▸ subset_closure hx
      have e2 := h3 ▸ subset_closure hy
      exact (mem_singleton_iff.1 e1).trans (mem_singleton_iff.1 e2).symm
    have h8 := hf.1.2.2.1
    have n1 : pt Complex.I ∈ half := ⟨_, by show (0:ℝ) < _; simp, rfl⟩
    have n2 : pt (2 * Complex.I) ∈ half := ⟨_, by show (0:ℝ) < _; simp, rfl⟩
    have := OnePoint.coe_injective (h8.injOn n1 n2 (h7 (h8.mapsTo n1) (h8.mapsTo n2)))
    have := congrArg Complex.im this
    norm_num at this
  have hne : A.start ≠ A.finish := by rw [a1, a2]; exact OnePoint.coe_ne_infty _
  have hmap : MapsTo A.run I (closure half) := fun t ht => a3 ▸ ⟨t, ht, rfl⟩
  have hc1 : ContinuousOn (l.chartAt (q i) ∘ A.run) I := hf.2.comp (N36_2Fin.cont A).continuousOn hmap
  obtain ⟨e, g, g1, g2, g3, g4, g5, g6⟩ := sync (fw_cont ha.1) (fw_nc ha.2.2) (side_fw c (q i)) hα hβ hlt hc1
    (nc_comp (rep_nc hne) a3.subset h5) a4
  have hits : ∀ t : I, fw c (q i) t ∈ vis l (q i) ↔ (e t : ℝ) ∈ S := fun t => by
    rw [← g5]; exact ⟨fun h => ⟨(e t).2, h⟩, fun h => h.2⟩
  have himg : e '' {t : I | fw c (q i) t ∈ vis l (q i)} = Subtype.val ⁻¹' S := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hits x).1 hx
    · intro ht
      refine ⟨e.symm t, (hits _).2 ?_, e.apply_symm_apply t⟩
      rw [e.apply_symm_apply]; exact ht
  refine ⟨g, g1, g2, g6, fun t ht => ?_, ?_, fun s => ?_, hf.1.2.2.1, hf.2, bd_of hf (pole_vis _), a1, a2, a3⟩
  · have h7 := (hits t).1 ht
    have m1 : g 0 ≤ t := by rw [← e.le_iff_le, g3]; exact csInf_le hb h7
    have m2 : t ≤ g 1 := by rw [← e.le_iff_le, g4]; exact le_csSup hb' h7
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (zero_le_one' I) g2.continuousOn ⟨m1, m2⟩
    exact ⟨x, hx⟩
  · refine Cvx.preimage e.continuous e.strictMono ?_
    rw [himg]
    exact Cvx.of_closure hSI h2
  · have m1 : sInf S ≤ e (g s) := by
      have : e (g 0) ≤ e (g s) := e.monotone (g1.monotone s.2.1)
      rw [g3] at this; exact this
    have m2 : (e (g s) : ℝ) ≤ sSup S := by
      have : e (g s) ≤ e (g 1) := e.monotone (g1.monotone s.2.2)
      rw [g4] at this; exact this
    have m3 : (e (g s) : ℝ) ∈ closure S := by rw [h2]; exact ⟨m1, m2⟩
    have m4 : e (g s) ∈ closure (e '' {t : I | fw c (q i) t ∈ vis l (q i)}) := by
      rw [himg, closure_subtype, Subtype.image_preimage_coe, inter_eq_right.2 hSI]; exact m3
    rw [e.continuous.isClosedMap.closure_image_eq_of_continuous e.continuous] at m4
    obtain ⟨x, hx, h6⟩ := m4
    rwa [← e.injective h6]

end IGBlueprint.Lib.N36_2Fin
