import IGBlueprint.Lib.N12_2FinCut
import IGBlueprint.Lib.N10_7FinGlu
import IGBlueprint.Lib.N6_3Cut

/-!
# Node 12.2: the cuts of the walks

* `part_close`: a middle part of a curve is close to the curve if the two ends are small;
* `Lst.exists`, `lst_level`: last visits exist; `lst_ray`: along a wall;
* `lst_share`: a last visit in the common end of two paths;
* `arc_cut`: each arc of tested walks has a last visit of its gate, and the part before it is near the end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_5Fin (Par par_rev par_map share Share)
open IGBlueprint.Lib.N9_3Fin (Rim)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-! ### Small ends -/

theorem part_close {c : Curve} {s t ε : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (h1 : ∀ u ∈ Icc 0 s, sdist (c.run s) (c.run u) ≤ ε)
    (h2 : ∀ u ∈ Icc t 1, sdist (c.run t) (c.run u) ≤ ε) : dist (c.part s t) c ≤ ε := by
  have hd := sub_pos.2 hst
  have hsI : s ∈ I := ⟨hs, hst.le.trans ht⟩
  have h0 : 0 ≤ ε := (CurveBorel.sdist_self (c.run s)).symm.le.trans (h1 s ⟨hs, le_rfl⟩)
  let cl : ℝ → ℝ := fun u => max s (min u t)
  have clc : Continuous cl := by fun_prop
  have clm : ∀ u, cl u ∈ Icc s t := fun u => ⟨le_max_left _ _, max_le hst.le (min_le_right _ _)⟩
  have clI : ∀ u, cl u ∈ I := fun u => ⟨hs.trans (clm u).1, (clm u).2.trans ht⟩
  let p : RawCurve := ⟨fun u => c.run (s + (t - s) * u), (N17_2Window.continuous_run c).comp (by fun_prop)⟩
  let q : RawCurve := ⟨fun u => c.run (cl u), (N17_2Window.continuous_run c).comp (clc.comp continuous_subtype_val)⟩
  let ψ : I → I := fun u => ⟨(cl u - s) / (t - s), div_nonneg (sub_nonneg.2 (clm u).1) hd.le,
    (div_le_one hd).2 (sub_le_sub_right (clm u).2 _)⟩
  have e1 : c.part s t = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun u => rfl
  have hψc : Continuous fun u : ℝ => (cl u - s) / (t - s) := (clc.sub continuous_const).div_const _
  have e2 : Curve.ofRaw q = Curve.ofRaw p := by
    refine N6_3.ofRaw_comp_mono (ψ := ψ) ((hψc.comp continuous_subtype_val).subtype_mk _)
      (fun a b hab => ?_) (Subtype.ext ?_) (Subtype.ext ?_) fun u => ?_
    · have hab' : (a : ℝ) ≤ b := hab
      have h3 : cl a ≤ cl b := max_le_max le_rfl (min_le_min hab' le_rfl)
      show (cl a - s) / (t - s) ≤ (cl b - s) / (t - s)
      exact div_le_div_of_nonneg_right (sub_le_sub_right h3 _) hd.le
    · show (cl 0 - s) / (t - s) = 0
      have : cl 0 = s := max_eq_left ((min_le_left _ _).trans hs)
      rw [this, sub_self, zero_div]
    · show (cl 1 - s) / (t - s) = 1
      have : cl 1 = t := by show max s (min 1 t) = t; rw [min_eq_right ht, max_eq_right hst.le]
      rw [this, div_self hd.ne']
    · show c.run (cl u) = c.run (s + (t - s) * ((cl u - s) / (t - s)))
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have e3 : c = Curve.ofRaw c.rep := (CurveMeas.ofRaw_rep c).symm
  rw [e1, ← e2]
  conv_lhs => rw [e3]
  rw [CurveBorel.dist_ofRaw]
  refine (CurveBorel.matchCost_le_mc _ _ (OrderIso.refl _)).trans (CurveBorel.mc_le _ _ _ fun u => ?_)
  show sdist (c.run (cl u)) (c.rep u) ≤ ε
  rw [← N17_2Chart.run_coe]
  rcases le_total (u : ℝ) s with h | h
  · have : cl u = s := max_eq_left ((min_le_left _ _).trans h)
    rw [this]; exact h1 _ ⟨u.2.1, h⟩
  rcases le_total (u : ℝ) t with h' | h'
  · have : cl u = u := by show max s (min (u : ℝ) t) = u; rw [min_eq_left h', max_eq_right h]
    rw [this, CurveBorel.sdist_self]; exact h0
  · have : cl u = t := by show max s (min (u : ℝ) t) = t; rw [min_eq_right h', max_eq_right hst.le]
    rw [this]; exact h2 _ ⟨h', u.2.2⟩

/-! ### Existence of last visits -/

theorem Lst.exists {a : Curve} {Z : Set Sph} (hZ : IsClosed Z) (h : (a.trace ∩ Z).Nonempty) : ∃ s, Lst a Z s := by
  obtain ⟨_, ⟨u, hu, rfl⟩, huZ⟩ := h
  have hK : IsCompact (I ∩ a.run ⁻¹' Z) := isCompact_Icc.inter_right (hZ.preimage (N17_2Window.continuous_run a))
  obtain ⟨s, hs, hm⟩ := hK.exists_isGreatest ⟨u, hu, huZ⟩
  exact ⟨s, hs.1, hs.2, fun v hv hsv hvZ => absurd (hm ⟨hv, hvZ⟩) (not_le.2 hsv)⟩

theorem level_iff {e : End} {d : ℝ} {z : Sph} : z ∈ extendedLevel e d ↔ z ≠ pt 0 ∧ z ≠ pole ∧ e.sign * level z = d := by
  have h1 : ∀ x : ℝ, e.sign * x = d ↔ x = e.sign * d := fun x => by
    have := sign_sq e
    constructor
    · rintro rfl; rw [← mul_assoc, this, one_mul]
    · rintro rfl; rw [← mul_assoc, this, one_mul]
  rw [h1]
  show (¬ (z = pole ∨ (z ≠ pt 0 ∧ e.sign * d < level z)) ∧ ¬ (z = pt 0 ∨ (z ≠ pole ∧ level z < e.sign * d))) ↔ _
  constructor
  · rintro ⟨h2, h3⟩
    push Not at h2 h3
    exact ⟨h3.1, h2.1, le_antisymm (h2.2 h3.1) (h3.2 h2.1)⟩
  · rintro ⟨h2, h3, h4⟩
    simp [h2, h3, h4]

theorem level_half {e : End} {d : ℝ} : tip e ∉ extendedLevel e d := fun h => by
  cases e
  exacts [(level_iff.1 h).1 rfl, (level_iff.1 h).2.1 rfl]

/-- Every chord has a last visit of a level. -/
theorem lst_level {e : End} {c : Curve} (hc : halfChord c) (d : ℝ) : ∃ s, 0 < s ∧ s < 1 ∧ Lst (e.outward c) (extendedLevel e d) s := by
  obtain ⟨s, hs⟩ := Lst.exists (a := e.outward c) (N14_1.isClosed_atLevel (e.sign * d)) (by
    rw [out_trace]; exact N14_1.trace_meets_level hc.1 hc.2.1 _)
  have h1 : ∀ e', tip e' ∉ extendedLevel e d := fun e' h => by
    cases e'
    exacts [(level_iff.1 h).1 rfl, (level_iff.1 h).2.1 rfl]
  refine ⟨s, lt_of_le_of_ne hs.mem.1 fun h => h1 e ?_, lt_of_le_of_ne hs.mem.2 fun h => h1 (if e = .bottom then .top else .bottom) ?_, hs⟩
  · rw [← out_start hc]; show (e.outward c).run 0 ∈ _; rw [h]; exact hs.hit
  · rw [← out_finish hc]; show (e.outward c).run 1 ∈ _; rw [← h]; exact hs.hit

/-- A point of a wall on a level. -/
theorem ray_unique {e : End} {d : ℝ} {σ : Side} {x y : Sph} (hx : x ∈ closure σ.physicalRay) (hy : y ∈ closure σ.physicalRay)
    (h1 : x ∈ extendedLevel e d) (h2 : y ∈ extendedLevel e d) : x = y := by
  obtain ⟨a1, a2, a3⟩ := level_iff.1 h1
  obtain ⟨b1, b2, b3⟩ := level_iff.1 h2
  rw [N10_7Fin.closure_ray] at hx hy
  rcases hx with rfl | rfl | ⟨u, hu, rfl⟩
  · exact absurd rfl a1
  · exact absurd rfl a2
  rcases hy with rfl | rfl | ⟨v, hv, rfl⟩
  · exact absurd rfl b1
  · exact absurd rfl b2
  have h3 : e.sign * level (realPt u) = e.sign * level (realPt v) := a3.trans b3.symm
  have h4 : level (realPt u) = level (realPt v) := by cases e <;> · simp only [End.sign] at h3; linarith
  have hu' : 0 < σ.sign * u := hu
  have hv' : 0 < σ.sign * v := hv
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu'
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv'
  have h5 : |u| = |v| := by
    have h6 : Real.log ‖(u : ℂ)‖ = Real.log ‖(v : ℂ)‖ := h4
    rw [Complex.norm_real, Complex.norm_real] at h6
    exact Real.log_injOn_pos (abs_pos.2 hu0) (abs_pos.2 hv0) h6
  congr 1
  cases σ <;> simp only [Side.sign] at hu' hv'
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h5; linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h5; exact h5

/-- A path from an end meets a level before it is on the other side. -/
theorem meets {e : End} {d : ℝ} {a : Curve} (h0 : a.start = tip e) {u : ℝ} (hu : u ∈ I) (h : a.run u ∉ e.near d) :
    ∃ v ∈ Icc 0 u, a.run v ∈ extendedLevel e d := by
  by_contra hn
  push Not at hn
  have hpre : IsPreconnected (a.run '' Icc 0 u) := isPreconnected_Icc.image _ (N17_2Window.continuous_run a).continuousOn
  let far : Set Sph := {z | (z ≠ pt 0 ∧ z ≠ pole ∧ e.sign * level z < d) ∨ z = tip (if e = .bottom then .top else .bottom)}
  have hO : IsOpen (e.near d) := by
    have : e.near d = {z | if e = .bottom then low (-d) z else high d z} := by
      ext z; rw [near_iff]
      cases e
      · show z = pt 0 ∨ _ ↔ (z = pt 0 ∨ (z ≠ pole ∧ level z < -d))
        by_cases hz : z = pt 0
        · simp [hz]
        · simp only [hz, false_or, ne_eq, not_false_eq_true, true_and, End.sign]
          exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
      · show z = pole ∨ _ ↔ (z = pole ∨ (z ≠ pt 0 ∧ d < level z))
        by_cases hz : z = pole
        · simp [hz]
        · simp [hz, End.sign]
    rw [this]; cases e
    exacts [N14_1.isOpen_low _, N14_1.isOpen_high _]
  have hF : IsOpen far := by
    have : far = {z | if e = .bottom then high (-d) z else low d z} := by
      ext z
      cases e
      · show (_ ∨ z = pole) ↔ (z = pole ∨ (z ≠ pt 0 ∧ -d < level z))
        by_cases hz : z = pole
        · simp [hz]
        · simp only [hz, false_or, or_false, ne_eq, not_false_eq_true, true_and, End.sign]
          exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
      · show (_ ∨ z = pt 0) ↔ (z = pt 0 ∨ (z ≠ pole ∧ level z < d))
        by_cases hz : z = pt 0
        · simp [hz]
        · simp [hz, End.sign]
    rw [this]; cases e
    exacts [N14_1.isOpen_high _, N14_1.isOpen_low _]
  have h0I : (0 : ℝ) ∈ Icc 0 u := ⟨le_rfl, hu.1⟩
  have hdis : Disjoint (e.near d) far := by
    rw [disjoint_left]
    intro z h1 h2
    have hpp : pole ≠ pt 0 := OnePoint.infty_ne_coe 0
    rcases near_iff.1 h1 with rfl | ⟨a1, a2, a3⟩
    · rcases h2 with ⟨b1, b2, -⟩ | h2
      · cases e
        exacts [b1 rfl, b2 rfl]
      · cases e
        exacts [hpp h2.symm, hpp h2]
    · rcases h2 with ⟨-, -, b3⟩ | rfl
      · linarith
      · cases e
        exacts [a2 rfl, a1 rfl]
  have hcov : a.run '' Icc 0 u ⊆ e.near d ∪ far := by
    rintro _ ⟨v, hv, rfl⟩
    by_contra h3
    rw [mem_union, not_or] at h3
    obtain ⟨h4, h5⟩ := h3
    refine hn v hv (level_iff.2 ?_)
    have h6 : a.run v ≠ tip e := fun h => h4 (h ▸ tip_near e d)
    have h7 : a.run v ≠ tip (if e = .bottom then .top else .bottom) := fun h => h5 (Or.inr h)
    have h8 : a.run v ≠ pt 0 ∧ a.run v ≠ pole := by cases e; exacts [⟨h6, h7⟩, ⟨h7, h6⟩]
    refine ⟨h8.1, h8.2, le_antisymm ?_ ?_⟩
    · by_contra h9; exact h4 (near_iff.2 (Or.inr ⟨h8.1, h8.2, not_le.1 h9⟩))
    · by_contra h9; exact h5 (Or.inl ⟨h8.1, h8.2, not_le.1 h9⟩)
  have hs := hpre.subset_left_of_subset_union hO hF hdis hcov ⟨a.run 0, mem_image_of_mem _ h0I, by
    rw [show a.run 0 = tip e from h0]; exact tip_near e d⟩
  exact h (hs (mem_image_of_mem _ ⟨hu.1, le_rfl⟩))

/-- Along a wall the part before the last visit of a level is behind this level. -/
theorem lst_ray {e : End} {d r : ℝ} {σ : Side} {a : Curve} (ha : a.Simple) (h0 : a.start = tip e) {s : ℝ}
    (hr : ∀ u ∈ Icc 0 s, a.run u ∈ closure σ.physicalRay) (hs : Lst a (extendedLevel e d) s) (hd : r < d) :
    a.run '' Icc 0 s ⊆ e.near r := by
  rintro _ ⟨u, hu, rfl⟩
  have huI : u ∈ I := ⟨hu.1, hu.2.trans hs.mem.2⟩
  by_cases h : a.run u ∈ e.near d
  · exact near_anti hd.le h
  · obtain ⟨v, hv, h1⟩ := meets h0 huI h
    have h2 := ray_unique (hr v ⟨hv.1, hv.2.trans hu.2⟩) (hr s ⟨hs.mem.1, le_rfl⟩) h1 hs.hit
    have h3 := ha ⟨hv.1, hv.2.trans huI.2⟩ hs.mem h2
    have h4 : u = s := le_antisymm hu.2 (h3 ▸ hv.2)
    rw [h4]
    obtain ⟨a1, a2, a3⟩ := level_iff.1 hs.hit
    exact near_iff.2 (Or.inr ⟨a1, a2, by linarith⟩)

/-! ### Common ends -/

/-- The common end of two paths on their clocks. -/
theorem same_split {R : Region} {a b : Curve} (ha : a.Simple) (hb : b.Simple) (h : SameEndVisits R a b) (h0 : a.start ∈ R)
    (h0' : b.start ∈ R) : ∃ t ∈ Ioc (0 : ℝ) 1, ∃ t' ∈ Ioc (0 : ℝ) 1, a.part 0 t = b.part 0 t' ∧
      (∀ u ∈ Icc t 1, a.run u ∉ R) ∧ ∀ u ∈ Icc t' 1, b.run u ∉ R := by
  obtain ⟨_, ⟨t, ht, rfl⟩, ⟨t', ht', he⟩, h1, h2⟩ := h
  rw [after_part ha ht, N15_1.trace_part a ht.1 ht.2 le_rfl] at h1
  rw [← he, after_part hb ht', N15_1.trace_part b ht'.1 ht'.2 le_rfl] at h2
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, ht.2⟩, t', ⟨lt_of_le_of_ne ht'.1 fun h => ?_, ht'.2⟩, he.symm,
    fun u hu hR => disjoint_left.1 h1 (mem_image_of_mem _ hu) hR, fun u hu hR => disjoint_left.1 h2 (mem_image_of_mem _ hu) hR⟩
  · exact disjoint_left.1 h1 (mem_image_of_mem _ ⟨h.symm.le, zero_le_one⟩) h0
  · exact disjoint_left.1 h2 (mem_image_of_mem _ ⟨h.symm.le, zero_le_one⟩) h0'

/-- A last visit in the common end. -/
theorem lst_share {R Z : Region} {a b : Curve} (ha : a.Simple) (hb : b.Simple) (h : SameEndVisits R a b) (h0 : a.start ∈ R)
    (h0' : b.start ∈ R) (hZ : Z ⊆ R) {s : ℝ} (hs : Lst a Z s) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ s', 0 < s' ∧ s' < 1 ∧ Lst b Z s' ∧ a.part 0 s = b.part 0 s' := by
  obtain ⟨t, ht, t', ht', he, h1, h2⟩ := same_split ha hb h h0 h0'
  obtain ⟨θ, hθ⟩ := share ha hb le_rfl ht.1 ht.2 le_rfl ht'.1 ht'.2 he
  have hst : s < t := by
    by_contra hn
    exact h1 s ⟨not_lt.1 hn, hs1.le⟩ (hZ hs.hit)
  have hsi : s ∈ Icc 0 t := ⟨hs0.le, hst.le⟩
  have h0i : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1.le⟩
  have hti : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
  have k0 : 0 < θ s := by have := hθ.mono h0i hsi hs0; rwa [hθ.left] at this
  have k1 : θ s < t' := by have := hθ.mono hsi hti hst; rwa [hθ.right] at this
  refine ⟨θ s, k0, k1.trans_le ht'.2, ⟨⟨k0.le, k1.le.trans ht'.2⟩, by rw [hθ.run s hsi]; exact hs.hit, fun u hu hsu hub => ?_⟩, ?_⟩
  · by_cases hut : u ≤ t'
    · obtain ⟨v, hv, rfl⟩ := hθ.surj u ⟨hu.1, hut⟩
      rw [hθ.run v hv] at hub
      exact hs.last v ⟨hv.1, hv.2.trans ht.2⟩ ((hθ.mono.lt_iff_lt hsi hv).1 hsu) hub
    · exact h2 u ⟨(not_le.1 hut).le, hu.2⟩ (hZ hub)
  · have := hθ.part ha hb le_rfl ht.2 le_rfl ht'.2 h0i hsi hs0
    rwa [hθ.left] at this

theorem same_symm {R : Region} {a b : Curve} (h : SameEndVisits R a b) : SameEndVisits R b a := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  exact ⟨c, h2, h1, h4, h3⟩

theorem gate_near {A : ArcLabel} {e : End} {L n d : ℝ} {mid : Bool} (hA : A.valid e L n mid) (hL : 0 < L) :
    A.gate e d ⊆ e.near (d - L) := by
  intro z hz
  rw [mem_gate] at hz
  have h1 : dl (e.sign * d) z ∈ half := (v_half hA.1).1 hz
  have h2 : dl (e.sign * d) z ∈ band 0 (L / 2) := hA.2.1 (image_mono (sep_subset _ _) hz)
  obtain ⟨n0, n1⟩ := half_ne h1
  have h3 : -L < e.sign * level (dl (e.sign * d) z) := by
    obtain ⟨a1, a2⟩ := h2
    have b1 : level (dl (e.sign * d) z) ≤ L / 2 := by
      by_contra hn; exact a1 (Or.inr ⟨n0, by linarith⟩)
    have b2 : -(L / 2) ≤ level (dl (e.sign * d) z) := by
      by_contra hn; exact a2 (Or.inr ⟨n1, by linarith⟩)
    cases e <;> simp only [End.sign] <;> simp only [End.sign] at b1 b2 <;> linarith
  have h4 := near_zoom.1 (near_iff.2 (Or.inr ⟨n0, n1, h3⟩))
  rwa [← sub_eq_add_neg] at h4

theorem level_near {e : End} {d r : ℝ} (h : r < d) : extendedLevel e d ⊆ e.near r := fun _ hz => by
  obtain ⟨a1, a2, a3⟩ := level_iff.1 hz
  exact near_iff.2 (Or.inr ⟨a1, a2, by linarith⟩)

/-- **The cut of an arc of tested walks.** The gate is that of the label, or the level at the centre. -/
theorem arc_cut {p : Profile} {S : Labels} {e : End} {L d : ℝ} (hv : S.valid p e L) (hL : 0 < L) {h : Fin S.w} {w : Walks}
    (hw : w.proper) (ht : S.shieldOK p e L h d w) (s : Side) (first : Bool) :
    ∃ τ, 0 < τ ∧ τ < 1 ∧
      Lst (e.outward (walkArc w s first)) (if e.activePart (p.wall s) first then (S.edge h s).gate e d else extendedLevel e d) τ ∧
      (e.outward (walkArc w s first)).run '' Icc 0 τ ⊆ e.near (d - 40 * L) := by
  obtain ⟨hu, hf⟩ := ht
  obtain ⟨u1, u2, u3, -⟩ := hu s
  have hs := fun i => (hw.2 s i).1
  have hc := fun i => (hw.2 s i).2
  have os := fun i => out_simple (e := e) (hs i)
  have o0 := fun i => out_start (e := e) (hc i)
  have o1 : ∀ i, (e.outward (walkArc w s i)).start ∈ e.near (d - 40 * L) := fun i => by rw [o0]; exact tip_near _ _
  have mono : ∀ {a b : Curve} {τ τ' : ℝ}, a.part 0 τ = b.part 0 τ' → 0 < τ → τ < 1 → 0 < τ' → τ' < 1 →
      a.run '' Icc 0 τ ⊆ e.near (d - 40 * L) → b.run '' Icc 0 τ' ⊆ e.near (d - 40 * L) := fun {a b τ τ'} he h1 h2 h3 h4 h5 => by
    have := congrArg Curve.trace he
    rw [N15_1.trace_part a le_rfl h1.le h2.le, N15_1.trace_part b le_rfl h3.le h4.le] at this
    rwa [← this]
  -- the shield with a label
  have shd : e.wallValue (p.wall s) ≠ 0 → ∃ τ, 0 < τ ∧ τ < 1 ∧ Lst (e.outward (walkArc w s false)) ((S.edge h s).gate e d) τ ∧
      (e.outward (walkArc w s false)).run '' Icc 0 τ ⊆ e.near (d - 40 * L) := fun h0 => by
    obtain ⟨τ, h1, h2, h3, h4, -⟩ := fits_cut (hv.2.1 h s h0) (by simp) (hc false) (hs false) (hf s h0)
    exact ⟨τ, h1, h2, h3, h4.trans (near_anti (by linarith))⟩
  -- the first pass along the wall
  have fst : e.wallValue (p.wall s) ≤ 0 → ∃ τ, 0 < τ ∧ τ < 1 ∧ Lst (e.outward (walkArc w s true)) (extendedLevel e d) τ ∧
      (e.outward (walkArc w s true)).run '' Icc 0 τ ⊆ e.near (d - 40 * L) := fun h0 => by
    obtain ⟨-, _, ⟨t, ht, rfl⟩, h1, h2⟩ := u2 h0
    obtain ⟨τ, t0, t1, hτ⟩ := lst_level (e := e) (hc true) d
    refine ⟨τ, t0, t1, hτ, lst_ray (os true) (o0 true) (σ := s) (fun u hu => h1 ?_) hτ (by linarith)⟩
    rw [N15_1.trace_part _ le_rfl ht.1 ht.2]
    refine mem_image_of_mem _ ⟨hu.1, hu.2.trans ?_⟩
    by_contra hn
    rw [after_part (os true) ht, N15_1.trace_part _ ht.1 ht.2 le_rfl] at h2
    exact disjoint_left.1 h2 (mem_image_of_mem _ ⟨(not_le.1 hn).le, t1.le⟩) (level_near (by linarith) hτ.hit)
  cases first
  · by_cases h0 : e.wallValue (p.wall s) = 0
    · have : ¬ e.activePart (p.wall s) false := fun h => (show e.wallValue (p.wall s) ≠ 0 from h) h0
      rw [ite_eq_right this]
      obtain ⟨τ, t0, t1, hτ, h3⟩ := fst h0.le
      obtain ⟨τ', t0', t1', hτ', he⟩ := lst_share (os true) (os false) (u3 h0) (o1 _) (o1 _) (level_near (by linarith)) hτ t0 t1
      exact ⟨τ', t0', t1', hτ', mono he t0 t1 t0' t1' h3⟩
    · rw [ite_eq_left (show e.activePart (p.wall s) false from h0)]
      exact shd h0
  · by_cases h0 : 0 < e.wallValue (p.wall s)
    · rw [ite_eq_left (show e.activePart (p.wall s) true from h0)]
      obtain ⟨τ, t0, t1, hτ, h3⟩ := shd h0.ne'
      obtain ⟨τ', t0', t1', hτ', he⟩ := lst_share (os false) (os true) (same_symm (u1 h0)) (o1 _) (o1 _)
        ((gate_near (hv.2.1 h s h0.ne') hL).trans (near_anti (by linarith))) hτ t0 t1
      exact ⟨τ', t0', t1', hτ', mono he t0 t1 t0' t1' h3⟩
    · rw [ite_eq_right (show ¬ e.activePart (p.wall s) true from h0)]
      exact fst (not_lt.1 h0)

end IGBlueprint.Lib.N12_2Fin
