import IGBlueprint.Lib.N72_2FinLegLoc
import IGBlueprint.Lib.N72_2FinLegSeg
import IGBlueprint.Lib.N72_2FinLegJun
import IGBlueprint.Lib.N33_1FinBdWord
import IGBlueprint.Lib.N7_4FinBK
import IGBlueprint.Lib.N49_3FinStr
import IGBlueprint.Lib.N5_4PrefixLanding

/-!
# Node 72.2, the input 42.2: the path seen from `e` is the beginning of the path

`follow`: if the word seen from the real point `e` is legal and its sums on the side of `-e` are at least `avoid K` from the distance `|e|` on, then
almost surely the path of the field seen from `e`, mapped back, is an initial part of the path to infinity. The proof uses the local graph maps of
4.1 in the slit discs which avoid `-e`, and that the path seen from `e` does not visit the real line beyond `-e`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_2Fin.Leg

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N44_2Fin (psi psi_val psi_H target_pt)
open IGBlueprint.Lib.N7_4Fin (can can_facts)

variable {K e : ℝ} {w : Word}

/-! ### Normal forms -/

theorem can_ordered (K : ℝ) (w : Word) : (can K w).ordered := N5_2.word_ordered _ _ _ _

theorem can_paired (hK : 0 < K) (hw : w.ordered) : paired K (can K w) = paired K w :=
  N33_1FinBd.paired_eq_of_heights hK (can_ordered K w) hw finite_empty fun y _ => by rw [(can_facts hK hw).2.2.1]

theorem can_graph (hK : 0 < K) (hw : w.ordered) : graphPath K (can K w) = graphPath K w := by
  unfold graphPath FieldGraph
  rw [can_paired hK hw]

theorem can_field (hK : 0 < K) (hw : w.ordered) : (can K w).field K = w.field K := by
  rw [← N37_3.paired_snd hK (can_ordered K w), can_paired hK hw, N37_3.paired_snd hK hw]

/-! ### One slit disc -/

/-- **The local paths in one slit disc.** -/
theorem exists_launch (hK : 0 < K) (h41 : Local41 K) (hw : w.legal) (he : e ≠ 0) (hv : (w.retarget K e).legal)
    (Φ : Fam K (can K w)) {S : ℂ → ℂ} (hS : Sym 1 S) (hs : ∀ x : ℝ, |x| < 1 → 0 < e * ((S x).re + e)) (m : ℕ) :
    ∀ᵐ p ∂paired K (can K (w.retarget K e)), p.1.run 0 = pt 0 → p.1.trace ⊆ closure half →
      ∀ h : HField, Φ.good h → p.2 = targetField K e h → ∀ T ∈ unitInterval,
      (∀ t ∈ Icc 0 T, ∃ z ∈ closedBall (0 : ℂ) (rad 1 m), p.1.run t = pt (S z)) →
      ((p.1.part 0 T).map (targetMap e)).Prefix (graphPath K (can K w) h) := by
  have hav : ∀ x : ℝ, |x| < 1 → (S x).re ≠ -e := fun x hx h => by have := hs x hx; rw [h] at this; simp at this
  have hF : Sym 1 (fun z => psi e (S z)) := sym_frame he hS hav
  have hr0 : (can K w).ready := (can_facts hK hw.1).2.1.2 (N5_2.ready_of_legal hw)
  have hr1 : (can K (w.retarget K e)).ready := (can_facts hK hv.1).2.1.2 (N5_2.ready_of_legal hv)
  obtain ⟨n, T, R, hR, hR1, hT, hTF, hon⟩ := exists_pair (q := Φ.q m) (Φ.sym m)
    (Φ.dense m) hF (rad_pos le_rfl m) (rad_lt (θ := 3 / 4) (θ' := 1) (by norm_num) m)
    (rad_lt (θ := 1 / 4) (θ' := 3 / 4) (by norm_num) m) (rad_lt_one (by norm_num) m)
  have hE : Sym R (fun z => S (T z)) := hS.comp hT fun z hz => (hTF z hz).1
  obtain ⟨β, hβ, hβ0⟩ := hE.exists_lift
  have hQR : Sym R (Φ.q m n) := (Φ.sym m n).mono hT.pos hR1
  have haR : Lift (ball 0 R) (Φ.q m n) (Φ.a m n) := lift_mono (Φ.lift m n) (ball_subset_ball hR1)
  have ha0 : ∀ x : ℝ, |x| < R → Φ.a m n x = 0 := fun x hx => Φ.lift0 m n x (hx.trans_le hR1)
  have h1 := rad_pos (θ := 3 / 4) (by norm_num) m
  have h12 := rad_lt (θ := 1 / 2) (θ' := 3 / 4) (by norm_num) m
  have h23 := rad_lt (θ := 1 / 4) (θ' := 1 / 2) (by norm_num) m
  have hr3 := rad_pos (θ := 1 / 4) (by norm_num) m
  have hsR : ∀ x : ℝ, |x| < R → 0 < e * ((S (T x)).re + e) := fun x hx => by
    have h2 := (hTF x (Sym.mem_ball_real.2 hx)).1
    rw [hT.real_eq hx] at h2 ⊢
    exact hs _ (Sym.mem_ball_real.1 h2)
  have hcom : ∀ z ∈ ball (0 : ℂ) R, targetMap e (pt (S (T z))) = pt (Φ.q m n z) := fun z hz => by
    have h2 := sym_avoid hS hav (hTF z hz).1
    rw [target_pt h2, ← psi_val h2]
    exact congrArg pt (hTF z hz).2
  have hvA : (lau (can K w) (Φ.q m n) (Φ.a m n)).valid (nestOf m) := lau_valid hQR hr3 hR hr0 haR
  have hvB : (lau (can K (w.retarget K e)) (fun z => S (T z)) β).valid (nestOf m) := lau_valid hE hr3 hR hr1 hβ
  have hmat : (lau (can K w) (Φ.q m n) (Φ.a m n)).matchesOn (nestOf m) K
      (lau (can K (w.retarget K e)) (fun z => S (T z)) β) :=
    lau_matches hR haR ha0 hβ hβ0 K fun x hx =>
      match_target hK hw.1 he hQR hE (fun x hx => (hTF x (Sym.mem_ball_real.2 hx)).2) hsR (hx.trans hR)
  have hag := (agree_other hK h41 hvA hvB hmat (Φ.meas m n) (Φ.agree m n)).1
  filter_upwards [hag] with p hp hp0 hph h hgood hph' T₁ hT₁ hin
  obtain ⟨g0, g1, g2⟩ := hgood
  have e1 : (lau (can K w) (Φ.q m n) (Φ.a m n)).localField (nestOf m) K h =
      (lau (can K (w.retarget K e)) (fun z => S (T z)) β).localField (nestOf m) K p.2 := by
    rw [hph']
    exact field_target he hQR hE haR hβ (by simpa using ha0 0 (by simpa using hT.pos)) (by simpa using hβ0 0 (by simpa using hT.pos))
      (fun z hz => (hTF z hz.2).2) (V := hCap (rad (1 / 2) m)) (by
        rw [points_hCap]
        exact halfDisk_sub _ (h23.trans hR).le) K h
  have e2 : (lau (can K w) (Φ.q m n) (Φ.a m n)).segment (nestOf m) (graphPath K (can K w) h) =
      (lau (can K (w.retarget K e)) (fun z => S (T z)) β).segment (nestOf m) p.1 := by
    rw [← g2 m n, e1, hp]
  refine segment_prefix hQR hE h1 h12 h23 hR hr0 hr1 haR hβ hp0 hph g0 g1 e2
    (fun z hz => hcom z (cdisk_sub_ball (h12.trans (h23.trans hR)) hz)) hT₁ fun t ht => ?_
  obtain ⟨z, hz, e⟩ := hin t ht
  obtain ⟨z', hz', e'⟩ := hon z hz
  exact ⟨z', hz', by rw [e, ← e']⟩

/-! ### All slit discs -/

/-- The ends of the slits. -/
def endL (e : ℝ) (q : ℚ) : ℝ := if 0 < e then e else q
def endR (e : ℝ) (q : ℚ) : ℝ := if 0 < e then q else -e

theorem ends_pos (he : e ≠ 0) {q : ℚ} (hq : 0 < q) : 0 < endL e q ∧ 0 < endR e q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold endL endR
  split_ifs with h
  · exact ⟨h, hq'⟩
  · exact ⟨hq', neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) he)⟩

theorem ends_side (he : e ≠ 0) {q : ℚ} {y : ℝ} (h1 : -endL e q < y) (h2 : y < endR e q) : 0 < e * (y + e) := by
  unfold endL at h1
  unfold endR at h2
  rcases lt_or_gt_of_ne he with h | h
  · rw [ite_eq_right (not_lt.2 h.le)] at h2
    exact mul_pos_of_neg_of_neg h (by linarith)
  · rw [ite_eq_left h] at h1
    exact mul_pos h (by linarith)

/-- **A part of the path seen from `e` which does not visit the real line beyond `-e`.** -/
theorem follow_part (hK : 0 < K) (h41 : Local41 K) (hw : w.legal) (he : e ≠ 0) (hv : (w.retarget K e).legal) (Φ : Fam K (can K w)) :
    ∀ᵐ p ∂paired K (can K (w.retarget K e)), p.1.run 0 = pt 0 → p.1.trace ⊆ closure half →
      ∀ h : HField, Φ.good h → p.2 = targetField K e h → ∀ T ∈ unitInterval,
      (∀ t ∈ Icc 0 T, p.1.run t ≠ pole ∧ ∀ y : ℝ, p.1.run t = realPt y → 0 < e * (y + e)) →
      ((p.1.part 0 T).map (targetMap e)).Prefix (graphPath K (can K w) h) := by
  have hex : ∀ q : ℚ, ∃ S : ℂ → ℂ, 0 < q → Sym 1 S ∧ (∀ x : ℝ, |x| < 1 → 0 < e * ((S x).re + e)) ∧
      ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ -endL e q < ζ.re ∧ ζ.re < endR e q) → ∃ z ∈ ball (0 : ℂ) 1, S z = ζ := fun q => by
    by_cases hq : 0 < q
    · obtain ⟨S, h1, h2, h3⟩ := exists_slit (ends_pos he hq).1 (ends_pos he hq).2
      exact ⟨S, fun _ => ⟨h1, fun x hx => ends_side he (h2 x hx).1 (h2 x hx).2, h3⟩⟩
    · exact ⟨id, fun h => absurd h hq⟩
  choose S hS using hex
  have hall : ∀ᵐ p ∂paired K (can K (w.retarget K e)), ∀ (q : ℚ) (m : ℕ), 0 < q → p.1.run 0 = pt 0 → p.1.trace ⊆ closure half →
      ∀ h : HField, Φ.good h → p.2 = targetField K e h → ∀ T ∈ unitInterval,
      (∀ t ∈ Icc 0 T, ∃ z ∈ closedBall (0 : ℂ) (rad 1 m), p.1.run t = pt (S q z)) →
      ((p.1.part 0 T).map (targetMap e)).Prefix (graphPath K (can K w) h) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun m => ?_
    by_cases hq : 0 < q
    · obtain ⟨h1, h2, -⟩ := hS q hq
      exact (exists_launch hK h41 hw he hv Φ h1 h2 m).mono fun p hp _ => hp
    · exact Eventually.of_forall fun p h => absurd h hq
  filter_upwards [hall] with p hp hp0 hph h hgood hph' T hT hin
  set A : Set Sph := p.1.run '' Icc 0 T with hA
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn
    ((N60_4Fin.run_cont p.1).continuousOn)
  have hCc : IsCompact (value '' A) := hAc.image_of_continuousOn fun x hx => by
    obtain ⟨t, ht, rfl⟩ := hx
    exact (N4_5.continuousAt_value (hin t ht).1).continuousWithinAt
  have hval : ∀ t ∈ Icc 0 T, p.1.run t = pt (value (p.1.run t)) := fun t ht => (N17_2Chart.pt_value (hin t ht).1).symm
  obtain ⟨M, hM⟩ := hCc.isBounded.exists_norm_le
  obtain ⟨q, hq⟩ := exists_rat_gt (max M 0)
  have hq0 : 0 < q := by exact_mod_cast (le_max_right M 0).trans_lt hq
  obtain ⟨h1, -, h5⟩ := hS q hq0
  have hCs : ∀ ζ ∈ value '' A, ∃ z ∈ ball (0 : ℂ) 1, S q z = ζ := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine h5 _ ?_
    set ζ := value (p.1.run t) with hζ
    have hi : 0 ≤ ζ.im := by
      have h6 : p.1.run t ∈ closure half := hph ⟨t, ⟨ht.1, ht.2.trans hT.2⟩, rfl⟩
      rw [hval t ht] at h6
      exact N1_1.mem_closure_half h6
    rcases hi.eq_or_lt with h6 | h6
    · refine Or.inr ⟨h6.symm, ?_⟩
      have h7 : p.1.run t = realPt ζ.re := by
        refine (hval t ht).trans (congrArg pt (Complex.ext (by rw [Complex.ofReal_re]) ?_))
        rw [Complex.ofReal_im, h6]
      have h8 := (hin t ht).2 _ h7
      have h9 : |ζ.re| ≤ M := (Complex.abs_re_le_norm ζ).trans (hM _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      have h10 := abs_le.1 (h9.trans ((le_max_left M 0).trans hq.le))
      have h11 := abs_lt.1 (h9.trans_lt ((le_max_left M 0).trans_lt hq))
      unfold endL endR
      rcases lt_or_gt_of_ne he with h | h
      · rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.le)]
        exact ⟨h11.1, by nlinarith⟩
      · rw [ite_eq_left h, ite_eq_left h]
        exact ⟨by nlinarith, h11.2⟩
    · exact Or.inl h6
  obtain ⟨r, -, hr1', hr⟩ := Sym.exists_radius h1 hCc hCs
  obtain ⟨m, hm⟩ := rad_exists hr1'
  refine hp q m hq0 hp0 hph h hgood hph' T hT fun t ht => ?_
  obtain ⟨z, hz, e2⟩ := hr _ ⟨p.1.run t, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨z, ball_subset_closedBall (ball_subset_ball hm.le hz), by rw [e2, ← hval t ht]⟩

theorem isClosed_prefix (d : Curve) : IsClosed {c : Curve | c.Prefix d} := by
  have h : {c : Curve | c.Prefix d} = (fun t : ℝ => d.part 0 t) '' unitInterval := by
    ext c
    constructor
    · rintro ⟨t, ht, h⟩; exact ⟨t, ht, h⟩
    · rintro ⟨t, ht, h⟩; exact ⟨t, ht, h⟩
  rw [h]
  exact (isCompact_Icc.image (N5_4.continuous_prefix d)).isClosed

/-- **The path seen from `e` is the beginning of the path to infinity.** -/
theorem follow (hK : 4 < K) (hw : w.legal) (he : e ≠ 0) (hv : (w.retarget K e).legal) {s : Side} (hs : -e ∈ s.ray)
    (hc : ∀ d ≥ |e|, avoid K ≤ (w.retarget K e).cum s d) :
    ∀ᵐ h ∂w.field K, ((graphPath K (w.retarget K e) (targetField K e h)).map (targetMap e)).Prefix (graphPath K w h) := by
  have hK0 : 0 < K := by linarith
  have h41 : Local41 K := (IGBlueprint.n4_1 K hK0).1
  have hr0 : (can K w).ready := (can_facts hK0 hw.1).2.1.2 (N5_2.ready_of_legal hw)
  obtain ⟨Φ⟩ := nonempty_fam h41 hr0
  have h1 := follow_part hK0 h41 hw he hv Φ
  have h2 := N4_1.ae_paired_geom hK0 (can_ordered K (w.retarget K e))
  rw [can_paired hK0 hv.1] at h1 h2
  have h3 := ae_graph hK0 hv.1 ((h1.and h2).and (junction K hK _ hv))
  rw [← N49_3Fin.target_law hK0 hw.1 he] at h3
  have h4 := ae_of_ae_map (N33_1FinBd.measurable_targetField he).aemeasurable h3
  have h5 := Φ.ae_good hK0 (can_ordered K w)
  rw [can_field hK0 hw.1] at h5
  filter_upwards [h4, h5] with h h4 h5
  obtain ⟨⟨h6, h7, h8⟩, -, h9, h10, h11⟩ := h4
  rw [can_graph hK0 hw.1] at h6
  set p := graphPath K (w.retarget K e) (targetField K e h) with hp
  have key : ∀ T ∈ Ico (0 : ℝ) 1, ((p.part 0 T).map (targetMap e)).Prefix (graphPath K w h) := fun T hT => by
    refine h6 h7 h8 h h5 rfl T ⟨hT.1, hT.2.le⟩ fun t ht => ⟨h10 t ⟨ht.1, ht.2.trans_lt hT.2⟩, fun y hy => ?_⟩
    by_contra hn
    refine h11 s |e| (abs_pos.2 he) hc t ⟨ht.1, ht.2.trans_lt hT.2⟩ y ?_ ?_ hy
    · cases s
      · have a1 : 0 < (-1 : ℝ) * -e := hs
        show 0 < (-1 : ℝ) * y
        nlinarith
      · have a1 : 0 < (1 : ℝ) * -e := hs
        show 0 < (1 : ℝ) * y
        nlinarith
    · rcases lt_or_gt_of_ne he with h | h
      · rw [abs_of_neg h]; exact le_trans (by nlinarith) (le_abs_self y)
      · rw [abs_of_pos h]; exact le_trans (by nlinarith) (neg_le_abs y)
  have hcont : Continuous fun T : ℝ => (p.part 0 T).map (targetMap e) :=
    (N17_2Chart.continuous_mapCurve (N33_1Fin.continuous_targetMap he)).comp (N5_4.continuous_prefix p)
  have hcl := (isClosed_prefix (graphPath K w h)).preimage hcont
  have h12 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  have h13 : (1 : ℝ) ∈ (fun T : ℝ => (p.part 0 T).map (targetMap e)) ⁻¹' {c | c.Prefix (graphPath K w h)} :=
    hcl.closure_subset_iff.2 key h12
  have h14 : ((p.part 0 1).map (targetMap e)).Prefix (graphPath K w h) := h13
  rwa [N1_1.part_zero_one] at h14

end IGBlueprint.Lib.N72_2Fin.Leg
