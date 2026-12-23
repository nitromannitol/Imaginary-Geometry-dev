import IGBlueprint.Lib.N53_1FinKCov
import IGBlueprint.Lib.N48_2FinScn
import IGBlueprint.Lib.N48_4FinDck

/-!
# Node 53.1, `HostStep`: the two rays of a mark bound its past

`Sc`: a disk of the future with the reversed curve `B` and the label `ℓ` of the mark `m`; `A = B.byLabel ℓ`. `past_up`: up to the landing the rays are over
points of `A`, and they land on the line of their side. `past_rim`: a point of the half-plane on the frontier of `A` is on one of the rays, before the landing.
`past_side`: the real points of `A` are those beyond the landing point. For the last claim: the wall of the disk is in the closed past of the mark, so a real point of
`A` is on a ray of the mark, and the rays do not cover an interval of the wall before the landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Nice pos crv Ridge Mat CR)
open IGBlueprint.Lib.N32_1Fin (World pth Lf Rt Lt)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N48_2Fin (Sc exch_pt exch_exch inv_H left_eq)
open IGBlueprint.Lib.N48_4Fin (Chd)

/-- The left region is the right region of the exchanged families. -/
theorem rt_sw {E E' : ℂ → PlaneRay} {v : ℂ} (hE : Nice (E v)) (hE' : Nice (E' v)) (d : ℤ) : Rt E' E (1 - d) v = Lf E E' d v := by
  have h : ∀ a : ℂ, Complex.exp (a + N31_6Fin.turn d) + v = Complex.exp a + v := fun a => by rw [N31_6Fin.exp_turn]
  ext w
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a + N31_6Fin.turn (-d), ⟨?_, ?_⟩, by simp only [N31_6Fin.exp_turn]⟩
    · have := (N31_6Fin.shift_sides hE (0 + 1 - (1 - d)) (-d) a).1.2 ha.1
      rwa [show 0 + 1 - (1 - d) + -d = 0 by ring] at this
    · have := (N31_6Fin.shift_sides hE' (0 + 1) (-d) a).2.2 ha.2
      rwa [show (0 : ℤ) + 1 + -d = 0 + 1 - d by ring] at this
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a + N31_6Fin.turn d, ⟨?_, ?_⟩, h a⟩
    · have := (N31_6Fin.shift_sides hE 0 d a).1.2 ha.1
      rwa [show (0 : ℤ) + d = 0 + 1 - (1 - d) by ring] at this
    · have := (N31_6Fin.shift_sides hE' (0 + 1 - d) d a).2.2 ha.2
      rwa [show (0 : ℤ) + 1 - d + d = 0 + 1 by ring] at this

namespace Pln
variable {k : ℝ} {E E' : ℂ → PlaneRay} {δ : ℤ} {AA PP : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens}
variable {q : ℕ → ℂ} {v : ℂ} {L R : ℕ → Ray} {c : Contour} {i m : ℕ} {B : Curve} {ℓ : ℂ}
variable (G : Pln k E E' (range q) δ AA PP s₀ s₁ t₀ t₁ l (q i) (q m)) (F : N32_2Fin.Full E E' (range q) c c.through)
  (X : Sc k q v L R c i m l B ℓ) (hB : Chd B)

/-- The points of the past of the label which are visited again. -/
def Mt (B : Curve) (ℓ : ℂ) : Set ℂ := {ζ | exchange (pt ζ) ∈ (B.byLabel ℓ).trace ∩ B.run '' Icc (B.firstTime {pt ℓ}) 1}

include G in
theorem at_cl {ζ : ℂ} (h : ζ ∈ closure H) : l.chartAt (q i) (pt ζ) = pt (Complex.exp (l.liftMap ζ) + q i) :=
  N50_2Fin.chart_cl G.val G.cpt (q i) (pt_cl' h)

include G in
theorem loc_eq {ζ : ℂ} (h : ζ ∈ closure H) : localCoord (l.chartAt (q i)) ζ = Complex.exp (l.liftMap ζ) + q i := by
  show value (l.chartAt (q i) (pt ζ)) = _
  rw [G.at_cl h]; rfl

include X in
theorem tr_run : (B.byLabel ℓ).trace = B.run '' Icc 0 (B.firstTime {pt ℓ}) := X.rev.tr_eq X.lab

include X in
theorem cl_tr : IsClosed (B.byLabel ℓ).trace := by
  rw [tr_run X]; exact (isCompact_Icc.image (N17_2Window.continuous_run B)).isClosed

omit X in
theorem cl_fut : IsClosed (B.run '' Icc (B.firstTime {pt ℓ}) 1) := (isCompact_Icc.image (N17_2Window.continuous_run B)).isClosed

include X in
theorem tr_or {x : Sph} (hx : x ∈ closure half) : x ∈ (B.byLabel ℓ).trace ∨ x ∈ B.run '' Icc (B.firstTime {pt ℓ}) 1 := by
  rw [← X.rev.trace] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [tr_run X]
  rcases le_total t (B.firstTime {pt ℓ}) with h | h
  exacts [.inl ⟨t, ⟨ht.1, h⟩, rfl⟩, .inr ⟨t, ⟨h, ht.2⟩, rfl⟩]

include X hB in
/-- The set `Mt` is a compact set of the closed half-plane without the origin. -/
theorem mt_cpt : IsCompact (Mt B ℓ) ∧ Mt B ℓ ⊆ closure H ∧ (0 : ℂ) ∉ Mt B ℓ := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := X.rev.time X.lab
  have hsub : (B.byLabel ℓ).trace ⊆ closure half := fun x hx => by
    rw [tr_run X] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [← X.rev.trace]; exact ⟨t, ⟨ht.1, ht.2.trans h1.le⟩, rfl⟩
  have hp : pole ∉ (B.byLabel ℓ).trace := by
    rw [tr_run X]
    rintro ⟨t, ht, e⟩
    exact hB.fn' t ⟨ht.1, ht.2.trans_lt h1⟩ e
  have h0' : pt 0 ∉ B.run '' Icc (B.firstTime {pt ℓ}) 1 := by
    rintro ⟨t, ht, e⟩
    exact hB.st' t ⟨h0.trans_le ht.1, ht.2⟩ e
  refine ⟨?_, fun ζ hζ => ?_, fun h => ?_⟩
  · have hK : IsClosed ((B.byLabel ℓ).trace ∩ B.run '' Icc (B.firstTime {pt ℓ}) 1) := (cl_tr X).inter cl_fut
    have hK' : IsCompact (exchange ⁻¹' ((B.byLabel ℓ).trace ∩ B.run '' Icc (B.firstTime {pt ℓ}) 1)) :=
      (hK.preimage N17_2Rev.continuous_exchange).isCompact
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hK' fun x hx => ?_
    induction x using OnePoint.rec with
    | infty =>
      refine absurd hx.2 ?_
      show exchange pole ∉ _
      rwa [N17_2Ends.exchange_pole]
    | coe x => exact ⟨x, rfl⟩
  · have h3 : exchange (exchange (pt ζ)) ∈ closure half := N17_2Raw.mapsTo_exchange (hsub hζ.1)
    rw [exch_exch] at h3
    rcases N5_2Fin.closure_half_cases h3 with e | ⟨w, hw, e⟩
    · exact absurd e (OnePoint.coe_ne_infty _)
    · rw [OnePoint.coe_injective e]; exact N29_7Fin.mem_clH.2 hw
  · refine hp ?_
    have : exchange (pt 0) ∈ _ := h.1
    rwa [N17_2Ends.exchange_pt_zero] at this

include G F X in
theorem sides : points (c.openSide (q m) .left) = (c.η '' Ici (c.through (q m)))ᶜ ∧
    (∃ d, IsOpen (Rt E E' d (q m)) ∧ points (c.openSide (q m) .left) = Lf E E' d (q m) ∧ Disjoint (Lf E E' d (q m)) (Rt E E' d (q m)) ∧
      Lf E E' d (q m) ∪ Rt E E' d (q m) = (tr (pth E (q m)) (q m) ∪ tr (pth E' (q m)) (q m))ᶜ ∧
      tr (pth E (q m)) (q m) ∪ tr (pth E' (q m)) (q m) ⊆ closure (Lf E E' d (q m)) ∧
      tr (G.wall .left) (q i) ∪ tr (G.wall .right) (q i) ⊆ closure (Lf E E' d (q m))) := by
  refine ⟨left_eq X.geo X.sites m, ?_⟩
  obtain ⟨d, hd⟩ := G.W.alt _ G.hu
  obtain ⟨h1, -, -, h2, h3⟩ := N32_3Fin.sideStep k E E' _ G.W X.sites.dy c _ F _ G.hu d hd
  have hlt : Lt E (q i) (q m) := (F.thru.lt _ G.hz _ G.hu).2 X.lt
  have hw1 := (N32_3Fin.confineStep k E E' _ G.W _ G.hu d hd _ G.hz).1 hlt
  refine ⟨d, N32_1Fin.open_rt G.W G.hu d, h1, h3, h2, (N32_3Fin.tr_closure G.W G.hu hd).trans inter_subset_left, union_subset hw1 ?_⟩
  -- the other wall, by exchanging the families
  have h4 : ¬ Lt E' (q i) (q m) := fun h =>
    (N32_1Fin.idx_one G.W.sw G.hz G.hu G.ne.symm 0).1 ((N32_1Fin.rightStep k E E' _ G.W _ G.hz _ G.hu G.ne.symm).2 hlt) h.2
  have h5 : Lt E' (q m) (q i) := (N32_1Fin.antiStep k E' E _ G.W.sw _ G.hu _ G.hz G.ne).2 h4
  exact rt_sw (E := E) (E' := E') (G.W.nL _ G.hu) (G.W.nR _ G.hu) d ▸ (N32_3Fin.confineStep k E' E _ G.W.sw _ G.hu _ (N32_1Fin.alt_symm hd) _ G.hz).2 h5

/-- The clock of the wall of the side `s`. -/
theorem clock (s : Side) : ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioi 0) ∧ StrictMonoOn τ (Ioi 0) ∧ ∀ y > 0, l.liftMap ((s.sign * y : ℝ) : ℂ) = G.own s (τ y) := by
  obtain ⟨-, τ, σ, w⟩ := N29_7Fin.exists_walls G.str.la G.str.lc G.val G.wal
  cases s
  · refine ⟨fun y => σ (-y), w.lc.comp continuousOn_neg fun y hy => (show -y < 0 from neg_lt_zero.2 hy), fun a ha b hb hab => w.la (show -b < 0 from neg_lt_zero.2 hb) (show -a < 0 from neg_lt_zero.2 ha) (neg_lt_neg hab),
      fun y hy => ?_⟩
    have := w.left (-y) (neg_lt_zero.2 hy)
    simpa [Side.sign, own, Side.select] using this
  · refine ⟨τ, w.rc, w.rm, fun y hy => ?_⟩
    have := w.right y hy
    simpa [Side.sign, own, Side.select] using this

theorem mark_off (s : Side) (r : ℝ) : G.wall s r ≠ q m := fun h => by
  obtain ⟨c, -, hc⟩ := G.wall_lift s
  have h1 : Complex.exp (c r) + q m = G.wall s r := congrFun hc r
  exact Complex.exp_ne_zero (c r) (add_eq_right.1 (h1.trans h))

theorem ray_tr (s : Side) (r : ℝ) : G.ray s r ∈ tr (pth E (q m)) (q m) ∪ tr (pth E' (q m)) (q m) := by
  cases s
  exacts [.inl (.inr ⟨r, rfl⟩), .inr (.inr ⟨r, rfl⟩)]

include F X in
/-- **A point of a ray inside the disk is over a point of `Mt`.** -/
theorem ray_mt {s : Side} {b : ℝ → ℂ} (h : G.Lft s b) (r : ℝ) (hr : b r ∈ points l.dom) : ∃ ζ ∈ Mt B ℓ, l.liftMap ζ = b r := by
  obtain ⟨ζ, hζ, e⟩ := G.lm_bij.surjOn hr
  obtain ⟨-, d, -, h1, -, h2, h3, -⟩ := G.sides F X
  have hz0 := N43_5Fin.ne_zero_of_H hζ
  have hf : localCoord (l.chartAt (q i)) ζ = G.ray s r := by rw [G.loc_eq (subset_closure hζ), e, h.val]
  have hinv : ∀ {w : ℂ}, w ∈ H → -(-w⁻¹)⁻¹ = w := fun {w} hw => by rw [inv_neg, neg_neg, inv_inv]
  have hnl : ∀ w ∈ H, localCoord (l.chartAt (q i)) w ∉ Lf E E' d (q m) → exchange (pt w) ∈ (B.byLabel ℓ).trace := fun w hw hn => by
    by_contra hc
    rw [exch_pt (N43_5Fin.ne_zero_of_H hw), X.off_iff (inv_H hw), hinv hw, h1] at hc
    exact hn hc
  have hnl' : ∀ w ∈ H, exchange (pt w) ∈ (B.byLabel ℓ).trace → localCoord (l.chartAt (q i)) w ∉ Lf E E' d (q m) := fun w hw hn hc => by
    rw [← h1] at hc
    rw [exch_pt (N43_5Fin.ne_zero_of_H hw)] at hn
    exact (X.off_iff (inv_H hw)).2 (by rwa [hinv hw]) hn
  refine ⟨ζ, ⟨hnl ζ hζ fun hc => ?_, ?_⟩, e⟩
  · have := h2.le (.inl (hf ▸ hc))
    exact this (G.ray_tr s r)
  · by_contra hc
    have ho : IsOpen (localCoord (l.chartAt (q i)) '' {w | w ∈ H ∧ exchange (pt w) ∉ B.run '' Icc (B.firstTime {pt ℓ}) 1}) :=
      SmallGammaGeodesics.CC.isOpen_image_conf
        (N1_1.isOpen_H.inter (cl_fut.isOpen_compl.preimage (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe)))
        (X.conf.1.mono fun w hw => hw.1) (X.conf.2.injOn.mono fun w hw => hw.1)
    have h4 : G.ray s r ∈ closure (Lf E E' d (q m)) := h3 (G.ray_tr s r)
    obtain ⟨_, ⟨w, hw, rfl⟩, h5⟩ := mem_closure_iff.1 h4 _ ho ⟨ζ, ⟨hζ, hc⟩, hf⟩
    have h6 : exchange (pt w) ∈ closure half := N17_2Raw.mapsTo_exchange (subset_closure ⟨w, hw.1, rfl⟩)
    exact hnl' w hw.1 ((tr_or X h6).resolve_right hw.2) h5

include F X in
/-- **The frontier of the past.** -/
theorem past_rim {b : Side → ℝ → ℂ} (h : ∀ s, G.Lft s (b s)) {T t : Side → ℝ} (hT : ∀ s, Mat (G.ray s) (G.wall s) (T s) (t s)) {ζ : ℂ} (hζ : ζ ∈ H)
    (hf : exchange (pt ζ) ∈ frontier (B.byLabel ℓ).trace) : Complex.exp (l.liftMap ζ) + q i = q m ∨ ∃ s, ∃ r ≤ T s, l.liftMap ζ = b s r := by
  obtain ⟨-, d, ho, h1, hdj, h2, -, -⟩ := G.sides F X
  have e := G.loc_eq (subset_closure hζ)
  have hinv : -(-ζ⁻¹)⁻¹ = ζ := by rw [inv_neg, neg_neg, inv_inv]
  have hz0 := N43_5Fin.ne_zero_of_H hζ
  rw [exch_pt hz0] at hf
  have hnl : localCoord (l.chartAt (q i)) ζ ∉ Lf E E' d (q m) := fun hc =>
    (X.off_iff (inv_H hζ)).2 (by rwa [hinv, h1]) ((cl_tr X).frontier_subset hf)
  have hnr : localCoord (l.chartAt (q i)) ζ ∉ Rt E E' d (q m) := fun hc => by
    have hcf : ContinuousOn (fun w => localCoord (l.chartAt (q i)) (-w⁻¹)) H :=
      X.conf.1.continuousOn.comp ((continuousOn_id.inv₀ fun w hw => N43_5Fin.ne_zero_of_H hw).neg) fun w hw => inv_H hw
    have hV := hcf.isOpen_inter_preimage N1_1.isOpen_H ho
    refine hf.2 (mem_interior.2 ⟨_, ?_, OnePoint.isOpenEmbedding_coe.isOpenMap _ hV, ⟨-ζ⁻¹, ⟨inv_H hζ, ?_⟩, rfl⟩⟩)
    · rintro _ ⟨w, hw, rfl⟩
      by_contra hn
      have h3 := (X.off_iff hw.1).1 hn
      rw [h1] at h3
      exact Set.disjoint_left.1 hdj h3 hw.2
    · show localCoord (l.chartAt (q i)) (-(-ζ⁻¹)⁻¹) ∈ Rt E E' d (q m)
      rwa [hinv]
  have h3 : localCoord (l.chartAt (q i)) ζ ∈ tr (pth E (q m)) (q m) ∪ tr (pth E' (q m)) (q m) := by
    by_contra hc
    exact ((Set.ext_iff.1 h2 _).2 hc).elim hnl hnr
  rw [e] at h3
  have h4 : Complex.exp (l.liftMap ζ) + q i = q m ∨ ∃ s r, G.ray s r = Complex.exp (l.liftMap ζ) + q i := by
    rcases h3 with (h3 | ⟨r, h3⟩) | (h3 | ⟨r, h3⟩)
    exacts [.inl h3, .inr ⟨.left, r, h3⟩, .inl h3, .inr ⟨.right, r, h3⟩]
  refine h4.imp_right fun ⟨s, r, h5⟩ => ?_
  have hd := G.lm_bij.mapsTo hζ
  have h6 : b s r = l.liftMap ζ := G.one_copy (G.dom_gap hd) ((h s).up r) ((h s).dn r) (add_right_cancel (b := q i) (((h s).val r).trans h5))
  refine ⟨s, r, le_of_not_gt fun hlt => ?_, h6.symm⟩
  obtain ⟨Φ, hΦ⟩ := (h s).fol _ _ (hT s)
  exact G.dom_off s hd (h6 ▸ (hΦ ⟨r, hlt.le⟩).symm ▸ mem_range_self _)

omit G in
include X hB in
/-- The real points of the past, seen from the far end, are ordered. -/
theorem real_ord {s : Side} {x y : ℝ} (hx : 0 < s.sign * x) (hxy : s.sign * x ≤ s.sign * y) (h : exchange (realPt x) ∈ (B.byLabel ℓ).trace) :
    exchange (realPt y) ∈ (B.byLabel ℓ).trace := by
  rcases hxy.eq_or_lt with e | hlt
  · have : x = y := by cases s <;> simpa [Side.sign] using e
    exact this ▸ h
  obtain ⟨⟨h0, h1⟩, -⟩ := X.rev.time X.lab
  have hr : ∀ {x : ℝ}, x ≠ 0 → exchange (realPt x) = realPt (-x⁻¹) := fun {x} hx => by
    rw [show realPt x = pt (x : ℂ) from rfl, exch_pt (Complex.ofReal_ne_zero.2 hx)]
    show pt _ = pt _
    push_cast; rfl
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hy0 : y ≠ 0 := fun h => by simp [h] at hlt; linarith
  rw [tr_run X, hr hx0] at h
  rw [tr_run X, hr hy0]
  refine hB.order _ ⟨h0.le, h1.le⟩ (-x⁻¹) (-y⁻¹) ?_ h
  cases s
  · have hx' : x < 0 := by simpa [Side.sign] using hx
    have hy' : y < x := by simpa [Side.sign] using hlt
    left
    have e1 : 0 < (-y)⁻¹ := inv_pos.2 (by linarith)
    have e2 : (-y)⁻¹ < (-x)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
    rw [inv_neg] at e1 e2; rw [inv_neg] at e2
    exact ⟨e1, e2⟩
  · have hx' : 0 < x := by simpa [Side.sign] using hx
    have hy' : x < y := by simpa [Side.sign] using hlt
    right
    exact ⟨neg_lt_neg (inv_strictAnti₀ hx' hy'), neg_lt_zero.2 (inv_pos.2 (hx'.trans hy'))⟩

include F X hB in
/-- **The real points of the past** are those beyond the landing point. -/
theorem past_side {s : Side} {b : ℝ → ℂ} (h : G.Lft s b) {T t : ℝ} (hT : Mat (G.ray s) (G.wall s) T t)
    (hl : ∀ s' t', Mat (G.ray s) (G.wall s) s' t' → T ≤ s' ∧ t ≤ t') {p : ℝ} (hp : 0 < s.sign * p) (hpM : (p : ℂ) ∈ Mt B ℓ) (hpb : l.liftMap p = b T)
    {x : ℝ} (hx : 0 < s.sign * x) : exchange (realPt x) ∈ (B.byLabel ℓ).trace ↔ s.sign * p ≤ s.sign * x := by
  refine ⟨fun hA => le_of_not_gt fun hlt => ?_, fun h1 => real_ord X hB hp h1 hpM.1⟩
  have hsq : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  obtain ⟨τ, τc, τm, hτ⟩ := G.clock s
  have ep : s.sign * (s.sign * p) = p := by rw [← mul_assoc, hsq, one_mul]
  have h2 : τ (s.sign * p) = t := by
    obtain ⟨Φ, hΦ⟩ := h.fol _ _ hT
    have h3 := hτ _ hp
    rw [ep, hpb, show b T = b ((⟨T, self_mem_Ici⟩ : Ici T) : ℝ) from rfl, hΦ] at h3
    have h4 := (N29_9Fin.line_embedding (G.line_own s)).injective h3
    rw [← h4]
    have h5 : Φ ⟨T, self_mem_Ici⟩ = ⟨t, self_mem_Ici⟩ := le_antisymm (by
      rw [← Φ.le_symm_apply]; exact (Φ.symm ⟨t, self_mem_Ici⟩).2) (Φ ⟨T, self_mem_Ici⟩).2
    rw [h5]
  set a := s.sign * x with ha
  set c' := s.sign * p with hc'
  have hm1 : a < (a + c') / 2 := by linarith
  have hm2 : (a + c') / 2 < c' := by linarith
  have hm0 : (0 : ℝ) < (a + c') / 2 := by linarith
  obtain ⟨r, hr, hno⟩ := G.not_cover s hl (τm hx hm0 hm1) (h2 ▸ τm hm0 hp hm2)
  obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hm1.le (τc.mono fun y hy => hx.trans_le hy.1) hr
  have hy0 : 0 < y := hx.trans_le hy.1
  have ey : s.sign * (s.sign * y) = y := by rw [← mul_assoc, hsq, one_mul]
  have hyA : exchange (realPt (s.sign * y)) ∈ (B.byLabel ℓ).trace := real_ord X hB hx (by rw [ey]; exact hy.1) hA
  obtain ⟨hη, d, ho, h1, hdj, h3, -, hw⟩ := G.sides F X
  obtain ⟨g, K⟩ := N36_2Fin.link X.geo X.walls
  have h4 := X.rev.to_fut K X.lab X.geo X.lt X.atq hyA
  have h5 : l.chartAt (q i) (pt ((s.sign * y : ℝ) : ℂ)) = pt (G.wall s (τ y)) := by
    rw [G.at_cl (N29_7Fin.ofReal_clH _), hτ y hy0, G.exp_own]
  rw [exch_exch, show realPt (s.sign * y) = pt ((s.sign * y : ℝ) : ℂ) from rfl, h5] at h4
  have h6 : G.wall s (τ y) ∉ Lf E E' d (q m) := by
    rw [← h1, hη]
    rcases h4 with h4 | ⟨w, hw, e⟩
    · exact absurd h4 (OnePoint.coe_ne_infty _)
    · rw [← OnePoint.coe_injective e]; exact not_not.2 hw
  have h7 : G.wall s (τ y) ∈ closure (Lf E E' d (q m)) := hw (by
    cases s
    exacts [.inl (.inr ⟨_, rfl⟩), .inr (.inr ⟨_, rfl⟩)])
  have h8 : G.wall s (τ y) ∉ Rt E E' d (q m) := fun hc => by
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h7 _ ho hc
    exact Set.disjoint_left.1 hdj hw2 hw1
  have h9 : G.wall s (τ y) ∈ tr (pth E (q m)) (q m) ∪ tr (pth E' (q m)) (q m) := by
    by_contra hc
    exact ((Set.ext_iff.1 h3 _).2 hc).elim h6 h8
  rcases h9 with (h9 | ⟨r, h9⟩) | (h9 | ⟨r, h9⟩)
  exacts [G.mark_off s _ h9, hno .left ⟨r, h9⟩, G.mark_off s _ h9, hno .right ⟨r, h9⟩]

end Pln
end IGBlueprint.Lib.N53_1Fin
